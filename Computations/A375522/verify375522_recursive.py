"""Independent A375522 audit by demand-driven recursive residue lifting.

No global modulus is propagated. To evaluate D_j modulo m, lift the modulus
to m*u_j for the previous denominator and divide the polynomial value by u_j.
All u_j are determined during this run, with exact gcd checks before accepting
the assertion that the next deficit is still a unit fraction.
"""
from fractions import Fraction
from functools import cache
from math import gcd, isqrt
from pathlib import Path
import json

primes = [p for p in range(2,182) if all(p%d for d in range(2,isqrt(p)+1))]
S = Fraction(0)
prefix = []
for n,p in enumerate(primes[:7],1):
    a = (1/(p*(1-S))).__floor__()+1
    S += Fraction(1,p*a)
    prefix.append([n,a,S.numerator,S.denominator])
assert 1-S == Fraction(1,892896284280)
initial = (1-S).denominator
accepted_u = {}

@cache
def D_mod(n,m):
    assert n >= 7 and m > 0
    if n == 7:
        return initial % m
    u = accepted_u[n]
    prev = D_mod(n-1,m*u)
    numerator = prev*(prev+u)
    assert numerator%u == 0
    return (numerator//u)%m

steps=[]
for n in range(8,43):
    p=primes[n-1]
    r=D_mod(n-1,p)
    u=p-r
    du=D_mod(n-1,u)
    g=gcd(du*du,u)
    steps.append(dict(n=n,prime=p,D_mod_prime=r,u=u,D_mod_u=du,
                      gcd_D_squared_u=g,deficit_numerator=u//g))
    if n<42:
        assert g==u
        accepted_u[n]=u
    else:
        assert p==181 and r==56 and u==125 and du==5 and g==25
        assert u//g==5

# Direct rational arithmetic through n=15 checks the recursive evaluator
# against full denominators at many unrelated moduli.
for n,p in enumerate(primes[7:15],8):
    a=(1/(p*(1-S))).__floor__()+1
    S+=Fraction(1,p*a)
    assert (1-S).numerator==1
    for modulus in (7,125,181,997,10007):
        assert D_mod(n,modulus)==(1-S).denominator%modulus

result=dict(problem='A375522',counterexample_index=42,
            reduced_denominator_minus_numerator=5,prefix=prefix,steps=steps,
            direct_fraction_crosscheck_through=15,
            method='recursive residue lifting with modulus chosen per query',
            verified=True)
Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ('prefix','steps')}))
print(json.dumps(steps[-1]))
