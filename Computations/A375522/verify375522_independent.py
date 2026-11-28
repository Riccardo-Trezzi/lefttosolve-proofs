"""Independent exact modular certificate for A375522, intended prime version.

Only Python standard library. The modulus is chosen in advance, independently
of the residues discovered during the calculation.
"""
from fractions import Fraction
from math import gcd, lcm, isqrt
import json
from pathlib import Path

primes=[p for p in range(2,201) if all(p%d for d in range(2,isqrt(p)+1))]
S=Fraction(0)
prefix=[]
for n,p in enumerate(primes[:7],1):
    m=(1/(p*(1-S))).__floor__()+1
    S+=Fraction(1,p*m)
    prefix.append(dict(n=n,prime=p,multiplier=m,numerator=S.numerator,
                       denominator=S.denominator,deficit_numerator=S.denominator-S.numerator))
assert [r['deficit_numerator'] for r in prefix]==[1,1,1,2,1,2,1]
D=S.denominator
assert D==892896284280
L=lcm(*range(1,201))
M=L**42
residue=D%M
steps=[]
for n,p in enumerate(primes[7:42],8):
    # The invariant is D == residue mod M and the preceding deficit is 1/D.
    assert M%L==0
    u=p-residue%p
    g=gcd(residue*residue,u)
    deficit=u//g
    assert M%g==0
    step=dict(n=n,prime=p,D_mod_prime=residue%p,u=u,gcd_D_squared_u=g,
              next_deficit_numerator=deficit,D_mod_125=residue%125)
    steps.append(step)
    new_M=M//g
    assert residue*(residue+u)%g==0
    residue=(residue*(residue+u)//g)%new_M
    M=new_M
    if n<42:
        assert deficit==1
    else:
        assert p==181 and u==125 and g==25 and deficit==5
        assert step['D_mod_prime']==56
        assert step['D_mod_125']%5==0 and step['D_mod_125']%25!=0
        assert residue%5!=0
result=dict(problem='A375522',prefix=prefix,steps=steps,n=42,
            reduced_denominator_minus_numerator=5,
            denominator_mod_5=residue%5,verified=True,
            invariant='D congruent to residue modulo M; initially M=lcm(1,...,200)^42')
Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2))
print(json.dumps({k:v for k,v in result.items() if k not in ('prefix','steps')},indent=2))
print(json.dumps(steps[-1],indent=2))
