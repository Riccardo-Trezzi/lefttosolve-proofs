"""Exact, standard library only counterexample certificate for OEIS A375522.

The intended sum uses prime(k), as in A375781 and the published program.
The invariant is D == residue (mod modulus), for deficit 1/D.
For u = p - D % p, the new deficit is u/[D(D+u)].
Thus g = gcd(u,D**2) and the reduced numerator is u/g.
If that numerator is one, Dnew = D(D+u)/g. Given g | modulus,
the residue can be updated exactly modulo modulus/g.
"""
from math import gcd, isqrt, lcm
from fractions import Fraction
from pathlib import Path
import json

primes=[p for p in range(2,182) if all(p%d for d in range(2,isqrt(p)+1))]
assert len(primes)==42 and primes[-1]==181
deficit=Fraction(1)
prefix=[]
for n,p in enumerate(primes[:7],1):
    a=deficit.denominator//(p*deficit.numerator)+1
    deficit-=Fraction(1,p*a)
    prefix.append([n,a,deficit.numerator,deficit.denominator])
assert deficit==Fraction(1,892896284280)

def certify(power):
    modulus=lcm(*range(1,182))**power
    residue=deficit.denominator
    steps=[]
    for n,p in enumerate(primes[7:],8):
        assert modulus%p==0
        u=p-residue%p
        assert modulus%u==0
        g=gcd(u,residue*residue)
        steps.append(dict(n=n,prime=p,remainder=residue%p,u=u,gcd=g,
                          reduced_numerator=u//g,modulus_bits=modulus.bit_length()))
        if n==42:
            assert residue%181==56
            assert residue%125==5
            assert u==125 and g==25 and u//g==5
            return dict(index=n,difference=5,D41_mod_181=residue%181,
                        D41_mod_125=residue%125,prefix=prefix,steps=steps,
                        modulus_lcm_bound=181,modulus_power=power)
        assert g==u
        assert residue*(residue+u)%g==0
        modulus//=g
        residue=(residue*(residue+u)//g)%modulus

results=[certify(power) for power in (42,84)]
assert [{k:v for k,v in step.items() if k!='modulus_bits'} for step in results[0]['steps']]==[{k:v for k,v in step.items() if k!='modulus_bits'} for step in results[1]['steps']]
for key in ('index','difference','D41_mod_181','D41_mod_125'):
    assert results[0][key]==results[1][key]
Path(__file__).with_name('A375522_certificate.json').write_text(json.dumps(results,indent=2))
print({key:results[0][key] for key in ('index','difference','D41_mod_181','D41_mod_125')})
