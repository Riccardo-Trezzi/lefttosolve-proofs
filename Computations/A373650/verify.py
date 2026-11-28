"""Exact arithmetic checks supporting the elementary classification in audit.md."""
from itertools import product
from math import isqrt, gcd
import json
from pathlib import Path

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def mul(a,b,p):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2)) % p
                 for i in range(2) for j in range(2))

def inverse(a,p):
    q=pow((a[0]*a[3]-a[1]*a[2]) % p,-1,p)
    return tuple(q*x % p for x in (a[3],-a[1],-a[2],a[0]))

def gl(p):
    return [a for a in product(range(p),repeat=4) if (a[0]*a[3]-a[1]*a[2]) % p]

I=(1,0,0,1)
assert all(prime(p) for p in (3,5,19,37,73))
assert 72 % 37 == 37-2
assert [d for d in (1,2) if d % 37 == 1] == [1]
assert [d for d in (1,3) if d % 5 == 1] == [1]
assert [d for d in (1,2,4) if d % 19 == 1] == [1]

# Aut(C37) has exactly two solutions x^2=1.
aut37_involutions=[x for x in range(1,37) if pow(x,2,37)==1]
assert aut37_involutions==[1,36]
# Aut(C25) has no element of order 3.
aut25_cubes=[x for x in range(1,25) if gcd(x,25)==1 and pow(x,3,25)==1]
assert aut25_cubes==[1]
# Every nontrivial action C3 -> GL(2,5) has conjugate image.
G=gl(5)
order3=[a for a in G if a!=I and mul(mul(a,a,5),a,5)==I]
assert len(G)==480
assert len(order3)==20
conjugates={mul(mul(g,order3[0],5),inverse(g,5),5) for g in G}
assert conjugates==set(order3)
# Hom(C4,Aut(C19)) has two elements.
aut19_fourths=[x for x in range(1,19) if pow(x,4,19)==1]
assert aut19_fourths==[1,18]
# The three nonzero homomorphisms V4->C2 are one Aut(V4) orbit.
G2=gl(2)
linear_forms={(0,1),(1,0),(1,1)}
orbit={(g[2],g[3]) for g in G2}
assert orbit==linear_forms
counts=[1,len(aut37_involutions),len(aut25_cubes)+2,len(aut19_fourths)+2]
assert counts==[1,2,3,4]
result=dict(witness=72,prime=37,residue=35,group_orders=[73,74,75,76],
            group_counts=counts,GL2_F5_order=len(G),order3_elements=len(order3),
            order3_conjugacy_orbits=1,verified=True)
Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
