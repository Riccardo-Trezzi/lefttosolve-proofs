"""Exact certificate for the permuted-coefficient claim in OEIS A322859.

Uses only Python's standard library. Source coefficients are additionally
recomputed directly from the combinatorial definition by Count322859.ps1.
"""
import json
from pathlib import Path

terms=[1,2,4,14,52,256,1396,9064,62420,500000,4250180,40738880]
permutation=[12,5,2,8,4,11,3,7,10,9,1,6]
c=[terms[i-1] for i in permutation]
assert sorted(permutation)==list(range(1,13))
assert sorted(c)==sorted(terms)
table={}
for line in Path(__file__).with_name('b322859.txt').read_text().splitlines():
    if line and not line.startswith('#'):
        k,v=map(int,line.split())
        table[k]=v
assert terms==[table[k] for k in range(1,13)]
value=0
for ci in reversed(c):
    value=-2*value+ci
assert value==0
q=[0]*11
q[-1]=c[-1]
for i in range(10,0,-1):
    q[i-1]=c[i]-2*q[i]
assert c[0]==2*q[0]
product=[0]*12
for i,qi in enumerate(q):
    product[i]+=2*qi
    product[i+1]+=qi
assert product==c
result={'n':12,'permutation_one_line':permutation,'coefficients_ascending':c,
        'root':-2,'evaluation':value,'quotient_ascending':q,
        'verified_source_prefix':True,'verified_factorization':True,
        'scope':'The claim for arbitrary permutations of coefficients, not the original order.'}
print(json.dumps(result,indent=2))
