"""Exact segmented Eratosthenes certificate using only Python's standard library.

OEIS A263427 conjectures pairwise distinct (prime(p)+k)/(p+k), p prime,
for every k in {2,3,6,7,8,9}.  The k=8 counterexample below has ratio 17.
"""
from math import isqrt
from fractions import Fraction
from pathlib import Path
import json,time

p1,p2=4124503,4124563
q1,q2=70116679,70117699
k=8
t=time.perf_counter()

def trial_prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

assert p1!=p2
assert all(trial_prime(n) for n in (p1,p2,q1,q2))

limit=q2
small=bytearray(b'\x01')*(isqrt(limit)+1)
small[:2]=b'\x00\x00'
for prime in range(2,isqrt(len(small)-1)+1):
    if small[prime]:
        start=prime*prime
        small[start::prime]=b'\x00'*(((len(small)-1-start)//prime)+1)
bases=[n for n in range(2,len(small)) if small[n]]
counts={}
total=0
block_size=1000000
for lo in range(0,limit+1,block_size):
    hi=min(lo+block_size,limit+1)
    block=bytearray(b'\x01')*(hi-lo)
    if lo==0:block[:2]=b'\x00\x00'
    for prime in bases:
        start=max(prime*prime,((lo+prime-1)//prime)*prime)
        if start<hi:
            block[start-lo::prime]=b'\x00'*(((hi-1-start)//prime)+1)
    for q in (q1,q2):
        if lo<=q<hi:
            assert block[q-lo]==1
            counts[q]=total+block.count(1,0,q-lo+1)
    total+=block.count(1)

assert counts[q1]==p1 and counts[q2]==p2
ratio1=Fraction(q1+k,p1+k)
ratio2=Fraction(q2+k,p2+k)
assert ratio1==ratio2==17
result=dict(p1=p1,p2=p2,prime_p1=q1,prime_p2=q2,k=k,
            pi_q1=counts[q1],pi_q2=counts[q2],
            ratios=[[ratio1.numerator,ratio1.denominator],
                    [ratio2.numerator,ratio2.denominator]],
            method='segmented Eratosthenes and independent trial division',
            block_size=block_size,seconds=time.perf_counter()-t)
Path(__file__).with_name('A263427_certificate.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
