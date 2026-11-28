"""Standard-library exact prime-index certificate for OEIS A263427.

No probabilistic primality test or external prime table is used.
Eratosthenes marks every composite through the larger displayed prime.
The number of remaining marks through q is exactly pi(q).
"""
from math import isqrt
from pathlib import Path
import json
import time

start=time.perf_counter()
rows=[(4124503,70116679),(4124563,70117699)]
limit=rows[-1][1]
prime=bytearray(b'\x01')*(limit+1)
prime[0:2]=b'\x00\x00'
for d in range(2,isqrt(limit)+1):
    if prime[d]:
        prime[d*d::d]=b'\x00'*((limit-d*d)//d+1)
certificate=[]
for p,q in rows:
    assert prime[p]==1 and prime[q]==1
    # Independent trial division proves primality of both displayed integers.
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert all(q%d for d in range(2,isqrt(q)+1))
    index=prime.count(1,0,q+1)
    assert index==p
    assert q+8==17*(p+8)
    certificate.append(dict(p=p,prime_of_p=q,prime_count_through_q=index,
                            numerator=q+8,denominator=p+8,ratio=17))
assert rows[0][0]!=rows[1][0]
result=dict(problem='A263427',k=8,rows=certificate,verified=True,
            algorithm='Full Eratosthenes sieve plus independent trial primality',
            seconds=time.perf_counter()-start)
Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
