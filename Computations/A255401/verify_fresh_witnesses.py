import json, math, pathlib, datetime
root = pathlib.Path(__file__).resolve().parent
def is_prime_trial(n):
    if n < 2: return False
    if n == 2: return True
    if n % 2 == 0: return False
    for d in range(3,math.isqrt(n)+1,2):
        if n%d == 0: return False
    return True
def popcount_division(n):
    count=0
    while n:
        n,bit=divmod(n,2)
        count+=bit
    return count
results=[]
for t in [37,39]:
    q=2**t+255
    factors=[3,13,241,q]
    assert len(set(factors))==4
    assert all(is_prime_trial(p) for p in factors)
    n=math.prod(factors)
    D=[1]
    for p in factors: D += [d*p for d in D[:]]
    D.sort()
    assert len(set(D))==16
    rows=[]
    for rank,d in enumerate(D,1):
        assert d.bit_count()==popcount_division(d)==rank
        assert n%d==0
        rows.append(dict(rank=rank,divisor=str(d),binary=bin(d)[2:],ones=rank))
    results.append(dict(n=str(n),factorization=list(map(str,factors)),t=t,divisors=rows))
result=dict(checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),method='Deterministic trial division primality, complete subset-product divisor enumeration, two independent binary weight calculations',witnesses=results)
(root/'fresh_witnesses_verified.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
