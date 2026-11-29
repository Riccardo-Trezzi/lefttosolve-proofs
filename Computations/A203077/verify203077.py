from pathlib import Path
import math,json,time
start=time.time();N=11917
prime=bytearray([1])*20001;prime[0]=prime[1]=0
for p in range(2,math.isqrt(20000)+1):
    if prime[p]:
        prime[p*p:20001:p]=bytes(len(range(p*p,20001,p)))
primes=[p for p in range(2,20001) if prime[p]]
def firstfactor(v):
    for p in primes:
        if p*p>v:return None
        if v%p==0:return p
    raise AssertionError("Prime table too small")
available=[list(range(2,N+101,2)),list(range(3,N+101,2))]
a=[1];first=None;checks=[]
for index in range(2,N+1):
    last=a[-1]; group=available[1-last%2]; decisions=[]
    for j,k in enumerate(group):
        q=last*last+k*k; f=firstfactor(q)
        if index==N:decisions.append(dict(candidate=k,sum_of_squares=q,smallest_prime_factor=f,prime=f is None))
        if f is not None:
            group.pop(j);a.append(k);break
    else:raise AssertionError("No available candidate")
    if abs(k-index)>6 and first is None:first=dict(n=index,value=k)
    if index==N:checks=decisions
published={}
for line in Path(__file__).with_name("b203077.txt").read_text().splitlines():
    if line.strip() and not line.startswith("#"):
        n,v=map(int,line.split());published[n]=v
assert all(a[n-1]==v for n,v in published.items())
assert first==dict(n=11917,value=11925)
counts={d:0 for d in range(-6,7,2)}
for i,v in enumerate(a[:10000],1):counts[v-i]+=1
out=dict(first_violation=first,previous=a[-2],deviation=a[-1]-N,last_decisions=checks,verified_published_terms=len(published),first10000_distribution=counts,exact_primality="Trial division by every prime up to integer square root; sieve primes through20000",tail=list(enumerate(a[-20:],N-19)),seconds=time.time()-start)
Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2));print(json.dumps(out,indent=2))
