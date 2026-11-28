"""Independent A260577 verification by segmented prime factorization.
Requires Python 3 and NumPy. Can run from any working directory.
This does not enumerate divisors or increment all multiples of each divisor.
"""
import json,math,time
from pathlib import Path
import numpy as np
LIMIT=93_902_375
BLOCK=1_000_000
PAD=2*math.isqrt(LIMIT+1)+2
root=math.isqrt(LIMIT+PAD)
isprime=bytearray(b'\x01')*(root+1)
isprime[:2]=b'\x00\x00'
for p in range(2,math.isqrt(root)+1):
 if isprime[p]:isprime[p*p::p]=b'\x00'*((root-p*p)//p+1)
primes=[p for p in range(2,root+1) if isprime[p]]
expected=[]
for line in Path(__file__).with_name('b260577.txt').read_text().splitlines():
 line=line.strip()
 if line and not line.startswith('#'):
  i,v=map(int,line.split()); expected.append(v)
prefix=[]; total=0; mult3=0; balance=0; start=time.perf_counter()
checkpoints=[]
for lo in range(1,LIMIT+1,BLOCK):
 hi=min(lo+BLOCK-1,LIMIT); extended=hi+PAD
 remainder=np.arange(lo,extended+1,dtype=np.uint32)
 tau=np.ones(len(remainder),dtype=np.uint16)
 for p in primes:
  if p*p>extended:break
  off=(-lo)%p
  values=remainder[off::p]; powers=np.ones(len(values),dtype=np.uint16)
  divisible=values%p==0
  while divisible.any():
   powers[divisible]+=1;values[divisible]//=p
   divisible=values%p==0
  tau[off::p]*=powers
 tau[remainder>1]*=2
 size=hi-lo+1
 offsets=np.arange(size,dtype=np.int32)
 eligible=tau[:size]>tau[offsets+tau[:size]]
 values=np.flatnonzero(eligible)+lo
 if len(prefix)<len(expected):prefix.extend(map(int,values[:len(expected)-len(prefix)]))
 delta=np.where(values%3==0,1,-1)
 balances=balance+np.cumsum(delta,dtype=np.int64)
 failures=np.flatnonzero((balances<0)&(total+np.arange(1,len(values)+1)>=6))
 if len(failures):
  at=int(failures[0]); stop=int(values[at]); number=total+at+1
  divisible_count=mult3+int(np.count_nonzero(values[:at+1]%3==0))
  out={'sequence':'A260577','first_bad_prefix_length':number,'last_value':stop,
       'divisible_by_3':divisible_count,'not_divisible_by_3':number-divisible_count,
       'balance':int(balances[at]),'tau_last_value':int(tau[stop-lo]),
       'tau_shifted_value':int(tau[stop-lo+int(tau[stop-lo])]),
       'oeis_prefix_terms_checked':len(expected),'oeis_prefix_matches':prefix==expected,
       'elapsed_seconds':time.perf_counter()-start,'method':'segmented prime factorization'}
  assert prefix==expected
  assert number==38_711_443 and stop==93_902_375
  assert divisible_count==19_355_721 and number-divisible_count==19_355_722
  assert out['tau_last_value']==24 and out['tau_shifted_value']==8
  print(json.dumps(out),flush=True)
  Path(__file__).with_name('A260577_independent_result.json').write_text(json.dumps(out,indent=2)+'\n')
  break
 total+=len(values);mult3+=int(np.count_nonzero(values%3==0));balance=int(balances[-1])
 if hi%10_000_000==0:print('checkpoint',hi,total,mult3,balance,round(time.perf_counter()-start,2),flush=True)
else:raise AssertionError('Expected counterexample not found')

