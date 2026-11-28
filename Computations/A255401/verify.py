"""Independent standard-library certificate for OEIS A255401."""
from math import isqrt
from pathlib import Path
import json

def trial_factor(n):
    factors=[]
    p=2
    while p*p<=n:
        e=0
        while n%p==0:
            e+=1;n//=p
        if e:factors.append((p,e))
        p=3 if p==2 else p+2
    if n>1:factors.append((n,1))
    return factors

def verify(n):
    factors=trial_factor(n)
    divisors=[1]
    product=1
    for p,e in factors:
        assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
        product*=p**e
        divisors=[d*p**j for d in divisors for j in range(e+1)]
    assert product==n
    divisors.sort()
    # Independently enumerate divisors by trial division up to sqrt(n).
    direct=[]
    for d in range(1,isqrt(n)+1):
        if n%d==0:
            direct.append(d)
            if d*d!=n:direct.append(n//d)
    assert divisors==sorted(direct)
    rows=[{'index':i,'divisor':d,'binary':format(d,'b'),'ones':format(d,'b').count('1')} for i,d in enumerate(divisors,1)]
    assert all(r['ones']==r['index'] for r in rows)
    assert len(rows)>8
    return {'n':n,'prime_factorization':factors,'divisor_count':len(rows),'all_divisor_weights_match':True,'independent_trial_divisor_scan':True,'divisors':rows}

if __name__=='__main__':
    result=[verify(6416107017),verify(7016735427)]
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2))
    for r in result:
        print(r['n'],r['prime_factorization'],r['divisor_count'])
        for row in r['divisors']:print(row)
