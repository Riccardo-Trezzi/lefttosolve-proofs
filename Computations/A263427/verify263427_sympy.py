from math import isqrt
from fractions import Fraction
import json,time
from sympy import primepi
from pathlib import Path
started=time.time()
rows=[]
def trial_prime(n):
 if n<2:return False
 if n%2==0:return n==2
 return all(n%d for d in range(3,isqrt(n)+1,2))
for p,q in [(4124503,70116679),(4124563,70117699)]:
 row=dict(p=p,q=q,p_trial_prime=trial_prime(p),q_trial_prime=trial_prime(q),primepi_q=int(primepi(q)),primepi_q_minus1=int(primepi(q-1)),ratio=str(Fraction(q+8,p+8)))
 assert row['p_trial_prime'] and row['q_trial_prime'] and row['primepi_q']==p and row['primepi_q_minus1']==p-1 and row['ratio']=='17'
 rows.append(row)
out={'k':8,'distinct_p':rows[0]['p']!=rows[1]['p'],'rows':rows,'elapsed':time.time()-started}
print(json.dumps(out,indent=2))
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2))
