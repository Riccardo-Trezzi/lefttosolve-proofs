"""Certified counterexamples for OEIS A046960 through A046963.
Requires python-flint (tested 0.9.0). Run from any working directory.
No approximate comparison is silently accepted. Arb comparisons certify strict
inequalities between balls containing the exact Bessel-function values.
"""
from pathlib import Path
from flint import arb, ctx
import flint
import argparse, datetime, html, json, re, time

ROOT = Path(__file__).resolve().parent
SPECS = {
 'A046960': {'kind':'j', 'threshold':10, 'expected':[46,25022,25732,129725,26442]},
 'A046961': {'kind':'y', 'threshold':9, 'expected':[45,25033,25743,26431,26453]},
 'A046962': {'kind':'aj','threshold':16,'expected':[89,25732,26087,234428,26442]},
 'A046963': {'kind':'ay','threshold':11,'expected':[83,25388,25743,26431,26098]},
}

def source_prefix(seqid):
 return [int(x) for x in (ROOT / (seqid + '.txt')).read_text().split(',') if x.strip()]

def run(bits):
 ctx.prec=bits
 records={seqid:[] for seqid in SPECS}
 best={}; answer={}; comparisons=0
 start=time.monotonic()
 for x in range(1,234429):
  base={}
  for seqid,spec in SPECS.items():
   if seqid in answer: continue
   family=spec['kind'][-1]
   if family not in base:
    base[family]=getattr(arb(x),'bessel_'+family)(0)
   v=base[family]
   if spec['kind'].startswith('a'): v=abs(v)
   assert v>0 or v<0, ('indeterminate sign',seqid,x,bits,str(v))
   if v<0: continue
   if seqid in best:
    comparisons+=1
    assert v<best[seqid] or v>best[seqid], ('indeterminate order',seqid,x,bits)
    if v>best[seqid]: continue
   records[seqid].append(x); best[seqid]=v
   n=len(records[seqid])-1
   if n>spec['threshold']:
    prev2,prev=records[seqid][-3:-1]
    predicted=2*prev-prev2
    if x!=predicted:
     got=[n,prev2,prev,x,predicted]
     assert got==spec['expected'],(seqid,got)
     prefix=source_prefix(seqid)
     assert records[seqid][:len(prefix)]==prefix,(seqid,'source mismatch')
     answer[seqid]={'index':n,'previous2':prev2,'previous':prev,
       'actual':x,'predicted':predicted,'records':records[seqid],
       'actual_value':str(v),'source_prefix_checked':len(prefix)}
     for tag,argument in [('previous_value',prev),('predicted_value',predicted)]:
      val=getattr(arb(argument),'bessel_'+family)(0)
      if spec['kind'].startswith('a'): val=abs(val)
      answer[seqid][tag]=str(val)
  if len(answer)==4: break
 assert len(answer)==4
 return {'precision_bits':bits,'elapsed_seconds':time.monotonic()-start,
         'certified_record_comparisons':comparisons,'results':answer}

if __name__=='__main__':
 parser=argparse.ArgumentParser()
 parser.add_argument('--precision',type=int,nargs='+',default=[128,256])
 args=parser.parse_args()
 out={'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
      'python_flint_version':flint.__version__,'runs':[]}
 for bits in args.precision:
  result=run(bits);out['runs'].append(result)
  print('Verified',bits,'bits',round(result['elapsed_seconds'],2),'seconds',flush=True)
  for seqid,r in result['results'].items():
   print(seqid,'n',r['index'],'actual',r['actual'],'predicted',r['predicted'],flush=True)
 (ROOT/'bessel_certified_results.json').write_text(json.dumps(out,indent=2))

