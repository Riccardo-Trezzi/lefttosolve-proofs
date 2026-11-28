"""Independent exhaustive audit with outward-rounded Arb balls, not floating-point tests."""
from pathlib import Path
import sys,json,time,hashlib
sys.path.insert(0,str(Path(__file__).parent/'deps'))
from flint import arb,ctx
import flint
ctx.prec=128
targets={'A046960':(0,False,46),'A046961':(1,False,45),'A046962':(0,True,89),'A046963':(1,True,83)}
records={k:[] for k in targets}; best={k:None for k in targets}; balls={k:[] for k in targets}
ambiguities=0;t=time.time();total=0
for x in range(1,234429):
    vals=(arb(x).bessel_j(0),arb(x).bessel_y(0));total+=2
    for seq,(kind,absolute,limit) in targets.items():
        if len(records[seq])>limit:continue
        val=abs(vals[kind]) if absolute else vals[kind]
        if val<0:continue
        assert val>0, ('uncertain sign',seq,x,str(val))
        old=best[seq]
        if old is None or val<old:
            records[seq].append(x); balls[seq].append(str(val));best[seq]=val
        else:
            assert val>old, ('uncertain ordering',seq,x,str(val),str(old))
    if x%50000==0:print('progress',x,{k:len(v) for k,v in records.items()},time.time()-t,flush=True)
    if all(len(records[k])>v[2] for k,v in targets.items()):break
results={}
for seq,(_,_,index) in targets.items():
    rs=records[seq]; assert len(rs)>index
    predicted=2*rs[index-1]-rs[index-2]
    assert rs[index]!=predicted
    results[seq]={'counterexample_index':index,'actual':rs[index],'predicted':predicted,'predecessors':rs[index-2:index],
                  'all_records':rs,'all_record_balls':balls[seq]}
result={'method':'All integer arguments checked independently with Arb rigorous real balls. Every sign and every strict comparison resolved at128bits; assertions reject overlaps.','flint_version':flint.__version__,'precision_bits':128,'arguments_checked_through':x,'bessel_evaluations':total,'ambiguous_comparisons':ambiguities,'seconds':time.time()-t,'results':results}
dest=Path(__file__).with_suffix('.json');dest.write_text(json.dumps(result,indent=2))
for k,v in results.items():print(k,{t:v[t] for t in ['counterexample_index','actual','predicted','predecessors']},flush=True)
print('complete',dest,'seconds',time.time()-t,flush=True)
