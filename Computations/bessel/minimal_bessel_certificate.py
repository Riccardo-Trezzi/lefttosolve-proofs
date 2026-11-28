"""Small rigorous certificate independent of the exhaustive record search."""
from flint import arb,ctx
from pathlib import Path
import json
ctx.prec=256
cases={
 'A046960':('j',25732,26442,'1.6040244e-7','1.6040245e-7','-1.3822666e-7','-1.3822665e-7'),
 'A046961':('y',25743,26453,'2.1848235e-5','2.1848236e-5','2.1849433e-5','2.1849434e-5'),
 'A046962':('aj',26087,26442,'1.0067271e-8','1.0067272e-8','1.3822665e-7','1.3822666e-7'),
 'A046963':('ay',25743,26098,'2.1848235e-5','2.1848236e-5','2.1848337e-5','2.1848338e-5'),
}
out={}
for seq,(kind,x,y,lx,ux,ly,uy) in cases.items():
 vals=[getattr(arb(t),'bessel_'+kind[-1])(0) for t in (x,y)]
 if kind.startswith('a'):vals=list(map(abs,vals))
 a,b=vals
 assert arb(lx)<a<arb(ux)
 assert arb(ly)<b<arb(uy)
 assert b<0 if seq=='A046960' else b>a
 out[seq]={'previous_argument':x,'forced_argument':y,'previous_enclosure':[lx,ux],'forced_enclosure':[ly,uy], 'certified':True}
print(json.dumps(out,indent=2))
Path(__file__).with_name('bessel_minimal_certificate.json').write_text(json.dumps(out,indent=2))
