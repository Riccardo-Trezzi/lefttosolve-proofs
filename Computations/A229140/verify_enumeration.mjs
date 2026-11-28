import fs from 'node:fs';
const min=new Map();
for(let x=0;x<=26;x++)for(let y=0;y<=26;y++){
 const v=x*x+y*y;if(v<=676&&(!min.has(v)||x<min.get(v)))min.set(v,x);
}
const seq=[...min.keys()].sort((a,b)=>a-b).map((v,i)=>({index:i+1,value:v,leastCoordinate:min.get(v)}));
const endpoints=seq.filter(r=>r.value===625||r.value===676);
const witnesses=seq.filter(r=>r.value===628||r.value===673);
const interval=seq.filter(r=>r.value>=625&&r.value<=676);
if(endpoints[0].leastCoordinate!==0||endpoints[1].leastCoordinate!==0||!witnesses.every(r=>r.leastCoordinate===12))throw Error('bad witness');
if(interval.slice(1,-1).some(r=>r.leastCoordinate===0))throw Error('intermediate zero');
const result={status:'verified',source:'https://oeis.org/A229140',lefttosolve:'https://lefttosolve.com/p/oeis-a229140',endpoints,witnesses,interval,note:'Known externally, rediscovered by computation here. This is not a novelty claim.'};
fs.writeFileSync(new URL('a229140_exact_certificate.json',import.meta.url),JSON.stringify(result,null,2));
console.log(JSON.stringify(result,null,2));
