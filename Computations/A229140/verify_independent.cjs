const fs=require('fs');
function isqrt(n){let k=0n;while((k+1n)*(k+1n)<=n)k++;return k;}
const limit=676n;
const seq=[];
for(let n=0n;n<=limit;n++)for(let k=0n;k*k<=n;k++){
 const t=n-k*k,l=isqrt(t);
 if(l*l===t){seq.push({n:Number(n),k:Number(k),l:Number(l)});break;}
}
const witnesses=[628,673].map(n=>{
 const index=seq.findIndex(v=>v.n===n);
 const row=seq[index];
 const exclusions=[];
 for(let k=0n;k<12n;k++){
  const residue=BigInt(n)-k*k,r=isqrt(residue);
  if(r*r===residue)throw new Error('smaller witness');
  exclusions.push({k:Number(k),residue:Number(residue),lowerSquare:Number(r*r),upperSquare:Number((r+1n)*(r+1n))});
 }
 if(row.k!==12)throw new Error('witness failure');
 return {...row,sequenceIndex:index+1,exclusions};
});
const report={method:'Exact BigInt enumeration independent of parent implementation',witnesses,interval:{lower:625,upper:676,lowerIndex:seq.findIndex(x=>x.n===625)+1,upperIndex:seq.findIndex(x=>x.n===676)+1},block:seq.filter(x=>x.n>=625&&x.n<=676)};
fs.writeFileSync(__dirname+'/a229140_independent.json',JSON.stringify(report,null,2));
console.log(JSON.stringify(report,null,2));
