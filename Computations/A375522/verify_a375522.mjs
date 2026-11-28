import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

// Independent exact arithmetic audit. All numbers used for arithmetic are BigInt.
// If D is known modulo M and u divides M, then the next unit denominator
// D(D+u)/u is known modulo M/u. Divisibility is checked before each division.
const gcd = (a,b) => { while (b) [a,b]=[b,a%b]; return a; };
const assert = (v,msg) => { if (!v) throw Error(msg); };
const primes = [];
for (let p=2; p<=181; p++) {
  let prime=true;
  for (let d=2; d*d<=p; d++) if (p%d===0) prime=false;
  if (prime) primes.push(BigInt(p));
}
assert(primes.length===42,'prime prefix length');
let num=1n,den=1n;
const prefix=[];
for (let i=0;i<7;i++) {
  const p=primes[i],a=den/(p*num)+1n;
  const nn=num*p*a-den,dd=den*p*a,g=gcd(nn,dd);
  num=nn/g; den=dd/g;
  assert(num>0n,'strict positive deficit');
  prefix.push({n:i+1,p:String(p),a:String(a),deficitNumerator:String(num),deficitDenominator:String(den)});
}
assert(num===1n && den===892896284280n,'rational prefix');
let lcm=1n;
for (let x=1n;x<=181n;x++) lcm=lcm/gcd(lcm,x)*x;
let M=lcm**42n;
let R=den%M;
const steps=[];
for (let n=8;n<=42;n++) {
  const p=primes[n-1];
  assert(M%p===0n,'prime divides current modulus');
  const r=R%p,u=p-r;
  assert(M%u===0n,'offset divides current modulus');
  const du=R%u,g=gcd(du*du,u);
  steps.push({n,p:String(p),Dmodp:String(r),u:String(u),Dmodu:String(du),gcd:String(g),reducedDeficitNumerator:String(u/g)});
  if(n<42) {
    assert(g===u,'all intermediate deficits remain unit fractions');
    assert((R*(R+u))%u===0n,'exact quotient');
    R=(R*(R+u)/u)%(M/u);
    M/=u;
  }
}
const last=steps.at(-1);
assert(last.p==='181' && last.Dmodp==='56' && last.u==='125' && last.Dmodu==='5' && last.gcd==='25' && last.reducedDeficitNumerator==='5','final counterexample');
const audit={verified:true,method:'Independent BigInt rational prefix and lcm modulus descent',counterexampleIndex:42,reducedDenominatorMinusNumerator:5,prefix,steps};
const output=path.join(path.dirname(fileURLToPath(import.meta.url)),'a375522_audit.json');
fs.writeFileSync(output,JSON.stringify(audit,null,2)+'\n');
console.log(JSON.stringify({verified:audit.verified,counterexampleIndex:42,last}));
