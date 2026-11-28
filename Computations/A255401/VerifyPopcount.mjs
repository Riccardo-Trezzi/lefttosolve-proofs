import { writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';
const out = dirname(fileURLToPath(import.meta.url));
function prime(n) {
  if (n < 2n) return false;
  for (let d = 2n; d * d <= n; d++) if (n % d === 0n) return false;
  return true;
}
function weight(n) {
  let result = 0;
  while (n > 0n) { result += Number(n % 2n); n /= 2n; }
  return result;
}
function check(value) {
  const n = BigInt(value), q = n / 9399n;
  const factors = [3n, 13n, 241n, q];
  if (!factors.every(prime) || factors.reduce((a,b)=>a*b,1n) !== n)
    throw new Error('Invalid prime factorization');
  const products = [1n];
  for (const p of factors) products.push(...products.map(d => p*d));
  products.sort((a,b)=>a<b?-1:a>b?1:0);
  const divisors = [];
  for (let d=1n; d*d<=n; d++) if(n%d===0n) {
    divisors.push(d);
    if(d*d!==n) divisors.push(n/d);
  }
  divisors.sort((a,b)=>a<b?-1:a>b?1:0);
  if (String(products)!==String(divisors) || divisors.length!==16)
    throw new Error('Incomplete divisor enumeration');
  const rows = divisors.map((d,i)=>({rank:i+1,divisor:String(d),binary:d.toString(2),weight:weight(d)}));
  if(!rows.every(r=>r.rank===r.weight)) throw new Error('Counterexample failed');
  return {n:String(n),factors:factors.map(String),divisorCount:16,rows};
}
const witnesses=['39424660041','2523027247689'].map(check);
const base=[1n,3n,13n,39n,241n,723n,3133n,9399n];
const compactProof=base.map((d,i)=>({rank:i+1,d:String(d),weight:weight(d),times255:String(255n*d),times255Weight:weight(255n*d)}));
if(!compactProof.every(r=>r.weight===r.rank && r.times255Weight===8)) throw new Error('Compact proof failed');
const result={checkedAt:new Date().toISOString(),method:'JavaScript BigInt, exhaustive divisor enumeration, deterministic trial primality, repeated division binary weights',claimRefuted:'A255401 conjecture 2, upper bound of 8 divisors',witnesses,compactProof};
writeFileSync(join(out,'a255401_root_verification.json'),JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify(result,null,2));
