'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');

// All arithmetic is integral and below 2^53. This constructs the source
// sequence independently from its OEIS term table.
const largest = 676;
const squares = new Map();
for (let x = 0; x*x <= largest; ++x) squares.set(x*x, x);
const terms = [];
for (let m = 0; m <= largest; ++m) {
  const representations = [];
  for (let k = 0; k*k <= m; ++k) {
    const l = squares.get(m-k*k);
    if (l !== undefined) representations.push([k,l]);
  }
  if (representations.length) terms.push({
    index: terms.length+1,
    sum: m,
    least_coordinate: representations[0][0],
    representations
  });
}
const bySum = new Map(terms.map(t => [t.sum, t]));
const left = bySum.get(625), right = bySum.get(676);
const first = bySum.get(628), second = bySum.get(673);
assert.equal(left.least_coordinate,0);
assert.equal(right.least_coordinate,0);
assert.equal(first.least_coordinate,12);
assert.equal(second.least_coordinate,12);
assert(left.index<first.index && first.index<second.index && second.index<right.index);
assert(terms.filter(t=>625<t.sum && t.sum<676).every(t=>t.least_coordinate>0));
assert.deepEqual(first.representations,[[12,22],[22,12]]);
assert.deepEqual(second.representations,[[12,23],[23,12]]);
const source = JSON.parse(fs.readFileSync(__dirname+'/source.json','utf8'));
const prefix = source.data.split(',').map(Number);
assert.deepEqual(terms.slice(0,prefix.length).map(t=>t.least_coordinate),prefix);
const result = {
  verified: true,
  method: 'Exhaustive integer enumeration of both coordinates and all represented sums through 676',
  conjecture: 'The least coordinates between consecutive zero terms of A229140 are pairwise distinct',
  left_zero: left,
  first_witness: first,
  second_witness: second,
  right_zero: right,
  full_block: terms.filter(t=>625<=t.sum && t.sum<=676),
  oeis_prefix_verified: prefix.length,
  novelty: 'Independently reproduced in this session, already publicly refuted by trureturing',
  prior_source: 'https://www.trureturing.org/research/oeis-a229140-stephan-least-coordinate-distinctness-refutation/',
  original_source: 'https://oeis.org/A229140',
  catalogue: 'https://lefttosolve.com/p/oeis-a229140',
  publication: 'No submission made'
};
fs.writeFileSync(__dirname+'/A229140_certificate.json',JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify(result,null,2));
