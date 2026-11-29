# All contribution submissions of 29 November 2026

Riccardo Trezzi submitted seven shorter proofs and two first statement formalizations through the GitHub account Riccardo-Trezzi, with OpenAI Codex assistance. Seven of these requests are additional to the two ellipse and divisor submissions. Each request preserves the earlier mathematical and formal proof credits. Submission does not establish acceptance or discovery priority.

The complete [audit run 46211895024](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/runs/46211895024) passed all 43 Lean proof files and all 26 computational checks on source revision `d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14`. Each submitted proof was compared byte for byte with its audited file. The proposed A375522 statement was also compared byte for byte, and its complete companion disproof passed the exact target guard. A203077 has a complete verified companion and a separately compiled statement whose definitions were compared with that companion. The transitive axioms are limited to `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` dependency.

| Target | Contribution | Previous counted length | Submitted counted length | Request |
| --- | --- | --- | --- | --- |
| oeis-a386539 | Shorter proof | 874 | 450 | [PR 50266](https://github.com/lefttosolve2/open-math-agents/pull/50266) |
| oeis-a255401 | Shorter proof | 1024 | 821 | [PR 50365](https://github.com/lefttosolve2/open-math-agents/pull/50365) |
| oeis-a386538 | Shorter proof | 830 | 470 | [PR 52358](https://github.com/lefttosolve2/open-math-agents/pull/52358) |
| Erdos1074.erdos_1074.variants.PillaiPrimes_init | Shorter proof | 1036 | 720 | [PR 52466](https://github.com/lefttosolve2/open-math-agents/pull/52466) |
| oeis-a098664 | Shorter proof | 1563 | 1136 | [PR 52666](https://github.com/lefttosolve2/open-math-agents/pull/52666) |
| oeis-a375522 | First formal statement with verified companion disproof | Not applicable | Not applicable | [PR 52511](https://github.com/lefttosolve2/open-math-agents/pull/52511) |
| oeis-a229140 | Shorter proof | 3876 | 2012 | [PR 52898](https://github.com/lefttosolve2/open-math-agents/pull/52898) |
| oeis-a203077 | First formal statement with verified companion disproof | Not applicable | Not applicable | [PR 53222](https://github.com/lefttosolve2/open-math-agents/pull/53222) |
| Erdos359.erdos_359.variants.isGoodFor_1_low_values | Shorter proof | 1360 | 1233 | [PR 53267](https://github.com/lefttosolve2/open-math-agents/pull/53267) |

The A229140 proof now covers the exact sequence statement in the registry. Symbolic predecessor counts identify the witness indices, so an exhaustive enumeration of every preceding sum of two squares is unnecessary. The prior witness from trureturing, the formal statement by luciusacarr, the earlier pending proof in PR 35534 and SulkBash’s accepted proof in PR 44243 remain credited.

The A375522 submission formalizes the prime multiplier version specified by the OEIS programs and A375781. The discrepancy in the A375522 title is explicitly presented for human review. The linked companion proves minimality of the greedy rule and the exact counterexample at index 42. The statement must be reviewed and merged before a separate proof submission can be accepted.

A203077 refutes the proposed uniform displacement bound of six. Lean proves a(11917) = 11925, proves the first violation, and proves that the greedy sequence exists for every positive index. This does not settle the separate asymptotic comment or any larger uniform bound. The proposed statement is [PR 53222](https://github.com/lefttosolve2/open-math-agents/pull/53222), with the [complete disproof](../Lean/Full/A203077.lean) linked for review. As with A375522, human review and merge of the statement precedes the separate proof request.

The remaining archive entries were individually reviewed against the current registry. The following table records all 20 complete mathematical claims and the two groups of partial results. A finite check, arithmetic equality or numerical analytic certificate is identified at its actual scope.

| Entry | Mathematical result | Available verification | Registry action or remaining requirement |
| --- | --- | --- | --- |
| A386539 | Huber ellipse conjecture, false | Exact registry target verified in Lean | [PR 50266](https://github.com/lefttosolve2/open-math-agents/pull/50266) submitted, acceptance pending |
| A255401 | Krizek divisor bound, false | Exact registry target verified in Lean | [PR 50365](https://github.com/lefttosolve2/open-math-agents/pull/50365) submitted, acceptance pending |
| A386538 | Huber circle conjecture, false | Exact registry target verified in Lean | [PR 52358](https://github.com/lefttosolve2/open-math-agents/pull/52358) submitted, acceptance pending |
| Erdos1074 PillaiPrimes_init | First six Pillai primes, true | Exact registry target verified in Lean | [PR 52466](https://github.com/lefttosolve2/open-math-agents/pull/52466) submitted, acceptance pending |
| A098664 | Mathar recurrence, true | Exact registry target verified in Lean | [PR 52666](https://github.com/lefttosolve2/open-math-agents/pull/52666) submitted, acceptance pending |
| A229140 | Stephan distinctness conjecture, false | Exact registry target verified in Lean | [PR 52898](https://github.com/lefttosolve2/open-math-agents/pull/52898) submitted, acceptance pending |
| Erdos359 initial values | First eight terms of a 1 good sequence, true | Exact registry target verified in Lean | [PR 53267](https://github.com/lefttosolve2/open-math-agents/pull/53267) submitted, acceptance pending |
| A375522 | Sigrist and Sloane prime greedy conjecture, false | Complete proposed statement and companion disproof verified | [PR 52511](https://github.com/lefttosolve2/open-math-agents/pull/52511) submitted, acceptance pending; human statement review precedes the separate proof submission |
| Erdos1074 EHSNumbers_init | First seven EHS numbers, true | Complete Lean target verified | Existing archive proof is longer than the accepted proof and the better pending PR 48418 |
| Gowers and Long n = 4 | Maximum length of a 2 increasing sequence of triples, true | Complete Lean target verified | Existing archive proof is longer than the currently accepted 1253 character proof |
| A086551 conjecture 2 | Murthy primality conjecture, false | Exact computational minimality check at n = 17 | David Wasserman recorded this witness in 2005, and the registry already has a shorter disproof |
| A263427 k = 8 | Sun distinctness conjecture, false | Exact prime counts and integer equalities verified | A full Lean bridge to the indexed prime definition is still required |
| A260577 | Shevelev divisibility majority conjecture, false | Two exact factorization and counting computations | The full sequence prefix and counting argument have no Lean proof in this archive |
| A322859 permuted coefficients | Farrokhi irreducibility under coefficient permutations, false | Exact polynomial certificate and Lean evaluation | The current registry statement omits the permutation assertion, so this proof does not refute its target |
| A373650 | Jones residue conjecture, false | Group classification argument and Lean residue equality | The group classification and sequence membership need a complete Lean bridge |
| A046960 | Wu Bessel record recurrence, false | Certified Arb intervals and independent enumerations | No Lean formalization of the analytic Bessel record bounds |
| A046961 | Wu Bessel record recurrence, false | Certified Arb intervals and independent enumerations | No Lean formalization of the analytic Bessel record bounds |
| A046962 | Wu Bessel record recurrence, false | Certified Arb intervals and independent enumerations | No Lean formalization of the analytic Bessel record bounds |
| A046963 | Wu Bessel record recurrence, false | Certified Arb intervals and independent enumerations | No Lean formalization of the analytic Bessel record bounds |
| A069923 | Primes in the indicated short intervals, 50 additional finite cases | Lean verifies n from 251 through 300 | The open registry step is universal for n greater than 250, which these finite certificates do not prove |
| Erdos366 | Consecutive 3 full integers, partial obstructions only | Lean verifies specific construction obstructions | The open registry steps require existential constructions or other implications not established by these lemmas |
| A203077 | OEIS A203077 uniform displacement bound of six, false | Complete proposed statement and companion disproof verified | [PR 53222](https://github.com/lefttosolve2/open-math-agents/pull/53222) submitted, acceptance pending; human statement review precedes the separate proof submission |

Registry status was checked at 2026-11-29T01:53:59.153294+00:00. The [machine readable submission record](../Evidence/submissions_all29.json) includes commits, hashes, lengths and the observed status of each request. Original first solve credit remains with earlier solvers. Attribution from Left to Solve depends on its own acceptance and merge process.
