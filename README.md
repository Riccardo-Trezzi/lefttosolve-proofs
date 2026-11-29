# Left to Solve proofs and counterexamples

Research by Riccardo Trezzi with OpenAI Codex. This repository records the mathematical statements, the source of each proof, and the evidence for exactly what was checked. It includes seven Lean proofs of exact catalogue targets, complete formal refutations of the prime greedy sum conjecture in A375522 and the represented value formulation of A229140, finite results for two further problems, arithmetic certificates, and reproducible computational counterexamples. Independent proof scripts and alternative witnesses can prove an already credited result.

**Geometry highlight.** A polygon with integer vertices in a disk of radius 7 has maximum area 138 when the center has integer coordinates. Moving the center to (1/4, 1/8) permits area 139. A second counterexample at radius 12 increases the area from 424 to 425. [Illustrated proof and Lean certificate](Notes/AreaCertificate.md).

## Verified release of 29 November 2026

[GitHub Actions run 46206963532](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/runs/46206963532) passed both jobs on [source revision e6ed09c](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/commit/e6ed09cc4b16bc22f28b5bcb930f829992e9043c). All 39 Lean proof files compiled, including the exact shortened A386539 and A255401 files submitted to the registry. The [Lean report](Evidence/lean.json) records each input SHA256, the pinned toolchain and the actual transitive axiom reports. All 26 [computational checks](Evidence/computations-ci.json) passed. Every audited declaration uses at most `propext`, `Classical.choice` and `Quot.sound`, with no dependency on `sorryAx`.

The archive now settles 19 distinct catalogue claims or finite statements, comprising five true statements and fourteen false conjectures, including results with known predecessors. The circle and ellipse conjectures are counted separately as related catalogue entries. This is not a count of new discoveries. Finite or conditional progress on A069923 and Erdős 366 is additional. [Named results and exact scope](Notes/Results.md).

A386539 is checked against the exact registry target, which defines area through an executable hull and shoelace algorithm. The general geometric interpretation is explained in the [ellipse note](Notes/A386539.md). A229140 has a complete Lean proof on represented integer values, while the sequence indices are independently reconstructed computationally. The [distinctness note](Notes/A229140.md) identifies that formalization boundary and credits the prior trureturing result. [Additional X drafts](Notes/XUpdates29.md).


Two shorter proofs were submitted under the GitHub account Riccardo-Trezzi, with [A386539 in PR 50266](https://github.com/lefttosolve2/open-math-agents/pull/50266) and [A255401 in PR 50365](https://github.com/lefttosolve2/open-math-agents/pull/50365). Their exact contents passed this independent audit. Registry acceptance and public attribution are tracked in the [submission record](Notes/Submissions29.md).

## Lean targets

| Catalogue target | What the proof establishes | Existing public record |
| --- | --- | --- |
| OEIS A386539 | With semiaxes 4 and 3, the shifted center permits area 30 against centered area 28. The exact catalogue target uses an executable hull and shoelace definition. | [jatin6's prior unequal axis witness](https://github.com/jatin6/open-math-agents/blob/e7504e01c163d6193ead3c6f4a7bd36cbf1aa0f2/proofs/oeis-a386539.lean) and [eliayousf's accepted equal axis refutation](https://github.com/lefttosolve2/open-math-agents/pull/45789). [Scope and geometric proof](Notes/A386539.md). |
| OEIS A255401 | The integer 39,424,660,041 has sixteen divisors. In increasing order, divisor number k has exactly k ones in binary. This refutes the proposed maximum of eight. Infinitude and the largest attainable divisor count remain undecided by the proof. | GitHoobar’s [accepted disproof](https://github.com/lefttosolve2/open-math-agents/pull/39370) uses 2,523,027,247,689. |
| OEIS A098664 | Mathar’s recurrence holds for every natural n ≥ 3. The proof uses two adjacent-term identities for the even and odd factorial formulas. | [ivillar’s accepted proof](https://github.com/lefttosolve2/open-math-agents/pull/34107). |
| Erdős 1074, Pillai primes | The first six are 23, 29, 59, 61, 67 and 71. | Shorter proof of [Slayzkami’s result](https://github.com/lefttosolve2/open-math-agents/pull/2). |
| Erdős 1074, EHS numbers | The first seven are 8, 9, 13, 14, 15, 16 and 17. | Shorter proof of [Slayzkami’s result](https://github.com/lefttosolve2/open-math-agents/pull/1). |
| Erdős 359, initial terms of a 1-good sequence | Its first eight terms are 1, 2, 4, 5, 8, 10, 14 and 15. | Shorter proof of [carl2sheriff’s result](https://github.com/lefttosolve2/open-math-agents/pull/48). |
| 2-increasing triples | For triples with coordinates in {1,2,3,4}, the longest sequence in which every later triple exceeds each earlier one in at least two coordinates has length eight. | Shorter proof based on [Genbox’s result](https://github.com/lefttosolve2/open-math-agents/pull/396). |

The exact target files are in [Lean/Targets](Lean/Targets). Three locally mirrored statement modules preserve upstream’s placeholder declaration. Each exported proof is checked against the type of the statement, and its transitive axiom report is required to use at most `propext`, `Classical.choice` and `Quot.sound`. A dependency on the placeholder fails this test. The personal archive and its CI are independent of acceptance by the Left to Solve registry.

## Counterexamples and their scope

| OEIS entry | Witness and conclusion | Evidence |
| --- | --- | --- |
| A386539 | Semiaxes 4 and 3, integer center maximum 28, center (1/2,1/4) permits area 30. | Exact Lean negation of the catalogue statement, two exact computations and an illustrated geometric argument. [Note](Notes/A386539.md). |
| A229140 | The least first coordinate is 12 for both 628 and 673, between consecutive squares 625 and 676. | Complete Lean refutation in the represented value formulation and three exact sequence reconstructions. Sequence indices are checked computationally. The prior trureturing refutation is credited. [Note](Notes/A229140.md). |
| A046960, A046961, A046962, A046963 | Four proposed record-index recurrences fail at indices 46, 45, 89 and 83 respectively. The actual indices of the Bessel records are 129725, 26431, 234428 and 26431, against recurrence predictions 26442, 26453, 26442 and 26098. | Two enumerations, plus certified Arb intervals at 128 and 256 bits. The analytic bounds have no Lean proof in this release. |
| A255401 | Six explicit sixteen-divisor witnesses across three original computations. Multiple witnesses refute the same bound. | The complete Lean target above covers 39,424,660,041. The other original witnesses have exact integer checks. |
| A260577 | The first 38,711,443 terms include 19,355,721 multiples of three and 19,355,722 other terms. The last term is 93,902,375. | Segmented factorization and an additional linear sieve. |
| A263427 | For k = 8 the two prime indices 4,124,503 and 4,124,563 both give (prime(p)+8)/(p+8) = 17. The five other values of k have separate assertions. | Prime sieves, independent prime counts and Lean integer equalities. |
| A322859 | Permuting the first twelve coefficients gives a polynomial with root −2, so x+2 divides it. The original coefficient order is a separate assertion. | Exact polynomial division, coefficient table and enumeration, plus Lean evaluation. The registry’s current formal target omits the assertion about permuted coefficients. |
| A373650 | The known term 72 and the prime 37 give residue 35 = 37−2. | Group classification argument for orders 73 through 76, arithmetic checks and a Lean residue equality. |
| A375522 | At step 42 the reduced denominator minus numerator is 5. | [Complete Lean refutation](Lean/Full/A375522.lean) from the prime greedy recurrence, plus four independent exact modular calculations. The proof includes the minimality of each greedy choice, the prime prefix and the reduced fraction calculation. The interpretation using the nth prime follows the author’s examples and seminar. [Mathematical note](Notes/A375522Formal.md). |
| A386538 | At radius 7 the maximal area with lattice center is 138. Center (1/4, 1/8) admits a lattice polygon of area 139. At radius 12 the corresponding figures are 424 and 425 with center (3/10, 0). | Lean proves the sharp upper bounds for arbitrary upper and lower polygonal chains at every integer center, and verifies attaining polygons and the strictly larger shifted examples at both radii. The illustrated note gives the geometric reduction and the area formula. |
| A086551 | At n = 17, the least k is 983040 and k−1 = 241 × 4079. | An exhaustive integer check proves minimality. This reproduces David Wasserman’s counterexample recorded in the OEIS in 2005. |

The ten entries in the original numerical archive include A255401 and the four Bessel entries. A386538 and A086551 were recovered separately. Counts should refer to distinct claims, never to the number of witnesses, programs or theorem declarations.

## Partial theorems

For **A069923** the largest finite certificate here proves, for each of the 50 integers n from 251 through 300, that the closed interval from 2ⁿ to 2ⁿ plus the nth prime contains a prime. The file uses the upstream definition and 1,292 recursive primality certificates. The universal assertion remains open in this audit. See [Lean files](Lean/Partial/A069923).

For **Erdős 366** the files establish obstructions within particular constructions. For example, in the Pell orbit X₀ = 1, Y₀ = 0 with Xₙ₊₁ = 3Xₙ + 8Yₙ and Yₙ₊₁ = Xₙ + 3Yₙ, simultaneous 3-fullness of 8Yₙ² and Xₙ² forces 15 to divide n. The existence of consecutive positive 3-full integers remains undecided. See [Lean files](Lean/Partial/Erdos366).

## Reproduction

The public [verification runs](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/workflows/verify.yml) compile individual proofs with Lean 4.33.1 and perform the computational checks. Each successful Lean audit produces a machine-readable file with input hashes and actual axiom reports.

For local Lean reproduction, install the version in `lean-toolchain`, check out [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) at that revision, run `lake exe cache get` in the checkout, then `python3 verify_lean.py /path/to/formal-conjectures` in this repository. For the independent computations install the pinned Python requirements, use Node.js for the second divisor enumerator, and run `python3 Computations/verify_all.py`. PowerShell enables the independent linear sieve and coefficient enumeration. The archived research notes are in [Notes](Notes). [Sources and attribution](Sources.md).
