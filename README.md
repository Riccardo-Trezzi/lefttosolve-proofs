# Left to Solve proofs and counterexamples

Research by Riccardo Trezzi with OpenAI Codex. This repository records the mathematical statements, the source of each proof, and the evidence for exactly what was checked. It includes nine Lean proofs of existing exact catalogue targets, complete formal refutations of the prime greedy sum conjecture in A375522 and the represented value formulation of A229140, a complete formal refutation of the A203077 displacement bound, finite results for two further problems, arithmetic certificates, and reproducible computational counterexamples. Independent proof scripts and alternative witnesses can prove an already credited result.

**Geometry highlight.** A polygon with integer vertices in a disk of radius 7 has maximum area 138 when the center has integer coordinates. Moving the center to (1/4, 1/8) permits area 139. A second counterexample at radius 12 increases the area from 424 to 425. [Illustrated proof and Lean certificate](Notes/AreaCertificate.md).

## Research preprints and attribution

[Nine research papers with PDF and readable sources](Papers/README.md) now document every complete claim and the additional partial results, with original credits and verification scope. [Current recognition record](Papers/Recognition.md). Seven shorter proof requests and the A375522 statement have been accepted. A375522 subsequently received an accepted registry proof by xor2k, alongside our earlier deposited complete companion. The A203077 statement by Riccardo Trezzi and the subsequent registry proof by npnelson have also been accepted, with attribution of the earlier deposited companion discussed in the [3 December status addendum](Papers/Recognition.md#a203077-status-addendum-of-3-december-2026).

## Verified release of 29 November 2026

[GitHub Actions run 46211895024](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/runs/46211895024) passed all 43 Lean proof files and all 26 computational checks on [source revision d39dbfe](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/commit/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14). The [Lean report](Evidence/lean.json) records exact input hashes and transitive axioms. Every audited theorem uses at most `propext`, `Classical.choice` and `Quot.sound`, with no dependency on `sorryAx`.

Seven shorter proof requests and two first statement requests are now submitted under Riccardo-Trezzi. The [complete submission and eligibility record](Notes/AllSubmissions29.md) links every request, preserves earlier credits and explains the remaining requirements for every other archive result. Registry acceptance remains separate from this audit.

The archive records 20 distinct complete mathematical claims or finite statements, comprising five true statements and fifteen false conjectures, including results with known predecessors. This is a count of claims, without asserting discovery priority. Partial progress on A069923 and Erdős 366 is additional. The exact registry targets for A386538 and A229140 are now formally proved, and A375522 and A203077 have complete companion disproofs, with the current registry status recorded above. A203077 adds the formally verified counterexample a(11917) = 11925 to the proposed displacement bound of six; its asymptotic question remains outside the result.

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

The exact target files are in [Lean/Targets](Lean/Targets). Five locally mirrored upstream statement modules and the proposed A375522 module preserve upstream’s placeholder declaration. Each exported proof is checked against the type of the statement, and its transitive axiom report is required to use at most `propext`, `Classical.choice` and `Quot.sound`. A dependency on the placeholder fails this test. The personal archive and its CI are independent of acceptance by the Left to Solve registry.

## Counterexamples and their scope

| OEIS entry | Witness and conclusion | Evidence |
| --- | --- | --- |
| A386539 | Semiaxes 4 and 3, integer center maximum 28, center (1/2,1/4) permits area 30. | Exact Lean negation of the catalogue statement, two exact computations and an illustrated geometric argument. [Note](Notes/A386539.md). |
| A229140 | The least first coordinate is 12 for both 628 and 673, between consecutive squares 625 and 676. | Complete Lean refutations of both the represented value formulation and the exact registry sequence statement, plus three exact reconstructions of the numerical indices. The prior trureturing refutation is credited. [Note](Notes/A229140.md). |
| A046960, A046961, A046962, A046963 | Four proposed record-index recurrences fail at indices 46, 45, 89 and 83 respectively. The actual indices of the Bessel records are 129725, 26431, 234428 and 26431, against recurrence predictions 26442, 26453, 26442 and 26098. | Two enumerations, plus certified Arb intervals at 128 and 256 bits. The analytic bounds have no Lean proof in this release. |
| A255401 | Six explicit sixteen-divisor witnesses across three original computations. Multiple witnesses refute the same bound. | The complete Lean target above covers 39,424,660,041. The other original witnesses have exact integer checks. |
| A260577 | The first 38,711,443 terms include 19,355,721 multiples of three and 19,355,722 other terms. The last term is 93,902,375. | Segmented factorization and an additional linear sieve. |
| A263427 | For k = 8 the two prime indices 4,124,503 and 4,124,563 both give (prime(p)+8)/(p+8) = 17. The five other values of k have separate assertions. | Prime sieves, independent prime counts and Lean integer equalities. |
| A322859 | Permuting the first twelve coefficients gives a polynomial with root −2, so x+2 divides it. The original coefficient order is a separate assertion. | Exact polynomial division, coefficient table and enumeration, plus Lean evaluation. The registry’s current formal target omits the assertion about permuted coefficients. |
| A373650 | The known term 72 and the prime 37 give residue 35 = 37−2. | Group classification argument for orders 73 through 76, arithmetic checks and a Lean residue equality. |
| A375522 | At step 42 the reduced denominator minus numerator is 5. | [Complete Lean refutation](Lean/Full/A375522.lean) from the prime greedy recurrence, plus four independent exact modular calculations. The proof includes the minimality of each greedy choice, the prime prefix and the reduced fraction calculation. The interpretation using the nth prime follows the author’s examples and seminar. [Mathematical note](Notes/A375522Formal.md). |
| A386538 | At radius 7 the maximal area with lattice center is 138. Center (1/4, 1/8) admits a lattice polygon of area 139. At radius 12 the corresponding figures are 424 and 425 with center (3/10, 0). | Lean proves the sharp upper bounds for arbitrary upper and lower polygonal chains at every integer center, and verifies attaining polygons and the strictly larger shifted examples at both radii. The illustrated note gives the geometric reduction and the area formula. |
| A203077 | The first violation of the proposed displacement bound is a(11917) = 11925, a displacement of +8. | Complete Lean proof of the greedy prefix, its minimality, the first violation and existence of the infinite sequence. [Proof](Lean/Full/A203077.lean), [note](Notes/A203077.md), [accepted statement](https://github.com/lefttosolve2/open-math-agents/pull/52573) and [accepted registry proof](https://github.com/lefttosolve2/open-math-agents/pull/58254). |
| A086551 | At n = 17, the least k is 983040 and k−1 = 241 × 4079. | An exhaustive integer check proves minimality. This reproduces David Wasserman’s counterexample recorded in the OEIS in 2005. |

The ten entries in the original numerical archive include A255401 and the four Bessel entries. A386538 and A086551 were recovered separately. Counts should refer to distinct claims, never to the number of witnesses, programs or theorem declarations.

## Partial theorems

For **A069923** the largest finite certificate here proves, for each of the 50 integers n from 251 through 300, that the closed interval from 2ⁿ to 2ⁿ plus the nth prime contains a prime. The file uses the upstream definition and 1,292 recursive primality certificates. The universal assertion remains open in this audit. See [Lean files](Lean/Partial/A069923).

For **Erdős 366** the files establish obstructions within particular constructions. For example, in the Pell orbit X₀ = 1, Y₀ = 0 with Xₙ₊₁ = 3Xₙ + 8Yₙ and Yₙ₊₁ = Xₙ + 3Yₙ, simultaneous 3-fullness of 8Yₙ² and Xₙ² forces 15 to divide n. The existence of consecutive positive 3-full integers remains undecided. See [Lean files](Lean/Partial/Erdos366).

## Reproduction

The public [verification runs](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/workflows/verify.yml) compile individual proofs with Lean 4.33.1 and perform the computational checks. Each successful Lean audit produces a machine-readable file with input hashes and actual axiom reports.

For local Lean reproduction, install the version in `lean-toolchain`, check out [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) at that revision, run `lake exe cache get` in the checkout, then `python3 verify_lean.py /path/to/formal-conjectures` in this repository. For the independent computations install the pinned Python requirements, use Node.js for the second divisor enumerator, and run `python3 Computations/verify_all.py`. PowerShell enables the independent linear sieve and coefficient enumeration. The archived research notes are in [Notes](Notes). [Sources and attribution](Sources.md).
