# Results checked on 29 November 2026

The collection settles 19 distinct mathematical claims, comprising five true statements and fourteen false conjectures. The count includes earlier results reproduced by these proofs. Multiple witnesses to one conjecture count once. Finite and conditional progress on A069923 and Erdős 366 is additional to that count.

The latest additions are Felix Huber's ellipse conjecture A386539 and Ralf Stephan's distinctness conjecture A229140, both false. Their counterexamples have previous public records, which the notes credit. A386539 is a second, related catalogue statement whose universal assertion was already refuted by the circle example. A229140 has a complete Lean refutation in the represented value formulation, with sequence indices reconstructed separately. [Ellipse note](A386539.md) · [Distinctness note](A229140.md).

## False conjectures

| Named claim | Counterexample | Verification |
| --- | --- | --- |
| Felix Huber's ellipse conjecture, A386539 | Semiaxes four and three, area 28 at integer centers and area 30 at (1/2,1/4). | Exact Lean negation of the catalogue statement, with executable hull area and a written geometric interpretation. Prior equal axis refutation credited. [Proof](A386539.md). |
| Ralf Stephan's least coordinate distinctness conjecture, A229140 | 628 and 673 both have least first coordinate 12, between consecutive squares 625 and 676. | Complete Lean refutation on represented values and three exact sequence reconstructions. Earlier trureturing refutation credited. [Proof](A229140.md). |
| Felix Huber's conjecture on lattice polygons, A386538 | Radius seven, area 138 at integer centers and area 139 at (1/4,1/8). Radius twelve gives 424 and 425. | Lean for arbitrary boundary chains and exact witnesses, with the written geometric bridge. [Proof](AreaCertificate.md). |
| Zhi Wei Sun's distinct prime ratio conjecture, A263427, k = 8 | 70116687/4124511 = 70117707/4124571 = 17. | Exact prime counting, independent sieves and Lean integer equalities. [Proof](A263427.md). |
| Vladimir Shevelev's conjecture on multiples of three, A260577 | 19355721 multiples and 19355722 other terms in the prefix of length 38711443. | Two independent exact algorithms. [Proof](A260577.md). |
| Jaroslav Krizek's maximum of eight divisors, A255401 | 39424660041 has sixteen divisors with increasing binary weights 1 through 16. | Complete Lean proof. GitHoobar's accepted disproof uses a different witness. [Proof](../Lean/Targets/oeis-a255401.lean). |
| Farrokhi's irreducibility assertion for arbitrary coefficient permutations, A322859 | At n = 12 a permutation gives root −2. | Exact enumeration and polynomial division, with Lean root evaluation. The original coefficient order is a separate claim. [Proof](A322859.md). |
| Rémy Sigrist and N. J. A. Sloane's gap conjecture, A375522, using the successive primes | At n = 42 the reduced denominator minus numerator is 5. | Complete Lean refutation and four independent exact computations. [Proof](../Lean/Full/A375522.lean). |
| Robin Jones's assertion avoiding residue −2 modulo every prime greater than three, A373650 | The term 72 gives −2 modulo 37. | Finite group classification, exact arithmetic and Lean residue equality. [Proof](A373650.md). |
| Chai Wah Wu's recurrence for A046960 | At n = 46, predicted 26442 and actual 129725. | Certified Arb intervals at 128 and 256 bits. [Proof](bessel.md). |
| Chai Wah Wu's recurrence for A046961 | At n = 45, predicted 26453 and actual 26431. | Certified Arb intervals at 128 and 256 bits. [Proof](bessel.md). |
| Chai Wah Wu's recurrence for A046962 | At n = 89, predicted 26442 and actual 234428. | Certified Arb intervals at 128 and 256 bits. [Proof](bessel.md). |
| Chai Wah Wu's recurrence for A046963 | At n = 83, predicted 26098 and actual 26431. | Certified Arb intervals at 128 and 256 bits. [Proof](bessel.md). |
| Amarnath Murthy's second conjecture, A086551 | a(17) − 1 = 983039 = 241 × 4079. | Exact minimality check, reproducing David Wasserman's 2005 counterexample. [Proof](A086551.md). |

## True statements

These five statements already had proofs. Each supplied Lean script has been independently compiled and its audited declarations checked for transitive axioms.

| Statement | Result | Lean source |
| --- | --- | --- |
| Mathar's recurrence for A098664 | Holds for every n ≥ 3. | [Proof](../Lean/Targets/oeis-a098664.lean). |
| First six Pillai primes in the finite variant of Erdős 1074 | 23, 29, 59, 61, 67, 71. | [Proof](../Lean/Targets/Erdos1074.erdos_1074.variants.PillaiPrimes_init.lean). |
| First seven Erdős–Hardy–Subbarao numbers in the finite variant of Erdős 1074 | 8, 9, 13, 14, 15, 16, 17. | [Proof](../Lean/Targets/Erdos1074.erdos_1074.variants.EHSNumbers_init.lean). |
| Initial terms of every 1-good sequence in Erdős 359 | 1, 2, 4, 5, 8, 10, 14, 15. | [Proof](../Lean/Targets/Erdos359.erdos_359.variants.isGoodFor_1_low_values.lean). |
| Gowers–Long triples problem with coordinates in {1,2,3,4} | Maximum length eight, requiring every later triple to exceed each earlier triple in at least two coordinates. | [Proof](../Lean/Targets/Arxiv.1609.08688.maximalLength_four.lean). |

Historical priority of the counterexamples beyond the recorded predecessors remains unestablished. The personal repository and its successful verification runs are independent of acceptance by the Left to Solve registry.
