# Prepared signed OEIS contributions

These are proposed comments for editorial review. No acceptance or submission is implied. The papers disclose the AI assistance and verification scope. Existing author fields and earlier credits must be preserved.

## A203077

The proposed bound abs(a(n)-n) <= 6 fails first at n = 11917, where a(11917) = 11925. Every earlier positive index satisfies the bound. A complete Lean certificate checks all greedy transitions, minimality and existence of the sequence. This addresses the displacement bound only. Riccardo Trezzi, Nov 29 2026.

Supporting note https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/main/Papers/A203077.md

## A375522

For the prime multiplier version used by the programs and A375781, the reduced denominator minus numerator of the partial sum is 5 at n = 42, providing an additional exception beyond n = 4 and 6. The attached note gives a complete Lean proof and exact modular certificate, and explains the discrepancy between k in the title and prime(k) in the programs. Riccardo Trezzi, Nov 29 2026.

Supporting note https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/main/Papers/A375522.md

## A263427

The distinctness assertion for k = 8 fails at the distinct prime indices p = 4124503 and q = 4124563. The indexed prime values are prime(p) = 70116679 and prime(q) = 70117699, and both (prime(p)+8)/(p+8) and (prime(q)+8)/(q+8) equal 17. Exact prime counts and primality checks are provided. Riccardo Trezzi, Nov 29 2026.

Supporting note https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/main/Papers/A263427.md

## A260577

The conjecture that multiples of 3 are never in the minority among the first x terms for x >= 6 fails first at x = 38711443. That prefix ends at 93902375 and contains 19355721 multiples of 3 and 19355722 other terms. Two independent exact divisor counting programs verify the prefix. The separate density assertion is not settled by this counterexample. Riccardo Trezzi, Nov 29 2026.

Supporting note https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/main/Papers/A260577.md

## A322859

The assertion about arbitrary permutations of the first n coefficients fails at n = 12. In ascending degree order, the coefficient permutation (12,5,2,8,4,11,3,7,10,9,1,6) gives [40738880,52,2,9064,14,4250180,4,1396,500000,62420,1,256], whose polynomial vanishes at -2. Exact enumeration and the factorization by x+2 are provided. The original coefficient order assertion is outside this result. Riccardo Trezzi, Nov 29 2026.

Supporting note https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/main/Papers/A322859.md

## A373650

The proposed exclusion of the residue p-2 for every prime p > 3 fails for the existing term 72 and p = 37, since 72 mod 37 = 35. The group counts for orders 73,74,75,76 are 1,2,3,4. The attached note gives an elementary classification proof. This concerns the universal prime assertion, leaving the separately listed restrictions for smaller primes outside its scope. Riccardo Trezzi, Nov 29 2026.

Supporting note https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/main/Papers/A373650.md

## A046960

The proposed recurrence fails at n = 46. It predicts 26442 after 25022 and 25732, but J_0(26442) is strictly negative. Certified interval arithmetic gives -1.3822666e-7 < J_0(26442) < -1.3822665e-7. The next positive record argument is 129725. Riccardo Trezzi, Nov 29 2026.

Supporting note https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/main/Papers/BesselRecords.md

## A046961

The proposed recurrence fails at n = 45. It predicts 26453 after 25033 and 25743, but Y_0(26453) > Y_0(25743). Certified disjoint intervals are supplied in the linked note. The next record argument is 26431. Riccardo Trezzi, Nov 29 2026.

Supporting note https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/main/Papers/BesselRecords.md

## A046962

The proposed recurrence fails at n = 89. It predicts 26442 after 25732 and 26087, but abs(J_0(26442)) > abs(J_0(26087)). Certified disjoint intervals are supplied in the linked note. The next record argument is 234428. Riccardo Trezzi, Nov 29 2026.

Supporting note https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/main/Papers/BesselRecords.md

## A046963

The proposed recurrence fails at n = 83. It predicts 26098 after 25388 and 25743, but abs(Y_0(26098)) > abs(Y_0(25743)). Certified disjoint intervals are supplied in the linked note. The next record argument is 26431. Riccardo Trezzi, Nov 29 2026.

Supporting note https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/main/Papers/BesselRecords.md
