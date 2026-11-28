# Sources and attribution

The Erdős and combinatorics targets import declarations from Google DeepMind’s [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The local Lean toolchain is 4.33.1 and the pinned mathlib revision is 0df444a360eaa60ab8c11dca51a86af692955474.

The two OEIS Lean statement files preserve their upstream credits to JeremyDevs (A098664) and Alienchisel (A255401). They can be compared directly with the [Left to Solve registry](https://github.com/lefttosolve2/open-math-agents/tree/main/statements). The declaration in each statement file specifies a proposition. The proofs are audited separately for transitive axioms.

OEIS sequences and data are credited to their individual authors and The OEIS Foundation Inc. under [CC BY-SA 4.0](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement). The four term lists in Computations/bessel are excerpts from A046960, A046961, A046962 and A046963. The other reference tables are the OEIS b-files for [A260577](https://oeis.org/A260577/b260577.txt) and [A322859](https://oeis.org/A322859/b322859.txt). The source notes record the original mathematical claims and historical search dates. Consult the dated audit in README for subsequent changes to the registry.

The four finite warmup scripts use earlier proofs by Slayzkami (both Erdős 1074 variants), carl2sheriff (Erdős 359) and Genbox (the triple problem). Independent kernel checking verifies the scripts. Registry attribution belongs to the corresponding merged submissions.
