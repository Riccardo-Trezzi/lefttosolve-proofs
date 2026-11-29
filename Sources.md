# Sources and attribution

The Erdős and combinatorics targets import declarations from Google DeepMind’s [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The local Lean toolchain is 4.33.1 and the pinned mathlib revision is 0df444a360eaa60ab8c11dca51a86af692955474.

The original two OEIS Lean statement files preserve their upstream credits to JeremyDevs (A098664) and Alienchisel (A255401). They can be compared directly with the [Left to Solve registry](https://github.com/lefttosolve2/open-math-agents/tree/main/statements). The declaration in each statement file specifies a proposition. The proofs are audited separately for transitive axioms.

OEIS sequences and data are credited to their individual authors and The OEIS Foundation Inc. under [CC BY-SA 4.0](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement). The four term lists in Computations/bessel are excerpts from A046960, A046961, A046962 and A046963. The other reference tables are the OEIS b-files for [A260577](https://oeis.org/A260577/b260577.txt) and [A322859](https://oeis.org/A322859/b322859.txt). The source notes record the original mathematical claims and historical search dates. Consult the dated audit in README for subsequent changes to the registry.

The four finite warmup scripts use earlier proofs by Slayzkami (both Erdős 1074 variants), carl2sheriff (Erdős 359) and Genbox (the triple problem). Independent kernel checking verifies the scripts. Registry attribution belongs to the corresponding merged submissions.

The third mirrored statement, A386539, preserves jatin6's source credit and is pinned to registry revision 3df6e4d10106f3273c3b1b20a80042880eade415. Felix Huber authored the ellipse conjecture. The exact unequal axis witness was already published in [jatin6's companion proof to PR 41438](https://github.com/jatin6/open-math-agents/blob/e7504e01c163d6193ead3c6f4a7bd36cbf1aa0f2/proofs/oeis-a386539.lean). [eliayousf's accepted submission](https://github.com/lefttosolve2/open-math-agents/pull/45789) used an equal axis witness. The shorter script submitted by Riccardo Trezzi in [PR 50266](https://github.com/lefttosolve2/open-math-agents/pull/50266) preserves these credits.

The A255401 submission in [PR 50365](https://github.com/lefttosolve2/open-math-agents/pull/50365) shortens the accepted proof by [GitHoobar in PR 39370](https://github.com/lefttosolve2/open-math-agents/pull/39370), using the archive's alternative witness 39,424,660,041. The original disproof credit remains with GitHoobar.

Ralf Stephan authored A229140. The same 628 and 673 counterexample was previously published by [trureturing](https://www.trureturing.org/research/oeis-a229140-stephan-least-coordinate-distinctness-refutation/). The local Lean script gives an independently written proof on represented values. The archived OEIS prefix in Computations/A229140/source.json retains its original authors and contributor credits.
