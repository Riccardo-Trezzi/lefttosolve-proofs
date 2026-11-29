---
title: "Reproduced finite results and the scope of additional formal certificates"
author: "Riccardo Trezzi"
date: "29 November 2026 · Version 1 · Research preprint"
lang: en-GB
---

# Abstract

We document three reproduced results and two groups of partial formal progress. The reproduced assertions concern the first seven EHS numbers, the maximum length of a 2-increasing sequence of triples with coordinates at most four, and Wasserman's earlier counterexample for A086551. Additional Lean certificates verify fifty cases of A069923 and obstructions within constructions for Erdős problem 366. The universal open questions remain outside these finite and conditional results.

# First seven EHS numbers

An EHS number is an integer $m\geq1$ such that some prime divisor $p$ of $m!+1$ satisfies $p\not\equiv1\pmod m$. The first seven are

$$8,9,13,14,15,16,17.$$

For these values, witnesses $p$ are respectively $61,71,83,23,59,61,661$. For the other integers below 18, factorization of $m!+1$ shows that every prime factor is congruent to one modulo $m$, with the cases zero and one handled directly by the definition. The [Lean proof](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Targets/Erdos1074.erdos_1074.variants.EHSNumbers_init.lean) supplies all factorizations, primality checks and predecessor counts. It reproduces Slayzkami's earlier result and has no first proof claim.

# A finite Gowers and Long problem

Call a sequence of triples 2-increasing when every later triple exceeds every earlier triple in at least two coordinates. With coordinates in $\{1,2,3,4\}$, the maximum length is eight. An attaining sequence is

$$
\begin{gathered}
(1,1,1),(1,2,2),(2,1,3),(2,2,4),\\
(3,3,1),(3,4,2),(4,3,3),(4,4,4).
\end{gathered}
$$

For the upper bound, enumerate the 64 possible triples. For each possible first triple, retain only candidates exceeding it in two coordinates and recur. The soundness lemma `OMAMaxLen4Aux.noSeq_spec` shows that a successful exclusion at depth nine rules out a sequence of length nine. `noSeq_nine` checks that finite exclusion in Lean; `ex_inc` and `ex_range` validate the attaining sequence. The [formal proof](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Targets/Arxiv.1609.08688.maximalLength_four.lean) is based on Genbox's earlier proof and establishes this finite instance.

# Wasserman's counterexample for A086551

Let $a(n)$ be the least $k\geq2$ with $\tau(k)=n\tau(k-1)$. At $n=17$, the value is $a(17)=983040$, and

$$983040=2^{16}\cdot3\cdot5,\qquad983039=241\cdot4079.$$

The divisor counts are 68 and four, giving ratio seventeen. To establish minimality, observe that $17\mid\tau(k)$ forces some prime exponent $e$ in $k$ to satisfy $17\mid e+1$. For $k\leq983040$, the prime base must be two and the exponent exactly sixteen, since $3^{16}>983040$ and $2^{33}>983040$. Thus only $k=65536m$ for odd $m\leq15$ need checking.

For $m=1,3,5,7,9,11,13,15$, the respective divisor counts of $k$ are $17,34,34,34,51,34,34,68$, and those of $k-1$ are $16,4,4,8,8,16,12,4$. Only $m=15$ works. [The exact verifier](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Computations/A086551/verify_a086551.py) supplies the factorizations and also offers an exhaustive divisor sieve. This reproduces the counterexample credited in OEIS to David Wasserman on 24 March 2005. The release contains no complete Lean proof of this result.

# Additional partial certificates

For A069923, [the formal certificates](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Partial/A069923/Certificates251_300_upstream_tail_sieve_minimal.lean) establish a prime in $[2^n,2^n+p_n]$ for each of the fifty integers $251\leq n\leq300$. These are finite instances of the conjecture. They do not establish the assertion for every larger $n$.

For Erdős 366, one [formal obstruction](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Partial/Erdos366/PellModularObstruction.lean) concerns the orbit $X_0=1,Y_0=0$, $X_{n+1}=3X_n+8Y_n$, $Y_{n+1}=X_n+3Y_n$. Simultaneous 3-fullness of $8Y_n^2$ and $X_n^2$ forces $15\mid n$. The archive contains further obstruction lemmas for specified constructions. These results establish no pair of consecutive positive 3-full integers and are not counted as solutions of the existential problem.

# Counting contributions

Across the companion papers, the archive documents twenty complete mathematical assertions or finite statements, comprising five true assertions and fifteen refuted assertions. Seven are accepted proof simplifications, three are reproductions, and ten counterexamples have unestablished historical priority. The four Bessel entries count as four separate assertions. The partial A069923 and Erdős 366 results are recorded in addition to those twenty. This count measures distinct claims rather than the number of programs, witnesses or lemma declarations.

# Attribution and reproducibility

Riccardo Trezzi directed this investigation and is responsible for this preprint. OpenAI Codex assisted with computation, proof formalization and exposition. The original problem authors and earlier solvers are credited below. This version has not received independent mathematical peer review. A public deposit records the contribution and its date; discovery priority remains subject to the earlier literature.

The accompanying repository contains the exact programs and formal proofs. Its successful [verification run](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/runs/46211895024) checked 43 Lean files and 26 computational tasks at source revision `d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14`. Every audited Lean theorem uses at most `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` dependency. This collection-wide count does not make every result in every paper a complete Lean theorem. The verification section states the scope of this particular paper.

# Sources

[OEIS A086551](https://oeis.org/A086551), [OEIS A069923](https://oeis.org/A069923), [Erdős problem 366](https://www.erdosproblems.com/366), and [Gowers and Long's source paper](https://arxiv.org/abs/1609.08688). [Formal Conjectures source revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). [Earlier proof credits](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Sources.md).
