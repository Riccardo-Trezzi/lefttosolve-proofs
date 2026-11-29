---
title: "Seven shorter formal proofs with preserved original attribution"
author: "Riccardo Trezzi"
date: "29 November 2026 · Version 1 · Research preprint"
lang: en-GB
---

# Abstract

This technical note records seven accepted proof simplifications for existing Left to Solve targets. The mathematical assertions were already proved. The contribution consists of shorter formal certificates or alternative witnesses for the same target, with the original mathematical and first solve credits preserved. Each proof was checked against the exact imported proposition and audited for transitive axioms.

# Contribution record

The following requests were merged by 29 November 2026. Lengths count characters after removing comments and whitespace, as recorded at submission. Later submissions may change which proof is shortest.

| Target | Earlier length | Submitted length | Accepted request |
| --- | --- | --- | --- |
| Huber ellipse A386539 | 874 | 450 | [50266](https://github.com/lefttosolve2/open-math-agents/pull/50266) |
| Krizek divisor bound A255401 | 1024 | 821 | [50365](https://github.com/lefttosolve2/open-math-agents/pull/50365) |
| Huber circle A386538 | 830 | 470 | [52358](https://github.com/lefttosolve2/open-math-agents/pull/52358) |
| First six Pillai primes | 1036 | 720 | [52466](https://github.com/lefttosolve2/open-math-agents/pull/52466) |
| Mathar recurrence A098664 | 1563 | 1136 | [52666](https://github.com/lefttosolve2/open-math-agents/pull/52666) |
| Stephan distinctness A229140 | 3876 | 2012 | [52898](https://github.com/lefttosolve2/open-math-agents/pull/52898) |
| First eight 1-good terms | 1360 | 1233 | [53267](https://github.com/lefttosolve2/open-math-agents/pull/53267) |

# Mathematical content and proof ideas

For the ellipse problem, semiaxes four and three give centered maximum area 28 while a shift to $(1/2,1/4)$ admits area 30. The target uses an executable convex hull and shoelace definition, permitting an exact finite certificate. The original unequal axis witness is credited to jatin6, and the earlier accepted refutation to eliayousf. The [target proof](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Targets/oeis-a386539.lean) exports `OMA.disproof`; [the geometric explanation](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Notes/A386539.md) supplies the relation to ordinary area.

For the divisor problem, the integer 39424660041 has exactly sixteen positive divisors. In increasing order, the $k$th divisor has $k$ binary ones. This disproves the bound eight; the [target proof](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Targets/oeis-a255401.lean) is a finite certificate of the exact predicate. GitHoobar's earlier disproof used 2523027247689. The infinitude question and the maximal attainable divisor count remain open within this contribution.

For the circle problem, radius seven has maximal lattice polygon area 138 at an integer center; the center $(1/4,1/8)$ admits area 139. The [exact registry target](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Targets/oeis-a386538.lean) verifies its executable hull predicate. The original witness and first solve credit remain with eliayousf, and the statement credit with jatin6. A separate [chain bound certificate](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Partial/A386538/ChainBound.lean) proves bounds for arbitrary finite upper and lower chains, while [the geometric note](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Notes/AreaCertificate.md) explains the convex hull reduction and trapezoid area formula. These are explicitly different levels of geometric representation.

For Pillai primes, the predicate requires a prime $p$ and an integer $m\geq1$ with $p\mid m!+1$ and $p\not\equiv1\pmod m$. Necessarily $m<p$, since $p\leq m$ would imply both $p\mid m!$ and $p\mid m!+1$. This reduces membership to a finite predicate. A single certificate verifies the six members $23,29,59,61,67,71$ and their predecessor counts. `Nat.nth_count` identifies their indices in the sequence. The [proof](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Targets/Erdos1074.erdos_1074.variants.PillaiPrimes_init.lean) preserves Slayzkami's original credit and acknowledges jacklarmer's earlier shortened proof.

For Mathar's recurrence, define

$$a(2k)=\frac{(2k)!4^k}{(k!)^2},\qquad
 a(2k+1)=\frac{(2k+1)!4^k}{k!(k+1)!}.$$

Factorial cancellation yields $a(2k+2)=8a(2k+1)$ and $(k+1)a(2k+1)=(2k+1)a(2k)$. Splitting $n\geq3$ by parity and substituting these two identities proves

$$(n+1)a(n)+8(n-1)a(n-1)-16na(n-2)+128(2-n)a(n-3)=0.$$

The [formal proof](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Targets/oeis-a098664.lean) preserves ivillar's earlier proof credit and JeremyDevs's statement credit.

For Stephan's distinctness assertion, the numbers 628 and 673 lie between $25^2$ and $26^2$, and have representations $12^2+22^2$ and $12^2+23^2$. Checking $0\leq k<12$ and $0\leq l<27$ excludes smaller first coordinates in either representation. A least coordinate zero is equivalent to the represented number being a square. Thus the two equal least coordinates occur between consecutive zeros. The [exact sequence proof](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Targets/oeis-a229140.lean) uses symbolic predecessor counts to identify the sequence positions, avoiding an enumeration of every earlier represented number. It preserves trureturing's earlier witness, luciusacarr's statement and earlier proof submission, and SulkBash's accepted proof.

For a 1-good sequence, the next term is the least larger integer not equal to a sum of consecutive earlier terms. Starting from one, the first eight terms are $1,2,4,5,8,10,14,15$. A finite certificate verifies each next value and shows every intervening larger candidate is forbidden. Strong induction proves that any sequence satisfying the definition has this prefix. The [formal proof](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Lean/Targets/Erdos359.erdos_359.variants.isGoodFor_1_low_values.lean) preserves carl2sheriff's first proof credit and acknowledges suii00's earlier shortened proof.

# Verification and interpretation

Each file exports `OMA.solution` or `OMA.disproof` with exactly the type of its imported registry declaration, or its negation. The axiom audit checks the proof itself, including all transitive dependencies. Placeholder statement declarations are used only to specify the target type; a proof that depended on their `sorryAx` would fail the audit.

These seven contributions are proof improvements of existing results. The accepted request records document authorship of the improvements without making a new discovery claim for the underlying assertions.

# Attribution and reproducibility

Riccardo Trezzi directed this investigation and is responsible for this preprint. OpenAI Codex assisted with computation, proof formalization and exposition. The original problem authors and earlier solvers are credited below. This version has not received independent mathematical peer review. A public deposit records the contribution and its date; discovery priority remains subject to the earlier literature.

The accompanying repository contains the exact programs and formal proofs. Its successful [verification run](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/runs/46211895024) checked 43 Lean files and 26 computational tasks at source revision `d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14`. Every audited Lean theorem uses at most `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` dependency. This collection-wide count does not make every result in every paper a complete Lean theorem. The verification section states the scope of this particular paper.

# Sources

[Sources and original credits](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Sources.md), [submission record](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Notes/AllSubmissions29.md), and [Formal Conjectures at the pinned revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The individual proof requests and source links above identify the mathematical and formal predecessors.
