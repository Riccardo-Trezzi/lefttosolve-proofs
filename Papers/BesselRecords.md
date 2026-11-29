---
title: "Four failures of proposed Bessel record index recurrences"
author: "Riccardo Trezzi"
date: "29 November 2026 · Version 1 · Research preprint"
lang: en-GB
---

# Abstract

Certified interval arithmetic contradicts four proposed affine recurrences for the record indices of $J_0$, $Y_0$, $\lvert J_0\rvert$ and $\lvert Y_0\rvert$ in A046960 through A046963. The minimal certificates require only eight function evaluations and the published starting terms. Exhaustive certified record searches additionally identify the first failures under the record selection interpretation.

# Recurrences and their forced values

The four sequences use nonnegative sequence indices and positive integer arguments of the indicated Bessel functions. The selected function values must be positive and strictly decreasing. The proposed recurrence is $a(n)=2a(n-1)-a(n-2)$ beyond the threshold in the following table.

| Entry | Function | Threshold | Initial pair at the threshold | First failure |
| --- | --- | --- | --- | --- |
| A046960 | $J_0$ | $n>10$ | $a(9)=172,\ a(10)=882$ | 46 |
| A046961 | $Y_0$ | $n>9$ | $a(8)=183,\ a(9)=893$ | 45 |
| A046962 | $\lvert J_0\rvert$ | $n>16$ | $a(15)=172,\ a(16)=527$ | 89 |
| A046963 | $\lvert Y_0\rvert$ | $n>11$ | $a(10)=183,\ a(11)=538$ | 83 |

A recurrence of this form makes successive differences constant. Induction from each displayed initial pair forces the preceding and next arguments below.

| Entry | Preceding argument | Forced next argument | Actual next record |
| --- | --- | --- | --- |
| A046960 | 25732 | 26442 | 129725 |
| A046961 | 25743 | 26453 | 26431 |
| A046962 | 26087 | 26442 | 234428 |
| A046963 | 25743 | 26098 | 26431 |

**Computational theorem 1.** All four proposed recurrences are false.

# Small interval certificates

For A046960, certified evaluation gives

$$-1.3822666\,10^{-7}<J_0(26442)<-1.3822665\,10^{-7}<0.$$

The forced term violates positivity. For A046961 the enclosures

$$2.1848235\,10^{-5}<Y_0(25743)<2.1848236\,10^{-5},$$
$$2.1849433\,10^{-5}<Y_0(26453)<2.1849434\,10^{-5}$$

force a strict increase. For A046962,

$$1.0067271\,10^{-8}<|J_0(26087)|<1.0067272\,10^{-8},$$
$$1.3822665\,10^{-7}<|J_0(26442)|<1.3822666\,10^{-7},$$

again force a strict increase. Finally, for A046963,

$$2.1848235\,10^{-5}<|Y_0(25743)|<2.1848236\,10^{-5},$$
$$2.1848337\,10^{-5}<|Y_0(26098)|<2.1848338\,10^{-5}.$$

The disjoint intervals prove the increase here as well. Each recurrence therefore contradicts a necessary defining requirement, proving the theorem independently of how later record choices are implemented.

# Exact scope of certification

[The minimal certificate](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Computations/bessel/minimal_bessel_certificate.py) checks these strict rational enclosures using Arb at 256 bits. Arb encloses mathematical values with rigorous error bounds; this proof relies on the correctness of its implementation. [The exhaustive record verifier](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Computations/bessel/verify_bessel_arb.py) scans consecutive integer arguments and requires each record comparison to be decided by disjoint certified intervals. The stored audit records agreement at 128 and 256 bits with 338935 certified comparisons per run. This search supplies the first failure indices and actual records in the tables, while the small contradiction alone suffices to refute each recurrence.

No analytic Bessel bound in this paper has been formalized in Lean. The associated rational generating function proposals are false whenever they imply the same recurrences.

# Attribution and reproducibility

Riccardo Trezzi directed this investigation and is responsible for this preprint. OpenAI Codex assisted with computation, proof formalization and exposition. The original problem authors and earlier solvers are credited below. This version has not received independent mathematical peer review. A public deposit records the contribution and its date; discovery priority remains subject to the earlier literature.

The accompanying repository contains the exact programs and formal proofs. Its successful [verification run](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/runs/46211895024) checked 43 Lean files and 26 computational tasks at source revision `d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14`. Every audited Lean theorem uses at most `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` dependency. This collection-wide count does not make every result in every paper a complete Lean theorem. The verification section states the scope of this particular paper.

# Sources

Chai Wah Wu, recurrence conjectures dated 5 March 2021 in [A046960](https://oeis.org/A046960), [A046961](https://oeis.org/A046961), [A046962](https://oeis.org/A046962) and [A046963](https://oeis.org/A046963).

[FLINT Arb hypergeometric functions documentation](https://flintlib.org/doc/arb_hypgeom/index.html) and [python-flint Arb interface](https://python-flint.readthedocs.io/en/stable/arb.html). This archive pins python-flint 0.9.0. [Research note](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14/Notes/bessel.md).
