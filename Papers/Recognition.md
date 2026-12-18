# Publication and recognition record

Prepared on 29 November 2026. This document distinguishes public deposit, formal checking, registry acceptance and historical priority.

## Accepted contributions

Seven proof simplification requests by Riccardo-Trezzi were merged, comprising A386539, A255401, A386538, the initial six Pillai primes, A098664, A229140 and the initial eight 1-good terms. Their links, lengths and original credits appear in FormalProofImprovements.md.

The A375522 statement was accepted in [PR 52511](https://github.com/lefttosolve2/open-math-agents/pull/52511). The archive's complete companion proof was publicly linked in that proposal and passed [run 46211895024](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/runs/46211895024) at source d39dbfee0d8adb5644ed9fee91d69e3f0bbe0e14. A later proof by xor2k was accepted in [PR 57757](https://github.com/lefttosolve2/open-math-agents/pull/57757), merged at 05:10:10 UTC on 29 November 2026. Recognition of the prior deposited companion proof should be reviewed alongside the registry's first accepted proof credit. This record makes no allegation about how the later proof was developed and no claim of universal historical priority.

## A203077 status addendum of 3 December 2026

Riccardo Trezzi's statement was accepted in [PR 52573](https://github.com/lefttosolve2/open-math-agents/pull/52573) on 29 November 2026 at 03.07.44 UTC, and the registered statement credits Riccardo Trezzi with OpenAI Codex. The first accepted registry proof is npnelson's [PR 58254](https://github.com/lefttosolve2/open-math-agents/pull/58254), merged at 05.21.29 UTC. [PR 53222](https://github.com/lefttosolve2/open-math-agents/pull/53222) is superseded as a proposal for a new statement by the accepted PR 52573.

The complete companion certificate and exact registry proof were publicly linked in [comment 7248887245](https://github.com/lefttosolve2/open-math-agents/pull/52573#issuecomment-7248887245) at 01.35.47 UTC. That comment records the registry proof's SHA256 as `41b5c0f78ae56daf3e4fcab6dc85eee174547f22e87fb57c970953c6823c74bd`. The [historical Lean job](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/runs/46211895024/job/141187237662) records PASS for the standalone A203077 certificate at 01.41.04 UTC, and the complete run finished successfully at 01.43.46 UTC. The standalone certificate proves the first displacement failure and existence of the full sequence, and its source is identical to the copy in [release v2026.11.29.1](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/releases/tag/v2026.11.29.1), published at 08.36.13 UTC.

The existing [review and attribution request in issue 75453](https://github.com/lefttosolve2/open-math-agents/issues/75453) is the place to ask that the earlier publicly linked certificate be recorded alongside npnelson's first accepted registry proof. The chronology supports that specific distinction within the compared GitHub record. Historical discovery priority requires a separate literature review.

This addendum updates the working documentation on 3 December 2026. The versioned release remains the record of the 29 November publication, and the verification timestamps above refer to that historical run.

## Other counterexamples

A263427, A260577, A322859, A373650 and the four Bessel entries have the verification levels stated in their papers. Full target Lean formalizations remain incomplete for these eight claims. A322859 requires a statement for the coefficient permutation assertion, since the existing unpermuted target is different. A signed OEIS correction can be reviewed independently of a full Lean formalization.

## External actions

OEIS comments for all ten potentially original counterexamples are prepared in OEISContributions.md. Preparation does not mean they have been submitted or accepted. The Zenodo metadata file is prepared for the publication bundle; no DOI should be advertised until a deposit is actually published. All papers await an independent mathematical review, including review of the formal to informal correspondence and earlier literature.

## Submitted requests and versioned publication

The collection was published in [release v2026.11.29.1](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/releases/tag/v2026.11.29.1) on 29 November 2026, with nine individual papers, a combined 22 page PDF, an archive and citation metadata. All 28 uploaded files were compared byte for byte with the remote publication revision bcdc78ea7a93cdf3f6e2069f153dbb53264a0048, with no differences.

The A375522 editorial note was submitted to Left to Solve in [PR 75411](https://github.com/lefttosolve2/open-math-agents/pull/75411), comprising one new file. A broader request for review and accurate contributor attribution was submitted in [issue 75453](https://github.com/lefttosolve2/open-math-agents/issues/75453). Both were open when recorded. Submission does not imply acceptance.

OEIS and Zenodo require authentication in the current browser session. The ten OEIS corrections are prepared but have not been sent. The Zenodo deposit has not been published and no DOI has been assigned.


## Bessel record recurrences: review addendum of 18 December 2026

The [tagged Bessel paper](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/blob/v2026.11.29.1/Papers/BesselRecords.md) was published on 29 November 2026 at 08:36:13 UTC and cited in [issue 75453](https://github.com/lefttosolve2/open-math-agents/issues/75453) at 08:38 UTC. It gives Arb interval certificates for the failures of the four proposed recurrences. The indices below use offset 0.

| OEIS entry | First failure | Forced value | Actual value | Independent review | Later Lean submission |
| --- | ---: | ---: | ---: | --- | --- |
| A046960 | 46 | 26442 | 129725 | [Cameron Lyons](https://github.com/lefttosolve2/open-math-agents/issues/184339#issuecomment-7680168352) | [PR 113214](https://github.com/lefttosolve2/open-math-agents/pull/113214) |
| A046961 | 45 | 26453 | 26431 | [jswiergo](https://github.com/lefttosolve2/open-math-agents/issues/259436) | [PR 166912](https://github.com/lefttosolve2/open-math-agents/pull/166912) |
| A046962 | 89 | 26442 | 234428 | [Cameron Lyons](https://github.com/lefttosolve2/open-math-agents/issues/183843#issuecomment-7681569515) | [PR 89972](https://github.com/lefttosolve2/open-math-agents/pull/89972) |
| A046963 | 83 | 26098 | 26431 | [jswiergo](https://github.com/lefttosolve2/open-math-agents/issues/259437) | [Receipt 19322](https://lefttosolve.com/r/19322#proofs/oeis-a046963.lean) |

These reviews update the earlier note that independent review was pending. They corroborate the numerical witnesses and document public computational refutations before these four Lean submissions. As of 18 December, the review issues remain open. Andyi955 retains credit for the accepted Lean proofs. The dated comparison does not establish universal historical priority or imply a change to the registry’s attribution.
