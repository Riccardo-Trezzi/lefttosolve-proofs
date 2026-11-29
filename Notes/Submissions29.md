# Registry submissions of 29 November 2026

Both pull requests were authored by Riccardo-Trezzi with OpenAI Codex assistance and request credit for shorter proofs of existing catalogue targets. Original solver and witness credits are preserved.

[A386539, PR 50266](https://github.com/lefttosolve2/open-math-agents/pull/50266) reduces the counted source from 874 to 450 characters, a reduction of 48.51%. The script combines the two area calculations into one strict comparison. Felix Huber posed the conjecture, jatin6 previously published the same unequal axis witness, and eliayousf supplied the previously accepted equal axis disproof.

[A255401, PR 50365](https://github.com/lefttosolve2/open-math-agents/pull/50365) reduces the counted source from 1024 to 821 characters, a reduction of 19.82%. The script combines the factorization and divisor rank certificates using 39,424,660,041. The original accepted disproof is credited to GitHoobar.

[Independent audit run 46206963532](https://github.com/Riccardo-Trezzi/lefttosolve-proofs/actions/runs/46206963532) passed on source revision `e6ed09cc4b16bc22f28b5bcb930f829992e9043c`. All 39 Lean files compiled and all 26 computational checks passed. SHA256 comparisons confirm that the two audited files are byte identical to the files in the upstream pull requests. Both `OMA.disproof` declarations passed the root qualified statement guard and the transitive axiom audit, using only the permitted axioms. The [machine readable record](../Evidence/submissions29.json) records exact commits, hashes, lengths and status.

The status of PR 50266 was open, with acceptance pending when checked at 2026-11-29T00:42:59.361026+00:00. The status of PR 50365 was open, with acceptance pending when checked at 2026-11-29T00:42:59.361026+00:00. 

The registry awards shorter proof attribution after its own checker accepts the submission and the merger integrates it. The original solver retains first solve credit. A successful audit in this repository establishes compilation of the submitted files and does not establish upstream acceptance.
