# Deviations from the printed proofs

Approved errata (each marked in the Lean docstring with `ROUTE DEVIATION (erratum <id>):` and in CORRESPONDENCE.md).

| id | label | book lines at the pin | the error | the replacement | approved by | date |
| --- | --- | --- | --- | --- | --- | --- |
| E.6-Young | Lemma E.6 | AKM.txt 30433-30450 | Young's step with power 1/(1−h) (twice) | power 1/h; C.6 with a/h | lc-coord | 2026-12-08 |

Route departures from a correct printed step, rework pending (lc-coord sweep-rework ruling; each marked in the Lean docstring with `ROUTE DEVIATION (rework pending, sweep-rework):` and in CORRESPONDENCE.md).

| id | label | book lines at the pin | the error | the replacement | approved by | date |
| --- | --- | --- | --- | --- | --- | --- |
| rework-lemma-D3 | Lemma D.3 (`lemmaD3`, `lintegral_heatGradSq_le`, `lintegral_heatGradSq_le_of_smooth`) | AKM.txt 29179-29192 | none: printed step correct; Lean departs (rework pending) | main reduces `k → 1` in one step with the `k - 1` derivatives on the `L¹` kernel instead of the printed `k → k - 1` induction with `‖∇Φ(t/2)‖_{L¹} ≤ C t^{-1/2}`; rework card rw01 | lc-coord sweep-rework | 2026-12-08 |
| rework-lemma-D4 | Lemma D.4 (`lemmaD4`, `eLpNorm_maximalFunction_le`) | AKM.txt 29700-29756 | none: printed step correct; Lean departs (rework pending) | main dominates `M f` by the uncentered maximal function and cites the library strong estimate (covering factor `3`) instead of (D.17)-(D.20) with Lemma C.5 (factor `5`); rework card rw02 | lc-coord sweep-rework | 2026-12-08 |
| rework-prop-D2-fractional | Proposition D.2, α ∉ ℕ (`propositionD2_fractional`, `propositionD2_fractional_lt_one`) | AKM.txt 29216-29285 | the printed route is correct except two step errors approved as errata D.2-frac (a) weights and (b) constant (lc-coord, 2026-12-08); Lean departs elsewhere too (rework pending) | main uses for every `k` a Gaussian majorant, Jensen for `Φ(2t, x - ·)` and an exact time integral instead of the `k`-reduction and the annular decomposition, `s`-integral, change of variable and `r`-Fubini of (D.7); rework card rw03 | lc-coord sweep-rework | 2026-12-08 |
| rework-remark-D6-integer | Remark D.6, integer case (`negativeIntegerSobolevNorm_le_heatSquareFunction`, vector form) | AKM.txt 29800-29915 (D.1 Step 2), 30074-30117 | none: printed step correct; Lean departs (rework pending) | main uses the Taylor order `n + 1` instead of `k - 1 ≤ 2α < k`, and an average of the split time over `(1/2, 3/4]` instead of the choice of `τ ∈ [1/4, 1/2]` and the contraction of (D.24); rework card rw04 | lc-coord sweep-rework | 2026-12-08 |
