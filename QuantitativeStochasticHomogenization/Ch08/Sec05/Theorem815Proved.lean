import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem815
import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem815Slice
import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem815RandomScale

/-!
# Section 8.5: Theorem 8.15

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.5, Theorem 8.15 (AKM.txt 20010-20046), proof 20097-20181.

The two hypotheses of `theorem_8_15_of_first_second` are discharged by the proved parts:
* `theorem815FirstSecond_holds`: `Theorem815FirstSecond` is `theorem_8_15_first_second`
  ((8.51)-(8.52), `Theorem815Slice.lean`);
* `greenSliceLargeBound_holds`: `GreenSliceLargeBound` from `green_slice_large` (erratum
  8.5-c (ii), `GreenSliceLargeRadius.lean`) with Lemmas 8.1 and 8.2 at a general centre
  (`lemma_8_1_at`, `lemma_8_2_at`), the exponent gap `ε = min(1, (α₁ - α)/(3α))` (so that
  `α(1+ε)² ≤ α₁`) and `setMeanLpNorm_eq_ofReal_vectorRms`.

Then `theorem_8_15 : theorem_8_15_statement`. The random form (8.54) (Remark 8.18) is
`theorem_8_15_random : theorem_8_15_random_statement`: the reduction
`theorem_8_15_random_of_scale` (`Theorem815Random.lean`) with the three hypotheses discharged,
the scale `Theorem87Scale` by `theorem87Scale_holds` (`Theorem815RandomScale.lean`, the scale of
Remark 8.14 built from Theorem 8.7).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

open Theorem815Random

/-- `Theorem815FirstSecond` holds: it is the statement of `theorem_8_15_first_second`. -/
theorem theorem815FirstSecond_holds : Theorem815FirstSecond :=
  fun d Λ α α₁ K CL hd hΛ hα hαα hK hCL =>
    theorem_8_15_first_second d Λ α α₁ K CL hd hΛ hα hαα hK hCL

/-- `GreenSliceLargeBound` holds: `green_slice_large` with `lemma_8_1_at`, `lemma_8_2_at` and
`ε = min(1, (α₁ - α)/(3α))`, read with `setMeanLpNorm`. The constant is
`√((16d+1)^d) · 4 C₁ C₂ K · envelopeConst d α ε`. -/
theorem greenSliceLargeBound_holds : GreenSliceLargeBound := by
  intro d Λ α α₁ K hd hΛ hα hαα hK
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1_at (d := d) hΛ (by omega)
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min 1 ((α₁ - α) / (3 * α)) := ⟨_, rfl⟩
  have h3α : 0 < 3 * α := by positivity
  have hε : 0 < ε := by
    rw [hεdef]
    exact lt_min one_pos (div_pos (by linarith) h3α)
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact min_le_left _ _
  have hε2 : 3 * α * ε ≤ α₁ - α := by
    have h := (le_div_iff₀ h3α).1 (show ε ≤ (α₁ - α) / (3 * α) by
      rw [hεdef]; exact min_le_right _ _)
    linarith
  have hεα : α * (1 + ε) ^ 2 ≤ α₁ := by
    have hεε : ε * ε ≤ ε := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hεε hα.le]
  have hG : 0 < envelopeConst d α ε := by unfold envelopeConst; positivity
  refine ⟨Real.sqrt ((16 * d + 1) ^ d) * (4 * C₁ * C₂ * K * envelopeConst d α ε), by positivity,
    ?_⟩
  intro a P DxP DyP DDP hP hR hNA x y t ht r hr1 hr2
  have hr : 0 < r := lt_of_lt_of_le (by have := Real.sqrt_pos.2 ht; positivity) hr1
  obtain ⟨hm, hb⟩ := green_slice_large (x := x) (y := y) (by omega) h81 h82 hC₁.le hC₂.le hK.le
    hα.le hε hεα hP hR hNA ht hr1 hr2
  refine ⟨MemLp.of_eval hm, ?_⟩
  rw [setMeanLpNorm_eq_ofReal_vectorRms (volume_ball_pos x hr).ne' hm]
  exact ENNReal.ofReal_le_ofReal (hb.trans_eq (by ring))

/-- **Theorem 8.15** (AKM 20010-20046), (8.51)-(8.53): `theorem_8_15_of_first_second` with its two
hypotheses discharged (`theorem815FirstSecond_holds`, `greenSliceLargeBound_holds`). -/
theorem theorem_8_15 : theorem_8_15_statement :=
  fun d Λ α α₁ K CL hd hΛ hα hαα hK hCL =>
    theorem_8_15_of_first_second theorem815FirstSecond_holds greenSliceLargeBound_holds d Λ α α₁
      K CL hd hΛ hα hαα hK hCL

/-- **Theorem 8.15, (8.54)** (AKM 20048-20061, Remark 8.18 at AKM 20279-20332):
`theorem_8_15_random_of_scale` with the scale of Remark 8.14 (`theorem87Scale_holds`), (8.51)-(8.52)
(`theorem815FirstSecond_holds`) and the large-radius bound (`greenSliceLargeBound_holds`). -/
theorem theorem_8_15_random : theorem_8_15_random_statement :=
  theorem_8_15_random_of_scale theorem87Scale_holds theorem815FirstSecond_holds
    greenSliceLargeBound_holds

end QSH
