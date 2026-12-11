import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Translate
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521CellMajorant

/-!
# Proposition 5.21: the majorants of (5.50) and (5.51) at every center

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21. Steps 1-3 bound the localized
field near the origin; the book's translation-invariance remark (the law of `W` is invariant under
translations, and `P_ā` commutes with them) carries these bounds to every center `p`.

The majorants of Proposition 5.14 are built here on the balls `{‖y − c‖ ≤ 9}`, `c ∈ ℤ^d`
(`exists_vecWhiteNoise_center_majorants`, the variant of `exists_vecWhiteNoise_step_majorants`
with `R = 9`). For a center `p` with `‖p − c‖ ≤ 1`, the shifted sample `g ↦ W(g(· − p))` obeys the
hypothesis of Step 1 with `X(α, c)` and the cell hypotheses of Step 2 with `X(d, z + c)`
(`shiftSample_step_majorants`); it is again a white noise of covariance `Q`, so the dyadic series
majorant of (5.50) and (5.51) exists at every center, with one constant
(`exists_osBound_dyadicSeries_center`).

The unit cells of Step 2 are `Metric.ball (intVec z) 1`, which on `Vec d` (sup norm) is the open
cube `z + (−1, 1)^d`, the support of the book's `θ(· − z)` and the hypothesis of `annulus_majorant`;
this is intended: Euclidean unit balls centred on `ℤ^d` do not cover `ℝ^d` for `d ≥ 4`.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

theorem intVec_add (z c : Fin d → ℤ) : intVec (z + c) = intVec z + intVec c :=
  funext fun i => by simp [intVec]

/-- **The majorants of Proposition 5.14 on the balls `{‖y − c‖ ≤ 9}`, `c ∈ ℤ^d`** (AKM 13396-13399
and 13438-13445, "by Proposition 5.14"). A joint law `P` of a vector white noise `W` of covariance
`Q` and of a family `X(β, c)` with `X(β, c) ≤ O₂(θ)` for every `θ > C(β)|Q|^{1/2}` and, for each
`β > d/2`, almost surely `|W(g)| ≤ X(β, c) ‖g‖_{W^{β,1}}` for every `c ∈ ℤ^d` and every vector test
`g` supported in `{‖y − c‖ ≤ 9}`. -/
theorem exists_vecWhiteNoise_center_majorants (hd : 0 < d) :
    ∃ C : ℝ≥0 → ℝ, (∀ β, 0 < C β) ∧ ∀ Q : Mat d, Q.PosSemidef →
      ∃ P : Measure (VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ)),
        IsVectorWhiteNoiseLaw Q (P.map Prod.fst) ∧
        (∀ β : ℝ≥0, (d : ℝ) / 2 < β → ∀ z, ∀ θ : ℝ, C β * Real.sqrt (matrixSize Q) < θ →
          OsBound P (fun w => w.2 β z) 2 θ) ∧
        ∀ β : ℝ≥0, (d : ℝ) / 2 < β → ∀ᵐ w ∂P, ∀ c : Fin d → ℤ, ∀ f : Fin d → NoiseTest d,
          (∀ i, ∀ y ∈ tsupport (f i : Vec d → ℝ), ‖y - intVec c‖ ≤ 9) →
          |vecPairing w.1 f| ≤ w.2 β c * (vecSmoothSobolevOneNorm β f).toReal := by
  obtain ⟨C, hC, h⟩ := exists_vecWhiteNoise_cell_majorants hd (R := 9) (by norm_num)
  refine ⟨C, hC, fun Q hQ => ?_⟩
  obtain ⟨P, hlaw, hos, hae⟩ := h Q hQ
  refine ⟨P, hlaw, hos, fun β hβ => ?_⟩
  filter_upwards [hae β hβ] with w hw c f hf
  refine abs_vecPairing_le_mul_of_le_one hd
    (p := fun f => ∀ i, ∀ y ∈ tsupport (f i : Vec d → ℝ), ‖y - intVec c‖ ≤ 9)
    (fun a f hf i y hy => ?_) (fun f hf hfn => hw c f hf hfn) hf
  have e : ((a • f) i : Vec d → ℝ) = fun x => (fun _ : Vec d => a) x • (f i : Vec d → ℝ) x := by
    ext x
    simp
  rw [e] at hy
  exact hf i y (tsupport_smul_subset_right _ _ hy)

/-- **The hypotheses of Steps 1 and 2 at a center `p`.** If `|W(g)| ≤ X(β, c) ‖g‖_{W^{β,1}}` for
the vector tests supported in `{‖y − c‖ ≤ 9}`, every `c ∈ ℤ^d`, and `‖p − c‖ ≤ 1`, then the shifted
sample `g ↦ W(g(· − p))` obeys the hypothesis of Step 1 on `B̄₈` with `X(β, c)` and the cell
hypotheses of Step 2 with `X(β, z + c)`. -/
theorem shiftSample_step_majorants {w : VecNoiseSample d} {X : (Fin d → ℤ) → ℝ} {β : ℝ≥0}
    (hw : ∀ c : Fin d → ℤ, ∀ f : Fin d → NoiseTest d,
      (∀ i, ∀ y ∈ tsupport (f i : Vec d → ℝ), ‖y - intVec c‖ ≤ 9) →
      |vecPairing w f| ≤ X c * (vecSmoothSobolevOneNorm β f).toReal)
    {p : Vec d} {c : Fin d → ℤ} (hp : ‖p - intVec c‖ ≤ 1) :
    (∀ f : Fin d → NoiseTest d,
      (∀ i, tsupport (f i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8}) →
      |vecPairing (shiftSample p w) f| ≤ X c * (vecSmoothSobolevOneNorm β f).toReal) ∧
    ∀ z : Fin d → ℤ, ∀ f : Fin d → NoiseTest d,
      (∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.ball (intVec z) 1) →
      |vecPairing (shiftSample p w) f| ≤ X (z + c) * (vecSmoothSobolevOneNorm β f).toReal := by
  have hnorm : ∀ f : Fin d → NoiseTest d, vecSmoothSobolevOneNorm β
      (fun i => translateNoiseTest (-p) (f i)) = vecSmoothSobolevOneNorm β f := fun f =>
    Finset.sum_congr rfl fun i _ => smoothSobolevOneNorm_translateNoiseTest β (-p) (f i)
  refine ⟨fun f hf => ?_, fun z f hf => ?_⟩
  · rw [vecPairing_shiftSample, ← hnorm f]
    refine hw c _ fun i y hy => ?_
    have hy' : euclideanNorm (y - p) ≤ 8 := tsupport_translateNoiseTest_neg_subset (hf i) hy
    calc ‖y - intVec c‖ = ‖(y - p) + (p - intVec c)‖ := by abel_nf
      _ ≤ ‖y - p‖ + ‖p - intVec c‖ := norm_add_le _ _
      _ ≤ 8 + 1 := add_le_add ((norm_le_euclideanNorm _).trans hy') hp
      _ = 9 := by norm_num
  · rw [vecPairing_shiftSample, ← hnorm f]
    refine hw (z + c) _ fun i y hy => ?_
    have hy' : y - p ∈ Metric.ball (intVec z) 1 := tsupport_translateNoiseTest_neg_subset (hf i) hy
    rw [Metric.mem_ball, dist_eq_norm] at hy'
    rw [intVec_add]
    calc ‖y - (intVec z + intVec c)‖ = ‖(y - p - intVec z) + (p - intVec c)‖ := by abel_nf
      _ ≤ ‖y - p - intVec z‖ + ‖p - intVec c‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hy'.le hp
      _ ≤ 9 := by norm_num

section Series

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

/-- **The dyadic series majorant of (5.50) and (5.51) at every center** (AKM 13366-13371 with the
translation-invariance remark; filled gap). For `α > d/2` there is `C` such that, for every
`Q ⪰ 0` with `|Q| ≤ 1`, a joint law `P` of a vector white noise `W` of covariance `Q` (the first
coordinate) and of the majorants carries, for every center `p ∈ ℝ^d`, a random variable
`M_p ≤ O₂(C)` with, almost surely, for every direction `j` and every test `f` with bounded support,
`|G_4[W_p](χ f e_j)| + Σ_k |G_{r_{k+1}}[W_p] − G_{r_k}[W_p]|(χ f e_j) ≤ M_p ‖f‖_{W^{α,1}}`, where
`W_p = shiftSample p W` is the white noise seen from `p`. -/
theorem exists_osBound_dyadicSeries_center (α : ℝ≥0) (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : Mat d}, Q.PosSemidef → matrixSize Q ≤ 1 →
      ∃ P : Measure (VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ)), IsProbabilityMeasure P ∧
        IsVectorWhiteNoiseLaw Q (P.map Prod.fst) ∧ ∀ p : Vec d,
        ∃ M : VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) → ℝ, OsBound P M 2 C ∧
          ∀ᵐ w ∂P, ∀ j : Fin d, ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ f : NoiseTest d,
            (∀ z ∈ tsupport (f : Vec d → ℝ), ‖z‖ ≤ ρ) →
            ENNReal.ofReal |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4)
                (shiftSample p w.1) (Pi.single j (cutoffTest f))| +
              ∑' k, ENNReal.ofReal |annulusGradientField hd hsym ha (dyadicRadius_pos k)
                (shiftSample p w.1) (Pi.single j (cutoffTest f))| ≤
              ENNReal.ofReal (M w) * smoothSobolevOneNorm α f := by
  obtain ⟨Cs, hCs, hser⟩ := exists_osBound_dyadicSeries hd hsym ha α hα
  obtain ⟨Cm, hCm, hmaj⟩ := exists_vecWhiteNoise_center_majorants hd
  have hdα : (d : ℝ) / 2 < ((d : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_natCast]
    exact half_lt_self (Nat.cast_pos.mpr hd)
  refine ⟨Cs * (3 + Cm α + Cm d), by have := hCm α; have := hCm d; positivity, ?_⟩
  intro Q hQ hQ1
  obtain ⟨P, hlaw, hos, hae⟩ := hmaj Q hQ
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 hlaw.1
  have hsq : Real.sqrt (matrixSize Q) ≤ 1 := Real.sqrt_le_one.mpr hQ1
  refine ⟨P, hP, hlaw, fun p => ?_⟩
  -- the lattice point `c` next to `p`
  set c : Fin d → ℤ := fun i => ⌊p i⌋ with hcdef
  have hpc : ‖p - intVec c‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [Pi.sub_apply, intVec, hcdef, Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (p i)]
  have hsqd : Cm α * Real.sqrt (matrixSize Q) < Cm α + 1 := by
    have := hCm α
    nlinarith
  have hsqd' : Cm d * Real.sqrt (matrixSize Q) < Cm d + 1 := by
    have := hCm d
    nlinarith
  have hW : Measurable fun w : VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) => shiftSample p w.1 :=
    (measurable_shiftSample p).comp measurable_fst
  have hlawp := isVectorWhiteNoiseLaw_map_shiftSample measurable_fst hlaw p
  have hX : OsBound P (fun w => w.2 α c) 2 (Cm α + 1) := hos α hα c _ hsqd
  have hXc : ∀ z, OsBound P (fun w => w.2 (d : ℝ≥0) (z + c)) 2 (Cm d + 1) := fun z =>
    hos (d : ℝ≥0) hdα (z + c) _ hsqd'
  have hXae := (hae α hα).mono fun w hw => (shiftSample_step_majorants hw hpc).1
  have hXcae : ∀ z, ∀ᵐ w ∂P, ∀ f : Fin d → NoiseTest d,
      (∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.ball (intVec z) 1) →
      |vecPairing (shiftSample p w.1) f| ≤
        w.2 (d : ℝ≥0) (z + c) * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal := fun z =>
    (hae (d : ℝ≥0) hdα).mono fun w hw => (shiftSample_step_majorants hw hpc).2 z
  obtain ⟨M, hM, hMae⟩ := hser P hQ hQ1 (fun w => shiftSample p w.1) hW hlawp _ _ hX hXae
    (fun z w => w.2 (d : ℝ≥0) (z + c)) hXc hXcae
  refine ⟨M, hM.mono_scale ?_, hMae⟩
  have := hCs.le
  have : Cs * (1 + (Cm α + 1) + (Cm d + 1)) = Cs * (3 + Cm α + Cm d) := by ring
  linarith

end Series

end QSH.WhiteNoise
