import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Majorant

/-!
# Proposition 5.21: the cell majorants `X(z)` and the majorant on `B̄₈` on one probability space

Armstrong–Kuusi–Mourrat, proof of Proposition 5.21. Step 1 (AKM 13396-13399) uses a random
variable `X ≤ O₂(C)` "by Proposition 5.14" with `|W(g)| ≤ X ‖g‖` for the tests supported near the
origin; Step 2 (AKM 13438-13445) uses, for every `z ∈ ℤ^d`,

  `X(z) := sup {W(f) : ‖f‖_{W^{d,1}} ≤ 1 and supp f ⊆ supp θ(· − z)}`,  `X(z) ≤ O₂(C)`,

again "by Proposition 5.14". Step 3 combines both with the same white noise `W`.

This file runs the construction of Proposition 5.14 (`globalWhiteNoise_ae`, the cell bounds of
`tendsto_cellHaarPairing_and_abs_le_ae`) on the balls `{‖y − z‖ ≤ R}`, `z ∈ ℤ^d`, for every
smoothness exponent `β > d/2` at once, on the one Haar sample `ξ`, and mixes `d` independent copies
as in Exercise 5.20. The cell `z` is bounded by the shifted cell majorants
`M(ξ ∘ σ_{z' + z})`, `z' ∈ cellBox R`, whose laws do not depend on `z`
(`measurePreserving_comp_dyadicHaarShift`): so `X(z) ≤ O₂(C)` with `C` independent of `z`.

* `exists_whiteNoise_cell_majorants`: the scalar white noise;
* `exists_vecWhiteNoise_cell_majorants`: the vector white noise of covariance `Q`;
* `exists_vecWhiteNoise_step_majorants`: the form used in the proof, with `R = 8`: the majorant
  `X(0)` on `B̄₈` at the exponent `α` of (5.54) and the cell majorants `X(z)` at the exponent `d`
  of (5.55) on `z + (−1, 1)^d`, the hypotheses of `annulus_majorant`.

The unit cells of Step 2 are `Metric.ball (intVec z) 1`, which on `Vec d` (sup norm) is the open
cube `z + (−1, 1)^d`, the support of the book's `θ(· − z)` and the hypothesis of `annulus_majorant`;
this is intended: Euclidean unit balls centred on `ℤ^d` do not cover `ℝ^d` for `d ≥ 4`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions Matrix

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The translated balls -/

theorem zero_mem_cellBox {R : ℝ} (hR : 0 ≤ R) : (0 : Fin d → ℤ) ∈ cellBox R := by
  have hc : (0 : ℤ) ≤ ⌈R⌉ := Int.ceil_nonneg hR
  rw [cellBox, Finset.mem_Icc]
  exact ⟨fun _ => by simpa using hc, fun _ => by simpa using hc⟩

theorem sub_mem_cellBox_of_mem {R : ℝ} {z z' : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ dyadicCell 0 z') (hR : ‖x - intVec z‖ ≤ R) : z' - z ∈ cellBox R := by
  have h := (sub_intVec_mem_dyadicCell_iff (k := 0) (s := 1) (by norm_num) (z' - z) z x).2
    (by rw [one_smul, sub_add_cancel]; exact hx)
  exact mem_cellBox_of_mem h hR

/-- The white noise of a test supported in `{‖y − z‖ ≤ R}` is the sum of its cell parts over the
cells `z' + z`, `z' ∈ cellBox R`. -/
theorem globalWhiteNoise_eq_sum_shift {ξ : DyadicHaarGlobalIndex d → ℝ} {f : NoiseTest d}
    {R : ℝ} {z : Fin d → ℤ} (hR : ∀ x, f x ≠ 0 → ‖x - intVec z‖ ≤ R) :
    globalWhiteNoise d ξ f = ∑ z' ∈ cellBox R, cellWhiteNoise d (z' + z) ξ f := by
  classical
  have himg := Finset.sum_image (s := cellBox R) (g := fun z' => z' + z)
    (f := fun z'' => cellWhiteNoise d z'' ξ f) (fun a _ b _ h => add_right_cancel h)
  rw [globalWhiteNoise]
  refine Eq.trans ?_ himg
  refine finsum_eq_sum_of_support_subset _ fun z' hz' => ?_
  rw [Finset.coe_image]
  refine ⟨z' - z, ?_, sub_add_cancel z' z⟩
  by_contra h
  exact hz' (cellWhiteNoise_eq_zero z' ξ fun x hx => by
    by_contra hfx
    exact h (sub_mem_cellBox_of_mem hx (hR x hfx)))

/-- The radius-`R` form of `ae_forall_unitBall_of_forall_ae` centred at `c`. -/
theorem ae_forall_normBall_center_of_forall_ae {A : Type*} [MeasurableSpace A] (ν : Measure A)
    {α : ℝ≥0} (c : Vec d) (R : ℝ) (Y : A → NoiseSample d) (M : A → ℝ)
    (hb : ∀ f : NoiseTest d, (∀ y ∈ tsupport (f : Vec d → ℝ), ‖y - c‖ ≤ R) →
      smoothSobolevOneNorm α f ≤ 1 → ∀ᵐ a ∂ν, |Y a f| ≤ M a) :
    ∀ᵐ a ∂ν, ∀ f : NoiseTest d, (∀ y ∈ tsupport (f : Vec d → ℝ), ‖y - c‖ ≤ R) →
      smoothSobolevOneNorm α f ≤ 1 → |Y a f| ≤ M a := by
  classical
  let K : TopologicalSpace.Compacts (Vec d) :=
    ⟨Metric.closedBall c R, isCompact_closedBall c R⟩
  have hKΩ : (K : Set (Vec d)) ⊆ (⊤ : TopologicalSpace.Opens (Vec d)) := fun _ _ => trivial
  let ι := TestFunction.ofSupportedInCLM ℝ (n := (⊤ : ℕ∞)) (F := ℝ) hKΩ
  let s : Set (ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K) :=
    {g | (∀ y ∈ tsupport (ι g : Vec d → ℝ), ‖y - c‖ ≤ R) ∧ smoothSobolevOneNorm α (ι g) ≤ 1}
  obtain ⟨D, hDs, hDc, hD⟩ := exists_countable_seq_dense K s
  have h := (ae_ball_iff hDc).2 fun g hg => hb (ι g) (hDs hg).1 (hDs hg).2
  filter_upwards [h] with a ha f hf hfn
  have hsupp : Function.support (f : Vec d → ℝ) ⊆ K := fun x hx => by
    change x ∈ Metric.closedBall c R
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hf x (subset_tsupport _ hx)
  let g : ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K :=
    ContDiffMapSupportedIn.of_support_subset f.contDiff hsupp
  have hg : ι g = f := TestFunction.ext fun x => rfl
  obtain ⟨u, huD, hu⟩ := hD g ⟨by rw [hg]; exact hf, by rw [hg]; exact hfn⟩
  have hlim : Tendsto (fun k => |Y a (ι (u k))|) atTop (𝓝 |Y a (ι g)|) :=
    ((continuous_abs.comp ((Y a).continuous.comp ι.continuous)).tendsto g).comp hu
  rw [← hg]
  exact le_of_tendsto' hlim fun k => ha (u k) (huD k)

/-! ## The scalar white noise -/

/-- **Proposition 5.14 on the translated balls, all exponents at once.** One joint law of a white
noise `W` and a family `X(β, z)`, `β ∈ ℝ≥0`, `z ∈ ℤ^d`, with `X(β, z) ≤ O₂(C(β))` for `β > d/2`
(the constant does not depend on `z`) and, for each `β > d/2`, on one event: `|W(f)| ≤ X(β, z)`
for every `z` and every test `f` supported in `{‖y − z‖ ≤ R}` with `‖f‖_{W^{β,1}} ≤ 1`. -/
theorem exists_whiteNoise_cell_majorants (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ≥0 → ℝ, (∀ β, 0 < C β) ∧
      ∃ P : Measure (NoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ)),
        IsWhiteNoiseLaw (P.map Prod.fst) ∧
        (∀ β : ℝ≥0, (d : ℝ) / 2 < β → ∀ z, OsBound P (fun w => w.2 β z) 2 (C β)) ∧
        ∀ β : ℝ≥0, (d : ℝ) / 2 < β → ∀ᵐ w ∂P, ∀ z : Fin d → ℤ, ∀ f : NoiseTest d,
          (∀ y ∈ tsupport (f : Vec d → ℝ), ‖y - intVec z‖ ≤ R) →
          smoothSobolevOneNorm β f ≤ 1 → |w.1 f| ≤ w.2 β z := by
  classical
  obtain ⟨W, hW, hWae⟩ := exists_measurable_noiseSample hd
  set μ := gaussSeq (DyadicHaarGlobalIndex d)
  have hG : ∀ β : ℝ≥0, ∃ C₁ θ : ℝ, 0 < C₁ ∧ 0 < θ ∧ ((d : ℝ) / 2 < β →
      (∀ z : Fin d → ℤ, ∀ᵐ ξ ∂μ, ∀ f : NoiseTest d,
        smoothSobolevOneNorm β f ≠ ⊤ → |cellWhiteNoise d z ξ f| ≤
          C₁ * unitCubeWhiteNoiseMajorant d β (ξ ∘ dyadicHaarShift d z) *
            (smoothSobolevOneNorm β f).toReal) ∧
      OsBound μ (unitCubeWhiteNoiseMajorant d β) 2 θ) := fun β => by
    by_cases hβ : (d : ℝ) / 2 < β
    · obtain ⟨C₁, hC₁, h⟩ := tendsto_cellHaarPairing_and_abs_le_ae hd hβ
      obtain ⟨θ, hθ⟩ := osBound_unitCubeWhiteNoiseMajorant hd hβ
      exact ⟨C₁, θ, hC₁, hθ.2.2.1, fun _ => ⟨fun z => (h z).mono fun ξ hξ f => (hξ f).2, hθ⟩⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h => absurd h hβ⟩
  choose C₁ θ hC₁ hθ0 hG using hG
  have hα0 : ∀ β : ℝ≥0, (d : ℝ) / 2 < β → 0 < (β : ℝ) := fun β hβ =>
    lt_of_le_of_lt (by positivity) hβ
  -- the field `X(β, z)`
  let S : ℝ≥0 → (Fin d → ℤ) → (DyadicHaarGlobalIndex d → ℝ) → ℝ := fun β z ξ =>
    if (d : ℝ) / 2 < β then C₁ β * ∑ z' ∈ cellBox R,
      unitCubeWhiteNoiseMajorant d β (ξ ∘ dyadicHaarShift d (z' + z)) else 0
  have hSos : ∀ β : ℝ≥0, (d : ℝ) / 2 < β → ∀ z,
      OsBound μ (S β z) 2 (C₁ β * ∑ _z' ∈ cellBox (d := d) R, θ β) := fun β hβ z => by
    have h := (osBound_finset_sum (cellBox R) ⟨0, zero_mem_cellBox hR⟩ one_le_two fun z' _ =>
      (hG β hβ).2.comp_measurePreserving
        (measurePreserving_comp_dyadicHaarShift d (z' + z))).const_mul (hC₁ β)
    simp only [S, hβ, ↓reduceIte]
    exact h
  have hSm : ∀ β z, Measurable (S β z) := fun β z => by
    by_cases hβ : (d : ℝ) / 2 < β
    · exact (hSos β hβ z).1
    · simp only [S, hβ, ↓reduceIte]
      exact measurable_const
  have hS0 : ∀ β z ξ, 0 ≤ S β z ξ := fun β z ξ => by
    simp only [S]
    split_ifs with hβ
    · exact mul_nonneg (hC₁ β).le (Finset.sum_nonneg fun z' _ => add_nonneg (abs_nonneg _)
        (tsum_nonneg fun n => unitCubeHeatHaarTimeIntegralMajorant_nonneg d n (hα0 β hβ) _))
    · exact le_rfl
  have hlaw : IsWhiteNoiseLaw (μ.map W) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance, fun f r => ?_⟩
    rw [integral_map hW.aemeasurable
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * r * (t : ℂ))
        ).comp_aestronglyMeasurable (measurable_noiseSample_eval f).aestronglyMeasurable),
      ← integral_cexp_globalWhiteNoise hd f r]
    refine integral_congr_ae ?_
    filter_upwards [hWae] with ξ hξ
    rw [hξ f]
  have hSmeas : Measurable fun ξ => fun β z => S β z ξ :=
    measurable_pi_iff.2 fun β => measurable_pi_iff.2 fun z => hSm β z
  have hΦ : Measurable fun ξ => (W ξ, fun β z => S β z ξ) := hW.prodMk hSmeas
  refine ⟨fun β => C₁ β * ∑ _z' ∈ cellBox (d := d) R, θ β, fun β => mul_pos (hC₁ β)
    (Finset.sum_pos (fun _ _ => hθ0 β) ⟨0, zero_mem_cellBox hR⟩),
    μ.map fun ξ => (W ξ, fun β z => S β z ξ), ?_, fun β hβ z => ?_, fun β hβ => ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    exact hlaw
  · exact OsBound.map_of_comp hΦ ((measurable_pi_apply z).comp ((measurable_pi_apply β).comp
      measurable_snd)) (hSos β hβ z)
  · refine ae_all_iff.2 fun z => ae_forall_normBall_center_of_forall_ae (α := β) _ (intVec z) R
      Prod.fst (fun w : NoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) => w.2 β z) fun f hf hfn => ?_
    have hmf : Measurable fun a : NoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) => |a.1 f| :=
      ((measurable_noiseSample_eval f).comp measurable_fst).abs
    rw [ae_map_iff hΦ.aemeasurable (measurableSet_le hmf
      ((measurable_pi_apply z).comp ((measurable_pi_apply β).comp measurable_snd)))]
    filter_upwards [hWae, ae_all_iff.2 (hG β hβ).1] with ξ h1 h2
    have hfin : smoothSobolevOneNorm β f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hfn
    have h1' : (smoothSobolevOneNorm β f).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hfn
    change |W ξ f| ≤ S β z ξ
    rw [h1 f, globalWhiteNoise_eq_sum_shift (z := z) fun x hx => hf x (subset_tsupport _ hx)]
    have hsum : |∑ z' ∈ cellBox R, cellWhiteNoise d (z' + z) ξ f| ≤
        S β z ξ * (smoothSobolevOneNorm β f).toReal := by
      simp only [S, hβ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z' _ =>
        (h2 (z' + z) f hfin).trans_eq (by ring))
    exact hsum.trans ((mul_le_mul_of_nonneg_left h1' (hS0 β z ξ)).trans_eq (mul_one _))

/-! ## The vector white noise -/

/-- `integral_cexp_vecPairing_mixNoise` for a joint law of a white noise and a random variable
with values in any measurable space. -/
theorem integral_cexp_vecPairing_mixNoise_prod {E : Type*} [MeasurableSpace E] (B : Mat d)
    {P₀ : Measure (NoiseSample d × E)} [IsProbabilityMeasure P₀]
    (hlaw : IsWhiteNoiseLaw (P₀.map Prod.fst)) (f : Fin d → NoiseTest d) (r : ℝ) :
    (∫ z, Complex.exp (Complex.I * (r : ℂ) *
        (vecPairing (mixNoise B fun j => (z j).1) f : ℂ)) ∂(Measure.pi fun _ : Fin d => P₀)) =
      Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * vecTestVariance (B * Bᴴ) f) : ℂ) := by
  simp_rw [vecPairing_mixNoise, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun j (x : NoiseSample d × E) =>
    Complex.exp (Complex.I * (r : ℂ) * (x.1 (mixTest B f j) : ℂ)))]
  have h1 : ∀ j, (∫ x, Complex.exp (Complex.I * (r : ℂ) * (x.1 (mixTest B f j) : ℂ)) ∂P₀) =
      Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∫ y, (mixTest B f j y) ^ 2) : ℂ) := fun j => by
    rw [← hlaw.2 (mixTest B f j) r, integral_map measurable_fst.aemeasurable
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * r * (t : ℂ))
        ).comp_aestronglyMeasurable (measurable_noiseSample_eval _).aestronglyMeasurable)]
  rw [← sum_integral_mixTest_sq, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ => h1 j

/-- **Exercise 5.20 on the translated balls, all exponents at once** (the mixing of
`smoothUnitBallVectorWhiteNoiseMajorant` over `exists_whiteNoise_cell_majorants`). -/
theorem exists_vecWhiteNoise_cell_majorants (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ≥0 → ℝ, (∀ β, 0 < C β) ∧ ∀ Q : Mat d, Q.PosSemidef →
      ∃ P : Measure (VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ)),
        IsVectorWhiteNoiseLaw Q (P.map Prod.fst) ∧
        (∀ β : ℝ≥0, (d : ℝ) / 2 < β → ∀ z, ∀ θ : ℝ, C β * Real.sqrt (matrixSize Q) < θ →
          OsBound P (fun w => w.2 β z) 2 θ) ∧
        ∀ β : ℝ≥0, (d : ℝ) / 2 < β → ∀ᵐ w ∂P, ∀ z : Fin d → ℤ, ∀ f : Fin d → NoiseTest d,
          (∀ i, ∀ y ∈ tsupport (f i : Vec d → ℝ), ‖y - intVec z‖ ≤ R) →
          vecSmoothSobolevOneNorm β f ≤ 1 → |vecPairing w.1 f| ≤ w.2 β z := by
  obtain ⟨C₀, hC₀, P₀, hlaw₀, hos₀, hae₀⟩ := exists_whiteNoise_cell_majorants hd hR
  have : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 hlaw₀.1
  refine ⟨fun β => ((d : ℝ) ^ 4 * Real.sqrt d + 1) * C₀ β, fun β => by
    have := hC₀ β; positivity, fun Q hQ => ?_⟩
  obtain ⟨B, rfl⟩ := exists_eq_mul_conjTranspose hQ
  set μ := Measure.pi fun _ : Fin d => P₀
  set κ : ℝ := ∑ i, ∑ j, |B i j|
  have hκ0 : 0 ≤ κ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hBκ : ∀ i j, |B i j| ≤ κ := fun i j =>
    (Finset.single_le_sum (f := fun j => |B i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
  let Φ : (Fin d → NoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ)) →
      VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) := fun z =>
    (mixNoise B fun j => (z j).1, fun β c => d * κ * ∑ j, max ((z j).2 β c) 0)
  have hcoord : ∀ (β : ℝ≥0) (c : Fin d → ℤ) (j : Fin d),
      Measurable fun z : Fin d → NoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) => (z j).2 β c :=
    fun β c j => (measurable_pi_apply c).comp ((measurable_pi_apply β).comp
      (measurable_snd.comp (measurable_pi_apply j)))
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_noiseSample_of_eval
      fun g => ?_) ?_
    · simp only [mixNoise_apply]
      exact Finset.measurable_sum _ fun j _ => measurable_const.mul
        ((measurable_noiseSample_eval g).comp (measurable_fst.comp (measurable_pi_apply j)))
    · refine measurable_pi_iff.2 fun β => measurable_pi_iff.2 fun c => ?_
      exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (hcoord β c j).max measurable_const)
  have hX0 : ∀ z β c, 0 ≤ (Φ z).2 β c := fun z β c => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => le_max_right _ _)
  have hsnd : ∀ (β : ℝ≥0) (c : Fin d → ℤ),
      Measurable fun w : VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) => w.2 β c :=
    fun β c => (measurable_pi_apply c).comp ((measurable_pi_apply β).comp measurable_snd)
  refine ⟨μ.map Φ, ⟨?_, fun f r => ?_⟩, fun β hβ c θ hθ => ?_, fun β hβ => ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp hΦ).aemeasurable).2
      inferInstance
  · rw [Measure.map_map measurable_fst hΦ, integral_map (measurable_fst.comp hΦ).aemeasurable
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * r * (t : ℂ))
        ).comp_aestronglyMeasurable (measurable_vecPairing f).aestronglyMeasurable)]
    exact integral_cexp_vecPairing_mixNoise_prod B hlaw₀ f r
  · have hκ : κ ≤ d * d * (Real.sqrt d * Real.sqrt (matrixSize (B * Bᴴ))) := by
      calc κ ≤ ∑ _i : Fin d, ∑ _j : Fin d, Real.sqrt d * Real.sqrt (matrixSize (B * Bᴴ)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              abs_entry_le_of_eq_mul_conjTranspose B i j
        _ = _ := by simp [mul_assoc]
    have hθ0 : 0 < θ := lt_of_le_of_lt (by have := hC₀ β; positivity) hθ
    refine OsBound.map_of_comp hΦ (hsnd β c) ?_
    change OsBound μ (fun z => d * κ * ∑ j, max ((z j).2 β c) 0) 2 θ
    rcases (mul_nonneg (Nat.cast_nonneg d) hκ0).eq_or_lt with h0 | hpos
    · simp_rw [← h0, zero_mul]
      exact osBound_zero (P := μ) two_pos hθ0
    · have hsum : OsBound μ (fun z => ∑ j, max ((z j).2 β c) 0) 2 (∑ _j : Fin d, C₀ β) :=
        osBound_finset_sum _ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ one_le_two fun j _ =>
          (OsBound.max_zero (hos₀ β hβ c)).comp_of_measurePreserving
            (measurePreserving_eval (fun _ : Fin d => P₀) j)
            (X := fun x => max (x.2 β c) 0)
      refine (hsum.const_mul hpos).mono_scale (le_of_lt (lt_of_le_of_lt ?_ hθ))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs : 0 ≤ Real.sqrt d * Real.sqrt (matrixSize (B * Bᴴ)) := by positivity
      have hC0 := (hC₀ β).le
      calc d * κ * (d * C₀ β) ≤ d * (d * d * (Real.sqrt d * Real.sqrt (matrixSize (B * Bᴴ)))) *
            (d * C₀ β) := by gcongr
        _ = (d : ℝ) ^ 4 * Real.sqrt d * C₀ β * Real.sqrt (matrixSize (B * Bᴴ)) := by ring
        _ ≤ ((d : ℝ) ^ 4 * Real.sqrt d + 1) * C₀ β * Real.sqrt (matrixSize (B * Bᴴ)) := by
          gcongr; linarith
  · have hcomp : ∀ i (c : Fin d → ℤ), ∀ᵐ w ∂(μ.map Φ), ∀ g : NoiseTest d,
        (∀ y ∈ tsupport (g : Vec d → ℝ), ‖y - intVec c‖ ≤ R) →
        smoothSobolevOneNorm β g ≤ 1 → |w.1 i g| ≤ w.2 β c / (d : ℝ) := fun i c => by
      have hd' : (0 : ℝ) < d := by exact_mod_cast i.pos
      refine ae_forall_normBall_center_of_forall_ae _ (intVec c) R
        (fun w : VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) => w.1 i)
        (fun w => w.2 β c / d) fun g hg hgn => ?_
      have hmg : Measurable fun a : VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) => |a.1 i g| :=
        ((measurable_noiseSample_eval g).comp ((measurable_pi_apply i).comp measurable_fst)).abs
      refine (ae_map_iff hΦ.aemeasurable (measurableSet_le hmg
        ((hsnd β c).div_const (d : ℝ)))).2 ?_
      have hZ : ∀ᵐ z ∂μ, ∀ j, |(z j).1 g| ≤ (z j).2 β c := ae_all_iff.2 fun j =>
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => P₀) (i := j)).eventually
          (p := fun w : NoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) => |w.1 g| ≤ w.2 β c)
          ((hae₀ β hβ).mono fun w hw => hw c g hg hgn)
      filter_upwards [hZ] with z hz
      rw [le_div_iff₀ hd']
      change |mixNoise B (fun j => (z j).1) i g| * d ≤ d * κ * ∑ j, max ((z j).2 β c) 0
      rw [mixNoise_apply, mul_comm _ (d : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hd'.le
      calc |∑ j, B i j * (z j).1 g| ≤ ∑ j, |B i j| * max ((z j).2 β c) 0 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((hz j).trans (le_max_left _ _)) (abs_nonneg _)
        _ ≤ ∑ j, κ * max ((z j).2 β c) 0 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hBκ i j) (le_max_right _ _)
        _ = κ * ∑ j, max ((z j).2 β c) 0 := Finset.mul_sum _ _ _ |>.symm
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hcomp i)] with w hw c f hf hfn
    have hfi : ∀ i, smoothSobolevOneNorm β (f i) ≤ 1 := fun i =>
      (Finset.single_le_sum (f := fun i => smoothSobolevOneNorm β (f i))
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans hfn
    calc |vecPairing w.1 f| ≤ ∑ i, |w.1 i (f i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, w.2 β c / d := Finset.sum_le_sum fun i _ =>
          hw i c (f i) (hf i) (hfi i)
      _ = w.2 β c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        field_simp

/-! ## The majorants of Steps 1 and 2 on one probability space -/

/-- **The majorants `X` of (5.54) and `X(z)` of (5.55) on one probability space** (AKM 13396-13399
and 13438-13445, both "by Proposition 5.14"). A joint law `P` of a vector white noise `W` of
covariance `Q` and of a family `X(β, z)` such that, for every `θ > C(β)|Q|^{1/2}`,
`X(β, z) ≤ O₂(θ)`, and, for each `β > d/2`, almost surely:
* `|W(g)| ≤ X(β, 0) ‖g‖_{W^{β,1}}` for every vector test `g` supported in the closed Euclidean
  ball `B̄₈` (the hypothesis of `exists_abs_cutoffGradientField_cutoffHeat_le_mesh` at `β = α`);
* `|W(g)| ≤ X(β, z) ‖g‖_{W^{β,1}}` for every `z ∈ ℤ^d` and every vector test `g` supported in the
  cell `z + (−1, 1)^d` (the hypothesis of `annulus_majorant` at `β = d`). -/
theorem exists_vecWhiteNoise_step_majorants (hd : 0 < d) :
    ∃ C : ℝ≥0 → ℝ, (∀ β, 0 < C β) ∧ ∀ Q : Mat d, Q.PosSemidef →
      ∃ P : Measure (VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ)),
        IsVectorWhiteNoiseLaw Q (P.map Prod.fst) ∧
        (∀ β : ℝ≥0, (d : ℝ) / 2 < β → ∀ z, ∀ θ : ℝ, C β * Real.sqrt (matrixSize Q) < θ →
          OsBound P (fun w => w.2 β z) 2 θ) ∧
        ∀ β : ℝ≥0, (d : ℝ) / 2 < β → ∀ᵐ w ∂P,
          (∀ f : Fin d → NoiseTest d,
            (∀ i, tsupport (f i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8}) →
            |vecPairing w.1 f| ≤ w.2 β 0 * (vecSmoothSobolevOneNorm β f).toReal) ∧
          ∀ z : Fin d → ℤ, ∀ f : Fin d → NoiseTest d,
            (∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.ball (intVec z) 1) →
            |vecPairing w.1 f| ≤ w.2 β z * (vecSmoothSobolevOneNorm β f).toReal := by
  obtain ⟨C, hC, h⟩ := exists_vecWhiteNoise_cell_majorants hd (R := 8) (by norm_num)
  refine ⟨C, hC, fun Q hQ => ?_⟩
  obtain ⟨P, hlaw, hos, hae⟩ := h Q hQ
  refine ⟨P, hlaw, hos, fun β hβ => ?_⟩
  filter_upwards [hae β hβ] with w hw
  have hint0 : intVec (0 : Fin d → ℤ) = 0 := funext fun _ => by simp [intVec]
  refine ⟨fun f hf => ?_, fun z f hf => ?_⟩
  · refine abs_vecPairing_le_mul_of_le_one hd
      (p := fun f => ∀ i, tsupport (f i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8})
      (fun c f hf i => ?_) (fun f hf hfn => hw 0 f (fun i y hy => ?_) hfn) hf
    · have e : ((c • f) i : Vec d → ℝ) = fun x => (fun _ : Vec d => c) x • (f i : Vec d → ℝ) x := by
        ext x
        simp
      rw [e]
      exact (tsupport_smul_subset_right _ _).trans (hf i)
    · rw [hint0, sub_zero]
      exact (norm_le_euclideanNorm y).trans (hf i hy)
  · refine abs_vecPairing_le_mul_of_le_one hd
      (p := fun f => ∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.ball (intVec z) 1)
      (fun c f hf i => ?_) (fun f hf hfn => hw z f (fun i y hy => ?_) hfn) hf
    · have e : ((c • f) i : Vec d → ℝ) = fun x => (fun _ : Vec d => c) x • (f i : Vec d → ℝ) x := by
        ext x
        simp
      rw [e]
      exact (tsupport_smul_subset_right _ _).trans (hf i)
    · have := hf i hy
      rw [Metric.mem_ball, dist_eq_norm] at this
      linarith

end QSH.WhiteNoise
