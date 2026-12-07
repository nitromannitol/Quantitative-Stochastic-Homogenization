import QuantitativeStochasticHomogenization.Ch06.Sec03.FluxBoundOn
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing
import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1112Meyers
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction

/-!
# Section 6.3: the estimate (6.56)

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, the estimate (6.56) in the proof of Theorem 6.11.

`estimate_6_56` is `estimate_6_56_statement`: with `z^ε = (u^ε - u) + (v^ε - (w^ε - u)) ∈ H¹₀(U)`
(weak gradient `gε + gv - Dw`), the field
`a^ε (gε + gv - Dw) + F^ε` is the combination `(a^ε gε - ā ∇u) + a^ε gv - (a^ε Dw - ā ∇u - F^ε)`
of three weakly divergence free fields in `U` (the equations of `u^ε` and `v^ε`, and (6.27) of
Lemma 6.7 restricted to `U`). Pairing with `z^ε ∈ H¹₀(U)`, ellipticity and Young's inequality give
`‖∇z^ε‖_{L²(U)} ≤ ‖F^ε‖_{L²(U)}` (`eLpNorm_le_of_weakDivergence_pairing`), and the bound (6.35) on
`U` (`eLpNorm_twoScaleFlux_le_twoScaleXOn`) finishes the proof.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Measurability and integrability of `a^ε v` -/

/-- A vector field is almost everywhere strongly measurable iff its coordinates are. -/
private theorem aestronglyMeasurable_vec_iff_coord {μ : Measure (Vec d)} {v : Vec d → Vec d} :
    AEStronglyMeasurable v μ ↔ ∀ i, AEStronglyMeasurable (fun x => v x i) μ := by
  rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]
  simp only [aestronglyMeasurable_iff_aemeasurable]

/-- The product of a matrix field with measurable entries and a measurable vector field. -/
private theorem aestronglyMeasurable_mulVec_of_entries {μ : Measure (Vec d)} {A : Vec d → Mat d}
    {v : Vec d → Vec d} (hA : ∀ i j, AEStronglyMeasurable (fun x => A x i j) μ)
    (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => (A x).mulVec (v x)) μ := by
  refine aestronglyMeasurable_vec_iff_coord.2 fun i => ?_
  have e : (fun x => (A x).mulVec (v x) i) = fun x => ∑ j, A x i j * v x j := by
    funext x
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
    (hA i j).mul (aestronglyMeasurable_vec_iff_coord.1 hv j)

/-- The entries of `a(ε⁻¹ ·)` are measurable. -/
private theorem aestronglyMeasurable_rescaledCoefficient_entry (a : CoefficientField d Λ)
    {ε : ℝ} (hε : 0 < ε) (i j : Fin d) :
    AEStronglyMeasurable (fun x => a (ε⁻¹ • x) i j) volume := by
  have hc : 0 < ε⁻¹ := inv_pos.2 hε
  have hm : Measure.map (fun x : Vec d => ε⁻¹ • x) volume =
      ENNReal.ofReal |((ε⁻¹) ^ d)⁻¹| • volume := by
    rw [Measure.map_addHaar_smul volume hc.ne', Module.finrank_fin_fun]
  have hf : AEStronglyMeasurable (fun x => a x i j)
      (Measure.map (fun x : Vec d => ε⁻¹ • x) volume) := by
    rw [hm]
    exact (a.locally_integrable i j).aestronglyMeasurable.smul_measure _
  exact hf.comp_aemeasurable (measurable_const_smul ε⁻¹).aemeasurable

/-- The flux `a(ε⁻¹ ·) h` of an `L²(U)` field `h` is in `L²(U)`. -/
private theorem memLp_rescaledCoefficient_mulVec (a : CoefficientField d Λ) {ε : ℝ}
    (hε : 0 < ε) {U : Set (Vec d)} {h : Vec d → Vec d}
    (hh : MemLp h 2 (volume.restrict U)) :
    MemLp (fun x => (a (ε⁻¹ • x)).mulVec (h x)) 2 (volume.restrict U) := by
  have hmeasv : AEStronglyMeasurable (fun x => (a (ε⁻¹ • x)).mulVec (h x))
      (volume.restrict U) :=
    aestronglyMeasurable_mulVec_of_entries (A := fun x => a (ε⁻¹ • x))
      (fun i j => (aestronglyMeasurable_rescaledCoefficient_entry a hε i j).restrict)
      hh.aestronglyMeasurable
  refine memLp_pi_iff.mpr fun i => ?_
  have hmeas := aestronglyMeasurable_vec_iff_coord.1 hmeasv i
  have hg : MemLp (fun x => |Λ| * ∑ j, ‖h x j‖) 2 (volume.restrict U) :=
    (memLp_finsetSum Finset.univ fun j _ => (hh.eval j).norm).const_mul |Λ|
  refine hg.of_le hmeas (Filter.Eventually.of_forall fun x => ?_)
  have hn : 0 ≤ |Λ| * ∑ j, ‖h x j‖ :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn, Real.norm_eq_abs]
  have e1 := abs_coord_le_euclideanNorm ((a (ε⁻¹ • x)).mulVec (h x)) i
  have e2 : euclideanNorm ((a (ε⁻¹ • x)).mulVec (h x)) ≤ |Λ| * euclideanNorm (h x) := by
    rw [euclideanNorm, euclideanNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (euclideanSq_coefficient_mulVec_le_sq a (ε⁻¹ • x) (h x))
  have e3 := euclideanNorm_le_sum_abs_apply (h x)
  simp only [Real.norm_eq_abs]
  calc |(a (ε⁻¹ • x)).mulVec (h x) i| ≤ euclideanNorm ((a (ε⁻¹ • x)).mulVec (h x)) := e1
    _ ≤ |Λ| * euclideanNorm (h x) := e2
    _ ≤ |Λ| * ∑ j, |h x j| := mul_le_mul_of_nonneg_left e3 (abs_nonneg _)

/-! ## The `L²` norm of the Euclidean length -/

/-- The `L²` norm of `|f|` is the square root of the integral of `|f|²`, so that it is monotone in
`∫ |f|²`. -/
private theorem eLpNorm_euclideanNorm_two_le_of_integral_le {μ : Measure (Vec d)}
    {f g : Vec d → Vec d} (hf : Integrable (fun x => euclideanSq (f x)) μ)
    (hg : Integrable (fun x => euclideanSq (g x)) μ)
    (h : ∫ x, euclideanSq (f x) ∂μ ≤ ∫ x, euclideanSq (g x) ∂μ) :
    eLpNorm (fun x => euclideanNorm (f x)) 2 μ ≤ eLpNorm (fun x => euclideanNorm (g x)) 2 μ := by
  have key : ∀ {k : Vec d → Vec d}, Integrable (fun x => euclideanSq (k x)) μ →
      eLpNorm (fun x => euclideanNorm (k x)) 2 μ =
        ENNReal.ofReal (∫ x, euclideanSq (k x) ∂μ) ^ ((1 : ℝ) / 2) := by
    intro k hk
    have hmeas : AEStronglyMeasurable (fun x => euclideanNorm (k x)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hk.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
      ofReal_integral_eq_lintegral_ofReal hk
        (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _)]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun x => ?_
    have hn : 0 ≤ euclideanNorm (k x) := Real.sqrt_nonneg _
    have hsq : euclideanNorm (k x) ^ 2 = euclideanSq (k x) :=
      Real.sq_sqrt (euclideanSq_nonneg _)
    rw [Real.enorm_of_nonneg hn, ENNReal.ofReal_rpow_of_nonneg hn (by norm_num),
      Real.rpow_two, hsq]
  rw [key hf, key hg]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by norm_num)

/-! ## The pairing -/

/-- **The energy estimate of (6.56)**: if `z ∈ H¹₀(U)` has weak gradient `h`, `F ∈ L²(U)` and the
field `a^ε h + F` is weakly divergence free in `U`, then `‖h‖_{L²(U)} ≤ ‖F‖_{L²(U)}`. -/
private theorem eLpNorm_le_of_weakDivergence_pairing (a : CoefficientField d Λ) {ε : ℝ}
    (hε : 0 < ε) {U : Set (Vec d)} {z : Vec d → ℝ} {h F : Vec d → Vec d} (hz : H01 U z h)
    (hF : MemLp F 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (h x) + F x) (fun _ => 0)) :
    eLpNorm (fun x => euclideanNorm (h x)) 2 (volume.restrict U) ≤
      eLpNorm (fun x => euclideanNorm (F x)) 2 (volume.restrict U) := by
  have hh : MemLp h 2 (volume.restrict U) := hz.2.1
  have hAh := memLp_rescaledCoefficient_mulVec a hε hh
  have hpair : ∫ x in U, dot ((a (ε⁻¹ • x)).mulVec (h x) + F x) (h x) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 (hAh.add hF) hdiv hz
  have i1 := integrable_dot_of_memLp_two hAh hh
  have i2 := integrable_dot_of_memLp_two hF hh
  have hSh := integrable_euclideanSq_of_memLp hh
  have hSF := integrable_euclideanSq_of_memLp hF
  have hsplit : ∫ x in U, dot ((a (ε⁻¹ • x)).mulVec (h x) + F x) (h x) =
      (∫ x in U, dot ((a (ε⁻¹ • x)).mulVec (h x)) (h x)) + ∫ x in U, dot (F x) (h x) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have p1 : ∀ x, euclideanSq (h x) ≤ dot ((a (ε⁻¹ • x)).mulVec (h x)) (h x) := fun x => by
    have hc : dot ((a (ε⁻¹ • x)).mulVec (h x)) (h x) = dot (h x) ((a (ε⁻¹ • x)).mulVec (h x)) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hc]
    exact (a.elliptic (ε⁻¹ • x) (h x)).1
  have p2 : ∀ x, -dot (F x) (h x) ≤ 1 / 2 * euclideanSq (h x) + 1 / 2 * euclideanSq (F x) :=
    fun x => by
      have hs := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => (show -(F x i * h x i) ≤ 1 / 2 * (h x i * h x i) + 1 / 2 * (F x i * F x i) by
          nlinarith [sq_nonneg (F x i + h x i)]))
      simp only [dot, euclideanSq]
      simpa only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using hs
  have c1 : ∫ x in U, euclideanSq (h x) ≤
      ∫ x in U, dot ((a (ε⁻¹ • x)).mulVec (h x)) (h x) := integral_mono hSh i1 p1
  have c2 : ∫ x in U, -dot (F x) (h x) ≤
      ∫ x in U, (1 / 2 * euclideanSq (h x) + 1 / 2 * euclideanSq (F x)) :=
    integral_mono i2.neg ((hSh.const_mul _).add (hSF.const_mul _)) p2
  rw [integral_neg, integral_add (hSh.const_mul _) (hSF.const_mul _), integral_const_mul,
    integral_const_mul] at c2
  have hST : ∫ x in U, euclideanSq (h x) ≤ ∫ x in U, euclideanSq (F x) := by
    linarith
  exact eLpNorm_euclideanNorm_two_le_of_integral_le hSh hSF hST

/-! ## `W^{1,p}(ℝ^d) ⊆ H¹_loc(ℝ^d)` -/

private theorem isH1Loc_of_isW1p_estimate656 {p : ℝ≥0∞} (hp : 2 ≤ p) {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (h : IsW1p Set.univ p u Du) : IsH1Loc u Du := by
  refine ⟨fun R _ => ?_, h.2.2⟩
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_zero_lt_top R).ne
  have hu := h.1
  have hD := h.2.1
  rw [Measure.restrict_univ] at hu hD
  exact ⟨(hu.mono_measure Measure.restrict_le_self).mono_exponent hp,
    (hD.mono_measure Measure.restrict_le_self).mono_exponent hp⟩

/-! ## The estimate (6.56) -/

/-- **The estimate (6.56)** of the proof of Theorem 6.11. -/
theorem estimate_6_56 : estimate_6_56_statement := by
  intro d Λ α p hd hα hα1 hp U hUo hUb
  obtain ⟨C, hC, hmain⟩ := eLpNorm_twoScaleFlux_le_twoScaleXOn Λ α p hd hα hα1 hp U hUo hUb
  refine ⟨C, hC, ?_⟩
  intro a aBar hsym hell D ε hε hε2 u Du D2u hW hW2 uε gε hH1 hdiv1 Dw hDw vε gv hH2 hdiv2
  have hE0 := hmain a aBar hsym hell D ε hε hε2 u Du D2u hW hW2
  by_cases hFtop : eLpNorm (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x)) 2
      (volume.restrict U) = ⊤
  · exact (le_top.trans hFtop.ge).trans hE0
  refine le_trans ?_ hE0
  have hu : IsH1Loc u Du := isH1Loc_of_isW1p_estimate656 hp.le hW
  -- the explicit weak gradient of `w^ε` agrees with `Dw` almost everywhere in `U`
  have hDw0 := hasWeakGradient_twoScaleExpansion D hε hu
  have hae : Dw =ᵐ[volume.restrict U] twoScaleExpansionGradient ε Du D.φ D.Dφ :=
    hasWeakGradient_ae_eq_of_isOpen hUo hDw hDw0.mono_univ
  -- (6.27) in `U`, for `Dw`
  have hA3' := (hasWeakDivergence_twoScale_explicit D hε hu).mono_univ (U := U)
  have hA3 : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (Dw x) - aBar.mulVec (Du x) -
      twoScaleFlux a aBar ε u Du D.φ D.S x) (fun _ => 0) := by
    refine hA3'.congr_ae_restrict hUo ?_
    filter_upwards [hae] with x hx
    rw [hx]
  -- `F^ε ∈ L²(U)`
  have hFmeas : AEStronglyMeasurable (twoScaleFlux a aBar ε u Du D.φ D.S)
      (volume.restrict U) := by
    have hDw0m : AEStronglyMeasurable (twoScaleExpansionGradient ε Du D.φ D.Dφ)
        (volume.restrict U) :=
      (aestronglyMeasurable_vec_iff_coord.2 fun i =>
        (locallyIntegrableOn_univ.1 (hDw0 i).2.1).aestronglyMeasurable).restrict
    have hDum : AEStronglyMeasurable Du (volume.restrict U) :=
      (aestronglyMeasurable_vec_iff_coord.2 fun i =>
        (locallyIntegrableOn_univ.1 (hW.2.2 i).2.1).aestronglyMeasurable).restrict
    have h1 : AEStronglyMeasurable (fun x => (a (ε⁻¹ • x)).mulVec
        (twoScaleExpansionGradient ε Du D.φ D.Dφ x)) (volume.restrict U) :=
      aestronglyMeasurable_mulVec_of_entries (A := fun x => a (ε⁻¹ • x))
        (fun i j => (aestronglyMeasurable_rescaledCoefficient_entry a hε i j).restrict) hDw0m
    have h2 : AEStronglyMeasurable (fun x => aBar.mulVec (Du x)) (volume.restrict U) :=
      aestronglyMeasurable_mulVec_of_entries (A := fun _ => aBar)
        (fun i j => aestronglyMeasurable_const) hDum
    have h3 : AEStronglyMeasurable (fun x => (a (ε⁻¹ • x)).mulVec
        (twoScaleExpansionGradient ε Du D.φ D.Dφ x) - aBar.mulVec (Du x) -
        twoScaleFlux a aBar ε u Du D.φ D.S x) (volume.restrict U) :=
      aestronglyMeasurable_vec_iff_coord.2 fun i =>
        ((locallyIntegrableOn_univ.1
          ((hasWeakDivergence_twoScale_explicit D hε hu).1 i)).aestronglyMeasurable).restrict
    have e : twoScaleFlux a aBar ε u Du D.φ D.S = fun x => ((a (ε⁻¹ • x)).mulVec
        (twoScaleExpansionGradient ε Du D.φ D.Dφ x) - aBar.mulVec (Du x)) -
        ((a (ε⁻¹ • x)).mulVec (twoScaleExpansionGradient ε Du D.φ D.Dφ x) -
          aBar.mulVec (Du x) - twoScaleFlux a aBar ε u Du D.φ D.S x) := by
      funext x
      rw [sub_sub_cancel]
    rw [e]
    exact (h1.sub h2).sub h3
  have hF2 : MemLp (twoScaleFlux a aBar ε u Du D.φ D.S) 2 (volume.restrict U) := by
    refine memLp_pi_iff.mpr fun i => ?_
    have hle : eLpNorm (fun x => twoScaleFlux a aBar ε u Du D.φ D.S x i) 2 (volume.restrict U) ≤
        eLpNorm (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x)) 2
          (volume.restrict U) := by
      refine eLpNorm_mono (aestronglyMeasurable_vec_iff_coord.1 hFmeas i) fun x => ?_
      have hn : 0 ≤ euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x) := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hn]
      exact abs_coord_le_euclideanNorm _ i
    exact lt_of_le_of_lt hle (lt_top_iff_ne_top.2 hFtop)
  -- `z^ε ∈ H¹₀(U)` with weak gradient `gε + gv - Dw`
  have hz : H01 U (fun x => (uε x - u x) + 1 * (vε x -
      (twoScaleExpansion ε u Du D.φ x - u x))) (fun x => gε x + gv x - Dw x) :=
    (hH1.add_smul hH2 1).congr (fun _ => rfl) fun x => by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      ring
  -- the combined field `a^ε ∇z + F^ε` is weakly divergence free in `U`
  have hsum := hasWeakDivergence_add (hasWeakDivergence_add hdiv1 hdiv2)
    (hasWeakDivergence_const_smul hA3 (-1))
  simp only [add_zero, mul_zero] at hsum
  have hdiv : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x + gv x - Dw x) +
      twoScaleFlux a aBar ε u Du D.φ D.S x) (fun _ => 0) := by
    refine hsum.congr_ae_restrict hUo (Filter.Eventually.of_forall fun x => ?_)
    funext i
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  exact eLpNorm_le_of_weakDivergence_pairing a hε hz hF2 hdiv

end QSH
