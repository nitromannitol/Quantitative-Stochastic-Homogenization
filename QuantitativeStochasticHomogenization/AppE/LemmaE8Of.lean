import QuantitativeStochasticHomogenization.AppE.CauchyDirichletBallStatement
import QuantitativeStochasticHomogenization.AppE.PropositionE3Balls
import QuantitativeStochasticHomogenization.AppE.LemmaE7
import QuantitativeStochasticHomogenization.AppE.LemmaE4
import QuantitativeStochasticHomogenization.AppE.HolderRepresentative
import QuantitativeStochasticHomogenization.AppE.CauchyDirichletSlices
import QuantitativeStochasticHomogenization.Ch08.Sec02.DirichletZero

/-!
# Appendix E: Lemma E.8 from Proposition E.3 (the printed proof)

Armstrong–Kuusi–Mourrat, Lemma E.8 and its proof, AKM.txt 30603-30752. The printed step is
proved; input: the ball case of Proposition E.3 (`propositionE3_balls_statement`, which has no
printed proof). The Cauchy–Dirichlet problem (E.34) on a ball
(`cauchyDirichletBall_existence_statement`, AKM.txt 30656-30667) is proved
(`CauchyDirichlet.cauchyDirichletBall_existence`).

This file is written step by step, in the order of the printed proof.

## Step 1 (AKM.txt 30657-30677)
"For each δ ∈ (0, ½], let u_δ solve the equation (E.34) where γδ is a smooth function with unit
mass supported in Bδ such that 0 ⩽ γδ ⩽ 2|Bδ|⁻¹. Extend u_δ to be zero on
(0, ∞) × (Rd \ B1/δ(y)). By the maximum principle, 0 ⩽ u_δ ⩽ 2|Bδ|⁻¹, and, by Proposition E.3,
u_δ is continuous on [0, ∞) × Rd. Lemma E.7 then yields that, for every t > 0, (E.35)."

* `gammaDelta`: the function `γ_δ`, a normalized smooth bump (`ContDiffBump.normed`) with outer
  radius `δ` and inner radius `δ / 2^{1/(d+1)}`, so that `0 ⩽ γ_δ ⩽ 2|B_δ|⁻¹` (AKM.txt 30665-30666).
* `exists_uDelta`: the solution `u_δ` of (E.34), extended by zero (AKM.txt 30656-30667).
* `uDelta_bounds`: by the maximum principle, `0 ⩽ u_δ ⩽ 2|B_δ|⁻¹` (AKM.txt 30666-30667).
* `uDelta_E35`: (E.35) by Lemma E.7 (AKM.txt 30668-30670).
* `uDelta_dirichletZero`: `u_δ - γ_δ ∈ H¹_par,⊔((0, T) × B_{1/δ})`, the boundary condition used by
  Proposition E.3 (AKM.txt 30667).
* `uDelta_continuous`: by Proposition E.3, `u_δ` has a continuous representative on
  `(0, ∞) × B_{1/δ}` (AKM.txt 30667; DEVIATION: interior only, see its docstring).
-/

open MeasureTheory Set Filter Module
open scoped ENNReal Topology ContDiff

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-! ## Step 1: the datum `γ_δ` -/

/-- The ratio `K = 2^{1/(d+1)}` of the outer to the inner radius of `γ_δ`; `K^d ⩽ 2`. -/
def bumpRatio (d : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1))

theorem one_lt_bumpRatio : 1 < bumpRatio d :=
  Real.one_lt_rpow (by norm_num) (by positivity)

theorem bumpRatio_pos : 0 < bumpRatio d := zero_lt_one.trans one_lt_bumpRatio

theorem bumpRatio_pow_le : bumpRatio d ^ d ≤ 2 := by
  unfold bumpRatio
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (2 : ℝ) ^ (1 / ((d : ℝ) + 1) * d) ≤ (2 : ℝ) ^ (1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        linarith
    _ = 2 := Real.rpow_one 2

/-- The Euclidean space on which the bump of `γ_δ` is taken (`Vec d` carries the sup norm). -/
abbrev EVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The smooth bump at `0` of `EuclideanSpace ℝ (Fin d)` with outer radius `δ` and inner radius
`δ / K`. -/
def bumpDelta {δ : ℝ} (hδ : 0 < δ) : ContDiffBump (0 : EVec d) where
  rIn := δ / bumpRatio d
  rOut := δ
  rIn_pos := div_pos hδ bumpRatio_pos
  rIn_lt_rOut := div_lt_self hδ one_lt_bumpRatio

/-- **The datum `γ_δ` of (E.34)**: "a smooth function with unit mass supported in Bδ such that
0 ⩽ γδ ⩽ 2|Bδ|⁻¹" (AKM.txt 30665-30666), centred at `0`: the normalized bump of `bumpDelta`
read through `toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)`, so that it is supported in the Euclidean
ball `B_δ`. -/
def gammaDelta {δ : ℝ} (hδ : 0 < δ) (x : Vec d) : ℝ :=
  (bumpDelta (d := d) hδ).normed volume (WithLp.toLp 2 x)

/-- `toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)` as a measure-preserving equivalence. -/
theorem measurePreserving_toLp :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm

/-- The Euclidean ball of `Vec d` is the preimage of the ball of `EuclideanSpace ℝ (Fin d)`. -/
theorem ball_eq_preimage (r : ℝ) :
    ball (0 : Vec d) r = (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' Metric.ball (0 : EVec d) r := by
  ext x
  simp only [ball, mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_zero_right, sub_zero,
    MeasurableEquiv.coe_toLp]
  rw [euclideanNorm_eq_norm_toLp]

theorem volume_ball_eq (r : ℝ) :
    volume (ball (0 : Vec d) r) = volume (Metric.ball (0 : EVec d) r) := by
  rw [ball_eq_preimage, measurePreserving_toLp.measure_preimage_equiv]

variable {δ : ℝ} (hδ : 0 < δ)
include hδ

theorem gammaDelta_contDiff : ContDiff ℝ ∞ (gammaDelta (d := d) hδ) :=
  (bumpDelta hδ).contDiff_normed.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff

theorem gammaDelta_nonneg (x : Vec d) : 0 ≤ gammaDelta hδ x :=
  (bumpDelta hδ).nonneg_normed _

theorem integral_gammaDelta : ∫ x, gammaDelta (d := d) hδ x = 1 := by
  have h := measurePreserving_toLp.integral_comp' ((bumpDelta (d := d) hδ).normed volume)
  simp only [MeasurableEquiv.coe_toLp] at h
  show ∫ x, (bumpDelta (d := d) hδ).normed volume (WithLp.toLp 2 x) = 1
  exact h.trans (bumpDelta hδ).integral_normed

theorem gammaDelta_eq_zero {x : Vec d} (hx : x ∉ ball (0 : Vec d) δ) :
    gammaDelta hδ x = 0 := by
  by_contra h
  have : WithLp.toLp 2 x ∈ Function.support ((bumpDelta (d := d) hδ).normed volume) := h
  rw [(bumpDelta hδ).support_normed_eq] at this
  apply hx
  rw [ball_eq_preimage]
  exact this

theorem hasCompactSupport_gammaDelta : HasCompactSupport (gammaDelta (d := d) hδ) :=
  (bumpDelta hδ).hasCompactSupport_normed.comp_homeomorph
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph

theorem volume_ball_toReal_pos : 0 < (volume (ball (0 : Vec d) δ)).toReal := by
  rw [volume_ball_eq]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hδ).ne' measure_ball_lt_top.ne

/-- `γ_δ ⩽ 2|B_δ|⁻¹`. -/
theorem gammaDelta_le (x : Vec d) :
    gammaDelta hδ x ≤ 2 * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹ := by
  have hK := bumpRatio_pos (d := d)
  set f := bumpDelta (d := d) hδ
  have h1 := f.normed_le_div_measure_closedBall_rIn volume (WithLp.toLp 2 x)
  have hrIn : f.rIn = δ / bumpRatio d := rfl
  have hB1 : (0 : ℝ) < (volume (Metric.ball (0 : EVec d) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hballr : ∀ r : ℝ, 0 < r → (volume (Metric.ball (0 : EVec d) r)).toReal =
      r ^ d * (volume (Metric.ball (0 : EVec d) 1)).toReal := by
    intro r hr
    rw [Measure.addHaar_ball_of_pos volume _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hcl : (volume (Metric.ball (0 : EVec d) f.rIn)).toReal ≤
      volume.real (Metric.closedBall (0 : EVec d) f.rIn) :=
    ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono Metric.ball_subset_closedBall)
  have hpos : 0 < (volume (Metric.ball (0 : EVec d) f.rIn)).toReal := by
    rw [hballr _ f.rIn_pos]; have := f.rIn_pos; positivity
  have h2 : gammaDelta hδ x ≤ 1 / (volume (Metric.ball (0 : EVec d) f.rIn)).toReal :=
    h1.trans (one_div_le_one_div_of_le hpos hcl)
  rw [volume_ball_eq, hballr δ hδ]
  rw [hballr _ f.rIn_pos, hrIn, div_pow] at h2
  have hδd : 0 < δ ^ d := pow_pos hδ d
  have hKd : 0 < bumpRatio d ^ d := pow_pos hK d
  calc gammaDelta hδ x
      ≤ 1 / (δ ^ d / bumpRatio d ^ d * (volume (Metric.ball (0 : EVec d) 1)).toReal) := h2
    _ = bumpRatio d ^ d * (δ ^ d * (volume (Metric.ball (0 : EVec d) 1)).toReal)⁻¹ := by
        field_simp
    _ ≤ 2 * (δ ^ d * (volume (Metric.ball (0 : EVec d) 1)).toReal)⁻¹ := by
        gcongr
        exact bumpRatio_pow_le

theorem memLp_gammaDelta (p : ℝ≥0∞) (μ : Measure (Vec d)) [IsFiniteMeasureOnCompacts μ] :
    MemLp (gammaDelta (d := d) hδ) p μ :=
  (gammaDelta_contDiff hδ).continuous.memLp_of_hasCompactSupport (hasCompactSupport_gammaDelta hδ)

omit hδ in
/-- **Step 1: the solution `u_δ` of (E.34)** (AKM.txt 30656-30667), centred at the pole `0`, on
`[0, ∞) × B_{1/δ}`, extended by zero outside `B_{1/δ}`; from the solvability of the
Cauchy–Dirichlet problem on a ball (`cauchyDirichletBall_existence_statement`, for `d ≥ 1`). -/
theorem exists_uDelta {Λ : ℝ} (hd : 1 ≤ d) (hCD : cauchyDirichletBall_existence_statement d Λ)
    (a : CoefficientField d Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0),
      IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) ∧
      (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
        u.toFun (x, 0) = gammaDelta hδ x) ∧
      ∀ z : Vec d × ℝ, z.1 ∉ ball (0 : Vec d) (1 / δ) → u.toFun z = 0 ∧ u.grad z = 0 :=
  hCD hd a (1 / δ) (one_div_pos.2 hδ) (gammaDelta hδ) (memLp_gammaDelta hδ 2 _)

/-- The initial value of `u_δ` vanishes outside `B_δ` (all of `ℝ^d`, by the zero extension). -/
theorem uDelta_init_zero {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
      u.toFun (x, 0) = gammaDelta hδ x)
    (hext : ∀ z : Vec d × ℝ, z.1 ∉ ball (0 : Vec d) (1 / δ) → u.toFun z = 0) :
    ∀ᵐ x : Vec d, x ∉ ball (0 : Vec d) δ → u.toFun (x, 0) = 0 := by
  have h := (ae_restrict_iff' (MaximumPrinciple.isOpen_ball_zero _).measurableSet).1 hinit
  filter_upwards [h] with x hx hxδ
  by_cases hxB : x ∈ ball (0 : Vec d) (1 / δ)
  · rw [hx hxB, gammaDelta_eq_zero hδ hxδ]
  · exact hext (x, 0) hxB

/-- `0 ⩽ u_δ(0, ·) ⩽ 2|B_δ|⁻¹` on `B_{1/δ}`: the hypothesis (E.19) of Lemma E.7 with `M = 2`. -/
theorem uDelta_init_bounds {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
      u.toFun (x, 0) = gammaDelta hδ x) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
      0 ≤ u.toFun (x, 0) ∧
        u.toFun (x, 0) ≤ 2 * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹ := by
  filter_upwards [hinit] with x hx
  rw [hx]
  exact ⟨gammaDelta_nonneg hδ x, gammaDelta_le hδ x⟩

/-- **"By the maximum principle, 0 ⩽ u_δ ⩽ 2|B_δ|⁻¹"** (AKM.txt 30666-30667): at every time `t ⩾ 0`,
almost everywhere in `B_{1/δ}`. The maximum and minimum principles on `[0, T] × B_{1/δ}`,
`T = t + 1`, applied to the restriction of `u_δ`.
Filled gap: the library maximum principle assumes `1 ⩽ Λ`, which the book does not mention; it holds
for `d ⩾ 1` (`|ξ|² ⩽ ξ·aξ ⩽ Λ|ξ|²`), so the case `d = 0` is treated separately
(`lemma_E_8_zero`). -/
theorem uDelta_bounds {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (hu : IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0))
    (hH01 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t))
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
      u.toFun (x, 0) = gammaDelta hδ x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
      0 ≤ u.toFun (x, t) ∧
        u.toFun (x, t) ≤ 2 * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹ := by
  have hsub : Icc (0 : ℝ) (t + 1) ⊆ Ici 0 := Icc_subset_Ici_self
  set v := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hsub u with hv
  have hvs : IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Icc 0 (t + 1)) v
      (fun _ => 0) := E7.isParabolicSolution_restrict subset_rfl hsub hu
  have hvH : ∀ᵐ τ ∂(volume.restrict (Ioo (0 : ℝ) (t + 1))),
      H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice v.toFun τ) (PDE.parSlice v.grad τ) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hH01
  have hR : 0 < 1 / δ := one_div_pos.2 hδ
  have hb := uDelta_init_bounds hδ hinit
  have htI : t ∈ Icc (0 : ℝ) (t + 1) := ⟨ht, by linarith⟩
  have hmin := MaximumPrinciple.parabolic_minimum_principle hΛ a hR v hvs hvH
    (by filter_upwards [hb] with x hx; exact hx.1) htI
  have hV := volume_ball_toReal_pos (d := d) hδ
  have hmax := MaximumPrinciple.parabolic_maximum_principle hΛ a hR v hvs hvH
    (M := 2 * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹) (by positivity)
    (by filter_upwards [hb] with x hx; exact hx.2) htI
  filter_upwards [hmin, hmax] with x h1 h2
  exact ⟨h1, h2⟩

omit hδ in
/-- **(E.35)**: "Lemma E.7 then yields that, for every t > 0,
‖ψα,δ ∇u_δ‖_{L²((0,t)×B1/δ)} + ‖u_δ(t, ·)ψα,δ(t, ·)‖_{L²(B1/δ)} ⩽ C(t + δ²)^{d/4}"
(AKM.txt 30668-30670),
for `δ ⩽ δ₀(d, Λ)` and `α ∈ (0, Λ⁻¹)`; Lemma E.7 with `M = 2`.
Filled gap: the book uses Lemma E.7 for its `δ ∈ (0, ½]`; Lemma E.7 holds for `δ ⩽ δ₀(d, Λ)`, and
since `δ → 0` the restriction to `δ ⩽ min(δ₀, ½)` is harmless. -/
theorem uDelta_E35 {Λ : ℝ} :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ, ∀ δ (hδ : 0 < δ), δ ≤ δ₀ →
      ∀ (a : CoefficientField d Λ)
        (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)),
      IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0) →
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) →
      (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
        u.toFun (x, 0) = gammaDelta hδ x) →
      (∀ z : Vec d × ℝ, z.1 ∉ ball (0 : Vec d) (1 / δ) → u.toFun z = 0) →
      ∀ t : ℝ, 0 < t →
        eLpNorm (fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) 2
            (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) +
          eLpNorm (fun x => u.toFun (x, t) * greenWeight d α δ t x) 2
            (volume.restrict (ball (0 : Vec d) (1 / δ))) ≤
        ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4)) := by
  obtain ⟨δ₀, hδ₀, hE⟩ := lemma_E_7 d Λ
  refine ⟨δ₀, hδ₀, fun α hα => ?_⟩
  obtain ⟨C, hC⟩ := hE α hα
  refine ⟨C, fun δ hδ hδδ₀ a u hu hH01 hinit hext t ht => ?_⟩
  exact hC δ ⟨hδ, hδδ₀⟩ a u hu hH01 (uDelta_init_zero hδ hinit hext) 2 (by norm_num)
    (uDelta_init_bounds hδ hinit) t ht

/-! ## Step 1: "by Proposition E.3, u_δ is continuous" -/

omit hδ in
theorem norm_le_euclideanNorm (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

/-- `γ_δ` vanishes outside the closed Euclidean ball `{|x| ⩽ δ}`. -/
theorem tsupport_gammaDelta_subset :
    tsupport (gammaDelta (d := d) hδ) ⊆ {x : Vec d | euclideanNorm (x - 0) ≤ δ} := by
  refine closure_minimal (fun x hx => ?_) (isClosed_le
    (MaximumPrinciple.continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const)
  by_contra h
  exact hx (gammaDelta_eq_zero hδ fun hb => h (show euclideanNorm (x - 0) ≤ δ from le_of_lt hb))

theorem tsupport_gammaDelta_subset_ball (hδ1 : δ < 1) :
    tsupport (gammaDelta (d := d) hδ) ⊆ ball (0 : Vec d) (1 / δ) := by
  refine (tsupport_gammaDelta_subset hδ).trans fun x hx => ?_
  have : δ < 1 / δ := by rw [lt_div_iff₀ hδ]; nlinarith
  exact lt_of_le_of_lt hx this

/-- `u_δ - γ_δ ∈ H¹_par,⊔((0, T) × B_{1/δ})`: zero lateral values and `u_δ(0, ·) = γ_δ`. -/
theorem uDelta_dirichletZero (hδ1 : δ < 1) {T : ℝ}
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (hH01 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t))
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
      u.toFun (x, 0) = gammaDelta hδ x) :
    IsParabolicDirichletZero (ball (0 : Vec d) (1 / δ)) 0 T
      (fun z => u.toFun z - gammaDelta hδ z.1)
      (fun z => u.grad z - gradient (fun x' => gammaDelta hδ x') z.1) := by
  have hUo : IsOpen (ball (0 : Vec d) (1 / δ)) := MaximumPrinciple.isOpen_ball_zero _
  refine ⟨?_, fun ψ hψ => ?_⟩
  · have hγ : H01 (ball (0 : Vec d) (1 / δ)) (gammaDelta hδ) (gradient (gammaDelta hδ)) :=
      CauchyDirichlet.H01_of_contDiff_one hUo (MaximumPrinciple.volume_ball_zero_lt_top _).ne
        ((gammaDelta_contDiff hδ).of_le (by norm_num)) (hasCompactSupport_gammaDelta hδ)
        (tsupport_gammaDelta_subset_ball hδ hδ1)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hH01] with t ht
    exact ht.sub hγ
  · have hc := u.weakCont ψ hψ
    have h0 : Tendsto (fun t => ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, t) * ψ x)
        (𝓝[>] 0) (𝓝 (∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, 0) * ψ x)) :=
      ((hc 0 self_mem_Ici).tendsto).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hval : ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, 0) * ψ x =
        ∫ x in ball (0 : Vec d) (1 / δ), gammaDelta hδ x * ψ x :=
      integral_congr_ae (hinit.mono fun x hx => by simp only [hx])
    have hγi : Integrable (fun x => gammaDelta hδ x * ψ x)
        (volume.restrict (ball (0 : Vec d) (1 / δ))) :=
      (memLp_gammaDelta hδ 2 _).integrable_mul hψ.1
    have h1 := h0.sub_const (∫ x in ball (0 : Vec d) (1 / δ), gammaDelta hδ x * ψ x)
    rw [hval, sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← integral_sub (integrable_parSlice_mul_of_isL2c u (mem_Ici.2 (le_of_lt ht)) hψ) hγi]
    congr 1
    funext x
    ring

omit hδ in
/-- The cylinders `B_R × (n, n + 4R²)` cover `B_R × (0, ∞)` when `R > 1`. -/
theorem exists_cyl_index {R t : ℝ} (hR : 1 < R) (ht : 0 < t) :
    ∃ n : ℕ, (n : ℝ) < t ∧ t < n + 4 * R ^ 2 := by
  have hc : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨⌈t⌉₊ - 1, ?_, ?_⟩
  · rw [Nat.cast_sub hc, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one ht.le]
  · rw [Nat.cast_sub hc, Nat.cast_one]
    nlinarith [Nat.le_ceil t]

/-- The parabolic Hölder seminorm (exponent `1`) of `γ_δ(x)`, read on space-time, is finite. -/
theorem parabolicHolderSeminorm_gammaDelta_lt_top (V : Set (Vec d × ℝ)) :
    parabolicHolderSeminorm 1 V (fun z => gammaDelta hδ z.1) < ⊤ := by
  obtain ⟨L, hL⟩ := (gammaDelta_contDiff (d := d) hδ).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_gammaDelta hδ) (by simp)
  refine lt_of_le_of_lt (b := ENNReal.ofReal (L : ℝ))
    (iSup₂_le fun z _ => iSup₂_le fun w _ => ?_) ENNReal.ofReal_lt_top
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_one]
  rcases (HolderRep.parabolicDist_nonneg z w).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact L.2
  · rw [div_le_iff₀ hpos]
    have h1 := hL.dist_le_mul z.1 w.1
    rw [Real.dist_eq, dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    refine (norm_le_euclideanNorm _).trans ?_
    unfold parabolicDist
    linarith [Real.sqrt_nonneg |z.2 - w.2|]

/-- **"By Proposition E.3, u_δ is continuous"** (AKM.txt 30667), on `(0, ∞) × B_{1/δ}`:
Filled gap: the book says continuous on [0, ∞) × ℝ^d; only the interior (0, ∞) × B_{1/δ} is
proved (no boundary or initial-time regularity), which is what the limit δ → 0 on
(0, ∞) × ℝ^d (E.28) uses.
the canonical representative `HolderRep.holderRep u_δ` is continuous there and equals `u_δ`
almost everywhere. Proposition E.3 (ball case) is applied with `ψ = γ_δ(x)` on `(0, t₁) × B_{1/δ}`
at the point `(n + 4/δ², 0)` with `r = 2/δ`; the cylinder `Q_r ∩ (0, t₁) × B_{1/δ}` is
`(n, n + 4/δ²) × B_{1/δ}`, on which the essential Hölder seminorm is therefore finite. -/
theorem uDelta_continuous {Λ : ℝ} (hE3 : propositionE3_balls_statement d Λ) (hδ1 : δ < 1)
    (a : CoefficientField d Λ) {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (hu : IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0))
    (hH01 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t))
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
      u.toFun (x, 0) = gammaDelta hδ x) :
    ContinuousOn (HolderRep.holderRep u.toFun) (ball (0 : Vec d) (1 / δ) ×ˢ Ioi 0) ∧
      HolderRep.holderRep u.toFun =ᵐ[volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioi 0)]
        u.toFun := by
  obtain ⟨γ, hγ, C, hC⟩ := hE3
  have hR : 0 < 1 / δ := one_div_pos.2 hδ
  have hR1 : 1 < 1 / δ := by rw [lt_div_iff₀ hδ]; linarith
  set W : ℕ → Set (Vec d × ℝ) := fun n =>
    ball (0 : Vec d) (1 / δ) ×ˢ Ioo (n : ℝ) (n + 4 * (1 / δ) ^ 2)
  have hUo : IsOpen (ball (0 : Vec d) (1 / δ)) := MaximumPrinciple.isOpen_ball_zero _
  have hWo : ∀ n, IsOpen (W n) := fun n => hUo.prod isOpen_Ioo
  have hWsub : ∀ n, W n ⊆ ball (0 : Vec d) (1 / δ) ×ˢ Ici 0 := fun n =>
    prod_mono subset_rfl fun t ht => mem_Ici.2 ((Nat.cast_nonneg n).trans ht.1.le)
  have hWfin : ∀ n, volume (W n) ≠ ⊤ := fun n => by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (prod_mono subset_rfl
      (Ioo_subset_Icc_self))) ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (MaximumPrinciple.volume_ball_zero_lt_top _) measure_Icc_lt_top
  have hWint : ∀ n, IntegrableOn u.toFun (W n) := fun n => by
    have h2 : MemLp u.toFun 2 (volume.restrict (W n)) :=
      u.memL2.mono_measure (Measure.restrict_mono (hWsub n) le_rfl)
    have : IsFiniteMeasure (volume.restrict (W n)) := isFiniteMeasure_restrict.2 (hWfin n)
    exact h2.integrable one_le_two
  set β' : ℝ := min γ 1
  have hβ' : 0 < β' := lt_min hγ one_pos
  -- the essential seminorm on each cylinder is finite
  have hess : ∀ n, essParabolicHolderSeminorm β' (W n) u.toFun ≠ ⊤ := by
    intro n
    set t₁ : ℝ := n + 4 * (1 / δ) ^ 2 + 1
    have ht₁ : 0 < t₁ := by positivity
    have hsub : Ioo (0 : ℝ) t₁ ⊆ Ici 0 := fun t ht => mem_Ici.2 ht.1.le
    set v := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hsub u
    have hv : IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ioo 0 t₁) v (fun _ => 0) :=
      E7.isParabolicSolution_restrict subset_rfl hsub hu
    have hK : ∃ K : Set (Vec d), IsCompact K ∧ K ⊆ ball (0 : Vec d) (1 / δ) ∧
        ∀ z : Vec d × ℝ, z.1 ∉ K → (fun z : Vec d × ℝ => gammaDelta hδ z.1) z = 0 :=
      ⟨tsupport (gammaDelta hδ), hasCompactSupport_gammaDelta hδ,
        tsupport_gammaDelta_subset_ball hδ hδ1, fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
    have hx0 : (0 : Vec d) ∈ ball (0 : Vec d) (1 / δ) := by
      show euclideanNorm ((0 : Vec d) - 0) < 1 / δ
      simp [euclideanNorm, euclideanSq, dot, hδ]
    have htmem : (n : ℝ) + 4 * (1 / δ) ^ 2 ∈ Ioo (0 : ℝ) t₁ :=
      ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_pos_of_pos hR], by simp only [t₁]; linarith⟩
    have hr : 2 * (1 / δ) ≤ min (2 * (1 / δ)) (Real.sqrt (t₁ - 0)) := by
      refine le_min le_rfl ?_
      rw [sub_zero]
      refine Real.le_sqrt_of_sq_le ?_
      simp only [t₁]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hbound := hC 0 (1 / δ) hR 0 t₁ ht₁ 1 ⟨one_pos, le_rfl⟩ a
      (fun z => gammaDelta hδ z.1) ((gammaDelta_contDiff hδ).comp contDiff_fst) hK v hv
      (uDelta_dirichletZero hδ hδ1 hH01 hinit) 0 hx0 _ htmem (2 * (1 / δ)) (mul_pos two_pos hR) hr
    have hset : backwardCylinder (0 : Vec d) ((n : ℝ) + 4 * (1 / δ) ^ 2) (2 * (1 / δ)) ∩
        ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t₁ = W n := by
      simp only [backwardCylinder, W, prod_inter_prod]
      congr 1
      · exact inter_eq_right.2 fun x (hx : euclideanNorm (x - 0) < 1 / δ) =>
          show euclideanNorm (x - 0) < 2 * (1 / δ) from lt_trans hx (by linarith [hR])
      · ext t
        simp only [mem_inter_iff, mem_Ioo, t₁]
        constructor
        · rintro ⟨⟨h1, h2⟩, _, _⟩
          exact ⟨by nlinarith, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨by nlinarith, h2⟩, (Nat.cast_nonneg n).trans_lt h1, by linarith⟩
    have hset2 : backwardCylinder (0 : Vec d) ((n : ℝ) + 4 * (1 / δ) ^ 2) (2 * (2 * (1 / δ))) ∩
        ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t₁ ⊆ ball (0 : Vec d) (1 / δ) ×ˢ Ici 0 :=
      fun z hz => ⟨hz.2.1, mem_Ici.2 hz.2.2.1.le⟩
    rw [hset] at hbound
    -- the right-hand side is finite
    set V2 := backwardCylinder (0 : Vec d) ((n : ℝ) + 4 * (1 / δ) ^ 2) (2 * (2 * (1 / δ))) ∩
        ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t₁
    have hV2fin : volume V2 ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_right)) ?_)
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (MaximumPrinciple.volume_ball_zero_lt_top _) measure_Ioo_lt_top
    have hL2 : spaceTimeMeanLpNorm V2 2 v.toFun < ⊤ := by
      unfold spaceTimeMeanLpNorm
      have h2 : MemLp u.toFun 2 (volume.restrict V2) :=
        u.memL2.mono_measure (Measure.restrict_mono hset2 le_rfl)
      by_cases h0 : volume V2 = 0
      · rw [Measure.restrict_eq_zero.2 h0, smul_zero, eLpNorm_measure_zero]
        exact ENNReal.zero_lt_top
      · exact (h2.smul_measure (ENNReal.inv_ne_top.2 h0)).eLpNorm_lt_top
    have hsup : (⨆ z ∈ V2, ENNReal.ofReal |gammaDelta hδ z.1|) < ⊤ :=
      lt_of_le_of_lt (iSup₂_le fun z _ => ENNReal.ofReal_le_ofReal
        (by rw [abs_of_nonneg (gammaDelta_nonneg hδ _)]; exact gammaDelta_le hδ z.1))
        ENNReal.ofReal_lt_top
    have hrhs : ENNReal.ofReal C * (spaceTimeMeanLpNorm V2 2 v.toFun +
        ((⨆ z ∈ V2, ENNReal.ofReal |gammaDelta hδ z.1|) +
          ENNReal.ofReal ((1 / δ) ^ (1 : ℝ)) *
            parabolicHolderSeminorm 1 V2 (fun z => gammaDelta hδ z.1))) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hL2,
      ENNReal.add_lt_top.2 ⟨hsup, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (parabolicHolderSeminorm_gammaDelta_lt_top hδ V2)⟩⟩)
    have hlhs : ENNReal.ofReal ((2 * (1 / δ)) ^ min γ 1) *
        essParabolicHolderSeminorm (min γ 1) (W n) u.toFun < ⊤ :=
      lt_of_le_of_lt (le_add_left le_rfl) (lt_of_le_of_lt hbound hrhs)
    intro htop
    have hpos : ENNReal.ofReal ((2 * (1 / δ)) ^ min γ 1) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (mul_pos two_pos hR) _)).ne'
    rw [htop, ENNReal.mul_top hpos] at hlhs
    exact lt_irrefl _ hlhs
  have hcover : ball (0 : Vec d) (1 / δ) ×ˢ Ioi 0 = ⋃ n, W n := by
    ext z
    simp only [mem_prod, mem_Ioi, mem_iUnion, W, mem_Ioo]
    constructor
    · rintro ⟨hz, ht⟩
      obtain ⟨n, h1, h2⟩ := exists_cyl_index hR1 ht
      exact ⟨n, hz, h1, h2⟩
    · rintro ⟨n, hz, h1, _⟩
      exact ⟨hz, (Nat.cast_nonneg n).trans_lt h1⟩
  refine ⟨?_, ?_⟩
  · rw [hcover]
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    exact ((HolderRep.continuousOn_holderRep (hWo n) hβ' (hWint n) (hess n)).continuousAt
      ((hWo n).mem_nhds hn)).continuousWithinAt
  · rw [hcover, Filter.EventuallyEq, ae_restrict_iUnion_iff]
    exact fun n => HolderRep.holderRep_ae_eq (hWo n) hβ' (hWint n) (hess n)

/-! ## Step 1: the bounds uniform in `δ` ("by Lemma E.4 and Proposition E.3")

Lemma E.4 is not needed: the energy bound uniform in `δ` is the first term of (E.35)
(`uDelta_energy_le`, `uDelta_energy_le_far`); Proposition E.3 gives the rest. -/

omit hδ in
/-- The time cutoff `η_s`: `1` on `(-∞, s/2]`, `0` on `[s, ∞)`. -/
def etaCut (s t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - s / 2) / (s / 2))

omit hδ in
theorem etaCut_contDiff (s : ℝ) : ContDiff ℝ ∞ (etaCut s) := by
  unfold etaCut
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

omit hδ in
theorem etaCut_zero {s : ℝ} (hs : 0 < s) : etaCut s 0 = 1 := by
  unfold etaCut
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)), sub_zero]

omit hδ in
theorem etaCut_eq_zero {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) : etaCut s t = 0 := by
  unfold etaCut
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith), sub_self]

/-- `u_δ - η(t)γ_δ ∈ H¹_par,⊔((0, T) × B_{1/δ})` for a continuous `η` with `η(0) = 1`. -/
theorem uDelta_dirichletZero_eta (hδ1 : δ < 1) {T : ℝ} {η : ℝ → ℝ} (hη : Continuous η)
    (hη0 : η 0 = 1) {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (hH01 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t))
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
      u.toFun (x, 0) = gammaDelta hδ x) :
    IsParabolicDirichletZero (ball (0 : Vec d) (1 / δ)) 0 T
      (fun z => u.toFun z - η z.2 * gammaDelta hδ z.1)
      (fun z => u.grad z - gradient (fun x' => η z.2 * gammaDelta hδ x') z.1) := by
  have hUo : IsOpen (ball (0 : Vec d) (1 / δ)) := MaximumPrinciple.isOpen_ball_zero _
  refine ⟨?_, fun ψ hψ => ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hH01] with t ht
    have hγ : H01 (ball (0 : Vec d) (1 / δ)) (fun x => η t * gammaDelta hδ x)
        (gradient (fun x => η t * gammaDelta hδ x)) :=
      CauchyDirichlet.H01_of_contDiff_one hUo (MaximumPrinciple.volume_ball_zero_lt_top _).ne
        (contDiff_const.mul ((gammaDelta_contDiff hδ).of_le (by norm_num)))
        (hasCompactSupport_gammaDelta hδ).mul_left
        ((tsupport_mul_subset_right (f := fun _ => η t)).trans
          (tsupport_gammaDelta_subset_ball hδ hδ1))
    exact ht.sub hγ
  · have hc := u.weakCont ψ hψ
    have h0 : Tendsto (fun t => ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, t) * ψ x)
        (𝓝[>] 0) (𝓝 (∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, 0) * ψ x)) :=
      ((hc 0 self_mem_Ici).tendsto).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hval : ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, 0) * ψ x =
        ∫ x in ball (0 : Vec d) (1 / δ), gammaDelta hδ x * ψ x :=
      integral_congr_ae (hinit.mono fun x hx => by simp only [hx])
    have hγi : Integrable (fun x => gammaDelta hδ x * ψ x)
        (volume.restrict (ball (0 : Vec d) (1 / δ))) :=
      (memLp_gammaDelta hδ 2 _).integrable_mul hψ.1
    have hη' : Tendsto η (𝓝[>] 0) (𝓝 1) := by
      rw [← hη0]; exact hη.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h1 := h0.sub (hη'.mul_const (∫ x in ball (0 : Vec d) (1 / δ), gammaDelta hδ x * ψ x))
    rw [hval, one_mul, sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← integral_const_mul, ← integral_sub
      (integrable_parSlice_mul_of_isL2c u (mem_Ici.2 (le_of_lt ht)) hψ) (hγi.const_mul (η t))]
    congr 1
    funext x
    ring

/-- The body of `propositionE3_balls_statement` for given `γ` and `C` (definitionally equal), so
that the bounds below share one exponent `γ` and one constant `C`. -/
def propositionE3_balls_inner (d : ℕ) (Λ γ C : ℝ) : Prop :=
  ∀ (y : Vec d) (R : ℝ), 0 < R → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ β ∈ Ioc (0 : ℝ) 1, ∀ (a : CoefficientField d Λ) (ψ : Vec d × ℝ → ℝ), ContDiff ℝ ∞ ψ →
    (∃ K : Set (Vec d), IsCompact K ∧ K ⊆ ball y R ∧ ∀ z : Vec d × ℝ, z.1 ∉ K → ψ z = 0) →
    ∀ u : PDE.ParH1Function (ball y R) (Ioo t₀ t₁),
      IsParabolicSolution a (ball y R) (Ioo t₀ t₁) u (fun _ => 0) →
      IsParabolicDirichletZero (ball y R) t₀ t₁ (fun z => u.toFun z - ψ z)
        (fun z => u.grad z - gradient (fun x' => ψ (x', z.2)) z.1) →
      ∀ x ∈ ball y R, ∀ t ∈ Ioo t₀ t₁, ∀ r : ℝ, 0 < r → r ≤ min (2 * R) (Real.sqrt (t₁ - t₀)) →
        essSupNorm (backwardCylinder x t r ∩ ball y R ×ˢ Ioo t₀ t₁) u.toFun +
            ENNReal.ofReal (r ^ min γ β) *
              essParabolicHolderSeminorm (min γ β) (backwardCylinder x t r ∩ ball y R ×ˢ Ioo t₀ t₁)
                u.toFun ≤
          ENNReal.ofReal C *
            (spaceTimeMeanLpNorm (backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁) 2 u.toFun +
              ((⨆ z ∈ backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁, ENNReal.ofReal |ψ z|) +
                ENNReal.ofReal (R ^ β) * parabolicHolderSeminorm β
                  (backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁) ψ))

omit hδ in
/-- **Proposition E.3 (ball case) for `u_δ` after a time `s > 0`**: with the datum
`ψ = η_s(t)γ_δ(x)` (`etaCut`), which vanishes at times `⩾ s`, so on `Q_{2r}(t, x)` when
`t - 4r² ⩾ s`, the `L^∞` and Hölder norms of `u_δ` on `Q_r(t, x)` are bounded by its mean `L²`
norm on `Q_{2r}(t, x)` (intersected with `B_{1/δ} × (0, t + 4r²)`), with `C(d, Λ)`. -/
theorem uDelta_E3_bound {Λ γ₃ C : ℝ} (hC : propositionE3_balls_inner d Λ γ₃ C) :
    ∀ δ (hδ : 0 < δ), δ < 1 → ∀ (a : CoefficientField d Λ)
      (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)),
      IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0) →
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) →
      (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))), u.toFun (x, 0) = gammaDelta hδ x) →
      ∀ s : ℝ, 0 < s → ∀ x ∈ ball (0 : Vec d) (1 / δ), ∀ t r : ℝ, 0 < r → r ≤ 1 / δ →
        s ≤ t - 4 * r ^ 2 →
        essSupNorm (backwardCylinder x t r ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (t + 4 * r ^ 2))
            u.toFun +
          ENNReal.ofReal (r ^ min γ₃ 1) * essParabolicHolderSeminorm (min γ₃ 1)
            (backwardCylinder x t r ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (t + 4 * r ^ 2)) u.toFun ≤
        ENNReal.ofReal C * spaceTimeMeanLpNorm
          (backwardCylinder x t (2 * r) ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (t + 4 * r ^ 2)) 2
          u.toFun := by
  intro δ hδ hδ1 a u hu hH01 hinit s hs x hx t r hr hrR hst
  have hR : 0 < 1 / δ := one_div_pos.2 hδ
  set t₁ : ℝ := t + 4 * r ^ 2
  have ht₁ : 0 < t₁ := by simp only [t₁]; nlinarith
  have hsub : Ioo (0 : ℝ) t₁ ⊆ Ici 0 := fun τ hτ => mem_Ici.2 hτ.1.le
  set v := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hsub u
  have hv : IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ioo 0 t₁) v (fun _ => 0) :=
    E7.isParabolicSolution_restrict subset_rfl hsub hu
  set ψ : Vec d × ℝ → ℝ := fun z => etaCut s z.2 * gammaDelta hδ z.1 with hψ
  have hψc : ContDiff ℝ ∞ ψ :=
    ((etaCut_contDiff s).comp contDiff_snd).mul ((gammaDelta_contDiff hδ).comp contDiff_fst)
  have hK : ∃ K : Set (Vec d), IsCompact K ∧ K ⊆ ball (0 : Vec d) (1 / δ) ∧
      ∀ z : Vec d × ℝ, z.1 ∉ K → ψ z = 0 :=
    ⟨tsupport (gammaDelta hδ), hasCompactSupport_gammaDelta hδ,
      tsupport_gammaDelta_subset_ball hδ hδ1, fun z hz => by
        simp only [hψ, image_eq_zero_of_notMem_tsupport hz, mul_zero]⟩
  have htmem : t ∈ Ioo (0 : ℝ) t₁ := ⟨by nlinarith, by simp only [t₁]; nlinarith⟩
  have hr' : r ≤ min (2 * (1 / δ)) (Real.sqrt (t₁ - 0)) := by
    refine le_min (by linarith) ?_
    rw [sub_zero]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [t₁]
    nlinarith
  have hbound := hC 0 (1 / δ) hR 0 t₁ ht₁ 1 ⟨one_pos, le_rfl⟩ a ψ hψc hK v hv
    (uDelta_dirichletZero_eta hδ hδ1 (etaCut_contDiff s).continuous (etaCut_zero hs) hH01 hinit)
    x hx t htmem r hr hr'
  have hzero : ∀ z ∈ backwardCylinder x t (2 * r) ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t₁,
      ψ z = 0 := by
    intro z hz
    have h1 : t - (2 * r) ^ 2 < z.2 := hz.1.2.1
    simp only [hψ, etaCut_eq_zero hs (by nlinarith), zero_mul]
  have hsup0 : (⨆ z ∈ backwardCylinder x t (2 * r) ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t₁,
      ENNReal.ofReal |ψ z|) = 0 :=
    le_antisymm (iSup₂_le fun z hz => by rw [hzero z hz]; simp) bot_le
  have hhol0 : parabolicHolderSeminorm 1
      (backwardCylinder x t (2 * r) ∩ ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t₁) ψ = 0 :=
    le_antisymm (iSup₂_le fun z hz => iSup₂_le fun w hw => by
      rw [hzero z hz, hzero w hw]; simp) bot_le
  rw [hsup0, hhol0, mul_zero, add_zero, add_zero] at hbound
  exact hbound

omit hδ in
/-- `∫⁻ g² = ‖g‖²_{L²}`. -/
theorem lintegral_ofReal_sq_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ = eLpNorm g 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg,
    ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

omit hδ in
/-- **The slices of `u_δ` from (E.35)**: since `ψ_{α,δ} ⩾ (t + δ²)^{d/2}`,
`∫_{B_{1/δ}} u_δ(t, ·)² ⩽ (2C)² t^{-d/2}`, uniformly in `δ`. -/
theorem slice_lintegral_le {α C t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) {u : Vec d × ℝ → ℝ}
    {S : Set (Vec d)}
    (hE : eLpNorm (fun x => u (x, t) * greenWeight d α δ t x) 2 (volume.restrict S) ≤
      ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4))) :
    ∫⁻ x in S, ENNReal.ofReal (u (x, t) ^ 2) ≤
      ENNReal.ofReal ((C * 2) ^ 2 * t ^ (-(d : ℝ) / 2)) := by
  have hσ : 0 < t + δ ^ 2 := by positivity
  set c : ℝ := (t + δ ^ 2) ^ ((d : ℝ) / 2) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hσ _
  have hw : ∀ x, c ≤ greenWeight d α δ t x := fun x => by
    unfold greenWeight
    refine le_mul_of_one_le_right hc0.le (Real.one_le_exp ?_)
    have := euclideanSq_nonneg' x
    positivity
  have hpt : ∀ x, ENNReal.ofReal (u (x, t) ^ 2) ≤
      ENNReal.ofReal ((c ^ 2)⁻¹) * ENNReal.ofReal ((u (x, t) * greenWeight d α δ t x) ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hw2 : c ^ 2 ≤ greenWeight d α δ t x ^ 2 := pow_le_pow_left₀ hc0.le (hw x) 2
    calc u (x, t) ^ 2 = (c ^ 2)⁻¹ * (u (x, t) ^ 2 * c ^ 2) := by field_simp
      _ ≤ (c ^ 2)⁻¹ * (u (x, t) ^ 2 * greenWeight d α δ t x ^ 2) := by gcongr
      _ = (c ^ 2)⁻¹ * (u (x, t) * greenWeight d α δ t x) ^ 2 := by ring
  calc ∫⁻ x in S, ENNReal.ofReal (u (x, t) ^ 2)
      ≤ ∫⁻ x in S, ENNReal.ofReal ((c ^ 2)⁻¹) *
          ENNReal.ofReal ((u (x, t) * greenWeight d α δ t x) ^ 2) := lintegral_mono hpt
    _ = ENNReal.ofReal ((c ^ 2)⁻¹) *
          eLpNorm (fun x => u (x, t) * greenWeight d α δ t x) 2 (volume.restrict S) ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_sq_eq _
          (aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE))]
    _ ≤ ENNReal.ofReal ((c ^ 2)⁻¹) * ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4)) ^ 2 := by
        gcongr
    _ ≤ ENNReal.ofReal ((C * 2) ^ 2 * (t + δ ^ 2) ^ (-(d : ℝ) / 2)) := by
        by_cases hC : 0 ≤ C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4)
        · apply le_of_eq
          rw [← ENNReal.ofReal_pow hC, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1 : ((t + δ ^ 2) ^ ((d : ℝ) / 4)) ^ 2 = (t + δ ^ 2) ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le]; norm_num; ring_nf
          have h2 : (c ^ 2)⁻¹ = (t + δ ^ 2) ^ (-(d : ℝ) / 2) * ((t + δ ^ 2) ^ ((d : ℝ) / 2))⁻¹ := by
            rw [hc, neg_div, Real.rpow_neg hσ.le]; ring
          rw [mul_pow, mul_pow, h1, h2]
          field_simp
        · rw [ENNReal.ofReal_of_nonpos (not_le.1 hC).le]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          exact zero_le
    _ ≤ ENNReal.ofReal ((C * 2) ^ 2 * t ^ (-(d : ℝ) / 2)) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact Real.rpow_le_rpow_of_nonpos ht (by nlinarith) (by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          linarith)

omit hδ in
/-- **Mean `L²` norm on a cylinder from the slices** (Tonelli; no measurability in the slices):
if `∫_S u(·, t)² ⩽ K` for `t ∈ (a, b)`, then `⨍_{S × (a, b)} u² ⩽ K / |S|`. -/
theorem mean_sq_le_of_slices {u : Vec d × ℝ → ℝ} {S : Set (Vec d)} {a b K : ℝ} (hab : a < b)
    (hm : AEStronglyMeasurable u (volume.restrict (S ×ˢ Ioo a b)))
    (hS0 : volume S ≠ 0) (hSt : volume S ≠ ⊤)
    (hslice : ∀ t ∈ Ioo a b, ∫⁻ x in S, ENNReal.ofReal (u (x, t) ^ 2) ≤ ENNReal.ofReal K) :
    spaceTimeMeanLpNorm (S ×ˢ Ioo a b) 2 u ^ 2 ≤ ENNReal.ofReal K / volume S := by
  have hV : volume (S ×ˢ Ioo a b) = volume S * ENNReal.ofReal (b - a) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have hB0 : ENNReal.ofReal (b - a) ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hBt : ENNReal.ofReal (b - a) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold spaceTimeMeanLpNorm
  rw [← lintegral_ofReal_sq_eq _ (hm.smul_measure _), lintegral_smul_measure]
  have hint : ∫⁻ z in S ×ˢ Ioo a b, ENNReal.ofReal (u z ^ 2) ≤
      ENNReal.ofReal K * ENNReal.ofReal (b - a) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← lintegral_prod_swap (fun z => ENNReal.ofReal (u z ^ 2))]
    refine (lintegral_prod_le _).trans ?_
    calc ∫⁻ t in Ioo a b, ∫⁻ x in S, ENNReal.ofReal (u (Prod.swap (t, x)) ^ 2)
        ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal K := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          exact hslice t ht
      _ = ENNReal.ofReal K * ENNReal.ofReal (b - a) := by
          rw [setLIntegral_const, Real.volume_Ioo]
  rw [hV]
  calc (volume S * ENNReal.ofReal (b - a))⁻¹ * ∫⁻ z in S ×ˢ Ioo a b, ENNReal.ofReal (u z ^ 2)
      ≤ (volume S * ENNReal.ofReal (b - a))⁻¹ * (ENNReal.ofReal K * ENNReal.ofReal (b - a)) := by
        gcongr
    _ = ENNReal.ofReal K / volume S := by
        rw [ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt)]
        calc (volume S)⁻¹ * (ENNReal.ofReal (b - a))⁻¹ * (ENNReal.ofReal K * ENNReal.ofReal (b - a))
            = (volume S)⁻¹ * ENNReal.ofReal K *
                ((ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (b - a)) := by ring
          _ = ENNReal.ofReal K / volume S := by
            rw [ENNReal.inv_mul_cancel hB0 hBt, mul_one, div_eq_mul_inv, mul_comm]

omit hδ in
/-- **The mean `L²` norm of `u_δ` on cylinders after a time `s > 0`, uniformly in `δ`**: from
(E.35) (`uDelta_E35`, constant `C`) through `slice_lintegral_le`:
`⨍_{S × (a, b)} u_δ² ⩽ (2C)² s^{-d/2} / |S|` for `S ⊆ B_{1/δ}` and `s ⩽ a < b`. -/
theorem uDelta_mean_sq_le {α C : ℝ} (hα : 0 ≤ α)
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (hE : ∀ t : ℝ, 0 < t →
        eLpNorm (fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) 2
            (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) +
          eLpNorm (fun x => u.toFun (x, t) * greenWeight d α δ t x) 2
            (volume.restrict (ball (0 : Vec d) (1 / δ))) ≤
        ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4)))
    {S : Set (Vec d)} (hS : S ⊆ ball (0 : Vec d) (1 / δ)) (hS0 : volume S ≠ 0)
    (hSt : volume S ≠ ⊤) {s a b : ℝ} (hs : 0 < s) (hsa : s ≤ a) (hab : a < b) :
    spaceTimeMeanLpNorm (S ×ˢ Ioo a b) 2 u.toFun ^ 2 ≤
      ENNReal.ofReal ((C * 2) ^ 2 * s ^ (-(d : ℝ) / 2)) / volume S := by
  have hsub : S ×ˢ Ioo a b ⊆ ball (0 : Vec d) (1 / δ) ×ˢ Ici 0 :=
    prod_mono hS fun τ hτ => mem_Ici.2 (by linarith [hτ.1])
  refine mean_sq_le_of_slices hab
    (u.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)) hS0 hSt
    fun t ht => ?_
  have ht0 : 0 < t := by linarith [ht.1]
  have h1 : eLpNorm (fun x => u.toFun (x, t) * greenWeight d α δ t x) 2 (volume.restrict S) ≤
      ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4)) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl)).trans (le_add_self.trans (hE t ht0))
  refine (slice_lintegral_le hα ht0 h1).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact Real.rpow_le_rpow_of_nonpos hs (by linarith [ht.1]) (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith)

end E8

end QSH
