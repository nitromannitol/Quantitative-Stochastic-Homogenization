import QuantitativeStochasticHomogenization.AppE.CauchyDirichletBallStatement
import QuantitativeStochasticHomogenization.AppE.PropositionE3Balls
import QuantitativeStochasticHomogenization.AppE.LemmaE7
import QuantitativeStochasticHomogenization.AppE.LemmaE4
import QuantitativeStochasticHomogenization.AppE.HolderRepresentative
import QuantitativeStochasticHomogenization.AppE.CauchyDirichletSlices
import QuantitativeStochasticHomogenization.Ch08.Sec02.DirichletZero

/-!
# Appendix E: Lemma E.8 from Proposition E.3 (the printed proof; inputs open)

Armstrong–Kuusi–Mourrat, Lemma E.8 and its proof, AKM.txt 30603-30752. The printed step is
proved; its inputs are open: the ball case of Proposition E.3 (`propositionE3_balls_statement`,
which has no printed proof) and the solvability of the Cauchy–Dirichlet problem (E.34) on a ball
(`cauchyDirichletBall_existence_statement`, library statement behind AKM.txt 30656-30667).

This file is written step by step, in the order of the printed proof.

## Step 1 (AKM.txt 30656-30676)
"For each δ ∈ (0, ½], let u_δ solve the equation (E.34) where γδ is a smooth function with unit
mass supported in Bδ such that 0 ⩽ γδ ⩽ 2|Bδ|⁻¹. Extend u_δ to be zero on
(0, ∞) × (Rd \ B1/δ(y)). By the maximum principle, 0 ⩽ u_δ ⩽ 2|Bδ|⁻¹, and, by Proposition E.3,
u_δ is continuous on [0, ∞) × Rd. Lemma E.7 then yields that, for every t > 0, (E.35)."

* `gammaDelta`: the function `γ_δ`, a normalized smooth bump (`ContDiffBump.normed`) with outer
  radius `δ` and inner radius `δ / 2^{1/(d+1)}`, so that `0 ⩽ γ_δ ⩽ 2|B_δ|⁻¹`.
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
0 ⩽ γδ ⩽ 2|Bδ|⁻¹" (AKM.txt 30663-30664), centred at `0`: the normalized bump of `bumpDelta`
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
  (bumpDelta hδ).contDiff_normed.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff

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
  calc gammaDelta hδ x ≤ 1 / (δ ^ d / bumpRatio d ^ d * (volume (Metric.ball (0 : EVec d) 1)).toReal) := h2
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

/-- **"By the maximum principle, 0 ⩽ u_δ ⩽ 2|B_δ|⁻¹"** (AKM.txt 30666): at every time `t ⩾ 0`,
almost everywhere in `B_{1/δ}`. The maximum and minimum principles on `[0, T] × B_{1/δ}`,
`T = t + 1`, applied to the restriction of `u_δ`. -/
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
‖ψα,δ ∇u_δ‖_{L²((0,t)×B1/δ)} + ‖u_δ(t, ·)ψα,δ(t, ·)‖_{L²(B1/δ)} ⩽ C(t + δ²)^{d/4}" (AKM.txt 30668-30670),
for `δ ⩽ δ₀(d, Λ)` and `α ∈ (0, Λ⁻¹)`; Lemma E.7 with `M = 2`. -/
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

end E8

end QSH
