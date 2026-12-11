import QuantitativeStochasticHomogenization.Ch05.Sec02.ConstantCoefficientGreen
import QuantitativeStochasticHomogenization.Ch05.Sec02.GradientGFF
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakGradientH10
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.AppB.TheoremB9
import PDEFoundation.Sobolev.Inequalities.ConvexPoincareL2

/-!
# The Helmholtz projection `P_ā` on `L²(ℝᵈ; ℝᵈ)`

Armstrong–Kuusi–Mourrat, Section 5.1, (5.9)-(5.11): every `f ∈ L²(ℝᵈ; ℝᵈ)` is `ā∇u + g` with
`∇·g = 0`, and `P_ā f = ∇u`, where `u` solves `−∇·ā∇u = −∇·f` in `ℝᵈ` (5.11).

Filled gap: (5.9)-(5.11), the Helmholtz-Hodge decomposition recalled from (0.37), in the
homogeneous form of Definition 5.8 (`IsHelmholtzProjection`; see the Definition 5.8 entry of
CORRESPONDENCE). The book cites the decomposition; the library has `P_ā f` for `f ∈ C_c^∞`
(`isHelmholtzProjection_gradient_constantCoefficientPotential`), the contraction (5.47) there
(`integral_euclideanSq_gradient_constantCoefficientPotential_le`) and uniqueness
(`ae_eq_of_isHelmholtzProjection`). For `f ∈ L²`, take `f_n ∈ C_c^∞` with
`‖f − f_n‖₂ ≤ 2^{-n}`:
* `∇u_n = P_ā f_n` is Cauchy in `L²` by linearity and (5.47); its limit is `G`;
* the potentials `u_n − (u_n)_{B_1}` are Cauchy in `L²(B_R)` for every `R` (Poincaré on `B_R`), so
  they converge almost everywhere, and the limit `u` is in `L²_loc` with weak gradient `G`;
* the weak relation `∫ (ā∇u_n − f_n)·∇ψ = 0` passes to the limit.
This also gives (5.47) on `L²`: `∫ |P_ā f|² ≤ ∫ |f|²`.

* `exists_isHelmholtzProjection_of_memLp`: existence and (5.47) on `L²`;
* `isHelmholtzProjection_sub`, `isHelmholtzProjection_smul`: `P_ā` is linear (with uniqueness,
  `ae_eq_of_isHelmholtzProjection`).
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## Tools on balls -/

/-- **Poincaré on a ball** (the argument of `QSH.ballPoincare_sqrt_integral`, which lives in
Chapter 7 and is not imported here). -/
private theorem ballPoincare_sqrt_integral_aux (y : Vec d) {R : ℝ} (hR : 0 < R) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : MemLp u 2 (volume.restrict (ball y R)))
    (hg : MemLp g 2 (volume.restrict (ball y R))) (h : HasWeakGradient (ball y R) u g) :
    Real.sqrt (∫ x in ball y R, |u x - ⨍ z in ball y R, u z ∂volume| ^ 2 ∂volume) ≤
      (2 ^ d * 2) * R * Real.sqrt (∫ x in ball y R, euclideanSq (g x) ∂volume) := by
  rw [ball_eq_PDE_euclideanBall y hR] at hu hg h ⊢
  let v : PDE.H1Function (PDE.euclideanBall y R) :=
    { toFun := u
      grad := g
      memL2 := hu
      gradMemL2 := fun i => hg.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
      hasWeakGradient := fun i φ hφ hc hs => (h i).2.2 φ ⟨hφ, hc, hs⟩ }
  have hp := PDE.centeredPoincare_sq_on_boundedConvexDomain
    (PDE.isOpenBoundedConvexDomain_euclideanBall y hR)
    (PDE.hasEuclideanDiameterLE_euclideanBall y hR)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR.le)
    ⟨y, PDE.center_mem_euclideanBall y hR⟩ v
  have hs := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ d)
      (mul_nonneg (by norm_num) hR.le))] at hs
  simpa only [v, PDE.integralAverage, PDE.vecNormSq, PDE.vecDot, euclideanSq, dot, sq_abs,
    mul_assoc, setAverage_eq, measureReal_def, smul_eq_mul] using hs

private theorem norm_le_of_mem_ball_zero {x : Vec d} {R : ℝ} (hx : x ∈ ball (0 : Vec d) R) :
    ‖x‖ ≤ R := by
  have h : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at h
  exact (norm_le_euclideanNorm x).trans h.le

/-- A continuous function is in `L²` of a ball. -/
private theorem memLp_restrict_ball_of_continuous {w : Vec d → ℝ} (hw : Continuous w) {R : ℝ}
    (hR : 0 < R) : MemLp w 2 (volume.restrict (ball (0 : Vec d) R)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top_of_pos 0 hR)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
    hw.continuousOn
  refine MemLp.of_bound hw.aestronglyMeasurable C
    ((ae_restrict_iff' (measurableSet_ball' 0 R)).2 (Eventually.of_forall fun x hx => ?_))
  exact hC x (mem_closedBall_zero_iff.2 (norm_le_of_mem_ball_zero hx))

/-- **Moving the mean to the unit ball**: for `h ∈ L²(B_R)`, `R ≥ 1`,
`∫_{B_R} (h − (h)_{B_1})² ≤ (2 + 2|B_R|/|B_1|) ∫_{B_R} h²`. -/
theorem integral_sq_sub_setAverage_unitBall_le {R : ℝ} (hR : 1 ≤ R) {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict (ball (0 : Vec d) R))) :
    ∫ x in ball (0 : Vec d) R, (h x - ⨍ y in ball (0 : Vec d) 1, h y) ^ 2 ≤
      (2 + 2 * volume.real (ball (0 : Vec d) R) / volume.real (ball (0 : Vec d) 1)) *
        ∫ x in ball (0 : Vec d) R, h x ^ 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top_of_pos 0 hR0)
  have hsub : ball (0 : Vec d) 1 ⊆ ball 0 R := fun x hx => by
    have h1 : euclideanNorm (x - 0) < 1 := hx
    change euclideanNorm (x - 0) < R
    linarith
  set m := ⨍ y in ball (0 : Vec d) 1, h y
  set V₁ := volume.real (ball (0 : Vec d) 1)
  set VR := volume.real (ball (0 : Vec d) R)
  have hV₁ : 0 < V₁ := ENNReal.toReal_pos (volume_ball_pos_of_pos 0 one_pos).ne'
    (volume_ball_ne_top_of_pos 0 one_pos)
  have hh1 : Integrable h (volume.restrict (ball (0 : Vec d) R)) := hh.integrable one_le_two
  have hh2 : Integrable (fun x => h x ^ 2) (volume.restrict (ball (0 : Vec d) R)) :=
    hh.integrable_sq
  set I := ∫ x in ball (0 : Vec d) R, h x ^ 2
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  -- `m² ≤ ⨍_{B_1} h² ≤ I / |B_1|`
  have hm : m ^ 2 ≤ I / V₁ := by
    refine (sq_setAverage_le (volume_ball_pos_of_pos 0 one_pos).ne'
      (volume_ball_ne_top_of_pos 0 one_pos)
      ((show IntegrableOn h (ball 0 R) volume from hh1).mono_set hsub)
      ((show IntegrableOn (fun x => h x ^ 2) (ball 0 R) volume from hh2).mono_set hsub)).trans ?_
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (setIntegral_mono_set
      (show IntegrableOn (fun x => h x ^ 2) (ball 0 R) volume from hh2)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)) hV₁.le
  have hpt : ∀ x, (h x - m) ^ 2 ≤ 2 * h x ^ 2 + 2 * m ^ 2 := fun x => by
    nlinarith [sq_nonneg (h x + m)]
  calc ∫ x in ball (0 : Vec d) R, (h x - m) ^ 2
      ≤ ∫ x in ball (0 : Vec d) R, (2 * h x ^ 2 + 2 * m ^ 2) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          ((hh2.const_mul 2).add (integrable_const _)) (Eventually.of_forall hpt)
    _ = 2 * I + 2 * m ^ 2 * VR := by
        rw [integral_add (hh2.const_mul 2) (integrable_const _), integral_const_mul,
          setIntegral_const, smul_eq_mul]
        ring
    _ ≤ 2 * I + 2 * (I / V₁) * VR := by
        have hVR : 0 ≤ VR := ENNReal.toReal_nonneg
        gcongr
    _ = (2 + 2 * VR / V₁) * I := by
        field_simp

/-! ## Square integrals and `eLpNorm` -/

private theorem eLpNorm_two_eq_ofReal_sqrt {μ : Measure (Vec d)} {u : Vec d → ℝ}
    (hu : MemLp u 2 μ) :
    eLpNorm u 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, u x ^ 2 ∂μ)) := by
  rw [hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

/-- **Geometric Cauchy bounds**: square integrals of differences `≤ c 4^{-N}` give the hypotheses
of `cauchy_complete_eLpNorm` with `B N = (√c + 1) 2^{-N}`. -/
theorem eLpNorm_sub_lt_of_integral_sq_le {μ : Measure (Vec d)} {F : ℕ → Vec d → ℝ}
    (hF : ∀ n, MemLp (F n) 2 μ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ N n m, N ≤ n → N ≤ m → ∫ x, (F n x - F m x) ^ 2 ∂μ ≤ c * (1 / 4 : ℝ) ^ N) :
    (∑' N, ENNReal.ofReal ((Real.sqrt c + 1) * (1 / 2 : ℝ) ^ N) ≠ ⊤) ∧
    ∀ N n m, N ≤ n → N ≤ m →
      eLpNorm (F n - F m) 2 μ < ENNReal.ofReal ((Real.sqrt c + 1) * (1 / 2 : ℝ) ^ N) := by
  refine ⟨?_, fun N n m hn hm => ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    exact ENNReal.ofReal_ne_top
  · have hmem : MemLp (F n - F m) 2 μ := (hF n).sub (hF m)
    rw [eLpNorm_two_eq_ofReal_sqrt hmem]
    have hq : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have e4 : c * (1 / 4 : ℝ) ^ N = (Real.sqrt c * (1 / 2 : ℝ) ^ N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc, ← pow_mul, mul_comm N 2, pow_mul]
      norm_num
    have h1 : Real.sqrt (∫ x, (F n - F m) x ^ 2 ∂μ) ≤ Real.sqrt c * (1 / 2 : ℝ) ^ N := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt c * (1 / 2 : ℝ) ^ N), ← e4]
      exact Real.sqrt_le_sqrt (h N n m hn hm)
    nlinarith

/-- `∫ |h|² = Σₖ ∫ hₖ²` for `h ∈ L²`. -/
theorem integral_euclideanSq_eq_sum {μ : Measure (Vec d)} {h : Vec d → Vec d}
    (hh : ∀ k, MemLp (fun x => h x k) 2 μ) :
    ∫ x, euclideanSq (h x) ∂μ = ∑ k, ∫ x, h x k ^ 2 ∂μ := by
  simp only [euclideanSq, dot, ← sq]
  exact integral_finsetSum _ fun k _ => (hh k).integrable_sq

/-- Convergence of the square integrals along a sequence converging in `L²`. -/
theorem tendsto_integral_sq_of_eLpNorm_sub {μ : Measure (Vec d)} {F : ℕ → Vec d → ℝ}
    {g : Vec d → ℝ} (hF : ∀ n, MemLp (F n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  have hconv : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hg.toLp g)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd : ∀ n, dist ((hF n).toLp (F n)) (hg.toLp g) =
        (eLpNorm (fun x => F n x - g x) 2 μ).toReal := by
      intro n
      rw [Lp.dist_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hF n).coeFn_toLp, hg.coeFn_toLp] with x h1 h2
      rw [Pi.sub_apply, h1, h2]
    simp_rw [hd]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa only [Function.comp_def, ENNReal.toReal_zero] using this
  have hn := ((continuous_norm.tendsto _).comp hconv).pow 2
  simp only [Function.comp_def, Lp.norm_toLp] at hn
  rw [← sq_toReal_eLpNorm_two_eq hg]
  exact hn.congr fun n => sq_toReal_eLpNorm_two_eq (hF n)

/-! ## Additivity of `P_ā` -/

/-- **`P_ā` is additive**: `P_ā(f₁ − f₂) = P_ā f₁ − P_ā f₂`. -/
theorem isHelmholtzProjection_sub {a : Mat d} {f₁ f₂ G₁ G₂ : Vec d → Vec d}
    (h₁ : IsHelmholtzProjection a f₁ G₁) (h₂ : IsHelmholtzProjection a f₂ G₂) :
    IsHelmholtzProjection a (f₁ - f₂) (G₁ - G₂) := by
  obtain ⟨w₁, hw₁, hL₁, hD₁⟩ := h₁
  obtain ⟨w₂, hw₂, hL₂, hD₂⟩ := h₂
  refine ⟨w₁ - w₂, fun i => ?_, hL₁.sub hL₂, ⟨fun i => ?_, ?_, fun φ hφ => ?_⟩⟩
  · refine ⟨(hw₁ i).1.sub (hw₂ i).1, (hw₁ i).2.1.sub (hw₂ i).2.1, fun φ hφ => ?_⟩
    have i1 := integrableOn_mul_spatialTest (hw₁ i).1 (isSpatialTest_coordinateDerivative hφ i)
    have i2 := integrableOn_mul_spatialTest (hw₂ i).1 (isSpatialTest_coordinateDerivative hφ i)
    have j1 := integrableOn_mul_spatialTest (hw₁ i).2.1 hφ
    have j2 := integrableOn_mul_spatialTest (hw₂ i).2.1 hφ
    have e1 : (fun x => (w₁ - w₂) x * coordinateDerivative i φ x) =
        fun x => w₁ x * coordinateDerivative i φ x - w₂ x * coordinateDerivative i φ x :=
      funext fun x => by simp [sub_mul]
    have e2 : (fun x => (G₁ - G₂) x i * φ x) = fun x => G₁ x i * φ x - G₂ x i * φ x :=
      funext fun x => by simp [sub_mul]
    rw [e1, e2, integral_sub i1 i2, integral_sub j1 j2, (hw₁ i).2.2 φ hφ, (hw₂ i).2.2 φ hφ]
    ring
  · have e : (fun x => (a.mulVec ((G₁ - G₂) x) - (f₁ - f₂) x) i) =
        fun x => (a.mulVec (G₁ x) - f₁ x) i - (a.mulVec (G₂ x) - f₂ x) i :=
      funext fun x => by simp only [Pi.sub_apply, Matrix.mulVec_sub]; ring
    rw [e]
    exact (hD₁.1 i).sub (hD₂.1 i)
  · exact hD₁.2.1
  · have k1 := hD₁.2.2 φ hφ
    have k2 := hD₂.2.2 φ hφ
    simp only [zero_mul, integral_zero, neg_zero, Measure.restrict_univ] at k1 k2 ⊢
    have hint : ∀ {H : Vec d → Vec d},
        (∀ k, LocallyIntegrableOn (fun x => H x k) Set.univ volume) →
        Integrable fun x => dot (H x) (gradient φ x) := fun hH => by
      unfold dot
      refine integrable_finsetSum _ fun k _ => ?_
      have := integrableOn_mul_spatialTest (hH k) (isSpatialTest_coordinateDerivative hφ k)
      rwa [integrableOn_univ] at this
    have e : (fun x => dot (a.mulVec ((G₁ - G₂) x) - (f₁ - f₂) x) (gradient φ x)) = fun x =>
        dot (a.mulVec (G₁ x) - f₁ x) (gradient φ x) -
          dot (a.mulVec (G₂ x) - f₂ x) (gradient φ x) :=
      funext fun x => by
        simp only [dot, Pi.sub_apply, Matrix.mulVec_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, integral_sub (hint hD₁.1) (hint hD₂.1), k1, k2, sub_self]

/-- **`P_ā` is homogeneous**: `P_ā(c f) = c P_ā f`. -/
theorem isHelmholtzProjection_smul {a : Mat d} {f G : Vec d → Vec d}
    (h : IsHelmholtzProjection a f G) (c : ℝ) :
    IsHelmholtzProjection a (c • f) (c • G) := by
  obtain ⟨w, hw, hL, hD⟩ := h
  refine ⟨c • w, fun i => ?_, hL.const_smul c, ⟨fun i => ?_, hD.2.1, fun φ hφ => ?_⟩⟩
  · refine ⟨(hw i).1.smul c, (hw i).2.1.smul c, fun φ hφ => ?_⟩
    have e1 : (fun x => (c • w) x * coordinateDerivative i φ x) =
        fun x => c * (w x * coordinateDerivative i φ x) :=
      funext fun x => by simp [mul_assoc]
    have e2 : (fun x => (c • G) x i * φ x) = fun x => c * (G x i * φ x) :=
      funext fun x => by simp [mul_assoc]
    rw [e1, e2, integral_const_mul, integral_const_mul, (hw i).2.2 φ hφ]
    ring
  · have e : (fun x => (a.mulVec ((c • G) x) - (c • f) x) i) =
        fun x => c • (a.mulVec (G x) - f x) i :=
      funext fun x => by
        simp only [Pi.smul_apply, Matrix.mulVec_smul, Pi.sub_apply, smul_eq_mul]
        ring
    rw [e]
    exact (hD.1 i).smul c
  · have k := hD.2.2 φ hφ
    simp only [zero_mul, integral_zero, neg_zero, Measure.restrict_univ] at k ⊢
    have e : (fun x => dot (a.mulVec ((c • G) x) - (c • f) x) (gradient φ x)) = fun x =>
        c * dot (a.mulVec (G x) - f x) (gradient φ x) :=
      funext fun x => by
        simp only [dot, Pi.smul_apply, Matrix.mulVec_smul, Pi.sub_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, integral_const_mul, k, mul_zero]

/-! ## Existence on `L²` -/

section Existence

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

theorem gradient_constantCoefficientPotential_sub {F G : Vec d → Vec d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) :
    gradient (constantCoefficientPotential a (F - G)) =
      gradient (constantCoefficientPotential a F) -
        gradient (constantCoefficientPotential a G) := by
  have hu := contDiff_constantCoefficientPotential hd hsym ha hF hFc
  have hv := contDiff_constantCoefficientPotential hd hsym ha hG hGc
  have e : constantCoefficientPotential a (F - G) =
      constantCoefficientPotential a F - constantCoefficientPotential a G := by
    have h := constantCoefficientPotential_sum hd hsym ha Finset.univ ![(1 : ℝ), -1]
      (F := ![F, G]) (fun i => by fin_cases i <;> simp [hF, hG])
      (fun i => by fin_cases i <;> simp [hFc, hGc])
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using h
  rw [e]
  funext x i
  simp only [gradient, coordinateDerivative, Pi.sub_apply]
  rw [fderiv_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  rfl

/-- **Existence on `L²`, part 1: the `L²` Cauchy limit `G`.** For `f_n ∈ C_c^∞` with
`‖f − f_n‖₂ ≤ 2^{-n}`, the gradients `∇u_n = P_ā f_n` satisfy
`∫ |∇u_n − ∇u_m|² ≤ 4d 4^{-N}` for `n, m ≥ N` (linearity and (5.47)), so they converge in `L²` to
some `G`; and `f_n → f` in `L²`, componentwise. -/
theorem exists_tendsto_gradient_potential_of_approx {f : Vec d → Vec d} (hf : MemLp f 2 volume)
    {φ : ℕ → Vec d → Vec d}
    (hφc : ∀ n, HasCompactSupport (φ n)) (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφf : ∀ n, eLpNorm (f - φ n) 2 volume ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) :
    (∀ N n m, N ≤ n → N ≤ m →
      ∫ x, euclideanSq (gradient (constantCoefficientPotential a (φ n)) x -
        gradient (constantCoefficientPotential a (φ m)) x) ≤ 4 * d * (1 / 4 : ℝ) ^ N) ∧
    (∀ k, Tendsto (fun n => eLpNorm (fun x => φ n x k - f x k) 2 volume) atTop (𝓝 0)) ∧
    ∃ G : Vec d → Vec d, MemLp G 2 volume ∧
      ∀ k, Tendsto (fun n => eLpNorm (fun x =>
          gradient (constantCoefficientPotential a (φ n)) x k - G x k) 2 volume) atTop (𝓝 0) := by
  set u : ℕ → Vec d → ℝ := fun n => constantCoefficientPotential a (φ n) with hudef
  set Gn : ℕ → Vec d → Vec d := fun n => gradient (u n) with hGndef
  have hGL : ∀ n, MemLp (Gn n) 2 volume := fun n =>
    memLp_gradient_constantCoefficientPotential hd hsym ha (hφs n) (hφc n)
  have hGk : ∀ n k, MemLp (fun x => Gn n x k) 2 volume := fun n k => memLp_pi_iff.1 (hGL n) k
  have hφL : ∀ n, MemLp (φ n) 2 volume := fun n =>
    (hφs n).continuous.memLp_of_hasCompactSupport (hφc n)
  have hφk : ∀ n k, MemLp (fun x => φ n x k) 2 volume := fun n k => memLp_pi_iff.1 (hφL n) k
  have hfk : ∀ k, MemLp (fun x => f x k) 2 volume := fun k => memLp_pi_iff.1 hf k
  have hφfk : ∀ n k, eLpNorm (fun x => φ n x k - f x k) 2 volume ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n k => by
    refine (eLpNorm_mono ((hφk n k).sub (hfk k)).aestronglyMeasurable fun x => ?_).trans (hφf n)
    simp only [Pi.sub_apply]
    rw [norm_sub_rev]
    exact norm_le_pi_norm ((f - φ n) x) k
  have hhalf : ∀ {N n : ℕ}, N ≤ n → (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N := fun h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  -- the approximants are Cauchy
  have hφcau : ∀ k N n m, N ≤ n → N ≤ m →
      ∫ x, (φ n x k - φ m x k) ^ 2 ≤ 4 * (1 / 4 : ℝ) ^ N := by
    intro k N n m hn hm
    have hmem : MemLp (fun x => φ n x k - φ m x k) 2 volume := (hφk n k).sub (hφk m k)
    have he : eLpNorm (fun x => φ n x k - φ m x k) 2 volume ≤
        ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := by
      have e : (fun x => φ n x k - φ m x k) =
          (fun x => φ n x k - f x k) - (fun x => φ m x k - f x k) := by
        funext x
        simp
      rw [e]
      refine (eLpNorm_sub_le (by norm_num)).trans ?_
      have h1 := (hφfk n k).trans (ENNReal.ofReal_le_ofReal (hhalf hn))
      have h2 := (hφfk m k).trans (ENNReal.ofReal_le_ofReal (hhalf hm))
      refine (add_le_add h1 h2).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    rw [← sq_toReal_eLpNorm_two_eq hmem]
    have h3 : (eLpNorm (fun x => φ n x k - φ m x k) 2 volume).toReal ≤ 2 * (1 / 2 : ℝ) ^ N :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) he
    calc (eLpNorm (fun x => φ n x k - φ m x k) 2 volume).toReal ^ 2
        ≤ (2 * (1 / 2 : ℝ) ^ N) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h3 2
      _ = 4 * (1 / 4 : ℝ) ^ N := by
          rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul]
          norm_num
  -- (5.47) for the differences
  have hGtot : ∀ N n m, N ≤ n → N ≤ m →
      ∫ x, euclideanSq (Gn n x - Gn m x) ≤ 4 * d * (1 / 4 : ℝ) ^ N := by
    intro N n m hn hm
    have hdiff := gradient_constantCoefficientPotential_sub hd hsym ha (hφs n) (hφc n) (hφs m)
      (hφc m)
    have h547 := integral_euclideanSq_gradient_constantCoefficientPotential_le hd hsym ha
      (f := φ n - φ m) ((hφs n).sub (hφs m)) ((hφc n).sub (hφc m))
    rw [hdiff] at h547
    have e2 : ∫ x, euclideanSq ((φ n - φ m) x) = ∑ k, ∫ x, (φ n x k - φ m x k) ^ 2 :=
      integral_euclideanSq_eq_sum (h := φ n - φ m) fun k => (hφk n k).sub (hφk m k)
    calc ∫ x, euclideanSq (Gn n x - Gn m x)
        = ∫ x, euclideanSq ((gradient (u n) - gradient (u m)) x) := rfl
      _ ≤ ∫ x, euclideanSq ((φ n - φ m) x) := h547
      _ = ∑ k, ∫ x, (φ n x k - φ m x k) ^ 2 := e2
      _ ≤ ∑ _k : Fin d, 4 * (1 / 4 : ℝ) ^ N := Finset.sum_le_sum fun k _ => hφcau k N n m hn hm
      _ = 4 * d * (1 / 4 : ℝ) ^ N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hGcau : ∀ k N n m, N ≤ n → N ≤ m →
      ∫ x, (Gn n x k - Gn m x k) ^ 2 ≤ 4 * d * (1 / 4 : ℝ) ^ N := by
    intro k N n m hn hm
    have e : ∫ x, euclideanSq (Gn n x - Gn m x) = ∑ k, ∫ x, (Gn n x k - Gn m x k) ^ 2 :=
      integral_euclideanSq_eq_sum (h := fun x => Gn n x - Gn m x) fun k =>
        (hGk n k).sub (hGk m k)
    refine le_trans ?_ ((e ▸ hGtot N n m hn hm))
    exact Finset.single_le_sum (f := fun k => ∫ x, (Gn n x k - Gn m x k) ^ 2)
      (fun k _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k)
  -- the limit `G` of `∇u_n`
  have hGlim : ∀ k, ∃ g : Vec d → ℝ, MemLp g 2 volume ∧
      Tendsto (fun n => eLpNorm ((fun x => Gn n x k) - g) 2 volume) atTop (𝓝 0) := by
    intro k
    obtain ⟨hB, hcau⟩ := eLpNorm_sub_lt_of_integral_sq_le (fun n => hGk n k)
      (by positivity : (0 : ℝ) ≤ 4 * d) (hGcau k)
    exact Lp.cauchy_complete_eLpNorm one_le_two (fun n => hGk n k) hB hcau
  choose g hgL hgt using hGlim
  set G : Vec d → Vec d := fun x k => g k x with hGdef
  have hGL2 : MemLp G 2 volume := memLp_pi_iff.2 hgL
  have hGt : ∀ k, Tendsto (fun n => eLpNorm (fun x => Gn n x k - G x k) 2 volume) atTop
      (𝓝 0) := hgt
  have hft : ∀ k, Tendsto (fun n => eLpNorm (fun x => φ n x k - f x k) 2 volume) atTop
      (𝓝 0) := by
    intro k
    have h0 : Tendsto (fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => bot_le) (hφfk · k)
  exact ⟨hGtot, hft, G, hGL2, hGt⟩

/-- **Existence on `L²`, part 2: the potential.** If the gradients `∇u_n = P_ā f_n` satisfy
`∫ |∇u_n − ∇u_m|² ≤ 4d 4^{-N}` for `n, m ≥ N`, the potentials `v_n = u_n − (u_n)_{B_1}` are
Cauchy in `L²(B_{R+1})` for every `R` (Poincaré on the ball, and the mean moved to `B_1`); they
converge almost everywhere along the diagonal to some `U ∈ L²_loc`, and in `L²(B_{R+1})`. -/
theorem exists_tendsto_potential_of_approx {φ : ℕ → Vec d → Vec d}
    (hφc : ∀ n, HasCompactSupport (φ n)) (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hGtot : ∀ N n m, N ≤ n → N ≤ m →
      ∫ x, euclideanSq (gradient (constantCoefficientPotential a (φ n)) x -
        gradient (constantCoefficientPotential a (φ m)) x) ≤ 4 * d * (1 / 4 : ℝ) ^ N) :
    ∃ U : Vec d → ℝ, LocallyIntegrable U volume ∧
      (∀ R : ℕ, MemLp U 2 (volume.restrict (ball (0 : Vec d) ((R : ℝ) + 1)))) ∧
      ∀ R : ℕ, Tendsto (fun n => eLpNorm ((fun x => constantCoefficientPotential a (φ n) x -
          ⨍ y in ball (0 : Vec d) 1, constantCoefficientPotential a (φ n) y) - U) 2
        (volume.restrict (ball (0 : Vec d) ((R : ℝ) + 1)))) atTop (𝓝 0) := by
  set u : ℕ → Vec d → ℝ := fun n => constantCoefficientPotential a (φ n) with hudef
  set Gn : ℕ → Vec d → Vec d := fun n => gradient (u n) with hGndef
  have hu : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u n) := fun n =>
    contDiff_constantCoefficientPotential hd hsym ha (hφs n) (hφc n)
  have hGL : ∀ n, MemLp (Gn n) 2 volume := fun n =>
    memLp_gradient_constantCoefficientPotential hd hsym ha (hφs n) (hφc n)
  have hGk : ∀ n k, MemLp (fun x => Gn n x k) 2 volume := fun n k => memLp_pi_iff.1 (hGL n) k
  set c : ℕ → ℝ := fun n => ⨍ x in ball (0 : Vec d) 1, u n x with hcdef
  set v : ℕ → Vec d → ℝ := fun n x => u n x - c n with hvdef
  have hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) := fun n => (hu n).sub contDiff_const
  set ρ : ℕ → ℝ := fun R => (R : ℝ) + 1 with hρdef
  have hρ : ∀ R, 0 < ρ R := fun R => by positivity
  have hρ1 : ∀ R, 1 ≤ ρ R := fun R => by simp [hρdef]
  set K : ℕ → ℝ := fun R =>
    (2 + 2 * volume.real (ball (0 : Vec d) (ρ R)) / volume.real (ball (0 : Vec d) 1)) *
      ((2 ^ d * 2) * ρ R) ^ 2 * (4 * d) with hKdef
  have hK0 : ∀ R, 0 ≤ K R := fun R => by
    have : 0 ≤ volume.real (ball (0 : Vec d) (ρ R)) / volume.real (ball (0 : Vec d) 1) :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    positivity
  have hvL : ∀ R n, MemLp (v n) 2 (volume.restrict (ball (0 : Vec d) (ρ R))) := fun R n =>
    memLp_restrict_ball_of_continuous (hv n).continuous (hρ R)
  have hvcau : ∀ R N n m, N ≤ n → N ≤ m →
      ∫ x in ball (0 : Vec d) (ρ R), (v n x - v m x) ^ 2 ≤ K R * (1 / 4 : ℝ) ^ N := by
    intro R N n m hn hm
    set B := ball (0 : Vec d) (ρ R)
    have hB1 : ball (0 : Vec d) 1 ⊆ B := fun x hx => by
      have h1 : euclideanNorm (x - 0) < 1 := hx
      change euclideanNorm (x - 0) < ρ R
      linarith [hρ1 R]
    set w : Vec d → ℝ := fun x => u n x - u m x with hwdef
    have hw : ContDiff ℝ (⊤ : ℕ∞) w := (hu n).sub (hu m)
    have hwgrad : gradient w = fun x => Gn n x - Gn m x := by
      funext x i
      simp only [gradient, coordinateDerivative, hwdef, Gn]
      rw [fderiv_fun_sub ((hu n).differentiable (by simp) x) ((hu m).differentiable (by simp) x)]
      rfl
    set mR := ⨍ y in B, w y
    set h : Vec d → ℝ := fun x => w x - mR
    have hhL : MemLp h 2 (volume.restrict B) :=
      memLp_restrict_ball_of_continuous (hw.continuous.sub continuous_const) (hρ R)
    -- Poincaré on `B`
    have hpoin := ballPoincare_sqrt_integral_aux (0 : Vec d) (hρ R) (u := w) (g := gradient w)
      (memLp_restrict_ball_of_continuous hw.continuous (hρ R))
      (by
        rw [hwgrad]
        exact ((hGL n).sub (hGL m)).restrict _)
      (fun i => ⟨hw.continuous.locallyIntegrable.locallyIntegrableOn _,
        (continuous_coordinateDerivative (hw.of_le (by simp)) i).locallyIntegrable
          |>.locallyIntegrableOn _,
        fun ψ hψ => setIntegral_mul_coordinateDerivative_of_contDiff hw hψ i⟩)
    rw [hwgrad] at hpoin
    have hS : ∫ x in B, euclideanSq (Gn n x - Gn m x) ≤ 4 * d * (1 / 4 : ℝ) ^ N := by
      refine le_trans ?_ (hGtot N n m hn hm)
      have hint : Integrable (fun x => euclideanSq (Gn n x - Gn m x)) := by
        simp only [euclideanSq, dot, ← sq]
        exact integrable_finsetSum _ fun k _ => ((hGk n k).sub (hGk m k)).integrable_sq
      exact setIntegral_le_integral hint
        (Eventually.of_forall fun x => by
          simp only [euclideanSq, dot]
          exact Finset.sum_nonneg fun k _ => mul_self_nonneg _)
    have hP : 0 ≤ (2 ^ d * 2) * ρ R := by have := hρ R; positivity
    have hh2 : ∫ x in B, h x ^ 2 ≤ ((2 ^ d * 2) * ρ R) ^ 2 * (4 * d * (1 / 4 : ℝ) ^ N) := by
      have hI0 : 0 ≤ ∫ x in B, h x ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have e : (∫ x in B, |w x - ⨍ z in B, w z ∂volume| ^ 2 ∂volume) = ∫ x in B, h x ^ 2 := by
        simp only [sq_abs, h, mR]
      rw [e] at hpoin
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpoin 2
      rw [Real.sq_sqrt hI0, mul_pow, Real.sq_sqrt (integral_nonneg fun x => by
        simp only [euclideanSq, dot]
        exact Finset.sum_nonneg fun k _ => mul_self_nonneg _)] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left hS (sq_nonneg _))
    -- `v_n − v_m = h − (h)_{B_1}`
    have hvh : ∀ x, v n x - v m x = h x - ⨍ y in ball (0 : Vec d) 1, h y := by
      intro x
      have hB1fin := volume_ball_ne_top_of_pos (0 : Vec d) one_pos
      have hB1pos := (volume_ball_pos_of_pos (0 : Vec d) one_pos).ne'
      have hi : ∀ k, IntegrableOn (u k) (ball (0 : Vec d) 1) volume := fun k =>
        ((memLp_restrict_ball_of_continuous (hu k).continuous one_pos).integrable one_le_two)
      have e1 : ⨍ y in ball (0 : Vec d) 1, h y = (c n - c m) - mR := by
        simp only [h, w, hcdef]
        rw [setAverage_eq, setAverage_eq, setAverage_eq,
          integral_sub (f := fun x => u n x - u m x) ((hi n).sub (hi m)) (integrable_const mR),
          integral_sub (hi n) (hi m), setIntegral_const]
        have hV : volume.real (ball (0 : Vec d) 1) ≠ 0 := (ENNReal.toReal_pos hB1pos hB1fin).ne'
        simp only [smul_eq_mul]
        field_simp
      rw [e1]
      simp only [hvdef, h, w]
      ring
    calc ∫ x in B, (v n x - v m x) ^ 2
        = ∫ x in B, (h x - ⨍ y in ball (0 : Vec d) 1, h y) ^ 2 := by simp only [hvh]
      _ ≤ (2 + 2 * volume.real B / volume.real (ball (0 : Vec d) 1)) * ∫ x in B, h x ^ 2 :=
          integral_sq_sub_setAverage_unitBall_le (hρ1 R) hhL
      _ ≤ (2 + 2 * volume.real B / volume.real (ball (0 : Vec d) 1)) *
            (((2 ^ d * 2) * ρ R) ^ 2 * (4 * d * (1 / 4 : ℝ) ^ N)) := by
          refine mul_le_mul_of_nonneg_left hh2 ?_
          have : 0 ≤ volume.real B / volume.real (ball (0 : Vec d) 1) :=
            div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          positivity
      _ = K R * (1 / 4 : ℝ) ^ N := by simp only [hKdef, B]; ring
  -- the limit `u` of the potentials
  have hBcau := fun R => eLpNorm_sub_lt_of_integral_sq_le (μ := volume.restrict (ball 0 (ρ R)))
    (hvL R) (hK0 R) (hvcau R)
  have hvae : ∀ R, ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (ρ R))),
      ∃ l, Tendsto (fun n => v n x) atTop (𝓝 l) := fun R =>
    Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (hvL R n).aestronglyMeasurable) one_le_two
      (hBcau R).1 (hBcau R).2
  set U : Vec d → ℝ := fun x => limUnder atTop fun n => v n x with hUdef
  have hUae : ∀ R, ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (ρ R))),
      Tendsto (fun n => v n x) atTop (𝓝 (U x)) := fun R =>
    (hvae R).mono fun _ hx => tendsto_nhds_limUnder hx
  have hUt : ∀ R, Tendsto (fun n => eLpNorm (v n - U) 2 (volume.restrict (ball (0 : Vec d) (ρ R))))
      atTop (𝓝 0) := fun R =>
    Lp.cauchy_tendsto_of_tendsto (fun n => (hvL R n).aestronglyMeasurable) U (hBcau R).1
      (hBcau R).2 (hUae R)
  have hUL : ∀ R, MemLp U 2 (volume.restrict (ball (0 : Vec d) (ρ R))) := by
    intro R
    have hUm : AEStronglyMeasurable U (volume.restrict (ball (0 : Vec d) (ρ R))) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hvL R n).aestronglyMeasurable) (hUae R)
    obtain ⟨n, hn⟩ := ((hUt R).eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
    have hdiff : MemLp (v n - U) 2 (volume.restrict (ball (0 : Vec d) (ρ R))) :=
      lt_trans hn ENNReal.one_lt_top
    have := (hvL R n).sub hdiff
    simpa using this
  -- every point lies in some `B_{ρ R}`
  have hcover : ∀ x : Vec d, ∃ R : ℕ, x ∈ ball (0 : Vec d) (ρ R) := fun x => by
    refine ⟨⌈euclideanNorm x⌉₊, ?_⟩
    change euclideanNorm (x - 0) < (⌈euclideanNorm x⌉₊ : ℝ) + 1
    rw [sub_zero]
    linarith [Nat.le_ceil (euclideanNorm x)]
  have hUloc : LocallyIntegrable U volume := fun x => by
    obtain ⟨R, hR⟩ := hcover x
    exact ⟨ball 0 (ρ R), (isOpen_ball 0 (ρ R)).mem_nhds hR, (hUL R).integrable one_le_two⟩
  exact ⟨U, hUloc, hUL, hUt⟩

/-- **Existence on `L²`, part 3: the weak relation in the limit.** If `∇u_n = P_ā f_n → G` and
`f_n → f` in `L²`, and the potentials `v_n = u_n − (u_n)_{B_1}` converge to `U` in
`L²(B_{R+1})` for every `R`, then `∇U = G` weakly and `∇·(āG − f) = 0` weakly in `ℝᵈ`. -/
theorem hasWeakGradient_and_divergence_of_approx {f : Vec d → Vec d} (hf : MemLp f 2 volume)
    {φ : ℕ → Vec d → Vec d}
    (hφc : ∀ n, HasCompactSupport (φ n)) (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    {U : Vec d → ℝ} {G : Vec d → Vec d} (hUloc : LocallyIntegrable U volume)
    (hUL : ∀ R : ℕ, MemLp U 2 (volume.restrict (ball (0 : Vec d) ((R : ℝ) + 1))))
    (hUt : ∀ R : ℕ, Tendsto (fun n => eLpNorm ((fun x => constantCoefficientPotential a (φ n) x -
          ⨍ y in ball (0 : Vec d) 1, constantCoefficientPotential a (φ n) y) - U) 2
        (volume.restrict (ball (0 : Vec d) ((R : ℝ) + 1)))) atTop (𝓝 0))
    (hGL2 : MemLp G 2 volume)
    (hGt : ∀ k, Tendsto (fun n => eLpNorm (fun x =>
        gradient (constantCoefficientPotential a (φ n)) x k - G x k) 2 volume) atTop (𝓝 0))
    (hft : ∀ k, Tendsto (fun n => eLpNorm (fun x => φ n x k - f x k) 2 volume) atTop (𝓝 0)) :
    HasWeakGradient Set.univ U G ∧
      HasWeakDivergence Set.univ (fun x => a.mulVec (G x) - f x) (fun _ => 0) := by
  set u : ℕ → Vec d → ℝ := fun n => constantCoefficientPotential a (φ n) with hudef
  set Gn : ℕ → Vec d → Vec d := fun n => gradient (u n) with hGndef
  have hu : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u n) := fun n =>
    contDiff_constantCoefficientPotential hd hsym ha (hφs n) (hφc n)
  have hGL : ∀ n, MemLp (Gn n) 2 volume := fun n =>
    memLp_gradient_constantCoefficientPotential hd hsym ha (hφs n) (hφc n)
  have hGk : ∀ n k, MemLp (fun x => Gn n x k) 2 volume := fun n k => memLp_pi_iff.1 (hGL n) k
  have hφL : ∀ n, MemLp (φ n) 2 volume := fun n =>
    (hφs n).continuous.memLp_of_hasCompactSupport (hφc n)
  have hφk : ∀ n k, MemLp (fun x => φ n x k) 2 volume := fun n k => memLp_pi_iff.1 (hφL n) k
  have hfk : ∀ k, MemLp (fun x => f x k) 2 volume := fun k => memLp_pi_iff.1 hf k
  have hgL : ∀ k, MemLp (fun x => G x k) 2 volume := memLp_pi_iff.1 hGL2
  set c : ℕ → ℝ := fun n => ⨍ x in ball (0 : Vec d) 1, u n x with hcdef
  set v : ℕ → Vec d → ℝ := fun n x => u n x - c n with hvdef
  have hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) := fun n => (hu n).sub contDiff_const
  have hvgrad : ∀ n i x, coordinateDerivative i (v n) x = Gn n x i := fun n i x => by
    simp only [coordinateDerivative, hvdef, Gn, gradient]
    rw [fderiv_sub_const]
  set ρ : ℕ → ℝ := fun R => (R : ℝ) + 1 with hρdef
  have hρ : ∀ R, 0 < ρ R := fun R => by positivity
  have hvL : ∀ R n, MemLp (v n) 2 (volume.restrict (ball (0 : Vec d) (ρ R))) := fun R n =>
    memLp_restrict_ball_of_continuous (hv n).continuous (hρ R)
  -- the tests are supported in some `B_{ρ R}`
  have htest : ∀ ψ : Vec d → ℝ, IsSpatialTest Set.univ ψ → ∃ R : ℕ,
      IsSpatialTest (ball (0 : Vec d) (ρ R)) ψ := by
    intro ψ hψ
    obtain ⟨S, hS⟩ := hψ.2.1.isCompact.isBounded.subset_closedBall (0 : Vec d)
    refine ⟨⌈(d + 1) * |S|⌉₊, hψ.1, hψ.2.1, fun x hx => ?_⟩
    have hxS : ‖x‖ ≤ S := mem_closedBall_zero_iff.1 (hS hx)
    change euclideanNorm (x - 0) < (⌈(d + 1) * |S|⌉₊ : ℝ) + 1
    rw [sub_zero]
    have h1 := euclideanNorm_le_succ_mul_norm x
    have h2 : (d + 1 : ℝ) * ‖x‖ ≤ (d + 1) * |S| :=
      mul_le_mul_of_nonneg_left (hxS.trans (le_abs_self S)) (by positivity)
    linarith [Nat.le_ceil ((d + 1) * |S|)]
  have hψL : ∀ ψ : Vec d → ℝ, IsSpatialTest Set.univ ψ → MemLp ψ 2 volume := fun ψ hψ =>
    hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  -- the weak gradient
  have hwg : HasWeakGradient Set.univ U G := by
    intro i
    refine ⟨hUloc.locallyIntegrableOn _,
      ((memLp_pi_iff.1 hGL2 i).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
      fun ψ hψ => ?_⟩
    obtain ⟨R, hψR⟩ := htest ψ hψ
    have hdψ := isSpatialTest_coordinateDerivative hψR i
    have hdψL : MemLp (coordinateDerivative i ψ) 2 volume :=
      hdψ.1.continuous.memLp_of_hasCompactSupport hdψ.2.1
    set B := ball (0 : Vec d) (ρ R)
    have hloc : ∀ F : Vec d → ℝ, ∫ x, F x * coordinateDerivative i ψ x =
        ∫ x in B, coordinateDerivative i ψ x * F x := fun F => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hdψ.2.2 h), mul_zero]]
      exact setIntegral_congr_fun (measurableSet_ball' 0 _) fun x _ => mul_comm _ _
    -- along the sequence
    have hn : ∀ n, ∫ x in B, coordinateDerivative i ψ x * v n x = -∫ x, ψ x * Gn n x i := by
      intro n
      rw [← hloc]
      have := setIntegral_mul_coordinateDerivative_of_contDiff (hv n) hψ i
      simp only [Measure.restrict_univ, hvgrad] at this
      rw [this]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have hl1 : Tendsto (fun n => ∫ x in B, coordinateDerivative i ψ x * v n x) atTop
        (𝓝 (∫ x in B, coordinateDerivative i ψ x * U x)) :=
      tendsto_integral_mul_of_eLpNorm_sub (hdψL.restrict _) (hUL R) (hvL R) (hUt R)
    have hl2 : Tendsto (fun n => -∫ x, ψ x * Gn n x i) atTop (𝓝 (-∫ x, ψ x * G x i)) :=
      (tendsto_integral_mul_of_eLpNorm_sub (hψL ψ hψ) (memLp_pi_iff.1 hGL2 i)
        (fun n => hGk n i) (hGt i)).neg
    have heq := tendsto_nhds_unique (hl1.congr hn) hl2
    simp only [Measure.restrict_univ]
    rw [hloc, heq]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  -- the weak divergence of `āG − f`
  have hsplit : ∀ (H F : Vec d → Vec d) (ψ : Vec d → ℝ), ∀ x,
      dot (a.mulVec (H x) - F x) (gradient ψ x) =
        (∑ k, (a.mulVec (gradient ψ x)) k * H x k) - ∑ k, gradient ψ x k * F x k := by
    intro H F ψ x
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct,
      Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      have hs : a j k = a k j := by
        have := congrFun (congrFun hsym k) j
        simpa [Matrix.transpose_apply] using this
      rw [hs]
      ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have hdiv : HasWeakDivergence Set.univ (fun x => a.mulVec (G x) - f x) (fun _ => 0) := by
    have hAG : MemLp (fun x => a.mulVec (G x) - f x) 2 volume :=
      (hGL2.continuousLinearMap_comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin a))).sub
        hf
    refine ⟨fun i => ((memLp_pi_iff.1 hAG i).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
      (locallyIntegrable_const 0).locallyIntegrableOn _, fun ψ hψ => ?_⟩
    simp only [zero_mul, integral_zero, neg_zero, Measure.restrict_univ]
    have hgψ : ∀ k, MemLp (fun x => gradient ψ x k) 2 volume := fun k =>
      hψL _ (isSpatialTest_coordinateDerivative hψ k)
    have haψ : ∀ k, MemLp (fun x => (a.mulVec (gradient ψ x)) k) 2 volume := fun k => by
      simp only [Matrix.mulVec, dotProduct]
      exact memLp_finsetSum _ fun j _ => (hgψ j).const_mul (a k j)
    set A : (Vec d → Vec d) → (Vec d → Vec d) → ℝ := fun H F =>
      (∑ k, ∫ x, (a.mulVec (gradient ψ x)) k * H x k) - ∑ k, ∫ x, gradient ψ x k * F x k
      with hAdef
    have hAeq : ∀ H F : Vec d → Vec d, (∀ k, MemLp (fun x => H x k) 2 volume) →
        (∀ k, MemLp (fun x => F x k) 2 volume) →
        ∫ x, dot (a.mulVec (H x) - F x) (gradient ψ x) = A H F := by
      intro H F hH hF
      rw [hAdef, integral_congr_ae (Eventually.of_forall (hsplit H F ψ)), integral_sub
        (integrable_finsetSum _ fun k _ => integrable_mul_of_memLp_two (haψ k) (hH k))
        (integrable_finsetSum _ fun k _ => integrable_mul_of_memLp_two (hgψ k) (hF k)),
        integral_finsetSum _ fun k _ => integrable_mul_of_memLp_two (haψ k) (hH k),
        integral_finsetSum _ fun k _ => integrable_mul_of_memLp_two (hgψ k) (hF k)]
    have hn : ∀ n, A (Gn n) (φ n) = 0 := fun n => by
      have h0 := (hasWeakDivergence_constantCoefficientPotential hd hsym ha (hφs n)
        (hφc n)).2.2 ψ hψ
      simp only [zero_mul, integral_zero, neg_zero, Measure.restrict_univ] at h0
      rw [← hAeq _ _ (hGk n) (hφk n)]
      exact h0
    have hlim : Tendsto (fun n => A (Gn n) (φ n)) atTop (𝓝 (A G f)) := by
      simp only [hAdef]
      refine (tendsto_finsetSum (s := Finset.univ)
        (f := fun k n => ∫ x, (a.mulVec (gradient ψ x)) k * Gn n x k) fun k _ => ?_).sub
        (tendsto_finsetSum (s := Finset.univ)
          (f := fun k n => ∫ x, gradient ψ x k * φ n x k) fun k _ => ?_)
      · exact tendsto_integral_mul_of_eLpNorm_sub (haψ k) (hgL k) (fun n => hGk n k) (hGt k)
      · exact tendsto_integral_mul_of_eLpNorm_sub (hgψ k) (hfk k) (fun n => hφk n k) (hft k)
    rw [hAeq G f hgL hfk]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hn n).symm)
  exact ⟨hwg, hdiv⟩

/-- **Existence on `L²`, part 4: (5.47) on `L²`.** If `∇u_n = P_ā f_n → G` and `f_n → f` in
`L²`, then `∫ |G|² ≤ ∫ |f|²`, the limit of (5.47) for the `f_n`. -/
theorem integral_euclideanSq_le_of_approx {f : Vec d → Vec d} (hf : MemLp f 2 volume)
    {φ : ℕ → Vec d → Vec d}
    (hφc : ∀ n, HasCompactSupport (φ n)) (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    {G : Vec d → Vec d} (hGL2 : MemLp G 2 volume)
    (hGt : ∀ k, Tendsto (fun n => eLpNorm (fun x =>
        gradient (constantCoefficientPotential a (φ n)) x k - G x k) 2 volume) atTop (𝓝 0))
    (hft : ∀ k, Tendsto (fun n => eLpNorm (fun x => φ n x k - f x k) 2 volume) atTop (𝓝 0)) :
    ∫ x, euclideanSq (G x) ≤ ∫ x, euclideanSq (f x) := by
  set u : ℕ → Vec d → ℝ := fun n => constantCoefficientPotential a (φ n) with hudef
  set Gn : ℕ → Vec d → Vec d := fun n => gradient (u n) with hGndef
  have hGL : ∀ n, MemLp (Gn n) 2 volume := fun n =>
    memLp_gradient_constantCoefficientPotential hd hsym ha (hφs n) (hφc n)
  have hGk : ∀ n k, MemLp (fun x => Gn n x k) 2 volume := fun n k => memLp_pi_iff.1 (hGL n) k
  have hφL : ∀ n, MemLp (φ n) 2 volume := fun n =>
    (hφs n).continuous.memLp_of_hasCompactSupport (hφc n)
  have hφk : ∀ n k, MemLp (fun x => φ n x k) 2 volume := fun n k => memLp_pi_iff.1 (hφL n) k
  have hfk : ∀ k, MemLp (fun x => f x k) 2 volume := fun k => memLp_pi_iff.1 hf k
  have hgL : ∀ k, MemLp (fun x => G x k) 2 volume := memLp_pi_iff.1 hGL2
  -- (5.47) on `L²`
  have hnorm : ∫ x, euclideanSq (G x) ≤ ∫ x, euclideanSq (f x) := by
    have h1 : Tendsto (fun n => ∫ x, euclideanSq (Gn n x)) atTop (𝓝 (∫ x, euclideanSq (G x))) := by
      have e1 : ∀ n, ∫ x, euclideanSq (Gn n x) = ∑ k, ∫ x, Gn n x k ^ 2 := fun n =>
        integral_euclideanSq_eq_sum (hGk n)
      simp only [e1, integral_euclideanSq_eq_sum (h := G) hgL]
      exact tendsto_finsetSum _ fun k _ =>
        tendsto_integral_sq_of_eLpNorm_sub (fun n => hGk n k) (hgL k) (hGt k)
    have h2 : Tendsto (fun n => ∫ x, euclideanSq (φ n x)) atTop (𝓝 (∫ x, euclideanSq (f x))) := by
      have e1 : ∀ n, ∫ x, euclideanSq (φ n x) = ∑ k, ∫ x, φ n x k ^ 2 := fun n =>
        integral_euclideanSq_eq_sum (hφk n)
      simp only [e1, integral_euclideanSq_eq_sum hfk]
      exact tendsto_finsetSum _ fun k _ =>
        tendsto_integral_sq_of_eLpNorm_sub (fun n => hφk n k) (hfk k) (hft k)
    exact le_of_tendsto_of_tendsto' h1 h2 fun n =>
      integral_euclideanSq_gradient_constantCoefficientPotential_le hd hsym ha (hφs n) (hφc n)
  exact hnorm

/-- **`P_ā f` for `f ∈ L²(ℝᵈ; ℝᵈ)`, and (5.47) on `L²`** ((5.9)-(5.11), recalled from (0.37);
filled gap, see the module docstring): there is `G` with `IsHelmholtzProjection ā f G` and
`∫ |G|² ≤ ∫ |f|²`. -/
theorem exists_isHelmholtzProjection_of_memLp {f : Vec d → Vec d} (hf : MemLp f 2 volume) :
    ∃ G : Vec d → Vec d, IsHelmholtzProjection a f G ∧
      ∫ x, euclideanSq (G x) ≤ ∫ x, euclideanSq (f x) := by
  -- the approximants `f_n ∈ C_c^∞`, `‖f − f_n‖₂ ≤ 2^{-n}`
  have happrox : ∀ n : ℕ, ∃ φ : Vec d → Vec d, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (f - φ) 2 volume ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n =>
    hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (by positivity)
  choose φ hφc hφs hφf using happrox
  obtain ⟨hGtot, hft, G, hGL2, hGt⟩ :=
    exists_tendsto_gradient_potential_of_approx hd hsym ha hf hφc hφs hφf
  obtain ⟨U, hUloc, hUL, hUt⟩ := exists_tendsto_potential_of_approx hd hsym ha hφc hφs hGtot
  obtain ⟨hwg, hdiv⟩ :=
    hasWeakGradient_and_divergence_of_approx hd hsym ha hf hφc hφs hUloc hUL hUt hGL2 hGt hft
  exact ⟨G, ⟨U, hwg, hGL2, hdiv⟩,
    integral_euclideanSq_le_of_approx hd hsym ha hf hφc hφs hGL2 hGt hft⟩

end Existence

end QSH.WhiteNoise
