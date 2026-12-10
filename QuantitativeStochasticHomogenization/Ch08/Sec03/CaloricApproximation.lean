import QuantitativeStochasticHomogenization.Ch08.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec03.EndpointContinuity
import QuantitativeStochasticHomogenization.Ch08.Sec02.DirichletZero
import QuantitativeStochasticHomogenization.Ch11.Sec05.BallLipschitzDomain
import QuantitativeStochasticHomogenization.Ch03.Sec01.Proposition32
import QuantitativeStochasticHomogenization.AppB.TheoremB10
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse
import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24
import QuantitativeStochasticHomogenization.Ch08.Sec03.ParabolicDilation
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates
import QuantitativeStochasticHomogenization.Ch08.Sec02.CaloricInteriorGrad
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# The caloric approximation (the parabolic form of Proposition 3.2)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, the input of the proof of Theorem 8.7 (AKM.txt 19589: "The proof of Theorem 8.7
requires the following parabolic version of Lemma 3.4"). Not printed: the proof is that of
Proposition 3.2 (AKM.txt 5434–5457) with Theorem 8.3 in place of Theorem 2.18.

The proof of Proposition 3.2, transposed:

1. the interior Meyers estimate (3.14) bounds `∇u` in `L^{2+δ}(Q_{R/2})`;
2. after the dilation `(x, t) ↦ (x/R, t/R²)` (`ε = R⁻¹`), the data `f = u - (u)_{Q_R}` on
   `U × I = B_{1/2} × (-1/4, 0)` is in `W^{1,2+δ}_par(I × U)`, with `∂ₜf = ∇·(a(·/ε)∇f)` and
   `‖f‖_{W̲^{1,2+δ}_par} ≤ K ‖u - (u)_{Q_R}‖_{L̲²(Q_R)}`; the heterogeneous solution of the
   Cauchy–Dirichlet problem with data `f` is `f` itself;
3. the homogenized solution `ū` of the Cauchy–Dirichlet problem with data `f` (existence:
   `cauchy_dirichlet_existence_statement`) is carried back to `w` on `Q_{R/2}`;
4. Theorem 8.3 (`theorem_8_3_random_statement`) with `σ = (s + d)/2`, the random scale
   `X_s = max (X_σ^{1/s}) 2` (the print: `X_{(s+d)/2}^{1/s} ∨ 1`; here `2` so that `ε ≤ 1/2`) and
   `α = min β 1 / 2` gives the rate `ε^{β(d-σ)} + X_σ ε^σ ≤ 2 R^{-α(d-s)}` for `R ≥ X_s`.

Steps 1–3 at a fixed coefficient field are `caloric_scale_reduction_statement`;
`section_8_3_caloric_approximation_of_scale_reduction` is step 4.
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Steps 1–3 of the caloric approximation at a fixed coefficient field** (the deterministic
part of the transposed proof of Proposition 3.2): there are `δ(d, Λ) > 0` and `K(d, Λ)` such that,
for every coefficient field `a`, `R ≥ 2` and weak solution `u` of `∂ₜu - ∇·(a∇u) = 0` on
`B_R × (-R², 0)`, the rescaled data `f(y, τ) = u(R y, R² τ) - (u)_{Q_R}` on
`B_{1/2} × (-1/4, 0)` is in `W^{1,2+δ}_par` with `∂ₜf = ∇·(a(R ·)∇f)` and
`‖f‖_{W̲^{1,2+δ}_par} ≤ K ‖u - (u)_{Q_R}‖_{L̲²(Q_R)}`, and every weak solution `ū` of
`∂ₜū - ∇·(A∇ū) = 0` on `B_{1/2} × (-1/4, 0)` is carried back to a weak solution `w` on `Q_{R/2}`
with `‖u - w‖_{L̲²(Q_{R/2})} ≤ ‖f - ū‖_{L̲²(B_{1/2} × (-1/4, 0))}`. -/
def caloric_scale_reduction_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ →
  ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ (a : CoefficientField d Λ) (R : ℝ), 2 ≤ R →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0) →
      ∃ f : PDE.ParH1Function (ball (0 : Vec d) (1 / 2)) (Ioo (-(1 / 4)) 0),
        IsParabolicW1pData (ball 0 (1 / 2)) (Ioo (-(1 / 4)) 0) (ENNReal.ofReal (2 + δ)) f
          (fun z => (a (R • z.1)).mulVec (f.grad z)) ∧
        parabolicSobolevNorm (ball 0 (1 / 2) ×ˢ Ioo (-(1 / 4)) 0) (ENNReal.ofReal (2 + δ))
            f.toFun f.grad (fun z => (a (R • z.1)).mulVec (f.grad z)) ≤
          ENNReal.ofReal (K * scalarRms volume (parabolicCylinder d R)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y)) ∧
        ∀ (A : Mat d) (ū : PDE.ParH1Function (ball (0 : Vec d) (1 / 2)) (Ioo (-(1 / 4)) 0)),
          IsParabolicFluxSolution (ball 0 (1 / 2)) (Ioo (-(1 / 4)) 0) ū
            (fun z => A.mulVec (ū.grad z)) →
          ∃ w : PDE.ParH1Function (ball (0 : Vec d) (R / 2)) (Ioc (-((R / 2) ^ 2)) 0),
            PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) (R / 2))
              (Ioc (-((R / 2) ^ 2)) 0) w ∧
            scalarRms volume (parabolicCylinder d (R / 2)) (fun z => u.toFun z - w.toFun z) ≤
              scalarRms volume (ball 0 (1 / 2) ×ˢ Ioo (-(1 / 4)) 0)
                (fun z => f.toFun z - ū.toFun z)

/-! ## Step 3: the homogenized solution at the scale `R` -/

/-- `r⁻¹ B_ρ = B_{ρ/r}`. -/
theorem inv_smul_ball_zero {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    r⁻¹ • ball (0 : Vec d) ρ = ball 0 (ρ / r) := by
  ext x
  rw [Set.mem_inv_smul_set_iff₀ hr.ne', mem_ball_zero_iff', mem_ball_zero_iff',
    euclideanNorm_smul_abs, abs_of_pos hr, lt_div_iff₀ hr, mul_comm]

/-- **Step 3** (see the module docstring): a weak solution `ū` of `∂ₜū - ∇·(A∇ū) = 0` on
`B_{1/2} × (-1/4, 0)` and a constant `c` give the weak solution
`w(x, t) = ū(x/R, t/R²) + c` on `Q_{R/2} = B_{R/2} × (-R²/4, 0]` (with the slice of `ū` at the top
time `0` from `exists_parH1Function_Ioc`). -/
theorem exists_dilate_back_solution {A : Mat d} {R : ℝ} (hR : 0 < R)
    (ū : PDE.ParH1Function (ball (0 : Vec d) (1 / 2)) (Ioo (-(1 / 4)) 0))
    (hū : IsParabolicFluxSolution (ball 0 (1 / 2)) (Ioo (-(1 / 4)) 0) ū
      (fun z => A.mulVec (ū.grad z))) (c : ℝ) :
    ∃ w : PDE.ParH1Function (ball (0 : Vec d) (R / 2)) (Ioc (-((R / 2) ^ 2)) 0),
      PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) (R / 2))
        (Ioc (-((R / 2) ^ 2)) 0) w ∧
      ∀ z : Vec d × ℝ, z.2 ≠ 0 →
        w.toFun z = ū.toFun (PDE.Parabolic.Rescale.cylMap 0 R⁻¹ 0 z) + c := by
  have hUo : IsOpen (ball (0 : Vec d) (1 / 2)) := by
    rw [ball_eq_euclideanBall 0 (by norm_num)]; exact PDE.isOpen_euclideanBall 0 _
  have hG : ∀ i, MemLp (fun z => A.mulVec (ū.grad z) i) 2
      (volume.restrict (ball (0 : Vec d) (1 / 2) ×ˢ Ioo (-(1 / 4)) 0)) := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (ū.gradMemL2 j).const_mul (A i j)
  obtain ⟨ū', h1, h2⟩ := exists_parH1Function_Ioc hUo (by norm_num) ū hG hū
  have hū' : IsParabolicFluxSolution (ball 0 (1 / 2)) (Ioc (-(1 / 4)) 0) ū'
      (fun z => A.mulVec (ū'.grad z)) := by
    rw [h2]
    exact isParabolicFluxSolution_Ioc_of_Ioo hUo.measurableSet h1 hū
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  have hV : R⁻¹⁻¹ • ball (0 : Vec d) (1 / 2) = ball 0 (R / 2) := by
    rw [inv_smul_ball_zero hr, div_inv_eq_mul]
    congr 1
    ring
  have hI : Ioc (R⁻¹ ^ 2 * -((R / 2) ^ 2)) (R⁻¹ ^ 2 * 0) ⊆ Ioc (-(1 / 4 : ℝ)) 0 := by
    have e : R⁻¹ ^ 2 * -((R / 2) ^ 2) = -(1 / 4) := by
      rw [mul_neg, ← mul_pow, mul_div_assoc', inv_mul_cancel₀ hR.ne']
      norm_num
    rw [e, mul_zero]
  have hdil := isParabolicFluxSolution_dilateParH1 hr hV hUo.measurableSet measurableSet_Ioc hI
    hū'
  set w₀ := dilateParH1 hr hV hI ū' with hw₀
  have hw₀s : IsParabolicFluxSolution (ball 0 (R / 2)) (Ioc (-((R / 2) ^ 2)) 0) w₀
      (fun z => A.mulVec (w₀.grad z)) := by
    have e : (fun z => R⁻¹ • A.mulVec (ū'.grad (PDE.Parabolic.Rescale.cylMap 0 R⁻¹ 0 z))) =
        fun z => A.mulVec (w₀.grad z) := by
      funext z
      rw [hw₀, dilateParH1_grad, Matrix.mulVec_smul]
    rw [← e]
    exact hdil
  have hBm : MeasurableSet (ball (0 : Vec d) (R / 2)) := by
    rw [ball_eq_euclideanBall 0 (by positivity)]
    exact (PDE.isOpen_euclideanBall 0 _).measurableSet
  have hBt : volume (ball (0 : Vec d) (R / 2)) ≠ ⊤ := volume_ball_ne_top' 0 _
  have hIt : volume (Ioc (-((R / 2) ^ 2)) (0 : ℝ)) ≠ ⊤ := by simp
  refine ⟨subConstParH1 hBm hBt hIt w₀ (-c),
    isParabolicWeakSolution_of_fluxSolution
      (isParabolicFluxSolution_subConstParH1 hBm hBt hIt hw₀s (-c)), fun z hz => ?_⟩
  rw [subConstParH1_toFun, hw₀, dilateParH1_toFun, sub_neg_eq_add]
  congr 1
  refine h1 _ ?_
  rw [PDE.Parabolic.Rescale.cylMap_apply]
  simp only [zero_add]
  exact mul_ne_zero (pow_ne_zero 2 hr.ne') hz

/-- `B_{1/2} ⊆ □₀`. -/
theorem ball_half_subset_triadicCube_zero : ball (0 : Vec d) (1 / 2) ⊆ triadicCube d 0 :=
  fun x hx => by
    have h := mem_ball_zero_iff'.1 hx
    refine Set.mem_pi.2 fun i _ => ?_
    have hi := (abs_coord_le_euclideanNorm x i).trans_lt h
    rw [abs_lt] at hi
    simp only [pow_zero, Set.mem_Ioo]
    constructor <;> linarith [hi.1, hi.2]

/-- **The caloric approximation from Theorem 8.3** (step 4 of the transposed proof of
Proposition 3.2, see the module docstring): Theorem 8.3, the existence for the Cauchy–Dirichlet
problem and the scale reduction (steps 1–3) give the caloric approximation.
Filled gap: the random scale is `X_σ^{1/s} ∨ 2` (the print: `∨ 1`), since Theorem 8.3 needs
`ε = R⁻¹ ≤ 1/2` (AKM.txt 19060), and the rate exponent is `α = min β 1 / 2`. -/
theorem section_8_3_caloric_approximation_of_scale_reduction
    (h83 : theorem_8_3_random_statement) (hCD : cauchy_dirichlet_existence_statement)
    (hS : caloric_scale_reduction_statement) : section_8_3_caloric_approximation_statement := by
  intro d Λ hd hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨δ, K, hδ, hK, hSa⟩ := hS d Λ hd hΛ
  have hUo : IsOpen (ball (0 : Vec d) (1 / 2)) := by
    rw [ball_eq_euclideanBall 0 (by norm_num)]; exact PDE.isOpen_euclideanBall 0 _
  have hUb : Bornology.IsBounded (ball (0 : Vec d) (1 / 2)) :=
    isBounded_ball_of_pos 0 (by norm_num)
  obtain ⟨β, hβ, h83a⟩ := h83 d Λ hd hΛ δ hδ (ball 0 (1 / 2))
    (isLipschitzDomain_ball 0 (by norm_num)) ball_half_subset_triadicCube_zero
  refine ⟨min β 1 / 2, by positivity, fun s hs hsd => ?_⟩
  have hds : 0 < (d : ℝ) - s := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := h83a ((s + d) / 2) (by linarith) (by linarith) (-(1 / 4)) 0
    (by norm_num) (by norm_num) le_rfl
  obtain ⟨CX, hCX⟩ : ∃ CX : ℝ,
      CX = (2 : ℝ) ^ s⁻¹ * max (C₁ ^ (1 / s)) (2 / Real.log 2 ^ s⁻¹) := ⟨_, rfl⟩
  have hCX0 : 0 ≤ CX := by
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [hCX]; positivity
  obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, CA = 2 * C₁ * K := ⟨_, rfl⟩
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  refine ⟨CX + CA + 1, by linarith, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hsym := homogenizedMatrix_transpose hP hΛ0
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  obtain ⟨X₁, hX₁, hX₁0, hae⟩ := h1 P hP
  refine ⟨fun a => max (X₁ a ^ (1 / s)) 2, ?_, fun a => by
    have := le_max_right (X₁ a ^ (1 / s)) 2; linarith, ?_⟩
  · have h1' := hX₁.rpow hX₁0 (one_div_pos.2 hs)
    rw [one_div_one_div] at h1'
    have h2 := osBound_of_le_const (P := P) (X := fun _ => (2 : ℝ)) measurable_const hs two_pos
      (Eventually.of_forall fun _ => le_rfl)
    refine (osBound_max h1' h2).mono_scale ?_
    rw [← hCX]
    linarith
  filter_upwards [hae] with a ha
  intro R hR u hu
  have hR2 : 2 ≤ R := (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hXR : X₁ a ≤ R ^ s := by
    have h := (le_max_left _ _).trans hR
    have e : X₁ a = (X₁ a ^ (1 / s)) ^ s := by
      rw [← Real.rpow_mul (hX₁0 a), one_div_mul_cancel hs.ne', Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (hX₁0 a) _) h hs.le
  obtain ⟨f, hdata, hnorm, hback⟩ := hSa a R hR2 u hu
  -- the homogenized solution with data `f`
  have hdata2 : IsParabolicW1pData (ball 0 (1 / 2)) (Ioo (-(1 / 4)) 0) 2 f
      (fun z => (a (R • z.1)).mulVec (f.grad z)) := by
    have hfin : IsFiniteMeasure ((volume : Measure (Vec d × ℝ)).restrict
        (ball 0 (1 / 2) ×ˢ Ioo (-(1 / 4)) 0)) := by
      refine isFiniteMeasure_restrict.2 ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (volume_ball_ne_top' 0 _) (by simp)
    have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨hf1, hf2, hf3, hf4⟩ := hdata
    exact ⟨hf1.mono_exponent h2, fun i => (hf2 i).mono_exponent h2,
      fun i => (hf3 i).mono_exponent h2, hf4⟩
  obtain ⟨ū, hūD, hūF⟩ := hCD d Λ hΛ.le (ball 0 (1 / 2)) hUo hUb (-(1 / 4)) 0 (by norm_num)
    (homogenizedMatrix P) hsym hbd f _ hdata2
  obtain ⟨w, hw, hwle⟩ := hback (homogenizedMatrix P) ū hūF
  refine ⟨w, hw, ?_⟩
  -- Theorem 8.3 with `ε = R⁻¹` and `uε = f`
  have hε : 0 < R⁻¹ := inv_pos.2 hR0
  have hε2 : R⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hR0 (by norm_num), one_div, inv_inv]; exact hR2
  have hfl : IsParabolicFluxSolution (ball 0 (1 / 2)) (Ioo (-(1 / 4)) 0) f
      (fun z => (a (R⁻¹⁻¹ • z.1)).mulVec (f.grad z)) := by
    rw [inv_inv]; exact hdata.2.2.2
  have hD0 : IsParabolicDirichletZero (ball (0 : Vec d) (1 / 2)) (-(1 / 4)) 0
      (fun z => f.toFun z - f.toFun z) (fun z => f.grad z - f.grad z) := by
    simp only [sub_self]
    exact isParabolicDirichletZero_zero _ _ _
  have hb := ha R⁻¹ hε hε2 f _ hdata f ū hD0 hfl hūD hūF
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = scalarRms volume (parabolicCylinder d R)
      (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y) := ⟨_, rfl⟩
  rw [← hρ] at hnorm ⊢
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = scalarRms volume (ball 0 (1 / 2) ×ˢ Ioo (-(1 / 4)) 0)
      (fun z => f.toFun z - ū.toFun z) := ⟨_, rfl⟩
  rw [← he] at hwle hb
  -- the rate
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = R ^ (-(min β 1 / 2 * ((d : ℝ) - s))) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Real.rpow_nonneg hR0.le _
  have hb1 : R⁻¹ ^ (β * ((d : ℝ) - (s + d) / 2)) ≤ E := by
    rw [hE]
    refine inv_rpow_le_rpow_neg hR1 ?_
    have : min β 1 * ((d : ℝ) - s) ≤ β * ((d : ℝ) - s) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hds.le
    linarith
  have hb2 : X₁ a * R⁻¹ ^ ((s + d) / 2) ≤ E := by
    rw [hE]
    calc X₁ a * R⁻¹ ^ ((s + d) / 2) ≤ R ^ s * R ^ (-((s + d) / 2)) :=
          mul_le_mul hXR (inv_rpow_le_rpow_neg hR1 le_rfl)
            (Real.rpow_nonneg (inv_nonneg.2 hR0.le) _) (Real.rpow_nonneg hR0.le _)
      _ = R ^ (-(((d : ℝ) - s) / 2)) := by
          rw [← Real.rpow_add hR0]; congr 1; ring
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
          have : min β 1 * ((d : ℝ) - s) ≤ 1 * ((d : ℝ) - s) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hds.le
          linarith
  have hrate0 : 0 ≤ R⁻¹ ^ (β * ((d : ℝ) - (s + d) / 2)) + X₁ a * R⁻¹ ^ ((s + d) / 2) :=
    add_nonneg (Real.rpow_nonneg hε.le _)
      (mul_nonneg (hX₁0 a) (Real.rpow_nonneg hε.le _))
  -- the first summand of (8.13)
  have hfirst : ENNReal.ofReal e ≤ ENNReal.ofReal (C₁ * (K * ρ) * (2 * E)) := by
    refine (le_self_add.trans (le_self_add.trans hb)).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hC₁.le (mul_nonneg hK.le hρ0)),
      ENNReal.ofReal_mul hC₁.le]
    exact mul_le_mul' (mul_le_mul' le_rfl hnorm) (ENNReal.ofReal_le_ofReal (by linarith))
  have he0 : e ≤ C₁ * (K * ρ) * (2 * E) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC₁.le (mul_nonneg hK.le hρ0))
      (mul_nonneg zero_le_two hE0))).1 hfirst
  rw [← hE]
  calc _ ≤ e := hwle
    _ ≤ C₁ * (K * ρ) * (2 * E) := he0
    _ = CA * E * ρ := by rw [hCA]; ring
    _ ≤ (CX + CA + 1) * E * ρ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hE0) hρ0

end QSH
