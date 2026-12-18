import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma332
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326UniformCharts
import QuantitativeStochasticHomogenization.AppB.LipschitzSobolevPoincare
import QuantitativeStochasticHomogenization.AppC.ReverseHolder
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Approx
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFiniteBallCore
import QuantitativeStochasticHomogenization.Ch01.Sec03.DirichletEnergyCorrectorBounds
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaLocal

/-!
# Lemma 3.32 for every radius `R` (pp. 112–114, with the large-`R` gap filled)

The printed proof of Lemma 3.32 (`Lemma332.lemma_3_32_le`) reaches the radii `R` up to a scale of
`U`. Its last sentence, "From this (3.114) follows easily", does not cover `R → ∞`; the
statement is true for every `R` and the scales above `R_s = max(4D, (2K)^{1/α})`, where
`U ⊆ B_D`, are filled in as follows:

* at `r₂ = max(4D, ε max(X, (2K)^{1/α})) ≤ R/2` the approximation `w = w_{r₂}` of (3.137) is
  `A`-harmonic in all of `U` (as `B_{r₂/2} ∩ U = U`), and `w - g ∈ H¹₀(U)` because its zero
  extension
  has a weak gradient on `B_{r₂/2} ⊇ Ū` (the library fact `ZeroExtensionH01`, here a hypothesis);
* testing the equation of `w` with `w - g` and the `H¹₀` Poincaré inequality give
  `‖w - g‖_{L̲²(U)} ≤ C ‖∇g‖_{L^∞(U)}`; the Sobolev–Poincaré inequality on the Lipschitz domain
  `U` and
  the chart of `U` at `0` give `‖g - g(0)‖_{L̲²(U)} ≤ C ‖∇g‖_{L^∞(U)}`;
* since `K (ε/r₂)^α ≤ ½`, (3.138) at `r₂` absorbs: `‖u - g(0)‖_{L̲²(U)} ≤ r₂ ‖∇g‖ + C ‖∇g‖`;
* radii `r ≥ R_s` then follow directly, and radii `r < R_s` from the printed proof at `R' = 2R_s`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Matrix Topology

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Lemma332

/-- **The library fact `ZeroExtensionH01` for `U`**: a function `v ∈ H¹(U)` whose zero extension
has the weak gradient `1_U G` in an open `V ⊇ Ū` lies in `H¹₀(U)`. Standard fact used by AKM (3.114)
at large scales; taken here as a hypothesis. -/
def ZeroExtensionH01 (U : Set (Vec d)) : Prop :=
  ∀ (V : Set (Vec d)) (v : Vec d → ℝ) (G : Vec d → Vec d), IsOpen V → closure U ⊆ V →
    H1 U v G → VanishesOnFrontierWithin V U v G → H01 U v G

section Energy

theorem memLp_mulVec_of_memLp {μ : Measure (Vec d)} (A : Mat d) {W : Vec d → Vec d}
    (hW : MemLp W 2 μ) : MemLp (fun x => A.mulVec (W x)) 2 μ := by
  refine memLp_pi_iff.2 fun i => ?_
  show MemLp (fun x => ∑ j, A i j * W x j) 2 μ
  exact memLp_finsetSum _ fun j _ => (memLp_pi_iff.1 hW j).const_mul (A i j)

theorem integrable_dot_of_memLp {μ : Measure (Vec d)} {f g : Vec d → Vec d} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => dot (f x) (g x)) μ := by
  unfold dot
  exact integrable_finsetSum _ fun i _ =>
    (memLp_pi_iff.1 hf i).integrable_mul (memLp_pi_iff.1 hg i)

theorem euclideanSq_nonneg' (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- **The energy estimate for the Dirichlet problem**: if `∇·(A W) = 0` in `U` and `v ∈ H¹₀(U)` has
the gradient `W - G`, then `∫_U |W - G|² ≤ Λ ∫_U |G|²` (testing the equation with `v`). -/
theorem integral_euclideanSq_le_of_H01 {U : Set (Vec d)} {Λ : ℝ} {A : Mat d}
    (hsym : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ) {v : Vec d → ℝ}
    {W G : Vec d → Vec d} (hW : MemLp W 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => A.mulVec (W x)) (fun _ => 0))
    (hv : H01 U v (fun x => W x - G x)) :
    ∫ x in U, euclideanSq (W x - G x) ≤ Λ * ∫ x in U, euclideanSq (G x) := by
  have hV : MemLp (fun x => W x - G x) 2 (volume.restrict U) := hW.sub hG
  have hAW := memLp_mulVec_of_memLp A hW
  have h0 : ∫ x in U, dot (A.mulVec (W x)) (W x - G x) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hAW hdiv hv
  have hpt : ∀ x, dot (W x - G x) (A.mulVec (W x - G x)) + dot (W x) (A.mulVec (W x)) =
      2 * dot (A.mulVec (W x)) (W x - G x) + dot (G x) (A.mulVec (G x)) := fun x => by
    have hs := dot_mulVec_comm_of_symm hsym (W x) (G x)
    have hc : dot (A.mulVec (W x)) (G x) = dot (G x) (A.mulVec (W x)) := by
      unfold dot
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hc2 : dot (A.mulVec (W x)) (W x) = dot (W x) (A.mulVec (W x)) := by
      unfold dot
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have e1 : dot (W x - G x) (A.mulVec (W x - G x)) = dot (W x) (A.mulVec (W x)) -
        dot (W x) (A.mulVec (G x)) - dot (G x) (A.mulVec (W x)) +
          dot (G x) (A.mulVec (G x)) := by
      simp only [dot, Matrix.mulVec_sub, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    have e2 : dot (A.mulVec (W x)) (W x - G x) =
        dot (A.mulVec (W x)) (W x) - dot (A.mulVec (W x)) (G x) := by
      simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [e1, e2, hc, hc2, hs]
    ring
  have i1 := integrable_dot_of_memLp hV (memLp_mulVec_of_memLp A hV)
  have i2 := integrable_dot_of_memLp hW hAW
  have i3 := integrable_dot_of_memLp hAW hV
  have i4 := integrable_dot_of_memLp hG (memLp_mulVec_of_memLp A hG)
  have iV : Integrable (fun x => euclideanSq (W x - G x)) (volume.restrict U) :=
    integrable_dot_of_memLp hV hV
  have iG : Integrable (fun x => euclideanSq (G x)) (volume.restrict U) :=
    integrable_dot_of_memLp hG hG
  have hint : (∫ x in U, dot (W x - G x) (A.mulVec (W x - G x))) +
      ∫ x in U, dot (W x) (A.mulVec (W x)) = ∫ x in U, dot (G x) (A.mulVec (G x)) := by
    calc (∫ x in U, dot (W x - G x) (A.mulVec (W x - G x))) +
          ∫ x in U, dot (W x) (A.mulVec (W x))
        = ∫ x in U, (dot (W x - G x) (A.mulVec (W x - G x)) + dot (W x) (A.mulVec (W x))) :=
          (integral_add i1 i2).symm
      _ = ∫ x in U, (2 * dot (A.mulVec (W x)) (W x - G x) + dot (G x) (A.mulVec (G x))) :=
          integral_congr_ae (ae_of_all _ hpt)
      _ = 2 * (∫ x in U, dot (A.mulVec (W x)) (W x - G x)) +
          ∫ x in U, dot (G x) (A.mulVec (G x)) := by
          rw [integral_add (i3.const_mul 2) i4, integral_const_mul]
      _ = ∫ x in U, dot (G x) (A.mulVec (G x)) := by rw [h0]; ring
  have hlow : ∫ x in U, euclideanSq (W x - G x) ≤
      ∫ x in U, dot (W x - G x) (A.mulVec (W x - G x)) :=
    integral_mono iV i1 fun x => (hA (W x - G x)).1
  have hWpos : 0 ≤ ∫ x in U, dot (W x) (A.mulVec (W x)) :=
    integral_nonneg fun x => (euclideanSq_nonneg' (W x)).trans (hA (W x)).1
  have hup : ∫ x in U, dot (G x) (A.mulVec (G x)) ≤ Λ * ∫ x in U, euclideanSq (G x) := by
    rw [← integral_const_mul]
    exact integral_mono i4 (iG.const_mul Λ) fun x => (hA (G x)).2
  linarith

end Energy

section Domain

theorem continuous_euclideanNorm' : Continuous (euclideanNorm : Vec d → ℝ) :=
  Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)

/-- A bounded `U` lies, with its closure, in a Euclidean ball `B_D`. -/
theorem exists_closure_subset_ball {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ closure U, euclideanNorm x < D := by
  obtain ⟨C, hC⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
    continuous_euclideanNorm'.continuousOn
  refine ⟨|C| + 1, by positivity, fun x hx => ?_⟩
  have h := hC x hx
  rw [Real.norm_eq_abs] at h
  have := le_abs_self (euclideanNorm x)
  have := le_abs_self C
  linarith

theorem ball_inter_eq_of_closure {U : Set (Vec d)} {D t : ℝ}
    (hD : ∀ x ∈ closure U, euclideanNorm x < D) (ht : D ≤ t) : ball (0 : Vec d) t ∩ U = U := by
  refine inter_eq_right.2 fun x hx => ?_
  show euclideanNorm (x - 0) < t
  rw [sub_zero]
  exact (hD x (subset_closure hx)).trans_le ht

theorem eLpMeanNormOn_le_ofReal_of_forall {U : Set (Vec d)} (hUo : IsOpen U)
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) {p : ℝ≥0∞} {f : Vec d → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) (h : ∀ x ∈ U, ‖f x‖ ≤ M) :
    PDE.eLpMeanNormOn U p f ≤ ENNReal.ofReal M := by
  have h' : ∀ᵐ x ∂(volume.restrict U), ‖f x‖ ≤ M :=
    (ae_restrict_iff' hUo.measurableSet).2 (ae_of_all _ h)
  have hae : ∀ᵐ x ∂((volume U)⁻¹ • volume.restrict U), ‖f x‖ ≤ M :=
    Measure.ae_smul_measure h' _
  have h1 : ((volume U)⁻¹ • volume.restrict U) Set.univ = 1 := by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hU0 hUt]
  have := eLpNorm_le_of_ae_bound (p := p) (hf.smul_measure _) hae
  rw [h1, ENNReal.one_rpow, one_mul] at this
  exact this

/-- A `C¹` function is in `H¹(U)` on a bounded open `U` where `|∇g| ≤ S`. -/
theorem h1_of_contDiff {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {S : ℝ}
    (hS : ∀ y ∈ U, euclideanNorm (gradient g y) ≤ S) : H1 U g (gradient g) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  obtain ⟨Mg, hMg⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hgc := continuous_gradient_of_contDiff hg
  refine ⟨MemLp.of_bound hg.continuous.aestronglyMeasurable Mg
      ((ae_restrict_iff' hUo.measurableSet).2 (ae_of_all _ fun x hx => hMg x (subset_closure hx))),
    MemLp.of_bound hgc.aestronglyMeasurable S
      ((ae_restrict_iff' hUo.measurableSet).2 (ae_of_all _ fun x hx =>
        (norm_le_euclideanNorm' _).trans (hS x hx))),
    Lemma415Approx.hasWeakGradient_gradient_of_differentiable (hg.differentiable (by norm_num))
      hgc U⟩

theorem scalarRms_const' {V : Set (Vec d)} (h0 : volume V ≠ 0) (ht : volume V ≠ ⊤) (c : ℝ) :
    scalarRms volume V (fun _ => c) = |c| := by
  show Real.sqrt (⨍ _ in V, c ^ 2 ∂volume) = |c|
  rw [setAverage_const h0 ht]
  exact Real.sqrt_sq_eq_abs c

end Domain

section Dirichlet

/-- **`‖w - g‖_{L̲²(U)} ≤ (C_P Λ)^{1/2} ‖∇g‖_{L^∞(U)}`** for the `A`-harmonic `w ∈ H¹(U)` with
`w - g ∈ H¹₀(U)`: the energy estimate and the `H¹₀` Poincaré inequality on the bounded `U`. -/
theorem scalarRms_sub_le_of_H01_of_cube (hd : 2 ≤ d) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {R : ℝ} (hR : 0 < R)
    (hUR : U ⊆ cube 0 R) : ∀ (Λ : ℝ) (A : Mat d), 0 ≤ Λ → A.transpose = A →
      HomogenizedMatrixBounds A Λ →
      ∀ (g : Vec d → ℝ) (S : ℝ), 0 ≤ S → MemLp (gradient g) 2 (volume.restrict U) →
      (∀ y ∈ U, euclideanNorm (gradient g y) ≤ S) →
      ∀ (w : Vec d → ℝ) (W : Vec d → Vec d), MemLp W 2 (volume.restrict U) →
      HasWeakDivergence U (fun x => A.mulVec (W x)) (fun _ => 0) →
      H01 U (fun x => w x - g x) (fun x => W x - gradient g x) →
      scalarRms volume U (fun x => w x - g x) ≤
        Real.sqrt ((@testPoincareConstant d ⟨by omega⟩) * R ^ 2 * Λ) * S := by
  have : NeZero d := ⟨by omega⟩
  have hCp : 0 ≤ testPoincareConstant d * R ^ 2 :=
    mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg _)
  intro Λ A hΛ hsym hA g S hS0 hG hS w W hW hdiv hv
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have h1 : ∫ x in U, (w x - g x) ^ 2 ≤
      testPoincareConstant d * R ^ 2 * ∫ x in U, euclideanSq (W x - gradient g x) :=
    setIntegral_sq_le_of_H01 0 hR hUR hv
  have h2 := integral_euclideanSq_le_of_H01 hsym hA hW hG hdiv hv
  have iG : Integrable (fun x => euclideanSq (gradient g x)) (volume.restrict U) :=
    integrable_dot_of_memLp hG hG
  have h3 : ∫ x in U, euclideanSq (gradient g x) ≤ S ^ 2 * volume.real U := by
    have := setIntegral_mono_on iG (integrable_const (S ^ 2)) hUo.measurableSet
      (fun x hx => by
        have e : euclideanSq (gradient g x) = euclideanNorm (gradient g x) ^ 2 :=
          (Real.sq_sqrt (euclideanSq_nonneg' _)).symm
        rw [e]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hS x hx) 2)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at this
    exact this
  have hvol : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  refine scalarRms_le_of_integral_sq_le hvol (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hCp hΛ)]
  have h4 := mul_le_mul_of_nonneg_left h2 hCp
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCp hΛ)
  nlinarith

/-- **`‖w - g‖_{L̲²(U)} ≤ (C_P Λ)^{1/2} ‖∇g‖_{L^∞(U)}`** for the `A`-harmonic `w ∈ H¹(U)` with
`w - g ∈ H¹₀(U)` (`scalarRms_sub_le_of_H01_of_cube` with a cube containing `U`). -/
theorem exists_scalarRms_sub_le_of_H01 (hd : 2 ≤ d) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (Λ : ℝ) (A : Mat d), 0 ≤ Λ → A.transpose = A →
      HomogenizedMatrixBounds A Λ →
      ∀ (g : Vec d → ℝ) (S : ℝ), 0 ≤ S → MemLp (gradient g) 2 (volume.restrict U) →
      (∀ y ∈ U, euclideanNorm (gradient g y) ≤ S) →
      ∀ (w : Vec d → ℝ) (W : Vec d → Vec d), MemLp W 2 (volume.restrict U) →
      HasWeakDivergence U (fun x => A.mulVec (W x)) (fun _ => 0) →
      H01 U (fun x => w x - g x) (fun x => W x - gradient g x) →
      scalarRms volume U (fun x => w x - g x) ≤ Real.sqrt (Cp * Λ) * S := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hUb
  exact ⟨_, mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg _),
    scalarRms_sub_le_of_H01_of_cube hd hUo hUb hU0 hR hUR⟩

/-- A set whose closure lies in the Euclidean ball `B_D` lies in the cube `□_{2D}`. -/
theorem subset_cube_of_closure_subset_ball {U : Set (Vec d)} {D : ℝ}
    (hD : ∀ x ∈ closure U, euclideanNorm x < D) : U ⊆ cube 0 (2 * D) := fun x hx i => by
  have h1 := hD x (subset_closure hx)
  have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  have h3 := norm_le_euclideanNorm x
  simp only [Pi.zero_apply, sub_zero]
  linarith

/-- **The Sobolev–Poincaré inequality at the exponent `2_* = 2d/(d+2)`** on a bounded Lipschitz
domain (`exists_sobolevPoincare_H1_of_isLipschitzDomain`). -/
theorem exists_sobolevPoincare_two_star (hd : 2 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 U u G →
      PDE.eLpMeanNormOn U (ENNReal.ofReal (PDE.sobolevConjugate d (2 * d / (d + 2))))
          (fun x => u x - PDE.integralAverage U u) ≤
        ENNReal.ofReal C * PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (G x)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine exists_sobolevPoincare_H1_of_isLipschitzDomain hd ?_ ?_ ?_ hU hUb
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- **`‖g - g(0)‖_{L̲²(U)} ≤ C ‖∇g‖_{L^∞(U)}`** on the bounded `C^{1,γ}` domain `U` with `0 ∈ ∂U`:
the Sobolev–Poincaré inequality on the Lipschitz domain `U` (exponent `2_* = 2d/(d+2)`, so that
`2_*^* = 2`) bounds `g - (g)_U`, and the chart of `U` at `0` bounds `(g)_U - g(0)` through the
average over `B_{ρ₀} ∩ U`. Uniform form: the constant `Csp + (4L + 3)ρ₀ + c₀ Csp` is chosen from
`(L, δ)` of the Lipschitz chart at `0`, `D` (`Ū ⊆ B_D`) and the Sobolev–Poincaré constant `Csp`
of `U`, before `U`. -/
theorem exists_scalarRms_sub_zero_le_uniform (hd : 2 ≤ d) {L δ D Csp : ℝ} (hL : 0 ≤ L)
    (hδ : 0 < δ) (hD : 0 < D) (hCsp : 0 < Csp) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U →
      (0 : Vec d) ∈ frontier U → LipschitzChartAt U L δ →
      (∀ x ∈ closure U, euclideanNorm x < D) →
      (∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 U u G →
        PDE.eLpMeanNormOn U (ENNReal.ofReal (PDE.sobolevConjugate d (2 * d / (d + 2))))
            (fun x => u x - PDE.integralAverage U u) ≤
          ENNReal.ofReal Csp * PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (G x))) →
      ∀ (g : Vec d → ℝ), ContDiff ℝ 1 g → ∀ S : ℝ, 0 ≤ S →
        (∀ y ∈ U, euclideanNorm (gradient g y) ≤ S) →
        scalarRms volume U (fun x => g x - g 0) ≤ CG * S := by
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 2 * d / (d + 2) := ⟨_, rfl⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hconj : PDE.sobolevConjugate d p = 2 := by
    rw [PDE.sobolevConjugate, hpdef]
    have h1 : (d : ℝ) + 2 ≠ 0 := by linarith
    have h2 : (d : ℝ) - 2 * d / (d + 2) = d ^ 2 / (d + 2) := by
      field_simp
      ring
    rw [h2]
    have h3 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = D + δ := ⟨_, rfl⟩
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ : ℝ, ρ = δ / (2 * L + 3) := ⟨_, rfl⟩
  have hρ₀0 : 0 < ρ₀ := by rw [hρ₀]; positivity
  have hρ₀δ : ρ₀ ≤ δ := by rw [hρ₀]; exact div_le_self hδ.le (by linarith)
  have hρ₀T : ρ₀ ≤ T := by rw [hT]; linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = Real.sqrt ((T / ρ₀) ^ d * (2 * (L + 2)) ^ d) := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; exact Real.sqrt_nonneg _
  refine ⟨Csp + (4 * L + 3) * ρ₀ + c₀ * Csp, by positivity, fun U hUo hUb h0 hLip hDU hSP => ?_⟩
  rw [← hpdef] at hSP
  obtain ⟨ν, hν, hcork, hpath⟩ := exists_chart_at_zero_of_lipschitzChartAt hUo h0 hL hδ hLip
  have hTU : ball (0 : Vec d) T ∩ U = U := ball_inter_eq_of_closure hDU (by rw [hT]; linarith)
  intro g hg S hS0 hS
  have hU0 : volume U ≠ 0 := fun h => volume_ball_inter_ne_zero hL hcork hδ le_rfl
    (measure_mono_null inter_subset_right h)
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hgH1 := h1_of_contDiff hUo hUb hg hS
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = PDE.integralAverage U g := ⟨_, rfl⟩
  -- the Sobolev–Poincaré inequality
  have hmem : MemLp (fun x => g x - a) 2 (volume.restrict U) := hgH1.1.sub (memLp_const a)
  have hsp := hSP g (gradient g) hgH1
  rw [← ha, hconj, show ENNReal.ofReal 2 = 2 by norm_num,
    eLpMeanNormOn_two_eq_ofReal_scalarRms hU0 hmem] at hsp
  have hgrad : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (gradient g x)) ≤
      ENNReal.ofReal S :=
    eLpMeanNormOn_le_ofReal_of_forall hUo hU0 hUt
      ((continuous_euclideanNorm_gradient hg).aestronglyMeasurable) fun x hx => by
        have h0 : 0 ≤ euclideanNorm (gradient g x) := Real.sqrt_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact hS x hx
  have hspS : scalarRms volume U (fun x => g x - a) ≤ Csp * S := by
    have h := hsp.trans (mul_le_mul' le_rfl hgrad)
    rw [← ENNReal.ofReal_mul hCsp.le] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  -- the chart at `0`
  have hS' : ∀ y ∈ closure (ball (0 : Vec d) T ∩ U), euclideanNorm (gradient g y) ≤ S :=
    fun y hy => euclideanNorm_gradient_le_of_mem_closure hg hS (by rwa [hTU] at hy)
  have hT0 : 0 < T := by rw [hT]; linarith
  have h0c : (0 : Vec d) ∈ closure (ball (0 : Vec d) T ∩ U) :=
    (isOpen_ball 0 T).inter_closure ⟨mem_ball_self 0 hT0, frontier_subset_closure h0⟩
  have hB0 : volume (ball (0 : Vec d) ρ₀ ∩ U) ≠ 0 := volume_ball_inter_ne_zero hL hcork hρ₀0 hρ₀δ
  have hBt : volume (ball (0 : Vec d) ρ₀ ∩ U) ≠ ⊤ := volume_ball_inter_ne_top _
  have hloc : scalarRms volume (ball (0 : Vec d) ρ₀ ∩ U) (fun x => g x - g 0) ≤
      (4 * L + 3) * ρ₀ * S := by
    refine scalarRms_le_of_forall_abs_le hBt (by positivity) fun x hx => ?_
    have hx' : euclideanNorm (x - 0) < ρ₀ := hx.1
    rw [sub_zero] at hx'
    have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
    have hxδ : (2 * L + 2) * euclideanNorm x < δ := by
      have h1 : (2 * L + 2) * euclideanNorm x ≤ (2 * L + 3) * euclideanNorm x := by nlinarith
      have h2 : (2 * L + 3) * euclideanNorm x < (2 * L + 3) * ρ₀ :=
        mul_lt_mul_of_pos_left hx' (by linarith)
      have h3 : (2 * L + 3) * ρ₀ = δ := by rw [hρ₀]; field_simp
      linarith
    have hxT : (2 * L + 2) * euclideanNorm x < T := by rw [hT]; linarith
    refine (abs_sub_zero_le hν hL hpath hg hS' h0c hx.2 hxδ hxT).trans ?_
    have := mul_le_mul_of_nonneg_left hx'.le (by linarith : (0 : ℝ) ≤ 4 * L + 3)
    nlinarith
  have hratio : scalarRms volume (ball (0 : Vec d) ρ₀ ∩ U) (fun x => g x - a) ≤
      c₀ * scalarRms volume U (fun x => g x - a) := by
    have h := scalarRms_ratio_le hL hcork hρ₀0 hρ₀δ le_rfl hρ₀T (f := fun x => g x - a)
      (by rw [hTU]; exact hmem)
    rw [hTU, ← hc₀] at h
    exact h
  have hmemB : ∀ c : ℝ, MemLp (fun x => g x - c) 2
      (volume.restrict (ball (0 : Vec d) ρ₀ ∩ U)) := fun c =>
    (hgH1.1.sub (memLp_const c)).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hconst : |a - g 0| ≤ (4 * L + 3) * ρ₀ * S + c₀ * (Csp * S) := by
    rw [← scalarRms_const' hB0 hBt]
    have h := scalarRms_sub_le (hmemB (g 0)) (hmemB a)
    have e : (fun x => (g x - g 0) - (g x - a)) = fun _ => a - g 0 := by
      funext x
      ring
    rw [e] at h
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left hspS hc₀0
    linarith
  have h := scalarRms_add_le hmem (memLp_const (a - g 0) : MemLp (fun _ => a - g 0) 2 _)
  have e : (fun x => (g x - a) + (a - g 0)) = fun x => g x - g 0 := by
    funext x
    ring
  rw [e, scalarRms_const' hU0 hUt] at h
  refine h.trans ?_
  nlinarith

/-- **`‖g - g(0)‖_{L̲²(U)} ≤ C ‖∇g‖_{L^∞(U)}`** on the bounded `C^{1,γ}` domain `U` with `0 ∈ ∂U`
(`exists_scalarRms_sub_zero_le_uniform` with the numbers of `U`). -/
theorem exists_scalarRms_sub_zero_le (hd : 2 ≤ d) {γ : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ (g : Vec d → ℝ), ContDiff ℝ 1 g → ∀ S : ℝ, 0 ≤ S →
      (∀ y ∈ U, euclideanNorm (gradient g y) ≤ S) →
      scalarRms volume U (fun x => g x - g 0) ≤ CG * S := by
  obtain ⟨L, -, -, δ, hL, -, -, hδ, -, hLip⟩ := exists_boundaryChartDataAt_zero hU h0
  obtain ⟨D, hD, hDU⟩ := exists_closure_subset_ball hUb
  obtain ⟨Csp, hCsp, hSP⟩ :=
    exists_sobolevPoincare_two_star hd (isLipschitzDomain_of_isCkAlphaDomain_one hU) hUb
  obtain ⟨CG, hCG, h⟩ := exists_scalarRms_sub_zero_le_uniform hd hL hδ hD hCsp
  exact ⟨CG, hCG, h U hU.1 hUb h0 hLip hDU hSP⟩

end Dirichlet

section Large

/-- `K (ε/r₂)^α ≤ ½` for `r₂ ≥ ε (2K)^{1/α}`. -/
theorem mul_rpow_le_half {K ε α r₂ : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hα : 0 < α)
    (hr₂ : ε * (2 * K) ^ (1 / α) ≤ r₂) : K * (ε / r₂) ^ α ≤ 1 / 2 := by
  have hk0 : 0 < (2 * K) ^ (1 / α) := Real.rpow_pos_of_pos (by linarith) _
  have hr₂0 : 0 < r₂ := lt_of_lt_of_le (mul_pos hε hk0) hr₂
  have h1 : ε / r₂ ≤ ((2 * K) ^ (1 / α))⁻¹ := by
    rw [div_le_iff₀ hr₂0, ← div_eq_inv_mul, le_div_iff₀ hk0]
    linarith
  have h2 : (ε / r₂) ^ α ≤ (((2 * K) ^ (1 / α))⁻¹) ^ α :=
    Real.rpow_le_rpow (div_nonneg hε.le hr₂0.le) h1 hα.le
  have h3 : (((2 * K) ^ (1 / α))⁻¹) ^ α = (2 * K)⁻¹ := by
    rw [Real.inv_rpow hk0.le, ← Real.rpow_mul (by linarith), one_div_mul_cancel hα.ne',
      Real.rpow_one]
  rw [h3] at h2
  have h4 : K * (2 * K)⁻¹ = 1 / 2 := by field_simp
  calc K * (ε / r₂) ^ α ≤ K * (2 * K)⁻¹ := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = 1 / 2 := h4

/-- **The large-scale bound** (the filled gap for `R → ∞`): with `U ⊆ B_D`, `r₂ ≤ R/2` and
`r₂ ≥ max(4D, ε(2K)^{1/α}, εX)`, the approximation `w_{r₂}` of (3.137) and (3.138) give
`‖u - g(0)‖_{L̲²(U)} ≤ r₂ S + 2 C_w S`. -/
theorem scalarRms_le_large {Λ α K ε X R r₂ S D Cp CG : ℝ} {U : Set (Vec d)} {A : Mat d}
    {g u : Vec d → ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hα0 : 0 < α) (hS0 : 0 ≤ S)
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hH01 : ZeroExtensionH01 U)
    (hg : ContDiff ℝ 1 g)
    (hD : 0 < D) (hDU : ∀ x ∈ closure U, euclideanNorm x < D) (hr₂D : 4 * D ≤ r₂)
    (hr₂K : ε * (2 * K) ^ (1 / α) ≤ r₂) (hr₂X : X * ε ≤ r₂) (hr₂R : r₂ ≤ R / 2)
    (hSU : ∀ y ∈ U, euclideanNorm (gradient g y) ≤ S)
    (hu : MemLp u 2 (volume.restrict U))
    (hDir : ∀ (w : Vec d → ℝ) (W : Vec d → Vec d), MemLp W 2 (volume.restrict U) →
      HasWeakDivergence U (fun x => A.mulVec (W x)) (fun _ => 0) →
      H01 U (fun x => w x - g x) (fun x => W x - gradient g x) →
      scalarRms volume U (fun x => w x - g x) ≤ Real.sqrt (Cp * Λ) * S)
    (hGb : scalarRms volume U (fun x => g x - g 0) ≤ CG * S)
    (hyp : ∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x) ≤
          K * (ε / r) ^ α * (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) + r * S)) :
    scalarRms volume U (fun x => u x - g 0) ≤ r₂ * S + 2 * ((Real.sqrt (Cp * Λ) + CG) * S) := by
  have hr₂0 : 0 < r₂ := by linarith
  have hBU : ∀ t, D ≤ t → ball (0 : Vec d) t ∩ U = U := fun t ht => ball_inter_eq_of_closure hDU ht
  obtain ⟨w, W, hw1, hw2, hw3, hw4⟩ := hyp r₂ hr₂X hr₂R
  have e1 := hBU (r₂ / 2) (by linarith)
  have e2 := hBU r₂ (by linarith)
  rw [e1] at hw1 hw2 hw4
  rw [e2] at hw4
  have hgU := h1_of_contDiff hUo hUb hg hSU
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hc0 : MemLp (fun _ : Vec d => g 0) 2 (volume.restrict U) := memLp_const (g 0)
  have hcl : closure U ⊆ ball (0 : Vec d) (r₂ / 2) := fun x hx => by
    show euclideanNorm (x - 0) < r₂ / 2
    rw [sub_zero]
    exact (hDU x hx).trans_le (by linarith)
  have h01 := hH01 _ _ _ (isOpen_ball 0 _) hcl (hw1.sub hgU) hw3
  have hwg := hDir w W hw1.2.1 hw2 h01
  have hw0 : scalarRms volume U (fun x => w x - g 0) ≤ (Real.sqrt (Cp * Λ) + CG) * S := by
    have h := scalarRms_add_le (msub hw1.1 hgU.1) (msub hgU.1 hc0)
    have e : (fun x => (w x - g x) + (g x - g 0)) = fun x => w x - g 0 := by
      funext x
      ring
    rw [e] at h
    linarith
  have hk := mul_rpow_le_half hK hε hα0 hr₂K
  have hM := scalarRms_add_le (msub hu hw1.1) (msub hw1.1 hc0)
  have e : (fun x => (u x - w x) + (w x - g 0)) = fun x => u x - g 0 := by
    funext x
    ring
  rw [e] at hM
  have hM0 := scalarRms_nonneg U (fun x => u x - g 0)
  have hr₂S : 0 ≤ r₂ * S := by positivity
  have h1 : K * (ε / r₂) ^ α *
      (scalarRms volume U (fun x => u x - g 0) + r₂ * S) ≤
      1 / 2 * (scalarRms volume U (fun x => u x - g 0) + r₂ * S) :=
    mul_le_mul_of_nonneg_right hk (by positivity)
  linarith

/-- The final arithmetic for `r ≥ R_s`. -/
theorem final_case_top {M r r₂ S Cw Rs C₁ a b : ℝ} (hS0 : 0 ≤ S) (hCw0 : 0 ≤ Cw)
    (hRs0 : 0 < Rs) (hC₁ : 0 ≤ C₁) (hr0 : 0 < r) (hrRs : Rs ≤ r) (hr₂r : r₂ ≤ r)
    (hM : M ≤ r₂ * S + 2 * (Cw * S)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / r * M ≤ (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * a +
      (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * S +
      (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * b := by
  have hq0 : 0 ≤ Cw / Rs := by positivity
  have h2 : 1 / r * M ≤ (1 + 2 * (Cw / Rs)) * S := by
    rw [one_div_mul_eq_div, div_le_iff₀ hr0]
    have h3 : r₂ * S ≤ r * S := mul_le_mul_of_nonneg_right hr₂r hS0
    have h4 : 2 * (Cw * S) ≤ r * (2 * (Cw / Rs)) * S := by
      have e : r * (2 * (Cw / Rs)) * S = 2 * (Cw * S) * (r / Rs) := by ring
      rw [e]
      have : 1 ≤ r / Rs := by rw [le_div_iff₀ hRs0]; linarith
      have : 0 ≤ 2 * (Cw * S) := by positivity
      nlinarith
    nlinarith
  have h5 : (1 + 2 * (Cw / Rs)) * S ≤ (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * S := by
    have : 0 ≤ C₁ * (2 + Cw / Rs) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hS0
  have : 0 ≤ C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs) := by positivity
  have : 0 ≤ (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * a := by positivity
  have : 0 ≤ (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * b := by positivity
  linarith

/-- The final arithmetic for `r < R_s` (the printed proof at `R' = 2R_s`). -/
theorem final_case_low {Y M r₂ S Cw Rs C₁ a b b' : ℝ}
    (h : Y ≤ C₁ * (1 / (2 * Rs) * M) + C₁ * S + C₁ * b') (hb' : b' ≤ b) (hS0 : 0 ≤ S)
    (hCw0 : 0 ≤ Cw) (hRs0 : 0 < Rs) (hC₁ : 0 ≤ C₁) (hr₂Rs : r₂ ≤ Rs)
    (hM : M ≤ r₂ * S + 2 * (Cw * S)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Y ≤ (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * a +
      (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * S +
      (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * b := by
  have hq0 : 0 ≤ Cw / Rs := by positivity
  have hCC₁ : C₁ ≤ C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs) := by nlinarith
  have h2 : 1 / (2 * Rs) * M ≤ (1 / 2 + Cw / Rs) * S := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have h3 : r₂ * S ≤ Rs * S := mul_le_mul_of_nonneg_right hr₂Rs hS0
    have e : (1 / 2 + Cw / Rs) * S * (2 * Rs) = Rs * S + 2 * (Cw * S) := by
      field_simp
    rw [e]
    linarith
  have h4 : C₁ * b' ≤ C₁ * b := mul_le_mul_of_nonneg_left hb' hC₁
  have h5 : C₁ * (1 / (2 * Rs) * M) ≤ C₁ * ((1 / 2 + Cw / Rs) * S) :=
    mul_le_mul_of_nonneg_left h2 hC₁
  have h6 : C₁ * ((1 / 2 + Cw / Rs) * S) + C₁ * S ≤
      (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * S := by
    have : 0 ≤ (1 + 2 * (Cw / Rs)) * S := by positivity
    have e : (C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs)) * S =
        C₁ * ((1 / 2 + Cw / Rs) * S) + C₁ * S + C₁ * (1 / 2) * S + (1 + 2 * (Cw / Rs)) * S := by
      ring
    have : 0 ≤ C₁ * (1 / 2) * S := by positivity
    linarith
  have h7 := mul_le_mul_of_nonneg_right hCC₁ ha
  have h8 := mul_le_mul_of_nonneg_right hCC₁ hb
  have : 0 ≤ C₁ * a := mul_nonneg hC₁ ha
  linarith

/-- The final arithmetic for `R ≤ 2R_s`: a larger constant. -/
theorem final_case_small {Y C₁ C a S b : ℝ} (h : Y ≤ C₁ * a + C₁ * S + C₁ * b) (hC : C₁ ≤ C)
    (ha : 0 ≤ a) (hS : 0 ≤ S) (hb : 0 ≤ b) : Y ≤ C * a + C * S + C * b := by
  have := mul_le_mul_of_nonneg_right hC ha
  have := mul_le_mul_of_nonneg_right hC hS
  have := mul_le_mul_of_nonneg_right hC hb
  linarith

/-- **Lemma 3.32 at every radius, in real numbers** (the `g`-seminorms bounded by `S` and `H`):
the printed proof (`lemma_3_32_real`) up to `R ≤ 2R_s`, `R_s = max(4D, (2K)^{1/α})`, and the
large-scale bound `scalarRms_le_large` above. Uniform form: `C` depends on `U` only through the
constant `C₂` of Lemma 3.29, the Lipschitz chart `(L, δ)` at `0`, `D` (`Ū ⊆ B_D`, also the cube
`□_{2D}` of the Poincaré constant) and the Sobolev–Poincaré constant `Csp`, given before `U`. -/
theorem lemma_3_32_real_all_uniform {Λ α K : ℝ} {γ : ℝ≥0} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα0 : 0 < α) (hK : 1 ≤ K) (hγ0 : 0 < γ) {C₂ L δ D Csp : ℝ} (hC₂ : 0 ≤ C₂)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hD : 0 < D) (hCsp : 0 < Csp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U →
      (0 : Vec d) ∈ frontier U → LipschitzChartAt U L δ →
      (∀ x ∈ closure U, euclideanNorm x < D) →
      (∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 U u G →
        PDE.eLpMeanNormOn U (ENNReal.ofReal (PDE.sobolevConjugate d (2 * d / (d + 2))))
            (fun x => u x - PDE.integralAverage U u) ≤
          ENNReal.ofReal Csp * PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (G x))) →
      ZeroExtensionH01 U →
    (∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ R : ℝ, 0 < R → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 R ∩ U) u G →
        HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
          ENNReal.ofReal (⨅ q : Vec d,
              scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
            ENNReal.ofReal (C₂ * θ ^ 2 * ⨅ q : Vec d,
              scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
            ENNReal.ofReal (C₂ * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
              (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
                ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g))) →
    ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ X ε R : ℝ, 1 ≤ X → 0 < ε → ε < 1 → 2 * ε * X ≤ R →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g → ∀ S H : ℝ, 0 ≤ S → 0 ≤ H →
    (∀ y ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g y) ≤ S) →
    holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) ≤ ENNReal.ofReal H →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ U)) →
    (∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x) ≤
          K * (ε / r) ^ α * (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) + r * S)) →
    ∀ r : ℝ, ε * X ≤ r → r ≤ R →
      1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) ≤
        C * (1 / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) + C * S +
          C * (R ^ (γ : ℝ) * H) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k', hk'⟩ : ∃ c : ℝ, c = (2 * K) ^ (1 / α) := ⟨_, rfl⟩
  have hk'0 : 0 < k' := by rw [hk']; exact Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨Rs, hRs⟩ : ∃ c : ℝ, c = max (4 * D) k' := ⟨_, rfl⟩
  have hRs4 : 4 * D ≤ Rs := by rw [hRs]; exact le_max_left _ _
  have hRsk : k' ≤ Rs := by rw [hRs]; exact le_max_right _ _
  have hRs0 : 0 < Rs := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := lemma_3_32_real_uniform (d := d) (Λ := Λ) hα0 hK hγ0 hC₂ hδ hL (2 * Rs)
  obtain ⟨CG, hCG, hGb⟩ := exists_scalarRms_sub_zero_le_uniform hd hL hδ hD hCsp
  obtain ⟨Cp, hCpdef⟩ : ∃ c : ℝ, c = testPoincareConstant d * (2 * D) ^ 2 := ⟨_, rfl⟩
  have hCp : 0 ≤ Cp := hCpdef ▸ mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg _)
  obtain ⟨Cw, hCw⟩ : ∃ c : ℝ, c = Real.sqrt (Cp * Λ) + CG := ⟨_, rfl⟩
  have hCw0 : 0 ≤ Cw := by rw [hCw]; positivity
  have hq0 : 0 ≤ Cw / Rs := by positivity
  refine ⟨C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs), by positivity,
    fun U hUo hUb h0 hLip hDU hSP hH01 h29 => ?_⟩
  obtain ⟨ν, hν, hcork, hpath⟩ := exists_chart_at_zero_of_lipschitzChartAt hUo h0 hL hδ hLip
  have hU0 : volume U ≠ 0 := fun h => volume_ball_inter_ne_zero hL hcork hδ le_rfl
    (measure_mono_null inter_subset_right h)
  have hDir := scalarRms_sub_le_of_H01_of_cube hd hUo hUb hU0 (by positivity : (0 : ℝ) < 2 * D)
    (subset_cube_of_closure_subset_ball hDU)
  rw [← hCpdef] at hDir
  have h1 := h1 U hUo h0 h29 ⟨ν, hν, hcork, hpath⟩
  have hGb := hGb U hUo hUb h0 hLip hDU hSP
  intro A hsym hA X ε R hX hε hε1 hR2 g hg S H hS0 hH0 hS hH u hu hyp r hr1 hr2
  have hR : 0 < R := by nlinarith
  have hγr0 : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ0
  have hRγ : 0 ≤ R ^ (γ : ℝ) := Real.rpow_nonneg hR.le _
  have hNR := scalarRms_nonneg (ball (0 : Vec d) R ∩ U) (fun x => u x - g 0)
  have hNR' : 0 ≤ 1 / R * scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g 0) := by
    positivity
  have hRH : 0 ≤ R ^ (γ : ℝ) * H := mul_nonneg hRγ hH0
  have hCC₁ : C₁ ≤ C₁ * (2 + Cw / Rs) + 1 + 2 * (Cw / Rs) := by nlinarith
  rcases le_or_gt R (2 * Rs) with hRs2 | hRs2
  · exact final_case_small (h1 A hsym hA X ε R hX hε hR2 hRs2 g hg S H hS0 hH0 hS hH u hu hyp r
      hr1 hr2) hCC₁ hNR' hS0 hRH
  -- large `R`
  have hBU : ∀ t, D ≤ t → ball (0 : Vec d) t ∩ U = U := fun t ht => ball_inter_eq_of_closure hDU ht
  have hSU : ∀ y ∈ U, euclideanNorm (gradient g y) ≤ S := fun y hy =>
    hS y (by rw [hBU R (by linarith)]; exact hy)
  have huU : MemLp u 2 (volume.restrict U) := by rw [← hBU R (by linarith)]; exact hu
  obtain ⟨r₂, hr₂⟩ : ∃ c : ℝ, c = max (4 * D) (ε * max X k') := ⟨_, rfl⟩
  have hr₂D : 4 * D ≤ r₂ := by rw [hr₂]; exact le_max_left _ _
  have hr₂e : ε * max X k' ≤ r₂ := by rw [hr₂]; exact le_max_right _ _
  have hr₂K : ε * (2 * K) ^ (1 / α) ≤ r₂ := by
    rw [← hk']
    exact (mul_le_mul_of_nonneg_left (le_max_right X k') hε.le).trans hr₂e
  have hr₂X : X * ε ≤ r₂ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left X k') hε.le).trans hr₂e
  have hεk : ε * k' ≤ Rs := (mul_le_of_le_one_left hk'0.le hε1.le).trans hRsk
  have hr₂le : ∀ t, Rs ≤ t → ε * X ≤ t → r₂ ≤ t := fun t ht1 ht2 => by
    rw [hr₂]
    refine max_le (by linarith) ?_
    rcases le_total X k' with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      exact ht2
  have hr₂R : r₂ ≤ R / 2 := hr₂le _ (by linarith) (by linarith)
  have hM := scalarRms_le_large hK hε hα0 hS0 hUo hUb hH01 hg hD hDU hr₂D hr₂K hr₂X hr₂R
    hSU huU (hDir Λ A (by linarith) hsym hA g S hS0 (h1_of_contDiff hUo hUb hg hSU).2.1 hSU)
    (hGb g hg S hS0 hSU) hyp
  rw [← hCw] at hM
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = scalarRms volume U (fun x => u x - g 0) := ⟨_, rfl⟩
  rw [← hMdef] at hM
  have hM0 : 0 ≤ M := by rw [hMdef]; exact scalarRms_nonneg _ _
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos hε (by linarith)) hr1
  rcases le_or_gt Rs r with hrRs | hrRs
  · -- `r ≥ R_s`: `B_r ∩ U = U`
    rw [hBU r (by linarith), ← hMdef]
    exact final_case_top hS0 hCw0 hRs0 hC₁ hr0 hrRs (hr₂le r hrRs hr1) hM hNR' hRH
  · -- `r < R_s`: the printed proof at `R' = 2R_s`
    have hsub : ball (0 : Vec d) (2 * Rs) ∩ U ⊆ ball 0 R ∩ U :=
      inter_subset_inter_left _ (ball_zero_subset_ball_zero (by linarith))
    have h := h1 A hsym hA X ε (2 * Rs) hX hε (by linarith) le_rfl g hg S H hS0 hH0
      (fun y hy => hS y (hsub hy)) ((holderSeminorm_mono hsub _).trans hH) u
      (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
      (fun r' h1' h2' => hyp r' h1' (by linarith)) r hr1 (by linarith)
    rw [hBU (2 * Rs) (by linarith), ← hMdef] at h
    have hr₂Rs : r₂ ≤ Rs := by
      rw [hr₂]
      refine max_le hRs4 ?_
      rcases le_total X k' with h' | h'
      · rw [max_eq_right h']
        exact hεk
      · rw [max_eq_left h']
        linarith
    have h3 : (2 * Rs) ^ (γ : ℝ) ≤ R ^ (γ : ℝ) :=
      Real.rpow_le_rpow (by positivity) hRs2.le hγr0.le
    exact final_case_low h (mul_le_mul_of_nonneg_right h3 hH0) hS0 hCw0 hRs0 hC₁ hr₂Rs hM hNR' hRH

/-- **Lemma 3.32 at every radius, in real numbers** (`lemma_3_32_real_all_uniform` with Lemma 3.29
and the numbers of `U`). -/
theorem lemma_3_32_real_all (h329 : lemma_3_29_statement) {Λ α K : ℝ} {γ : ℝ≥0}
    {U : Set (Vec d)} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hα0 : 0 < α) (hK : 1 ≤ K)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U)
    (h0 : (0 : Vec d) ∈ frontier U) (hH01 : ZeroExtensionH01 U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ X ε R : ℝ, 1 ≤ X → 0 < ε → ε < 1 → 2 * ε * X ≤ R →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g → ∀ S H : ℝ, 0 ≤ S → 0 ≤ H →
    (∀ y ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g y) ≤ S) →
    holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) ≤ ENNReal.ofReal H →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ U)) →
    (∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x) ≤
          K * (ε / r) ^ α * (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) + r * S)) →
    ∀ r : ℝ, ε * X ≤ r → r ≤ R →
      1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) ≤
        C * (1 / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) + C * S +
          C * (R ^ (γ : ℝ) * H) := by
  obtain ⟨C₂, hC₂, h29⟩ := h329 d Λ γ U hd hΛ hγ0 hγ1 hU hUb h0
  obtain ⟨L, -, -, δ, hL, -, -, hδ, -, hLip⟩ := exists_boundaryChartDataAt_zero hU h0
  obtain ⟨D, hD, hDU⟩ := exists_closure_subset_ball hUb
  obtain ⟨Csp, hCsp, hSP⟩ :=
    exists_sobolevPoincare_two_star hd (isLipschitzDomain_of_isCkAlphaDomain_one hU) hUb
  obtain ⟨C, hC, h⟩ := lemma_3_32_real_all_uniform hd hΛ hα0 hK hγ0 hC₂ hL hδ hD hCsp
  exact ⟨C, hC, h U hU.1 hUb h0 hLip hDU hSP hH01 h29⟩

/-- **Lemma 3.32** ((3.137)-(3.139)), for every radius `R ≥ 2εX`, from Lemma 3.29 and the library
fact `ZeroExtensionH01`.

Filled gap: the print's last step "From this (3.114) follows easily" (p. 114) covers the radii
`R` up to a scale of `U`; for larger `R` the approximation `w_{r₂}` at a radius
`r₂ ≥ max(4D, ε(2K)^{1/α})`, `U ⊆ B_D`, is the solution of the Dirichlet problem in `U` with data
`g`, and (3.138) at `r₂` absorbs.

Departure from the printed proof (erratum E-3.29-gnorm): the seminorms of `∇g` in
(3.139) are taken on `B_R ∩ U`, as in (3.114), not on `∂B_R ∩ U`.

Departure from the printed proof (erratum E3-32-ball): `w_r` is asked on
`B_{r/2} ∩ U`. -/
theorem lemma_3_32_of (h329 : lemma_3_29_statement)
    (hH01 : ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
      ZeroExtensionH01 U) :
    lemma_3_32_statement := by
  intro d Λ α K γ U hd hΛ hα0 _ hK hγ0 hγ1 hU hUb h0
  obtain ⟨C, hC, hmain⟩ := lemma_3_32_real_all h329 hd hΛ hα0 hK hγ0 hγ1 hU hUb h0
    (hH01 d U (isLipschitzDomain_of_isCkAlphaDomain_one hU) hUb)
  refine ⟨C + 1, by linarith, ?_⟩
  intro A hsym hA X ε R hX hε hε1 hR2 g hg u hu hyp r hr1 hr2
  have hR : 0 < R := by nlinarith
  exact ennreal_of_real hC hK hε hX hR hg
    (fun S H hS0 hH0 hSb hHb hyp' => hmain A hsym hA X ε R hX hε hε1 hR2 g hg S H hS0 hH0 hSb
      hHb u hu hyp') hyp r hr1 hr2

end Large

end Lemma332

end QSH
