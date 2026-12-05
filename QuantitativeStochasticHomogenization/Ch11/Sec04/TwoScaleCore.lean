import QuantitativeStochasticHomogenization.Ch11.Sec04.TwoScaleReduction
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchNegativeNorm
import QuantitativeStochasticHomogenization.Ch11.Sec04.CutoffSum
import QuantitativeStochasticHomogenization.Ch11.Sec04.DirichletPoincare
import QuantitativeStochasticHomogenization.Ch11.Sec04.FluxAlgebra
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchPairing
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchOverlap
import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceEquation
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing

/-!
# The deterministic core of the two-scale estimate

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Theorem 11.10, Steps 4–8 at a fixed scale.

Let `u^ε` solve the equation of `L` in `U`, let `u` solve the homogenized equation, and let
`(vₙ, Gₙ)` be minimizers on bounded convex patches `Qₙ` with slopes `pₙ`. With smooth cutoffs
`θₙ` supported in `Qₙ ∩ U`, of overlap at most `N`, and `w = u + Σₙ θₙ (vₙ - pₙ · x)`, the
`Ĥ⁻¹(U)` norms of `∇u^ε - ∇u` and of `D_pL(∇u^ε, ·) - D L̄(∇u)` are bounded by the five error
terms of the book: the correctors `vₙ - pₙ · x`, the Hölder term `Σₙ θₙ |∇u - pₙ|²`, the overlap
term `Σₙ Σₘ θₙ θₘ |Gₘ - Gₙ|²`, the patch flux negative norms, and the boundary layer `1 - Σₙ θₙ`.

* `exists_twoScale_core_le`: the resulting bound, with a constant depending only on `d`, `Λ`
  and the overlap `N`.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary inequalities -/

/-- Weighted Cauchy–Schwarz: `(Σₙ θₙ aₙ)² ≤ Σₙ θₙ aₙ²` for weights `θₙ ≥ 0` of sum at most `1`. -/
private theorem sq_sum_mul_le_sum_mul_sq {ι : Type*} (S : Finset ι) {θ a : ι → ℝ}
    (h0 : ∀ n ∈ S, 0 ≤ θ n) (h1 : ∑ n ∈ S, θ n ≤ 1) :
    (∑ n ∈ S, θ n * a n) ^ 2 ≤ ∑ n ∈ S, θ n * a n ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => Real.sqrt (θ n))
    (fun n => Real.sqrt (θ n) * a n)
  have e1 : ∑ n ∈ S, Real.sqrt (θ n) * (Real.sqrt (θ n) * a n) = ∑ n ∈ S, θ n * a n :=
    Finset.sum_congr rfl fun n hn => by rw [← mul_assoc, Real.mul_self_sqrt (h0 n hn)]
  have e2 : ∑ n ∈ S, Real.sqrt (θ n) ^ 2 = ∑ n ∈ S, θ n :=
    Finset.sum_congr rfl fun n hn => Real.sq_sqrt (h0 n hn)
  have e3 : ∑ n ∈ S, (Real.sqrt (θ n) * a n) ^ 2 = ∑ n ∈ S, θ n * a n ^ 2 :=
    Finset.sum_congr rfl fun n hn => by rw [mul_pow, Real.sq_sqrt (h0 n hn)]
  rw [e1, e2, e3] at h
  have hnn : 0 ≤ ∑ n ∈ S, θ n * a n ^ 2 :=
    Finset.sum_nonneg fun n hn => mul_nonneg (h0 n hn) (sq_nonneg _)
  calc _ ≤ _ := h
    _ ≤ 1 * ∑ n ∈ S, θ n * a n ^ 2 := mul_le_mul_of_nonneg_right h1 hnn
    _ = _ := one_mul _

/-- The square of the Euclidean norm is the Euclidean square. -/
private theorem euclideanNorm_sq_eq_euclideanSq (v : Vec d) :
    euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg v)

/-- The Euclidean norm of `0` is `0`. -/
private theorem euclideanNorm_zero_eq : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

/-- The Euclidean norm of a finite sum is at most the sum of the norms. -/
private theorem euclideanNorm_finsetSum_le_sum {ι : Type*} (S : Finset ι) (w : ι → Vec d) :
    euclideanNorm (∑ n ∈ S, w n) ≤ ∑ n ∈ S, euclideanNorm (w n) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [euclideanNorm_zero_eq]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (euclideanNorm_add_le _ _).trans (add_le_add_right ih _)

/-- The Euclidean norm is homogeneous for nonnegative scalars. -/
private theorem euclideanNorm_smul_of_nonneg' {c : ℝ} (hc : 0 ≤ c) (v : Vec d) :
    euclideanNorm (c • v) = c * euclideanNorm v := by
  rw [euclideanNorm_smul_abs, abs_of_nonneg hc]

/-- The Euclidean norm of a difference is at most the sum of the norms. -/
private theorem euclideanNorm_sub_le_sum_norms (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  have h := euclideanNorm_add_le x ((-1 : ℝ) • y)
  rw [euclideanNorm_smul_abs, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

/-- The Euclidean square is homogeneous of degree two. -/
private theorem euclideanSq_smul' (c : ℝ) (v : Vec d) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A function with partial derivatives bounded by `B` has `|∇θ|² ≤ d B²`. -/
private theorem euclideanSq_gradient_le {θ : Vec d → ℝ} {B : ℝ}
    (h : ∀ i x, |coordinateDerivative i θ x| ≤ B) (x : Vec d) :
    euclideanSq (gradient θ x) ≤ d * B ^ 2 := by
  have : ∀ i : Fin d, gradient θ x i * gradient θ x i ≤ B ^ 2 := fun i => by
    have := h i x
    have h2 := abs_le.mp this
    change coordinateDerivative i θ x * coordinateDerivative i θ x ≤ B ^ 2
    nlinarith [h2.1, h2.2]
  calc euclideanSq (gradient θ x) = ∑ i, gradient θ x i * gradient θ x i := rfl
    _ ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ => this i
    _ = d * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The gradient of a nonnegative smooth function vanishes where the function does. -/
private theorem gradient_eq_zero_of_eq_zero {θ : Vec d → ℝ} (h0 : ∀ y, 0 ≤ θ y) {x : Vec d}
    (hx : θ x = 0) : gradient θ x = 0 := by
  have hmin : IsLocalMin θ x := Filter.Eventually.of_forall fun y => by rw [hx]; exact h0 y
  funext i
  simp [gradient, coordinateDerivative, hmin.fderiv_eq_zero]

/-- The Euclidean norm is continuous. -/
private theorem continuous_euclideanNorm_aux : Continuous (euclideanNorm : Vec d → ℝ) := by
  have h : Continuous (euclideanSq : Vec d → ℝ) := by
    unfold euclideanSq dot
    exact continuous_finsetSum _ fun i _ => by fun_prop
  exact Real.continuous_sqrt.comp h

/-- A Lagrangian forces `0 ≤ Λ` when the dimension is positive. -/
private theorem nonneg_of_lagrangian {Λ K : ℝ} (L : Lagrangian d Λ K) (hd : 0 < d) : 0 ≤ Λ := by
  have h1 := L.quarter_le_midpoint (unitVector ⟨0, hd⟩) 0 0
  have h2 := L.midpoint_le (unitVector ⟨0, hd⟩) 0 0
  have e : euclideanSq (unitVector (⟨0, hd⟩ : Fin d) - 0) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [e] at h1 h2
  linarith

/-- If at most `N` vectors are nonzero, the square of the sum is at most `N` times the sum of
squares. -/
private theorem euclideanSq_finsetSum_le_of_card {ι : Type*} (S : Finset ι) (f : ι → Vec d)
    {N : ℕ} (hN : (S.filter (fun n => f n ≠ 0)).card ≤ N) :
    euclideanSq (∑ n ∈ S, f n) ≤ N * ∑ n ∈ S, euclideanSq (f n) := by
  classical
  rw [← Finset.sum_filter_ne_zero (s := S) (f := f)]
  refine (euclideanSq_sum_le _ _).trans ?_
  have hsub : ∑ n ∈ S.filter (fun n => f n ≠ 0), euclideanSq (f n) ≤ ∑ n ∈ S, euclideanSq (f n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => euclideanSq_nonneg _)
  have hnn : 0 ≤ ∑ n ∈ S.filter (fun n => f n ≠ 0), euclideanSq (f n) :=
    Finset.sum_nonneg fun n _ => euclideanSq_nonneg _
  calc ((S.filter (fun n => f n ≠ 0)).card : ℝ) * ∑ n ∈ S.filter (fun n => f n ≠ 0),
        euclideanSq (f n)
      ≤ N * ∑ n ∈ S.filter (fun n => f n ≠ 0), euclideanSq (f n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hnn
    _ ≤ N * ∑ n ∈ S, euclideanSq (f n) := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg N)

/-- If at most `N` reals are nonzero, the square of the sum is at most `N` times the sum of
squares. -/
private theorem sq_finsetSum_le_of_card {ι : Type*} (S : Finset ι) (f : ι → ℝ) {N : ℕ}
    (hN : (S.filter (fun n => f n ≠ 0)).card ≤ N) :
    (∑ n ∈ S, f n) ^ 2 ≤ N * ∑ n ∈ S, f n ^ 2 := by
  classical
  rw [← Finset.sum_filter_ne_zero (s := S) (f := f)]
  refine (sq_sum_le_card_mul_sum_sq (s := S.filter (fun n => f n ≠ 0)) (f := f)).trans ?_
  have hsub : ∑ n ∈ S.filter (fun n => f n ≠ 0), f n ^ 2 ≤ ∑ n ∈ S, f n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => sq_nonneg _)
  have hnn : 0 ≤ ∑ n ∈ S.filter (fun n => f n ≠ 0), f n ^ 2 :=
    Finset.sum_nonneg fun n _ => sq_nonneg _
  calc ((S.filter (fun n => f n ≠ 0)).card : ℝ) * ∑ n ∈ S.filter (fun n => f n ≠ 0), f n ^ 2
      ≤ N * ∑ n ∈ S.filter (fun n => f n ≠ 0), f n ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hnn
    _ ≤ N * ∑ n ∈ S, f n ^ 2 := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg N)

/-! ## Square-integrability helpers -/

/-- If `F` is in `L²`, so is its Euclidean norm. -/
private theorem memLp_euclideanNorm_aux {μ : Measure (Vec d)} {F : Vec d → Vec d}
    (hF : MemLp F 2 μ) : MemLp (fun x => euclideanNorm (F x)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => euclideanNorm (F x)) μ :=
    continuous_euclideanNorm_aux.comp_aestronglyMeasurable hF.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  simpa only [euclideanNorm_sq_eq_euclideanSq] using integrable_euclideanSq_of_memLp hF

/-- A measurable field with `|F| ≤ a + b |g|` for `g` in `L²` is in `L²`. -/
private theorem memLp_of_euclideanNorm_le {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    {F G : Vec d → Vec d} {a b : ℝ} (hF : AEStronglyMeasurable F μ) (hG : MemLp G 2 μ)
    (h : ∀ x, euclideanNorm (F x) ≤ a + b * euclideanNorm (G x)) : MemLp F 2 μ := by
  have hg : MemLp (fun x => a + b * euclideanNorm (G x)) 2 μ :=
    (memLp_const a).add ((memLp_euclideanNorm_aux hG).const_mul b)
  refine hg.mono' hF (Filter.Eventually.of_forall fun x => ?_)
  have hn : 0 ≤ a + b * euclideanNorm (G x) := (Real.sqrt_nonneg _).trans (h x)
  rw [pi_norm_le_iff_of_nonneg hn]
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_euclideanNorm' _ i).trans (h x)

/-- Multiplying an `L²` field by a continuous function bounded by `1` preserves `L²`. -/
private theorem memLp_smul_of_abs_le_one {μ : Measure (Vec d)} {θ : Vec d → ℝ}
    {F : Vec d → Vec d} (hθ : Continuous θ) (hb : ∀ x, |θ x| ≤ 1) (hF : MemLp F 2 μ) :
    MemLp (fun x => θ x • F x) 2 μ := by
  refine hF.norm.mono' (hθ.aestronglyMeasurable.smul hF.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

/-- A function vanishing outside a measurable set `Q` is in `L²` of the whole space if it is on
`Q`. -/
private theorem memLp_of_forall_notMem_eq_zero {E : Type*} [NormedAddCommGroup E]
    {Q : Set (Vec d)} (hQ : MeasurableSet Q) {f : Vec d → E}
    (h : MemLp f 2 (volume.restrict Q)) (h0 : ∀ x, x ∉ Q → f x = 0) : MemLp f 2 volume := by
  have e : f = Q.indicator f := by
    funext x
    by_cases hx : x ∈ Q
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, h0 x hx]
  rw [e]
  exact (memLp_indicator_iff_restrict hQ).2 h

/-- A function vanishing outside a measurable set `Q` is integrable if it is on `Q`. -/
private theorem integrable_of_forall_notMem_eq_zero {Q : Set (Vec d)} {f : Vec d → ℝ}
    (hf : IntegrableOn f Q) (h0 : ∀ x, x ∉ Q → f x = 0) : Integrable f volume :=
  (integrableOn_iff_integrable_of_support_subset (fun x hx => by
    by_contra hxQ
    exact hx (h0 x hxQ))).1 hf

/-! ## The normalized `L²` norms -/

/-- The normalized `L²` norm of a field in terms of the unnormalized one. -/
private theorem vectorRms_eq_inv_sqrt_mul (U : Set (Vec d)) (F : Vec d → Vec d) :
    vectorRms volume U F =
      (Real.sqrt (volume U).toReal)⁻¹ * Real.sqrt (∫ x in U, euclideanSq (F x)) := by
  rw [vectorRms, setAverage_eq, smul_eq_mul, measureReal_def,
    Real.sqrt_mul (inv_nonneg.2 ENNReal.toReal_nonneg), Real.sqrt_inv]

/-- The normalized `L²` norm of a function in terms of the unnormalized one. -/
private theorem scalarRms_eq_inv_sqrt_mul (U : Set (Vec d)) (f : Vec d → ℝ) :
    scalarRms volume U f =
      (Real.sqrt (volume U).toReal)⁻¹ * Real.sqrt (∫ x in U, f x ^ 2) := by
  rw [scalarRms, setAverage_eq, smul_eq_mul, measureReal_def,
    Real.sqrt_mul (inv_nonneg.2 ENNReal.toReal_nonneg), Real.sqrt_inv]

/-- **Cauchy–Schwarz for vector fields**: `|∫_U X · Y| ≤ ‖X‖_{L²(U)} ‖Y‖_{L²(U)}`. -/
private theorem abs_setIntegral_dot_le_sqrt_mul_sqrt {U : Set (Vec d)} {X Y : Vec d → Vec d}
    (hX : MemLp X 2 (volume.restrict U)) (hY : MemLp Y 2 (volume.restrict U)) :
    |∫ x in U, dot (X x) (Y x)| ≤
      Real.sqrt (∫ x in U, euclideanSq (X x)) * Real.sqrt (∫ x in U, euclideanSq (Y x)) := by
  have iX := integrable_euclideanSq_of_memLp hX
  have iY := integrable_euclideanSq_of_memLp hY
  have iXY := integrable_dot_of_memLp_two hX hY
  have hA : 0 ≤ ∫ x in U, euclideanSq (X x) := integral_nonneg fun x => euclideanSq_nonneg _
  have key : ∀ s : ℝ, 0 ≤ (∫ x in U, euclideanSq (X x)) * (s * s) +
      (-2 * ∫ x in U, dot (X x) (Y x)) * s + ∫ x in U, euclideanSq (Y x) := by
    intro s
    have pt : ∀ x, euclideanSq (s • X x - Y x) =
        (s ^ 2 * euclideanSq (X x) - 2 * s * dot (X x) (Y x)) + euclideanSq (Y x) := by
      intro x
      simp only [euclideanSq, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h0 : 0 ≤ ∫ x in U, euclideanSq (s • X x - Y x) :=
      integral_nonneg fun x => euclideanSq_nonneg _
    simp only [pt] at h0
    have i1 : Integrable (fun x => s ^ 2 * euclideanSq (X x)) (volume.restrict U) :=
      iX.const_mul _
    have i2 : Integrable (fun x => 2 * s * dot (X x) (Y x)) (volume.restrict U) :=
      iXY.const_mul _
    have i12 : Integrable (fun x => s ^ 2 * euclideanSq (X x) - 2 * s * dot (X x) (Y x))
        (volume.restrict U) := i1.sub i2
    rw [integral_add i12 iY, integral_sub i1 i2, integral_const_mul,
      integral_const_mul] at h0
    nlinarith [h0]
  have hd := discrim_le_zero key
  unfold discrim at hd
  rw [← Real.sqrt_mul hA]
  refine Real.abs_le_sqrt ?_
  nlinarith [hd]

/-! ## The pointwise flux estimate -/

/-- Pointwise bound for the flux of the two-scale expansion (Steps 5–6 of the book). -/
private theorem euclideanNorm_flux_sub_le_core {Λ K : ℝ} (L : Lagrangian d Λ K) (hΛ : 0 ≤ Λ)
    (hK : 0 ≤ K) {ι : Type*} (S : Finset ι) {θ : ι → ℝ} (hθ0 : ∀ n ∈ S, 0 ≤ θ n)
    (hθ1 : ∑ n ∈ S, θ n ≤ 1) (G p : ι → Vec d) (g ψ F F₀ : Vec d) (x : Vec d)
    (hL0 : euclideanNorm (L.flux 0 x) ≤ K) (hF : euclideanNorm (F - F₀) ≤ Λ ^ 2 * euclideanNorm g) :
    euclideanNorm (L.flux (g + ∑ n ∈ S, θ n • (G n - p n) + ψ) x -
        (∑ n ∈ S, θ n • L.flux (G n) x + (1 - ∑ n ∈ S, θ n) • F)) ≤
      2 * (1 + Λ) ^ 2 * (∑ n ∈ S, θ n * ∑ m ∈ S, θ m * euclideanNorm (G m - G n) +
        ∑ n ∈ S, θ n * euclideanNorm (g - p n) + euclideanNorm ψ +
        (1 - ∑ n ∈ S, θ n) * (K + euclideanNorm F₀ + euclideanNorm g +
          ∑ n ∈ S, θ n * (euclideanNorm (G n) + euclideanNorm (p n)))) := by
  classical
  obtain ⟨η, hη⟩ : ∃ η, η = ∑ n ∈ S, θ n := ⟨_, rfl⟩
  rw [← hη] at hθ1 ⊢
  obtain ⟨e, he⟩ : ∃ e : Vec d, e = (1 - η) • g + ∑ n ∈ S, θ n • (g - p n) + ψ := ⟨_, rfl⟩
  have hq : g + ∑ n ∈ S, θ n • (G n - p n) + ψ = ∑ n ∈ S, θ n • G n + e := by
    have h1 : ∑ n ∈ S, θ n • (g - p n) = η • g - ∑ n ∈ S, θ n • p n := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [hη, Finset.sum_smul]
    have h2 : ∑ n ∈ S, θ n • (G n - p n) = ∑ n ∈ S, θ n • G n - ∑ n ∈ S, θ n • p n := by
      simp only [smul_sub, Finset.sum_sub_distrib]
    rw [he, h1, sub_smul, one_smul]
    simp only [h2]
    abel
  have hFA := Lagrangian.euclideanNorm_flux_sub_finsetSum_le L S hθ0 (hη ▸ hθ1) G e F x
  rw [← hη] at hFA
  rw [hq]
  refine hFA.trans ?_
  -- abbreviations
  obtain ⟨Y1, hY1⟩ : ∃ Y1, Y1 = ∑ n ∈ S, θ n * ∑ m ∈ S, θ m * euclideanNorm (G m - G n) :=
    ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ∑ n ∈ S, θ n * euclideanNorm (G n) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = ∑ n ∈ S, θ n * euclideanNorm (p n) := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ Y2, Y2 = ∑ n ∈ S, θ n * euclideanNorm (g - p n) := ⟨_, rfl⟩
  have hY1n : 0 ≤ Y1 := hY1 ▸ Finset.sum_nonneg fun n hn => mul_nonneg (hθ0 n hn)
    (Finset.sum_nonneg fun m hm => mul_nonneg (hθ0 m hm) (Real.sqrt_nonneg _))
  have hs1n : 0 ≤ s1 := hs1 ▸ Finset.sum_nonneg fun n hn => mul_nonneg (hθ0 n hn)
    (Real.sqrt_nonneg _)
  have hs2n : 0 ≤ s2 := hs2 ▸ Finset.sum_nonneg fun n hn => mul_nonneg (hθ0 n hn)
    (Real.sqrt_nonneg _)
  have hY2n : 0 ≤ Y2 := hY2 ▸ Finset.sum_nonneg fun n hn => mul_nonneg (hθ0 n hn)
    (Real.sqrt_nonneg _)
  have hη0 : 0 ≤ η := hη ▸ Finset.sum_nonneg hθ0
  have hZ0 : 0 ≤ 1 - η := sub_nonneg.2 hθ1
  have hZ1 : 1 - η ≤ 1 := by linarith
  have hgn : 0 ≤ euclideanNorm g := Real.sqrt_nonneg _
  have hF0n : 0 ≤ euclideanNorm F₀ := Real.sqrt_nonneg _
  have hψn : 0 ≤ euclideanNorm ψ := Real.sqrt_nonneg _
  have hEn : 0 ≤ euclideanNorm e := Real.sqrt_nonneg _
  -- the sums over the patches
  have hsplit : ∑ n ∈ S, θ n * (∑ m ∈ S, θ m * euclideanNorm (G m - G n) +
      (1 - η) * euclideanNorm (G n) + euclideanNorm e) =
      Y1 + (1 - η) * s1 + η * euclideanNorm e := by
    have : ∀ n ∈ S, θ n * (∑ m ∈ S, θ m * euclideanNorm (G m - G n) +
        (1 - η) * euclideanNorm (G n) + euclideanNorm e) =
        θ n * ∑ m ∈ S, θ m * euclideanNorm (G m - G n) +
          (1 - η) * (θ n * euclideanNorm (G n)) + θ n * euclideanNorm e :=
      fun n _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← hη, hY1, hs1]
  have hT : ∑ n ∈ S, θ n * (euclideanNorm (G n) + euclideanNorm (p n)) = s1 + s2 := by
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit, hT]
  -- the size of `e`
  have hE : euclideanNorm e ≤ (1 - η) * euclideanNorm g + Y2 + euclideanNorm ψ := by
    have h1 : euclideanNorm ((1 - η) • g) = (1 - η) * euclideanNorm g :=
      euclideanNorm_smul_of_nonneg' hZ0 g
    have h2 : euclideanNorm (∑ n ∈ S, θ n • (g - p n)) ≤ Y2 := by
      refine (euclideanNorm_finsetSum_le_sum _ _).trans ?_
      rw [hY2]
      exact Finset.sum_le_sum fun n hn => (euclideanNorm_smul_of_nonneg' (hθ0 n hn) _).le
    have h3 := euclideanNorm_add_le ((1 - η) • g + ∑ n ∈ S, θ n • (g - p n)) ψ
    have h4 := euclideanNorm_add_le ((1 - η) • g) (∑ n ∈ S, θ n • (g - p n))
    rw [he]
    linarith
  -- the size of the flux difference
  have hq1 : euclideanNorm (∑ n ∈ S, θ n • G n + e) ≤ s1 + euclideanNorm e := by
    have h1 : euclideanNorm (∑ n ∈ S, θ n • G n) ≤ s1 := by
      refine (euclideanNorm_finsetSum_le_sum _ _).trans ?_
      rw [hs1]
      exact Finset.sum_le_sum fun n hn => (euclideanNorm_smul_of_nonneg' (hθ0 n hn) _).le
    linarith [euclideanNorm_add_le (∑ n ∈ S, θ n • G n) e]
  have hfd : euclideanNorm (L.flux (∑ n ∈ S, θ n • G n + e) x - F) ≤
      Λ * (s1 + euclideanNorm e) + K + euclideanNorm F₀ + Λ ^ 2 * euclideanNorm g := by
    have hLq := L.euclideanNorm_flux_sub_le (∑ n ∈ S, θ n • G n + e) 0 x
    rw [sub_zero] at hLq
    have hFn : euclideanNorm F ≤ euclideanNorm F₀ + Λ ^ 2 * euclideanNorm g := by
      have : F = F₀ + (F - F₀) := by abel
      calc euclideanNorm F = euclideanNorm (F₀ + (F - F₀)) := by rw [← this]
        _ ≤ euclideanNorm F₀ + euclideanNorm (F - F₀) := euclideanNorm_add_le _ _
        _ ≤ _ := by linarith
    have h1 := euclideanNorm_sub_le_sum_norms (L.flux (∑ n ∈ S, θ n • G n + e) x - L.flux 0 x)
      (F - L.flux 0 x)
    have h2 : L.flux (∑ n ∈ S, θ n • G n + e) x - F =
        (L.flux (∑ n ∈ S, θ n • G n + e) x - L.flux 0 x) - (F - L.flux 0 x) := by abel
    have h3 := euclideanNorm_sub_le_sum_norms F (L.flux 0 x)
    rw [h2]
    have hΛq : Λ * euclideanNorm (∑ n ∈ S, θ n • G n + e) ≤ Λ * (s1 + euclideanNorm e) :=
      mul_le_mul_of_nonneg_left hq1 hΛ
    linarith [hLq, hΛq, hFn, h1, h3, hL0]
  rw [← hY1, ← hY2]
  have h1 : (1 - η) * euclideanNorm (L.flux (∑ n ∈ S, θ n • G n + e) x - F) ≤
      (1 - η) * (Λ * (s1 + euclideanNorm e) + K + euclideanNorm F₀ +
        Λ ^ 2 * euclideanNorm g) := mul_le_mul_of_nonneg_left hfd hZ0
  have h2 : Λ * euclideanNorm e ≤
      Λ * ((1 - η) * euclideanNorm g + Y2 + euclideanNorm ψ) :=
    mul_le_mul_of_nonneg_left hE hΛ
  have hc1 : 0 ≤ 2 * (1 + Λ) ^ 2 - Λ := by nlinarith
  have hc2 : 0 ≤ 2 * (1 + Λ) ^ 2 - 2 * Λ := by nlinarith
  have hc3 : 0 ≤ 2 * (1 + Λ) ^ 2 - Λ - Λ ^ 2 := by nlinarith
  have hc4 : 0 ≤ 2 * (1 + Λ) ^ 2 - 1 := by nlinarith
  have hc5 : 0 ≤ 2 * (1 + Λ) ^ 2 := by positivity
  have hKn : 0 ≤ K := hK
  linarith [mul_nonneg hc1 hY1n, mul_nonneg hc1 hY2n, mul_nonneg hc1 hψn,
    mul_nonneg hc2 (mul_nonneg hZ0 hs1n), mul_nonneg hc5 (mul_nonneg hZ0 hs2n),
    mul_nonneg hc3 (mul_nonneg hZ0 hgn), mul_nonneg hc4 (mul_nonneg hZ0 hKn),
    mul_nonneg hc4 (mul_nonneg hZ0 hF0n)]

/-! ## Auxiliary integrability and algebra -/

/-- A finite sum of `L²` functions is in `L²`. -/
private theorem memLp_finsetSum_apply {ι E : Type*} [NormedAddCommGroup E] (S : Finset ι)
    {μ : Measure (Vec d)} {f : ι → Vec d → E} (hf : ∀ n ∈ S, MemLp (f n) 2 μ) :
    MemLp (fun x => ∑ n ∈ S, f n x) 2 μ := by
  simpa [Finset.sum_fn] using memLp_finsetSum' S hf

/-- `(a + b + c + e)² ≤ 4 (a² + b² + c² + e²)`. -/
private theorem sq_add_add_add_le (a b c e : ℝ) :
    (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - e), sq_nonneg (b - c),
    sq_nonneg (b - e), sq_nonneg (c - e)]

/-- Square-root form of the sum of four terms: if `a = a'²` and so on, then `a + b + c + e ≤ (a'
+ b' + c' + e')²`. -/
private theorem sqrt_sum_le_sq {a b c e a' b' c' e' : ℝ} (ha : 0 ≤ a') (hb : 0 ≤ b')
    (hc : 0 ≤ c') (he : 0 ≤ e') (h1 : a = a' ^ 2) (h2 : b = b' ^ 2) (h3 : c = c' ^ 2)
    (h4 : e = e' ^ 2) : a + b + c + e ≤ (a' + b' + c' + e') ^ 2 := by
  subst h1 h2 h3 h4
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha he, mul_nonneg hb hc,
    mul_nonneg hb he, mul_nonneg hc he]

/-! ## The data of the two-scale estimate -/

/-- The hypotheses on the patches and cutoffs of the two-scale estimate. -/
private structure CoreHyps {Λ K : ℝ} (L : Lagrangian d Λ K) (U : Set (Vec d)) {ι : Type}
    (S : Finset ι) (N : ℕ) (Q : ι → Set (Vec d)) (p : ι → Vec d) (v : ι → Vec d → ℝ)
    (G : ι → Vec d → Vec d) (θ : ι → Vec d → ℝ) (B : ℝ) : Prop where
  hQ : ∀ n ∈ S, PDE.IsOpenBoundedConvexDomain (Q n)
  hv : ∀ n ∈ S, L.IsMinimizer (Q n) (p n) (v n) (G n)
  hθs : ∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n)
  hθc : ∀ n ∈ S, HasCompactSupport (θ n)
  hθQ : ∀ n ∈ S, tsupport (θ n) ⊆ Q n ∩ U
  hθ0 : ∀ n ∈ S, ∀ x, 0 ≤ θ n x
  hθsum : ∀ x, ∑ n ∈ S, θ n x ≤ 1
  hB0 : 0 ≤ B
  hB1 : ∀ n ∈ S, ∀ i x, |coordinateDerivative i (θ n) x| ≤ B
  hB2 : ∀ n ∈ S, ∀ i j x, |coordinateDerivative j (coordinateDerivative i (θ n)) x| ≤ B ^ 2
  hBQ : ∀ n ∈ S, (volume (Q n)).toReal ^ ((-1 : ℝ) / d) ≤ B
  hN : ∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ N

section CoreHyps

variable {Λ K : ℝ} {L : Lagrangian d Λ K} {U : Set (Vec d)} {ι : Type} {S : Finset ι} {N : ℕ}
  {Q : ι → Set (Vec d)} {p : ι → Vec d} {v : ι → Vec d → ℝ} {G : ι → Vec d → Vec d}
  {θ : ι → Vec d → ℝ} {B : ℝ}

/-- The patches have finite volume. -/
private theorem CoreHyps.volume_ne_top (H : CoreHyps L U S N Q p v G θ B) {n : ι}
    (hn : n ∈ S) : volume (Q n) ≠ ⊤ :=
  (volume_lt_top_of_isBoundedDomain (H.hQ n hn).2.1).ne

/-- The patches are measurable. -/
private theorem CoreHyps.measurableSet (H : CoreHyps L U S N Q p v G θ B) {n : ι}
    (hn : n ∈ S) : MeasurableSet (Q n) :=
  (H.hQ n hn).1.measurableSet

/-- The cutoffs are continuous. -/
private theorem CoreHyps.continuous_θ (H : CoreHyps L U S N Q p v G θ B) {n : ι}
    (hn : n ∈ S) : Continuous (θ n) :=
  (H.hθs n hn).continuous

/-- The cutoffs are at most `1`. -/
private theorem CoreHyps.θ_le_one (H : CoreHyps L U S N Q p v G θ B) {n : ι} (hn : n ∈ S)
    (x : Vec d) : θ n x ≤ 1 :=
  (Finset.single_le_sum (f := fun m => θ m x) (fun m hm => H.hθ0 m hm x) hn).trans (H.hθsum x)

/-- The cutoffs have absolute value at most `1`. -/
private theorem CoreHyps.abs_θ_le_one (H : CoreHyps L U S N Q p v G θ B) {n : ι}
    (hn : n ∈ S) (x : Vec d) : |θ n x| ≤ 1 := by
  rw [abs_of_nonneg (H.hθ0 n hn x)]
  exact H.θ_le_one hn x

/-- A cutoff vanishes outside its patch. -/
private theorem CoreHyps.θ_eq_zero (H : CoreHyps L U S N Q p v G θ B) {n : ι} (hn : n ∈ S)
    {x : Vec d} (hx : x ∉ Q n) : θ n x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (H.hθQ n hn h).1)

/-- A point where a cutoff is nonzero lies in its patch. -/
private theorem CoreHyps.mem_of_θ_ne_zero (H : CoreHyps L U S N Q p v G θ B) {n : ι}
    (hn : n ∈ S) {x : Vec d} (hx : θ n x ≠ 0) : x ∈ Q n := by
  by_contra h
  exact hx (H.θ_eq_zero hn h)

/-- The gradient of a cutoff vanishes where the cutoff does. -/
private theorem CoreHyps.gradient_eq_zero (H : CoreHyps L U S N Q p v G θ B) {n : ι}
    (hn : n ∈ S) {x : Vec d} (hx : θ n x = 0) : gradient (θ n) x = 0 :=
  gradient_eq_zero_of_eq_zero (H.hθ0 n hn) hx

/-- The sum of the cutoffs is nonnegative. -/
private theorem CoreHyps.sum_nonneg (H : CoreHyps L U S N Q p v G θ B) (x : Vec d) :
    0 ≤ ∑ n ∈ S, θ n x :=
  Finset.sum_nonneg fun n hn => H.hθ0 n hn x

/-- The slope field of a minimizer is in `L²` of its patch. -/
private theorem CoreHyps.memLp_G (H : CoreHyps L U S N Q p v G θ B) {n : ι} (hn : n ∈ S) :
    MemLp (G n) 2 (volume.restrict (Q n)) := by
  have : IsFiniteMeasure (volume.restrict (Q n)) :=
    isFiniteMeasure_restrict.mpr (H.volume_ne_top hn)
  have e : G n = (fun x => G n x - p n) + fun _ => p n := by
    funext x
    simp
  rw [e]
  exact (H.hv n hn).1.2.1.add (memLp_const _)

/-- The flux of a patch minimizer minus a constant is in `L²` of its patch. -/
private theorem CoreHyps.memLp_flux_sub (H : CoreHyps L U S N Q p v G θ B) {n : ι}
    (hn : n ∈ S) (c : Vec d) :
    MemLp (fun x => L.flux (G n x) x - c) 2 (volume.restrict (Q n)) := by
  have : IsFiniteMeasure (volume.restrict (Q n)) :=
    isFiniteMeasure_restrict.mpr (H.volume_ne_top hn)
  exact (L.memLp_flux_comp (H.volume_ne_top hn) (H.memLp_G hn)).sub (memLp_const _)

/-- The cut-off flux error of a patch is in `L²(U)`. -/
private theorem CoreHyps.memLp_smul_flux_sub (H : CoreHyps L U S N Q p v G θ B) {n : ι}
    (hn : n ∈ S) (c : Vec d) :
    MemLp (fun x => θ n x • (L.flux (G n x) x - c)) 2 (volume.restrict U) := by
  have h1 := memLp_smul_of_abs_le_one (H.continuous_θ hn) (H.abs_θ_le_one hn)
    (H.memLp_flux_sub hn c)
  have h2 := memLp_of_forall_notMem_eq_zero (H.measurableSet hn) h1
    (fun x hx => by simp [H.θ_eq_zero hn hx])
  exact h2.restrict U

/-- The cut-off slope field of a patch is in `L²(U)`. -/
private theorem CoreHyps.memLp_smul_G (H : CoreHyps L U S N Q p v G θ B) {n : ι}
    (hn : n ∈ S) : MemLp (fun x => θ n x • G n x) 2 (volume.restrict U) := by
  have h1 := memLp_smul_of_abs_le_one (H.continuous_θ hn) (H.abs_θ_le_one hn) (H.memLp_G hn)
  have h2 := memLp_of_forall_notMem_eq_zero (H.measurableSet hn) h1
    (fun x hx => by simp [H.θ_eq_zero hn hx])
  exact h2.restrict U

/-! ## Integrability of the error terms -/

/-- Integrability of the Hölder term `Σₙ θₙ |g - pₙ|²`. -/
private theorem CoreHyps.integrable_hoelder (H : CoreHyps L U S N Q p v G θ B)
    (hUt : volume U ≠ ⊤) {g : Vec d → Vec d} (hg2 : MemLp g 2 (volume.restrict U)) :
    Integrable (fun x => ∑ n ∈ S, θ n x * euclideanSq (g x - p n)) (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  refine integrable_finsetSum S fun n hn => ?_
  have h := integrable_euclideanSq_of_memLp (hg2.sub (memLp_const (p n)))
  exact h.bdd_mul (H.continuous_θ hn).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact H.abs_θ_le_one hn x)

/-- Integrability of the overlap term `Σₙ Σₘ θₙ θₘ |Gₘ - Gₙ|²`. -/
private theorem CoreHyps.integrable_overlap (H : CoreHyps L U S N Q p v G θ B) :
    Integrable (fun x => ∑ n ∈ S, ∑ m ∈ S, θ n x * θ m x * euclideanSq (G m x - G n x))
      (volume.restrict U) := by
  refine integrable_finsetSum S fun n hn => integrable_finsetSum S fun m hm => ?_
  have hmem : MemLp (fun x => G m x - G n x) 2 (volume.restrict (Q n ∩ Q m)) :=
    ((H.memLp_G hm).mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)).sub
      ((H.memLp_G hn).mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))
  have hint : IntegrableOn (fun x => θ n x * θ m x * euclideanSq (G m x - G n x))
      (Q n ∩ Q m) :=
    (integrable_euclideanSq_of_memLp hmem).bdd_mul
      ((H.continuous_θ hn).mul (H.continuous_θ hm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (H.abs_θ_le_one hn x) (H.abs_θ_le_one hm x) (abs_nonneg _)
          zero_le_one).trans_eq (mul_one 1))
  have h := integrable_of_forall_notMem_eq_zero hint (fun x hx => by
    by_cases hxn : x ∈ Q n
    · have : x ∉ Q m := fun h => hx ⟨hxn, h⟩
      rw [H.θ_eq_zero hm this]
      ring
    · rw [H.θ_eq_zero hn hxn]
      ring)
  exact h.integrableOn

/-- Integrability of the sum of the squared correctors, extended by zero. -/
private theorem CoreHyps.integrable_indicator (H : CoreHyps L U S N Q p v G θ B) :
    Integrable (fun x => ∑ n ∈ S, (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x)
      (volume.restrict U) :=
  integrable_finsetSum S fun n hn =>
    ((integrable_indicator_iff (H.measurableSet hn)).2
      (H.hv n hn).1.1.integrable_sq).integrableOn

/-- The integral over `U` of the extended squared correctors is at most the sum over the patches. -/
private theorem CoreHyps.integral_indicator_le (H : CoreHyps L U S N Q p v G θ B) :
    ∫ x in U, ∑ n ∈ S, (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x ≤
      ∑ n ∈ S, ∫ x in Q n, (v n x - dot (p n) x) ^ 2 := by
  rw [integral_finsetSum S fun n hn =>
    ((integrable_indicator_iff (H.measurableSet hn)).2
      (H.hv n hn).1.1.integrable_sq).integrableOn]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [setIntegral_indicator (H.measurableSet hn)]
  exact setIntegral_mono_set (H.hv n hn).1.1.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg _) (Set.inter_subset_right.eventuallyLE)

/-- The boundary layer majorant is in `L²(U)`. -/
private theorem CoreHyps.memLp_boundary (H : CoreHyps L U S N Q p v G θ B)
    {P : Measure (Lagrangian d Λ K)} (hUt : volume U ≠ ⊤) {g : Vec d → Vec d}
    (hg2 : MemLp g 2 (volume.restrict U)) :
    MemLp (fun x => K + euclideanNorm (effFlux P 0) + euclideanNorm (g x) +
      ∑ n ∈ S, θ n x * (euclideanNorm (G n x) + euclideanNorm (p n))) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hterm : ∀ n ∈ S, MemLp
      (fun x => θ n x * (euclideanNorm (G n x) + euclideanNorm (p n))) 2
      (volume.restrict U) := by
    intro n hn
    have e : (fun x => θ n x * (euclideanNorm (G n x) + euclideanNorm (p n))) =
        fun x => euclideanNorm (θ n x • G n x) + θ n x * euclideanNorm (p n) := by
      funext x
      rw [euclideanNorm_smul_of_nonneg' (H.hθ0 n hn x)]
      ring
    rw [e]
    refine (memLp_euclideanNorm_aux (H.memLp_smul_G hn)).add ?_
    refine (memLp_const (euclideanNorm (p n))).mono'
      ((H.continuous_θ hn).mul continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanNorm_nonneg' (p n))]
    exact mul_le_of_le_one_left (euclideanNorm_nonneg' _) (H.abs_θ_le_one hn x)
  exact ((memLp_const (K + euclideanNorm (effFlux P 0))).add
    (memLp_euclideanNorm_aux hg2)).add (memLp_finsetSum_apply S hterm)

/-- Integrability of the boundary layer term. -/
private theorem CoreHyps.integrable_boundary (H : CoreHyps L U S N Q p v G θ B)
    {P : Measure (Lagrangian d Λ K)} (hUt : volume U ≠ ⊤) {g : Vec d → Vec d}
    (hg2 : MemLp g 2 (volume.restrict U)) :
    Integrable (fun x => (1 - ∑ n ∈ S, θ n x) ^ 2 *
      (K + euclideanNorm (effFlux P 0) + euclideanNorm (g x) +
        ∑ n ∈ S, θ n x * (euclideanNorm (G n x) + euclideanNorm (p n))) ^ 2)
      (volume.restrict U) := by
  have hT := H.memLp_boundary (P := P) hUt hg2
  have hZc : Continuous fun x => 1 - ∑ n ∈ S, θ n x :=
    continuous_const.sub (continuous_finsetSum S fun n hn => H.continuous_θ hn)
  refine hT.integrable_sq.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (hZc.pow 2).aestronglyMeasurable.mul hT.integrable_sq.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    have h0 := H.sum_nonneg x
    have h1 := H.hθsum x
    nlinarith

/-! ## Pointwise overlap estimates -/

/-- Pointwise overlap bound for the corrector gradient term `Σₙ φₙ ∇θₙ`. -/
private theorem CoreHyps.euclideanSq_corrector_le (H : CoreHyps L U S N Q p v G θ B)
    (x : Vec d) :
    euclideanSq (∑ n ∈ S, (v n x - dot (p n) x) • gradient (θ n) x) ≤
      N * (d * B ^ 2) *
        ∑ n ∈ S, (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x := by
  have hcard : (S.filter (fun n => (v n x - dot (p n) x) • gradient (θ n) x ≠ 0)).card ≤
      N := by
    refine le_trans (Finset.card_le_card ?_) (H.hN x)
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, fun h0 => hn.2 ?_⟩
    rw [H.gradient_eq_zero hn.1 h0, smul_zero]
  refine (euclideanSq_finsetSum_le_of_card S _ hcard).trans ?_
  have hterm : ∀ n ∈ S, euclideanSq ((v n x - dot (p n) x) • gradient (θ n) x) ≤
      d * B ^ 2 * (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x := by
    intro n hn
    by_cases hθx : θ n x = 0
    · rw [H.gradient_eq_zero hn hθx, smul_zero]
      have : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
      rw [this]
      exact mul_nonneg (by have := H.hB0; positivity)
        (Set.indicator_nonneg (fun y _ => sq_nonneg _) x)
    · rw [Set.indicator_of_mem (H.mem_of_θ_ne_zero hn hθx), euclideanSq_smul']
      calc (v n x - dot (p n) x) ^ 2 * euclideanSq (gradient (θ n) x)
          ≤ (v n x - dot (p n) x) ^ 2 * (d * B ^ 2) :=
            mul_le_mul_of_nonneg_left (euclideanSq_gradient_le (H.hB1 n hn) x) (sq_nonneg _)
        _ = _ := by ring
  calc (N : ℝ) * ∑ n ∈ S, euclideanSq ((v n x - dot (p n) x) • gradient (θ n) x)
      ≤ N * ∑ n ∈ S, d * B ^ 2 *
          (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg N)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Pointwise overlap bound for the corrector `Σₙ θₙ φₙ`. -/
private theorem CoreHyps.sq_sum_cutoff_le (H : CoreHyps L U S N Q p v G θ B) (x : Vec d) :
    (∑ n ∈ S, θ n x * (v n x - dot (p n) x)) ^ 2 ≤
      N * ∑ n ∈ S, (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x := by
  have hcard : (S.filter (fun n => θ n x * (v n x - dot (p n) x) ≠ 0)).card ≤ N := by
    refine le_trans (Finset.card_le_card ?_) (H.hN x)
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun h0 => hn.2 (by rw [h0, zero_mul])⟩
  refine (sq_finsetSum_le_of_card S _ hcard).trans ?_
  have hterm : ∀ n ∈ S, (θ n x * (v n x - dot (p n) x)) ^ 2 ≤
      (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x := by
    intro n hn
    by_cases hθx : θ n x = 0
    · have : (θ n x * (v n x - dot (p n) x)) ^ 2 = 0 := by rw [hθx]; ring
      rw [this]
      exact Set.indicator_nonneg (fun y _ => sq_nonneg _) x
    · rw [Set.indicator_of_mem (H.mem_of_θ_ne_zero hn hθx), mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (H.hθ0 n hn x) (H.θ_le_one hn x))
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg N)

end CoreHyps

section Assembly

variable {Λ K : ℝ} [NeZero d] {P : Measure (Lagrangian d Λ K)} {L : Lagrangian d Λ K}
  {U : Set (Vec d)} {ι : Type} {S : Finset ι} {N : ℕ}
  {Q : ι → Set (Vec d)} {p : ι → Vec d} {v : ι → Vec d → ℝ} {G : ι → Vec d → Vec d}
  {θ : ι → Vec d → ℝ} {B : ℝ}

omit [NeZero d] in
/-- The field `Σₙ θₙ (D_pL(Gₙ, ·) - D L̄(pₙ))` is in `L²(U)`. -/
private theorem CoreHyps.memLp_A (H : CoreHyps L U S N Q p v G θ B)
    (P : Measure (Lagrangian d Λ K)) :
    MemLp (fun x => ∑ n ∈ S, θ n x • (L.flux (G n x) x - effFlux P (p n))) 2
      (volume.restrict U) :=
  memLp_finsetSum_apply S fun _ hn => H.memLp_smul_flux_sub hn _

omit [NeZero d] in
/-- The field `Σₙ θₙ (D L̄(pₙ) - D L̄(g))` is in `L²(U)`. -/
private theorem CoreHyps.memLp_B (H : CoreHyps L U S N Q p v G θ B) (hUt : volume U ≠ ⊤)
    {g : Vec d → Vec d} (hDL : MemLp (fun x => effFlux P (g x)) 2 (volume.restrict U)) :
    MemLp (fun x => ∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x))) 2
      (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  exact memLp_finsetSum_apply S fun n hn =>
    memLp_smul_of_abs_le_one (H.continuous_θ hn) (H.abs_θ_le_one hn)
      ((memLp_const _).sub hDL)

omit [NeZero d] in
/-- The identity decomposing `Σₙ θₙ D_pL(Gₙ, ·) + (1 - Σₙ θₙ) D L̄(g)`. -/
private theorem flux_combination_eq (S : Finset ι) (θ : ι → Vec d → ℝ) (G : ι → Vec d → Vec d)
    (p : ι → Vec d) (g : Vec d → Vec d) (L : Lagrangian d Λ K) (P : Measure (Lagrangian d Λ K))
    (x : Vec d) :
    ∑ n ∈ S, θ n x • L.flux (G n x) x + (1 - ∑ n ∈ S, θ n x) • effFlux P (g x) =
      (∑ n ∈ S, θ n x • (L.flux (G n x) x - effFlux P (p n)) +
        ∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x))) + effFlux P (g x) := by
  simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, ← Finset.sum_smul]
  abel

omit [NeZero d] in
/-- The comparison field `Σₙ θₙ D_pL(Gₙ, ·) + (1 - Σₙ θₙ) D L̄(g)` is in `L²(U)`. -/
private theorem CoreHyps.memLp_combination (H : CoreHyps L U S N Q p v G θ B)
    (hUt : volume U ≠ ⊤) {g : Vec d → Vec d}
    (hDL : MemLp (fun x => effFlux P (g x)) 2 (volume.restrict U)) :
    MemLp (fun x => ∑ n ∈ S, θ n x • L.flux (G n x) x +
      (1 - ∑ n ∈ S, θ n x) • effFlux P (g x)) 2 (volume.restrict U) := by
  have h := ((H.memLp_A P).add (H.memLp_B hUt hDL)).add hDL
  refine h.ae_eq (Filter.Eventually.of_forall fun x => ?_)
  exact (flux_combination_eq S θ G p g L P x).symm

/-- **Steps 5–6 of the book**: the `L²(U)` norm of `D_pL(∇w, ·)` minus the combination of the
patch fluxes. -/
private theorem sqrt_integral_flux_sub_le (hΛ : 0 ≤ Λ) (hK : 1 ≤ K)
    (hP : LagrangianLawHypotheses P) (H : CoreHyps L U S N Q p v G θ B) (hUt : volume U ≠ ⊤)
    {g gw : Vec d → Vec d} (hg2 : MemLp g 2 (volume.restrict U))
    (hgw : ∀ x, gw x = g x + ∑ n ∈ S, (θ n x • (G n x - p n) +
      (v n x - dot (p n) x) • gradient (θ n) x)) :
    Real.sqrt (∫ x in U, euclideanSq (L.flux (gw x) x -
        (∑ n ∈ S, θ n x • L.flux (G n x) x + (1 - ∑ n ∈ S, θ n x) • effFlux P (g x)))) ≤
      2 * (2 * (1 + Λ) ^ 2) *
        (Real.sqrt (∫ x in U, ∑ n ∈ S, ∑ m ∈ S, θ n x * θ m x * euclideanSq (G m x - G n x)) +
          Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n)) +
          Real.sqrt (N * d) * B * Real.sqrt (∑ n ∈ S, ∫ x in Q n, (v n x - dot (p n) x) ^ 2) +
          Real.sqrt (∫ x in U, (1 - ∑ n ∈ S, θ n x) ^ 2 *
            (K + euclideanNorm (effFlux P 0) + euclideanNorm (g x) +
              ∑ n ∈ S, θ n x * (euclideanNorm (G n x) + euclideanNorm (p n))) ^ 2)) := by
  classical
  have hLip : ∀ q q' : Vec d, euclideanNorm (effFlux P q - effFlux P q') ≤
      Λ ^ 2 * euclideanNorm (q - q') := fun q q' => euclideanNorm_effFlux_sub_le_mul hK hP q' q
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 2 * (1 + Λ) ^ 2 := ⟨_, rfl⟩
  rw [← hc₀]
  have hc₀n : 0 ≤ c₀ := by rw [hc₀]; positivity
  obtain ⟨Y1, hY1⟩ : ∃ Y1 : Vec d → ℝ, ∀ x, Y1 x =
      ∑ n ∈ S, θ n x * ∑ m ∈ S, θ m x * euclideanNorm (G m x - G n x) := ⟨_, fun x => rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ Y2 : Vec d → ℝ, ∀ x, Y2 x =
      ∑ n ∈ S, θ n x * euclideanNorm (g x - p n) := ⟨_, fun x => rfl⟩
  obtain ⟨Tf, hTf⟩ : ∃ Tf : Vec d → ℝ, ∀ x, Tf x = K + euclideanNorm (effFlux P 0) +
      euclideanNorm (g x) + ∑ n ∈ S, θ n x * (euclideanNorm (G n x) + euclideanNorm (p n)) :=
    ⟨_, fun x => rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R : Vec d → ℝ, ∀ x, R x =
      ∑ n ∈ S, θ n x * euclideanSq (g x - p n) := ⟨_, fun x => rfl⟩
  obtain ⟨R3, hR3⟩ : ∃ R : Vec d → ℝ, ∀ x, R x =
      ∑ n ∈ S, ∑ m ∈ S, θ n x * θ m x * euclideanSq (G m x - G n x) := ⟨_, fun x => rfl⟩
  obtain ⟨R5, hR5⟩ : ∃ R : Vec d → ℝ, ∀ x, R x = (1 - ∑ n ∈ S, θ n x) ^ 2 * Tf x ^ 2 :=
    ⟨_, fun x => rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M : Vec d → ℝ, ∀ x,
      M x = ∑ n ∈ S, (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x :=
    ⟨_, fun x => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Vec d → Vec d,
      ∀ x, ψ x = ∑ n ∈ S, (v n x - dot (p n) x) • gradient (θ n) x := ⟨_, fun x => rfl⟩
  have hgwx : ∀ x, gw x = g x + ∑ n ∈ S, θ n x • (G n x - p n) + ψ x := by
    intro x
    simp only [hgw, hψ, Finset.sum_add_distrib, add_assoc]
  have hY1sq : ∀ x, Y1 x ^ 2 ≤ R3 x := by
    intro x
    rw [hY1, hR3]
    refine (sq_sum_mul_le_sum_mul_sq S (θ := fun n => θ n x)
      (a := fun n => ∑ m ∈ S, θ m x * euclideanNorm (G m x - G n x))
      (fun n hn => H.hθ0 n hn x) (H.hθsum x)).trans ?_
    refine (Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
      (sq_sum_mul_le_sum_mul_sq S (θ := fun m => θ m x)
        (a := fun m => euclideanNorm (G m x - G n x)) (fun m hm => H.hθ0 m hm x) (H.hθsum x))
      (H.hθ0 n hn x)).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun n _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [euclideanNorm_sq_eq_euclideanSq]; ring
  have hY2sq : ∀ x, Y2 x ^ 2 ≤ R2 x := by
    intro x
    rw [hY2, hR2]
    refine (sq_sum_mul_le_sum_mul_sq S (θ := fun n => θ n x)
      (a := fun n => euclideanNorm (g x - p n)) (fun n hn => H.hθ0 n hn x)
      (H.hθsum x)).trans ?_
    exact le_of_eq (Finset.sum_congr rfl fun n _ => by rw [euclideanNorm_sq_eq_euclideanSq])
  have hψsq : ∀ x, euclideanSq (ψ x) ≤ N * (d * B ^ 2) * M1 x := fun x => by
    rw [hψ, hM1]
    exact H.euclideanSq_corrector_le x
  have iR2 : Integrable R2 (volume.restrict U) := by
    have : R2 = fun x => ∑ n ∈ S, θ n x * euclideanSq (g x - p n) := funext hR2
    rw [this]
    exact H.integrable_hoelder hUt hg2
  have iR3 : Integrable R3 (volume.restrict U) := by
    have : R3 = fun x => ∑ n ∈ S, ∑ m ∈ S, θ n x * θ m x * euclideanSq (G m x - G n x) :=
      funext hR3
    rw [this]
    exact H.integrable_overlap
  have iM1 : Integrable M1 (volume.restrict U) := by
    have : M1 = fun x => ∑ n ∈ S, (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x :=
      funext hM1
    rw [this]
    exact H.integrable_indicator
  have iR5 : Integrable R5 (volume.restrict U) := by
    have : R5 = fun x => (1 - ∑ n ∈ S, θ n x) ^ 2 *
        (K + euclideanNorm (effFlux P 0) + euclideanNorm (g x) +
          ∑ n ∈ S, θ n x * (euclideanNorm (G n x) + euclideanNorm (p n))) ^ 2 := by
      funext x
      rw [hR5, hTf]
    rw [this]
    exact H.integrable_boundary hUt hg2
  have hM1le : ∫ x in U, M1 x ≤ ∑ n ∈ S, ∫ x in Q n, (v n x - dot (p n) x) ^ 2 := by
    have : M1 = fun x => ∑ n ∈ S, (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x :=
      funext hM1
    rw [this]
    exact H.integral_indicator_le
  obtain ⟨I1, hI1⟩ : ∃ I, I = ∑ n ∈ S, ∫ x in Q n, (v n x - dot (p n) x) ^ 2 := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I, I = ∫ x in U, R2 x := ⟨_, rfl⟩
  obtain ⟨I3, hI3⟩ : ∃ I, I = ∫ x in U, R3 x := ⟨_, rfl⟩
  obtain ⟨I5, hI5⟩ : ∃ I, I = ∫ x in U, R5 x := ⟨_, rfl⟩
  have hI1n : 0 ≤ I1 := by
    rw [hI1]
    exact Finset.sum_nonneg fun n _ => integral_nonneg fun x => sq_nonneg _
  have hI2n : 0 ≤ I2 := by
    rw [hI2]
    refine integral_nonneg fun x => ?_
    rw [hR2]
    exact Finset.sum_nonneg fun n hn => mul_nonneg (H.hθ0 n hn x) (euclideanSq_nonneg _)
  have hI3n : 0 ≤ I3 := by
    rw [hI3]
    refine integral_nonneg fun x => ?_
    rw [hR3]
    exact Finset.sum_nonneg fun n hn => Finset.sum_nonneg fun m hm =>
      mul_nonneg (mul_nonneg (H.hθ0 n hn x) (H.hθ0 m hm x)) (euclideanSq_nonneg _)
  have hI5n : 0 ≤ I5 := by
    rw [hI5]
    refine integral_nonneg fun x => ?_
    rw [hR5]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcpt : ∀ᵐ x ∂(volume.restrict U),
      euclideanNorm (L.flux (gw x) x - (∑ n ∈ S, θ n x • L.flux (G n x) x +
        (1 - ∑ n ∈ S, θ n x) • effFlux P (g x))) ≤
        c₀ * (Y1 x + Y2 x + euclideanNorm (ψ x) + (1 - ∑ n ∈ S, θ n x) * Tf x) := by
    have hL0 : ∀ᵐ x ∂(volume.restrict U), euclideanNorm (L.flux 0 x) ≤ K := by
      refine ae_restrict_of_ae ?_
      filter_upwards [L.flux_le 0] with x hx
      simpa [Lagrangian.flux, euclideanNorm_zero_eq] using hx
    filter_upwards [hL0] with x hx
    rw [hgwx x, hc₀, hY1, hY2, hTf]
    refine euclideanNorm_flux_sub_le_core L hΛ (by linarith) S (θ := fun n => θ n x)
      (fun n hn => H.hθ0 n hn x) (H.hθsum x) (fun n => G n x) p (g x) (ψ x)
      (effFlux P (g x)) (effFlux P 0) x hx ?_
    have := hLip (g x) 0
    rwa [sub_zero] at this
  have hsq : ∀ᵐ x ∂(volume.restrict U),
      euclideanSq (L.flux (gw x) x - (∑ n ∈ S, θ n x • L.flux (G n x) x +
        (1 - ∑ n ∈ S, θ n x) • effFlux P (g x))) ≤
        4 * c₀ ^ 2 * (R3 x + R2 x + N * (d * B ^ 2) * M1 x + R5 x) := by
    filter_upwards [hcpt] with x hx
    have h0 := euclideanNorm_nonneg' (L.flux (gw x) x - (∑ n ∈ S, θ n x • L.flux (G n x) x +
        (1 - ∑ n ∈ S, θ n x) • effFlux P (g x)))
    have h1 := pow_le_pow_left₀ h0 hx 2
    rw [euclideanNorm_sq_eq_euclideanSq] at h1
    refine h1.trans ?_
    rw [mul_pow]
    have h2 := sq_add_add_add_le (Y1 x) (Y2 x) (euclideanNorm (ψ x))
      ((1 - ∑ n ∈ S, θ n x) * Tf x)
    have h5 : euclideanNorm (ψ x) ^ 2 ≤ N * (d * B ^ 2) * M1 x := by
      rw [euclideanNorm_sq_eq_euclideanSq]
      exact hψsq x
    have h6 : ((1 - ∑ n ∈ S, θ n x) * Tf x) ^ 2 = R5 x := by rw [hR5, mul_pow]
    have h7 := hY1sq x
    have h8 := hY2sq x
    have hc0 : 0 ≤ c₀ ^ 2 := sq_nonneg _
    calc c₀ ^ 2 * (Y1 x + Y2 x + euclideanNorm (ψ x) + (1 - ∑ n ∈ S, θ n x) * Tf x) ^ 2
        ≤ c₀ ^ 2 * (4 * (R3 x + R2 x + N * (d * B ^ 2) * M1 x + R5 x)) :=
          mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hc0
      _ = _ := by ring
  have hsumint : ∫ x in U, (R3 x + R2 x + N * (d * B ^ 2) * M1 x + R5 x) =
      (∫ x in U, R3 x) + (∫ x in U, R2 x) + N * (d * B ^ 2) * (∫ x in U, M1 x) +
        ∫ x in U, R5 x := by
    have i12 : Integrable (fun x => R3 x + R2 x) (volume.restrict U) := iR3.add iR2
    have i123 : Integrable (fun x => R3 x + R2 x + N * (d * B ^ 2) * M1 x)
        (volume.restrict U) := i12.add (iM1.const_mul _)
    rw [integral_add i123 iR5, integral_add i12 (iM1.const_mul _), integral_add iR3 iR2,
      integral_const_mul]
  have hc2int : ∫ x in U, euclideanSq (L.flux (gw x) x - (∑ n ∈ S, θ n x • L.flux (G n x) x +
      (1 - ∑ n ∈ S, θ n x) • effFlux P (g x))) ≤
      4 * c₀ ^ 2 * (I3 + I2 + N * (d * B ^ 2) * I1 + I5) := by
    have iS : Integrable (fun x => R3 x + R2 x + N * (d * B ^ 2) * M1 x + R5 x)
        (volume.restrict U) := ((iR3.add iR2).add (iM1.const_mul _)).add iR5
    calc ∫ x in U, euclideanSq (L.flux (gw x) x - (∑ n ∈ S, θ n x • L.flux (G n x) x +
          (1 - ∑ n ∈ S, θ n x) • effFlux P (g x)))
        ≤ ∫ x in U, 4 * c₀ ^ 2 * (R3 x + R2 x + N * (d * B ^ 2) * M1 x + R5 x) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _)
            (iS.const_mul _) hsq
      _ = 4 * c₀ ^ 2 * ((∫ x in U, R3 x) + (∫ x in U, R2 x) +
            N * (d * B ^ 2) * (∫ x in U, M1 x) + ∫ x in U, R5 x) := by
          rw [integral_const_mul, hsumint]
      _ ≤ 4 * c₀ ^ 2 * (I3 + I2 + N * (d * B ^ 2) * I1 + I5) := by
          rw [hI2, hI3, hI5, hI1]
          have hcoef : 0 ≤ (N : ℝ) * (d * B ^ 2) := by positivity
          have := mul_le_mul_of_nonneg_left hM1le hcoef
          have h4 : 0 ≤ 4 * c₀ ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) h4
  have e2 : (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n)) = I2 := by
    rw [hI2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hR2 x).symm)
  have e3 : (∫ x in U, ∑ n ∈ S, ∑ m ∈ S, θ n x * θ m x * euclideanSq (G m x - G n x)) = I3 := by
    rw [hI3]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hR3 x).symm)
  have e5 : (∫ x in U, (1 - ∑ n ∈ S, θ n x) ^ 2 *
      (K + euclideanNorm (effFlux P 0) + euclideanNorm (g x) +
        ∑ n ∈ S, θ n x * (euclideanNorm (G n x) + euclideanNorm (p n))) ^ 2) = I5 := by
    rw [hI5]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by rw [hR5, hTf])
  rw [e2, e3, e5, ← hI1]
  rw [Real.sqrt_le_iff]
  have hB0 := H.hB0
  refine ⟨by positivity, ?_⟩
  have hsq' : (Real.sqrt (N * d) * B * Real.sqrt I1) ^ 2 = N * (d * B ^ 2) * I1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hI1n]
    ring
  have h := sqrt_sum_le_sq (a := I3) (b := I2) (c := N * (d * B ^ 2) * I1) (e := I5)
    (a' := Real.sqrt I3) (b' := Real.sqrt I2) (c' := Real.sqrt (N * d) * B * Real.sqrt I1)
    (e' := Real.sqrt I5) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by have := H.hB0; positivity) (Real.sqrt_nonneg _) (Real.sq_sqrt hI3n).symm
    (Real.sq_sqrt hI2n).symm hsq'.symm (Real.sq_sqrt hI5n).symm
  calc _ ≤ 4 * c₀ ^ 2 * (I3 + I2 + N * (d * B ^ 2) * I1 + I5) := hc2int
    _ ≤ 4 * c₀ ^ 2 * (Real.sqrt I3 + Real.sqrt I2 + Real.sqrt (N * d) * B * Real.sqrt I1 +
          Real.sqrt I5) ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end Assembly

section Assembly2

variable {Λ K : ℝ} [NeZero d] {P : Measure (Lagrangian d Λ K)} {L : Lagrangian d Λ K}
  {U : Set (Vec d)} {ι : Type} {S : Finset ι} {N : ℕ}
  {Q : ι → Set (Vec d)} {p : ι → Vec d} {v : ι → Vec d → ℝ} {G : ι → Vec d → Vec d}
  {θ : ι → Vec d → ℝ} {B : ℝ}

/-- The `L²(U)` norm of the field `Σₙ θₙ (D L̄(pₙ) - D L̄(∇u))`. -/
private theorem sqrt_integral_sum_effFlux_le (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P)
    (H : CoreHyps L U S N Q p v G θ B) (hUt : volume U ≠ ⊤) {g : Vec d → Vec d}
    (hg2 : MemLp g 2 (volume.restrict U)) :
    Real.sqrt (∫ x in U, euclideanSq (∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x)))) ≤
      Λ ^ 2 * Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n)) := by
  have hLip : ∀ q q' : Vec d, euclideanNorm (effFlux P q - effFlux P q') ≤
      Λ ^ 2 * euclideanNorm (q - q') := fun q q' => euclideanNorm_effFlux_sub_le_mul hK hP q' q
  obtain ⟨R2, hR2⟩ : ∃ R : Vec d → ℝ, ∀ x, R x =
      ∑ n ∈ S, θ n x * euclideanSq (g x - p n) := ⟨_, fun x => rfl⟩
  have iR2 : Integrable R2 (volume.restrict U) := by
    have : R2 = fun x => ∑ n ∈ S, θ n x * euclideanSq (g x - p n) := funext hR2
    rw [this]
    exact H.integrable_hoelder hUt hg2
  have hpt : ∀ x, euclideanSq (∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x))) ≤
      (Λ ^ 2) ^ 2 * R2 x := by
    intro x
    have h1 : euclideanNorm (∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x))) ≤
        Λ ^ 2 * ∑ n ∈ S, θ n x * euclideanNorm (g x - p n) := by
      rw [Finset.mul_sum]
      refine (euclideanNorm_finsetSum_le_sum _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      rw [euclideanNorm_smul_of_nonneg' (H.hθ0 n hn x)]
      have := hLip (p n) (g x)
      rw [euclideanNorm_sub_comm' (p n) (g x)] at this
      calc θ n x * euclideanNorm (effFlux P (p n) - effFlux P (g x))
          ≤ θ n x * (Λ ^ 2 * euclideanNorm (g x - p n)) :=
            mul_le_mul_of_nonneg_left this (H.hθ0 n hn x)
        _ = Λ ^ 2 * (θ n x * euclideanNorm (g x - p n)) := by ring
    have h2 : (∑ n ∈ S, θ n x * euclideanNorm (g x - p n)) ^ 2 ≤ R2 x := by
      rw [hR2]
      refine (sq_sum_mul_le_sum_mul_sq S (θ := fun n => θ n x)
        (a := fun n => euclideanNorm (g x - p n)) (fun n hn => H.hθ0 n hn x)
        (H.hθsum x)).trans ?_
      exact le_of_eq (Finset.sum_congr rfl fun n _ => by rw [euclideanNorm_sq_eq_euclideanSq])
    calc euclideanSq (∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x)))
        = euclideanNorm (∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x))) ^ 2 :=
          (euclideanNorm_sq_eq_euclideanSq _).symm
      _ ≤ (Λ ^ 2 * ∑ n ∈ S, θ n x * euclideanNorm (g x - p n)) ^ 2 :=
          pow_le_pow_left₀ (euclideanNorm_nonneg' _) h1 2
      _ = (Λ ^ 2) ^ 2 * (∑ n ∈ S, θ n x * euclideanNorm (g x - p n)) ^ 2 := by ring
      _ ≤ (Λ ^ 2) ^ 2 * R2 x := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hint : ∫ x in U, euclideanSq (∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x))) ≤
      (Λ ^ 2) ^ 2 * ∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n) := by
    rw [← integral_const_mul]
    have : (fun x => (Λ ^ 2) ^ 2 * ∑ n ∈ S, θ n x * euclideanSq (g x - p n)) =
        fun x => (Λ ^ 2) ^ 2 * R2 x := by
      funext x
      rw [hR2]
    rw [this]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _)
      (iR2.const_mul _) (Filter.Eventually.of_forall hpt)
  calc _ ≤ Real.sqrt ((Λ ^ 2) ^ 2 * ∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n)) :=
        Real.sqrt_le_sqrt hint
    _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

/-- **Step 7 of the book**: the pairing of `D_pL(∇w, ·)` with the gradients of `H¹₀(U)`. -/
private theorem abs_setAverage_flux_dot_le (hK : 1 ≤ K)
    (hP : LagrangianLawHypotheses P) (H : CoreHyps L U S N Q p v G θ B) (hUo : IsOpen U)
    (hUt : volume U ≠ ⊤) (hU0 : volume U ≠ 0) {g gw : Vec d → Vec d}
    (hg2 : MemLp g 2 (volume.restrict U))
    (hDL : MemLp (fun x => effFlux P (g x)) 2 (volume.restrict U))
    (hgw2 : MemLp gw 2 (volume.restrict U))
    (hsolg : HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0)) {b : ι → ℝ}
    (hb0 : ∀ n ∈ S, 0 ≤ b n)
    (hb : ∀ n ∈ S, vectorHatNegativeSobolevNorm (Q n)
      (fun x => L.flux (G n x) x - effFlux P (p n)) ≤ ENNReal.ofReal (b n))
    {CP : ℝ} (hCP0 : 0 ≤ CP) (hCP : ∀ (χ : Vec d → ℝ) (h : Vec d → Vec d), H01 U χ h →
      ∫ x in U, χ x ^ 2 ≤ CP * ∫ x in U, euclideanSq (h x)) {cc : ℝ}
    (hcc : Real.sqrt (∫ x in U, euclideanSq (L.flux (gw x) x -
        (∑ n ∈ S, θ n x • L.flux (G n x) x + (1 - ∑ n ∈ S, θ n x) • effFlux P (g x)))) ≤ cc)
    (χ : Vec d → ℝ) (h : Vec d → Vec d) (hχ : H01 U χ h) :
    |⨍ x in U, dot (L.flux (gw x) x) (h x)| ≤
      ((Real.sqrt (volume U).toReal)⁻¹ * (cc + Λ ^ 2 * Real.sqrt (∫ x in U, ∑ n ∈ S,
          θ n x * euclideanSq (g x - p n)) + (Real.sqrt (2 * N) * B *
            ((1 + Real.sqrt d) * B * Real.sqrt CP + 1)) *
          Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2))) * vectorRms volume U h := by
  have hVpos : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hh2 : MemLp h 2 (volume.restrict U) := hχ.2.1
  obtain ⟨A, hAd⟩ : ∃ A : Vec d → Vec d, ∀ x,
      A x = ∑ n ∈ S, θ n x • (L.flux (G n x) x - effFlux P (p n)) := ⟨_, fun x => rfl⟩
  obtain ⟨Bp, hBd⟩ : ∃ Bp : Vec d → Vec d, ∀ x,
      Bp x = ∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x)) := ⟨_, fun x => rfl⟩
  have hA2 : MemLp A 2 (volume.restrict U) := by
    have : A = fun x => ∑ n ∈ S, θ n x • (L.flux (G n x) x - effFlux P (p n)) := funext hAd
    rw [this]
    exact H.memLp_A P
  have hB2 : MemLp Bp 2 (volume.restrict U) := by
    have : Bp = fun x => ∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x)) := funext hBd
    rw [this]
    exact H.memLp_B hUt hDL
  have hX1 : MemLp (fun x => L.flux (gw x) x - (∑ n ∈ S, θ n x • L.flux (G n x) x +
      (1 - ∑ n ∈ S, θ n x) • effFlux P (g x))) 2 (volume.restrict U) :=
    (L.memLp_flux_comp hUt hgw2).sub (H.memLp_combination hUt hDL)
  have i1 := integrable_dot_of_memLp_two hX1 hh2
  have i2 := integrable_dot_of_memLp_two hA2 hh2
  have i3 := integrable_dot_of_memLp_two hB2 hh2
  have i4 := integrable_dot_of_memLp_two hDL hh2
  have hsplit : ∫ x in U, dot (L.flux (gw x) x) (h x) =
      (∫ x in U, dot (L.flux (gw x) x - (∑ n ∈ S, θ n x • L.flux (G n x) x +
        (1 - ∑ n ∈ S, θ n x) • effFlux P (g x))) (h x)) + (∫ x in U, dot (A x) (h x)) +
        (∫ x in U, dot (Bp x) (h x)) + ∫ x in U, dot (effFlux P (g x)) (h x) := by
    have i12 : Integrable (fun x => dot (L.flux (gw x) x - (∑ n ∈ S, θ n x • L.flux (G n x) x +
        (1 - ∑ n ∈ S, θ n x) • effFlux P (g x))) (h x) + dot (A x) (h x))
        (volume.restrict U) := i1.add i2
    have i123 : Integrable (fun x => dot (L.flux (gw x) x - (∑ n ∈ S, θ n x • L.flux (G n x) x +
        (1 - ∑ n ∈ S, θ n x) • effFlux P (g x))) (h x) + dot (A x) (h x) + dot (Bp x) (h x))
        (volume.restrict U) := i12.add i3
    rw [← integral_add i1 i2, ← integral_add i12 i3, ← integral_add i123 i4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have e := flux_combination_eq S θ G p g L P x
    rw [← hAd x, ← hBd x] at e
    simp only [e, dot, Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  have hz : ∫ x in U, dot (effFlux P (g x)) (h x) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hDL hsolg hχ
  obtain ⟨Hn, hHn⟩ : ∃ Hn : ℝ, Hn = Real.sqrt (∫ x in U, euclideanSq (h x)) := ⟨_, rfl⟩
  have hHn0 : 0 ≤ Hn := by rw [hHn]; exact Real.sqrt_nonneg _
  have b1 : |∫ x in U, dot (L.flux (gw x) x - (∑ n ∈ S, θ n x • L.flux (G n x) x +
      (1 - ∑ n ∈ S, θ n x) • effFlux P (g x))) (h x)| ≤ cc * Hn := by
    rw [hHn]
    exact (abs_setIntegral_dot_le_sqrt_mul_sqrt hX1 hh2).trans
      (mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _))
  have b3 : |∫ x in U, dot (Bp x) (h x)| ≤
      (Λ ^ 2 * Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n))) * Hn := by
    rw [hHn]
    refine (abs_setIntegral_dot_le_sqrt_mul_sqrt hB2 hh2).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have : (fun x => Bp x) = fun x => ∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x)) :=
      funext hBd
    simp only [this]
    exact sqrt_integral_sum_effFlux_le hK hP H hUt hg2
  have b2 : |∫ x in U, dot (A x) (h x)| ≤
      ((Real.sqrt (2 * N) * B * ((1 + Real.sqrt d) * B * Real.sqrt CP + 1)) *
        Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2)) * Hn := by
    have hpp := Lagrangian.IsMinimizer.abs_setIntegral_finsetSum_cutoff_flux_dot_le (L := L)
      hUo S H.hQ H.hv (fun n => effFlux P (p n)) H.hθs H.hθc H.hθQ (A := B) (ρ := 1) one_pos
      H.hB0 (fun n hn i x => by rw [div_one]; exact H.hB1 n hn i x)
      (fun n hn i j x => by rw [div_one]; exact H.hB2 n hn i j x)
      (fun n hn => by rw [div_one]; exact H.hBQ n hn) H.hN hb0 hb hχ
    have hA' : (fun x => A x) = fun x => ∑ n ∈ S, θ n x • (L.flux (G n x) x - effFlux P (p n)) :=
      funext hAd
    simp only [hA']
    simp only [div_one] at hpp
    refine hpp.trans ?_
    have hχ2 : Real.sqrt (∫ x in U, χ x ^ 2) ≤ Real.sqrt CP * Hn := by
      rw [hHn, ← Real.sqrt_mul hCP0]
      exact Real.sqrt_le_sqrt (hCP χ h hχ)
    have hB0 := H.hB0
    have h4 : 0 ≤ Real.sqrt (2 * N) * B * Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2) :=
      by positivity
    calc Real.sqrt (2 * N) * B * Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2) *
          ((1 + Real.sqrt d) * B * Real.sqrt (∫ x in U, χ x ^ 2) +
            Real.sqrt (∫ x in U, euclideanSq (h x)))
        ≤ Real.sqrt (2 * N) * B * Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2) *
          ((1 + Real.sqrt d) * B * (Real.sqrt CP * Hn) + Hn) := by
          refine mul_le_mul_of_nonneg_left ?_ h4
          rw [← hHn]
          have : 0 ≤ (1 + Real.sqrt d) * B := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hχ2 this]
      _ = _ := by ring
  have habs : |∫ x in U, dot (L.flux (gw x) x) (h x)| ≤
      (cc + Λ ^ 2 * Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n)) +
        (Real.sqrt (2 * N) * B * ((1 + Real.sqrt d) * B * Real.sqrt CP + 1)) *
          Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2)) * Hn := by
    rw [hsplit, hz, add_zero]
    refine (abs_add_three _ _ _).trans ?_
    linarith [b1, b2, b3]
  rw [setAverage_eq, smul_eq_mul, measureReal_def, abs_mul,
    abs_of_nonneg (inv_nonneg.2 hVpos.le), vectorRms_eq_inv_sqrt_mul, ← hHn]
  have hWW : (Real.sqrt (volume U).toReal)⁻¹ * (Real.sqrt (volume U).toReal)⁻¹ =
      ((volume U).toReal)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hVpos.le]
  calc ((volume U).toReal)⁻¹ * |∫ x in U, dot (L.flux (gw x) x) (h x)|
      ≤ ((volume U).toReal)⁻¹ * ((cc + Λ ^ 2 * Real.sqrt (∫ x in U, ∑ n ∈ S,
          θ n x * euclideanSq (g x - p n)) + (Real.sqrt (2 * N) * B *
            ((1 + Real.sqrt d) * B * Real.sqrt CP + 1)) *
          Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2)) * Hn) :=
        mul_le_mul_of_nonneg_left habs (inv_nonneg.2 hVpos.le)
    _ = _ := by rw [← hWW]; ring

end Assembly2

section Assembly3

variable {Λ K : ℝ} [NeZero d] {P : Measure (Lagrangian d Λ K)} {L : Lagrangian d Λ K}
  {U : Set (Vec d)} {ι : Type} {S : Finset ι} {N : ℕ}
  {Q : ι → Set (Vec d)} {p : ι → Vec d} {v : ι → Vec d → ℝ} {G : ι → Vec d → Vec d}
  {θ : ι → Vec d → ℝ} {B : ℝ}

omit [NeZero d] in
/-- The `Ĥ⁻¹(U)` norm of the sum of the cut-off patch flux errors. -/
private theorem vectorHat_sum_flux_le (H : CoreHyps L U S N Q p v G θ B) (hUo : IsOpen U)
    (hUt : volume U ≠ ⊤) (hU0 : volume U ≠ 0) (hV1 : (volume U).toReal ≤ 1) {b : ι → ℝ}
    (hb0 : ∀ n ∈ S, 0 ≤ b n)
    (hb : ∀ n ∈ S, vectorHatNegativeSobolevNorm (Q n)
      (fun x => L.flux (G n x) x - effFlux P (p n)) ≤ ENNReal.ofReal (b n)) :
    vectorHatNegativeSobolevNorm U
        (fun x => ∑ n ∈ S, θ n x • (L.flux (G n x) x - effFlux P (p n))) ≤
      ENNReal.ofReal (Real.sqrt (2 * d * N) * (Real.sqrt (volume U).toReal)⁻¹ *
        ((1 + Real.sqrt d) * B + 1) *
        Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2)) := by
  classical
  have hVpos : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hB0 := H.hB0
  obtain ⟨S', hS'⟩ : ∃ S' : Finset ι, S' = S.filter (fun n => volume (Q n) ≠ 0) := ⟨_, rfl⟩
  have hsub : S' ⊆ S := by
    rw [hS']
    exact Finset.filter_subset _ S
  have hS'0 : ∀ n ∈ S', volume (Q n) ≠ 0 := fun n hn => by
    rw [hS', Finset.mem_filter] at hn
    exact hn.2
  have hAeq : (fun x => ∑ n ∈ S, θ n x • (L.flux (G n x) x - effFlux P (p n))) =
      fun x => ∑ n ∈ S', θ n x • (L.flux (G n x) x - effFlux P (p n)) := by
    funext x
    refine (Finset.sum_subset hsub (fun n hn hnS' => ?_)).symm
    have h0 : volume (Q n) = 0 := by
      by_contra hne
      exact hnS' (by rw [hS', Finset.mem_filter]; exact ⟨hn, hne⟩)
    have : θ n x = 0 := by
      by_contra hx
      have := (H.hQ n hn).1.measure_pos volume ⟨x, H.mem_of_θ_ne_zero hn hx⟩
      rw [h0] at this
      exact lt_irrefl _ this
    rw [this, zero_smul]
  have h := vectorHatNegativeSobolevNorm_finsetSum_smul_le hUo hU0 hUt S' (Q := Q)
    (fun n hn => hS'0 n hn) (fun n hn => H.volume_ne_top (hsub hn)) (θ := θ)
    (fun n hn => H.hθs n (hsub hn)) (fun n hn => H.hθc n (hsub hn))
    (fun n hn => H.hθQ n (hsub hn))
    (fun n hn x => ⟨H.hθ0 n (hsub hn) x, H.θ_le_one (hsub hn) x⟩) (A := B) (ρ := 1) one_pos
    H.hB0 (fun n hn i x => by rw [div_one]; exact H.hB1 n (hsub hn) i x)
    (fun n hn => by rw [div_one]; exact H.hBQ n (hsub hn)) (N := N)
    (fun x => le_trans (Finset.card_le_card (Finset.monotone_filter_left _ hsub)) (H.hN x))
    (F := fun n x => L.flux (G n x) x - effFlux P (p n))
    (fun n hn => H.memLp_flux_sub (hsub hn) _) (b := b) (fun n hn => hb0 n (hsub hn))
    (fun n hn => hb n (hsub hn))
  rw [hAeq]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hWr : (volume U).toReal ^ ((-1 : ℝ) / 2) = (Real.sqrt (volume U).toReal)⁻¹ := by
    rw [show ((-1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hVpos.le, ← Real.sqrt_eq_rpow]
  have hv1 : (volume U).toReal ^ ((1 : ℝ) / d) ≤ 1 :=
    Real.rpow_le_one hVpos.le hV1 (by positivity)
  rw [hWr, div_one]
  have hsum : ∑ n ∈ S', (volume (Q n)).toReal * b n ^ 2 ≤
      ∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have e1 : (1 + Real.sqrt d) * B * (volume U).toReal ^ ((1 : ℝ) / d) + 1 ≤
      (1 + Real.sqrt d) * B + 1 := by
    have := mul_le_of_le_one_right (show 0 ≤ (1 + Real.sqrt d) * B by positivity) hv1
    linarith
  have c0 : 0 ≤ Real.sqrt (2 * d * N) * (Real.sqrt (volume U).toReal)⁻¹ := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left e1 c0) (Real.sqrt_le_sqrt hsum)
    (Real.sqrt_nonneg _) (mul_nonneg c0 (by positivity))

/-- The `Ĥ⁻¹(U)` norm of the field `Σₙ θₙ (D L̄(pₙ) - D L̄(∇u))`. -/
private theorem vectorHat_sum_effFlux_le (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P)
    (H : CoreHyps L U S N Q p v G θ B) (hUt : volume U ≠ ⊤) (hU0 : volume U ≠ 0)
    (hV1 : (volume U).toReal ≤ 1) {g : Vec d → Vec d} (hg2 : MemLp g 2 (volume.restrict U))
    (hDL : MemLp (fun x => effFlux P (g x)) 2 (volume.restrict U)) :
    vectorHatNegativeSobolevNorm U
        (fun x => ∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x))) ≤
      ENNReal.ofReal (d * ((Real.sqrt (volume U).toReal)⁻¹ * (Λ ^ 2 *
        Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n))))) := by
  have hVpos : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  refine (vectorHatNegativeSobolevNorm_le_rms hU0 hUt (H.memLp_B hUt hDL)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [vectorRms_eq_inv_sqrt_mul]
  have h1 := sqrt_integral_sum_effFlux_le hK hP H hUt hg2
  have hv1 : (volume U).toReal ^ ((1 : ℝ) / d) ≤ 1 :=
    Real.rpow_le_one hVpos.le hV1 (by positivity)
  have hW0 : 0 ≤ (Real.sqrt (volume U).toReal)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (d : ℝ) * (volume U).toReal ^ ((1 : ℝ) / d) *
        ((Real.sqrt (volume U).toReal)⁻¹ * Real.sqrt (∫ x in U,
          euclideanSq (∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x)))))
      ≤ d * 1 * ((Real.sqrt (volume U).toReal)⁻¹ * (Λ ^ 2 *
          Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv1 hd0) (mul_le_mul_of_nonneg_left h1 hW0)
          (mul_nonneg hW0 (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

omit [NeZero d] in
/-- The normalized `L²(U)` norm of the corrector `w - u`. -/
private theorem scalarRms_cutoff_le (H : CoreHyps L U S N Q p v G θ B) {u w : Vec d → ℝ}
    (hw : ∀ x, w x = u x + ∑ n ∈ S, θ n x * (v n x - dot (p n) x)) :
    scalarRms volume U (fun x => w x - u x) ≤
      (Real.sqrt (volume U).toReal)⁻¹ * (Real.sqrt N *
        Real.sqrt (∑ n ∈ S, ∫ x in Q n, (v n x - dot (p n) x) ^ 2)) := by
  rw [scalarRms_eq_inv_sqrt_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
  refine Real.sqrt_le_sqrt ?_
  have hint : ∫ x in U, (w x - u x) ^ 2 ≤ ∫ x in U, (N : ℝ) *
      ∑ n ∈ S, (Q n).indicator (fun y => (v n y - dot (p n) y) ^ 2) x :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (H.integrable_indicator.const_mul _) (Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [hw x, add_sub_cancel_left]
        exact H.sq_sum_cutoff_le x)
  rw [integral_const_mul] at hint
  exact hint.trans (mul_le_mul_of_nonneg_left H.integral_indicator_le (Nat.cast_nonneg N))

/-- The final real inequality collecting the five error terms. -/
private theorem final_estimate {Λ B W D v1 sN sNd s2N s2dN sD sCP t1 t2 t3 t4 t5 : ℝ}
    (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) (hW : 0 ≤ W) (hD : 0 ≤ D) (hv1 : v1 ≤ 1)
    (hsN : 0 ≤ sN) (hsNd : 0 ≤ sNd) (hs2N : 0 ≤ s2N) (hs2dN : 0 ≤ s2dN) (hsD : 0 ≤ sD)
    (hsCP : 0 ≤ sCP) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (h4 : 0 ≤ t4) (h5 : 0 ≤ t5)
    {c₀ κ c1 c2 c4 : ℝ} (hc₀ : c₀ = 2 * (1 + Λ) ^ 2) (hκ : κ = D * (2 + Λ) * (2 * c₀))
    (hc1 : c1 = D * sN + κ * sNd) (hc2 : c2 = κ + D * (1 + Λ) * Λ ^ 2 + D * Λ ^ 2)
    (hc4 : c4 = D * (1 + Λ) * (s2N * ((1 + sD) * sCP + 1)) + s2dN * (2 + sD)) :
    D * (W * (sN * t1)) + D * v1 * ((1 + Λ) * (W * (2 * c₀ * (t3 + t2 + sNd * B * t1 + t5) +
      Λ ^ 2 * t2 + (s2N * B * ((1 + sD) * B * sCP + 1)) * t4)) +
        W * (2 * c₀ * (t3 + t2 + sNd * B * t1 + t5))) +
      (s2dN * W * ((1 + sD) * B + 1) * t4 + D * (W * (Λ ^ 2 * t2))) ≤
      (c1 + c2 + κ + c4 + κ + 1) * W * (1 + B) ^ 2 * (t1 + t2 + t3 + t4 + t5) := by
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + B) ^ 2 := ⟨_, rfl⟩
  rw [← hM]
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hBM : B ≤ M := by rw [hM]; nlinarith
  have hBB : B * B ≤ M := by rw [hM]; nlinarith
  have hc₀n : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hκn : 0 ≤ κ := by rw [hκ]; positivity
  have hc1n : 0 ≤ c1 := by rw [hc1]; positivity
  have hc2n : 0 ≤ c2 := by rw [hc2]; positivity
  have hc4n : 0 ≤ c4 := by rw [hc4]; positivity
  have hWM : ∀ t, 0 ≤ t → W * t ≤ W * M * t := fun t ht => by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 hW) ht
    linarith
  have hX0 : 0 ≤ (1 + Λ) * (W * (2 * c₀ * (t3 + t2 + sNd * B * t1 + t5) +
      Λ ^ 2 * t2 + (s2N * B * ((1 + sD) * B * sCP + 1)) * t4)) +
        W * (2 * c₀ * (t3 + t2 + sNd * B * t1 + t5)) := by positivity
  have hv : D * v1 * ((1 + Λ) * (W * (2 * c₀ * (t3 + t2 + sNd * B * t1 + t5) +
      Λ ^ 2 * t2 + (s2N * B * ((1 + sD) * B * sCP + 1)) * t4)) +
        W * (2 * c₀ * (t3 + t2 + sNd * B * t1 + t5))) ≤
      D * ((1 + Λ) * (W * (2 * c₀ * (t3 + t2 + sNd * B * t1 + t5) +
      Λ ^ 2 * t2 + (s2N * B * ((1 + sD) * B * sCP + 1)) * t4)) +
        W * (2 * c₀ * (t3 + t2 + sNd * B * t1 + t5))) := by
    generalize hXX : (1 + Λ) * (W * (2 * c₀ * (t3 + t2 + sNd * B * t1 + t5) +
      Λ ^ 2 * t2 + (s2N * B * ((1 + sD) * B * sCP + 1)) * t4)) +
        W * (2 * c₀ * (t3 + t2 + sNd * B * t1 + t5)) = X at hX0 ⊢
    calc D * v1 * X = v1 * (D * X) := by ring
      _ ≤ 1 * (D * X) := mul_le_mul_of_nonneg_right hv1 (mul_nonneg hD hX0)
      _ = D * X := one_mul _
  have hK2 : s2N * B * ((1 + sD) * B * sCP + 1) ≤ s2N * ((1 + sD) * sCP + 1) * M := by
    have h0 : (1 + sD) * sCP * (B * B) ≤ (1 + sD) * sCP * M :=
      mul_le_mul_of_nonneg_left hBB (by positivity)
    have h' : B * ((1 + sD) * B * sCP + 1) ≤ ((1 + sD) * sCP + 1) * M := by linarith
    calc s2N * B * ((1 + sD) * B * sCP + 1) = s2N * (B * ((1 + sD) * B * sCP + 1)) := by ring
      _ ≤ s2N * (((1 + sD) * sCP + 1) * M) := mul_le_mul_of_nonneg_left h' hs2N
      _ = _ := by ring
  have e3 : (1 + sD) * B + 1 ≤ (2 + sD) * M := by
    have := mul_le_mul_of_nonneg_left hBM hsD
    linarith
  have f1 : D * sN * (W * t1) ≤ D * sN * (W * M * t1) :=
    mul_le_mul_of_nonneg_left (hWM t1 h1) (by positivity)
  have f2 : κ * (W * t2) ≤ κ * (W * M * t2) := mul_le_mul_of_nonneg_left (hWM t2 h2) hκn
  have f3 : κ * (W * t3) ≤ κ * (W * M * t3) := mul_le_mul_of_nonneg_left (hWM t3 h3) hκn
  have f5 : κ * (W * t5) ≤ κ * (W * M * t5) := mul_le_mul_of_nonneg_left (hWM t5 h5) hκn
  have f4 : κ * sNd * (W * (B * t1)) ≤ κ * sNd * (W * (M * t1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hBM h1) hW) (by positivity)
  have f6 : D * (1 + Λ) * Λ ^ 2 * (W * t2) ≤ D * (1 + Λ) * Λ ^ 2 * (W * M * t2) :=
    mul_le_mul_of_nonneg_left (hWM t2 h2) (by positivity)
  have f7 : D * Λ ^ 2 * (W * t2) ≤ D * Λ ^ 2 * (W * M * t2) :=
    mul_le_mul_of_nonneg_left (hWM t2 h2) (by positivity)
  have f8 : D * (1 + Λ) * W * (s2N * B * ((1 + sD) * B * sCP + 1) * t4) ≤
      D * (1 + Λ) * W * (s2N * ((1 + sD) * sCP + 1) * M * t4) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2 h4) (by positivity)
  have f9 : s2dN * W * (((1 + sD) * B + 1) * t4) ≤ s2dN * W * ((2 + sD) * M * t4) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 h4) (by positivity)
  have g1 : c1 * (W * M * t1) ≤ (c1 + c2 + κ + c4 + κ + 1) * (W * M * t1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have g2 : c2 * (W * M * t2) ≤ (c1 + c2 + κ + c4 + κ + 1) * (W * M * t2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have g3 : κ * (W * M * t3) ≤ (c1 + c2 + κ + c4 + κ + 1) * (W * M * t3) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have g4 : c4 * (W * M * t4) ≤ (c1 + c2 + κ + c4 + κ + 1) * (W * M * t4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have g5 : κ * (W * M * t5) ≤ (c1 + c2 + κ + c4 + κ + 1) * (W * M * t5) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  subst hc1 hc2 hc4 hκ
  linarith [hv, f1, f2, f3, f4, f5, f6, f7, f8, f9, g1, g2, g3, g4, g5]

end Assembly3

/-- **The deterministic core of the two-scale estimate** (Theorem 11.10, Steps 4–8). Let `u^ε`
solve the equation of `L` in `U` and `u` the homogenized equation, and let `(vₙ, Gₙ)` be minimizers
on bounded convex patches `Qₙ` with slope `pₙ`, `θₙ` smooth cutoffs with compact support in
`Qₙ ∩ U` and `Σₙ θₙ ≤ 1`, of overlap at most `N`, with `|∇θₙ| ≤ B`, `|∇²θₙ| ≤ B²` and
`|Qₙ|^{-1/d} ≤ B`, and `bₙ` bounds of the `Ĥ⁻¹(Qₙ)` norms of `D_pL(Gₙ, ·) - D L̄(pₙ)`. Then the
`Ĥ⁻¹(U)` norms of `∇u^ε - ∇u` and `D_pL(∇u^ε, ·) - D L̄(∇u)` are at most `C |U|^{-1/2} (1 + B)²`
times the sum of the five square roots: the correctors, the Hölder term `Σₙ θₙ |∇u - pₙ|²`, the
overlap term `Σₙ Σₘ θₙ θₘ |Gₘ - Gₙ|²`, the patch flux norms `Σₙ |Qₙ| bₙ²`, and the boundary layer
term. The constant depends only on `d`, `Λ` and `N`. -/
theorem exists_twoScale_core_le [NeZero d] (Λ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 1 ≤ K → ∀ (P : Measure (Lagrangian d Λ K)),
      LagrangianLawHypotheses P → ∀ (L : Lagrangian d Λ K) (U : Set (Vec d)), IsOpen U →
      U ⊆ triadicCube d 0 → volume U ≠ 0 →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - u x) (fun x => gε x - g x) → H1 U u g →
      HasWeakDivergence U (fun x => L.flux (gε x) x) (fun _ => 0) →
      HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
      ∀ {ι : Type} (S : Finset ι) (Q : ι → Set (Vec d)),
      (∀ n ∈ S, PDE.IsOpenBoundedConvexDomain (Q n)) →
      ∀ (p : ι → Vec d) (v : ι → Vec d → ℝ) (G : ι → Vec d → Vec d),
      (∀ n ∈ S, L.IsMinimizer (Q n) (p n) (v n) (G n)) →
      ∀ (θ : ι → Vec d → ℝ), (∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n)) →
      (∀ n ∈ S, HasCompactSupport (θ n)) → (∀ n ∈ S, tsupport (θ n) ⊆ Q n ∩ U) →
      (∀ n ∈ S, ∀ x, 0 ≤ θ n x) → (∀ x, ∑ n ∈ S, θ n x ≤ 1) →
      ∀ (B : ℝ), 0 ≤ B →
      (∀ n ∈ S, ∀ i x, |coordinateDerivative i (θ n) x| ≤ B) →
      (∀ n ∈ S, ∀ i j x, |coordinateDerivative j (coordinateDerivative i (θ n)) x| ≤ B ^ 2) →
      (∀ n ∈ S, (volume (Q n)).toReal ^ ((-1 : ℝ) / d) ≤ B) →
      (∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ N) →
      ∀ (b : ι → ℝ), (∀ n ∈ S, 0 ≤ b n) →
      (∀ n ∈ S, vectorHatNegativeSobolevNorm (Q n)
        (fun x => L.flux (G n x) x - effFlux P (p n)) ≤ ENNReal.ofReal (b n)) →
      vectorHatNegativeSobolevNorm U (fun x => gε x - g x) +
          vectorHatNegativeSobolevNorm U (fun x => L.flux (gε x) x - effFlux P (g x)) ≤
        ENNReal.ofReal (C * (volume U).toReal ^ ((-1 : ℝ) / 2) * (1 + B) ^ 2 *
          (Real.sqrt (∑ n ∈ S, ∫ x in Q n, (v n x - dot (p n) x) ^ 2) +
            Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n)) +
            Real.sqrt (∫ x in U, ∑ n ∈ S, ∑ m ∈ S,
              θ n x * θ m x * euclideanSq (G m x - G n x)) +
            Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2) +
            Real.sqrt (∫ x in U, (1 - ∑ n ∈ S, θ n x) ^ 2 *
              (K + euclideanNorm (effFlux P 0) + euclideanNorm (g x) +
                ∑ n ∈ S, θ n x * (euclideanNorm (G n x) + euclideanNorm (p n))) ^ 2))) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rcases lt_or_ge Λ 0 with hΛneg | hΛ
  · refine ⟨1, one_pos, ?_⟩
    intro K _ P _ L
    exact absurd (nonneg_of_lagrangian L hd) (not_le.2 hΛneg)
  obtain ⟨CP, hCP0, hCP⟩ := exists_integral_sq_le_of_H01 (d := d)
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 2 * (1 + Λ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = d * (2 + Λ) * (2 * c₀) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = d * Real.sqrt N + κ * Real.sqrt (N * d) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = κ + d * (1 + Λ) * Λ ^ 2 + d * Λ ^ 2 := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c : ℝ, c = d * (1 + Λ) * (Real.sqrt (2 * N) *
      ((1 + Real.sqrt d) * Real.sqrt CP + 1)) + Real.sqrt (2 * d * N) * (2 + Real.sqrt d) :=
    ⟨_, rfl⟩
  have hc₀n : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hκn : 0 ≤ κ := by rw [hκ]; positivity
  have hc1n : 0 ≤ c1 := by rw [hc1]; positivity
  have hc2n : 0 ≤ c2 := by rw [hc2]; positivity
  have hc4n : 0 ≤ c4 := by rw [hc4]; positivity
  refine ⟨c1 + c2 + κ + c4 + κ + 1, by linarith, ?_⟩
  intro K hK P hP L U hUo hUc hU0 uε u gε g hdiff hu hsolε hsolg ι S Q hQ p v G hv θ hθs hθc
    hθQ hθ0 hθsum B hB0 hB1 hB2 hBQ hN b hb0 hb
  -- the volume of `U`
  have hUt : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_triadicCube_ne_top d 0) (measure_mono hUc)
  have hVpos : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hV1 : (volume U).toReal ≤ 1 := by
    have h := measureReal_mono hUc (volume_triadicCube_ne_top d 0)
    rw [volumeReal_triadicCube, pow_zero, one_pow, measureReal_def] at h
    exact h
  have hv1 : (volume U).toReal ^ ((1 : ℝ) / d) ≤ 1 :=
    Real.rpow_le_one hVpos.le hV1 (by positivity)
  have hv1n : 0 ≤ (volume U).toReal ^ ((1 : ℝ) / d) := Real.rpow_nonneg hVpos.le _
  have hWr : (volume U).toReal ^ ((-1 : ℝ) / 2) = (Real.sqrt (volume U).toReal)⁻¹ := by
    rw [show ((-1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hVpos.le, ← Real.sqrt_eq_rpow]
  obtain ⟨W, hW⟩ : ∃ W, W = (Real.sqrt (volume U).toReal)⁻¹ := ⟨_, rfl⟩
  rw [hWr, ← hW]
  have hW0 : 0 ≤ W := by rw [hW]; exact inv_nonneg.2 (Real.sqrt_nonneg _)
  have hWW : W * W = ((volume U).toReal)⁻¹ := by
    rw [hW, ← mul_inv, Real.mul_self_sqrt hVpos.le]
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  -- facts on `g` and the effective flux
  have hg2 : MemLp g 2 (volume.restrict U) := hu.2.1
  have hcont : Continuous (effFlux P) := continuous_gradient_effLagrangian hK hP
  have hLip : ∀ q q' : Vec d, euclideanNorm (effFlux P q - effFlux P q') ≤
      Λ ^ 2 * euclideanNorm (q - q') := fun q q' => euclideanNorm_effFlux_sub_le_mul hK hP q' q
  have hDL : MemLp (fun x => effFlux P (g x)) 2 (volume.restrict U) := by
    refine memLp_of_euclideanNorm_le (a := euclideanNorm (effFlux P 0)) (b := Λ ^ 2)
      (hcont.comp_aestronglyMeasurable hg2.aestronglyMeasurable) hg2 fun x => ?_
    have h := hLip (g x) 0
    rw [sub_zero] at h
    have h2 := euclideanNorm_add_le (effFlux P 0) (effFlux P (g x) - effFlux P 0)
    have e : effFlux P 0 + (effFlux P (g x) - effFlux P 0) = effFlux P (g x) := by abel
    rw [e] at h2
    linarith
  have hgε2 : MemLp gε 2 (volume.restrict U) := by
    have e : gε = (fun x => gε x - g x) + g := by
      funext x
      simp
    rw [e]
    exact hdiff.2.1.add hg2
  -- the two-scale expansion
  obtain ⟨hw1, hwu⟩ := H1.add_finsetSum_cutoff_mul hUo hu S hQ hθs hθc hθQ
    (φ := fun n x => v n x - dot (p n) x) (Dφ := fun n x => G n x - p n)
    (fun n hn => (hv n hn).1.h1)
  obtain ⟨w, hwd⟩ : ∃ w : Vec d → ℝ,
      w = fun x => u x + ∑ n ∈ S, θ n x * (v n x - dot (p n) x) := ⟨_, rfl⟩
  obtain ⟨gw, hgwd⟩ : ∃ gw : Vec d → Vec d, gw = fun x => g x + ∑ n ∈ S,
      (θ n x • (G n x - p n) + (v n x - dot (p n) x) • gradient (θ n) x) := ⟨_, rfl⟩
  have hw1' : H1 U w gw := by
    rw [hwd, hgwd]
    exact hw1
  have hwu' : H01 U (fun x => w x - u x) (fun x => gw x - g x) := by
    rw [hwd, hgwd]
    exact hwu
  have hgw2 : MemLp gw 2 (volume.restrict U) := hw1'.2.1
  have hεw : H01 U (fun x => uε x - w x) (fun x => gε x - gw x) :=
    (hdiff.sub hwu').congr (fun x => by ring) (fun x => by abel)
  have hb0' : ∀ n ∈ S, 0 ≤ b n := hb0
  obtain H : CoreHyps L U S N Q p v G θ B :=
    ⟨hQ, hv, hθs, hθc, hθQ, hθ0, hθsum, hB0, hB1, hB2, hBQ, hN⟩
  obtain ⟨t1, ht1⟩ : ∃ t, t = Real.sqrt (∑ n ∈ S, ∫ x in Q n, (v n x - dot (p n) x) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, t = Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n)) :=
    ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ t, t = Real.sqrt (∫ x in U, ∑ n ∈ S, ∑ m ∈ S,
      θ n x * θ m x * euclideanSq (G m x - G n x)) := ⟨_, rfl⟩
  obtain ⟨t4, ht4⟩ : ∃ t, t = Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2) := ⟨_, rfl⟩
  obtain ⟨t5, ht5⟩ : ∃ t, t = Real.sqrt (∫ x in U, (1 - ∑ n ∈ S, θ n x) ^ 2 *
      (K + euclideanNorm (effFlux P 0) + euclideanNorm (g x) +
        ∑ n ∈ S, θ n x * (euclideanNorm (G n x) + euclideanNorm (p n))) ^ 2) := ⟨_, rfl⟩
  have h1n : 0 ≤ t1 := by rw [ht1]; exact Real.sqrt_nonneg _
  have h2n : 0 ≤ t2 := by rw [ht2]; exact Real.sqrt_nonneg _
  have h3n : 0 ≤ t3 := by rw [ht3]; exact Real.sqrt_nonneg _
  have h4n : 0 ≤ t4 := by rw [ht4]; exact Real.sqrt_nonneg _
  have h5n : 0 ≤ t5 := by rw [ht5]; exact Real.sqrt_nonneg _
  rw [← ht1, ← ht2, ← ht3, ← ht4, ← ht5]
  have hcore := sqrt_integral_flux_sub_le hΛ hK hP H hUt hg2 (gw := gw)
    (fun x => by rw [hgwd])
  rw [← ht1, ← ht2, ← ht3, ← ht5, ← hc₀] at hcore
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = 2 * c₀ * (t3 + t2 + Real.sqrt (N * d) * B * t1 + t5) :=
    ⟨_, rfl⟩
  have hcc0 : 0 ≤ cc := by rw [hcc]; positivity
  have hcore' : Real.sqrt (∫ x in U, euclideanSq (L.flux (gw x) x -
        (∑ n ∈ S, θ n x • L.flux (G n x) x + (1 - ∑ n ∈ S, θ n x) • effFlux P (g x)))) ≤
      cc := by rw [hcc]; exact hcore
  have hpair := fun (χ : Vec d → ℝ) (h : Vec d → Vec d) (hχ : H01 U χ h) =>
    abs_setAverage_flux_dot_le hK hP H hUo hUt hU0 hg2 hDL hgw2 hsolg hb0' hb
      hCP0 (fun χ h hχ => hCP U hUo hUc χ h hχ) hcore' χ h hχ
  have hbb : ∀ (χ : Vec d → ℝ) (h : Vec d → Vec d), H01 U χ h →
      |⨍ x in U, dot (L.flux (gw x) x) (h x)| ≤
        (W * (cc + Λ ^ 2 * t2 + (Real.sqrt (2 * N) * B *
          ((1 + Real.sqrt d) * B * Real.sqrt CP + 1)) * t4)) * vectorRms volume U h := by
    intro χ h hχ
    have := hpair χ h hχ
    rw [← ht2, ← ht4, ← hW] at this
    exact this
  have hbn : 0 ≤ W * (cc + Λ ^ 2 * t2 + (Real.sqrt (2 * N) * B *
      ((1 + Real.sqrt d) * B * Real.sqrt CP + 1)) * t4) := by positivity
  have ha : scalarRms volume U (fun x => w x - u x) ≤ W * (Real.sqrt N * t1) := by
    have := scalarRms_cutoff_le H (u := u) (w := w) (fun x => by rw [hwd])
    rw [← ht1, ← hW] at this
    exact this
  have hc : vectorRms volume U (fun x => L.flux (gw x) x -
      (∑ n ∈ S, θ n x • L.flux (G n x) x + (1 - ∑ n ∈ S, θ n x) • effFlux P (g x))) ≤
        W * cc := by
    rw [vectorRms_eq_inv_sqrt_mul, ← hW]
    exact mul_le_mul_of_nonneg_left hcore' hW0
  have hred := vectorHat_sub_add_flux_sub_le_of_twoScale L P hU0 hUt hεw hwu' hgε2 hgw2
    (H.memLp_combination hUt hDL) hDL hsolε ha hbn hbb hc
  rw [abs_of_nonneg hΛ] at hred
  have hHA := vectorHat_sum_flux_le H hUo hUt hU0 hV1 hb0' hb
  have hHB := vectorHat_sum_effFlux_le hK hP H hUt hU0 hV1 hg2 hDL
  rw [← ht4, ← hW] at hHA
  rw [← ht2, ← hW] at hHB
  have hΦeq : (fun x => (∑ n ∈ S, θ n x • L.flux (G n x) x +
      (1 - ∑ n ∈ S, θ n x) • effFlux P (g x)) - effFlux P (g x)) =
      fun x => (∑ n ∈ S, θ n x • (L.flux (G n x) x - effFlux P (p n))) +
        ∑ n ∈ S, θ n x • (effFlux P (p n) - effFlux P (g x)) := by
    funext x
    rw [flux_combination_eq S θ G p g L P x]
    abel
  have hHA0 : 0 ≤ Real.sqrt (2 * d * N) * W * ((1 + Real.sqrt d) * B + 1) * t4 := by positivity
  have hHB0 : 0 ≤ (d : ℝ) * (W * (Λ ^ 2 * t2)) := by positivity
  have hHΦ : vectorHatNegativeSobolevNorm U (fun x => (∑ n ∈ S, θ n x • L.flux (G n x) x +
      (1 - ∑ n ∈ S, θ n x) • effFlux P (g x)) - effFlux P (g x)) ≤
      ENNReal.ofReal (Real.sqrt (2 * d * N) * W * ((1 + Real.sqrt d) * B + 1) * t4 +
        (d : ℝ) * (W * (Λ ^ 2 * t2))) := by
    rw [hΦeq, ENNReal.ofReal_add hHA0 hHB0]
    exact (vectorHatNegativeSobolevNorm_add_le (H.memLp_A P) (H.memLp_B hUt hDL)).trans
      (add_le_add hHA hHB)
  have hX0 : 0 ≤ (d : ℝ) * (W * (Real.sqrt N * t1)) + d * (volume U).toReal ^ ((1 : ℝ) / d) *
      ((1 + Λ) * (W * (cc + Λ ^ 2 * t2 + (Real.sqrt (2 * N) * B *
        ((1 + Real.sqrt d) * B * Real.sqrt CP + 1)) * t4)) + W * cc) := by positivity
  have hfin := final_estimate (D := d) (v1 := (volume U).toReal ^ ((1 : ℝ) / d)) hΛ hB0 hW0
    (Nat.cast_nonneg d) hv1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h1n h2n h3n h4n h5n
    hc₀ hκ hc1 hc2 hc4
  subst hcc
  calc _ ≤ _ := hred
    _ ≤ _ := add_le_add le_rfl hHΦ
    _ = _ := (ENNReal.ofReal_add hX0 (add_nonneg hHA0 hHB0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

end QSH
