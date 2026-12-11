import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Cells
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Local
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step1
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma917Of
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526RiemannSum

/-!
# Lemma 9.10, Step 2: the sizes of the cube sums

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2, AKM.txt 22786-22810: the sums over the cubes
`z + r□₀`, `z ∈ rℤ^d`, of the squares of the `L¹(z + r□₀)` norms are bounded by `r^d` times the
square of the `L²(ℝ^d)` norm ("`= O_σ(CKt^{…} s^{−1/2} r^{d/2} ‖Φ(…)‖_{L²(ℝ^d)})`"), and
`exp(−C⁻¹t^ε)` is smaller than any power of `t`.

* `sq_setIntegral_latticeCell_le`, `sum_sq_setIntegral_latticeCell_le`: Cauchy–Schwarz on a cell
  and the sum over the cells, `∑_j (∫_{cell j} f)² ⩽ L^d ∫ f²`.
* `integral_sq_exp_neg_euclideanSq_sub`: the `L²` norm of a Gaussian.
* `exists_rpow_mul_exp_neg_le`: `t^N exp(−x t^ε) ⩽ C` for `t ⩾ 1`.
* `measurable_localizedInner_l910`: the inner integral `W` with a jointly measurable kernel and the
  measurable version of the coefficients is jointly measurable.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Nat

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Cauchy–Schwarz on the cells -/

/-- `(∫_{cell} f)² ⩽ L^d ∫_{cell} f²`. -/
theorem sq_setIntegral_latticeCell_le {L : ℝ} (hL : 0 < L) (j : LatticeIndex d) {f : Vec d → ℝ}
    (hf : IntegrableOn f (latticeCell L j)) (hf2 : IntegrableOn (fun z => f z ^ 2) (latticeCell L j)) :
    (∫ z in latticeCell L j, f z) ^ 2 ≤ L ^ d * ∫ z in latticeCell L j, f z ^ 2 := by
  set S := latticeCell L j
  set V : ℝ := L ^ d with hV
  have hV0 : 0 < V := by positivity
  have hvol : volume.real S = V := by
    rw [Measure.real, volume_latticeCell hL j, ENNReal.toReal_ofReal hV0.le]
  set m : ℝ := (∫ z in S, f z) / V
  have hfin : IntegrableOn (fun _ : Vec d => m ^ 2) S := by
    refine integrableOn_const ?_
    rw [volume_latticeCell hL j]; exact ENNReal.ofReal_ne_top
  have h0 : 0 ≤ ∫ z in S, (f z - m) ^ 2 := integral_nonneg fun z => sq_nonneg _
  have e : ∫ z in S, (f z - m) ^ 2 = (∫ z in S, f z ^ 2) - 2 * m * (∫ z in S, f z) + m ^ 2 * V := by
    have hexp : (fun z => (f z - m) ^ 2) = fun z => (f z ^ 2 - 2 * m * f z) + m ^ 2 := by
      funext z; ring
    have h1 : IntegrableOn (fun z => f z ^ 2 - 2 * m * f z) S := hf2.sub (hf.const_mul (2 * m))
    rw [hexp, integral_add h1 hfin, integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul,
      setIntegral_const, hvol, smul_eq_mul, mul_comm V]
  rw [e] at h0
  have : (∫ z in S, f z) = m * V := by simp only [m]; field_simp
  rw [this] at h0 ⊢
  nlinarith

/-- `∑_{j ∈ F} (∫_{cell L j} f)² ⩽ L^d ∫ f²`. -/
theorem sum_sq_setIntegral_latticeCell_le {L : ℝ} (hL : 0 < L) {f : Vec d → ℝ} (hf : Integrable f)
    (hf2 : Integrable fun z => f z ^ 2) (F : Finset (LatticeIndex d)) :
    ∑ j ∈ F, (∫ z in latticeCell L j, f z) ^ 2 ≤ L ^ d * ∫ z, f z ^ 2 := by
  have hs := hasSum_setIntegral_latticeCell hL hf2
  calc ∑ j ∈ F, (∫ z in latticeCell L j, f z) ^ 2
      ≤ ∑ j ∈ F, L ^ d * ∫ z in latticeCell L j, f z ^ 2 := Finset.sum_le_sum fun j _ =>
        sq_setIntegral_latticeCell_le hL j hf.integrableOn hf2.integrableOn
    _ = L ^ d * ∑ j ∈ F, ∫ z in latticeCell L j, f z ^ 2 := by rw [Finset.mul_sum]
    _ ≤ L ^ d * ∫ z, f z ^ 2 := by
        gcongr
        exact sum_le_hasSum F (fun j _ => setIntegral_nonneg (measurableSet_latticeCell L j)
          fun z _ => sq_nonneg _) hs

/-! ## Gaussians -/

/-- `∫ (exp(−a|z − y|²/(4T)))² dz = (4π(T/(2a)))^{d/2}`, and the square is integrable. -/
theorem integral_sq_exp_neg_euclideanSq_sub {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (y : Vec d) :
    Integrable (fun z : Vec d => Real.exp (-a * euclideanSq (z - y) / (4 * T)) ^ 2) ∧
      ∫ z : Vec d, Real.exp (-a * euclideanSq (z - y) / (4 * T)) ^ 2 =
        (4 * Real.pi * (T / (2 * a))) ^ ((d : ℝ) / 2) := by
  have e : (fun z : Vec d => Real.exp (-a * euclideanSq (z - y) / (4 * T)) ^ 2) =
      fun z => Real.exp (-(2 * a) * euclideanSq (z - y) / (4 * T)) := by
    funext z
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  exact Lemma917.integral_exp_neg_euclideanSq_sub (by positivity) hT y

/-- `exp(−a|z − y|²/(4T))` is integrable, with integral `(4π(T/a))^{d/2}`. -/
theorem integral_exp_neg_euclideanSq_sub_l910 {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (y : Vec d) :
    Integrable (fun z : Vec d => Real.exp (-a * euclideanSq (z - y) / (4 * T))) ∧
      ∫ z : Vec d, Real.exp (-a * euclideanSq (z - y) / (4 * T)) =
        (4 * Real.pi * (T / a)) ^ ((d : ℝ) / 2) :=
  Lemma917.integral_exp_neg_euclideanSq_sub ha hT y

/-! ## Exponentials against powers -/

/-- `t^N exp(−x t^ε) ⩽ C` for `t ⩾ 1` (`x, ε > 0`): `e^y ⩾ y^n/n!` with `nε ⩾ N`. -/
theorem exists_rpow_mul_exp_neg_le {x ε N : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → t ^ N * Real.exp (-(x * t ^ ε)) ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_ge (N / ε)
  refine ⟨n ! / x ^ n + 1, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hy : 0 < x * t ^ ε := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x * t ^ ε) hy.le n
  have hNn : N ≤ n * ε := by rwa [div_le_iff₀ hε] at hn
  have h2 : t ^ N ≤ (t ^ ε) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hpos : 0 < (x * t ^ ε) ^ n := by positivity
  have h3 : Real.exp (-(x * t ^ ε)) ≤ n ! / (x * t ^ ε) ^ n := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h1
  calc t ^ N * Real.exp (-(x * t ^ ε)) ≤ (t ^ ε) ^ n * (n ! / (x * t ^ ε) ^ n) :=
        mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
    _ = n ! / x ^ n := by
        rw [mul_pow]
        have : (t ^ ε) ^ n ≠ 0 := by positivity
        field_simp
    _ ≤ n ! / x ^ n + 1 := by linarith

/-! ## Measurability of the inner integral -/

/-- The inner integral `∫ (A − ã(y))D(a, z, y)·∇P̄_A(s, x − y) dy`, with the measurable version `ã` of
the coefficients and a jointly measurable kernel `D`, is jointly measurable in `(z, a)`. -/
theorem measurable_localizedInner_l910 {D : CoefficientField d Λ → Vec d → Vec d → Vec d}
    (hD : Measurable fun p : CoefficientField d Λ × Vec d × Vec d => D p.1 p.2.1 p.2.2)
    (A : Mat d) {s : ℝ} (hs : 0 < s) (x : Vec d) :
    Measurable (fun p : Vec d × CoefficientField d Λ =>
      ∫ y, dot ((A - coefficientVersion p.2 y).mulVec (D p.2 p.1 y))
        (gradient (homogenizedHeatKernel A s) (x - y))) := by
  have hz : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => q.1.1) :=
    measurable_fst.comp measurable_fst
  have ha : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => q.1.2) :=
    measurable_snd.comp measurable_fst
  have hy : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => q.2) := measurable_snd
  have hV : ∀ i j : Fin d, Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
      coefficientVersionEntry i j q.1.2 q.2) := by
    intro i j
    have h1 := (measurable_coefficientVersionEntry (Λ := Λ) i j).comp (ha.prodMk hy)
    simpa only [Function.comp_def] using h1
  have hDy : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => D q.1.2 q.1.1 q.2) := by
    have h1 := hD.comp (ha.prodMk (hz.prodMk hy))
    simpa only [Function.comp_def] using h1
  have hG : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
      gradient (homogenizedHeatKernel A s) (x - q.2)) := by
    have h0 := measurable_gradient_homogenizedHeatKernel_comp (τ := fun _ => s)
      continuous_const (fun _ => hs) A
    have hxy : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => x - q.2) :=
      measurable_const.sub hy
    have h1 := h0.comp ((measurable_const : Measurable fun _ : (Vec d × CoefficientField d Λ) ×
      Vec d => (0 : ℝ)).prodMk hxy)
    simpa only [Function.comp_def] using h1
  have hF : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
      dot ((A - coefficientVersion q.1.2 q.2).mulVec (D q.1.2 q.1.1 q.2))
        (gradient (homogenizedHeatKernel A s) (x - q.2))) := by
    simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply, coefficientVersion,
      Matrix.of_apply]
    refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ ((measurable_pi_apply i).comp hG)
    refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ((measurable_pi_apply j).comp hDy)
    exact measurable_const.sub (hV i j)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- `u′(r, τ, ·) = −∫ g(y)·∇_yP_r(τ, ·, y) dy` with a jointly measurable kernel is jointly
measurable in `(z, a)`. -/
theorem measurable_semigroupSolution_of_kernel {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hDd : IsSemigroupDecayData P g G DxG DyG) {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {τ : ℝ} (hD : Measurable fun p : CoefficientField d Λ × Vec d × Vec d => DPr p.1 τ p.2.1 p.2.2) :
    Measurable (fun p : Vec d × CoefficientField d Λ => semigroupSolution g DPr p.2 τ p.1) := by
  have hg : Measurable (fun p : CoefficientField d Λ × Vec d => g p.1 p.2) := hDd.stationary.1
  have h1 : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => g q.1.2 q.2) :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => DPr q.1.2 τ q.1.1 q.2) :=
    hD.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hf : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
      dot (g q.1.2 q.2) (DPr q.1.2 τ q.1.1 q.2)) := by
    simp only [dot]
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp h1).mul ((measurable_pi_apply i).comp h2)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

end QSH
