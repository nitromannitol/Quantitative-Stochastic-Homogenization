import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements

/-!
# The norm (B.3) of `W^{s,p}(ℝ^d)` with weak derivatives as data

Armstrong-Kuusi-Mourrat, Appendix B, (B.1)-(B.3) (pp. 465–466). The library norm
`sobolevOnePlusNorm α` is (B.3) of `W^{1+α,p}(ℝ^d)` for `α ∈ (0, 1]`. Theorem 6.11 and Lemmas
6.13, 6.14, 7.18 are printed for `α ∈ (0, ∞)`; their `α > 1` forms need (B.3) for `s ≥ 2`
(`s ≥ 1` for Lemma 6.14). This file defines it, for a family of weak derivatives indexed by lists
of coordinates as in `sobolevNormOn`, and compares it with the norms of the `α ≤ 1` statements:

* `IsWeakDerivativeFamily U p k Dw`: weak derivatives up to order `k` in `L^p(U)`;
* `sobolevNormWeak s p Dw`: the norm (B.3);
* `eLpNorm_add_sobolevSeminorm_one_le_sobolevNormWeak`: `‖f‖_{W^{1,p}} ≤ ‖f‖_{W^{s,p}}`, `s ≥ 1`;
* `sobolevOnePlusNorm_one_le_sobolevNormWeak`: `‖u‖_{W^{2,p}} ≤ ‖u‖_{W^{s,p}}`, `s ≥ 2`.

Both comparisons hold with constant `1`, by the definition (B.3): the terms of the smaller norm
are among those of the larger one, the Euclidean length of a gradient being at most the sum of
the absolute values of its entries.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Weak derivatives up to order `k` in `L^p(U)`** (Definition B.2): `Dw w` is the weak derivative
`∂_{w₁} ⋯ ∂_{wₙ} (Dw [])` along the list `w` of coordinates (the head acts last), every `Dw w` with
`|w| ≤ k` is in `L^p(U)`, and for `|w| < k` each `Dw (i :: w)` is the weak `i`-th derivative of
`Dw w` in `U`. -/
def IsWeakDerivativeFamily (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ)
    (Dw : List (Fin d) → Vec d → ℝ) : Prop :=
  ∀ w : List (Fin d), w.length ≤ k →
    MemLp (Dw w) p (volume.restrict U) ∧
      (w.length < k → ∀ i : Fin d, HasWeakPartialDerivative U i (Dw w) (Dw (i :: w)))

/-- The gradient `(∂_k u)_k` of a family of weak derivatives. -/
def familyGradient (Dw : List (Fin d) → Vec d → ℝ) (x : Vec d) : Vec d := fun k => Dw [k] x

/-- The gradient `(∂_j ∂_k u)_j` of `∂_k u` in a family of weak derivatives. -/
def familyHessian (Dw : List (Fin d) → Vec d → ℝ) (k : Fin d) (x : Vec d) : Vec d :=
  fun j => Dw [j, k] x

/-- For `p > 1`, `1/p < 1` (`1/p = 0` for `p = ∞`). -/
theorem one_div_toReal_lt_one_of_one_lt {p : ℝ≥0∞} (hp : 1 < p) : 1 / p.toReal < 1 := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · simp
  · have h1 : 1 < p.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
      simpa using this
    rw [div_lt_one (by linarith)]
    exact h1

/-- **The norm (B.3) of `W^{s,p}(ℝ^d)`** (p. 466), `s > 0`, of a family `Dw` of weak
derivatives (`IsWeakDerivativeFamily Set.univ p ⌊s⌋₊ Dw`): with `k = ⌊s⌋`,
`∑_{j ≤ k} ∑_{|w| = j} ‖∂_w u‖_{L^p} + ∑_{|w| = k} [∂_w u]_{W^{s-k,p}}`, the seminorm (B.2) being
absent for `s ∈ ℕ`. Derivatives are indexed by lists, as in `sobolevNormOn`: each multi-index of
(B.3) is counted at most `j!` times, which changes the norm by a factor `C(s, d)` only. -/
def sobolevNormWeak (s : ℝ) (p : ℝ≥0∞) (Dw : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (⌊s⌋₊ + 1), ∑ w : Fin j → Fin d, eLpNorm (Dw (List.ofFn w)) p volume) +
    if s = (⌊s⌋₊ : ℝ) then 0 else
      ∑ w : Fin ⌊s⌋₊ → Fin d, fractionalSeminormOn (s - ⌊s⌋₊) p Set.univ (Dw (List.ofFn w))

theorem IsWeakDerivativeFamily.isW1p {U : Set (Vec d)} {p : ℝ≥0∞} {k : ℕ}
    {Dw : List (Fin d) → Vec d → ℝ} (h : IsWeakDerivativeFamily U p k Dw) (hk : 1 ≤ k) :
    IsW1p U p (Dw []) (familyGradient Dw) :=
  ⟨(h [] (by simp)).1,
    memLp_pi_iff.2 fun i => (h [i] (by simp; omega)).1,
    fun i => (h [] (by simp)).2 (by simp; omega) i⟩

theorem IsWeakDerivativeFamily.isW1p_gradient {U : Set (Vec d)} {p : ℝ≥0∞} {k : ℕ}
    {Dw : List (Fin d) → Vec d → ℝ} (h : IsWeakDerivativeFamily U p k Dw) (hk : 2 ≤ k)
    (i : Fin d) : IsW1p U p (fun x => familyGradient Dw x i) (familyHessian Dw i) :=
  ⟨(h [i] (by simp; omega)).1,
    memLp_pi_iff.2 fun j => (h [j, i] (by simpa using hk)).1,
    fun j => (h [i] (by simp; omega)).2 (by simp; omega) j⟩

/-! ## The comparisons -/

private theorem continuous_euclideanNorm_snw : Continuous fun x : Vec d => euclideanNorm x := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem euclideanNorm_le_sum_abs_snw (v : Vec d) : euclideanNorm v ≤ ∑ i, |v i| := by
  unfold euclideanNorm euclideanSq dot
  rw [show (∑ i, v i * v i) = ∑ i, |v i| ^ 2 from
    Finset.sum_congr rfl fun i _ => by rw [sq_abs, sq]]
  calc Real.sqrt (∑ i, |v i| ^ 2) ≤ Real.sqrt ((∑ i, |v i|) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _)
    _ = ∑ i, |v i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)

/-- `‖|f|‖_{L^p} ≤ ∑_i ‖f_i‖_{L^p}` for `p ≥ 1`. -/
private theorem eLpNorm_euclideanNorm_le_sum_snw {μ : Measure (Vec d)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Vec d → Vec d} (hf : ∀ i, AEStronglyMeasurable (fun x => f x i) μ) :
    eLpNorm (fun x => euclideanNorm (f x)) p μ ≤ ∑ i, eLpNorm (fun x => f x i) p μ := by
  have hfm : AEStronglyMeasurable (fun x => euclideanNorm (f x)) μ :=
    (continuous_euclideanNorm_snw.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun i => (hf i).aemeasurable)).aestronglyMeasurable
  calc eLpNorm (fun x => euclideanNorm (f x)) p μ
      ≤ eLpNorm (∑ i, fun x => ‖f x i‖) p μ := by
        refine eLpNorm_mono_real hfm fun x => ?_
        rw [Finset.sum_apply, Real.norm_of_nonneg
          (show 0 ≤ euclideanNorm (f x) from Real.sqrt_nonneg _)]
        simpa [Real.norm_eq_abs] using euclideanNorm_le_sum_abs_snw (f x)
    _ ≤ ∑ i, eLpNorm (fun x => ‖f x i‖) p μ := eLpNorm_sum_le hp
    _ = ∑ i, eLpNorm (fun x => f x i) p μ :=
        Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hf i)

private theorem sum_fin_zero_ofFn (Dw : List (Fin d) → Vec d → ℝ) (p : ℝ≥0∞) :
    ∑ w : Fin 0 → Fin d, eLpNorm (Dw (List.ofFn w)) p volume = eLpNorm (Dw []) p volume := by
  simp

private theorem sum_fin_one_ofFn (Dw : List (Fin d) → Vec d → ℝ) (p : ℝ≥0∞) :
    ∑ w : Fin 1 → Fin d, eLpNorm (Dw (List.ofFn w)) p volume =
      ∑ i, eLpNorm (Dw [i]) p volume :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun w => by
    simp [List.ofFn_succ, Equiv.funUnique]

private theorem sum_fin_two_ofFn (Dw : List (Fin d) → Vec d → ℝ) (p : ℝ≥0∞) :
    ∑ w : Fin 2 → Fin d, eLpNorm (Dw (List.ofFn w)) p volume =
      ∑ i, ∑ j, eLpNorm (Dw [i, j]) p volume :=
  (Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin d) _ (fun ij => eLpNorm (Dw [ij.1, ij.2]) p volume)
    fun w => by simp [List.ofFn_succ, piFinTwoEquiv]).trans (Fintype.sum_prod_type _)

private theorem two_terms_le_sum_range (T : ℕ → ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) :
    T 0 + T 1 ≤ ∑ j ∈ Finset.range (n + 1), T j :=
  calc T 0 + T 1 = ∑ j ∈ Finset.range 2, T j := by simp [Finset.sum_range_succ]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

private theorem three_terms_le_sum_range (T : ℕ → ℝ≥0∞) {n : ℕ} (hn : 2 ≤ n) :
    T 0 + T 1 + T 2 ≤ ∑ j ∈ Finset.range (n + 1), T j :=
  calc T 0 + T 1 + T 2 = ∑ j ∈ Finset.range 3, T j := by simp [Finset.sum_range_succ]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- `‖f‖_{W^{1,p}} ≤ ‖f‖_{W^{s,p}}` for `s ≥ 1`, constant `1`, in the form of the right side of
`lemma_6_14_statement` at `α = 1`. -/
theorem eLpNorm_add_sobolevSeminorm_one_le_sobolevNormWeak {p : ℝ≥0∞} (hp : 1 ≤ p) {s : ℝ}
    (hs : 1 ≤ s) {Dw : List (Fin d) → Vec d → ℝ}
    (h : IsWeakDerivativeFamily Set.univ p ⌊s⌋₊ Dw) :
    eLpNorm (Dw []) p volume + sobolevSeminorm 1 p Set.univ (Dw []) (familyGradient Dw) ≤
      sobolevNormWeak s p Dw := by
  have hk : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by exact_mod_cast hs)
  have hm : ∀ i : Fin d, AEStronglyMeasurable (fun x => familyGradient Dw x i) volume := by
    intro i
    have := (h [i] (by simp only [List.length_cons, List.length_nil]; omega)).1
    rw [Measure.restrict_univ] at this
    exact this.aestronglyMeasurable
  have hS : sobolevSeminorm 1 p Set.univ (Dw []) (familyGradient Dw) =
      eLpNorm (fun x => euclideanNorm (familyGradient Dw x)) p volume := by
    simp [sobolevSeminorm]
  rw [hS, sobolevNormWeak]
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (two_terms_le_sum_range
    (fun j => ∑ w : Fin j → Fin d, eLpNorm (Dw (List.ofFn w)) p volume) hk)
  rw [sum_fin_zero_ofFn, sum_fin_one_ofFn]
  exact add_le_add le_rfl (eLpNorm_euclideanNorm_le_sum_snw hp hm)

/-- `‖u‖_{W^{2,p}} ≤ ‖u‖_{W^{s,p}}` for `s ≥ 2`, constant `1`: the inequality the reduction of
the `α > 1` statements to `α = 1` uses (by the definition (B.3) of the norm). -/
theorem sobolevOnePlusNorm_one_le_sobolevNormWeak {p : ℝ≥0∞} (hp : 1 ≤ p) {s : ℝ} (hs : 2 ≤ s)
    {Dw : List (Fin d) → Vec d → ℝ} (h : IsWeakDerivativeFamily Set.univ p ⌊s⌋₊ Dw) :
    sobolevOnePlusNorm 1 p (Dw []) (familyGradient Dw) (familyHessian Dw) ≤
      sobolevNormWeak s p Dw := by
  have hk : 2 ≤ ⌊s⌋₊ := Nat.le_floor (by exact_mod_cast hs)
  have hm : ∀ k j : Fin d, AEStronglyMeasurable (fun x => familyHessian Dw k x j) volume := by
    intro k j
    have := (h [j, k] (by simp only [List.length_cons, List.length_nil]; omega)).1
    rw [Measure.restrict_univ] at this
    exact this.aestronglyMeasurable
  have hS : ∀ k, sobolevSeminorm 1 p Set.univ (fun x => familyGradient Dw x k)
      (familyHessian Dw k) = eLpNorm (fun x => euclideanNorm (familyHessian Dw k x)) p volume := by
    intro k
    simp [sobolevSeminorm]
  simp only [sobolevOnePlusNorm, hS]
  rw [sobolevNormWeak]
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (three_terms_le_sum_range
    (fun j => ∑ w : Fin j → Fin d, eLpNorm (Dw (List.ofFn w)) p volume) hk)
  rw [sum_fin_zero_ofFn, sum_fin_one_ofFn, sum_fin_two_ofFn, Finset.sum_comm]
  exact add_le_add le_rfl (Finset.sum_le_sum fun k _ => eLpNorm_euclideanNorm_le_sum_snw hp (hm k))

end QSH
