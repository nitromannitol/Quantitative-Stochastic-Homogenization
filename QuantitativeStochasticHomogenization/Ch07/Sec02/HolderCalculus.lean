import QuantitativeStochasticHomogenization.AppB.DefinitionB1

/-!
# Hölder calculus for the `C^{1,γ}` construction of Lemma 7.15

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 7.15 (the choice of the `C^{1,γ}` domain `Ũ`). The construction of `Ũ` (a defining
function built from charts and a partition of unity, a push-in, a smooth maximum and level-set
charts) uses elementary facts on Hölder continuous functions that the library does not have:
`HolderOnWith` appears only in `AppB/DefinitionB1.lean`, and Mathlib has `HolderWith.add` but no
version on a set. This module collects them.

Contents:
* constructors from `nndist`/`dist` bounds, congruence on a set, constants;
* sums, differences, negation, scalar multiples, finite sums;
* products `f • g` of bounded Hölder functions, inverses of functions bounded below, quotients;
* compositions with Lipschitz maps and with continuous linear maps (on both sides);
* Lipschitz functions are `r`-Hölder on bounded sets for `r ≤ 1`; Hölder functions are bounded on
  bounded sets;
* `iteratedFDeriv ℝ 1` versus `fderiv`, and `IsCkAlphaOn 1 α` in terms of `fderiv`;
* `IsCkAlphaOn 1 α` on open sets: sums, differences, constant multiples, finite sums, constants,
  linear maps, precomposition with a continuous linear map, products with a `C²` function of
  compact support.

Everything is in the namespace `QSH.HolderCalculus`.
-/

open Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace QSH.HolderCalculus

/-! ## Hölder bounds in pseudo-metric spaces -/

section Metric

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A Hölder bound stated with `nndist`. -/
theorem holderOnWith_of_nndist_le {f : X → Y} {C r : ℝ≥0} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, nndist (f x) (f y) ≤ C * nndist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact h x hx y hy

/-- A Hölder bound stated with `dist`. -/
theorem holderOnWith_of_dist_le {f : X → Y} {C r : ℝ≥0} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s :=
  holderOnWith_of_nndist_le fun x hx y hy => by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, coe_nndist]
    exact h x hx y hy

/-- Hölder continuity on `s` depends only on the values on `s`. -/
theorem holderOnWith_congr {f g : X → Y} {C r : ℝ≥0} {s : Set X} (h : EqOn f g s) :
    HolderOnWith C r f s ↔ HolderOnWith C r g s := by
  constructor
  · intro hf x hx y hy
    rw [← h hx, ← h hy]
    exact hf x hx y hy
  · intro hg x hx y hy
    rw [h hx, h hy]
    exact hg x hx y hy

/-- Constants are Hölder with every constant and exponent. -/
theorem holderOnWith_const {C r : ℝ≥0} {s : Set X} (c : Y) :
    HolderOnWith C r (fun _ => c) s :=
  fun _ _ _ _ => by simp

/-- A bounded set has bounded extended distances. -/
theorem exists_edist_le_of_isBounded {s : Set X} (hs : Bornology.IsBounded s) :
    ∃ D : ℝ≥0, ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hs
  exact ⟨D.toNNReal, fun x hx y hy => by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hD hx hy)⟩

/-- On a set of extended diameter at most `D`, a `K`-Lipschitz function is `r`-Hölder for
`r ≤ 1`, with constant `K D^{1-r}`. -/
theorem holderOnWith_of_lipschitzOnWith {f : X → Y} {K D r : ℝ≥0} {s : Set X}
    (hf : LipschitzOnWith K f s) (hs : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D) (hr : r ≤ 1) :
    HolderOnWith (K * D ^ ((1 : ℝ) - r)) r f s := by
  simpa only [NNReal.coe_one] using hf.holderOnWith.of_le hs hr

/-- On a bounded set, a Lipschitz function is `r`-Hölder for every `r ≤ 1`. -/
theorem exists_holderOnWith_of_lipschitzOnWith {f : X → Y} {K r : ℝ≥0} {s : Set X}
    (hf : LipschitzOnWith K f s) (hs : Bornology.IsBounded s) (hr : r ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C r f s := by
  obtain ⟨D, hD⟩ := exists_edist_le_of_isBounded hs
  exact ⟨_, holderOnWith_of_lipschitzOnWith hf hD hr⟩

/-- On a bounded set, an `r`-Hölder function is `r'`-Hölder for every `r' ≤ r`. -/
theorem exists_holderOnWith_of_le {f : X → Y} {C r r' : ℝ≥0} {s : Set X}
    (hf : HolderOnWith C r f s) (hs : Bornology.IsBounded s) (hr : r' ≤ r) :
    ∃ C' : ℝ≥0, HolderOnWith C' r' f s := by
  obtain ⟨D, hD⟩ := exists_edist_le_of_isBounded hs
  exact ⟨_, hf.of_le hD hr⟩

/-- A Lipschitz map after a Hölder map: the exponent is kept. -/
theorem holderOnWith_lipschitz_comp {g : Y → Z} {f : X → Y} {K C r : ℝ≥0} {s : Set X}
    {t : Set Y} (hg : LipschitzOnWith K g t) (hf : HolderOnWith C r f s) (hst : MapsTo f s t) :
    HolderOnWith (K * C) r (g ∘ f) s := by
  simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using hg.holderOnWith.comp hf hst

/-- A Hölder map after a Lipschitz map: the exponent is kept. -/
theorem holderOnWith_comp_lipschitz {g : Y → Z} {f : X → Y} {K C r : ℝ≥0} {s : Set X}
    {t : Set Y} (hg : HolderOnWith C r g t) (hf : LipschitzOnWith K f s) (hst : MapsTo f s t) :
    HolderOnWith (C * K ^ (r : ℝ)) r (g ∘ f) s := by
  simpa only [mul_one] using hg.comp hf.holderOnWith hst

end Metric

/-! ## Hölder bounds for vector-valued functions -/

section Normed

variable {X : Type*} [PseudoMetricSpace X]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ F] in
/-- A Hölder function on a bounded set is bounded there. -/
theorem exists_norm_le_of_holderOnWith {f : X → F} {C r : ℝ≥0} {s : Set X}
    (hf : HolderOnWith C r f s) (hs : Bornology.IsBounded s) :
    ∃ M : ℝ≥0, ∀ x ∈ s, ‖f x‖ ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun _ hx => by simp at hx⟩
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hs
  refine ⟨‖f x₀‖₊ + C * D.toNNReal ^ (r : ℝ), fun x hx => ?_⟩
  have h1 : dist (f x) (f x₀) ≤ C * (D.toNNReal : ℝ) ^ (r : ℝ) :=
    hf.dist_le_of_le hx hx₀ ((hD hx hx₀).trans (Real.le_coe_toNNReal D))
  have h2 : ‖f x‖ - ‖f x₀‖ ≤ dist (f x) (f x₀) := by
    rw [dist_eq_norm (f x) (f x₀)]
    exact norm_sub_norm_le _ _
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow, coe_nnnorm]
  linarith

omit [NormedSpace ℝ F] in
/-- Sum of two Hölder functions with the same exponent. -/
theorem holderOnWith_add {f g : X → F} {Cf Cg r : ℝ≥0} {s : Set X}
    (hf : HolderOnWith Cf r f s) (hg : HolderOnWith Cg r g s) :
    HolderOnWith (Cf + Cg) r (fun x => f x + g x) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    show dist (f x + g x) (f y + g y) ≤ _
    calc dist (f x + g x) (f y + g y) ≤ dist (f x) (f y) + dist (g x) (g y) :=
          dist_add_add_le _ _ _ _
      _ ≤ Cf * dist x y ^ (r : ℝ) + Cg * dist x y ^ (r : ℝ) :=
          add_le_add (hf.dist_le hx hy) (hg.dist_le hx hy)
      _ = ((Cf + Cg : ℝ≥0) : ℝ) * dist x y ^ (r : ℝ) := by push_cast; ring

omit [NormedSpace ℝ F] in
/-- Difference of two Hölder functions with the same exponent. -/
theorem holderOnWith_sub {f g : X → F} {Cf Cg r : ℝ≥0} {s : Set X}
    (hf : HolderOnWith Cf r f s) (hg : HolderOnWith Cg r g s) :
    HolderOnWith (Cf + Cg) r (fun x => f x - g x) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    show dist (f x - g x) (f y - g y) ≤ _
    calc dist (f x - g x) (f y - g y) ≤ dist (f x) (f y) + dist (g x) (g y) :=
          dist_sub_sub_le _ _ _ _
      _ ≤ Cf * dist x y ^ (r : ℝ) + Cg * dist x y ^ (r : ℝ) :=
          add_le_add (hf.dist_le hx hy) (hg.dist_le hx hy)
      _ = ((Cf + Cg : ℝ≥0) : ℝ) * dist x y ^ (r : ℝ) := by push_cast; ring

omit [NormedSpace ℝ F] in
/-- Negation keeps the Hölder constant. -/
theorem holderOnWith_neg {f : X → F} {C r : ℝ≥0} {s : Set X} (hf : HolderOnWith C r f s) :
    HolderOnWith C r (fun x => -f x) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    show dist (-f x) (-f y) ≤ _
    rw [dist_neg_neg]
    exact hf.dist_le hx hy

/-- A constant multiple of a Hölder function. -/
theorem holderOnWith_const_smul (c : ℝ) {f : X → F} {C r : ℝ≥0} {s : Set X}
    (hf : HolderOnWith C r f s) : HolderOnWith (‖c‖₊ * C) r (fun x => c • f x) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    show dist (c • f x) (c • f y) ≤ _
    rw [dist_smul₀, NNReal.coe_mul, coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.dist_le hx hy) (norm_nonneg c)

omit [NormedSpace ℝ F] in
/-- A finite sum of Hölder functions with the same exponent. -/
theorem holderOnWith_sum {ι : Type*} (t : Finset ι) {f : ι → X → F} {C : ι → ℝ≥0} {r : ℝ≥0}
    {s : Set X} (h : ∀ i ∈ t, HolderOnWith (C i) r (f i) s) :
    HolderOnWith (∑ i ∈ t, C i) r (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using holderOnWith_const (C := 0) (r := r) (s := s) (0 : F)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact holderOnWith_add (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Product of a bounded Hölder scalar function and a bounded Hölder vector function:
`|f g(x) - f g(y)| ≤ |f(x) - f(y)| |g(x)| + |f(y)| |g(x) - g(y)|`. -/
theorem holderOnWith_smul {f : X → ℝ} {g : X → F} {Cf Cg Mf Mg r : ℝ≥0} {s : Set X}
    (hf : HolderOnWith Cf r f s) (hg : HolderOnWith Cg r g s)
    (hfb : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hgb : ∀ x ∈ s, ‖g x‖ ≤ Mg) :
    HolderOnWith (Cf * Mg + Mf * Cg) r (fun x => f x • g x) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    have hd : 0 ≤ dist x y ^ (r : ℝ) := Real.rpow_nonneg dist_nonneg _
    have h1 : ‖f x - f y‖ ≤ Cf * dist x y ^ (r : ℝ) := by
      rw [← dist_eq_norm]
      exact hf.dist_le hx hy
    have h2 : ‖g x - g y‖ ≤ Cg * dist x y ^ (r : ℝ) := by
      rw [← dist_eq_norm]
      exact hg.dist_le hx hy
    have key : f x • g x - f y • g y = (f x - f y) • g x + f y • (g x - g y) := by
      rw [sub_smul, smul_sub]
      abel
    show dist (f x • g x) (f y • g y) ≤ _
    rw [dist_eq_norm (f x • g x) (f y • g y), key]
    calc ‖(f x - f y) • g x + f y • (g x - g y)‖
        ≤ ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))
      _ ≤ Cf * dist x y ^ (r : ℝ) * Mg + Mf * (Cg * dist x y ^ (r : ℝ)) :=
          add_le_add (mul_le_mul h1 (hgb x hx) (norm_nonneg _) (mul_nonneg Cf.coe_nonneg hd))
            (mul_le_mul (hfb y hy) h2 (norm_nonneg _) Mf.coe_nonneg)
      _ = ((Cf * Mg + Mf * Cg : ℝ≥0) : ℝ) * dist x y ^ (r : ℝ) := by push_cast; ring

/-- Product of two bounded real Hölder functions. -/
theorem holderOnWith_mul {f g : X → ℝ} {Cf Cg Mf Mg r : ℝ≥0} {s : Set X}
    (hf : HolderOnWith Cf r f s) (hg : HolderOnWith Cg r g s)
    (hfb : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hgb : ∀ x ∈ s, ‖g x‖ ≤ Mg) :
    HolderOnWith (Cf * Mg + Mf * Cg) r (fun x => f x * g x) s :=
  holderOnWith_smul hf hg hfb hgb

/-- The inverse of a Hölder function bounded below by `m > 0` in absolute value:
`|1/a - 1/b| = |a - b| / (|a| |b|) ≤ |a - b| / m²`. -/
theorem holderOnWith_inv {f : X → ℝ} {C r m : ℝ≥0} {s : Set X} (hm : 0 < m)
    (hf : HolderOnWith C r f s) (hfm : ∀ x ∈ s, (m : ℝ) ≤ |f x|) :
    HolderOnWith (C / (m * m)) r (fun x => (f x)⁻¹) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    have hm' : (0 : ℝ) < m := NNReal.coe_pos.2 hm
    have hx' := hfm x hx
    have hy' := hfm y hy
    have hfx : f x ≠ 0 := fun h => by
      rw [h, abs_zero] at hx'
      linarith
    have hfy : f y ≠ 0 := fun h => by
      rw [h, abs_zero] at hy'
      linarith
    have hpos : (0 : ℝ) < m * m := mul_pos hm' hm'
    have hprod : (m : ℝ) * m ≤ |f x| * |f y| := mul_le_mul hx' hy' hm'.le (abs_nonneg _)
    have h1 : |f x - f y| ≤ C * dist x y ^ (r : ℝ) := by
      rw [← Real.dist_eq]
      exact hf.dist_le hx hy
    have hd : 0 ≤ (C : ℝ) / (m * m) * dist x y ^ (r : ℝ) :=
      mul_nonneg (div_nonneg C.coe_nonneg hpos.le) (Real.rpow_nonneg dist_nonneg _)
    show dist (f x)⁻¹ (f y)⁻¹ ≤ _
    rw [Real.dist_eq, inv_sub_inv hfx hfy, abs_div, abs_mul, abs_sub_comm,
      div_le_iff₀ (hpos.trans_le hprod), NNReal.coe_div, NNReal.coe_mul]
    calc |f x - f y| ≤ C * dist x y ^ (r : ℝ) := h1
      _ = (C : ℝ) / (m * m) * (m * m) * dist x y ^ (r : ℝ) := by
          rw [div_mul_cancel₀ _ hpos.ne']
      _ = (C : ℝ) / (m * m) * dist x y ^ (r : ℝ) * (m * m) := by ring
      _ ≤ (C : ℝ) / (m * m) * dist x y ^ (r : ℝ) * (|f x| * |f y|) :=
          mul_le_mul_of_nonneg_left hprod hd

/-- Quotient of a bounded Hölder vector function by a Hölder function bounded below by `m > 0`
in absolute value. -/
theorem holderOnWith_inv_smul {f : X → ℝ} {g : X → F} {Cf Cg Mg r m : ℝ≥0} {s : Set X}
    (hm : 0 < m) (hf : HolderOnWith Cf r f s) (hg : HolderOnWith Cg r g s)
    (hfm : ∀ x ∈ s, (m : ℝ) ≤ |f x|) (hgb : ∀ x ∈ s, ‖g x‖ ≤ Mg) :
    HolderOnWith (Cf / (m * m) * Mg + m⁻¹ * Cg) r (fun x => (f x)⁻¹ • g x) s :=
  holderOnWith_smul (holderOnWith_inv hm hf hfm) hg (fun x hx => by
    rw [NNReal.coe_inv, norm_inv, Real.norm_eq_abs]
    exact inv_anti₀ (NNReal.coe_pos.2 hm) (hfm x hx)) hgb

/-- A continuous linear map after a Hölder function. -/
theorem holderOnWith_clm_apply (L : F →L[ℝ] G) {f : X → F} {C r : ℝ≥0} {s : Set X}
    (hf : HolderOnWith C r f s) : HolderOnWith (‖L‖₊ * C) r (fun x => L (f x)) s := by
  have hL : LipschitzOnWith ‖L‖₊ L (univ : Set F) := fun x _ y _ => L.lipschitzWith x y
  exact holderOnWith_lipschitz_comp hL hf (fun _ _ => mem_univ _)

/-- A Hölder function after a continuous linear map, on the preimage. -/
theorem holderOnWith_comp_clm {Y : Type*} [PseudoMetricSpace Y] (L : E →L[ℝ] F) {g : F → Y}
    {C r : ℝ≥0} {t : Set F} (hg : HolderOnWith C r g t) :
    HolderOnWith (C * ‖L‖₊ ^ (r : ℝ)) r (fun x => g (L x)) (L ⁻¹' t) := by
  have hL : LipschitzOnWith ‖L‖₊ L (L ⁻¹' t) := fun x _ y _ => L.lipschitzWith x y
  exact holderOnWith_comp_lipschitz hg hL (fun _ hx => hx)

/-- Composition on the right with a fixed continuous linear map, for operator-valued
functions: `‖(A x - A y) ∘ L‖ ≤ ‖A x - A y‖ ‖L‖`. -/
theorem holderOnWith_clm_comp_right (L : E →L[ℝ] F) {A : X → F →L[ℝ] G} {C r : ℝ≥0}
    {s : Set X} (hA : HolderOnWith C r A s) :
    HolderOnWith (C * ‖L‖₊) r (fun x => (A x).comp L) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    show dist ((A x).comp L) ((A y).comp L) ≤ _
    rw [dist_eq_norm ((A x).comp L) ((A y).comp L), ← ContinuousLinearMap.sub_comp]
    have h1 : ‖A x - A y‖ ≤ C * dist x y ^ (r : ℝ) := by
      rw [← dist_eq_norm]
      exact hA.dist_le hx hy
    calc ‖(A x - A y).comp L‖ ≤ ‖A x - A y‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * dist x y ^ (r : ℝ) * ‖L‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ((C * ‖L‖₊ : ℝ≥0) : ℝ) * dist x y ^ (r : ℝ) := by push_cast; ring

end Normed

/-! ## The first derivative: `iteratedFDeriv ℝ 1` versus `fderiv` -/

section FirstDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The first iterated derivative is `fderiv` up to the isometry
`continuousMultilinearCurryFin1`. -/
theorem iteratedFDeriv_one_eq_curryFin1_comp (f : E → F) :
    iteratedFDeriv ℝ 1 f = (continuousMultilinearCurryFin1 ℝ E F).symm ∘ fderiv ℝ f := by
  ext x m
  simp

/-- Hölder bounds for `iteratedFDeriv ℝ 1 f` and for `fderiv ℝ f` are the same. -/
theorem holderOnWith_iteratedFDeriv_one_iff {f : E → F} {C r : ℝ≥0} {s : Set E} :
    HolderOnWith C r (iteratedFDeriv ℝ 1 f) s ↔ HolderOnWith C r (fderiv ℝ f) s := by
  have hiso : Isometry (continuousMultilinearCurryFin1 ℝ E F).symm :=
    (continuousMultilinearCurryFin1 ℝ E F).symm.isometry
  rw [iteratedFDeriv_one_eq_curryFin1_comp]
  simp only [HolderOnWith, Function.comp_apply, hiso.edist_eq]

/-- `C^{1,α}` regularity on a set in terms of `fderiv`. -/
theorem isCkAlphaOn_one_iff {f : E → ℝ} {α : ℝ≥0} {s : Set E} :
    IsCkAlphaOn 1 α f s ↔ ContDiffOn ℝ 1 f s ∧ ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ f) s := by
  simp only [IsCkAlphaOn, Nat.cast_one, holderOnWith_iteratedFDeriv_one_iff]

/-- `C^{k,α}` regularity passes to subsets. -/
theorem isCkAlphaOn_mono {k : ℕ} {α : ℝ≥0} {f : E → ℝ} {s t : Set E}
    (h : IsCkAlphaOn k α f s) (hts : t ⊆ s) : IsCkAlphaOn k α f t :=
  ⟨h.1.mono hts, h.2.imp fun _ hC => hC.mono hts⟩

/-- A `C¹` function on an open set is differentiable at each of its points. -/
theorem differentiableAt_of_contDiffOn_one {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) {x : E} (hx : x ∈ s) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn one_ne_zero x hx).differentiableAt (hs.mem_nhds hx)

end FirstDerivative

/-! ## `C^{1,α}` calculus on open sets -/

section CkAlpha

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Constants are `C^{1,α}`. -/
theorem isCkAlphaOn_one_const {α : ℝ≥0} {s : Set E} (c : ℝ) :
    IsCkAlphaOn 1 α (fun _ : E => c) s := by
  rw [isCkAlphaOn_one_iff]
  refine ⟨contDiffOn_const, 0, ?_⟩
  refine (holderOnWith_congr ?_).2 (holderOnWith_const (0 : E →L[ℝ] ℝ))
  intro x _
  simp

/-- Continuous linear functionals are `C^{1,α}`. -/
theorem isCkAlphaOn_one_clm {α : ℝ≥0} {s : Set E} (ℓ : E →L[ℝ] ℝ) : IsCkAlphaOn 1 α ℓ s := by
  rw [isCkAlphaOn_one_iff]
  refine ⟨ℓ.contDiff.contDiffOn, 0, ?_⟩
  refine (holderOnWith_congr ?_).2 (holderOnWith_const ℓ)
  intro x _
  exact ℓ.fderiv

/-- Sums of `C^{1,α}` functions on an open set. -/
theorem isCkAlphaOn_one_add {f g : E → ℝ} {α : ℝ≥0} {s : Set E} (hs : IsOpen s)
    (hf : IsCkAlphaOn 1 α f s) (hg : IsCkAlphaOn 1 α g s) :
    IsCkAlphaOn 1 α (fun x => f x + g x) s := by
  rw [isCkAlphaOn_one_iff] at hf hg ⊢
  obtain ⟨hf1, Cf, hCf⟩ := hf
  obtain ⟨hg1, Cg, hCg⟩ := hg
  refine ⟨hf1.add hg1, Cf + Cg, ?_⟩
  refine (holderOnWith_congr ?_).2 (holderOnWith_add hCf hCg)
  intro x hx
  exact fderiv_add (differentiableAt_of_contDiffOn_one hs hf1 hx)
    (differentiableAt_of_contDiffOn_one hs hg1 hx)

/-- Differences of `C^{1,α}` functions on an open set. -/
theorem isCkAlphaOn_one_sub {f g : E → ℝ} {α : ℝ≥0} {s : Set E} (hs : IsOpen s)
    (hf : IsCkAlphaOn 1 α f s) (hg : IsCkAlphaOn 1 α g s) :
    IsCkAlphaOn 1 α (fun x => f x - g x) s := by
  rw [isCkAlphaOn_one_iff] at hf hg ⊢
  obtain ⟨hf1, Cf, hCf⟩ := hf
  obtain ⟨hg1, Cg, hCg⟩ := hg
  refine ⟨hf1.sub hg1, Cf + Cg, ?_⟩
  refine (holderOnWith_congr ?_).2 (holderOnWith_sub hCf hCg)
  intro x hx
  exact fderiv_sub (differentiableAt_of_contDiffOn_one hs hf1 hx)
    (differentiableAt_of_contDiffOn_one hs hg1 hx)

/-- Constant multiples of a `C^{1,α}` function on an open set. -/
theorem isCkAlphaOn_one_const_mul {f : E → ℝ} {α : ℝ≥0} {s : Set E} (hs : IsOpen s) (c : ℝ)
    (hf : IsCkAlphaOn 1 α f s) : IsCkAlphaOn 1 α (fun x => c * f x) s := by
  rw [isCkAlphaOn_one_iff] at hf ⊢
  obtain ⟨hf1, Cf, hCf⟩ := hf
  refine ⟨contDiffOn_const.mul hf1, ‖c‖₊ * Cf, ?_⟩
  refine (holderOnWith_congr ?_).2 (holderOnWith_const_smul c hCf)
  intro x hx
  exact fderiv_const_mul (differentiableAt_of_contDiffOn_one hs hf1 hx) c

/-- Finite sums of `C^{1,α}` functions on an open set. -/
theorem isCkAlphaOn_one_sum {ι : Type*} (t : Finset ι) {f : ι → E → ℝ} {α : ℝ≥0} {s : Set E}
    (hs : IsOpen s) (h : ∀ i ∈ t, IsCkAlphaOn 1 α (f i) s) :
    IsCkAlphaOn 1 α (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isCkAlphaOn_one_const (α := α) (s := s) 0
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact isCkAlphaOn_one_add hs (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Precomposition with a continuous linear map: `(g ∘ L)' (x) = g'(L x) ∘ L`, Hölder with
constant `C ‖L‖^{1+α}` on the preimage of an open set. -/
theorem isCkAlphaOn_one_comp_clm {g : F → ℝ} {α : ℝ≥0} {t : Set F} (ht : IsOpen t)
    (hg : IsCkAlphaOn 1 α g t) (L : E →L[ℝ] F) :
    IsCkAlphaOn 1 α (fun x => g (L x)) (L ⁻¹' t) := by
  rw [isCkAlphaOn_one_iff] at hg ⊢
  obtain ⟨hg1, C, hC⟩ := hg
  refine ⟨hg1.comp L.contDiff.contDiffOn (fun x hx => hx), C * ‖L‖₊ ^ (α : ℝ) * ‖L‖₊, ?_⟩
  refine (holderOnWith_congr ?_).2 (holderOnWith_clm_comp_right L (holderOnWith_comp_clm L hC))
  intro x hx
  exact ((differentiableAt_of_contDiffOn_one ht hg1 hx).hasFDerivAt.comp x
    L.hasFDerivAt).fderiv

/-- On an open, convex, bounded set a `C^{1,α}` function is `α`-Hölder (`α ≤ 1`): its derivative
is bounded, so it is Lipschitz by the mean value inequality. -/
theorem exists_holderOnWith_of_isCkAlphaOn_one {ρ : E → ℝ} {α : ℝ≥0} {s : Set E}
    (hs : IsOpen s) (hsc : Convex ℝ s) (hsb : Bornology.IsBounded s) (hα : α ≤ 1)
    (hρ : IsCkAlphaOn 1 α ρ s) : ∃ C : ℝ≥0, HolderOnWith C α ρ s := by
  rw [isCkAlphaOn_one_iff] at hρ
  obtain ⟨hρ1, C, hC⟩ := hρ
  obtain ⟨M, hM⟩ := exists_norm_le_of_holderOnWith hC hsb
  have hL : LipschitzOnWith M ρ s := hsc.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx => differentiableAt_of_contDiffOn_one hs hρ1 hx)
    (fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact hM x hx)
  exact exists_holderOnWith_of_lipschitzOnWith hL hsb hα

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A continuous function of compact support is bounded. -/
theorem exists_norm_le_of_hasCompactSupport {f : E → F} (hf : HasCompactSupport f)
    (hc : Continuous f) : ∃ M : ℝ≥0, ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hf.exists_bound_of_continuous hc
  exact ⟨C.toNNReal, fun x => (hC x).trans (Real.le_coe_toNNReal C)⟩

/-- A `C²` function of compact support and its derivative are bounded and Lipschitz. -/
theorem exists_bounds_of_contDiff_two {χ : E → F} (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) :
    ∃ M M' L L' : ℝ≥0, (∀ x, ‖χ x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ χ x‖ ≤ M') ∧
      LipschitzWith L χ ∧ LipschitzWith L' (fderiv ℝ χ) := by
  have h1 : ContDiff ℝ 1 χ := hχ.of_le one_le_two
  have h1' : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right one_add_one_eq_two.le
  obtain ⟨M, hM⟩ := exists_norm_le_of_hasCompactSupport hχc h1.continuous
  obtain ⟨M', hM'⟩ := exists_norm_le_of_hasCompactSupport (hχc.fderiv ℝ) h1'.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχc h1 one_ne_zero
  obtain ⟨L', hL'⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport (hχc.fderiv ℝ) h1' one_ne_zero
  exact ⟨M, M', L, L', hM, hM', hL, hL'⟩

/-- A `C²` function of compact support is `C^{1,α}` on every bounded set (`α ≤ 1`). -/
theorem isCkAlphaOn_one_of_contDiff_two {χ : E → ℝ} {α : ℝ≥0} {s : Set E}
    (hsb : Bornology.IsBounded s) (hα : α ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) : IsCkAlphaOn 1 α χ s := by
  rw [isCkAlphaOn_one_iff]
  obtain ⟨-, -, -, L', -, -, -, hL'⟩ := exists_bounds_of_contDiff_two hχ hχc
  have hL's : LipschitzOnWith L' (fderiv ℝ χ) s := fun x _ y _ => hL' x y
  exact ⟨(hχ.of_le one_le_two).contDiffOn, exists_holderOnWith_of_lipschitzOnWith hL's hsb hα⟩

/-- Product with a `C²` function of compact support, on an open bounded set where `ρ` is
`C^{1,α}` and `α`-Hölder: `(χ ρ)' = χ ρ' + ρ χ'`, and each term is a product of bounded Hölder
functions (`χ` and `χ'` are Lipschitz, hence `α`-Hölder on the bounded set). -/
theorem isCkAlphaOn_one_mul_of_contDiff_two {χ ρ : E → ℝ} {α : ℝ≥0} {s : Set E}
    (hs : IsOpen s) (hsb : Bornology.IsBounded s) (hα : α ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) (hρ : IsCkAlphaOn 1 α ρ s)
    (hρα : ∃ C : ℝ≥0, HolderOnWith C α ρ s) :
    IsCkAlphaOn 1 α (fun x => χ x * ρ x) s := by
  rw [isCkAlphaOn_one_iff] at hρ ⊢
  obtain ⟨hρ1, Cρ', hρ'⟩ := hρ
  obtain ⟨Cρ, hρC⟩ := hρα
  obtain ⟨Mχ, Mχ', Lχ, Lχ', hMχ, hMχ', hLχ, hLχ'⟩ := exists_bounds_of_contDiff_two hχ hχc
  obtain ⟨Mρ, hMρ⟩ := exists_norm_le_of_holderOnWith hρC hsb
  obtain ⟨Mρ', hMρ'⟩ := exists_norm_le_of_holderOnWith hρ' hsb
  have hLχs : LipschitzOnWith Lχ χ s := fun x _ y _ => hLχ x y
  have hLχs' : LipschitzOnWith Lχ' (fderiv ℝ χ) s := fun x _ y _ => hLχ' x y
  obtain ⟨Kχ, hKχ⟩ := exists_holderOnWith_of_lipschitzOnWith hLχs hsb hα
  obtain ⟨Kχ', hKχ'⟩ := exists_holderOnWith_of_lipschitzOnWith hLχs' hsb hα
  have h1 := holderOnWith_smul hKχ hρ' (fun x _ => hMχ x) hMρ'
  have h2 := holderOnWith_smul hρC hKχ' hMρ (fun x _ => hMχ' x)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le one_le_two
  refine ⟨hχ1.contDiffOn.mul hρ1, _, (holderOnWith_congr ?_).2 (holderOnWith_add h1 h2)⟩
  intro x hx
  exact fderiv_mul (hχ1.differentiable one_ne_zero x)
    (differentiableAt_of_contDiffOn_one hs hρ1 hx)

end CkAlpha

end QSH.HolderCalculus
