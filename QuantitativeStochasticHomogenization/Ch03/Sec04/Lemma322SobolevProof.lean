import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma322Sobolev
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma322SobolevStatement
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientDilation
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianTestExtension

/-!
# Lemma 3.22 for `ψ ∈ W^{k,p'}_loc`: the proof

Armstrong–Kuusi–Mourrat, Lemma 3.22 (AKM 7207-7262) in the printed class `ψ ∈ W^{k,p'}_loc(ℝ^d)`,
`lemma_3_22_sobolev : Lemma322SobolevStatement d`, by the printed proof, as main's `lemma_3_22`
(the form with `ψ` smooth), whose assembly it shares (`Lemma322.ofReal_abs_integral_le_of_pieces`:
the decomposition (3.105) and the sum over `m`). The ingredients for `ψ ∈ W^{k,p'}_loc`:

* the dilation `ψ(a ·)` of a `W^{k,q}_loc(ℝ^d)` function, with weak derivatives
  `l ↦ a^{|l|} g l (a ·)` (`Wkp.scaledFamily`), and the scaling of the rescaled norm of
  Definition B.2, `‖ψ(a ·)‖_{W̲^{k,q}(a⁻¹V)} = a^k ‖ψ‖_{W̲^{k,q}(V)}`
  (`wkpNormRescaled_scaledFamily`);
* the localization (Leibniz) bound
  `‖ψ χ‖_{W̲^{k,q}(B_τ)} ≤ C(d, k, M) Σ_l ‖ψ‖_{W̲^{k,q}(R_l)}` for `χ` living on `⋃ R_l ⊆ B₁`
  (`wkpNormRescaled_leibnizFamily_le`);
* the shell `t = 1` of (3.104) from the shells `t > 1` (a fill, as in `lemma_3_22`);
* the pairing of one dyadic piece with `f` on `B_{tr}` (`ofReal_abs_integral_piece_le`), through
  the density step `ofReal_abs_average_le_of_wkpNormRescaled_le` (a filled gap).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise

noncomputable section

namespace QSH

open Lemma322 Wkp

variable {d : ℕ}

/-! ### Dilations -/

/-- The weak derivatives `l ↦ a^{|l|} g l (a ·)` of the dilation `u(a ·)` of `u` with weak
derivatives `g`. -/
def Wkp.scaledFamily (a : ℝ) (g : List (Fin d) → Vec d → ℝ) (l : List (Fin d)) (x : Vec d) : ℝ :=
  a ^ l.length * g l (a • x)

private theorem locallyIntegrable_comp_smul {a : ℝ} (ha : a ≠ 0) {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (fun x => f (a • x)) volume := by
  have hcoe : ⇑(Homeomorph.smulOfNeZero a ha) = fun x : Vec d => a • x := rfl
  have hmap : Measure.map (Homeomorph.smulOfNeZero a ha) (volume : Measure (Vec d)) =
      ENNReal.ofReal |(a ^ d)⁻¹| • volume := by
    have := Measure.map_addHaar_smul (volume : Measure (Vec d)) ha
    rwa [Module.finrank_fin_fun, ← hcoe] at this
  have hf' : LocallyIntegrable f (Measure.map (Homeomorph.smulOfNeZero a ha) volume) := by
    rw [hmap]
    intro x
    obtain ⟨U, hU, hfU⟩ := hf x
    refine ⟨U, hU, ?_⟩
    rw [IntegrableOn, Measure.restrict_smul]
    exact hfU.smul_measure ENNReal.ofReal_ne_top
  exact (locallyIntegrable_map_homeomorph (Homeomorph.smulOfNeZero a ha)).1 hf'

/-- Dilation of a whole-space weak derivative: `∂_i (f(a ·)) = a (∂_i f)(a ·)`. -/
theorem HasWeakPartialDerivative.comp_smul_univ {a : ℝ} (ha : 0 < a) {i : Fin d}
    {f g : Vec d → ℝ} (h : HasWeakPartialDerivative univ i f g) :
    HasWeakPartialDerivative univ i (fun x => f (a • x)) (fun x => a * g (a • x)) := by
  obtain ⟨hf, hg, hibp⟩ := h
  rw [locallyIntegrableOn_univ] at hf hg
  refine ⟨locallyIntegrableOn_univ.2 (locallyIntegrable_comp_smul ha.ne' hf),
    locallyIntegrableOn_univ.2 ((locallyIntegrable_comp_smul ha.ne' hg).smul a), fun φ hφ => ?_⟩
  have ha0 : a ≠ 0 := ha.ne'
  set φ' : Vec d → ℝ := fun y => φ (a⁻¹ • y) with hφ'def
  have hφ' : IsSpatialTest univ φ' :=
    ⟨hφ.1.comp (contDiff_const_smul _), hφ.2.1.comp_smul (inv_ne_zero ha0), subset_univ _⟩
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hder : ∀ y, coordinateDerivative i φ (a⁻¹ • y) = a * coordinateDerivative i φ' y :=
    fun y => by
      rw [hφ'def, coordinateDerivative_comp_smul hdiff a⁻¹ i y, ← mul_assoc,
        mul_inv_cancel₀ ha0, one_mul]
  have h1 := hibp φ' hφ'
  simp only [Measure.restrict_univ] at h1 ⊢
  have hL := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun y => f y * coordinateDerivative i φ (a⁻¹ • y)) a
  have hR := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun y => a * g y * φ' y) a
  rw [Module.finrank_fin_fun, smul_eq_mul] at hL hR
  simp only [smul_smul, inv_mul_cancel₀ ha0, one_smul, hder] at hL
  simp only [hφ'def, smul_smul, inv_mul_cancel₀ ha0, one_smul] at hR
  have e1 : (fun y => f y * (a * coordinateDerivative i φ' y)) =
      fun y => a * (f y * coordinateDerivative i φ' y) := funext fun y => by ring
  have e2 : (fun y => a * g y * φ (a⁻¹ • y)) = fun y => a * (g y * φ' y) := funext fun y => by
    rw [hφ'def]
    ring
  rw [e1, integral_const_mul] at hL
  rw [e2, integral_const_mul] at hR
  rw [hL, hR, h1]
  ring

/-- Dilation in `W^{k,q}_loc(ℝ^d)`: `u(a ·)` has the weak derivatives `scaledFamily a g`. -/
theorem IsWkpLoc.comp_smul {q : ℝ≥0∞} {k : ℕ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hu : IsWkpLoc univ q k u g) {a : ℝ} (ha : 0 < a) :
    IsWkpLoc univ q k (fun x => u (a • x)) (scaledFamily a g) := by
  refine ⟨?_, fun l hl i => ?_, fun V _ hV l hl => ?_⟩
  · funext x
    simp [scaledFamily, hu.1]
  · have e : scaledFamily a g (i :: l) = fun x => a ^ l.length * (a * g (i :: l) (a • x)) :=
      funext fun x => by
        simp only [scaledFamily, List.length_cons, pow_succ]
        ring
    rw [e]
    exact hasWeakPartialDerivative_const_mul ((hu.2.1 l hl i).comp_smul_univ ha) _
  · have hK : IsCompact (a • V) := by
      rw [← image_smul]
      exact hV.image (continuous_const_smul a)
    have h := MemLp.comp_smul_restrict ha.ne' hV.isClosed.measurableSet
      (hu.2.2 _ (subset_univ _) hK l hl)
    exact h.const_mul (a ^ l.length)

/-- Dilation in `W^{k,q}(ℝ^d)`: `u(a ·)` has the weak derivatives `scaledFamily a g`. -/
theorem IsWkp.comp_smul {q : ℝ≥0∞} {k : ℕ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hu : IsWkp univ q k u g) {a : ℝ} (ha : 0 < a) :
    IsWkp univ q k (fun x => u (a • x)) (scaledFamily a g) where
  nil := by
    funext x
    simp [scaledFamily, hu.nil]
  memLp l hl := by
    have hf := hu.memLp l hl
    rw [← smul_set_univ₀ ha.ne'] at hf
    exact (MemLp.comp_smul_restrict ha.ne' MeasurableSet.univ hf).const_mul (a ^ l.length)
  weak l i hl := by
    have e : scaledFamily a g (i :: l) = fun x => a ^ l.length * (a * g (i :: l) (a • x)) :=
      funext fun x => by
        simp only [scaledFamily, List.length_cons, pow_succ]
        ring
    rw [e]
    exact hasWeakPartialDerivative_const_mul ((hu.weak l i hl).comp_smul_univ ha) _

/-- The weak derivatives of a `W^{k,q}_loc(ℝ^d)` function are a.e. strongly measurable (by the
compact exhaustion of `ℝ^d` by the closed sup-norm balls `Metric.closedBall 0 n`, not balls of the
book). -/
theorem IsWkpLoc.aestronglyMeasurable {q : ℝ≥0∞} {k : ℕ} {u : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hu : IsWkpLoc univ q k u g) {l : List (Fin d)}
    (hl : l.length ≤ k) : AEStronglyMeasurable (g l) volume := by
  rw [← Measure.restrict_univ (μ := (volume : Measure (Vec d))),
    ← Metric.iUnion_closedBall_nat (0 : Vec d)]
  exact aestronglyMeasurable_iUnion_iff.2 fun n =>
    (hu.2.2 _ (subset_univ _) (isCompact_closedBall _ _) l hl).aestronglyMeasurable

/-! ### The rescaled norm of Definition B.2: scaling and the terms -/

/-- Scaling of the rescaled norm: `‖u(a ·)‖_{W̲^{k,q}(a⁻¹V)} = a^k ‖u‖_{W̲^{k,q}(V)}`. -/
theorem wkpNormRescaled_scaledFamily (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) (k : ℕ) (q : ℝ≥0∞)
    {V : Set (Vec d)} (hV : volume V ≠ 0) {g : List (Fin d) → Vec d → ℝ}
    (hg : ∀ l : List (Fin d), l.length ≤ k → AEStronglyMeasurable (g l) volume) :
    wkpNormRescaled (a⁻¹ • V) q k (scaledFamily a g) =
      ENNReal.ofReal (a ^ (k : ℝ)) * wkpNormRescaled V q k g := by
  unfold wkpNormRescaled
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hc : 0 < a⁻¹ := inv_pos.2 ha
  have hD : scaledFamily a g (List.ofFn w) = fun x => a ^ j • g (List.ofFn w) (a⁻¹⁻¹ • x) := by
    funext x
    simp [scaledFamily, smul_eq_mul]
  have hmeas : AEStronglyMeasurable (g (List.ofFn w)) (PDE.normalizedVolumeOn V) :=
    ((hg _ (by simp [hjk])).restrict).smul_measure _
  have h2 := PDE.eLpMeanNormOn_const_smul_comp_inv_smul_smul_set hc (a ^ j) V q _ hmeas
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hvol : volume (a⁻¹ • V) ^ (((j : ℝ) - k) / d) =
      ENNReal.ofReal (a⁻¹ ^ ((j : ℝ) - k)) * volume V ^ (((j : ℝ) - k) / d) := by
    rw [lemma322_volume_smul_set hc, ENNReal.mul_rpow_of_ne_zero
      (ENNReal.ofReal_pos.2 (pow_pos hc d)).ne' hV, ENNReal.ofReal_rpow_of_pos (pow_pos hc d),
      ← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_div_cancel₀ _ hd']
  have hreal : a⁻¹ ^ ((j : ℝ) - k) * a ^ j = a ^ (k : ℝ) := by
    rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_natCast, ← Real.rpow_add ha]
    congr 1
    ring
  rw [hD, h2, hvol, Real.enorm_eq_ofReal (by positivity), ← hreal,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- One term of the rescaled norm: `‖g l‖_{L̲^q(R)} ≤ |R|^{(k-|l|)/d} ‖g‖_{W̲^{k,q}(R)}`. -/
theorem eLpMeanNormOn_le_wkpNormRescaled {k : ℕ} (q : ℝ≥0∞) {R : Set (Vec d)}
    (hR0 : volume R ≠ 0) (hRt : volume R ≠ ⊤) (g : List (Fin d) → Vec d → ℝ)
    {l : List (Fin d)} (hl : l.length ≤ k) :
    PDE.eLpMeanNormOn R q (g l) ≤
      volume R ^ (((k : ℝ) - l.length) / d) * wkpNormRescaled R q k g := by
  have hterm : volume R ^ (((l.length : ℝ) - k) / d) * PDE.eLpMeanNormOn R q (g l) ≤
      wkpNormRescaled R q k g := by
    have h1 := Finset.single_le_sum (f := fun w : Fin l.length → Fin d =>
      volume R ^ (((l.length : ℝ) - k) / d) * PDE.eLpMeanNormOn R q (g (List.ofFn w)))
      (fun _ _ => zero_le) (Finset.mem_univ l.get)
    have h2 := Finset.single_le_sum (f := fun j : ℕ => ∑ w : Fin j → Fin d,
      volume R ^ (((j : ℝ) - k) / d) * PDE.eLpMeanNormOn R q (g (List.ofFn w)))
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
    simp only [List.ofFn_get] at h1
    exact h1.trans h2
  calc PDE.eLpMeanNormOn R q (g l) =
        volume R ^ (((k : ℝ) - l.length) / d) * (volume R ^ (((l.length : ℝ) - k) / d) *
          PDE.eLpMeanNormOn R q (g l)) := by
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ hR0 hRt, ← add_div,
          show ((k : ℝ) - l.length) + ((l.length : ℝ) - k) = 0 by ring, zero_div,
          ENNReal.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_right hterm _

/-! ### Localization by a cutoff (the Leibniz step) -/

/-- The second part of a splitting of `l` is no longer than `l`. -/
theorem Wkp.length_snd_le_of_mem_listSplits :
    ∀ {l : List (Fin d)} {s : List (Fin d) × List (Fin d)}, s ∈ listSplits l →
      s.2.length ≤ l.length
  | [], s, hs => by simp [listSplits] at hs; simp [hs]
  | i :: l, s, hs => by
    simp only [listSplits, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact (length_snd_le_of_mem_listSplits ht).trans (by simp)
    · simpa using length_snd_le_of_mem_listSplits ht

private theorem eLpNorm_list_sum_le {μ : Measure (Vec d)} {q : ℝ≥0∞} (hq : 1 ≤ q) {α : Type*}
    (L : List α) (F : α → Vec d → ℝ) :
    eLpNorm (fun x => (L.map fun a => F a x).sum) q μ ≤
      (L.map fun a => eLpNorm (F a) q μ).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (eLpNorm_add_le hq).trans (add_le_add le_rfl ih)

private theorem list_sum_ne_top {α : Type*} (L : List α) {F : α → ℝ≥0∞}
    (hF : ∀ a ∈ L, F a ≠ ⊤) : (L.map F).sum ≠ ⊤ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ENNReal.add_ne_top.2 ⟨hF a (by simp), ih fun b hb => hF b (by simp [hb])⟩

/-- The constant of the localization lemma for the rescaled norm of Definition B.2: the terms of
the Leibniz rule, with `|∂_b χ| ≤ M`. The constant of the same form for the smooth norm of main's
`lemma_3_22` is the private `locConst` (Lemma322.lean). -/
def Wkp.leibnizConst (d k : ℕ) (M : ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
    volume (ball (0 : Vec d) 1) ^ (((j : ℝ) - k) / d) *
      ((listSplits (List.ofFn w)).map fun s => ENNReal.ofReal M *
        volume (ball (0 : Vec d) 1) ^ (((k : ℝ) - s.1.length) / d)).sum

/-- The constant of the localization lemma is finite. -/
theorem Wkp.leibnizConst_ne_top (d k : ℕ) (M : ℝ) : leibnizConst d k M ≠ ⊤ := by
  obtain ⟨h0, ht⟩ := volume_ball_ne (d := d) one_pos
  unfold leibnizConst
  refine ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun w _ =>
    ENNReal.mul_ne_top (rpow_ne_top' h0 ht _) (list_sum_ne_top _ fun s _ => ?_)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rpow_ne_top' h0 ht _)

/-- Leibniz localization for the rescaled norm of Definition B.2: if `χ` is smooth, lives on
`⋃ R_l ⊆ B₁` and `|∂_b χ| ≤ M` for `|b| ≤ k`, then on `B_τ`, `τ ≥ 1`,
`‖u χ‖_{W̲^{k,q}(B_τ)} ≤ C(d, k, M) Σ_l ‖u‖_{W̲^{k,q}(R_l)}` (the weak derivatives of `u χ` are
`leibnizFamily g χ`, `IsWkpLoc.isWkp_mul`). -/
theorem wkpNormRescaled_leibnizFamily_le {k : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) {g : List (Fin d) → Vec d → ℝ}
    (hg : ∀ l : List (Fin d), l.length ≤ k → AEStronglyMeasurable (g l) volume) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ b : List (Fin d), b.length ≤ k → ∀ x, |listDerivative b χ x| ≤ M)
    {n : ℕ} {R : Fin n → Set (Vec d)} (hRm : ∀ l, MeasurableSet (R l))
    (hR1 : ∀ l, R l ⊆ ball 0 1) (hR0 : ∀ l, volume (R l) ≠ 0) (hχR : tsupport χ ⊆ ⋃ l, R l)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    wkpNormRescaled (ball 0 τ) q k (leibnizFamily g χ) ≤
      leibnizConst d k M * ∑ l, wkpNormRescaled (R l) q k g := by
  set B := ball (0 : Vec d) τ
  set ω := volume (ball (0 : Vec d) 1)
  set W := ∑ l, wkpNormRescaled (R l) q k g
  have hB1 : ball (0 : Vec d) 1 ⊆ B := lemma322_ball_subset_ball hτ
  have hBt : volume B ≠ ⊤ := (volume_ball_ne (by linarith)).2
  have hRt : ∀ l, volume (R l) ≠ ⊤ := fun l =>
    ne_top_of_le_ne_top (volume_ball_ne one_pos).2 (measure_mono (hR1 l))
  have hRB : ∀ l, volume (R l) ≤ volume B := fun l => measure_mono ((hR1 l).trans hB1)
  have hωB : ω ≤ volume B := measure_mono hB1
  have hnn : ∀ (a : List (Fin d)) (l : Fin n) (x : Vec d),
      0 ≤ M * (R l).indicator (fun y => ‖g a y‖) x :=
    fun _ _ _ => mul_nonneg hM0 (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  -- one term of the Leibniz rule: `|B|^{-1/q} ‖g a ∂_b χ‖_{L^q(B)} ≤ M |B₁|^{(k-|a|)/d} W`
  have hpiece : ∀ s : List (Fin d) × List (Fin d), s.1.length ≤ k → s.2.length ≤ k →
      (volume B)⁻¹ ^ (1 / q).toReal *
          eLpNorm (fun x => g s.1 x * listDerivative s.2 χ x) q (volume.restrict B) ≤
        ENNReal.ofReal M * (ω ^ (((k : ℝ) - s.1.length) / d) * W) := by
    intro s hs1 hs2
    have hpt : ∀ x, ‖g s.1 x * listDerivative s.2 χ x‖ ≤
        ∑ l, M * (R l).indicator (fun y => ‖g s.1 y‖) x := by
      intro x
      by_cases hx : x ∈ ⋃ l, R l
      · obtain ⟨l0, hl0⟩ := mem_iUnion.1 hx
        calc ‖g s.1 x * listDerivative s.2 χ x‖ ≤
              M * (R l0).indicator (fun y => ‖g s.1 y‖) x := by
              rw [indicator_of_mem hl0, norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).trans_le (hM _ hs2 x))
                (norm_nonneg _)
          _ ≤ _ := Finset.single_le_sum (f := fun l => M * (R l).indicator (fun y => ‖g s.1 y‖) x)
              (fun l _ => hnn _ l x) (Finset.mem_univ l0)
      · have h0 : listDerivative s.2 χ x = 0 := by
          by_contra hne
          exact hx (hχR ((listDerivative_smooth hχ hχc s.2).2.2 (subset_tsupport _ hne)))
        rw [h0, mul_zero, norm_zero]
        exact Finset.sum_nonneg fun l _ => hnn _ l x
    have hmeas : AEStronglyMeasurable (fun x => g s.1 x * listDerivative s.2 χ x)
        (volume.restrict B) :=
      ((hg _ hs1).mul (contDiff_listDerivative hχ _).continuous.aestronglyMeasurable).restrict
    have hsum : eLpNorm (fun x => g s.1 x * listDerivative s.2 χ x) q (volume.restrict B) ≤
        ∑ l, ENNReal.ofReal M *
          eLpNorm ((R l).indicator fun y => ‖g s.1 y‖) q (volume.restrict B) := by
      calc _ ≤ eLpNorm (∑ l, fun x => M * (R l).indicator (fun y => ‖g s.1 y‖) x) q
            (volume.restrict B) := by
            refine eLpNorm_mono_real hmeas fun x => ?_
            rw [Finset.sum_apply]
            exact hpt x
        _ ≤ ∑ l, eLpNorm (fun x => M * (R l).indicator (fun y => ‖g s.1 y‖) x) q
            (volume.restrict B) := eLpNorm_sum_le hq
        _ = _ := Finset.sum_congr rfl fun l _ => by
            have := eLpNorm_const_smul M ((R l).indicator fun y => ‖g s.1 y‖) q
              (volume.restrict B)
            rw [Real.enorm_eq_ofReal hM0] at this
            exact this
    calc (volume B)⁻¹ ^ (1 / q).toReal *
          eLpNorm (fun x => g s.1 x * listDerivative s.2 χ x) q (volume.restrict B) ≤
        ∑ l, ENNReal.ofReal M * ((volume B)⁻¹ ^ (1 / q).toReal *
          eLpNorm ((R l).indicator fun y => ‖g s.1 y‖) q (volume.restrict B)) := by
          refine (mul_le_mul_right hsum _).trans_eq ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ l, ENNReal.ofReal M *
          (ω ^ (((k : ℝ) - s.1.length) / d) * wkpNormRescaled (R l) q k g) := by
          refine Finset.sum_le_sum fun l _ => mul_le_mul_right ?_ _
          have hm : AEStronglyMeasurable (g s.1) (PDE.normalizedVolumeOn (R l)) :=
            ((hg _ hs1).restrict).smul_measure _
          calc _ ≤ PDE.eLpMeanNormOn (R l) q (fun y => ‖g s.1 y‖) :=
                inv_rpow_mul_eLpNorm_indicator_le (hRm l) (hRB l) (hRt l) _
            _ = PDE.eLpMeanNormOn (R l) q (g s.1) := eLpNorm_norm _ hm
            _ ≤ volume (R l) ^ (((k : ℝ) - s.1.length) / d) * wkpNormRescaled (R l) q k g :=
                eLpMeanNormOn_le_wkpNormRescaled q (hR0 l) (hRt l) g hs1
            _ ≤ _ := mul_le_mul_left (ENNReal.rpow_le_rpow (measure_mono (hR1 l))
                (div_nonneg (sub_nonneg.2 (by exact_mod_cast hs1)) (Nat.cast_nonneg d))) _
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  unfold wkpNormRescaled
  rw [leibnizConst, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hl : (List.ofFn w).length ≤ k := by simp [hjk]
  have hj0 : ((j : ℝ) - k) / d ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by have : (j : ℝ) ≤ k := Nat.cast_le.2 hjk; linarith)
      (Nat.cast_nonneg d)
  have hsplit : ∀ s ∈ listSplits (List.ofFn w), s.1.length ≤ k ∧ s.2.length ≤ k := fun s hs =>
    ⟨(length_le_of_mem_listSplits hs).trans hl, (length_snd_le_of_mem_listSplits hs).trans hl⟩
  have hmean : PDE.eLpMeanNormOn B q (leibnizFamily g χ (List.ofFn w)) ≤
      ((listSplits (List.ofFn w)).map fun s => ENNReal.ofReal M *
        ω ^ (((k : ℝ) - s.1.length) / d)).sum * W := by
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hBt)]
    calc (volume B)⁻¹ ^ (1 / q).toReal * PDE.eLpNormOn B q (leibnizFamily g χ (List.ofFn w)) ≤
          (volume B)⁻¹ ^ (1 / q).toReal * ((listSplits (List.ofFn w)).map fun s =>
            eLpNorm (fun x => g s.1 x * listDerivative s.2 χ x) q (volume.restrict B)).sum :=
          mul_le_mul_right (eLpNorm_list_sum_le hq _ _) _
      _ = ((listSplits (List.ofFn w)).map fun s => (volume B)⁻¹ ^ (1 / q).toReal *
            eLpNorm (fun x => g s.1 x * listDerivative s.2 χ x) q (volume.restrict B)).sum :=
          by rw [List.sum_map_mul_left]
      _ ≤ ((listSplits (List.ofFn w)).map fun s =>
            ENNReal.ofReal M * (ω ^ (((k : ℝ) - s.1.length) / d) * W)).sum :=
          List.sum_le_sum fun s hs => hpiece s (hsplit s hs).1 (hsplit s hs).2
      _ = _ := by
          rw [← List.sum_map_mul_right]
          congr 1
          refine List.map_congr_left fun s _ => ?_
          ring
  calc volume B ^ (((j : ℝ) - k) / d) * PDE.eLpMeanNormOn B q (leibnizFamily g χ (List.ofFn w)) ≤
      ω ^ (((j : ℝ) - k) / d) * (((listSplits (List.ofFn w)).map fun s => ENNReal.ofReal M *
        ω ^ (((k : ℝ) - s.1.length) / d)).sum * W) :=
        mul_le_mul' (rpow_le_rpow_of_nonpos' hj0 hωB) hmean
    _ = _ := by ring

/-! ### The shell `t = 1` -/

/-- The constant of the limit `t ↓ 1` for the rescaled norm of Definition B.2. The constant of the
same form for the smooth norm of main's `lemma_3_22` is the private `limConst` (Lemma322.lean). -/
def Wkp.limConstW (d k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ∑ _w : Fin j → Fin d, limTerm d k j

/-- The constant of the limit `t ↓ 1` is finite. -/
theorem Wkp.limConstW_ne_top (hd : 1 ≤ d) (k : ℕ) : limConstW d k ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun _ _ => limTerm_ne_top hd k j

/-- The shell `B₂ ∖ B₁` (`t = 1`) from the shells `t ∈ (1, 2]` (the hypothesis (3.104) has
`t > 1`): a fill of the printed proof, by the limit `t ↓ 1`, as in `lemma_3_22`. -/
theorem wkpNormRescaled_shell_one_le (hd : 1 ≤ d) {k : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {g : List (Fin d) → Vec d → ℝ}
    (hg : ∀ l : List (Fin d), l.length ≤ k → AEStronglyMeasurable (g l) volume) {L : ℝ≥0∞}
    (hL : ∀ t : ℝ, 1 < t → t ≤ 2 → wkpNormRescaled (ball 0 (2 * t) \ ball 0 t) q k g ≤ L) :
    wkpNormRescaled (ball 0 (2 * 1) \ ball 0 1) q k g ≤ limConstW d k * L := by
  unfold wkpNormRescaled
  rw [limConstW, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hl : (List.ofFn w).length ≤ k := by simp [hjk]
  refine eLpMeanNormOn_shell_one_le hd hjk hq (hg _ hl).restrict fun t ht1 ht2 => ?_
  have hS0' := volume_shell_ne (d := d) hd (by linarith : (0 : ℝ) < t)
  have hSt' := volume_shell_ne_top (d := d) t
  have h := eLpMeanNormOn_le_wkpNormRescaled q hS0' hSt' g hl
  rw [List.length_ofFn] at h
  exact h.trans (mul_le_mul_right (hL t ht1 ht2) _)

/-! ### One dyadic piece: the pairing -/

/-- Filled gap (AKM 7240-7245, 28341-28348): the print pairs `f ∈ W^{-k,p}` directly with the
compactly supported `W^{k,p'}` piece `ψ(·/r) ζ(·/(cr))` (Remark B.5: `W^{-k,p}` is the dual of
`W_0^{k,p'}` for `p > 1`; for `p = 1`, `C_c^∞` is not dense in `W^{k,∞}`); here the Lebesgue
pairing is bounded through the mollifications of the piece
(`ofReal_abs_average_le_of_wkpNormRescaled_le`, with `f ∈ L^p_loc`).

One piece (P2): `|∫ f r^{-d} ψ(·/r) ζ(·/(cr))| ≤ t^d |B₁| (cr)^{-k} B ‖f‖_{W̲^{-k,p}(B_{tr})}` for
`t ≥ c`, when `‖ψ(c ·) ζ‖_{W̲^{k,p'}(B_{t/c})} ≤ B`. -/
theorem ofReal_abs_integral_piece_le (hd : 1 ≤ d) {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ζ ψ f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hψ : IsWkpLoc univ p.conjExponent k ψ g) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζs : HasCompactSupport ζ) (hζ1 : tsupport ζ ⊆ ball 0 1)
    (hf : ∀ R : ℝ, MemLp f p (volume.restrict (ball 0 R))) {c r t Bd : ℝ} (hc : 0 < c)
    (hr : 0 < r) (hct : c ≤ t) (hBd : 0 < Bd)
    (hN : wkpNormRescaled (ball 0 (t / c)) p.conjExponent k
      (leibnizFamily (scaledFamily c g) ζ) ≤ ENNReal.ofReal Bd) :
    ENNReal.ofReal |∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x)) * ζ ((c * r)⁻¹ • x)| ≤
      ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1) * ((c * r) ^ (-(k : ℝ)) * Bd)) *
        negativeSobolevNormK k p (ball 0 (t * r)) f := by
  have hcr : 0 < c * r := mul_pos hc hr
  have ht : 0 < t := hc.trans_le hct
  set H := leibnizFamily (scaledFamily c g) ζ with hH
  have hP : IsWkp univ p.conjExponent k (fun y => ψ (c • y) * ζ y) H :=
    (hψ.comp_smul hc).isWkp_mul hζ hζs (subset_univ _)
  set Φ : Vec d → ℝ := fun x => ψ (r⁻¹ • x) * ζ ((c * r)⁻¹ • x) with hΦdef
  have hΦ : IsWkp univ p.conjExponent k Φ (scaledFamily (c * r)⁻¹ H) := by
    convert hP.comp_smul (inv_pos.2 hcr) using 1
    funext x
    simp only [Φ, smul_smul]
    rw [show c * (c * r)⁻¹ = r⁻¹ by field_simp]
  set K : Set (Vec d) := (c * r) • tsupport ζ
  have hK : IsCompact K := by
    show IsCompact ((c * r) • tsupport ζ)
    rw [← image_smul]
    exact IsCompact.image hζs (continuous_const_smul _)
  have hball : ball (0 : Vec d) (t * r) = (c * r)⁻¹⁻¹ • ball 0 (t / c) := by
    rw [inv_inv, smul_ball_zero hcr, show c * r * (t / c) = t * r by field_simp]
  set B := ball (0 : Vec d) (t * r)
  have hKU : K ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hζ1 hy
    rw [mem_ball_zero_iff'] at h1 ⊢
    rw [euclideanNorm_smul, abs_of_pos hcr]
    nlinarith [mul_lt_mul_of_pos_left h1 hcr, mul_le_mul_of_nonneg_right hct hr.le]
  have hnotK : ∀ x, x ∉ K → (c * r)⁻¹ • x ∉ tsupport ζ := fun x hx h =>
    hx ⟨_, h, by simp only [smul_smul, mul_inv_cancel₀ hcr.ne', one_smul]⟩
  have hGK : ∀ l, ∀ x ∉ K, scaledFamily (c * r)⁻¹ H l x = 0 := by
    intro l x hx
    have h0 : ∀ s : List (Fin d) × List (Fin d), listDerivative s.2 ζ ((c * r)⁻¹ • x) = 0 :=
      fun s => image_eq_zero_of_notMem_tsupport
        fun h => hnotK x hx ((listDerivative_smooth hζ hζs s.2).2.2 h)
    simp only [scaledFamily, hH, leibnizFamily]
    rw [List.sum_eq_zero fun y hy => ?_, mul_zero]
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
    rw [h0, mul_zero]
  have hHm : ∀ l : List (Fin d), l.length ≤ k → AEStronglyMeasurable (H l) volume :=
    fun l hl => by simpa using (hP.memLp l hl).aestronglyMeasurable
  have hW : wkpNormRescaled B p.conjExponent k (scaledFamily (c * r)⁻¹ H) ≤
      ENNReal.ofReal ((c * r) ^ (-(k : ℝ)) * Bd) := by
    rw [hball, wkpNormRescaled_scaledFamily hd (inv_pos.2 hcr) k _
      (volume_ball_ne (div_pos ht hc)).1 hHm, ENNReal.ofReal_mul (by positivity),
      Real.inv_rpow hcr.le, ← Real.rpow_neg hcr.le]
    exact mul_le_mul_right hN _
  have hpair := ofReal_abs_average_le_of_wkpNormRescaled_le hp (isOpen_ball 0 _)
    (volume_ball_ne (mul_pos ht hr)).2 hK hKU hΦ hGK (hf (t * r)) (by positivity) hW
  have hΦ0 : ∀ x, x ∉ B → Φ x = 0 := fun x hx => by
    simp only [Φ]
    rw [image_eq_zero_of_notMem_tsupport (hnotK x fun h => hx (hKU h)), mul_zero]
  have hvolr : volume.real B = (t * r) ^ d * volume.real (ball (0 : Vec d) 1) := by
    have hB : B = (t * r) • ball (0 : Vec d) 1 := by
      rw [smul_ball_zero (mul_pos ht hr), mul_one]
    rw [hB, measureReal_def, lemma322_volume_smul_set (mul_pos ht hr), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have hB0 : volume.real B ≠ 0 := (ball_volume_pos_finite d _ (mul_pos ht hr)).ne'
  have hint : ∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x)) * ζ ((c * r)⁻¹ • x) =
      r ^ (-(d : ℝ)) * (volume.real B * ⨍ x in B, f x * Φ x) := by
    have h1 : (fun x => f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x)) * ζ ((c * r)⁻¹ • x)) =
        fun x => r ^ (-(d : ℝ)) * (f x * Φ x) := by
      funext x
      simp only [Φ]
      ring
    have h2 : ∫ x in B, f x * Φ x = ∫ x, f x * Φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hΦ0 x hx, mul_zero]
    rw [h1, integral_const_mul, setAverage_eq, smul_eq_mul, h2, ← mul_assoc (volume.real B),
      mul_inv_cancel₀ hB0, one_mul]
  have hrd : r ^ (-(d : ℝ)) * (t * r) ^ d = t ^ d := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, mul_pow]
    field_simp
  rw [hint, hvolr, ← mul_assoc, ← mul_assoc, hrd, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ t ^ d * volume.real (ball (0 : Vec d) 1)),
    ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1)) *
        ENNReal.ofReal |⨍ x in B, f x * Φ x| ≤
      ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1)) *
        (ENNReal.ofReal ((c * r) ^ (-(k : ℝ)) * Bd) * negativeSobolevNormK k p B f) :=
        mul_le_mul_right hpair _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-! ### The cutoffs -/

private theorem exists_listDerivative_bound {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b : List (Fin d), b.length ≤ k → ∀ x, |listDerivative b χ x| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_bound hχ hc k
  refine ⟨M, hM0, fun b hb x => ?_⟩
  have h := norm_listDerivative_ofFn_le hχ b.length b.get x
  rw [List.ofFn_get, Real.norm_eq_abs] at h
  exact h.trans (hM _ hb x)

private theorem cutoff0_eq_zero' : ∀ x : Vec d, 3 / 4 ≤ euclideanSq x → cutoff0 x = 0 :=
  fun _ hx => cutoff0_eq_zero hx

private theorem shellCutoff_eq_zero' : ∀ x : Vec d, 3 / 4 ≤ euclideanSq x → shellCutoff x = 0 :=
  fun _ hx => shellCutoff_eq_zero_out hx

private theorem tsupport_cutoff0_subset : tsupport (cutoff0 : Vec d → ℝ) ⊆ ball 0 1 :=
  (tsupport_subset_sq (a := -1) cutoff0_eq_zero' (fun y hy => absurd hy
    (by linarith [sq_nonneg_vec y]))).trans fun x hx => by
      rw [mem_ball_iff_sq one_pos]
      linarith [hx.2]

private theorem tsupport_shellCutoff_subset_sq : tsupport (shellCutoff : Vec d → ℝ) ⊆
    {x | 1 / 16 ≤ euclideanSq x ∧ euclideanSq x ≤ 3 / 4} :=
  tsupport_subset_sq shellCutoff_eq_zero' fun _ hy => shellCutoff_eq_zero_in hy

private theorem tsupport_shellCutoff_subset : tsupport (shellCutoff : Vec d → ℝ) ⊆ ball 0 1 :=
  tsupport_shellCutoff_subset_sq.trans fun x hx => by
    rw [mem_ball_iff_sq one_pos]
    linarith [hx.2]

private theorem wkpNormRescaled_scaledFamily_of_eq (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) (k : ℕ)
    (q : ℝ≥0∞) {U V : Set (Vec d)} (hUV : a⁻¹ • V = U) (hV : volume V ≠ 0)
    {g : List (Fin d) → Vec d → ℝ}
    (hg : ∀ l : List (Fin d), l.length ≤ k → AEStronglyMeasurable (g l) volume) :
    wkpNormRescaled U q k (scaledFamily a g) =
      ENNReal.ofReal (a ^ (k : ℝ)) * wkpNormRescaled V q k g := by
  rw [← hUV]
  exact wkpNormRescaled_scaledFamily hd ha k q hV hg

/-! ### The three kinds of dyadic pieces -/

/-- The piece `m = 0`, `ψ η₀`, paired on `B_{tr}`, `t ∈ [1, 2)` (AKM 7236-7250). -/
private theorem piece_zero_le (hd : 1 ≤ d) {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {ψ f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hψ : IsWkpLoc univ p.conjExponent k ψ g)
    (hf : ∀ R : ℝ, MemLp f p (volume.restrict (ball 0 R))) {r A Kη Mη : ℝ} (hr : 0 < r)
    (hA : 0 < A) (hKη : 0 < Kη) (hMη0 : 0 ≤ Mη)
    (hMη : ∀ b : List (Fin d), b.length ≤ k → ∀ x, |listDerivative b cutoff0 x| ≤ Mη)
    (hloc : leibnizConst d k Mη ≤ ENNReal.ofReal Kη)
    (hB1 : wkpNormRescaled (ball 0 1) p.conjExponent k g ≤ ENNReal.ofReal A) :
    ∀ t, 1 ≤ t → t < 2 →
      ENNReal.ofReal |∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x)) * cutoff0 ((1 * r)⁻¹ • x)| ≤
        ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1) *
          ((1 * r) ^ (-(k : ℝ)) * (Kη * A))) * negativeSobolevNormK k p (ball 0 (t * r)) f := by
  intro t ht1 _
  have hq : 1 ≤ p.conjExponent := one_le_conjExponent' p
  set R : Fin 1 → Set (Vec d) := ![ball 0 1]
  have hRm : ∀ l, MeasurableSet (R l) := fun l => by
    fin_cases l
    exact measurableSet_ball' _ _
  have hR1 : ∀ l, R l ⊆ ball 0 1 := fun l => by
    fin_cases l
    exact subset_rfl
  have hR0 : ∀ l, volume (R l) ≠ 0 := fun l => by
    fin_cases l
    exact (volume_ball_ne one_pos).1
  have hsupp : tsupport (cutoff0 : Vec d → ℝ) ⊆ ⋃ l, R l := fun x hx =>
    mem_iUnion.2 ⟨0, show x ∈ ball (0 : Vec d) 1 from tsupport_cutoff0_subset hx⟩
  have hgm := fun l (hl : List.length l ≤ k) => (hψ.comp_smul one_pos).aestronglyMeasurable hl
  have hLoc := wkpNormRescaled_leibnizFamily_le hq contDiff_cutoff0
    (hasCompactSupport_of_sq cutoff0_eq_zero') hgm hMη0 hMη hRm hR1 hR0 hsupp
    (τ := t / 1) (by rw [div_one]; exact ht1)
  have hN : wkpNormRescaled (ball 0 (t / 1)) p.conjExponent k
      (leibnizFamily (scaledFamily 1 g) cutoff0) ≤ ENNReal.ofReal (Kη * A) := by
    refine hLoc.trans ?_
    rw [Fin.sum_univ_one, ENNReal.ofReal_mul hKη.le]
    refine mul_le_mul' hloc ?_
    rw [show R 0 = ball 0 1 from rfl, wkpNormRescaled_scaledFamily_of_eq hd one_pos k _
      (V := ball 0 1) (by rw [inv_one, one_smul]) (volume_ball_ne one_pos).1
      fun l hl => hψ.aestronglyMeasurable hl, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    exact hB1
  exact ofReal_abs_integral_piece_le hd hp hψ contDiff_cutoff0
    (hasCompactSupport_of_sq cutoff0_eq_zero') tsupport_cutoff0_subset hf one_pos hr ht1
    (by positivity) hN

/-- The piece `m = 1`, `ψ (η₁ - η₀)`, paired on `B_{tr}`, `t ∈ [2, 4)` (AKM 7236-7250). -/
private theorem piece_one_le (hd : 1 ≤ d) {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {ψ f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hψ : IsWkpLoc univ p.conjExponent k ψ g)
    (hf : ∀ R : ℝ, MemLp f p (volume.restrict (ball 0 R))) {r A Kχ Mχ Lc : ℝ} (hr : 0 < r)
    (hA : 0 < A) (hKχ : 0 < Kχ) (hLc : 0 ≤ Lc) (hMχ0 : 0 ≤ Mχ)
    (hMχ : ∀ b : List (Fin d), b.length ≤ k → ∀ x, |listDerivative b shellCutoff x| ≤ Mχ)
    (hloc : leibnizConst d k Mχ ≤ ENNReal.ofReal Kχ)
    (hB1 : wkpNormRescaled (ball 0 1) p.conjExponent k g ≤ ENNReal.ofReal A)
    (hS1 : wkpNormRescaled (ball 0 (2 * 1) \ ball 0 1) p.conjExponent k g ≤
      ENNReal.ofReal Lc * ENNReal.ofReal A) :
    ∀ t, 2 ≤ t → t < 4 →
      ENNReal.ofReal |∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x)) * shellCutoff ((2 * r)⁻¹ • x)| ≤
        ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1) *
          ((2 * r) ^ (-(k : ℝ)) * (Kχ * ((2 : ℝ) ^ (k : ℝ) * (A * (1 + Lc)))))) *
          negativeSobolevNormK k p (ball 0 (t * r)) f := by
  intro t ht2 _
  have hq : 1 ≤ p.conjExponent := one_le_conjExponent' p
  set R : Fin 2 → Set (Vec d) := ![ball 0 2⁻¹, ball 0 (2 * 2⁻¹) \ ball 0 2⁻¹]
  have hRm : ∀ l, MeasurableSet (R l) := by
    intro l
    fin_cases l
    · exact measurableSet_ball' _ _
    · exact measurableSet_shell _
  have hR1 : ∀ l, R l ⊆ ball 0 1 := by
    intro l
    fin_cases l
    · exact lemma322_ball_subset_ball (by norm_num)
    · exact sdiff_subset.trans (lemma322_ball_subset_ball (by norm_num))
  have hR0 : ∀ l, volume (R l) ≠ 0 := by
    intro l
    fin_cases l
    · exact (volume_ball_ne (by norm_num)).1
    · exact volume_shell_ne hd (by norm_num)
  have hsupp : tsupport (shellCutoff : Vec d → ℝ) ⊆ ⋃ l, R l := by
    intro x hx
    have hx1 : euclideanNorm x < 1 := mem_ball_zero_iff'.1 (tsupport_shellCutoff_subset hx)
    rcases lt_or_ge (euclideanNorm x) 2⁻¹ with h2 | h2
    · exact mem_iUnion.2 ⟨0, show x ∈ ball 0 2⁻¹ from mem_ball_zero_iff'.2 h2⟩
    · refine mem_iUnion.2 ⟨1, show x ∈ ball 0 (2 * 2⁻¹) \ ball 0 2⁻¹ from ⟨?_, ?_⟩⟩
      · rw [mem_ball_zero_iff']
        linarith
      · rw [mem_ball_zero_iff']
        exact not_lt.2 h2
  have hgm := fun l (hl : List.length l ≤ k) => (hψ.comp_smul two_pos).aestronglyMeasurable hl
  have hgm' := fun l (hl : List.length l ≤ k) => hψ.aestronglyMeasurable hl
  have hLoc := wkpNormRescaled_leibnizFamily_le hq contDiff_shellCutoff
    (hasCompactSupport_of_sq shellCutoff_eq_zero') hgm hMχ0 hMχ hRm hR1 hR0 hsupp
    (τ := t / 2) (by rw [le_div_iff₀ two_pos]; linarith)
  have h2k : 0 ≤ (2 : ℝ) ^ (k : ℝ) := by positivity
  have hR0b : wkpNormRescaled (R 0) p.conjExponent k (scaledFamily 2 g) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * ENNReal.ofReal A := by
    rw [show R 0 = ball 0 2⁻¹ from rfl, wkpNormRescaled_scaledFamily_of_eq hd two_pos k _
      (V := ball 0 1) (by rw [smul_ball_zero (by norm_num), mul_one])
      (volume_ball_ne one_pos).1 hgm']
    exact mul_le_mul_right hB1 _
  have hR1b : wkpNormRescaled (R 1) p.conjExponent k (scaledFamily 2 g) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * (ENNReal.ofReal Lc * ENNReal.ofReal A) := by
    rw [show R 1 = ball 0 (2 * 2⁻¹) \ ball 0 2⁻¹ from rfl, wkpNormRescaled_scaledFamily_of_eq hd
      two_pos k _ (V := ball 0 (2 * 1) \ ball 0 1)
      (by rw [Set.smul_set_sdiff₀ (by norm_num), smul_ball_zero (by norm_num),
        smul_ball_zero (by norm_num)]; norm_num)
      (volume_shell_ne hd one_pos) hgm']
    exact mul_le_mul_right hS1 _
  have hN : wkpNormRescaled (ball 0 (t / 2)) p.conjExponent k
      (leibnizFamily (scaledFamily 2 g) shellCutoff) ≤
      ENNReal.ofReal (Kχ * ((2 : ℝ) ^ (k : ℝ) * (A * (1 + Lc)))) := by
    refine hLoc.trans ?_
    rw [Fin.sum_univ_two]
    calc _ ≤ ENNReal.ofReal Kχ * (ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * ENNReal.ofReal A +
          ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * (ENNReal.ofReal Lc * ENNReal.ofReal A)) :=
        mul_le_mul' hloc (add_le_add hR0b hR1b)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hLc, ← ENNReal.ofReal_mul h2k, ← ENNReal.ofReal_mul h2k,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hKχ.le]
        congr 1
        ring
  exact ofReal_abs_integral_piece_le hd hp hψ contDiff_shellCutoff
    (hasCompactSupport_of_sq shellCutoff_eq_zero') tsupport_shellCutoff_subset hf two_pos hr ht2
    (by positivity) hN

/-- The pieces `m = i + 2 ≥ 2`, `ψ (η_m - η_{m-1})`, paired on `B_{tr}`, `t ∈ [2^m, 2^{m+1})`
(AKM 7236-7250). -/
private theorem piece_shell_le (hd : 1 ≤ d) {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {β : ℝ}
    (hβ : 0 < β) {ψ f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hψ : IsWkpLoc univ p.conjExponent k ψ g)
    (hf : ∀ R : ℝ, MemLp f p (volume.restrict (ball 0 R))) {r A Kχ Mχ Lc : ℝ} (hr : 0 < r)
    (hA : 0 < A) (hKχ : 0 < Kχ) (hLc : 0 ≤ Lc) (hMχ0 : 0 ≤ Mχ)
    (hMχ : ∀ b : List (Fin d), b.length ≤ k → ∀ x, |listDerivative b shellCutoff x| ≤ Mχ)
    (hloc : leibnizConst d k Mχ ≤ ENNReal.ofReal Kχ)
    (hshAll : ∀ s : ℝ, 1 ≤ s → wkpNormRescaled (ball 0 (2 * s) \ ball 0 s) p.conjExponent k g ≤
      ENNReal.ofReal (A * (1 + Lc) * s ^ (-(β + k)))) :
    ∀ i : ℕ, ∀ t, 2 ^ (i + 2) ≤ t → t < 2 * 2 ^ (i + 2) →
      ENNReal.ofReal |∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x)) *
          shellCutoff ((2 ^ (i + 2) * r)⁻¹ • x)| ≤
        ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1) *
          ((2 ^ (i + 2) * r) ^ (-(k : ℝ)) * (Kχ * ((2 ^ (i + 2) : ℝ) ^ (k : ℝ) *
            (2 * (A * (1 + Lc) * ((2 ^ (i + 2) : ℝ) / 4) ^ (-(β + k)))))))) *
          negativeSobolevNormK k p (ball 0 (t * r)) f := by
  intro i t hct ht2
  have hq : 1 ≤ p.conjExponent := one_le_conjExponent' p
  have hγ : 0 ≤ β + k := by positivity
  set c : ℝ := 2 ^ (i + 2)
  have hc4 : 4 ≤ c := by
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    simp only [c, pow_add]
    nlinarith
  have hc : 0 < c := by linarith
  set R : Fin 2 → Set (Vec d) := ![ball 0 (2 * 4⁻¹) \ ball 0 4⁻¹, ball 0 (2 * 2⁻¹) \ ball 0 2⁻¹]
  have hRm : ∀ l, MeasurableSet (R l) := by
    intro l
    fin_cases l
    · exact measurableSet_shell _
    · exact measurableSet_shell _
  have hR1 : ∀ l, R l ⊆ ball 0 1 := by
    intro l
    fin_cases l
    · exact sdiff_subset.trans (lemma322_ball_subset_ball (by norm_num))
    · exact sdiff_subset.trans (lemma322_ball_subset_ball (by norm_num))
  have hR0 : ∀ l, volume (R l) ≠ 0 := by
    intro l
    fin_cases l
    · exact volume_shell_ne hd (by norm_num)
    · exact volume_shell_ne hd (by norm_num)
  have hsupp : tsupport (shellCutoff : Vec d → ℝ) ⊆ ⋃ l, R l := by
    intro x hx
    have hx' := tsupport_shellCutoff_subset_sq hx
    have hx1 : euclideanNorm x < 1 := by
      rw [← mem_ball_zero_iff', mem_ball_iff_sq one_pos]
      linarith [hx'.2]
    have hx4 : ¬ euclideanNorm x < 4⁻¹ := by
      rw [← mem_ball_zero_iff', mem_ball_iff_sq (by norm_num)]
      norm_num
      linarith [hx'.1]
    rcases lt_or_ge (euclideanNorm x) 2⁻¹ with h2 | h2
    · refine mem_iUnion.2 ⟨0, show x ∈ ball 0 (2 * 4⁻¹) \ ball 0 4⁻¹ from ⟨?_, ?_⟩⟩
      · rw [mem_ball_zero_iff']
        linarith
      · rw [mem_ball_zero_iff']
        exact hx4
    · refine mem_iUnion.2 ⟨1, show x ∈ ball 0 (2 * 2⁻¹) \ ball 0 2⁻¹ from ⟨?_, ?_⟩⟩
      · rw [mem_ball_zero_iff']
        linarith
      · rw [mem_ball_zero_iff']
        exact not_lt.2 h2
  have hgm := fun l (hl : List.length l ≤ k) => (hψ.comp_smul hc).aestronglyMeasurable hl
  have hgm' := fun l (hl : List.length l ≤ k) => hψ.aestronglyMeasurable hl
  have hLoc := wkpNormRescaled_leibnizFamily_le hq contDiff_shellCutoff
    (hasCompactSupport_of_sq shellCutoff_eq_zero') hgm hMχ0 hMχ hRm hR1 hR0 hsupp
    (τ := t / c) (by rw [le_div_iff₀ hc]; linarith)
  have hck : 0 ≤ c ^ (k : ℝ) := by positivity
  have hσ : ∀ σ : ℝ, 4⁻¹ ≤ σ → wkpNormRescaled (ball 0 (2 * σ) \ ball 0 σ) p.conjExponent k
      (scaledFamily c g) ≤ ENNReal.ofReal (c ^ (k : ℝ)) *
        ENNReal.ofReal (A * (1 + Lc) * (c / 4) ^ (-(β + k))) := by
    intro σ hσ
    have hcσ : 1 ≤ c * σ := by nlinarith
    rw [wkpNormRescaled_scaledFamily_of_eq hd hc k _ (inv_smul_shell hc σ)
      (volume_shell_ne hd (by nlinarith)) hgm']
    refine mul_le_mul_right ((hshAll _ hcσ).trans (ENNReal.ofReal_le_ofReal ?_)) _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (neg_nonpos.2 hγ)
  have hN : wkpNormRescaled (ball 0 (t / c)) p.conjExponent k
      (leibnizFamily (scaledFamily c g) shellCutoff) ≤
      ENNReal.ofReal (Kχ * (c ^ (k : ℝ) * (2 * (A * (1 + Lc) * (c / 4) ^ (-(β + k)))))) := by
    refine hLoc.trans ?_
    rw [Fin.sum_univ_two]
    calc _ ≤ ENNReal.ofReal Kχ * (ENNReal.ofReal (c ^ (k : ℝ)) *
            ENNReal.ofReal (A * (1 + Lc) * (c / 4) ^ (-(β + k))) +
          ENNReal.ofReal (c ^ (k : ℝ)) *
            ENNReal.ofReal (A * (1 + Lc) * (c / 4) ^ (-(β + k)))) :=
        mul_le_mul' hloc (add_le_add (hσ _ le_rfl) (hσ _ (by norm_num)))
      _ = _ := by
        rw [← ENNReal.ofReal_mul hck, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hKχ.le]
        congr 1
        ring
  exact ofReal_abs_integral_piece_le hd hp hψ contDiff_shellCutoff
    (hasCompactSupport_of_sq shellCutoff_eq_zero') tsupport_shellCutoff_subset hf hc hr hct
    (by positivity) hN

/-! ### Lemma 3.22 -/

/-- ROUTE DEVIATION (erratum E-3.22-C): the printed C(d) (AKM 7207-7221) depends also on k and
beta (Leibniz step and dyadic sum); the constant is C(d,k,beta).

**Lemma 3.22** (AKM 7207-7262) in the printed class `ψ ∈ W^{k,p'}_loc(ℝ^d)`, the approved
statement `Lemma322SobolevStatement`. Following the printed proof, as `lemma_3_22` (`ψ` smooth):
the decomposition (3.105) `ψ = ∑_{m ≥ 0} ψ (η_m - η_{m-1})`, each piece `m` paired against `f` in
`B_{2^m r}` (`ofReal_abs_integral_piece_le`, a filled gap: the pairing of `f` with the compactly
supported `W^{k,p'}` piece, through its mollifications, with `f ∈ L^p_loc`) and bounded by (3.104)
and `‖η₀‖_{W^{k,∞}}` (Leibniz, `IsWkpLoc.isWkp_mul`, `wkpNormRescaled_leibnizFamily_le`), then the
sum over `m`, written as an integral over `t ∈ [2^m, 2^{m+1})`
(`Lemma322.ofReal_abs_integral_le_of_pieces`, shared with `lemma_3_22`). The shell `B₂ ∖ B₁`
(`t = 1`, used by the pieces `m = 1, 2`) is a fill: it is obtained from the shells `t > 1` of
(3.104) by the limit `t ↓ 1` (`wkpNormRescaled_shell_one_le`). -/
theorem lemma_3_22_sobolev (d : ℕ) : Lemma322SobolevStatement d := by
  intro hd k β hβ
  have hγ : 0 ≤ β + k := by positivity
  obtain ⟨Mη, hMη0, hMη⟩ :=
    exists_listDerivative_bound contDiff_cutoff0 (hasCompactSupport_of_sq cutoff0_eq_zero') k
  obtain ⟨Mχ, hMχ0, hMχ⟩ := exists_listDerivative_bound contDiff_shellCutoff
    (hasCompactSupport_of_sq shellCutoff_eq_zero') k
  set Kη : ℝ := (leibnizConst d k Mη).toReal + 1
  set Kχ : ℝ := (leibnizConst d k Mχ).toReal + 1
  set Lc : ℝ := (limConstW d k).toReal
  have hKη : 0 < Kη := by have := ENNReal.toReal_nonneg (a := leibnizConst d k Mη); linarith
  have hKχ : 0 < Kχ := by have := ENNReal.toReal_nonneg (a := leibnizConst d k Mχ); linarith
  have hLc : 0 ≤ Lc := ENNReal.toReal_nonneg
  have hlocη : leibnizConst d k Mη ≤ ENNReal.ofReal Kη := by
    rw [← ENNReal.ofReal_toReal (leibnizConst_ne_top d k Mη)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlocχ : leibnizConst d k Mχ ≤ ENNReal.ofReal Kχ := by
    rw [← ENNReal.ofReal_toReal (leibnizConst_ne_top d k Mχ)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlim : limConstW d k = ENNReal.ofReal Lc :=
    (ENNReal.ofReal_toReal (limConstW_ne_top hd k)).symm
  have hω : 0 < volume.real (ball (0 : Vec d) 1) := ball_volume_pos_finite d 1 one_pos
  refine ⟨2 * (volume.real (ball (0 : Vec d) 1) * 8 ^ (β + k) * (Kη + 3 * Kχ * (1 + Lc))),
    by positivity, ?_⟩
  intro p hp r A hr hA ψ f g hψ hhyp hf hfi
  set q := p.conjExponent with hqdef
  have hq : 1 ≤ q := one_le_conjExponent' p
  -- the hypothesis (3.104)
  have hB1 : wkpNormRescaled (ball 0 1) q k g ≤ ENNReal.ofReal A := le_self_add.trans hhyp
  have hsh : ∀ s : ℝ, 1 < s → wkpNormRescaled (ball 0 (2 * s) \ ball 0 s) q k g ≤
      ENNReal.ofReal (A * s ^ (-(β + k))) := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have h1 : ENNReal.ofReal (s ^ (β + k)) * wkpNormRescaled (ball 0 (2 * s) \ ball 0 s) q k g ≤
        ENNReal.ofReal A :=
      (le_iSup₂ (f := fun t (_ : t ∈ Set.Ioi (1 : ℝ)) => ENNReal.ofReal (t ^ (β + k)) *
        wkpNormRescaled (ball 0 (2 * t) \ ball 0 t) q k g) s hs).trans (le_add_self.trans hhyp)
    have hone : ENNReal.ofReal (s ^ (-(β + k))) * ENNReal.ofReal (s ^ (β + k)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs0, neg_add_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    calc _ = ENNReal.ofReal (s ^ (-(β + k))) * (ENNReal.ofReal (s ^ (β + k)) *
          wkpNormRescaled (ball 0 (2 * s) \ ball 0 s) q k g) := by
          rw [← mul_assoc, hone, one_mul]
      _ ≤ ENNReal.ofReal (s ^ (-(β + k))) * ENNReal.ofReal A := mul_le_mul_right h1 _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hsh1 : ∀ s : ℝ, 1 < s → wkpNormRescaled (ball 0 (2 * s) \ ball 0 s) q k g ≤
      ENNReal.ofReal A := fun s hs => (hsh s hs).trans (ENNReal.ofReal_le_ofReal (by
        have := Real.rpow_le_one_of_one_le_of_nonpos hs.le (neg_nonpos.2 hγ)
        nlinarith))
  -- the shell `t = 1`: a fill of the printed proof, by the limit `t ↓ 1`
  have hS1 : wkpNormRescaled (ball 0 (2 * 1) \ ball 0 1) q k g ≤
      ENNReal.ofReal Lc * ENNReal.ofReal A := by
    rw [← hlim]
    exact wkpNormRescaled_shell_one_le hd hq (fun l hl => hψ.aestronglyMeasurable hl)
      fun s hs _ => hsh1 s hs
  have hshAll : ∀ s : ℝ, 1 ≤ s → wkpNormRescaled (ball 0 (2 * s) \ ball 0 s) q k g ≤
      ENNReal.ofReal (A * (1 + Lc) * s ^ (-(β + k))) := by
    intro s hs
    rcases hs.lt_or_eq with hs | rfl
    · refine (hsh s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ s ^ (-(β + k)) := by positivity
      nlinarith [mul_nonneg (mul_nonneg hA.le hLc) this]
    · refine hS1.trans ?_
      rw [← ENNReal.ofReal_mul hLc, Real.one_rpow, mul_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hT : Integrable (fun x => f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x))) :=
    (hfi.const_mul (r ^ (-(d : ℝ)))).congr (ae_of_all _ fun x => by beta_reduce; ring)
  -- the pieces, then the decomposition (3.105) and the sum over `m`
  exact ofReal_abs_integral_le_of_pieces hβ hKη hKχ hLc hr hA hT
    (piece_zero_le hd hp hψ hf hr hA hKη hMη0 hMη hlocη hB1)
    (piece_one_le hd hp hψ hf hr hA hKχ hLc hMχ0 hMχ hlocχ hB1 hS1)
    (piece_shell_le hd hp hβ hψ hf hr hA hKχ hLc hMχ0 hMχ hlocχ hshAll)

end QSH
