import QuantitativeStochasticHomogenization.AppB.ConvexLipschitz
import QuantitativeStochasticHomogenization.AppC.VitaliCovering

/-!
# Bounded open sets star-shaped with respect to a ball are Lipschitz domains

The generalization of `isLipschitzDomain_of_convex` (AppB/ConvexLipschitz.lean) from convex sets to
sets star-shaped with respect to a ball `B_ε(x₀)`: every segment from a point of `U` to a point of
`B_ε(x₀)` lies in `U` (`isLipschitzDomain_of_starShaped`). The proof is the convex one, whose
convexity is used only through such segments: the vertical slices over the chart contain the
interval from any of their points up to the height of `x₀`, and the Lipschitz bound of the graph
joins a point of `U` to a point of `B_ε(x₀)`. Connectedness comes from star-convexity with respect
to `x₀`.

This is the standard fill behind (3.136) of Lemma 3.31: `B_ρ ∩ U`, for a `C¹` domain `U` and small
`ρ`, is star-shaped with respect to a ball (`exists_starShaped_ball_inter`), hence a bounded
Lipschitz domain, as the global Meyers estimate `theorem_C_7` requires.
-/

open Set
open scoped Matrix NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace StarChart

open ConvexChart

/-- The data of a chart of a set `U` star-shaped with respect to `B_δ(x₀)`, around the axis through
`x₀`. -/
structure StarChartData (U : Set (Vec d)) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (x₀ : Vec d)
    (δ : ℝ) (w₀ : {j : Fin d // j ≠ i} → ℝ) (t₂ C : ℝ) : Prop where
  star : ∀ y ∈ U, ∀ v : Vec d, dot v v < δ ^ 2 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a • y + b • (x₀ + v) ∈ U
  isOpen : IsOpen U
  orth : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ
  delta_pos : 0 < δ
  ball_subset : ∀ v : Vec d, dot v v < δ ^ 2 → x₀ + v ∈ U
  abs_coord_le : ∀ y ∈ U, ∀ j, |y j| ≤ C
  nonneg : 0 ≤ C
  center : Qᵀ *ᵥ embed i w₀ t₂ = x₀

namespace StarChartData

variable {U : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d} {x₀ : Vec d} {δ : ℝ}
  {w₀ : {j : Fin d // j ≠ i} → ℝ} {t₂ C : ℝ}

theorem transpose_mul_self (h : StarChartData U Q i x₀ δ w₀ t₂ C) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 h.orth

theorem mul_transpose_self (h : StarChartData U Q i x₀ δ w₀ t₂ C) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 h.orth

/-- A point over horizontal coordinates close to `w₀`, at the height of `x₀`, lies in `U`. -/
theorem mem_of_close (h : StarChartData U Q i x₀ δ w₀ t₂ C) {u : {j : Fin d // j ≠ i} → ℝ} {X : ℝ}
    (hX : 0 ≤ X) (hdX : (d : ℝ) * X < δ) (hu : ∀ j, |u j - w₀ j| ≤ X) :
    Qᵀ *ᵥ embed i u t₂ ∈ U := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 i.pos
  have e : Qᵀ *ᵥ embed i u t₂ = x₀ + Qᵀ *ᵥ embed i (u - w₀) 0 := by
    rw [embed_eq_add i u w₀ t₂, Matrix.mulVec_add, h.center]
  rw [e]
  apply h.ball_subset
  rw [dot_mulVec_self (by rw [Matrix.transpose_transpose]; exact h.mul_transpose_self)]
  have hsub : ∀ j, |(u - w₀) j| ≤ X := hu
  calc dot (embed i (u - w₀) 0) (embed i (u - w₀) 0) ≤ d * X ^ 2 :=
        dot_le_of_abs_le _ (abs_embed_zero_le i _ hX hsub)
    _ ≤ ((d : ℝ) * X) ^ 2 := by
        have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ d) (by linarith : (0 : ℝ) ≤ d - 1))
          (sq_nonneg X)
        nlinarith
    _ < δ ^ 2 := pow_lt_pow_left₀ hdX (by positivity) two_ne_zero

theorem t₂_mem_slice (h : StarChartData U Q i x₀ δ w₀ t₂ C) {w : {j : Fin d // j ≠ i} → ℝ}
    (hw : dist w w₀ < radius d δ) : t₂ ∈ slice U Q i w := by
  have hδ := h.delta_pos
  refine h.mem_of_close (radius_pos i hδ).le ?_ fun j => (abs_sub_le_dist i w w₀ j).trans hw.le
  rw [mul_radius i]
  linarith

theorem abs_le_of_mem_slice (h : StarChartData U Q i x₀ δ w₀ t₂ C) {w : {j : Fin d // j ≠ i} → ℝ}
    {t : ℝ} (ht : t ∈ slice U Q i w) : |t| ≤ d * C := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 i.pos
  have hy : Qᵀ *ᵥ embed i w t ∈ U := ht
  have h1 : embed i w t = Q *ᵥ (Qᵀ *ᵥ embed i w t) :=
    (mulVec_transpose_mulVec_of_mem_orthogonalGroup h.orth _).symm
  have h2 : dot (embed i w t) (embed i w t) = dot (Qᵀ *ᵥ embed i w t) (Qᵀ *ᵥ embed i w t) := by
    conv_lhs => rw [h1]
    exact dot_mulVec_self h.transpose_mul_self _
  have h3 : t * t ≤ dot (embed i w t) (embed i w t) :=
    calc t * t = embed i w t i * embed i w t i := by rw [embed_apply_self]
      _ ≤ ∑ j, embed i w t j * embed i w t j :=
          Finset.single_le_sum (f := fun j => embed i w t j * embed i w t j)
            (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
      _ = dot (embed i w t) (embed i w t) := rfl
  have h4 := dot_le_of_abs_le _ (h.abs_coord_le _ hy)
  have hD : 0 ≤ (d : ℝ) * C := mul_nonneg (by linarith) h.nonneg
  have h5 : t ^ 2 ≤ ((d : ℝ) * C) ^ 2 := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ d) (by linarith : (0 : ℝ) ≤ d - 1))
      (sq_nonneg C)
    nlinarith
  exact abs_le_of_sq_le_sq h5 hD

theorem bddBelow_slice (h : StarChartData U Q i x₀ δ w₀ t₂ C) (w : {j : Fin d // j ≠ i} → ℝ) :
    BddBelow (slice U Q i w) :=
  ⟨-((d : ℝ) * C), fun _ ht => (abs_le.1 (h.abs_le_of_mem_slice ht)).1⟩

theorem isOpen_slice (h : StarChartData U Q i x₀ δ w₀ t₂ C) (w : {j : Fin d // j ≠ i} → ℝ) :
    IsOpen (slice U Q i w) := by
  have hcont : Continuous fun t : ℝ => Qᵀ *ᵥ embed i w t := by
    refine continuous_const.matrix_mulVec (continuous_pi fun j => ?_)
    by_cases hj : j = i
    · have : (fun t : ℝ => embed i w t j) = fun t => t := by
        funext t
        subst hj
        exact embed_apply_self _ _ _
      rw [this]
      exact continuous_id
    · have : (fun t : ℝ => embed i w t j) = fun _ => w ⟨j, hj⟩ := by
        funext t
        exact embed_apply_of_ne _ _ _ hj
      rw [this]
      exact continuous_const
  exact h.isOpen.preimage hcont

/-- The points of the chart over `u` at the height `t₂` lie in `B_δ(x₀)`. -/
theorem exists_close (h : StarChartData U Q i x₀ δ w₀ t₂ C) {u : {j : Fin d // j ≠ i} → ℝ}
    {X : ℝ} (hX : 0 ≤ X) (hdX : (d : ℝ) * X < δ) (hu : ∀ j, |u j - w₀ j| ≤ X) :
    ∃ v : Vec d, dot v v < δ ^ 2 ∧ Qᵀ *ᵥ embed i u t₂ = x₀ + v := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 i.pos
  refine ⟨Qᵀ *ᵥ embed i (u - w₀) 0, ?_, by rw [embed_eq_add i u w₀ t₂, Matrix.mulVec_add, h.center]⟩
  rw [dot_mulVec_self (by rw [Matrix.transpose_transpose]; exact h.mul_transpose_self)]
  have hsub : ∀ j, |(u - w₀) j| ≤ X := hu
  calc dot (embed i (u - w₀) 0) (embed i (u - w₀) 0) ≤ d * X ^ 2 :=
        dot_le_of_abs_le _ (abs_embed_zero_le i _ hX hsub)
    _ ≤ ((d : ℝ) * X) ^ 2 := by
        have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ d) (by linarith : (0 : ℝ) ≤ d - 1))
          (sq_nonneg X)
        nlinarith
    _ < δ ^ 2 := pow_lt_pow_left₀ hdX (by positivity) two_ne_zero

/-- The segment from a point of `U` to a point of the chart over `u` at the height `t₂`. -/
theorem star_close (h : StarChartData U Q i x₀ δ w₀ t₂ C) {u : {j : Fin d // j ≠ i} → ℝ}
    {X : ℝ} (hX : 0 ≤ X) (hdX : (d : ℝ) * X < δ) (hu : ∀ j, |u j - w₀ j| ≤ X) {y : Vec d}
    (hy : y ∈ U) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • y + b • (Qᵀ *ᵥ embed i u t₂) ∈ U := by
  obtain ⟨v, hv, he⟩ := h.exists_close hX hdX hu
  rw [he]
  exact h.star y hy v hv a b ha hb hab

/-- Over the chart, the slice contains the interval from any of its points up to `t₂`. -/
theorem mem_slice_of_le (h : StarChartData U Q i x₀ δ w₀ t₂ C) {w : {j : Fin d // j ≠ i} → ℝ}
    (hw : dist w w₀ < radius d δ) {a t : ℝ} (ha : a ∈ slice U Q i w) (hat : a ≤ t)
    (ht : t ≤ t₂) : t ∈ slice U Q i w := by
  have hδ := h.delta_pos
  rcases hat.eq_or_lt with rfl | hat'
  · exact ha
  have ha2 : a < t₂ := hat'.trans_le ht
  set l : ℝ := (t - a) / (t₂ - a) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
  have hl1 : l ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hX : ∀ j, |w j - w₀ j| ≤ radius d δ := fun j => (abs_sub_le_dist i w w₀ j).trans hw.le
  have hdX : (d : ℝ) * radius d δ < δ := by rw [mul_radius i]; linarith
  have hc := h.star_close (radius_pos i hδ).le hdX hX ha (by linarith : 0 ≤ 1 - l) hl0
    (by ring)
  have hw' : (1 - l) • w + l • w = w := by rw [← add_smul, sub_add_cancel, one_smul]
  have e := mulVec_embed_comb Q i (1 - l) l w w a t₂
  rw [hw'] at e
  have ht' : (1 - l) * a + l * t₂ = t := by
    have hne : t₂ - a ≠ 0 := (sub_pos.2 ha2).ne'
    rw [hl]
    field_simp
    ring
  rw [ht'] at e
  show Qᵀ *ᵥ embed i w t ∈ U
  rw [e]
  exact hc

/-- Over the chart, a point below `t₂` lies in `U` exactly when it is above the graph. -/
theorem mem_slice_iff_lt (h : StarChartData U Q i x₀ δ w₀ t₂ C) {w : {j : Fin d // j ≠ i} → ℝ}
    (hw : dist w w₀ < radius d δ) {t : ℝ} (ht : t < t₂) :
    t ∈ slice U Q i w ↔ sInf (slice U Q i w) < t := by
  constructor
  · intro htm
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((h.isOpen_slice w).mem_nhds htm)
    have hmem : t - ε / 2 ∈ slice U Q i w := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [abs_lt]
      constructor <;> linarith)
    have := csInf_le (h.bddBelow_slice w) hmem
    linarith
  · intro hlt
    obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt ⟨t₂, h.t₂_mem_slice hw⟩ hlt
    exact h.mem_slice_of_le hw ha hat.le ht.le

/-- The graph is Lipschitz over the horizontal ball of radius `radius d δ`: one direction. -/
theorem sInf_slice_le (h : StarChartData U Q i x₀ δ w₀ t₂ C) {w w' : {j : Fin d // j ≠ i} → ℝ}
    (hw : dist w w₀ < radius d δ) (hw' : dist w' w₀ < radius d δ) :
    sInf (slice U Q i w') ≤ sInf (slice U Q i w) + 4 * d * (d * C) / δ * dist w w' := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 i.pos
  have hd0 : (0 : ℝ) < d := by linarith
  have hδ := h.delta_pos
  have hr0 := radius_pos i hδ
  have hdr : (d : ℝ) * radius d δ = δ / 4 := mul_radius i δ
  have hD0 : 0 ≤ (d : ℝ) * C := mul_nonneg hd0.le h.nonneg
  have hM0 : 0 ≤ dist w w' := dist_nonneg
  have hMr : dist w w' < 2 * radius d δ := by
    have := dist_triangle_right w w' w₀
    linarith
  have hM2 : 2 * d * dist w w' < δ := by
    have := mul_lt_mul_of_pos_left hMr hd0
    linarith
  have hs₀0 : 0 ≤ 2 * d * dist w w' / δ := by positivity
  have hs₀1 : 2 * d * dist w w' / δ < 1 := (div_lt_one hδ).2 hM2
  have key : ∀ ε : ℝ, 0 < ε →
      sInf (slice U Q i w') ≤ sInf (slice U Q i w) + 2 * ((d : ℝ) * C) *
        (2 * d * dist w w' / δ) + ε := by
    intro ε hε
    set D : ℝ := (d : ℝ) * C with hD
    set s₀ : ℝ := 2 * d * dist w w' / δ with hs₀
    set M : ℝ := dist w w' with hM
    set η : ℝ := min (ε / (4 * D + 2)) ((1 - s₀) / 2) with hη
    have hη0 : 0 < η := lt_min (by positivity) (by linarith)
    have hη1 : η ≤ ε / (4 * D + 2) := min_le_left _ _
    have hη2 : η ≤ (1 - s₀) / 2 := min_le_right _ _
    set s : ℝ := s₀ + η with hs
    have hs0 : 0 < s := by linarith
    have hs1 : s < 1 := by linarith
    have hsδ : 2 * d * M < s * δ := by
      have := (div_lt_iff₀ hδ).1 (show s₀ < s by linarith)
      linarith
    obtain ⟨t₁, ht₁, ht₁lt⟩ := exists_lt_of_csInf_lt ⟨t₂, h.t₂_mem_slice hw⟩
      (show sInf (slice U Q i w) < sInf (slice U Q i w) + ε / 2 by linarith)
    set u : {j : Fin d // j ≠ i} → ℝ := w + s⁻¹ • (w' - w) with hu
    have hX : ∀ j, |u j - w₀ j| ≤ radius d δ + M / s := by
      intro j
      have e : u j - w₀ j = (w j - w₀ j) + (w' j - w j) / s := by
        simp only [hu, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [e]
      calc |(w j - w₀ j) + (w' j - w j) / s| ≤ |w j - w₀ j| + |(w' j - w j) / s| :=
            abs_add_le _ _
        _ ≤ radius d δ + M / s := by
            refine add_le_add ((abs_sub_le_dist i w w₀ j).trans hw.le) ?_
            rw [abs_div, abs_of_pos hs0]
            have : |w' j - w j| ≤ M := by
              rw [dist_comm] at hM
              exact hM ▸ abs_sub_le_dist i w' w j
            gcongr
    have hdX : (d : ℝ) * (radius d δ + M / s) < δ := by
      have : (d : ℝ) * (M / s) < δ / 2 := by
        rw [← mul_div_assoc, div_lt_iff₀ hs0]
        linarith
      rw [mul_add, hdr]
      linarith
    have hP := h.star_close (by positivity) hdX hX ht₁ (by linarith : 0 ≤ 1 - s) hs0.le (by ring)
    rw [← mulVec_embed_comb] at hP
    have hu' : (1 - s) • w + s • u = w' := by
      funext j
      simp only [hu, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination (w' j - w j) * (mul_inv_cancel₀ hs0.ne')
    rw [hu'] at hP
    have hγ := csInf_le (h.bddBelow_slice w') (show (1 - s) * t₁ + s * t₂ ∈ slice U Q i w' from hP)
    have hb₁ := abs_le.1 (h.abs_le_of_mem_slice ht₁)
    have hb₂ := abs_le.1 (h.abs_le_of_mem_slice (h.t₂_mem_slice hw))
    have h6 : s * (t₂ - t₁) ≤ s * (2 * D) :=
      mul_le_mul_of_nonneg_left (by linarith [hb₁.1, hb₂.2]) hs0.le
    have h7 : 2 * D * η ≤ ε / 2 := by
      calc 2 * D * η ≤ 2 * D * (ε / (4 * D + 2)) :=
            mul_le_mul_of_nonneg_left hη1 (by positivity)
        _ ≤ ε / 2 := by
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith
    have h8 : (1 - s) * t₁ + s * t₂ = t₁ + s * (t₂ - t₁) := by ring
    have h9 : s * (2 * D) = 2 * D * s₀ + 2 * D * η := by rw [hs]; ring
    linarith
  have := le_of_forall_pos_le_add (a := sInf (slice U Q i w'))
    (b := sInf (slice U Q i w) + 2 * ((d : ℝ) * C) * (2 * d * dist w w' / δ)) key
  calc sInf (slice U Q i w') ≤ sInf (slice U Q i w) + 2 * ((d : ℝ) * C) *
        (2 * d * dist w w' / δ) := this
    _ = sInf (slice U Q i w) + 4 * d * (d * C) / δ * dist w w' := by ring

/-- The chart of a bounded set star-shaped with respect to `B_δ(x₀)`: over the horizontal ball of radius `radius d δ` around `w₀`
and below the height `t₂`, `U` is the region above a Lipschitz graph. -/
theorem exists_graph (h : StarChartData U Q i x₀ δ w₀ t₂ C) :
    ∃ (N : Set (Vec d)) (W : Set ({j : Fin d // j ≠ i} → ℝ))
      (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (L : ℝ≥0),
      IsOpen N ∧ IsOpen W ∧ MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W ∧
      LipschitzOnWith L γ W ∧
      U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i} ∧
      ∀ y, coordsExcept i (Q *ᵥ y) = w₀ → (Q *ᵥ y) i < t₂ → y ∈ N := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 i.pos
  have hδ := h.delta_pos
  have hr0 := radius_pos i hδ
  have hL : 0 ≤ 4 * (d : ℝ) * (d * C) / δ :=
    div_nonneg (mul_nonneg (by linarith) (mul_nonneg (by linarith) h.nonneg)) hδ.le
  have hQc : Continuous fun y : Vec d => Q *ᵥ y := continuous_const.matrix_mulVec continuous_id
  have hcw : Continuous fun y : Vec d => coordsExcept i (Q *ᵥ y) :=
    (continuous_coordsExcept i).comp hQc
  refine ⟨{y | coordsExcept i (Q *ᵥ y) ∈ Metric.ball w₀ (radius d δ) ∧ (Q *ᵥ y) i < t₂},
    Metric.ball w₀ (radius d δ), fun w => sInf (slice U Q i w), Real.toNNReal
      (4 * d * (d * C) / δ), ?_, Metric.isOpen_ball, fun y hy => hy.1, ?_, ?_, ?_⟩
  · exact (Metric.isOpen_ball.preimage hcw).inter
      (isOpen_lt ((continuous_apply i).comp hQc) continuous_const)
  · refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_
    rw [Real.coe_toNNReal _ hL, Real.dist_eq, abs_le]
    have hw1 : dist w w₀ < radius d δ := hw
    have hw2 : dist w' w₀ < radius d δ := hw'
    have h1 := h.sInf_slice_le hw1 hw2
    have h2 := h.sInf_slice_le hw2 hw1
    rw [dist_comm w' w] at h2
    constructor <;> linarith
  · ext y
    constructor
    · rintro ⟨hyU, hyN⟩
      refine ⟨hyN, ?_⟩
      have hyU' : (embed i (coordsExcept i (Q *ᵥ y)) ((Q *ᵥ y) i)) = Q *ᵥ y :=
        embed_coordsExcept i _
      have : (Q *ᵥ y) i ∈ slice U Q i (coordsExcept i (Q *ᵥ y)) := by
        rw [mem_slice_iff, hyU', Matrix.mulVec_mulVec, h.transpose_mul_self, Matrix.one_mulVec]
        exact hyU
      exact (h.mem_slice_iff_lt hyN.1 hyN.2).1 this
    · rintro ⟨hyN, hlt⟩
      refine ⟨?_, hyN⟩
      have := (h.mem_slice_iff_lt hyN.1 hyN.2).2 hlt
      rw [mem_slice_iff, embed_coordsExcept, Matrix.mulVec_mulVec, h.transpose_mul_self,
        Matrix.one_mulVec] at this
      exact this
  · intro y hy hlt
    refine ⟨?_, hlt⟩
    rw [hy]
    exact Metric.mem_ball_self hr0

end StarChartData

end StarChart

open StarChart

/-- **Bounded open sets star-shaped with respect to a ball are Lipschitz domains** (Definition
B.1), the generalization of `isLipschitzDomain_of_convex` used for `B_ρ ∩ U` (Lemma 3.31, global
Meyers estimate Theorem C.7). Near a boundary point `x`, the axis is the line through `x` and the
centre `x₀` of the ball; over the space of horizontal coordinates (orthogonal to it), `U` is the
region above the graph of a Lipschitz function. -/
theorem isLipschitzDomain_of_starShaped {U : Set (Vec d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {x₀ : Vec d} {ε : ℝ} (hε : 0 < ε) (hx₀U : ball x₀ ε ⊆ U)
    (hstar : ∀ y ∈ U, ∀ w ∈ ball x₀ ε, segment ℝ w y ⊆ U) : IsLipschitzDomain U := by
  have hx₀ : x₀ ∈ U := hx₀U (mem_ball_self_of_pos x₀ hε)
  have hsc : StarConvex ℝ x₀ U := by
    intro y hy a b ha hb hab
    exact hstar y hy x₀ (mem_ball_self_of_pos x₀ hε) ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hU, ⟨⟨x₀, hx₀⟩, (hsc.isPathConnected hx₀).isConnected.isPreconnected⟩, fun x hx => ?_⟩
  have hxU : x ∉ U := by
    have := hx.2
    rwa [hU.interior_eq] at this
  have hxne : x₀ ≠ x := fun h => hxU (h ▸ hx₀)
  obtain ⟨i⟩ : Nonempty (Fin d) := by
    by_contra hd
    rw [not_nonempty_iff] at hd
    exact hxne (Subsingleton.elim _ _)
  -- the ball around `x₀`
  have hball : ∀ v : Vec d, dot v v < ε ^ 2 → x₀ + v ∈ ball x₀ ε := by
    intro v hv
    show euclideanNorm (x₀ + v - x₀) < ε
    rw [add_sub_cancel_left]
    exact (Real.sqrt_lt' hε).2 hv
  have hstar' : ∀ y ∈ U, ∀ v : Vec d, dot v v < ε ^ 2 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • y + b • (x₀ + v) ∈ U := fun y hy v hv a b ha hb hab =>
    hstar y hy _ (hball v hv) ⟨b, a, hb, ha, by linarith, by rw [add_comm]⟩
  -- the bound on `U`
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hbound : ∀ y ∈ U, ∀ j, |y j| ≤ C := fun y hy j => by
    have := (norm_le_pi_norm y j).trans (hC y hy)
    rwa [Real.norm_eq_abs] at this
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hbound x₀ hx₀ i)
  -- the rotation
  have hq : 0 < dot (x₀ - x) (x₀ - x) := by
    have h0 : 0 ≤ dot (x₀ - x) (x₀ - x) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine lt_of_le_of_ne h0 fun h1 => hxne ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((x₀ - x) j))).1 h1.symm
    ext j
    have h2 := mul_self_eq_zero.1 (this j (Finset.mem_univ j))
    simpa [sub_eq_zero] using h2
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = √(dot (x₀ - x) (x₀ - x)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.sqrt_pos.2 hq
  have hρ2 : ρ ^ 2 = dot (x₀ - x) (x₀ - x) := by rw [hρ]; exact Real.sq_sqrt hq.le
  obtain ⟨u, hu⟩ : ∃ u : Vec d, u = ρ⁻¹ • (x - x₀) := ⟨_, rfl⟩
  have hu1 : dot u u = 1 := by
    have : dot u u = ρ⁻¹ ^ 2 * dot (x₀ - x) (x₀ - x) := by
      rw [hu]
      simp only [dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum, sq]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, ← hρ2]
    field_simp
  have hQ := ConvexChart.householder_mem_orthogonalGroup (u + unitVector i)
  set Q := BallChart.householder (u + unitVector i) with hQdef
  have hQx : Q *ᵥ (x - x₀) = (-ρ) • unitVector i := by
    have h1 : x - x₀ = ρ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
    rw [h1, Matrix.mulVec_smul, BallChart.householder_mulVec_unit i hu1, smul_neg, neg_smul]
  have hQxj : ∀ j, (Q *ᵥ x) j - (Q *ᵥ x₀) j = -ρ * unitVector i j := fun j => by
    have := congrFun hQx j
    rwa [Matrix.mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  have hemb : ConvexChart.embed i (coordsExcept i (Q *ᵥ x)) ((Q *ᵥ x₀) i) = Q *ᵥ x₀ := by
    ext j
    by_cases hj : j = i
    · subst hj
      exact ConvexChart.embed_apply_self _ _ _
    · rw [ConvexChart.embed_apply_of_ne _ _ _ hj]
      have := hQxj j
      simp only [unitVector, Pi.single_apply, hj, ite_false, mul_zero] at this
      change (Q *ᵥ x) j = (Q *ᵥ x₀) j
      linarith
  have hQt : Qᵀ *ᵥ (Q *ᵥ x₀) = x₀ := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ,
      Matrix.one_mulVec]
  have hdata : StarChartData U Q i x₀ ε (coordsExcept i (Q *ᵥ x)) ((Q *ᵥ x₀) i) C :=
    ⟨hstar', hU, hQ, hε, fun v hv => hx₀U (hball v hv), hbound, hC0, by rw [hemb, hQt]⟩
  obtain ⟨N, W, γ, L, hNo, hWo, hmaps, hlip, hset, hmem⟩ := hdata.exists_graph
  refine ⟨N, hNo, hmem x rfl ?_, Q, hQ, i, γ, W, hWo, hmaps,
    isCkAlphaOn_zero_one_iff.2 ⟨L, hlip⟩, hset⟩
  have := hQxj i
  simp only [unitVector, Pi.single_eq_same, mul_one] at this
  linarith

end QSH
