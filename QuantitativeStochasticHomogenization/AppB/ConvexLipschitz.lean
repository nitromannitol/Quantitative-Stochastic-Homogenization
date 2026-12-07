import QuantitativeStochasticHomogenization.Ch11.Sec05.BallLipschitzDomain

/-!
# Bounded convex open sets are Lipschitz domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Definition B.1: a nonempty bounded open convex set `U ⊆ ℝ^d` is a Lipschitz domain
(`isLipschitzDomain_of_convex`), for the one-sided orthogonal chart convention of
`IsLipschitzDomain`.

Fix `x₀ ∈ U` and `δ > 0` with `B_δ(x₀) ⊆ U`. For `x ∈ ∂U` let `Q` be a Householder reflection
sending `(x₀ - x) / |x₀ - x|` to `e_i`. In the coordinates `z = Q y`, the point `x` and the center
`x₀` have the same horizontal coordinates `w₀`, and the vertical coordinate of `x₀` is `t₂`. Over
a horizontal sup-ball of radius `δ / (4 d)` around `w₀`, the vertical slice of `U` is an interval
containing `t₂`, and `U` lies above the graph `γ(w) = inf (slice w)` in the region `z_i < t₂`.
The graph is Lipschitz: for `w, w'` in the ball and a point `(w, t₁)` of `U`, convexity of `U`
applied to `(w, t₁)` and to a point of `B_δ(x₀)` gives a point of `U` over `w'` at height
`t₁ + s (t₂ - t₁)` for every `s` larger than a multiple of `|w - w'| / δ`; the vertical extent of
`U` is bounded by the boundedness of `U`.
-/

open Set
open scoped Matrix NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace ConvexChart

open BallChart (householder householder_mulVec_unit)

/-- The point of `ℝ^d` with horizontal coordinates `w` and `i`-th coordinate `t`. -/
def embed (i : Fin d) (w : {j : Fin d // j ≠ i} → ℝ) (t : ℝ) : Vec d :=
  fun j => if h : j = i then t else w ⟨j, h⟩

theorem embed_apply_self (i : Fin d) (w : {j : Fin d // j ≠ i} → ℝ) (t : ℝ) :
    embed i w t i = t := by
  simp [embed]

theorem embed_apply_of_ne (i : Fin d) (w : {j : Fin d // j ≠ i} → ℝ) (t : ℝ) {j : Fin d}
    (h : j ≠ i) : embed i w t j = w ⟨j, h⟩ := by
  simp [embed, h]

theorem embed_coordsExcept (i : Fin d) (y : Vec d) : embed i (coordsExcept i y) (y i) = y := by
  ext j
  by_cases h : j = i
  · subst h
    exact embed_apply_self _ _ _
  · rw [embed_apply_of_ne _ _ _ h]
    rfl

theorem embed_add_smul (i : Fin d) (a b : ℝ) (w v : {j : Fin d // j ≠ i} → ℝ) (t t' : ℝ) :
    embed i (a • w + b • v) (a * t + b * t') = a • embed i w t + b • embed i v t' := by
  ext j
  by_cases h : j = i
  · subst h
    simp [embed_apply_self]
  · simp [embed_apply_of_ne _ _ _ h]

theorem embed_eq_add (i : Fin d) (u w₀ : {j : Fin d // j ≠ i} → ℝ) (t : ℝ) :
    embed i u t = embed i w₀ t + embed i (u - w₀) 0 := by
  ext j
  by_cases h : j = i
  · subst h
    simp [embed_apply_self]
  · simp [embed_apply_of_ne _ _ _ h]

theorem dot_mulVec_self {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ * A = 1) (v : Vec d) :
    dot (A *ᵥ v) (A *ᵥ v) = dot v v := by
  show (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hA,
    Matrix.vecMul_one]

theorem dot_le_of_abs_le (v : Vec d) {X : ℝ} (hv : ∀ j, |v j| ≤ X) :
    dot v v ≤ d * X ^ 2 := by
  calc dot v v = ∑ j, v j * v j := rfl
    _ ≤ ∑ _j : Fin d, X ^ 2 := Finset.sum_le_sum fun j _ => by
        have h1 := mul_self_le_mul_self (abs_nonneg (v j)) (hv j)
        rw [abs_mul_abs_self] at h1
        nlinarith
    _ = d * X ^ 2 := by simp

theorem abs_embed_zero_le (i : Fin d) (a : {j : Fin d // j ≠ i} → ℝ) {X : ℝ} (hX : 0 ≤ X)
    (ha : ∀ j, |a j| ≤ X) (j : Fin d) : |embed i a 0 j| ≤ X := by
  by_cases h : j = i
  · subst h
    rw [embed_apply_self, abs_zero]
    exact hX
  · rw [embed_apply_of_ne _ _ _ h]
    exact ha _

theorem abs_sub_le_dist (i : Fin d) (w w' : {j : Fin d // j ≠ i} → ℝ) (j : {j : Fin d // j ≠ i}) :
    |w j - w' j| ≤ dist w w' := by
  have := dist_le_pi_dist w w' j
  rwa [Real.dist_eq] at this

/-- The horizontal radius of the chart. -/
def radius (d : ℕ) (δ : ℝ) : ℝ := δ / (4 * d)

theorem radius_pos (i : Fin d) {δ : ℝ} (hδ : 0 < δ) : 0 < radius d δ := by
  have : (0 : ℝ) < d := Nat.cast_pos.2 i.pos
  unfold radius
  positivity

theorem mul_radius (i : Fin d) (δ : ℝ) : (d : ℝ) * radius d δ = δ / 4 := by
  have : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 i.pos).ne'
  unfold radius
  field_simp

/-- The vertical slice of `U` over the horizontal coordinates `w`, in the coordinates `z = Q y`. -/
def slice (U : Set (Vec d)) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (w : {j : Fin d // j ≠ i} → ℝ) : Set ℝ :=
  {t | Qᵀ *ᵥ embed i w t ∈ U}

theorem mem_slice_iff {U : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d}
    {w : {j : Fin d // j ≠ i} → ℝ} {t : ℝ} :
    t ∈ slice U Q i w ↔ Qᵀ *ᵥ embed i w t ∈ U := Iff.rfl

theorem mulVec_embed_comb (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (a b : ℝ)
    (w v : {j : Fin d // j ≠ i} → ℝ) (t t' : ℝ) :
    Qᵀ *ᵥ embed i (a • w + b • v) (a * t + b * t') =
      a • (Qᵀ *ᵥ embed i w t) + b • (Qᵀ *ᵥ embed i v t') := by
  rw [embed_add_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- The data of a chart of a convex set `U` around the axis through `x₀`. -/
structure ChartData (U : Set (Vec d)) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (x₀ : Vec d)
    (δ : ℝ) (w₀ : {j : Fin d // j ≠ i} → ℝ) (t₂ C : ℝ) : Prop where
  convex : Convex ℝ U
  isOpen : IsOpen U
  orth : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ
  delta_pos : 0 < δ
  ball_subset : ∀ v : Vec d, dot v v < δ ^ 2 → x₀ + v ∈ U
  abs_coord_le : ∀ y ∈ U, ∀ j, |y j| ≤ C
  nonneg : 0 ≤ C
  center : Qᵀ *ᵥ embed i w₀ t₂ = x₀

namespace ChartData

variable {U : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d} {x₀ : Vec d} {δ : ℝ}
  {w₀ : {j : Fin d // j ≠ i} → ℝ} {t₂ C : ℝ}

theorem transpose_mul_self (h : ChartData U Q i x₀ δ w₀ t₂ C) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 h.orth

theorem mul_transpose_self (h : ChartData U Q i x₀ δ w₀ t₂ C) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 h.orth

/-- A point over horizontal coordinates close to `w₀`, at the height of `x₀`, lies in `U`. -/
theorem mem_of_close (h : ChartData U Q i x₀ δ w₀ t₂ C) {u : {j : Fin d // j ≠ i} → ℝ} {X : ℝ}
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

theorem t₂_mem_slice (h : ChartData U Q i x₀ δ w₀ t₂ C) {w : {j : Fin d // j ≠ i} → ℝ}
    (hw : dist w w₀ < radius d δ) : t₂ ∈ slice U Q i w := by
  have hδ := h.delta_pos
  refine h.mem_of_close (radius_pos i hδ).le ?_ fun j => (abs_sub_le_dist i w w₀ j).trans hw.le
  rw [mul_radius i]
  linarith

theorem abs_le_of_mem_slice (h : ChartData U Q i x₀ δ w₀ t₂ C) {w : {j : Fin d // j ≠ i} → ℝ}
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

theorem bddBelow_slice (h : ChartData U Q i x₀ δ w₀ t₂ C) (w : {j : Fin d // j ≠ i} → ℝ) :
    BddBelow (slice U Q i w) :=
  ⟨-((d : ℝ) * C), fun _ ht => (abs_le.1 (h.abs_le_of_mem_slice ht)).1⟩

theorem isOpen_slice (h : ChartData U Q i x₀ δ w₀ t₂ C) (w : {j : Fin d // j ≠ i} → ℝ) :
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

theorem convex_slice (h : ChartData U Q i x₀ δ w₀ t₂ C) (w : {j : Fin d // j ≠ i} → ℝ) :
    Convex ℝ (slice U Q i w) := by
  intro t ht t' ht' a b ha hb hab
  have hc := h.convex ht ht' ha hb hab
  have hw : a • w + b • w = w := by rw [← add_smul, hab, one_smul]
  have e := mulVec_embed_comb Q i a b w w t t'
  rw [hw] at e
  show Qᵀ *ᵥ embed i w (a • t + b • t') ∈ U
  simpa only [smul_eq_mul, e] using hc

/-- Over the chart, a point below `t₂` lies in `U` exactly when it is above the graph. -/
theorem mem_slice_iff_lt (h : ChartData U Q i x₀ δ w₀ t₂ C) {w : {j : Fin d // j ≠ i} → ℝ}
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
    exact (convex_iff_ordConnected.1 (h.convex_slice w)).out ha (h.t₂_mem_slice hw)
      ⟨hat.le, ht.le⟩

/-- The graph is Lipschitz over the horizontal ball of radius `radius d δ`: one direction. -/
theorem sInf_slice_le (h : ChartData U Q i x₀ δ w₀ t₂ C) {w w' : {j : Fin d // j ≠ i} → ℝ}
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
    have hp₂ := h.mem_of_close (by positivity) hdX hX
    have hP := h.convex ht₁ hp₂ (by linarith : 0 ≤ 1 - s) hs0.le (by ring)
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

/-- The chart of a bounded convex set: over the horizontal ball of radius `radius d δ` around `w₀`
and below the height `t₂`, `U` is the region above a Lipschitz graph. -/
theorem exists_graph (h : ChartData U Q i x₀ δ w₀ t₂ C) :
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

end ChartData

private theorem householder_mul_self (v : Vec d) : householder v * householder v = 1 := by
  by_cases hv : dot v v = 0
  · simp [householder, hv]
  · have h : Matrix.vecMulVec v v * Matrix.vecMulVec v v = dot v v • Matrix.vecMulVec v v := by
      rw [Matrix.vecMulVec_mul_vecMulVec]
      ext a b
      simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
      simp only [Pi.smul_apply, smul_eq_mul, dot]
      ring
    rw [householder]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, h]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring

theorem householder_mem_orthogonalGroup (v : Vec d) :
    householder v ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hsymm : (householder v)ᵀ = householder v := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rfl
    · simp [householder, Matrix.vecMulVec, mul_comm, hab, Ne.symm hab]
  rw [hsymm]
  exact householder_mul_self v

end ConvexChart

/-- **Bounded convex open sets are Lipschitz domains** (Definition B.1). Near a boundary point
`x`, the axis is the line through `x` and a fixed interior point `x₀`; over the space of horizontal coordinates
(orthogonal to it), `U` is the region above the graph of a Lipschitz function. -/
theorem isLipschitzDomain_of_convex {U : Set (Vec d)} (hU : IsOpen U) (hne : U.Nonempty)
    (hc : Convex ℝ U) (hb : Bornology.IsBounded U) : IsLipschitzDomain U := by
  refine ⟨hU, ⟨hne, hc.isPreconnected⟩, fun x hx => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hxU : x ∉ U := by
    have := hx.2
    rwa [hU.interior_eq] at this
  have hxne : x₀ ≠ x := fun h => hxU (h ▸ hx₀)
  obtain ⟨i⟩ : Nonempty (Fin d) := by
    by_contra hd
    rw [not_nonempty_iff] at hd
    exact hxne (Subsingleton.elim _ _)
  -- a ball around `x₀`
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hball : ∀ v : Vec d, dot v v < ε ^ 2 → x₀ + v ∈ U := by
    intro v hv
    apply hεU
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
    intro j
    rw [Real.norm_eq_abs]
    refine abs_lt_of_sq_lt_sq ?_ hε.le
    have : v j * v j ≤ dot v v :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ j)
    nlinarith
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
  have hdata : ConvexChart.ChartData U Q i x₀ ε (coordsExcept i (Q *ᵥ x)) ((Q *ᵥ x₀) i) C :=
    ⟨hc, hU, hQ, hε, hball, hbound, hC0, by rw [hemb, hQt]⟩
  obtain ⟨N, W, γ, L, hNo, hWo, hmaps, hlip, hset, hmem⟩ := hdata.exists_graph
  refine ⟨N, hNo, hmem x rfl ?_, Q, hQ, i, γ, W, hWo, hmaps,
    isCkAlphaOn_zero_one_iff.2 ⟨L, hlip⟩, hset⟩
  have := hQxj i
  simp only [unitVector, Pi.single_eq_same, mul_one] at this
  linarith

end QSH
