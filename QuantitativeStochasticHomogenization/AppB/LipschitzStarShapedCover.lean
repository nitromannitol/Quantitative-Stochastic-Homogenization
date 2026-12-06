import QuantitativeStochasticHomogenization.AppB.DefinitionB1

/-!
# Bounded Lipschitz domains are covered by finitely many star-shaped pieces

A step of Proposition B.11 (Sobolev–Poincaré–Wirtinger inequality) on bounded Lipschitz domains
(Definition B.1). The Sobolev–Poincaré inequality is known on star-shaped pieces, and a Lipschitz
domain is a finite union of such pieces.

* `exists_starShaped_nhds_of_mem_frontier`: every boundary point `z` of a Lipschitz domain `U` has
  an open neighbourhood `N'` and an open convex set `S ⊆ U ∩ N'` such that the segment from every
  point of `U ∩ N'` to every point of `S` lies in `U ∩ N'`. In a one-sided chart
  `U ∩ N = {y ∈ N : γ(y') < y_i}` with `γ` `L`-Lipschitz and `N'` a box around `z`, the set `S` is
  a small ball around the point of height `H` above `z`, with `H > (3 L + 1) ρ` for `ρ` the
  horizontal radius of `N'`. A point of `S` then lies above the cone of slope `L` through any point
  of the graph over `N'`, so the segment from a point of `U ∩ N'` to a point of `S` stays above the
  graph.
* `exists_finite_starShaped_cover`: a bounded Lipschitz domain is the union of finitely many open
  pieces, each star-shaped with respect to an open convex set, and any two pieces are joined by a
  chain of pieces with consecutive pieces intersecting. The pieces come from the boundary points
  (a finite subcover of the compact set `closure U`) and from balls at interior points; the chain
  property follows from the connectedness of `U`.
-/

open Set
open scoped NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

namespace StarShapedCover

/-- The box `{y : ‖y' - p'‖ < ρ_h, |y_i - p_i| < ρ_v}` in the coordinates of a chart. -/
private def box (i : Fin d) (p : Vec d) (ρh ρv : ℝ) : Set (Vec d) :=
  {y | ‖coordsExcept i y - coordsExcept i p‖ < ρh ∧ |y i - p i| < ρv}

private theorem isOpen_box (i : Fin d) (p : Vec d) (ρh ρv : ℝ) : IsOpen (box i p ρh ρv) := by
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (((continuous_coordsExcept i).sub continuous_const).norm) continuous_const
  · exact isOpen_lt (((continuous_apply i).sub continuous_const).abs) continuous_const

private def horL (i : Fin d) : Vec d →ₗ[ℝ] ({j : Fin d // j ≠ i} → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Subtype.val : {j : Fin d // j ≠ i} → Fin d)

private theorem convex_box (i : Fin d) (p : Vec d) (ρh ρv : ℝ) : Convex ℝ (box i p ρh ρv) := by
  have h : box i p ρh ρv = horL i ⁻¹' Metric.ball (coordsExcept i p) ρh ∩
      (LinearMap.proj i : Vec d →ₗ[ℝ] ℝ) ⁻¹' Metric.ball (p i) ρv := by
    ext y
    simp only [box, mem_ofPred_eq, mem_inter_iff, mem_preimage, Metric.mem_ball, dist_eq_norm]
    rfl
  rw [h]
  exact ((convex_ball _ _).linear_preimage _).inter ((convex_ball _ _).linear_preimage _)

private theorem norm_sub_lt_of_mem_box {i : Fin d} {p y : Vec d} {ρh δ : ℝ} (hδ : 0 < δ)
    (hρδ : ρh ≤ δ) (hy : y ∈ box i p ρh δ) : ‖y - p‖ < δ := by
  rw [pi_norm_lt_iff hδ]
  intro j
  rw [Real.norm_eq_abs, Pi.sub_apply]
  by_cases hj : j = i
  · subst hj
    exact hy.2
  · have h1 : ‖(coordsExcept i y - coordsExcept i p) ⟨j, hj⟩‖ ≤
        ‖coordsExcept i y - coordsExcept i p‖ := norm_le_pi_norm _ _
    rw [Real.norm_eq_abs] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hy.1 hρδ)

/-- A point near the centre `p + H e_i` lies in the box and above the graph level `p_i + H - ρ`. -/
private theorem mem_box_of_norm_sub_lt {i : Fin d} {p b : Vec d} {ρh H δ : ℝ} (hρ : 0 < ρh)
    (hH : 0 ≤ H) (hHδ : H + ρh ≤ δ) (hb : ‖b - (p + H • Pi.single i 1)‖ < ρh) :
    b ∈ box i p ρh δ ∧ p i + H - ρh < b i := by
  rw [pi_norm_lt_iff hρ] at hb
  have hvert := hb i
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one, abs_lt] at hvert
  refine ⟨⟨?_, ?_⟩, by linarith [hvert.1]⟩
  · rw [pi_norm_lt_iff hρ]
    intro j
    have hj := hb j.1
    rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne j.2, smul_zero, add_zero]
      at hj
    simpa [coordsExcept] using hj
  · rw [abs_lt]
    constructor <;> linarith [hvert.1, hvert.2]

/-- **Segments from the graph region to a ball high above it stay in the region.** If `γ` is
`L`-Lipschitz on the horizontal coordinates of the ball `‖y - p‖ < δ` and `γ(p') = p_i`, the points
of the box above the graph form a set which is star-shaped with respect to every ball of radius
`ρ` around `p + H e_i`, provided `(3 L + 1) ρ < H` and `H + ρ ≤ δ`. -/
private theorem mem_graphRegion_of_mem_segment {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} {L : ℝ≥0}
    (hγ : LipschitzOnWith L γ W) {p : Vec d} (hp : γ (coordsExcept i p) = p i) {δ ρh H : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρh) (hH : 0 ≤ H) (hHδ : H + ρh ≤ δ) (hHρ : (3 * (L : ℝ) + 1) * ρh < H)
    (hW : ∀ y, ‖y - p‖ < δ → coordsExcept i y ∈ W) {a b c : Vec d} (ha : a ∈ box i p ρh δ)
    (haγ : γ (coordsExcept i a) < a i) (hb : ‖b - (p + H • Pi.single i 1)‖ < ρh)
    (hc : c ∈ segment ℝ a b) : c ∈ box i p ρh δ ∧ γ (coordsExcept i c) < c i := by
  have hρδ : ρh ≤ δ := by linarith
  have hL : (0 : ℝ) ≤ L := L.2
  obtain ⟨hbbox, hbi⟩ := mem_box_of_norm_sub_lt hρ hH hHδ hb
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hc
  have hcbox : s • a + t • b ∈ box i p ρh δ := convex_box i p ρh δ ha hbbox hs ht hst
  have lip : ∀ y y' : Vec d, ‖y - p‖ < δ → ‖y' - p‖ < δ →
      |γ (coordsExcept i y) - γ (coordsExcept i y')| ≤
        L * ‖coordsExcept i y - coordsExcept i y'‖ := fun y y' hy hy' => by
    have := hγ.dist_le_mul _ (hW y hy) _ (hW y' hy')
    rwa [Real.dist_eq, dist_eq_norm] at this
  have hpp : ‖p - p‖ < δ := by simpa using hδ
  have han : ‖a - p‖ < δ := norm_sub_lt_of_mem_box hδ hρδ ha
  have hcn : ‖s • a + t • b - p‖ < δ := norm_sub_lt_of_mem_box hδ hρδ hcbox
  refine ⟨hcbox, ?_⟩
  -- the graph at `a` and at `c`
  have h1 := lip a p han hpp
  rw [hp, abs_le] at h1
  have h2 := lip (s • a + t • b) a hcn han
  rw [abs_le] at h2
  have e : coordsExcept i (s • a + t • b) - coordsExcept i a =
      t • (coordsExcept i b - coordsExcept i a) := by
    ext j
    simp only [coordsExcept, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : s = 1 - t := by linarith
    rw [this]
    ring
  have hcnorm : ‖coordsExcept i (s • a + t • b) - coordsExcept i a‖ =
      t * ‖coordsExcept i b - coordsExcept i a‖ := by
    rw [e, norm_smul, Real.norm_of_nonneg ht]
  -- the distance of the horizontal coordinates of `a` and `b`
  have hA : ‖coordsExcept i a - coordsExcept i p‖ < ρh := ha.1
  have hB : ‖coordsExcept i b - coordsExcept i p‖ < ρh := hbbox.1
  have hX : ‖coordsExcept i b - coordsExcept i a‖ < 2 * ρh := by
    have := norm_sub_le_norm_sub_add_norm_sub (coordsExcept i b) (coordsExcept i p)
      (coordsExcept i a)
    rw [norm_sub_rev (coordsExcept i p)] at this
    linarith
  set X := ‖coordsExcept i b - coordsExcept i a‖ with hXdef
  have hX0 : 0 ≤ X := norm_nonneg _
  have hγa : γ (coordsExcept i a) ≤ p i + L * ρh := by
    have := mul_le_mul_of_nonneg_left hA.le hL
    linarith [h1.2]
  have hLX : (L : ℝ) * X ≤ L * (2 * ρh) := mul_le_mul_of_nonneg_left hX.le hL
  have hβ : 0 < b i - γ (coordsExcept i a) - L * X := by nlinarith
  have hα : 0 < a i - γ (coordsExcept i a) := by linarith
  have key : 0 < s * (a i - γ (coordsExcept i a)) + t * (b i - γ (coordsExcept i a) - L * X) := by
    have hm := lt_min hα hβ
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (a i - γ (coordsExcept i a))
      (b i - γ (coordsExcept i a) - L * X)) hs, mul_le_mul_of_nonneg_left
      (min_le_right (a i - γ (coordsExcept i a)) (b i - γ (coordsExcept i a) - L * X)) ht]
  have htX : (L : ℝ) * (t * X) = t * (L * X) := by ring
  have hcoord : (s • a + t • b) i = s * a i + t * b i := by simp
  rw [hcoord]
  have h2' := h2.2
  rw [hcnorm] at h2'
  have hsum : s * γ (coordsExcept i a) + t * γ (coordsExcept i a) = γ (coordsExcept i a) := by
    rw [← add_mul, hst, one_mul]
  nlinarith [h2', key, htX, hsum]

/-- A point of the ball around `p + H e_i` lies above the graph. -/
private theorem graph_lt_of_norm_sub_lt {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} {L : ℝ≥0}
    (hγ : LipschitzOnWith L γ W) {p : Vec d} (hp : γ (coordsExcept i p) = p i) {δ ρh H : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρh) (hH : 0 ≤ H) (hHδ : H + ρh ≤ δ) (hHρ : (3 * (L : ℝ) + 1) * ρh < H)
    (hW : ∀ y, ‖y - p‖ < δ → coordsExcept i y ∈ W) {b : Vec d}
    (hb : ‖b - (p + H • Pi.single i 1)‖ < ρh) : γ (coordsExcept i b) < b i := by
  have hL : (0 : ℝ) ≤ L := L.2
  obtain ⟨hbbox, hbi⟩ := mem_box_of_norm_sub_lt hρ hH hHδ hb
  have hbn : ‖b - p‖ < δ := norm_sub_lt_of_mem_box hδ (by linarith) hbbox
  have hpp : ‖p - p‖ < δ := by simpa using hδ
  have h := hγ.dist_le_mul _ (hW b hbn) _ (hW p hpp)
  rw [Real.dist_eq, dist_eq_norm, hp, abs_le] at h
  have h2 := mul_le_mul_of_nonneg_left hbbox.1.le hL
  nlinarith [h.2]

end StarShapedCover

open StarShapedCover in
/-- **Star-shaped pieces at the boundary of a Lipschitz domain.** Every boundary point `z` of a
Lipschitz domain `U` has an open neighbourhood `N` and an open convex nonempty set `S ⊆ U ∩ N`
such that, for every `x ∈ U ∩ N` and `y ∈ S`, the segment from `x` to `y` lies in `U ∩ N`. -/
theorem exists_starShaped_nhds_of_mem_frontier {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    {z : Vec d} (hz : z ∈ frontier U) :
    ∃ N S : Set (Vec d), IsOpen N ∧ z ∈ N ∧ IsOpen S ∧ Convex ℝ S ∧ S.Nonempty ∧ S ⊆ U ∩ N ∧
      ∀ x ∈ U ∩ N, ∀ y ∈ S, segment ℝ x y ⊆ U ∩ N := by
  obtain ⟨N, hNo, hzN, Q, hQ, i, γ, W, hWo, hNW, hγ, hUN⟩ := hU.2.2 z hz
  obtain ⟨L, hL⟩ := isCkAlphaOn_zero_one_iff.1 hγ
  have hgraph := frontier_inter_eq_graph_of_continuousOn hU.1 hNo hQ hγ.1.continuousOn hNW hUN
  have hzg : z ∈ frontier U ∩ N := ⟨hz, hzN⟩
  rw [hgraph] at hzg
  set p : Vec d := Q *ᵥ z with hpdef
  have hp : γ (coordsExcept i p) = p i := hzg.2.symm
  have hQQ : ∀ v, Q *ᵥ (Qᵀ *ᵥ v) = v := mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ
  have hQtQ : ∀ v, Qᵀ *ᵥ (Q *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ,
      Matrix.one_mulVec]
  have hQc : Continuous fun x : Vec d => Q *ᵥ x := continuous_const.matrix_mulVec continuous_id
  have hGo : IsOpen ((fun y : Vec d => Qᵀ *ᵥ y) ⁻¹' N) :=
    hNo.preimage (continuous_const.matrix_mulVec continuous_id)
  have hpG : p ∈ (fun y : Vec d => Qᵀ *ᵥ y) ⁻¹' N := by
    show Qᵀ *ᵥ p ∈ N
    rw [hpdef, hQtQ]
    exact hzN
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hGo p hpG
  have hN : ∀ y, ‖y - p‖ < δ → Qᵀ *ᵥ y ∈ N := fun y hy =>
    hball (by rwa [Metric.mem_ball, dist_eq_norm])
  have hW : ∀ y, ‖y - p‖ < δ → coordsExcept i y ∈ W := fun y hy => by
    have : coordsExcept i (Q *ᵥ (Qᵀ *ᵥ y)) ∈ W := hNW (hN y hy)
    rwa [hQQ] at this
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hL1 : 0 < (L : ℝ) + 1 := by linarith
  set ρ : ℝ := δ / (8 * ((L : ℝ) + 1)) with hρdef
  set H : ℝ := δ / 2 with hHdef
  have hρ : 0 < ρ := by positivity
  have hρδ : ρ * (8 * ((L : ℝ) + 1)) = δ := by rw [hρdef]; field_simp
  have hH0 : 0 ≤ H := by positivity
  have hHδ : H + ρ ≤ δ := by nlinarith [mul_nonneg hL0 hρ.le]
  have hHρ : (3 * (L : ℝ) + 1) * ρ < H := by nlinarith [mul_nonneg hL0 hρ.le]
  have hmemU : ∀ x, x ∈ U ∩ N ↔ x ∈ N ∧ γ (coordsExcept i (Q *ᵥ x)) < (Q *ᵥ x) i := fun x => by
    rw [hUN]
    exact Iff.rfl
  have hxN : ∀ x, Q *ᵥ x ∈ box i p ρ δ → x ∈ N := fun x hx => by
    have := hN _ (norm_sub_lt_of_mem_box hδ (by linarith) hx)
    rwa [hQtQ] at this
  set q : Vec d := p + H • Pi.single i 1 with hqdef
  have hzbox : Q *ᵥ z ∈ box i p ρ δ := by
    refine ⟨?_, ?_⟩
    · simpa [hpdef] using hρ
    · simpa [hpdef] using hδ
  refine ⟨(fun x => Q *ᵥ x) ⁻¹' box i p ρ δ, (fun x => Q *ᵥ x) ⁻¹' Metric.ball q ρ,
    (isOpen_box i p ρ δ).preimage hQc, hzbox, Metric.isOpen_ball.preimage hQc,
    (convex_ball q ρ).linear_preimage (Matrix.mulVecLin Q), ⟨Qᵀ *ᵥ q, ?_⟩, ?_, ?_⟩
  · show Q *ᵥ (Qᵀ *ᵥ q) ∈ Metric.ball q ρ
    rw [hQQ]
    exact Metric.mem_ball_self hρ
  · intro x hx
    have hx' : ‖Q *ᵥ x - q‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    obtain ⟨hbox, -⟩ := mem_box_of_norm_sub_lt hρ hH0 hHδ hx'
    refine ⟨((hmemU x).2 ⟨hxN x hbox, ?_⟩).1, hbox⟩
    exact graph_lt_of_norm_sub_lt hL hp hδ hρ hH0 hHδ hHρ hW hx'
  · intro x hx y hy c hc
    obtain ⟨hxU, hxbox⟩ := hx
    have hxN' : x ∈ N := hxN x hxbox
    have hxγ := ((hmemU x).1 ⟨hxU, hxN'⟩).2
    have hy' : ‖Q *ᵥ y - q‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hc
    have hseg : Q *ᵥ (s • x + t • y) ∈ segment ℝ (Q *ᵥ x) (Q *ᵥ y) := by
      refine ⟨s, t, hs, ht, hst, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    obtain ⟨hcbox, hcγ⟩ := mem_graphRegion_of_mem_segment hL hp hδ hρ hH0 hHδ hHρ hW hxbox hxγ hy'
      hseg
    exact ⟨((hmemU _).2 ⟨hxN _ hcbox, hcγ⟩).1, hcbox⟩

/-- **A bounded Lipschitz domain is a finite union of star-shaped pieces.** A bounded Lipschitz
domain `U` is the union of finitely many open sets `V j ⊆ U`, each star-shaped with respect to a
nonempty open convex set `S j ⊆ V j` (the segment from every point of `V j` to every point of
`S j` lies in `V j`), and the pieces are chained: any two are joined by a finite sequence of pieces
with consecutive pieces intersecting. -/
theorem exists_finite_starShaped_cover {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ (ι : Type) (_ : Fintype ι) (V S : ι → Set (Vec d)),
      (∀ j, IsOpen (V j) ∧ V j ⊆ U ∧ IsOpen (S j) ∧ Convex ℝ (S j) ∧ (S j).Nonempty ∧
        S j ⊆ V j ∧ ∀ x ∈ V j, ∀ y ∈ S j, segment ℝ x y ⊆ V j) ∧
      ⋃ j, V j = U ∧
      ∀ j k, Relation.ReflTransGen (fun a b => (V a ∩ V b).Nonempty) j k := by
  have hlocal : ∀ z ∈ closure U, ∃ O V S : Set (Vec d), IsOpen O ∧ z ∈ O ∧ IsOpen V ∧ V ⊆ U ∧
      U ∩ O ⊆ V ∧ IsOpen S ∧ Convex ℝ S ∧ S.Nonempty ∧ S ⊆ V ∧
      ∀ x ∈ V, ∀ y ∈ S, segment ℝ x y ⊆ V := fun z hz => by
    by_cases hzU : z ∈ U
    · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU.1 z hzU
      refine ⟨Metric.ball z ε, Metric.ball z ε, Metric.ball z ε, Metric.isOpen_ball,
        Metric.mem_ball_self hε, Metric.isOpen_ball, hεU, fun x hx => hx.2, Metric.isOpen_ball,
        convex_ball z ε, ⟨z, Metric.mem_ball_self hε⟩, subset_rfl, fun x hx y hy => ?_⟩
      exact (convex_ball z ε).segment_subset hx hy
    · have hzf : z ∈ frontier U := by rw [hU.1.frontier_eq]; exact ⟨hz, hzU⟩
      obtain ⟨N, S, hNo, hzN, hSo, hSc, hSne, hSU, hstar⟩ :=
        exists_starShaped_nhds_of_mem_frontier hU hzf
      exact ⟨N, U ∩ N, S, hNo, hzN, hU.1.inter hNo, inter_subset_left, subset_rfl, hSo, hSc, hSne,
        hSU, hstar⟩
  choose! O V S hOo hzO hVo hVU hUOV hSo hSc hSne hSV hstar using hlocal
  obtain ⟨t, htK, hcov⟩ := hUb.isCompact_closure.elim_nhds_subcover O fun z hz =>
    (hOo z hz).mem_nhds (hzO z hz)
  have hcover : ∀ x ∈ U, ∃ j : t, x ∈ V j.1 := fun x hx => by
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcov (subset_closure hx))
    exact ⟨⟨z, hzt⟩, hUOV z (htK z hzt) ⟨hx, hxz⟩⟩
  have hne : ∀ j : t, (V j.1).Nonempty := fun j =>
    (hSne j.1 (htK j.1 j.2)).mono (hSV j.1 (htK j.1 j.2))
  refine ⟨t, inferInstance, fun j => V j.1, fun j => S j.1, fun j => ⟨hVo _ (htK _ j.2),
    hVU _ (htK _ j.2), hSo _ (htK _ j.2), hSc _ (htK _ j.2), hSne _ (htK _ j.2),
    hSV _ (htK _ j.2), hstar _ (htK _ j.2)⟩, ?_, ?_⟩
  · refine subset_antisymm (iUnion_subset fun j => hVU _ (htK _ j.2)) fun x hx => ?_
    obtain ⟨j, hj⟩ := hcover x hx
    exact mem_iUnion.2 ⟨j, hj⟩
  · intro j0 k0
    set R : t → t → Prop := fun a b => (V a.1 ∩ V b.1).Nonempty with hR
    set A : Set (Vec d) := ⋃ k ∈ {k | Relation.ReflTransGen R j0 k}, V k.1 with hA
    set B : Set (Vec d) := ⋃ k ∈ {k | ¬ Relation.ReflTransGen R j0 k}, V k.1 with hB
    have hAo : IsOpen A := isOpen_biUnion fun k _ => hVo _ (htK _ k.2)
    have hBo : IsOpen B := isOpen_biUnion fun k _ => hVo _ (htK _ k.2)
    have hAB : Disjoint A B := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxA
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxB
      exact hl (hk.tail ⟨x, hxk, hxl⟩)
    have hUAB : U ⊆ A ∪ B := fun x hx => by
      obtain ⟨j, hj⟩ := hcover x hx
      by_cases hjc : Relation.ReflTransGen R j0 j
      · exact Or.inl (mem_iUnion₂.2 ⟨j, hjc, hj⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hjc, hj⟩)
    have hV0A : V j0.1 ⊆ A := fun x hx =>
      mem_iUnion₂.2 ⟨j0, Relation.ReflTransGen.refl, hx⟩
    rcases hU.2.1.isPreconnected.subset_or_subset hAo hBo hAB hUAB with hUA | hUB
    · by_contra hk0
      obtain ⟨x, hx⟩ := hne k0
      have hxB : x ∈ B := mem_iUnion₂.2 ⟨k0, hk0, hx⟩
      exact Set.disjoint_left.1 hAB (hUA (hVU _ (htK _ k0.2) hx)) hxB
    · obtain ⟨x, hx⟩ := hne j0
      exact (Set.disjoint_left.1 hAB (hV0A hx) (hUB (hVU _ (htK _ j0.2) hx))).elim

end QSH
