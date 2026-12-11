import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinder
import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity
import QuantitativeStochasticHomogenization.AppB.C11Flattening
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Chart

/-!
# Geometry of the class `G_η` of rotated graph cylinders

Armstrong–Kuusi–Mourrat, Lemma 3.31 (Section 3.5). Filled gap (L331-unif): Theorems 1.17 and 2.18
are applied on the domains `(2t)⁻¹ W_t` of the class `InGraphClass η a` (`GraphCylinder.lean`), with
constants that must not depend on the domain. This file records the geometry of the class with
constants depending only on `(d, η, a)`.

Every member is `{x | Qx ∈ D}` with `Q` orthogonal and `D = graphCylinder 1 i ψ a` the cylinder
`{|y'| < a, ψ(y') < y_i < ψ(y') + a}` over a Euclidean disk (`diskSlab`). The map `x ↦ Qx` preserves
the volume (`|det Q| = 1`, `volume_preimage_mulVec`), the Euclidean balls and the frontier
(`rotHomeomorph`); it is not an isometry of the sup norm of `Vec d`, which is never used for it.

* `volume_diskSlab`: `|{|y'| < b, ψ + α < y_i < ψ + β}| = b^{d-1} ω (β - α)` (Fubini, with
  `ω = diskConst d` the volume of the unit disk of `ℝ^{d-1}`);
* `volume_of_inGraphClass`: `|W| = a^{d-1} ω a` for every member;
* `isOpen_of_inGraphClass`, `isBounded_of_inGraphClass`, `euclideanNorm_sub_le_of_inGraphClass`
  (diameter `≤ 4a` for `η ≤ 1/8`);
* `segment_subset_of_inGraphClass`: for `η ≤ 1/8` every member is star-shaped with respect to the
  Euclidean ball `{x | |Qx - (a/2) e_i| < a/8}`.
-/

open MeasureTheory Set
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

namespace GraphCylinderGeometry

variable {d : ℕ}

/-! ### The rotation -/

section Rotation

variable {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
include hQ

/-- `x ↦ Qx` as a homeomorphism (the inverse is `y ↦ Qᵀ y`). -/
def rotHomeomorph : Vec d ≃ₜ Vec d where
  toFun x := Q *ᵥ x
  invFun y := Qᵀ *ᵥ y
  left_inv x := orthogonal_transpose_mulVec_mulVec hQ x
  right_inv y := mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ y
  continuous_toFun := continuous_const.matrix_mulVec continuous_id
  continuous_invFun := continuous_const.matrix_mulVec continuous_id

theorem frontier_preimage_mulVec (S : Set (Vec d)) :
    frontier ((fun x => Q *ᵥ x) ⁻¹' S) = (fun x => Q *ᵥ x) ⁻¹' frontier S :=
  ((rotHomeomorph hQ).preimage_frontier S).symm

theorem volume_preimage_mulVec (S : Set (Vec d)) :
    volume ((fun x => Q *ᵥ x) ⁻¹' S) = volume S := by
  have hdet : LinearMap.det (Matrix.toLin' Q) = Q.det := LinearMap.det_toLin' Q
  have h := Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Vec d)))
    (f := Matrix.toLin' Q) (by rw [hdet]; exact det_ne_zero_of_mem_orthogonalGroup hQ) S
  rw [hdet, abs_inv, abs_det_of_mem_orthogonalGroup hQ, inv_one, ENNReal.ofReal_one,
    one_mul] at h
  exact h

theorem euclideanNorm_mulVec (v : Vec d) : euclideanNorm (Q *ᵥ v) = euclideanNorm v :=
  LipschitzChart.euclideanNorm_mulVec_of_mem_orthogonalGroup hQ v

theorem mulVec_mem_ball_iff {x z : Vec d} {r : ℝ} :
    Q *ᵥ x ∈ ball (Q *ᵥ z) r ↔ x ∈ ball z r := by
  show euclideanNorm (Q *ᵥ x - Q *ᵥ z) < r ↔ euclideanNorm (x - z) < r
  rw [← Matrix.mulVec_sub, euclideanNorm_mulVec hQ]

theorem preimage_ball (z : Vec d) (r : ℝ) :
    (fun x => Q *ᵥ x) ⁻¹' ball (Q *ᵥ z) r = ball z r :=
  Set.ext fun _ => mulVec_mem_ball_iff hQ

end Rotation

/-! ### Euclidean norm helpers -/

theorem euclideanSq_nonneg'' (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

theorem euclideanNorm_neg'' (x : Vec d) : euclideanNorm (-x) = euclideanNorm x := by
  simp [euclideanNorm, euclideanSq, dot]

theorem euclideanNorm_sub_le'' (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  have h := euclideanNorm_add_le x (-y)
  rwa [← sub_eq_add_neg, euclideanNorm_neg''] at h

theorem norm_le_euclideanNorm'' (x : Vec d) : ‖x‖ ≤ euclideanNorm x :=
  (pi_norm_le_iff_of_nonneg (by unfold euclideanNorm; exact Real.sqrt_nonneg _)).2 fun k => by
    rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm x k

/-! ### The horizontal part -/

/-- The horizontal part `y - y_i e_i` of `y`. -/
def hor (i : Fin d) (y : Vec d) : Vec d := fun k => if k = i then 0 else y k

theorem hor_self (i : Fin d) (y : Vec d) : hor i y i = 0 := by simp [hor]

theorem hor_ne (i : Fin d) (y : Vec d) (k : {k : Fin d // k ≠ i}) : hor i y k = y k := by
  simp [hor, k.2]

theorem sum_sq_ne_eq (i : Fin d) (y : Vec d) :
    ∑ k : {k : Fin d // k ≠ i}, y k ^ 2 = euclideanSq (hor i y) := by
  rw [euclideanSq_eq_sq_add_sum_ne i, hor_self]
  simp only [hor_ne]
  ring

theorem sum_sq_ne_lt_iff {i : Fin d} {y : Vec d} {b : ℝ} (hb : 0 ≤ b) :
    ∑ k : {k : Fin d // k ≠ i}, y k ^ 2 < b ^ 2 ↔ euclideanNorm (hor i y) < b := by
  rw [sum_sq_ne_eq]
  unfold euclideanNorm
  constructor
  · intro h
    exact (Real.sqrt_lt_sqrt (euclideanSq_nonneg'' _) h).trans_eq (Real.sqrt_sq hb)
  · intro h
    exact (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h)).1 h

theorem hor_add (i : Fin d) (x y : Vec d) : hor i (x + y) = hor i x + hor i y := funext fun k => by
  by_cases hk : k = i <;> simp [hor, hk]

theorem hor_smul (i : Fin d) (c : ℝ) (x : Vec d) : hor i (c • x) = c • hor i x := funext fun k => by
  by_cases hk : k = i <;> simp [hor, hk]

theorem hor_sub (i : Fin d) (x y : Vec d) : hor i (x - y) = hor i x - hor i y := funext fun k => by
  by_cases hk : k = i <;> simp [hor, hk]

theorem euclideanNorm_hor_le (i : Fin d) (y : Vec d) :
    euclideanNorm (hor i y) ≤ euclideanNorm y := by
  unfold euclideanNorm
  refine Real.sqrt_le_sqrt ?_
  rw [← sum_sq_ne_eq, euclideanSq_eq_sq_add_sum_ne i y]
  nlinarith [sq_nonneg (y i)]

theorem coordsExcept_hor (i : Fin d) (y : Vec d) : coordsExcept i (hor i y) = coordsExcept i y :=
  funext fun k => hor_ne i y k

/-- `‖y' - x'‖_∞ ≤ |hor (y - x)|`. -/
theorem norm_coordsExcept_sub_le (i : Fin d) (x y : Vec d) :
    ‖coordsExcept i y - coordsExcept i x‖ ≤ euclideanNorm (hor i (y - x)) := by
  have h := BoundaryChartNormal.norm_coordsExcept_le i (hor i (y - x))
  rwa [coordsExcept_hor] at h

/-- The Lipschitz bound in the form used below. -/
theorem abs_psi_sub_le {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hψ : LipschitzWith (Real.toNNReal η) ψ) (x y : Vec d) :
    |ψ (coordsExcept i y) - ψ (coordsExcept i x)| ≤ η * euclideanNorm (hor i (y - x)) := by
  have h := hψ.dist_le_mul (coordsExcept i y) (coordsExcept i x)
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hη] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_coordsExcept_sub_le i x y) hη)

/-! ### The disk slab and its volume -/

/-- The slab `{|y'| < b, ψ(y') + α < y_i < ψ(y') + β}` over the disk `|y'| < b`. -/
def diskSlab (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (b α β : ℝ) : Set (Vec d) :=
  {y | ∑ k : {k : Fin d // k ≠ i}, y k ^ 2 < b ^ 2 ∧ ψ (coordsExcept i y) + α < y i ∧
    y i < ψ (coordsExcept i y) + β}

theorem graphCylinder_eq_preimage (Q : Mat d) (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ)
    (a : ℝ) : graphCylinder Q i ψ a = (fun x => Q *ᵥ x) ⁻¹' diskSlab i ψ a 0 a := by
  ext x
  simp only [graphCylinder, diskSlab, mem_preimage, Set.mem_ofPred_eq, add_zero]

theorem isOpen_diskSlab {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hψ : Continuous ψ)
    (b α β : ℝ) : IsOpen (diskSlab i ψ b α β) := by
  have hc : Continuous fun y : Vec d => ψ (coordsExcept i y) := hψ.comp (continuous_coordsExcept i)
  have hi : Continuous fun y : Vec d => y i := continuous_apply i
  have hs : Continuous fun y : Vec d => ∑ k : {k : Fin d // k ≠ i}, y k ^ 2 :=
    continuous_finsetSum _ fun k _ => (continuous_apply k.1).pow 2
  exact (isOpen_lt hs continuous_const).inter ((isOpen_lt (hc.add continuous_const) hi).inter
    (isOpen_lt hi (hc.add continuous_const)))

theorem card_ne (i : Fin d) : Fintype.card {k : Fin d // k ≠ i} = d - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

/-- The volume `ω_{d-1}` of the unit disk of `ℝ^{d-1}`. -/
def diskConst (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.Gamma (1 / 2 + 1)) ^ (d - 1) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2 + 1))

theorem diskConst_ne_top (d : ℕ) : diskConst d ≠ ⊤ := ENNReal.ofReal_ne_top

theorem diskConst_pos (d : ℕ) : 0 < diskConst d := by
  unfold diskConst
  refine ENNReal.ofReal_pos.2 (div_pos (pow_pos (mul_pos two_pos (Real.Gamma_pos_of_pos
    (by norm_num))) _) (Real.Gamma_pos_of_pos (by positivity)))

/-- The volume of the disk `{z : |z| < b}` of `ℝ^{d-1}`. -/
theorem volume_disk (hd : 2 ≤ d) (i : Fin d) (b : ℝ) :
    volume {z : {k : Fin d // k ≠ i} → ℝ | ∑ k, z k ^ 2 < b ^ 2 ∧ 0 ≤ b} =
      ENNReal.ofReal b ^ (d - 1) * diskConst d := by
  have : Nonempty {k : Fin d // k ≠ i} :=
    Fintype.card_pos_iff.1 (by rw [card_ne]; omega)
  have h := MeasureTheory.volume_sum_rpow_lt (ι := {k : Fin d // k ≠ i}) one_le_two b
  rw [card_ne] at h
  rw [diskConst, ← h]
  congr 1
  ext z
  change (_ ∧ _) ↔ _
  have hs : 0 ≤ ∑ k, z k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have e : (∑ k, |z k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (∑ k, z k ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.rpow_two, sq_abs]
  show _ ↔ (∑ k, |z k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < b
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    exact (Real.sqrt_lt_sqrt hs h1).trans_eq (Real.sqrt_sq h2)
  · intro h1
    have hb : 0 < b := (Real.sqrt_nonneg _).trans_lt h1
    exact ⟨(Real.sqrt_lt' hb).1 h1, hb.le⟩

/-- **Volume of a disk slab** (Fubini over the horizontal variable):
`|{|y'| < b, ψ + α < y_i < ψ + β}| = b^{d-1} ω_{d-1} (β - α)` for `b ≥ 0`. -/
theorem volume_diskSlab (hd : 2 ≤ d) {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hψ : Continuous ψ) {b : ℝ} (hb : 0 ≤ b) (α β : ℝ) :
    volume (diskSlab i ψ b α β) =
      ENNReal.ofReal b ^ (d - 1) * diskConst d * ENNReal.ofReal (β - α) := by
  classical
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun j => j ≠ i)
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun j : Fin d => j ≠ i)
  set i₀ : {j : Fin d // ¬ j ≠ i} := ⟨i, fun h => h rfl⟩
  have : Unique {j : Fin d // ¬ j ≠ i} :=
    { default := i₀, uniq := fun j => Subtype.ext (not_not.1 j.2) }
  set base : Set ({j : Fin d // j ≠ i} → ℝ) := {z | ∑ k, z k ^ 2 < b ^ 2 ∧ 0 ≤ b}
  set S : Set (({j : Fin d // j ≠ i} → ℝ) × ({j : Fin d // ¬ j ≠ i} → ℝ)) :=
    Prod.fst ⁻¹' base ∩ ({q | ψ q.1 + α < q.2 i₀} ∩ {q | q.2 i₀ < ψ q.1 + β})
  have hS : diskSlab i ψ b α β = e ⁻¹' S := by
    ext x
    simp only [diskSlab, S, base, Set.mem_ofPred_eq, mem_preimage, mem_inter_iff, hb, and_true]
    rfl
  have hψm : Measurable ψ := hψ.measurable
  have hbase : MeasurableSet base := by
    refine (measurableSet_lt (f := fun z : {j : Fin d // j ≠ i} → ℝ => ∑ k, z k ^ 2)
      (g := fun _ => b ^ 2) ?_ measurable_const).inter (MeasurableSet.const (0 ≤ b))
    exact (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2).measurable
  have hSm : MeasurableSet S := by
    refine (hbase.preimage measurable_fst).inter
      ((measurableSet_lt ?_ ?_).inter (measurableSet_lt ?_ ?_))
    · exact (hψm.comp measurable_fst).add_const _
    · exact (measurable_pi_apply i₀).comp measurable_snd
    · exact (measurable_pi_apply i₀).comp measurable_snd
    · exact (hψm.comp measurable_fst).add_const _
  have hslice : ∀ y : {j : Fin d // j ≠ i} → ℝ, volume (Prod.mk y ⁻¹' S) =
      base.indicator (fun _ => ENNReal.ofReal (β - α)) y := by
    intro y
    by_cases hy : y ∈ base
    · rw [indicator_of_mem hy]
      have : Prod.mk y ⁻¹' S = Set.pi univ fun _ => Ioo (ψ y + α) (ψ y + β) := by
        ext t
        simp only [S, mem_preimage, mem_inter_iff, Set.mem_ofPred_eq, hy, true_and, mem_pi,
          mem_univ, true_implies, mem_Ioo]
        exact ⟨fun h j => Subsingleton.elim i₀ j ▸ h, fun h => h i₀⟩
      rw [this, volume_pi_pi, Fintype.prod_unique, Real.volume_Ioo]
      congr 1; ring
    · rw [indicator_of_notMem hy]
      have : Prod.mk y ⁻¹' S = ∅ := by
        ext t; simp [S, hy]
      rw [this, measure_empty]
  rw [hS, he.measure_preimage hSm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hSm]
  simp_rw [hslice]
  rw [lintegral_indicator_const hbase, show volume base = _ from volume_disk hd i b, mul_comm]

/-! ### The class -/

section Class

variable {η a : ℝ} {W : Set (Vec d)}

theorem isOpen_of_inGraphClass (hW : InGraphClass η a W) : IsOpen W := by
  obtain ⟨Q, i, ψ, -, -, hψ, rfl⟩ := hW
  exact isOpen_graphCylinder Q i hψ.continuous a

/-- **The volume of the class**: every member has `|W| = a^{d-1} ω_{d-1} a`. -/
theorem volume_of_inGraphClass (hd : 2 ≤ d) (ha : 0 ≤ a) (hW : InGraphClass η a W) :
    volume W = ENNReal.ofReal a ^ (d - 1) * diskConst d * ENNReal.ofReal a := by
  obtain ⟨Q, i, ψ, hQ, -, hψ, rfl⟩ := hW
  rw [graphCylinder_eq_preimage, volume_preimage_mulVec hQ, volume_diskSlab hd hψ.continuous ha,
    sub_zero]

theorem euclideanNorm_lt_of_inGraphClass (hη : 0 ≤ η) (ha : 0 < a) (hW : InGraphClass η a W)
    {x : Vec d} (hx : x ∈ W) : euclideanNorm x < a * Real.sqrt (1 + (1 + η) ^ 2) := by
  obtain ⟨Q, i, ψ, hQ, hψ0, hψ, rfl⟩ := hW
  have h := euclideanSq_lt_of_mem_graphCylinder hQ hη ha hψ0 hψ hx
  unfold euclideanNorm
  rw [show a * Real.sqrt (1 + (1 + η) ^ 2) = Real.sqrt (a ^ 2 + (a * (1 + η)) ^ 2) by
    rw [show a ^ 2 + (a * (1 + η)) ^ 2 = a ^ 2 * (1 + (1 + η) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]]
  exact Real.sqrt_lt_sqrt (euclideanSq_nonneg'' x) h

theorem isBounded_of_inGraphClass (hη : 0 ≤ η) (ha : 0 < a) (hW : InGraphClass η a W) :
    Bornology.IsBounded W :=
  (Metric.isBounded_ball (x := (0 : Vec d)) (r := a * Real.sqrt (1 + (1 + η) ^ 2))).subset
    fun x hx => by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_le_euclideanNorm'' x).trans_lt (euclideanNorm_lt_of_inGraphClass hη ha hW hx)

/-- **The diameter of the class**: for `0 ≤ η ≤ 1/8`, `|x - y| ≤ 4a` on every member. -/
theorem euclideanNorm_sub_le_of_inGraphClass (hη : 0 ≤ η) (hη8 : η ≤ 1 / 8) (ha : 0 < a)
    (hW : InGraphClass η a W) : ∀ x ∈ W, ∀ y ∈ W, euclideanNorm (x - y) ≤ 4 * a := by
  intro x hx y hy
  have hs : Real.sqrt (1 + (1 + η) ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have h1 := euclideanNorm_lt_of_inGraphClass hη ha hW hx
  have h2 := euclideanNorm_lt_of_inGraphClass hη ha hW hy
  have h3 := euclideanNorm_sub_le'' x y
  nlinarith

/-- The points `Qᵀ(r e_i)`, `0 < r < a`, lie in the member `graphCylinder Q i ψ a`. -/
theorem transpose_single_mem {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hψ0 : ψ 0 = 0) {r : ℝ} (hr0 : 0 < r) (hra : r < a) :
    Qᵀ *ᵥ (Pi.single i r : Vec d) ∈ graphCylinder Q i ψ a := by
  rw [graphCylinder_eq_preimage, mem_preimage, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ]
  have h0 : coordsExcept i (Pi.single i r : Vec d) = 0 := funext fun j => by
    simp [coordsExcept, j.2]
  have ha : 0 < a := hr0.trans hra
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ k : {k : Fin d // k ≠ i}, (Pi.single i r : Vec d) k = 0 := fun k => by
      simp [k.2]
    rw [Finset.sum_eq_zero fun k _ => by rw [this k]; ring]
    exact pow_pos ha 2
  · rw [h0, hψ0]; simp [hr0]
  · rw [h0, hψ0]; simp [hra]

/-! ### Star shape -/

theorem pos_combo {s t A B : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hA : 0 < A)
    (hB : 0 < B) : 0 < s * A + t * B := by
  rcases hs.eq_or_lt with h | h
  · subst h; rw [zero_add] at hst; subst hst; simpa using hB
  · exact add_pos_of_pos_of_nonneg (mul_pos h hA) (mul_nonneg ht hB.le)

/-- **Star shape of the disk cylinder**: for `0 ≤ η ≤ 1/8` the cylinder
`{|y'| < a, ψ < y_i < ψ + a}` is star-shaped with respect to the Euclidean ball
`B_{a/8}((a/2) e_i)`. -/
theorem segment_subset_diskSlab {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hη : 0 ≤ η) (hη8 : η ≤ 1 / 8) (hψ : LipschitzWith (Real.toNNReal η) ψ) (hψ0 : ψ 0 = 0)
    (ha : 0 < a) {x y : Vec d} (hx : x ∈ diskSlab i ψ a 0 a)
    (hy : y ∈ ball (Pi.single i (a / 2)) (a / 8)) : segment ℝ x y ⊆ diskSlab i ψ a 0 a := by
  rintro z ⟨s, t, hs, ht, hst, rfl⟩
  obtain ⟨hxl, hxlo, hxhi⟩ := hx
  rw [sum_sq_ne_lt_iff ha.le] at hxl
  have hyc : euclideanNorm (y - Pi.single i (a / 2)) < a / 8 := hy
  have hyl : euclideanNorm (hor i y) < a / 8 := by
    have h := euclideanNorm_hor_le i (y - Pi.single i (a / 2))
    have e : hor i (y - Pi.single i (a / 2)) = hor i y := funext fun k => by
      by_cases hk : k = i <;> simp [hor, hk]
    rw [e] at h
    linarith
  have hyi : |y i - a / 2| < a / 8 := by
    have h := abs_apply_le_euclideanNorm (y - Pi.single i (a / 2)) i
    simp only [Pi.sub_apply, Pi.single_eq_same] at h
    linarith
  have hψy : |ψ (coordsExcept i y)| ≤ η * (a / 8) := by
    have h := abs_psi_sub_le hη hψ 0 y
    simp only [sub_zero] at h
    have e : coordsExcept i (0 : Vec d) = 0 := rfl
    rw [e, hψ0, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hyl.le hη)
  have hxy : euclideanNorm (hor i (y - x)) ≤ 9 * a / 8 := by
    rw [hor_sub]
    have h3 := euclideanNorm_sub_le'' (hor i y) (hor i x)
    linarith
  have hyx : euclideanNorm (hor i (x - y)) ≤ 9 * a / 8 := by
    rw [hor_sub]
    have h3 := euclideanNorm_sub_le'' (hor i x) (hor i y)
    linarith
  set z := s • x + t • y with hz
  have hzc : ∀ l, z l = s * x l + t * y l := fun l => by simp [z]
  have hzx' : z - x = t • (y - x) := funext fun l => by
    rw [Pi.sub_apply, hzc, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (x l) * hst
  have hzy' : z - y = s • (x - y) := funext fun l => by
    rw [Pi.sub_apply, hzc, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (y l) * hst
  have hzx : |ψ (coordsExcept i z) - ψ (coordsExcept i x)| ≤ η * (t * (9 * a / 8)) := by
    refine (abs_psi_sub_le hη hψ x z).trans (mul_le_mul_of_nonneg_left ?_ hη)
    rw [hzx', hor_smul, euclideanNorm_smul_abs, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hxy ht
  have hzy : |ψ (coordsExcept i z) - ψ (coordsExcept i y)| ≤ η * (s * (9 * a / 8)) := by
    refine (abs_psi_sub_le hη hψ y z).trans (mul_le_mul_of_nonneg_left ?_ hη)
    rw [hzy', hor_smul, euclideanNorm_smul_abs, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hyx hs
  rw [abs_le] at hzx hzy hψy
  rw [abs_lt] at hyi
  have hst' : s * t ≤ t := by nlinarith
  have hE : (s * t) * (η * (9 * a / 8)) ≤ t * (η * (9 * a / 8)) :=
    mul_le_mul_of_nonneg_right hst' (by positivity)
  have hdev : |s * (ψ (coordsExcept i x) - ψ (coordsExcept i z)) +
      t * (ψ (coordsExcept i y) - ψ (coordsExcept i z))| ≤ t * (η * (9 * a / 4)) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hzx.1 hs,
      mul_le_mul_of_nonneg_left hzx.2 hs,
      mul_le_mul_of_nonneg_left hzy.1 ht, mul_le_mul_of_nonneg_left hzy.2 ht]
  rw [abs_le] at hdev
  have hm : 0 < y i - ψ (coordsExcept i y) - η * (9 * a / 4) := by nlinarith
  have hm' : 0 < a - (y i - ψ (coordsExcept i y)) - η * (9 * a / 4) := by nlinarith
  have hzψ : z i - ψ (coordsExcept i z) = s * (x i - ψ (coordsExcept i x)) +
      t * (y i - ψ (coordsExcept i y)) + (s * (ψ (coordsExcept i x) - ψ (coordsExcept i z)) +
        t * (ψ (coordsExcept i y) - ψ (coordsExcept i z))) := by
    rw [hzc]; linear_combination (ψ (coordsExcept i z)) * hst
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_sq_ne_lt_iff ha.le, hz, hor_add, hor_smul, hor_smul]
    refine (euclideanNorm_add_le _ _).trans_lt ?_
    rw [euclideanNorm_smul_abs, euclideanNorm_smul_abs, abs_of_nonneg hs, abs_of_nonneg ht]
    have h2 := pos_combo hs ht hst (sub_pos.2 hxl) (show 0 < a - euclideanNorm (hor i y) by
      linarith)
    nlinarith
  · have h2 := pos_combo hs ht hst (show 0 < x i - ψ (coordsExcept i x) by linarith) hm
    show ψ (coordsExcept i z) + 0 < z i
    nlinarith
  · have h2 := pos_combo hs ht hst (show 0 < a - (x i - ψ (coordsExcept i x)) by linarith) hm'
    show z i < ψ (coordsExcept i z) + a
    nlinarith

/-- The center ball `{x | |Qx - (a/2) e_i| < a/8}` of a member `graphCylinder Q i ψ a`. -/
def centerBall (Q : Mat d) (i : Fin d) (a : ℝ) : Set (Vec d) :=
  (fun x => Q *ᵥ x) ⁻¹' ball (Pi.single i (a / 2)) (a / 8)

theorem centerBall_props {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d)
    {a : ℝ} (ha : 0 < a) :
    IsOpen (centerBall Q i a) ∧ Convex ℝ (centerBall Q i a) ∧ (centerBall Q i a).Nonempty ∧
      volume (centerBall Q i a) = volume (ball (0 : Vec d) (a / 8)) := by
  refine ⟨(isOpen_ball _ _).preimage (continuous_const.matrix_mulVec continuous_id), ?_, ?_, ?_⟩
  · intro x hx y hy s t hs ht hst
    rw [centerBall, mem_preimage] at hx hy ⊢
    have hx' : euclideanNorm (Q *ᵥ x - Pi.single i (a / 2)) < a / 8 := hx
    have hy' : euclideanNorm (Q *ᵥ y - Pi.single i (a / 2)) < a / 8 := hy
    show euclideanNorm (Q *ᵥ (s • x + t • y) - Pi.single i (a / 2)) < a / 8
    have e : Q *ᵥ (s • x + t • y) - Pi.single i (a / 2) =
        s • (Q *ᵥ x - Pi.single i (a / 2)) + t • (Q *ᵥ y - Pi.single i (a / 2)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      funext l
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ((Pi.single i (a / 2) : Vec d) l) * hst
    rw [e]
    refine (euclideanNorm_add_le _ _).trans_lt ?_
    rw [euclideanNorm_smul_abs, euclideanNorm_smul_abs, abs_of_nonneg hs, abs_of_nonneg ht]
    rcases hs.eq_or_lt with h | h
    · subst h; rw [zero_add] at hst; subst hst; simpa using hy'
    · nlinarith
  · refine ⟨Qᵀ *ᵥ Pi.single i (a / 2), ?_⟩
    rw [centerBall, mem_preimage, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ]
    show euclideanNorm (Pi.single i (a / 2) - Pi.single i (a / 2) : Vec d) < a / 8
    simp [euclideanNorm, euclideanSq, dot]
    linarith
  · rw [centerBall, volume_preimage_mulVec hQ, volume_ball_center_eq]

/-- **Star shape of the class** (Filled gap (L331-unif)): for `0 ≤ η ≤ 1/8` the member
`graphCylinder Q i ψ a` is star-shaped with respect to `centerBall Q i a`. -/
theorem segment_subset_graphCylinder {Q : Mat d} {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hη : 0 ≤ η) (hη8 : η ≤ 1 / 8)
    (hψ : LipschitzWith (Real.toNNReal η) ψ) (hψ0 : ψ 0 = 0) (ha : 0 < a) :
    ∀ x ∈ graphCylinder Q i ψ a, ∀ y ∈ centerBall Q i a,
      segment ℝ x y ⊆ graphCylinder Q i ψ a := by
  intro x hx y hy z hz
  rw [graphCylinder_eq_preimage] at hx ⊢
  have hz' : Q *ᵥ z ∈ segment ℝ (Q *ᵥ x) (Q *ᵥ y) := by
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
    exact ⟨s, t, hs, ht, hst, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]⟩
  exact segment_subset_diskSlab hη hη8 hψ hψ0 ha hx hy hz'

end Class

end GraphCylinderGeometry

end QSH
