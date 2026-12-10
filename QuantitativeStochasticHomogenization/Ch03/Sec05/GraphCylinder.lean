import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity

/-!
# Graph cylinders: the class `G_η` of the uniform small-scale step of Lemma 3.31

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 3.31 (Section 3.5). Filled gap (L331-unif): the printed proof of Lemma 3.31 applies the
global Meyers estimate (Theorem C.7) and Theorems 1.17 and 2.18 on the domains `t⁻¹ W_t`, with
constants that must not depend on `t`. These domains are graph cylinders
`{|x'| < a, ψ(x') < x_i < ψ(x') + a}` with `ψ(0) = 0` and `ψ` Lipschitz with constant `η`; this
file records the geometry of that class with constants depending only on `(d, η)`:

* `graphCylinder i ψ a` and the class `InGraphClass i η a W`; the horizontal variable `x'` is
  `coordsExcept i x` (Definition B.1) with the norm `‖x'‖_∞`, so the base is the cube `|x'|_∞ < a`;
* `volume_slab`: `|{|x'|_∞ < b, ψ + α < x_i < ψ + β}| = (2b)^{d-1} (β - α)` (Fubini);
* `subset_triadicCube_of_inGraphClass`: `W ⊆ □₀` when `2 (1 + η) a ≤ 1`;
* `hasBoundaryDensity_of_inGraphClass`: boundary density `c(d, η)` up to the scale `8a`.

The boundary layer `|{x ∈ W : dist(x, Wᶜ) ≤ r}| ≤ C(d, η) a^{d-1} r` is in
`GraphCylinderLayer.lean`.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace GraphCylinder

/-- The slab `{x : |x_j| < b (j ≠ i), ψ(x') + α < x_i < ψ(x') + β}` over the graph of `ψ`,
`x' = coordsExcept i x`. -/
def slab (i : Fin d) (ψ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (b α β : ℝ) : Set (Vec d) :=
  {x | (∀ j : {j : Fin d // j ≠ i}, |x j| < b) ∧ ψ (coordsExcept i x) + α < x i ∧
    x i < ψ (coordsExcept i x) + β}

/-- The closed slab, which contains the closure of `slab`. -/
def closedSlab (i : Fin d) (ψ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (b α β : ℝ) : Set (Vec d) :=
  {x | (∀ j : {j : Fin d // j ≠ i}, |x j| ≤ b) ∧ ψ (coordsExcept i x) + α ≤ x i ∧
    x i ≤ ψ (coordsExcept i x) + β}

/-- The graph cylinder `{|x'|_∞ < a, ψ(x') < x_i < ψ(x') + a}`. -/
def graphCylinder (i : Fin d) (ψ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (a : ℝ) : Set (Vec d) :=
  slab i ψ a 0 a

/-- The class `G_η` of graph cylinders of height and half-width `a`: `ψ(0) = 0` and `ψ` is
Lipschitz with constant `η` for `‖·‖_∞`. -/
def InGraphClass (i : Fin d) (η : ℝ≥0) (a : ℝ) (W : Set (Vec d)) : Prop :=
  ∃ ψ : ({j : Fin d // j ≠ i} → ℝ) → ℝ, ψ 0 = 0 ∧ LipschitzWith η ψ ∧ W = graphCylinder i ψ a

theorem continuous_coordsExcept (i : Fin d) : Continuous (coordsExcept i : Vec d → _) :=
  continuous_pi fun j => continuous_apply j.1

variable {i : Fin d} {ψ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {b α β : ℝ}

theorem isOpen_slab (hψ : Continuous ψ) : IsOpen (slab i ψ b α β) := by
  have hc := hψ.comp (continuous_coordsExcept i)
  have h : slab i ψ b α β = (⋂ j : {j : Fin d // j ≠ i}, {x : Vec d | |x j| < b}) ∩
      ({x | ψ (coordsExcept i x) + α < x i} ∩ {x | x i < ψ (coordsExcept i x) + β}) := by
    ext x; simp [slab]
  rw [h]
  refine (isOpen_iInter_of_finite fun j => ?_).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_))
  · exact isOpen_lt (continuous_abs.comp (continuous_apply _)) continuous_const
  · exact hc.add continuous_const
  · exact continuous_apply i
  · exact continuous_apply i
  · exact hc.add continuous_const

theorem isClosed_closedSlab (hψ : Continuous ψ) : IsClosed (closedSlab i ψ b α β) := by
  have hc := hψ.comp (continuous_coordsExcept i)
  have h : closedSlab i ψ b α β = (⋂ j : {j : Fin d // j ≠ i}, {x : Vec d | |x j| ≤ b}) ∩
      ({x | ψ (coordsExcept i x) + α ≤ x i} ∩ {x | x i ≤ ψ (coordsExcept i x) + β}) := by
    ext x; simp [closedSlab]
  rw [h]
  refine (isClosed_iInter fun j => ?_).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_))
  · exact isClosed_le (continuous_abs.comp (continuous_apply _)) continuous_const
  · exact hc.add continuous_const
  · exact continuous_apply i
  · exact continuous_apply i
  · exact hc.add continuous_const

theorem closure_slab_subset (hψ : Continuous ψ) : closure (slab i ψ b α β) ⊆ closedSlab i ψ b α β :=
  closure_minimal (fun _ hx => ⟨fun j => (hx.1 j).le, hx.2.1.le, hx.2.2.le⟩)
    (isClosed_closedSlab hψ)

/-! ### Volume -/

/-- The unique index outside `{j // j ≠ i}`. -/
instance uniqueEq (i : Fin d) : Unique {j : Fin d // ¬ j ≠ i} where
  default := ⟨i, fun h => h rfl⟩
  uniq j := Subtype.ext (not_not.1 j.2)

theorem card_ne (i : Fin d) : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

/-- **Volume of a slab** (Fubini over the horizontal variable):
`|{|x'|_∞ < b, ψ + α < x_i < ψ + β}| = (2b)^{d-1} (β - α)`. -/
theorem volume_slab (hψ : Continuous ψ) :
    volume (slab i ψ b α β) = ENNReal.ofReal (2 * b) ^ (d - 1) * ENNReal.ofReal (β - α) := by
  classical
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun j => j ≠ i)
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun j : Fin d => j ≠ i)
  set i₀ : {j : Fin d // ¬ j ≠ i} := ⟨i, fun h => h rfl⟩
  set base : Set ({j : Fin d // j ≠ i} → ℝ) := Set.pi univ fun _ => Ioo (-b) b
  set S : Set (({j : Fin d // j ≠ i} → ℝ) × ({j : Fin d // ¬ j ≠ i} → ℝ)) :=
    Prod.fst ⁻¹' base ∩ ({q | ψ q.1 + α < q.2 i₀} ∩ {q | q.2 i₀ < ψ q.1 + β})
  have hS : slab i ψ b α β = e ⁻¹' S := by
    ext x
    simp only [slab, S, base, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_pi, mem_univ,
      true_implies, mem_Ioo, abs_lt]
    rfl
  have hψm : Measurable ψ := hψ.measurable
  have hSm : MeasurableSet S := by
    refine ((MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage measurable_fst).inter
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
        simp only [S, mem_preimage, mem_inter_iff, mem_ofPred_eq, hy, true_and, mem_pi, mem_univ,
          true_implies, mem_Ioo]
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
  rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
    volume_pi_pi]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, card_ne i]
  rw [mul_comm]; congr 2; ring

theorem volume_real_slab (hψ : Continuous ψ) (hb : 0 ≤ b) (hαβ : α ≤ β) :
    volume.real (slab i ψ b α β) = (2 * b) ^ (d - 1) * (β - α) := by
  rw [measureReal_def, volume_slab hψ, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

/-- The volume of a graph cylinder: `|W| = 2^{d-1} a^d`. -/
theorem volume_real_graphCylinder (hψ : Continuous ψ) {a : ℝ} (ha : 0 ≤ a) :
    volume.real (graphCylinder i ψ a) = (2 * a) ^ (d - 1) * a := by
  rw [graphCylinder, volume_real_slab hψ ha ha, sub_zero]

/-! ### Containment in `□₀` -/

theorem norm_coordsExcept_lt {x : Vec d} {a : ℝ} (ha : 0 < a)
    (hx : ∀ j : {j : Fin d // j ≠ i}, |x j| < a) : ‖coordsExcept i x‖ < a :=
  (pi_norm_lt_iff ha).2 fun j => by rw [Real.norm_eq_abs]; exact hx j

theorem abs_lt_of_mem_graphCylinder {η : ℝ≥0} (hψ0 : ψ 0 = 0) (hψ : LipschitzWith η ψ) {a : ℝ}
    (ha : 0 < a) {x : Vec d} (hx : x ∈ graphCylinder i ψ a) (j : Fin d) :
    |x j| < (1 + η) * a := by
  obtain ⟨hlat, hlo, hhi⟩ := hx
  have hη : (0 : ℝ) ≤ η := η.2
  by_cases hj : j = i
  · subst hj
    have hn := norm_coordsExcept_lt (i := j) ha hlat
    have hl := hψ.dist_le_mul (coordsExcept j x) 0
    rw [Real.dist_eq, hψ0, sub_zero, dist_zero_right] at hl
    have : |ψ (coordsExcept j x)| ≤ η * a :=
      hl.trans (mul_le_mul_of_nonneg_left hn.le hη)
    rw [abs_le] at this
    rw [abs_lt]; constructor <;> linarith
  · exact (hlat ⟨j, hj⟩).trans_le (by nlinarith)

/-- A graph cylinder of the class lies in `□₀ = (-½, ½)^d` when `2 (1 + η) a ≤ 1`. -/
theorem subset_triadicCube_of_inGraphClass {η : ℝ≥0} {a : ℝ} {W : Set (Vec d)}
    (hW : InGraphClass i η a W) (ha : 0 < a) (h : 2 * ((1 + η) * a) ≤ 1) :
    W ⊆ triadicCube d 0 := by
  obtain ⟨ψ, hψ0, hψ, rfl⟩ := hW
  intro x hx
  simp only [triadicCube, pow_zero, mem_pi, mem_univ, true_implies, mem_Ioo]
  intro j
  have := abs_lt.1 (abs_lt_of_mem_graphCylinder hψ0 hψ ha hx j)
  constructor <;> linarith [this.1, this.2]

/-! ### Boundary density -/

/-- The density ratio `κ = 1/(16 (η + 1)(d + 1))`; the density constant is `κ^d`. -/
def densityRatio (d : ℕ) (η : ℝ≥0) : ℝ := 1 / (16 * ((η : ℝ) + 1) * (d + 1))

theorem densityRatio_pos (d : ℕ) (η : ℝ≥0) : 0 < densityRatio d η := by
  unfold densityRatio; positivity

theorem densityRatio_mul_le (d : ℕ) (η : ℝ≥0) {X : ℝ} (hX : X ≤ 16 * ((η : ℝ) + 1) * (d + 1)) :
    densityRatio d η * X ≤ 1 := by
  rw [densityRatio, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
  exact hX

theorem densityRatio_le_one (d : ℕ) (η : ℝ≥0) : densityRatio d η ≤ 1 := by
  have h := densityRatio_mul_le d η (X := 1) (by
    have : (0 : ℝ) ≤ η := η.2
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith)
  linarith

theorem abs_sub_lt_of_mem_ball {c y : Vec d} {s : ℝ} (hy : y ∈ ball c s) (j : Fin d) :
    |y j - c j| < s :=
  (abs_apply_le_euclideanNorm (y - c) j).trans_lt hy

theorem euclideanNorm_le_mul_of_abs_le {v : Vec d} {B : ℝ} (hB : 0 ≤ B) (h : ∀ k, |v k| ≤ B) :
    euclideanNorm v ≤ d * B := by
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  unfold euclideanNorm euclideanSq dot
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ k, v k * v k ≤ ∑ _k : Fin d, B ^ 2 := Finset.sum_le_sum fun k _ => by
        have := h k
        nlinarith [abs_nonneg (v k), sq_abs (v k)]
    _ = d * B ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (d * B) ^ 2 := by nlinarith [sq_nonneg B]

theorem abs_psi_sub_le {η : ℝ≥0} (hψ : LipschitzWith η ψ) {u v : {j : Fin d // j ≠ i} → ℝ}
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ j, |u j - v j| ≤ s) : |ψ u - ψ v| ≤ η * s := by
  have := hψ.dist_le_mul u v
  rw [Real.dist_eq, dist_eq_norm] at this
  exact this.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hs).2 fun j => by
    rw [Real.norm_eq_abs]; exact h j) η.2)

/-- A clamp `max L (min t U)` lies in `[L, U]` and moves `t ∈ [L - e, U + e]` by at most `e`. -/
theorem clamp_props {t L U e : ℝ} (hLU : L ≤ U) (he : 0 ≤ e) (h1 : L - e ≤ t) (h2 : t ≤ U + e) :
    L ≤ max L (min t U) ∧ max L (min t U) ≤ U ∧ |max L (min t U) - t| ≤ e := by
  refine ⟨le_max_left _ _, max_le hLU (min_le_right _ _), ?_⟩
  rw [abs_le]
  constructor
  · have : t - e ≤ min t U := le_min (by linarith) (by linarith)
    linarith [le_max_right L (min t U)]
  · have : max L (min t U) ≤ t + e := max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    linarith

/-- A ball `B_{κ r}(c) ⊆ T ⊆ B_r(z)` gives `κ^d |B_r| ≤ |T|`. -/
theorem density_of_ball_subset {T : Set (Vec d)} {z c : Vec d} {r κ : ℝ} (hr : 0 < r)
    (hκ : 0 < κ) (hT : T ⊆ ball z r) (h : ball c (κ * r) ⊆ T) :
    κ ^ d * volume.real (ball z r) ≤ volume.real T := by
  have hle := measureReal_mono h (ne_top_of_le_ne_top (volume_ball_ne_top' z r) (measure_mono hT))
  rw [volume_real_ball_eq_unit c (by positivity)] at hle
  rw [volume_real_ball_eq_unit z hr, mul_pow] at *
  linarith

/-- **Interior density** at every point of the closed cylinder, up to the scale `8a`. -/
theorem interior_density {η : ℝ≥0} (hψ : LipschitzWith η ψ) {a : ℝ} {z : Vec d}
    (hz : z ∈ closedSlab i ψ a 0 a) {r : ℝ} (hr : 0 < r) (hra : r ≤ 8 * a) :
    densityRatio d η ^ d * volume.real (ball z r) ≤
      volume.real (ball z r ∩ graphCylinder i ψ a) := by
  obtain ⟨hlat, hlo, hhi⟩ := hz
  set κ := densityRatio d η with hκdef
  have hκ : 0 < κ := densityRatio_pos d η
  set s := κ * r with hsdef
  have hη : (0 : ℝ) ≤ η := η.2
  have hs : 0 < s := by positivity
  have h2 : 2 * ((η : ℝ) + 1) * s ≤ a := by
    have hk := densityRatio_mul_le d η (X := 16 * ((η : ℝ) + 1)) (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith)
    have : 2 * ((η : ℝ) + 1) * s = κ * (16 * ((η : ℝ) + 1)) * (r / 8) := by rw [hsdef]; ring
    rw [this]
    nlinarith
  have hsa : s ≤ a := by nlinarith
  -- the horizontal center
  set w : {j : Fin d // j ≠ i} → ℝ := fun j => max (-(a - s)) (min (z j) (a - s)) with hwdef
  have hw : ∀ j, |w j| ≤ a - s ∧ |w j - z j| ≤ s := fun j => by
    have hz := abs_le.1 (hlat j)
    obtain ⟨h1, h2, h3⟩ := clamp_props (t := z j) (L := -(a - s)) (U := a - s) (e := s)
      (by linarith) hs.le (by linarith) (by linarith)
    exact ⟨abs_le.2 ⟨h1, h2⟩, h3⟩
  have hψw : |ψ (coordsExcept i z) - ψ w| ≤ η * s :=
    abs_psi_sub_le hψ hs.le fun j => by rw [abs_sub_comm]; exact (hw j).2
  rw [abs_le] at hψw
  -- the vertical center
  set L := ψ w + ((η : ℝ) + 1) * s
  set U := ψ w + a - ((η : ℝ) + 1) * s
  obtain ⟨hL, hU, hh⟩ := clamp_props (t := z i) (L := L) (U := U) (e := (2 * η + 1) * s)
    (by linarith) (by positivity) (by linarith) (by linarith)
  set h := max L (min (z i) U)
  set c : Vec d := fun j => if hj : j = i then h else w ⟨j, hj⟩ with hcdef
  have hcw : coordsExcept i c = w := funext fun j => by simp [c, coordsExcept, j.2]
  have hci : c i = h := by simp [c]
  have hcj : ∀ j : {j : Fin d // j ≠ i}, c j = w j := fun j => by simp [c, j.2]
  refine density_of_ball_subset (c := c) hr hκ inter_subset_left fun y hy => ?_
  have hyc := abs_sub_lt_of_mem_ball hy
  have hψy : |ψ (coordsExcept i y) - ψ w| ≤ η * s :=
    abs_psi_sub_le hψ hs.le fun j => by
      have := hyc j; rw [hcj] at this; exact this.le
  rw [abs_le] at hψy
  have hyi := abs_lt.1 (hyc i)
  rw [hci] at hyi
  refine ⟨?_, fun j => ?_, ?_, ?_⟩
  · have hcz : euclideanNorm (c - z) ≤ d * ((2 * η + 1) * s) :=
      euclideanNorm_le_mul_of_abs_le (by positivity) fun k => by
        by_cases hk : k = i
        · subst hk; simpa [hci] using hh
        · have := (hw ⟨k, hk⟩).2
          simp only [Pi.sub_apply, hcj ⟨k, hk⟩]
          nlinarith
    have htri := euclideanNorm_add_le (y - c) (c - z)
    rw [show y - c + (c - z) = y - z by abel] at htri
    have hy' : euclideanNorm (y - c) < s := hy
    have hk := densityRatio_mul_le d η (X := 1 + d * (2 * η + 1)) (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith)
    show euclideanNorm (y - z) < r
    have : s * (1 + d * (2 * η + 1)) ≤ r := by
      rw [hsdef, mul_comm κ r, mul_assoc]
      exact mul_le_of_le_one_right hr.le hk
    nlinarith
  · have := hyc j
    rw [hcj] at this
    have h1 := (hw j).1
    rw [abs_lt] at this ⊢
    rw [abs_le] at h1
    constructor <;> linarith
  · show ψ (coordsExcept i y) + 0 < y i
    linarith
  · show y i < ψ (coordsExcept i y) + a
    linarith

theorem frontier_graphCylinder {a : ℝ} (hψ : Continuous ψ) {z : Vec d}
    (hz : z ∈ frontier (graphCylinder i ψ a)) :
    z ∈ closedSlab i ψ a 0 a ∧ z ∉ graphCylinder i ψ a := by
  rw [graphCylinder, (isOpen_slab hψ).frontier_eq] at hz
  exact ⟨closure_slab_subset hψ hz.1, hz.2⟩

/-- A ball of radius `ρ ≤ r/2` centered at `z ± (r/2) e_k` lies in `B_r(z)`. -/
theorem shift_ball {z y : Vec d} {k : Fin d} {σ r ρ : ℝ} (hσ : |σ| = 1) (hr : 0 < r)
    (hρ : ρ ≤ r / 2) (hy : y ∈ ball (z + (σ * (r / 2)) • (Pi.single k 1 : Vec d)) ρ) :
    y ∈ ball z r ∧ |y k - (z k + σ * (r / 2))| < ρ ∧ ∀ l, l ≠ k → |y l - z l| < ρ := by
  have hc := abs_sub_lt_of_mem_ball hy
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · set v : Vec d := (σ * (r / 2)) • (Pi.single k 1 : Vec d)
    have h1 := euclideanNorm_add_le (y - (z + v)) v
    have hv : euclideanNorm v = r / 2 := by
      rw [euclideanNorm_smul_abs, abs_mul, hσ, abs_of_pos (by positivity : 0 < r / 2),
        show euclideanNorm (Pi.single k (1 : ℝ) : Vec d) = 1 from
          euclideanNorm_unitVector_eq_one_of_coord k]
      ring
    rw [show y - (z + v) + v = y - z by abel, hv] at h1
    have hy' : euclideanNorm (y - (z + v)) < ρ := hy
    show euclideanNorm (y - z) < r
    linarith
  · simpa [Pi.single_apply] using hc k
  · simpa [Pi.single_apply, hl] using hc l

/-- **Exterior density** at the boundary, at every scale. -/
theorem exterior_density {η : ℝ≥0} (hψ : LipschitzWith η ψ) {a : ℝ} {z : Vec d}
    (hz : z ∈ frontier (graphCylinder i ψ a)) {r : ℝ} (hr : 0 < r) :
    densityRatio d η ^ d * volume.real (ball z r) ≤
      volume.real (ball z r \ graphCylinder i ψ a) := by
  obtain ⟨⟨hlat, hlo, hhi⟩, hzW⟩ := frontier_graphCylinder hψ.continuous hz
  set κ := densityRatio d η with hκdef
  have hκ : 0 < κ := densityRatio_pos d η
  have hη : (0 : ℝ) ≤ η := η.2
  have hρ2 : ((η : ℝ) + 1) * (κ * r) ≤ r / 2 := by
    have hk := densityRatio_mul_le d η (X := 2 * ((η : ℝ) + 1)) (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith)
    nlinarith
  have hρ : κ * r ≤ r / 2 := by nlinarith
  -- the three ways to be on the boundary
  suffices ∃ (k : Fin d) (σ : ℝ), |σ| = 1 ∧ ∀ y,
      |y k - (z k + σ * (r / 2))| < κ * r → (∀ l, l ≠ k → |y l - z l| < κ * r) →
        y ∉ graphCylinder i ψ a by
    obtain ⟨k, σ, hσ, hout⟩ := this
    refine density_of_ball_subset (c := z + (σ * (r / 2)) • (Pi.single k 1 : Vec d)) hr hκ
      sdiff_subset fun y hy => ?_
    obtain ⟨hyz, hk, hl⟩ := shift_ball hσ hr hρ hy
    exact ⟨hyz, hout y hk hl⟩
  have hψy : ∀ y : Vec d, (∀ l, l ≠ i → |y l - z l| < κ * r) →
      |ψ (coordsExcept i y) - ψ (coordsExcept i z)| ≤ η * (κ * r) := fun y hl =>
    abs_psi_sub_le hψ (by positivity) fun j => (hl j.1 j.2).le
  by_cases hA : ∀ j : {j : Fin d // j ≠ i}, |z j| < a
  · by_cases hB : ψ (coordsExcept i z) + 0 < z i
    · have hC : ¬ z i < ψ (coordsExcept i z) + a := fun hC => hzW ⟨hA, hB, hC⟩
      refine ⟨i, 1, abs_one, fun y hk hl hy => ?_⟩
      have := abs_le.1 (hψy y hl)
      have := abs_lt.1 hk
      have := hy.2.2
      have hC := not_lt.1 hC
      nlinarith
    · refine ⟨i, -1, by simp, fun y hk hl hy => ?_⟩
      have := abs_le.1 (hψy y hl)
      have := abs_lt.1 hk
      have := hy.2.1
      have hB := not_lt.1 hB
      nlinarith
  · obtain ⟨j, hj⟩ := not_forall.1 hA
    have hj := not_lt.1 hj
    rcases le_abs'.1 hj with hj | hj
    · refine ⟨j.1, -1, by simp, fun y hk _ hy => ?_⟩
      have := abs_lt.1 hk
      have := abs_lt.1 (hy.1 j)
      linarith
    · refine ⟨j.1, 1, abs_one, fun y hk _ hy => ?_⟩
      have := abs_lt.1 hk
      have := abs_lt.1 (hy.1 j)
      linarith

theorem densityRatio_pow_pos (d : ℕ) (η : ℝ≥0) : 0 < densityRatio d η ^ d :=
  pow_pos (densityRatio_pos d η) d

theorem densityRatio_pow_le_one (d : ℕ) (η : ℝ≥0) : densityRatio d η ^ d ≤ 1 :=
  pow_le_one₀ (densityRatio_pos d η).le (densityRatio_le_one d η)

/-- **Boundary density of the class** (Filled gap (L331-unif)): every `W ∈ G_η` has boundary
density `κ^d`, `κ = 1/(16 (η + 1)(d + 1))`, up to the scale `8a`. The constant depends only on
`(d, η)`. -/
theorem hasBoundaryDensity_of_inGraphClass {η : ℝ≥0} {a : ℝ} {W : Set (Vec d)}
    (hW : InGraphClass i η a W) : HasBoundaryDensity W (densityRatio d η ^ d) (8 * a) := by
  obtain ⟨ψ, -, hψ, rfl⟩ := hW
  intro z hz r hr hra
  exact ⟨interior_density hψ (frontier_graphCylinder hψ.continuous hz).1 hr hra,
    exterior_density hψ hz hr⟩

end GraphCylinder

end QSH
