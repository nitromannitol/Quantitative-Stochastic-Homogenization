import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderGeometry
import QuantitativeStochasticHomogenization.AppC.BallLebesgueDifferentiation

/-!
# Boundary density and boundary layer of the class `G_η`

Armstrong–Kuusi–Mourrat, Lemma 3.31 (Section 3.5). Filled gap (L331-unif): the global Meyers
estimate (Theorem C.7, `theorem_C_7_zero_uniform`) is applied on the members of the class
`InGraphClass η a` with a boundary density constant chosen before the domain, and Theorem 1.17
uses the volume of their boundary layers. Both are proved for the disk cylinder
`D = {|y'| < a, ψ(y') < y_i < ψ(y') + a}` (`diskSlab`) and transferred by the rotation, which
preserves the volume and the Euclidean balls (`GraphCylinderGeometry.lean`).

* `hasBoundaryDensity_of_inGraphClass`: boundary density `κ^d`, `κ = 1/(16 (η + 1))`, up to the
  scale `8a`;
* `volume_boundaryLayer_le_of_inGraphClass`:
  `|{x ∈ W : dist(x, Wᶜ) ≤ r}| ≤ C(d, η) a^{d-1} r`, with `dist` the distance of `Vec d`.
-/

open MeasureTheory Set
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

namespace GraphCylinderGeometry

variable {d : ℕ}

/-! ### Helpers -/

theorem euclideanNorm_single (i : Fin d) (t : ℝ) :
    euclideanNorm (Pi.single i t : Vec d) = |t| := by
  unfold euclideanNorm euclideanSq dot
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same,
    Real.sqrt_mul_self_eq_abs]

/-- `|v| ≤ |hor v| + |v_i|`. -/
theorem euclideanNorm_le_hor_add (i : Fin d) (v : Vec d) :
    euclideanNorm v ≤ euclideanNorm (hor i v) + |v i| := by
  have e : v = hor i v + Pi.single i (v i) := funext fun k => by
    by_cases hk : k = i
    · subst hk; simp [hor]
    · simp [hor, hk]
  calc euclideanNorm v = euclideanNorm (hor i v + Pi.single i (v i)) := by rw [← e]
    _ ≤ _ := (euclideanNorm_add_le _ _).trans_eq (by rw [euclideanNorm_single])

/-- `|v| ≤ d ‖v‖` (Euclidean norm against the sup norm). -/
theorem euclideanNorm_le_mul_norm (v : Vec d) : euclideanNorm v ≤ d * ‖v‖ := by
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  unfold euclideanNorm euclideanSq dot
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ k, v k * v k ≤ ∑ _k : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun k _ => by
        have h := norm_le_pi_norm v k
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (v k), sq_abs (v k)]
    _ = d * ‖v‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (d * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]

/-- A ball `B_{κ r}(c) ⊆ T ⊆ B_r(z)` gives `κ^d |B_r| ≤ |T|`. -/
theorem density_of_ball_subset {T : Set (Vec d)} {z c : Vec d} {r κ : ℝ} (hr : 0 < r)
    (hκ : 0 < κ) (hT : T ⊆ ball z r) (h : ball c (κ * r) ⊆ T) :
    κ ^ d * volume.real (ball z r) ≤ volume.real T := by
  have hle := measureReal_mono h (ne_top_of_le_ne_top (volume_ball_ne_top' z r) (measure_mono hT))
  rw [volume_real_ball_eq_unit c (by positivity)] at hle
  rw [volume_real_ball_eq_unit z hr, mul_pow] at *
  linarith

theorem clamp_props {t L U e : ℝ} (hLU : L ≤ U) (he : 0 ≤ e) (h1 : L - e ≤ t) (h2 : t ≤ U + e) :
    L ≤ max L (min t U) ∧ max L (min t U) ≤ U ∧ |max L (min t U) - t| ≤ e := by
  refine ⟨le_max_left _ _, max_le hLU (min_le_right _ _), ?_⟩
  rw [abs_le]
  constructor
  · have : t - e ≤ min t U := le_min (by linarith) (by linarith)
    linarith [le_max_right L (min t U)]
  · have : max L (min t U) ≤ t + e := max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    linarith

/-- The closed disk cylinder, which contains the closure of `diskSlab i ψ a 0 a`. -/
def closedDiskSlab (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (a : ℝ) : Set (Vec d) :=
  {y | ∑ k : {k : Fin d // k ≠ i}, y k ^ 2 ≤ a ^ 2 ∧ ψ (coordsExcept i y) ≤ y i ∧
    y i ≤ ψ (coordsExcept i y) + a}

theorem closure_diskSlab_subset {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hψ : Continuous ψ) (a : ℝ) : closure (diskSlab i ψ a 0 a) ⊆ closedDiskSlab i ψ a := by
  have hc : Continuous fun y : Vec d => ψ (coordsExcept i y) := hψ.comp (continuous_coordsExcept i)
  have hi : Continuous fun y : Vec d => y i := continuous_apply i
  have hs : Continuous fun y : Vec d => ∑ k : {k : Fin d // k ≠ i}, y k ^ 2 :=
    continuous_finsetSum _ fun k _ => (continuous_apply k.1).pow 2
  have hcl : IsClosed (closedDiskSlab i ψ a) :=
    (isClosed_le hs continuous_const).inter ((isClosed_le hc hi).inter
      (isClosed_le hi (hc.add continuous_const)))
  refine closure_minimal (fun y hy => ⟨hy.1.le, ?_, hy.2.2.le⟩) hcl
  have := hy.2.1
  linarith

/-- The density ratio `κ = 1/(16 (η + 1))`. -/
def densityRatio (η : ℝ) : ℝ := 1 / (16 * (η + 1))

theorem densityRatio_pos {η : ℝ} (hη : 0 ≤ η) : 0 < densityRatio η := by
  unfold densityRatio; positivity

theorem densityRatio_mul {η : ℝ} (hη : 0 ≤ η) : densityRatio η * (16 * (η + 1)) = 1 := by
  unfold densityRatio; field_simp

section Disk

variable {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {η a : ℝ}

/-- **Interior density** at every point of the closed disk cylinder, up to the scale `8a`. -/
theorem interior_density (hη : 0 ≤ η) (hψ : LipschitzWith (Real.toNNReal η) ψ) (ha : 0 < a)
    {z : Vec d} (hz : z ∈ closedDiskSlab i ψ a) {r : ℝ} (hr : 0 < r) (hra : r ≤ 8 * a) :
    densityRatio η ^ d * volume.real (ball z r) ≤
      volume.real (ball z r ∩ diskSlab i ψ a 0 a) := by
  obtain ⟨hlat, hlo, hhi⟩ := hz
  set κ := densityRatio η with hκdef
  have hκ : 0 < κ := densityRatio_pos hη
  have hκm := densityRatio_mul hη
  set s := κ * r with hsdef
  have hs : 0 < s := by positivity
  have h2 : 2 * (η + 1) * s ≤ a := by
    have : 2 * (η + 1) * s = κ * (16 * (η + 1)) * (r / 8) := by rw [hsdef]; ring
    rw [this, hκm]
    linarith
  have hsa : s ≤ a := by nlinarith
  have hzl : euclideanNorm (hor i z) ≤ a := by
    unfold euclideanNorm
    rw [← sum_sq_ne_eq, Real.sqrt_le_left ha.le]
    exact hlat
  -- the horizontal center
  set w : Vec d := (1 - s / a) • hor i z with hw
  have hwi : w i = 0 := by simp [hw, hor_self]
  have hhw : hor i w = w := funext fun k => by
    by_cases hk : k = i
    · subst hk; rw [hor_self, hwi]
    · simp [hor, hk]
  have hwl : euclideanNorm w ≤ a - s := by
    rw [hw, euclideanNorm_smul_abs, abs_of_nonneg (by rw [sub_nonneg, div_le_one ha]; exact hsa)]
    calc (1 - s / a) * euclideanNorm (hor i z) ≤ (1 - s / a) * a :=
          mul_le_mul_of_nonneg_left hzl (by rw [sub_nonneg, div_le_one ha]; exact hsa)
      _ = a - s := by field_simp
  have hwz : euclideanNorm (hor i (w - z)) ≤ s := by
    rw [hor_sub, hhw, show w - hor i z = (-(s / a)) • hor i z by
      rw [hw, sub_smul, one_smul]; abel_nf; simp]
    rw [euclideanNorm_smul_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc s / a * euclideanNorm (hor i z) ≤ s / a * a :=
          mul_le_mul_of_nonneg_left hzl (by positivity)
      _ = s := by field_simp
  have hψw : |ψ (coordsExcept i w) - ψ (coordsExcept i z)| ≤ η * s :=
    (abs_psi_sub_le hη hψ z w).trans (mul_le_mul_of_nonneg_left hwz hη)
  rw [abs_le] at hψw
  -- the vertical center
  set L := ψ (coordsExcept i w) + (η + 1) * s
  set U := ψ (coordsExcept i w) + a - (η + 1) * s
  obtain ⟨hL, hU, hh⟩ := clamp_props (t := z i) (L := L) (U := U) (e := (2 * η + 1) * s)
    (by linarith) (by positivity) (by linarith) (by linarith)
  set h := max L (min (z i) U)
  set c : Vec d := w + Pi.single i h with hcdef
  have hci : c i = h := by simp [c, hwi]
  have hcw : hor i c = w := by
    rw [hcdef, hor_add, hhw]
    have : hor i (Pi.single i h : Vec d) = 0 := funext fun k => by
      by_cases hk : k = i
      · subst hk; exact hor_self _ _
      · simp [hor, hk]
    rw [this, add_zero]
  have hcc : coordsExcept i c = coordsExcept i w := by
    rw [← coordsExcept_hor i c, hcw]
  refine density_of_ball_subset (c := c) hr hκ inter_subset_left fun y hy => ?_
  have hyc : euclideanNorm (y - c) < s := hy
  have hyh : euclideanNorm (hor i (y - c)) < s := (euclideanNorm_hor_le i _).trans_lt hyc
  have hψy : |ψ (coordsExcept i y) - ψ (coordsExcept i w)| ≤ η * s := by
    rw [← hcc]
    exact (abs_psi_sub_le hη hψ c y).trans (mul_le_mul_of_nonneg_left hyh.le hη)
  rw [abs_le] at hψy
  have hyi : |y i - h| < s := by
    have := (abs_apply_le_euclideanNorm (y - c) i).trans_lt hyc
    rwa [Pi.sub_apply, hci] at this
  rw [abs_lt] at hyi
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `y ∈ B_r(z)`
    have hcz : euclideanNorm (c - z) ≤ s + (2 * η + 1) * s := by
      refine (euclideanNorm_le_hor_add i (c - z)).trans ?_
      have hwz' := hwz
      rw [hor_sub, hhw] at hwz'
      rw [hor_sub, hcw, Pi.sub_apply, hci]
      exact add_le_add hwz' hh
    have htri := euclideanNorm_add_le (y - c) (c - z)
    rw [show y - c + (c - z) = y - z by abel] at htri
    show euclideanNorm (y - z) < r
    have : s * (2 * η + 3) ≤ r := by
      have : s * (2 * η + 3) = κ * (16 * (η + 1)) * r * ((2 * η + 3) / (16 * (η + 1))) := by
        rw [hsdef]; field_simp
      rw [this, hκm, one_mul]
      exact mul_le_of_le_one_right hr.le (by rw [div_le_one (by positivity)]; linarith)
    nlinarith
  · -- the horizontal condition
    rw [sum_sq_ne_lt_iff ha.le]
    have h3 := euclideanNorm_add_le (hor i (y - c)) (hor i c)
    rw [← hor_add, sub_add_cancel, hcw] at h3
    linarith
  · show ψ (coordsExcept i y) + 0 < y i
    linarith
  · show y i < ψ (coordsExcept i y) + a
    linarith

/-- **Exterior density** at the boundary, at every scale. -/
theorem exterior_density (hη : 0 ≤ η) (hψ : LipschitzWith (Real.toNNReal η) ψ) (ha : 0 < a)
    {z : Vec d} (hz : z ∈ frontier (diskSlab i ψ a 0 a)) {r : ℝ} (hr : 0 < r) :
    densityRatio η ^ d * volume.real (ball z r) ≤
      volume.real (ball z r \ diskSlab i ψ a 0 a) := by
  rw [(isOpen_diskSlab hψ.continuous a 0 a).frontier_eq] at hz
  obtain ⟨hzc, hzW⟩ := hz
  obtain ⟨hlat, hlo, hhi⟩ := closure_diskSlab_subset hψ.continuous a hzc
  set κ := densityRatio η with hκdef
  have hκ : 0 < κ := densityRatio_pos hη
  have hκm := densityRatio_mul hη
  set ρ := κ * r with hρdef
  have hρ2 : (η + 1) * ρ ≤ r / 2 := by
    have : (η + 1) * ρ = κ * (16 * (η + 1)) * (r / 16) := by rw [hρdef]; ring
    rw [this, hκm]
    linarith
  have hρ : ρ ≤ r / 2 := by nlinarith
  have hρ0 : 0 < ρ := by positivity
  -- a ball of radius `ρ` centered at `z + v`, `|v| = r/2`, lies in `B_r(z)`
  have hsub : ∀ v : Vec d, euclideanNorm v = r / 2 → ∀ y ∈ ball (z + v) ρ, y ∈ ball z r :=
    fun v hv y hy => by
      have hy' : euclideanNorm (y - (z + v)) < ρ := hy
      have h1 := euclideanNorm_add_le (y - (z + v)) v
      rw [show y - (z + v) + v = y - z by abel, hv] at h1
      show euclideanNorm (y - z) < r
      linarith
  suffices ∃ v : Vec d, euclideanNorm v = r / 2 ∧ ∀ y ∈ ball (z + v) ρ, y ∉ diskSlab i ψ a 0 a by
    obtain ⟨v, hv, hout⟩ := this
    exact density_of_ball_subset (c := z + v) hr hκ sdiff_subset fun y hy =>
      ⟨hsub v hv y hy, hout y hy⟩
  have hzl : a ^ 2 ≤ ∑ k : {k : Fin d // k ≠ i}, z k ^ 2 ∨
      (∑ k : {k : Fin d // k ≠ i}, z k ^ 2 < a ^ 2 ∧
        (z i ≤ ψ (coordsExcept i z) ∨ ψ (coordsExcept i z) + a ≤ z i)) := by
    by_cases h1 : a ^ 2 ≤ ∑ k : {k : Fin d // k ≠ i}, z k ^ 2
    · exact Or.inl h1
    · refine Or.inr ⟨not_le.1 h1, ?_⟩
      by_contra h2
      push Not at h2
      exact hzW ⟨not_le.1 h1, by linarith [h2.1], h2.2⟩
  have hhs : ∀ t : ℝ, hor i (Pi.single i t : Vec d) = 0 := fun t => funext fun k => by
    by_cases hk : k = i
    · subst hk; exact hor_self _ _
    · simp [hor, hk]
  have hvert : ∀ t : ℝ, ∀ y ∈ ball (z + Pi.single i t) ρ,
      |ψ (coordsExcept i y) - ψ (coordsExcept i z)| ≤ η * ρ ∧ |y i - (z i + t)| < ρ :=
    fun t y hy => by
      have hy' : euclideanNorm (y - (z + Pi.single i t)) < ρ := hy
      have e : hor i (y - (z + Pi.single i t)) = hor i (y - z) := by
        rw [sub_add_eq_sub_sub, hor_sub i (y - z), hhs, sub_zero]
      refine ⟨(abs_psi_sub_le hη hψ z y).trans (mul_le_mul_of_nonneg_left ?_ hη), ?_⟩
      · rw [← e]; exact ((euclideanNorm_hor_le i _).trans_lt hy').le
      · have h := (abs_apply_le_euclideanNorm (y - (z + Pi.single i t)) i).trans_lt hy'
        simpa using h
  rcases hzl with hl | ⟨-, hb | ht⟩
  · -- the lateral boundary: push outwards horizontally
    have hzl' : a ≤ euclideanNorm (hor i z) := by
      unfold euclideanNorm
      rw [← sum_sq_ne_eq, Real.le_sqrt ha.le (Finset.sum_nonneg fun k _ => sq_nonneg _)]
      exact hl
    have hz0 : 0 < euclideanNorm (hor i z) := ha.trans_le hzl'
    set m := r / 2 / euclideanNorm (hor i z) with hm
    have hm0 : 0 ≤ m := by positivity
    have hhh : hor i (hor i z) = hor i z := funext fun k => by
      by_cases hk : k = i
      · subst hk; rw [hor_self, hor_self]
      · simp [hor, hk]
    refine ⟨m • hor i z, ?_, fun y hy hyD => ?_⟩
    · rw [euclideanNorm_smul_abs, abs_of_nonneg hm0, hm]; field_simp
    have hy' : euclideanNorm (y - (z + m • hor i z)) < ρ := hy
    have e : hor i (z + m • hor i z) = hor i y + hor i ((z + m • hor i z) - y) := by
      rw [← hor_add]; congr 1; abel
    have hnorm : euclideanNorm (hor i (z + m • hor i z)) = euclideanNorm (hor i z) + r / 2 := by
      rw [hor_add, hor_smul, hhh, show hor i z + m • hor i z = (1 + m) • hor i z by
        rw [add_smul, one_smul], euclideanNorm_smul_abs, abs_of_nonneg (by positivity), add_mul,
        one_mul, hm]
      field_simp
    have h1 := euclideanNorm_add_le (hor i y) (hor i ((z + m • hor i z) - y))
    rw [← e, hnorm] at h1
    have h2 : euclideanNorm (hor i ((z + m • hor i z) - y)) < ρ := by
      refine (euclideanNorm_hor_le i _).trans_lt ?_
      rw [show (z + m • hor i z) - y = -(y - (z + m • hor i z)) by abel, euclideanNorm_neg'']
      exact hy'
    have h3 := (sum_sq_ne_lt_iff ha.le).1 hyD.1
    linarith
  · -- the bottom: push downwards
    refine ⟨Pi.single i (-(r / 2)), by rw [euclideanNorm_single, abs_neg,
      abs_of_pos (by positivity)], fun y hy hyD => ?_⟩
    obtain ⟨h1, h2⟩ := hvert _ y hy
    rw [abs_le] at h1
    rw [abs_lt] at h2
    have := hyD.2.1
    nlinarith
  · -- the top: push upwards
    refine ⟨Pi.single i (r / 2), by rw [euclideanNorm_single, abs_of_pos (by positivity)],
      fun y hy hyD => ?_⟩
    obtain ⟨h1, h2⟩ := hvert _ y hy
    rw [abs_le] at h1
    rw [abs_lt] at h2
    have := hyD.2.2
    nlinarith

/-- Points of the inner slab have the ball of radius `ρ` in the cylinder. -/
theorem mem_diskSlab_of_inner (hη : 0 ≤ η) (hψ : LipschitzWith (Real.toNNReal η) ψ) (ha : 0 < a)
    {ρ : ℝ} (hρa : ρ ≤ a) {y : Vec d}
    (hy : y ∈ diskSlab i ψ (a - ρ) ((η + 1) * ρ) (a - (η + 1) * ρ)) {y' : Vec d}
    (hy' : euclideanNorm (y' - y) < ρ) : y' ∈ diskSlab i ψ a 0 a := by
  obtain ⟨hl, hlo, hhi⟩ := hy
  rw [sum_sq_ne_lt_iff (by linarith)] at hl
  have hh : euclideanNorm (hor i (y' - y)) < ρ := (euclideanNorm_hor_le _ _).trans_lt hy'
  have hψ' := (abs_psi_sub_le hη hψ y y').trans (mul_le_mul_of_nonneg_left hh.le hη)
  rw [abs_le] at hψ'
  have hi := (abs_apply_le_euclideanNorm (y' - y) i).trans_lt hy'
  rw [Pi.sub_apply, abs_lt] at hi
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_sq_ne_lt_iff ha.le]
    have h3 := euclideanNorm_add_le (hor i (y' - y)) (hor i y)
    rw [← hor_add, sub_add_cancel] at h3
    linarith
  · show ψ (coordsExcept i y') + 0 < y' i
    nlinarith
  · show y' i < ψ (coordsExcept i y') + a
    nlinarith

end Disk

/-! ### The class -/

/-- **Boundary density of the class** (Filled gap (L331-unif)): every `W ∈ G_η`, `η ≥ 0`, of side
`a > 0` has boundary density `κ^d`, `κ = 1/(16 (η + 1))`, up to the scale `8a`. -/
theorem hasBoundaryDensity_of_inGraphClass {η a : ℝ} (hη : 0 ≤ η) (ha : 0 < a) {W : Set (Vec d)}
    (hW : InGraphClass η a W) : HasBoundaryDensity W (densityRatio η ^ d) (8 * a) := by
  obtain ⟨Q, i, ψ, hQ, -, hψ, rfl⟩ := hW
  intro z hz r hr hra
  rw [graphCylinder_eq_preimage] at hz ⊢
  rw [frontier_preimage_mulVec hQ] at hz
  have hb : volume.real (ball z r) = volume.real (ball (Q *ᵥ z) r) := by
    rw [measureReal_def, measureReal_def, ← preimage_ball hQ z r, volume_preimage_mulVec hQ]
  have hin : volume.real (ball z r ∩ (fun x => Q *ᵥ x) ⁻¹' diskSlab i ψ a 0 a) =
      volume.real (ball (Q *ᵥ z) r ∩ diskSlab i ψ a 0 a) := by
    rw [measureReal_def, measureReal_def, ← preimage_ball hQ z r, ← preimage_inter,
      volume_preimage_mulVec hQ]
  have hout : volume.real (ball z r \ (fun x => Q *ᵥ x) ⁻¹' diskSlab i ψ a 0 a) =
      volume.real (ball (Q *ᵥ z) r \ diskSlab i ψ a 0 a) := by
    rw [measureReal_def, measureReal_def, ← preimage_ball hQ z r, ← preimage_sdiff,
      volume_preimage_mulVec hQ]
  rw [hb, hin, hout]
  exact ⟨interior_density hη hψ ha (closure_diskSlab_subset hψ.continuous a
    (frontier_subset_closure hz)) hr hra, exterior_density hη hψ ha hz hr⟩

/-- The boundary layer constant `C(d, η) = ω_{d-1} · 4d (d + 2η + 2)`. -/
def layerConst (d : ℕ) (η : ℝ) : ℝ := (diskConst d).toReal * (4 * d * (d + 2 * η + 2))

theorem layerConst_nonneg (d : ℕ) {η : ℝ} (hη : 0 ≤ η) : 0 ≤ layerConst d η := by
  unfold layerConst; positivity

/-- **The boundary layer of the class** (Filled gap (L331-unif)): for `W ∈ G_η`, `η ≥ 0`, of side
`a > 0` and `r > 0`, `|{x ∈ W : dist(x, Wᶜ) ≤ r}| ≤ C(d, η) a^{d-1} r`. -/
theorem volume_boundaryLayer_le_of_inGraphClass (hd : 2 ≤ d) {η a : ℝ} (hη : 0 ≤ η) (ha : 0 < a)
    {W : Set (Vec d)} (hW : InGraphClass η a W) {r : ℝ} (hr : 0 < r) :
    volume.real {x ∈ W | Metric.infDist x Wᶜ ≤ r} ≤ layerConst d η * a ^ (d - 1) * r := by
  have hWb := isBounded_of_inGraphClass hη ha hW
  have hWv := volume_of_inGraphClass hd ha.le hW
  obtain ⟨Q, i, ψ, hQ, hψ0, hψ, rfl⟩ := hW
  set ω := (diskConst d).toReal with hωdef
  have hω : 0 < ω := ENNReal.toReal_pos (diskConst_pos d).ne' (diskConst_ne_top d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set ρ : ℝ := 2 * d * r with hρdef
  have hρ : 0 < ρ := by positivity
  have hWfin : volume (graphCylinder Q i ψ a) ≠ ⊤ := hWb.measure_lt_top.ne
  have hWr : volume.real (graphCylinder Q i ψ a) = a ^ (d - 1) * ω * a := by
    rw [measureReal_def, hWv, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ha.le]
  have hgoal : layerConst d η * a ^ (d - 1) * r =
      ω * a ^ (d - 1) * (4 * d * (d + 2 * η + 2) * r) := by
    unfold layerConst; ring
  have hdr : 0 ≤ (d : ℝ) * r * (d + 2 * η + 3) := by positivity
  rw [hgoal]
  by_cases hm : 2 * (η + 1) * ρ ≤ a
  · set inner := diskSlab i ψ (a - ρ) ((η + 1) * ρ) (a - (η + 1) * ρ) with hinner
    have hρa : ρ ≤ a := by nlinarith
    have hne : (graphCylinder Q i ψ a)ᶜ.Nonempty := by
      refine ⟨Qᵀ *ᵥ Pi.single i (2 * a), fun h => ?_⟩
      rw [graphCylinder_eq_preimage, mem_preimage,
        mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ] at h
      have h0 : coordsExcept i (Pi.single i (2 * a) : Vec d) = 0 := funext fun j => by
        simp [coordsExcept, j.2]
      have h2 := h.2.2
      rw [h0, hψ0, Pi.single_eq_same] at h2
      linarith
    have hsub : {x ∈ graphCylinder Q i ψ a | Metric.infDist x (graphCylinder Q i ψ a)ᶜ ≤ r} ⊆
        graphCylinder Q i ψ a \ (fun x => Q *ᵥ x) ⁻¹' inner := by
      rintro x ⟨hxW, hxr⟩
      refine ⟨hxW, fun hxi => ?_⟩
      obtain ⟨w, hw, hxw⟩ := (Metric.infDist_lt_iff hne).1 (hxr.trans_lt (by linarith : r < 2 * r))
      have hxw' : euclideanNorm (Q *ᵥ w - Q *ᵥ x) < ρ := by
        rw [← Matrix.mulVec_sub, euclideanNorm_mulVec hQ]
        have h1 := euclideanNorm_le_mul_norm (w - x)
        rw [← dist_eq_norm, dist_comm] at h1
        have h2 : (d : ℝ) * dist x w ≤ d * (2 * r) :=
          mul_le_mul_of_nonneg_left hxw.le (Nat.cast_nonneg d)
        have h3 : (d : ℝ) * dist x w < d * (2 * r) :=
          mul_lt_mul_of_pos_left hxw (by linarith)
        rw [hρdef]
        linarith
      apply hw
      rw [graphCylinder_eq_preimage]
      exact mem_diskSlab_of_inner hη hψ ha hρa hxi hxw'
    have hin : (fun x => Q *ᵥ x) ⁻¹' inner ⊆ graphCylinder Q i ψ a := fun x hx => by
      rw [graphCylinder_eq_preimage]
      obtain ⟨h1, h2, h3⟩ := hx
      refine ⟨h1.trans_le (pow_le_pow_left₀ (by linarith) (by linarith) 2), ?_, ?_⟩
      · show ψ _ + 0 < _
        nlinarith
      · show _ < ψ _ + a
        nlinarith
    have hinv : volume.real ((fun x => Q *ᵥ x) ⁻¹' inner) =
        (a - ρ) ^ (d - 1) * ω * (a - 2 * (η + 1) * ρ) := by
      rw [measureReal_def, volume_preimage_mulVec hQ, hinner,
        volume_diskSlab hd hψ.continuous (by linarith), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by nlinarith), ← hωdef]
      ring
    have hinm : MeasurableSet ((fun x => Q *ᵥ x) ⁻¹' inner) :=
      ((isOpen_diskSlab hψ.continuous _ _ _).preimage
        (continuous_const.matrix_mulVec continuous_id)).measurableSet
    refine (measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hWfin)).trans ?_
    rw [measureReal_sdiff hin hinm hWfin, hWr, hinv]
    -- Bernoulli: `(1 - ρ/a)^{d-1} ≥ 1 - (d-1) ρ/a`
    set t := ρ / a with htdef
    have ht0 : 0 ≤ t := by positivity
    have hta : t * a = ρ := by rw [htdef]; field_simp
    have ht1 : t ≤ 1 := by rw [htdef, div_le_one ha]; exact hρa
    have hB := one_add_mul_le_pow (show -2 ≤ -t by linarith) (d - 1)
    have hY : (a - ρ) ^ (d - 1) = a ^ (d - 1) * (1 + -t) ^ (d - 1) := by
      rw [← mul_pow]; congr 1; rw [htdef]; field_simp; ring
    rw [hY]
    set P := (1 + -t) ^ (d - 1)
    set m := a - 2 * (η + 1) * ρ with hmdef
    have hm0 : 0 ≤ m := by rw [hmdef]; linarith
    have hPm : (1 + ((d - 1 : ℕ) : ℝ) * -t) * m ≤ P * m := mul_le_mul_of_nonneg_right hB hm0
    have hcast : ((d - 1 : ℕ) : ℝ) = d - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hcast] at hPm
    have htm : t * m ≤ ρ := by
      have hma : m ≤ a := by
        rw [hmdef]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ η + 1) hρ.le]
      rw [← hta]; exact mul_le_mul_of_nonneg_left hma ht0
    have htm' : (d - 1) * (t * m) ≤ (d - 1) * ρ := mul_le_mul_of_nonneg_left htm (by linarith)
    have hkey : a - P * m ≤ 4 * d * (d + 2 * η + 2) * r := by
      have e1 : (1 + (d - 1) * -t) * m = m - (d - 1) * (t * m) := by ring
      rw [e1] at hPm
      rw [hρdef] at htm' hmdef
      nlinarith
    have hA : 0 ≤ ω * a ^ (d - 1) := by positivity
    calc a ^ (d - 1) * ω * a - a ^ (d - 1) * P * ω * m = ω * a ^ (d - 1) * (a - P * m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hkey hA
  · push Not at hm
    refine (measureReal_mono (fun x hx => hx.1) hWfin).trans ?_
    rw [hWr]
    have : a ≤ 4 * d * (d + 2 * η + 2) * r := by
      rw [hρdef] at hm
      nlinarith
    calc a ^ (d - 1) * ω * a = ω * a ^ (d - 1) * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)


end GraphCylinderGeometry

end QSH
