import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements
import QuantitativeStochasticHomogenization.AppC.LipschitzKappa
import QuantitativeStochasticHomogenization.AppC.CorollaryC9

/-!
# Section 7.2: bounded Lipschitz domains are relatively doubling

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.2, the geometric condition (7.30) on `U` in Lemma 7.8:
`|B_{2r}(x) ∩ U| ≤ C_U |B_r(x) ∩ U|` for `x ∈ U` and `r > 0`. The book notes that `C^{1,γ}`
domains satisfy it; the proof uses only the boundary density of a bounded Lipschitz domain
(`hasBoundaryDensity_of_isLipschitzDomain`).

* `exists_volume_real_ball_inter_ge_of_isLipschitzDomain`: the lower volume bound
  `|B_r(x) ∩ U| ≥ c |B_{min(r, R₀)}(x)|` for `x ∈ closure U`, `r > 0`. If `B_s(x) ⊆ U`,
  `s = min(r, R₀)/2`, this is clear; otherwise `B_s(x)` meets `∂U` at a point `z`, and
  `B_s(z) ⊆ B_{2s}(x)` carries the boundary density at `z`. The form
  `ENNReal.ofReal (c min(r, R₀)^d) ≤ |B_r(x) ∩ U|` is
  `exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzDomain`.
* `exists_volume_real_ball_diff_ge_of_isLipschitzDomain`: a ball `B_r(x)`, `r ≤ R₀`, meeting
  both `U` and its complement: `B_{2r}(x) ∩ U` and `B_{2r}(x) \ U` both have at least a fixed
  fraction of the volume of `B_{2r}(x)` (the density at a boundary point of `B_r(x)`).
* `exists_euclideanNorm_sub_lt_of_isBounded`: a Euclidean bound `D` of the diameter of a bounded
  set (the bound used by `lemma_7_8_statement`).
* `exists_isRelativelyDoubling_of_isLipschitzDomain`: (7.30) with a constant `C_U ≥ 1`; for
  `r < D` from the lower bound, for `r ≥ D` since `B_r(x) ∩ U = U`.
* `IsRelativelyDoubling.mono`, `IsRelativelyDoubling.volume_ball_two_pow_mul_le`: a larger
  constant, and the iterate `|B_{2^k r}(x) ∩ U| ≤ C_U^k |B_r(x) ∩ U|` (the factors `C_U^4` at radius
  `16 r` in the proof of Lemma 7.8).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The ball `B_r(x)` with `0 < r` is nonempty and meets `U` when `x ∈ closure U`. -/
private theorem ball_inter_nonempty_of_mem_closure_rd {U : Set (Vec d)} {x : Vec d}
    (hx : x ∈ closure U) {r : ℝ} (hr : 0 < r) : (ball x r ∩ U).Nonempty :=
  mem_closure_iff.1 hx (ball x r) (isOpen_ball x r) (mem_ball_self x hr)

/-- `|B_{2s}(x)| = 2^d |B_s(z)|`. -/
private theorem volume_real_ball_two_mul_rd (x z : Vec d) {s : ℝ} (hs : 0 < s) :
    volume.real (ball x (2 * s)) = 2 ^ d * volume.real (ball z s) := by
  rw [volume_real_ball_eq_unit x (by positivity), volume_real_ball_eq_unit z hs, mul_pow]
  ring

/-- If `z ∈ B_s(x)` then `B_s(z) ⊆ B_{2s}(x)`. -/
private theorem ball_subset_ball_two_mul_rd {x z : Vec d} {s : ℝ} (hz : z ∈ ball x s) :
    ball z s ⊆ ball x (2 * s) :=
  ball_subset_ball_of_norm (by have hz' : euclideanNorm (z - x) < s := hz; linarith)

/-- **Lower volume bound on a bounded Lipschitz domain.** For every `R₀ > 0` there is
`c ∈ (0, 1]` with `c |B_{min(r, R₀)}(x)| ≤ |B_r(x) ∩ U|` for every `x ∈ closure U` and `r > 0`.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is
`exists_volume_real_ball_inter_ge_of_isLipschitzDomain`. -/
theorem exists_volume_real_ball_inter_ge_of_isLipschitzOpenSet {U : Set (Vec d)}
    (hU : IsCkAlphaOpenSet 0 1 U) (hUb : Bornology.IsBounded U) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ closure U, ∀ r : ℝ, 0 < r →
      c * volume.real (ball x (min r R₀)) ≤ volume.real (ball x r ∩ U) := by
  obtain ⟨c, hc, hc1, hden⟩ := hasBoundaryDensity_of_isLipschitzOpenSet hU hUb R₀
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have h21 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  refine ⟨c / 2 ^ d, div_pos hc h2, (div_le_one h2).2 (hc1.trans h21), fun x hx r hr => ?_⟩
  set s : ℝ := min r R₀ / 2 with hsdef
  have hs : 0 < s := by have := lt_min hr hR₀; positivity
  have hsR : s ≤ R₀ := by have := min_le_right r R₀; linarith
  have h2s : ball x (2 * s) ⊆ ball x r :=
    ball_subset_ball_of_norm (by
      have hzero : euclideanNorm (x - x) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      have := min_le_left r R₀
      linarith)
  have hfin : volume (ball x r ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' x r) (measure_mono inter_subset_left)
  have hmin : min r R₀ = 2 * s := by rw [hsdef]; ring
  have hlhs : ∀ z : Vec d, c / 2 ^ d * volume.real (ball x (min r R₀)) =
      c * volume.real (ball z s) := fun z => by
    rw [hmin, volume_real_ball_two_mul_rd x z hs]
    field_simp
  by_cases hsub : ball x s ⊆ U
  · rw [hlhs x]
    have hxs : ball x s ⊆ ball x r := ball_subset_ball_of_norm (by
      have hzero : euclideanNorm (x - x) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      have := min_le_left r R₀
      linarith)
    exact (mul_le_of_le_one_left measureReal_nonneg hc1).trans
      (measureReal_mono (subset_inter hxs hsub) hfin)
  · obtain ⟨z, hz, hzx⟩ := exists_mem_frontier_of_not_subset hU.1 (isPreconnected_ball x hs)
      (ball_inter_nonempty_of_mem_closure_rd hx hs) hsub
    rw [hlhs z]
    exact (hden z hz s hs hsR).1.trans (measureReal_mono
      (inter_subset_inter_left U ((ball_subset_ball_two_mul_rd hzx).trans h2s)) hfin)

/-- `exists_volume_real_ball_inter_ge_of_isLipschitzOpenSet` for a Lipschitz domain (Definition
B.1). -/
theorem exists_volume_real_ball_inter_ge_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ closure U, ∀ r : ℝ, 0 < r →
      c * volume.real (ball x (min r R₀)) ≤ volume.real (ball x r ∩ U) :=
  exists_volume_real_ball_inter_ge_of_isLipschitzOpenSet (IsCkAlphaDomain.isCkAlphaOpenSet hU) hUb
      hR₀

/-- **Lower volume bound, `c min(r, R₀)^d` form.** For every `R₀ > 0` there is `c > 0` with
`c min(r, R₀)^d ≤ |B_r(x) ∩ U|` for every `x ∈ closure U` and `r > 0`.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is
`exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzDomain`. -/
theorem exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzOpenSet {U : Set (Vec d)}
    (hU : IsCkAlphaOpenSet 0 1 U) (hUb : Bornology.IsBounded U) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure U, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (c * min r R₀ ^ d) ≤ volume (ball x r ∩ U) := by
  obtain ⟨c, hc, -, h⟩ := exists_volume_real_ball_inter_ge_of_isLipschitzOpenSet hU hUb hR₀
  set ω : ℝ := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  refine ⟨c * ω, mul_pos hc hω, fun x hx r hr => ?_⟩
  have hm : 0 < min r R₀ := lt_min hr hR₀
  have hle := h x hx r hr
  rw [volume_real_ball_eq_unit x hm] at hle
  have hfin : volume (ball x r ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' x r) (measure_mono inter_subset_left)
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzOpenSet` for a Lipschitz domain
(Definition B.1). -/
theorem exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure U, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (c * min r R₀ ^ d) ≤ volume (ball x r ∩ U) :=
  exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzOpenSet
      (IsCkAlphaDomain.isCkAlphaOpenSet hU) hUb hR₀

/-- **Interior and exterior density of balls meeting `∂U`.** For every `R₀ > 0` there is
`c ∈ (0, 1]` such that for every ball `B_r(x)` with `0 < r ≤ R₀` that meets `U` and is not
contained in `U`, `c |B_{2r}(x)| ≤ |B_{2r}(x) ∩ U|` and `c |B_{2r}(x)| ≤ |B_{2r}(x) \ U|`.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is
`exists_volume_real_ball_diff_ge_of_isLipschitzDomain`. -/
theorem exists_volume_real_ball_diff_ge_of_isLipschitzOpenSet {U : Set (Vec d)}
    (hU : IsCkAlphaOpenSet 0 1 U) (hUb : Bornology.IsBounded U) (R₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (x : Vec d) (r : ℝ), 0 < r → r ≤ R₀ →
      (ball x r ∩ U).Nonempty → ¬ ball x r ⊆ U →
        c * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) ∩ U) ∧
          c * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) \ U) := by
  obtain ⟨c, hc, hc1, hden⟩ := hasBoundaryDensity_of_isLipschitzOpenSet hU hUb R₀
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have h21 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  refine ⟨c / 2 ^ d, div_pos hc h2, (div_le_one h2).2 (hc1.trans h21),
    fun x r hr hrR hmeet hsub => ?_⟩
  obtain ⟨z, hz, hzx⟩ := exists_mem_frontier_of_not_subset hU.1 (isPreconnected_ball x hr)
    hmeet hsub
  have hzsub := ball_subset_ball_two_mul_rd hzx
  have heq : c / 2 ^ d * volume.real (ball x (2 * r)) = c * volume.real (ball z r) := by
    rw [volume_real_ball_two_mul_rd x z hr]
    field_simp
  have hfin : volume (ball x (2 * r)) ≠ ⊤ := volume_ball_ne_top' x _
  rw [heq]
  obtain ⟨hin, hout⟩ := hden z hz r hr hrR
  exact ⟨hin.trans (measureReal_mono (inter_subset_inter_left U hzsub)
      (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))),
    hout.trans (measureReal_mono (sdiff_subset_sdiff_left hzsub)
      (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)))⟩

/-- `exists_volume_real_ball_diff_ge_of_isLipschitzOpenSet` for a Lipschitz domain (Definition
B.1). -/
theorem exists_volume_real_ball_diff_ge_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (R₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (x : Vec d) (r : ℝ), 0 < r → r ≤ R₀ →
      (ball x r ∩ U).Nonempty → ¬ ball x r ⊆ U →
        c * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) ∩ U) ∧
          c * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) \ U) :=
  exists_volume_real_ball_diff_ge_of_isLipschitzOpenSet (IsCkAlphaDomain.isCkAlphaOpenSet hU) hUb R₀

/-- **A Euclidean bound of the diameter of a bounded set**: there is `D > 0` with
`|x - y| < D` for all `x, y ∈ U`. -/
theorem exists_euclideanNorm_sub_lt_of_isBounded {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) < D := by
  obtain ⟨R, hR, hUR⟩ := exists_ball_zero_subset_of_isBounded hUb
  refine ⟨2 * R, by positivity, fun x hx y hy => ?_⟩
  have hx' : euclideanNorm (x - 0) < R := hUR hx
  have hy' : euclideanNorm (y - 0) < R := hUR hy
  rw [sub_zero] at hx' hy'
  have hneg : euclideanNorm ((-1 : ℝ) • y) = euclideanNorm y := by
    rw [euclideanNorm_smul_abs, abs_neg, abs_one, one_mul]
  have htri := euclideanNorm_add_le x ((-1 : ℝ) • y)
  rw [hneg, neg_one_smul, ← sub_eq_add_neg] at htri
  linarith

/-- **Bounded Lipschitz domains satisfy (7.30)**: there is `C_U ≥ 1` with
`|B_{2r}(x) ∩ U| ≤ C_U |B_r(x) ∩ U|` for every `x ∈ U` and `r > 0`.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `exists_isRelativelyDoubling_of_isLipschitzDomain`. -/
theorem exists_isRelativelyDoubling_of_isLipschitzOpenSet {U : Set (Vec d)}
    (hU : IsCkAlphaOpenSet 0 1 U) (hUb : Bornology.IsBounded U) :
    ∃ CU : ℝ, 1 ≤ CU ∧ IsRelativelyDoubling U CU := by
  obtain ⟨D, hD, hdiam⟩ := exists_euclideanNorm_sub_lt_of_isBounded hUb
  obtain ⟨c, hc, hc1, hlow⟩ := exists_volume_real_ball_inter_ge_of_isLipschitzOpenSet hU hUb hD
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have h21 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hCU : 1 ≤ 2 ^ d / c := (one_le_div hc).2 (hc1.trans h21)
  refine ⟨2 ^ d / c, hCU, fun x hx r hr => ?_⟩
  have hfin1 : volume (ball x r ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' x r) (measure_mono inter_subset_left)
  have hfin2 : volume (ball x (2 * r) ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' x _) (measure_mono inter_subset_left)
  rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2, ← measureReal_def,
    ← measureReal_def, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 ≤ volume.real (ball x r ∩ U) := measureReal_nonneg
  rcases lt_or_ge r D with hrD | hrD
  · have hl := hlow x (subset_closure hx) r hr
    rw [min_eq_left hrD.le] at hl
    calc volume.real (ball x (2 * r) ∩ U) ≤ volume.real (ball x (2 * r)) :=
          measureReal_mono inter_subset_left (volume_ball_ne_top' x _)
      _ = 2 ^ d / c * (c * volume.real (ball x r)) := by
          rw [volume_real_ball_two_mul_rd x x hr]
          field_simp
      _ ≤ 2 ^ d / c * volume.real (ball x r ∩ U) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
  · have hall : U ⊆ ball x r := fun y hy => (hdiam y hy x hx).trans_le hrD
    calc volume.real (ball x (2 * r) ∩ U) ≤ volume.real (ball x r ∩ U) :=
          measureReal_mono (fun y hy => ⟨hall hy.2, hy.2⟩) hfin1
      _ ≤ 2 ^ d / c * volume.real (ball x r ∩ U) := le_mul_of_one_le_left hpos hCU

/-- `exists_isRelativelyDoubling_of_isLipschitzOpenSet` for a Lipschitz domain (Definition B.1). -/
theorem exists_isRelativelyDoubling_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ CU : ℝ, 1 ≤ CU ∧ IsRelativelyDoubling U CU :=
  exists_isRelativelyDoubling_of_isLipschitzOpenSet (IsCkAlphaDomain.isCkAlphaOpenSet hU) hUb

/-- (7.30) with a larger constant. -/
theorem IsRelativelyDoubling.mono {U : Set (Vec d)} {CU CU' : ℝ} (h : IsRelativelyDoubling U CU)
    (hle : CU ≤ CU') : IsRelativelyDoubling U CU' := fun x hx r hr =>
  (h x hx r hr).trans (by gcongr)

/-- **Iterated doubling**: `|B_{2^k r}(x) ∩ U| ≤ C_U^k |B_r(x) ∩ U|` for `x ∈ U`, `r > 0`. -/
theorem IsRelativelyDoubling.volume_ball_two_pow_mul_le {U : Set (Vec d)} {CU : ℝ}
    (h : IsRelativelyDoubling U CU) {x : Vec d} (hx : x ∈ U) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    volume (ball x (2 ^ k * r) ∩ U) ≤ ENNReal.ofReal CU ^ k * volume (ball x r ∩ U) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc volume (ball x (2 ^ (k + 1) * r) ∩ U)
        = volume (ball x (2 * (2 ^ k * r)) ∩ U) := by
          rw [show (2 : ℝ) ^ (k + 1) * r = 2 * (2 ^ k * r) by ring]
      _ ≤ ENNReal.ofReal CU * volume (ball x (2 ^ k * r) ∩ U) := h x hx _ (by positivity)
      _ ≤ ENNReal.ofReal CU * (ENNReal.ofReal CU ^ k * volume (ball x r ∩ U)) := by
          gcongr
      _ = ENNReal.ofReal CU ^ (k + 1) * volume (ball x r ∩ U) := by rw [pow_succ]; ring

end QSH
