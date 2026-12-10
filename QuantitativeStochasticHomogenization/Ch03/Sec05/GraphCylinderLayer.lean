import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinder

/-!
# The boundary layer of a graph cylinder

Armstrong–Kuusi–Mourrat, Lemma 3.31 (Section 3.5). Filled gap (L331-unif): the multiplier
hypothesis of Theorem 1.17 (`exists_multipliers_of_cutoff`) needs the boundary-layer bound
`|{x ∈ U : dist(x, Uᶜ) ≤ r}| ≤ C r`, which `exists_volume_boundaryLayer_le` gives per domain by a
compactness argument. For the class `G_η` the constant is explicit:
`|{x ∈ W : dist(x, Wᶜ) ≤ r}| ≤ 2^{d-1} · 4 (d + η + 1) a^{d-1} r`
(`volume_boundaryLayer_le_of_inGraphClass`). The points of `W` at distance more than `r` from
`Wᶜ` contain the inner slab `{|x'|_∞ < a - 2r, ψ + 2(η+1) r < x_i < ψ + a - 2(η+1) r}`, and the
volume of the difference is bounded with `volume_slab` and Bernoulli's inequality.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace GraphCylinder

variable {i : Fin d} {ψ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}

/-- The layer constant `2^{d-1} · 4 (d + η + 1)`. -/
def layerConst (d : ℕ) (η : ℝ≥0) : ℝ := 2 ^ (d - 1) * (4 * (d + η + 1))

theorem layerConst_pos (d : ℕ) (η : ℝ≥0) : 0 < layerConst d η := by
  unfold layerConst; positivity

theorem compl_graphCylinder_nonempty (a : ℝ) : (graphCylinder i ψ a)ᶜ.Nonempty := by
  classical
  refine ⟨fun j => if j = i then ψ 0 + a else 0, fun h => ?_⟩
  have h0 : coordsExcept i (fun j => if j = i then ψ 0 + a else 0 : Vec d) = 0 :=
    funext fun j => by simp [coordsExcept, j.2]
  have := h.2.2
  rw [h0] at this
  simp at this

/-- Points of the inner slab are at distance at least `2r` from the complement. -/
theorem le_infDist_of_mem_inner {η : ℝ≥0} (hψ : LipschitzWith η ψ) {a r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : x ∈ slab i ψ (a - 2 * r) (2 * ((η : ℝ) + 1) * r)
      (a - 2 * ((η : ℝ) + 1) * r)) :
    2 * r ≤ Metric.infDist x (graphCylinder i ψ a)ᶜ := by
  obtain ⟨hlat, hlo, hhi⟩ := hx
  refine (Metric.le_infDist (compl_graphCylinder_nonempty a)).2 fun y hy => ?_
  by_contra hlt
  push Not at hlt
  have hxy : ∀ l, |y l - x l| < 2 * r := fun l => by
    rw [dist_comm] at hlt
    have h1 : |y l - x l| ≤ dist y x := by simpa [Real.dist_eq] using dist_le_pi_dist y x l
    exact h1.trans_lt hlt
  have hψ' := abs_le.1 (abs_psi_sub_le hψ (s := 2 * r) (u := coordsExcept i y)
    (v := coordsExcept i x) (by positivity) fun j => (hxy j.1).le)
  have hη : (0 : ℝ) ≤ η := η.2
  refine hy ⟨fun j => ?_, ?_, ?_⟩
  · have h1 := abs_lt.1 (hxy j.1)
    have h2 := abs_lt.1 (hlat j)
    rw [abs_lt]; constructor <;> linarith
  · have h1 := abs_lt.1 (hxy i)
    show ψ (coordsExcept i y) + 0 < y i
    nlinarith
  · have h1 := abs_lt.1 (hxy i)
    show y i < ψ (coordsExcept i y) + a
    nlinarith

/-- **The boundary layer of the class** (Filled gap (L331-unif)): for `W ∈ G_η` and `r > 0`,
`|{x ∈ W : dist(x, Wᶜ) ≤ r}| ≤ 2^{d-1} · 4 (d + η + 1) a^{d-1} r`. -/
theorem volume_boundaryLayer_le_of_inGraphClass {η : ℝ≥0} {a : ℝ} {W : Set (Vec d)}
    (hW : InGraphClass i η a W) (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    volume.real {x ∈ W | Metric.infDist x Wᶜ ≤ r} ≤ layerConst d η * a ^ (d - 1) * r := by
  obtain ⟨ψ, -, hψ, rfl⟩ := hW
  have hη : (0 : ℝ) ≤ η := η.2
  have hc := hψ.continuous
  set P : ℝ := (2 * a) ^ (d - 1) with hPdef
  have hP : 0 < P := by positivity
  have hgoal : layerConst d η * a ^ (d - 1) * r = P * (4 * (d + η + 1) * r) := by
    rw [hPdef, mul_pow, layerConst]; ring
  have hWv : volume.real (graphCylinder i ψ a) = P * a := volume_real_graphCylinder hc ha.le
  have hWfin : volume (graphCylinder i ψ a) ≠ ∞ := by
    rw [graphCylinder, volume_slab hc]; finiteness
  have hd1 : ((d - 1 : ℕ) : ℝ) ≤ d := Nat.cast_le.2 (Nat.sub_le d 1)
  rw [hgoal]
  by_cases hm : 4 * ((η : ℝ) + 1) * r ≤ a
  · set inner := slab i ψ (a - 2 * r) (2 * ((η : ℝ) + 1) * r) (a - 2 * ((η : ℝ) + 1) * r)
    have hsub : {x ∈ graphCylinder i ψ a | Metric.infDist x (graphCylinder i ψ a)ᶜ ≤ r} ⊆
        graphCylinder i ψ a \ inner := fun x hx =>
      ⟨hx.1, fun hxi => by linarith [le_infDist_of_mem_inner hψ hr hxi, hx.2]⟩
    have h0 : 0 ≤ 2 * ((η : ℝ) + 1) * r := by positivity
    have hin : inner ⊆ graphCylinder i ψ a := fun x hx =>
      ⟨fun j => (hx.1 j).trans_le (by linarith), by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hinv : volume.real inner = (2 * (a - 2 * r)) ^ (d - 1) * (a - 4 * ((η : ℝ) + 1) * r) := by
      rw [volume_real_slab hc (by nlinarith) (by nlinarith)]; ring
    refine (measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hWfin)).trans ?_
    rw [measureReal_sdiff hin (isOpen_slab hc).measurableSet hWfin, hWv, hinv]
    -- Bernoulli: `(1 - 2r/a)^{d-1} ≥ 1 - (d-1) 2r/a`
    set t := 2 * r / a with htdef
    have hta : t * a = 2 * r := by rw [htdef]; field_simp
    have ht2 : -2 ≤ -t := by
      have : t ≤ 1 := by rw [htdef, div_le_one ha]; nlinarith
      linarith
    have hB := one_add_mul_le_pow ht2 (d - 1)
    have hY : (2 * (a - 2 * r)) ^ (d - 1) = P * (1 + -t) ^ (d - 1) := by
      rw [hPdef, ← mul_pow]; congr 1; rw [htdef]; field_simp; ring
    rw [hY]
    set Q := (1 + -t) ^ (d - 1)
    have hm0 : 0 ≤ a - 4 * ((η : ℝ) + 1) * r := by linarith
    have hQ : (1 + ((d - 1 : ℕ) : ℝ) * -t) * (a - 4 * ((η : ℝ) + 1) * r) ≤
        Q * (a - 4 * ((η : ℝ) + 1) * r) := mul_le_mul_of_nonneg_right hB hm0
    have ht0 : 0 ≤ t := by positivity
    have hkey : a - Q * (a - 4 * ((η : ℝ) + 1) * r) ≤ 4 * (d + η + 1) * r := by
      have : ((d - 1 : ℕ) : ℝ) * t * (4 * ((η : ℝ) + 1) * r) ≥ 0 := by positivity
      nlinarith
    nlinarith
  · push Not at hm
    refine (measureReal_mono (fun x hx => hx.1) hWfin).trans ?_
    rw [hWv]
    have : a ≤ 4 * (d + η + 1) * r := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    exact mul_le_mul_of_nonneg_left this hP.le

end GraphCylinder

end QSH
