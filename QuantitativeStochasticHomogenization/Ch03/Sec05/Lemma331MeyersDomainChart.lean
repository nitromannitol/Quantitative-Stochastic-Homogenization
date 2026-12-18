import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryStarShaped

/-!
# Lemma 3.31: small boundary balls minus a `C¹` domain are star-shaped with respect to a ball

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (pp. 111–112), piece
`g4` of the boundary Meyers estimate (`BoundaryMeyersStatement`): the exterior half of the
boundary density of `B_t ∩ U`.

`exists_starShaped_ball_inter` (`BoundaryStarShaped.lean`) shows that `B_ρ ∩ U` is star-shaped
with respect to a ball of radius `ρ/8`. The same chart function `F(y) = (Qy)_i - ψ((Qy)')`, with
`U ∩ N = {F > 0}`, `F(0) = 0` and `|∇F - m| ≤ |m|/16` on `B_ρ`, gives the same for `-F` and `-m`:
with `p = -(ρ / 2|m|) m`, `B_{ρ/8}(p) ⊆ B_ρ \ U` and `[w, y] ⊆ B_ρ \ U` for `w ∈ B_{ρ/8}(p)`,
`y ∈ B_ρ \ U` (`exists_starShaped_ball_diff`; in a chart ball, with the radius of the chart
ball and of the slope bound, `starShaped_ball_diff_of_chartBall`).
-/

open Set Filter Topology
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace QSH

open BoundaryStarShaped

variable {d : ℕ}

/-- Filled gap (L331-unif): **`-F` is approximated by `-m`** when `F` is approximated by `m`. -/
theorem BoundaryStarShaped.IsLinearApprox.neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → ℝ} {m : E} {η ρ : ℝ} (h : IsLinearApprox F m η ρ) :
    IsLinearApprox (fun v => -F v) (-m) η ρ := by
  refine ⟨by simp [h.1], fun x hx y hy => ?_⟩
  have := h.2 x hx y hy
  rw [inner_neg_left, inner_neg_left]
  rwa [show -F x - -⟪m, x⟫ - (-F y - -⟪m, y⟫) = -((F x - ⟪m, x⟫) - (F y - ⟪m, y⟫)) by ring,
    abs_neg]

/-- Filled gap (L331-unif): **small boundary balls minus `U` are star-shaped with respect to a
ball, in a chart ball.** For a chart ball `(Q, i, ψ)` of radius `ρc` at `0 ∈ ∂U` and `η` with
`|∇ψ − ∇ψ(0)| ≤ 1/16` on `B_η`: for every `ρ ∈ (0, min ρc η]` there is a point `p` with
`B_{ρ/8}(p) ⊆ B_ρ \ U` and `[w, y] ⊆ B_ρ \ U` for all `w ∈ B_{ρ/8}(p)` and `y ∈ B_ρ \ U`. The
chart part of the proof is `exists_linearApprox_of_chartBall`. -/
theorem starShaped_ball_diff_of_chartBall {U : Set (Vec d)} {γ : NNReal} {H ρc ε η : ℝ}
    {Q : Mat d} {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hch : IsC1HolderChartBall U γ H 0 ρc Q i ψ ε) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U)
    (hslope : ∀ a ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) η,
      ‖fderiv ℝ ψ a - fderiv ℝ ψ 0‖ ≤ 1 / 16) :
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ min ρc η → ∃ p : Vec d,
      ball p (ρ / 8) ⊆ ball 0 ρ \ U ∧
      ∀ y ∈ ball 0 ρ \ U, ∀ w ∈ ball p (ρ / 8), segment ℝ w y ⊆ ball 0 ρ \ U := by
  obtain ⟨F, m, hm, hUF, happ⟩ := exists_linearApprox_of_chartBall hch hUo h0 hslope
  intro ρ hρ hρm
  have happrox := happ ρ hρ hρm
  have hη0 : (0 : ℝ) ≤ ‖m‖ / 16 := by positivity
  have hUNF : ∀ y ∈ ball (0 : Vec d) ρ, (y ∈ U ↔ 0 < F (toE d y)) := fun y hy => by
    refine hUF y ?_
    have h : euclideanNorm (y - 0) < ρ := hy
    exact h.trans_le (hρm.trans (min_le_left _ _))
  -- the complement: `B_ρ \ U = B_ρ ∩ {F ≤ 0}`, and `-F` is approximated by `-m`
  have happrox' := happrox.neg
  have hm' : -m ≠ 0 := neg_ne_zero.2 hm
  have hη' : 16 * (‖m‖ / 16) ≤ ‖-m‖ := by rw [norm_neg]; linarith
  refine ⟨(toE d).symm (center (-m) ρ), ?_, ?_⟩
  · intro w hw
    have hw' : toE d w ∈ Metric.ball (center (-m) ρ) (ρ / 8) := by
      simpa using (mem_ball_iff_toE).1 hw
    have hw0 : w ∈ ball 0 ρ := by
      rw [mem_ball_iff_toE]
      simpa using mem_ball_zero_of_mem_ball_center hm' hρ hw'
    refine ⟨hw0, fun hwU => ?_⟩
    have h1 := pos_of_mem_ball_center happrox' hm' hρ hη0 hη' hw'
    have h2 := (hUNF w hw0).1 hwU
    linarith
  · rintro y ⟨hy, hyU⟩ w hw z ⟨a, b, ha, hb, hab, rfl⟩
    have hw' : toE d w ∈ Metric.ball (center (-m) ρ) (ρ / 8) := by
      simpa using (mem_ball_iff_toE).1 hw
    have hy' : toE d y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ := by
      simpa using (mem_ball_iff_toE (z := 0)).1 hy
    have hFy : 0 ≤ -F (toE d y) := by
      have : ¬ 0 < F (toE d y) := fun h => hyU ((hUNF y hy).2 h)
      linarith [not_lt.1 this]
    rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with hb2 | hb2
    · subst hb2
      have : a = 0 := by linarith
      subst this
      simpa using (⟨hy, hyU⟩ : y ∈ ball 0 ρ \ U)
    have ha' : a = 1 - b := by linarith
    subst ha'
    obtain ⟨hzB, hzF⟩ := pos_of_mem_segment happrox' hm' hρ hη0 hη' hw' hy' hFy hb hb2
    have hmap : toE d ((1 - b) • w + b • y) = (1 - b) • toE d w + b • toE d y := by
      simp only [map_add, map_smul]
    have hz0 : (1 - b) • w + b • y ∈ ball 0 ρ := by
      rw [mem_ball_iff_toE, hmap]
      simpa using hzB
    refine ⟨hz0, fun hzU => ?_⟩
    have h2 := (hUNF _ hz0).1 hzU
    rw [hmap] at h2
    linarith

/-- Filled gap (L331-unif): **small boundary balls minus a `C^{1,γ}` domain are star-shaped with
respect to a ball.** Let `U` be a `C^{1,γ}` domain with `0 ∈ ∂U`. There is `ρ₀ > 0` such that
for every `ρ ∈ (0, ρ₀]` there is a point `p` with `B_{ρ/8}(p) ⊆ B_ρ \ U` and
`[w, y] ⊆ B_ρ \ U` for all `w ∈ B_{ρ/8}(p)` and `y ∈ B_ρ \ U`. The chart part of the proof is
that of `exists_starShaped_ball_inter` (`starShaped_ball_diff_of_chartBall`). -/
theorem exists_starShaped_ball_diff {U : Set (Vec d)} {γ : NNReal}
    (hU : IsCkAlphaDomain 1 γ U) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∃ p : Vec d,
      ball p (ρ / 8) ⊆ ball 0 ρ \ U ∧
      ∀ y ∈ ball 0 ρ \ U, ∀ w ∈ ball p (ρ / 8), segment ℝ w y ⊆ ball 0 ρ \ U := by
  obtain ⟨H, ρc, ε, Q, i, ψ, -, hch⟩ := exists_c1HolderChartBall hU h0
  obtain ⟨-, η, hη, hηc⟩ := hch.exists_slope_radius (c := 1 / 16) (by norm_num)
  exact ⟨min ρc η, lt_min hch.1 hη,
    starShaped_ball_diff_of_chartBall hch hU.1 h0 fun a ha => (hηc a ha).le⟩

end QSH
