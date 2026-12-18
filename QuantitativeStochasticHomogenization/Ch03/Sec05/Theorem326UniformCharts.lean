import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331MeyersDomainDensity
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331DataExtension
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Chart
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma332
import QuantitativeStochasticHomogenization.Ch07.Sec02.C1GammaChartCover

/-!
# Theorem 3.26 at every boundary point: the chart numbers and the uniform geometric lemmas

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 3.26 (pp. 106–107) and the geometry of its proof: Lemma 3.29, Step 1 ("we can find
`r₀` small enough so that the boundary of `U` is the graph `x_d = ψ(x')`", p. 109) and the
boundary pieces of Lemma 3.31 (pp. 111–112). The proof of Lemma 7.15 (p. 293) uses
Theorem 3.26 at every boundary point with one constant.

Filled gap: every radius of these steps is chosen from the numbers of a chart at `0`, before the
domain (quantifiers `∀ numbers, ∃ radius, ∀ W`):

* `C1HolderChartAt W γ L H r`: a `C^{1,γ}` chart ball of radius `r` at `0` whose graph function
  `ψ` has `|∇ψ(0)| ≤ L` and `[∇ψ]_{C^{0,γ}} ≤ H`; `LipschitzChartAt W L δ`: an `L`-Lipschitz
  chart on a neighborhood of `B_δ`; `BoundaryChartDataAt`: both.
* The uniform forms: the chart with a horizontal tangent (`exists_normalChart_uniform`), the
  star-shaped balls and the boundary density (`exists_starShaped_ball_inter_uniform`,
  `exists_starShaped_ball_diff_uniform`, `exists_hasBoundaryDensity_ball_inter_uniform`), the
  chart extension (`exists_chartExtension_uniform`), the sandwich domains
  (`exists_graphCylinder_sandwich_uniform`) and the Lipschitz chart of Lemma 3.32
  (`exists_chart_at_zero_of_lipschitzChartAt`). Each but the last is the existing lemma with the
  radius taken from the Hölder bound `|∇ψ(a) − ∇ψ(0)| ≤ H|a|^γ` instead of the continuity of `∇ψ`
  at `0`; the radius of the last is the Lipschitz chart's `δ`, not a Hölder radius.
* Translates `U − z = (· + z)⁻¹' U` (`isCkAlphaDomain_one_preimage_add`,
  `isBounded_preimage_add`, `zero_mem_frontier_preimage_add`) and one set of chart numbers at
  every boundary point of a bounded `C^{1,γ}` domain (`exists_boundaryChartDataAt_uniform`, from
  the finite chart cover `exists_c1GammaChartBalls`).
-/

open MeasureTheory Set
open scoped NNReal Matrix Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The numbers of a chart -/

/-- **A `C^{1,γ}` chart at the boundary point `0` with the numbers `(L, H, r)`**: a chart ball
`B_r` of `W` (`IsC1HolderChartBall`, horizontal coordinates in the ball of radius `r`, `∇ψ`
`(H, γ)`-Hölder there) with `|∇ψ(0)| ≤ L`. -/
def C1HolderChartAt (W : Set (Vec d)) (γ : ℝ≥0) (L H r : ℝ) : Prop :=
  ∃ (Q : Mat d) (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ),
    IsC1HolderChartBall W γ H 0 r Q i ψ r ∧ ‖fderiv ℝ ψ 0‖ ≤ L

/-- **A Lipschitz chart at the boundary point `0` with the numbers `(L, δ)`**: an open `N`
containing `B_δ` on which `W` is the region above the graph of a function `ψ` that is
`L`-Lipschitz on a set of horizontal coordinates containing those of `N` (the chart used by
`Lemma332.exists_chart_at_zero`). This is the chart of Definition B.1 (p. 465), as in the
library's `IsLipschitzDomain`: ψ is Lipschitz on a set of horizontal coordinates containing
those of `N`, not on all of ℝ^{d−1}; a `C^{1,γ}` chart gives it on its ball
(`C1HolderChartAt.lipschitzChartAt`). -/
def LipschitzChartAt (W : Set (Vec d)) (L δ : ℝ) : Prop :=
  ∃ (N : Set (Vec d)) (Q : Mat d) (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ)
    (V : Set ({k : Fin d // k ≠ i} → ℝ)),
    IsOpen N ∧ (∀ w : Vec d, euclideanNorm w < δ → w ∈ N) ∧
    Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N V ∧
    LipschitzOnWith (Real.toNNReal L) ψ V ∧
    W ∩ N = {y ∈ N | ψ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}

/-- The chart data at `0`: both charts, with one `L`. -/
def BoundaryChartDataAt (W : Set (Vec d)) (γ : ℝ≥0) (L H r δ : ℝ) : Prop :=
  C1HolderChartAt W γ L H r ∧ LipschitzChartAt W L δ

theorem C1HolderChartAt.mono_L {W : Set (Vec d)} {γ : ℝ≥0} {L L' H r : ℝ}
    (h : C1HolderChartAt W γ L H r) (hL : L ≤ L') : C1HolderChartAt W γ L' H r :=
  let ⟨Q, i, ψ, hch, hψ⟩ := h
  ⟨Q, i, ψ, hch, hψ.trans hL⟩

open BoundaryChartNormal in
/-- **The Lipschitz chart of a `C^{1,γ}` chart**: on the ball of radius `r` of horizontal
coordinates, `|∇ψ| ≤ |∇ψ(0)| + H r^γ ≤ L + H r^γ`. -/
theorem C1HolderChartAt.lipschitzChartAt {W : Set (Vec d)} {γ : ℝ≥0} {L H r : ℝ}
    (h : C1HolderChartAt W γ L H r) (hH : 0 ≤ H) :
    LipschitzChartAt W (L + H * r ^ (γ : ℝ)) r := by
  obtain ⟨Q, i, ψ, ⟨hr, hQ, hmaps, hψC, hHol, hset⟩, hψL⟩ := h
  have hz0 : coordsExcept i (Q *ᵥ (0 : Vec d)) = 0 := by rw [Matrix.mulVec_zero]; rfl
  rw [hz0] at hmaps hψC hHol
  have hdiff : ∀ a ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) r, DifferentiableAt ℝ ψ a :=
    fun a ha => (hψC.1.differentiableOn one_ne_zero).differentiableAt
      (Metric.isOpen_ball.mem_nhds ha)
  have hbound : ∀ a ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) r,
      ‖fderiv ℝ ψ a‖ ≤ L + H * r ^ (γ : ℝ) := fun a ha => by
    have h1 := hHol a ha 0 (Metric.mem_ball_self hr)
    rw [sub_zero] at h1
    have h2 : H * ‖a‖ ^ (γ : ℝ) ≤ H * r ^ (γ : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg a)
        (mem_ball_zero_iff.1 ha).le γ.2) hH
    have h3 := norm_le_norm_add_norm_sub' (fderiv ℝ ψ a) (fderiv ℝ ψ 0)
    linarith
  have hnn : 0 ≤ L + H * r ^ (γ : ℝ) :=
    ((norm_nonneg _).trans (hbound 0 (Metric.mem_ball_self hr)))
  refine ⟨ball 0 r, Q, i, ψ, Metric.ball 0 r, C1GammaBall.isOpen_ball 0 r, fun w hw => ?_, hQ,
    hmaps, ?_, hset⟩
  · show euclideanNorm (w - 0) < r
    rwa [sub_zero]
  · refine (convex_ball _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) hdiff fun a ha => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hnn]
    exact hbound a ha

/-! ## The uniform geometric lemmas -/

/-- The radius on which `|∇ψ − ∇ψ(0)| < c` for every chart with Hölder constant `H` and
horizontal radius `ε` (`IsC1HolderChartBall.slope_lt_of_holder`). -/
theorem slopeRadius_pos {ε H c : ℝ} (γ : ℝ≥0) (hε : 0 < ε) (hH : 0 ≤ H) (hc : 0 < c) :
    0 < min ε ((c / (H + 1)) ^ (1 / (γ : ℝ))) :=
  lt_min hε (Real.rpow_pos_of_pos (div_pos hc (by linarith)) _)

/-- B1. **The chart with a horizontal tangent, uniform form** of
`exists_c1HolderChartBall_fderiv_eq_zero`: for the numbers `(L, H, r)` there are `(H', ρ', ε')`
such that every `C^{1,γ}` chart at `0` with these numbers gives a chart ball at `0` with Hölder
constant `H'`, radius `ρ'`, horizontal radius `ε'` and `∇ψ(0) = 0`. -/
theorem exists_normalChart_uniform (d : ℕ) {γ : ℝ≥0} (hγ : 0 < γ) {L H r : ℝ} (hL : 0 ≤ L)
    (hH : 0 ≤ H) (hr : 0 < r) :
    ∃ H' ρ' ε' : ℝ, 0 ≤ H' ∧ 0 < ρ' ∧ 0 < ε' ∧ ∀ W : Set (Vec d), IsOpen W →
      (0 : Vec d) ∈ frontier W → C1HolderChartAt W γ L H r →
      ∃ (Q : Mat d) (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ),
        IsC1HolderChartBall W γ H' 0 ρ' Q i ψ ε' ∧ fderiv ℝ ψ 0 = 0 := by
  obtain ⟨H', κ, hH', hκ, hall⟩ := exists_c1HolderChartBall_fderiv_eq_zero_of_slope d γ hL hH hr
    (slopeRadius_pos (c := 1 / 2) γ hr hH (by norm_num))
  refine ⟨H', min r κ, κ, hH', lt_min hr hκ, hκ, fun W hWo h0 ⟨Q, i, ψ, hch, hψL⟩ => ?_⟩
  obtain ⟨Q', ψ', hch', hD⟩ :=
    hall hWo h0 hch hψL (hch.slope_lt_of_holder hγ hH (by norm_num))
  exact ⟨Q', i, ψ', hch', hD⟩

/-- B3a. **Uniform form of `exists_starShaped_ball_inter`**: the radius
`ρ₀ = min r (min r ((1/16)/(H + 1))^{1/γ})` depends only on the numbers of the chart. -/
theorem exists_starShaped_ball_inter_uniform (d : ℕ) {γ : ℝ≥0} (hγ : 0 < γ) {L H r : ℝ}
    (hH : 0 ≤ H) (hr : 0 < r) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ W : Set (Vec d), IsOpen W → (0 : Vec d) ∈ frontier W →
      C1HolderChartAt W γ L H r →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∃ p : Vec d,
        ball p (ρ / 8) ⊆ ball 0 ρ ∩ W ∧
        ∀ y ∈ ball 0 ρ ∩ W, ∀ w ∈ ball p (ρ / 8), segment ℝ w y ⊆ ball 0 ρ ∩ W :=
  ⟨_, lt_min hr (slopeRadius_pos (c := 1 / 16) γ hr hH (by norm_num)),
    fun _ hWo h0 ⟨_, _, _, hch, _⟩ => starShaped_ball_inter_of_chartBall hch hWo h0
      fun a ha => (hch.slope_lt_of_holder hγ hH (by norm_num) a ha).le⟩

/-- B3b. **Uniform form of `exists_starShaped_ball_diff`**, with the radius of B3a. -/
theorem exists_starShaped_ball_diff_uniform (d : ℕ) {γ : ℝ≥0} (hγ : 0 < γ) {L H r : ℝ}
    (hH : 0 ≤ H) (hr : 0 < r) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ W : Set (Vec d), IsOpen W → (0 : Vec d) ∈ frontier W →
      C1HolderChartAt W γ L H r →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∃ p : Vec d,
        ball p (ρ / 8) ⊆ ball 0 ρ \ W ∧
        ∀ y ∈ ball 0 ρ \ W, ∀ w ∈ ball p (ρ / 8), segment ℝ w y ⊆ ball 0 ρ \ W :=
  ⟨_, lt_min hr (slopeRadius_pos (c := 1 / 16) γ hr hH (by norm_num)),
    fun _ hWo h0 ⟨_, _, _, hch, _⟩ => starShaped_ball_diff_of_chartBall hch hWo h0
      fun a ha => (hch.slope_lt_of_holder hγ hH (by norm_num) a ha).le⟩

/-- B3c. **Uniform form of `exists_hasBoundaryDensity_ball_inter`** (`T = min ρ₁ ρ₂` of B3a and
B3b). With `theorem_C_7_ball_inter_of_density` this gives the scale of
`theorem_C_7_ball_inter_uniform` from the numbers. -/
theorem exists_hasBoundaryDensity_ball_inter_uniform (d : ℕ) {γ : ℝ≥0} (hγ : 0 < γ)
    {L H r : ℝ} (hH : 0 ≤ H) (hr : 0 < r) :
    ∃ T : ℝ, 0 < T ∧ ∀ W : Set (Vec d), IsOpen W → (0 : Vec d) ∈ frontier W →
      C1HolderChartAt W γ L H r →
      ∀ t : ℝ, 0 < t → t ≤ T →
        HasBoundaryDensity (ball 0 t ∩ W) ((1 / 64 : ℝ) ^ d) (2 * t) ∧
        volume.real (ball (0 : Vec d) (t / 8)) ≤ volume.real (ball 0 t ∩ W) := by
  obtain ⟨ρ₁, hρ₁, hin⟩ := exists_starShaped_ball_inter_uniform d hγ (L := L) hH hr
  obtain ⟨ρ₂, hρ₂, hout⟩ := exists_starShaped_ball_diff_uniform d hγ (L := L) hH hr
  exact ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun W hWo h0 hch t ht htT =>
    hasBoundaryDensity_ball_inter_of_starShaped hWo ht
      (hin W hWo h0 hch t ht (htT.trans (min_le_left _ _)))
      (hout W hWo h0 hch t ht (htT.trans (min_le_right _ _)))⟩

/-- B4a. **Uniform form of `Lemma331DataExtension.exists_chartExtension`**: the chart of B1 and
`r₁ = min ε' ((1/16)/(H' + 1))^{1/γ}` (on which `|∇ψ| ≤ 1/16`) give `T = min ρ' (min r₁ ε') / 2`;
the constant is `1 + d² (1 + 2d)`. -/
theorem exists_chartExtension_uniform (d : ℕ) (hd : 1 ≤ d) {γ : ℝ≥0} (hγ : 0 < γ) {L H r : ℝ}
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hr : 0 < r) :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ W : Set (Vec d), IsCkAlphaDomain 1 γ W →
      (0 : Vec d) ∈ frontier W → C1HolderChartAt W γ L H r →
      ∃ π : Vec d → Vec d, π 0 = 0 ∧ ContDiffOn ℝ 1 π (ball 0 (2 * T)) ∧
      ∀ t : ℝ, 0 < t → t ≤ T →
        (∀ x ∈ ball (0 : Vec d) (15 / 16 * t), π x ∈ ball 0 t ∩ frontier W) ∧
        ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
          (∀ x ∈ ball (0 : Vec d) (15 / 16 * t),
            euclideanNorm (gradient (fun y => g (π y)) x) ≤
              C * euclideanNorm (gradient g (π x))) ∧
          ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
            VanishesOnFrontierWithin (ball 0 t) W (fun x => u x - g x)
                (fun x => G x - gradient g x) →
            VanishesOnFrontierWithin (ball 0 t) W (fun x => u x - g (π x))
                (fun x => G x - gradient (fun y => g (π y)) x) := by
  obtain ⟨H', ρ', ε', hH', hρ', hε', hnormal⟩ := exists_normalChart_uniform d hγ hL hH hr
  have hr₁ := slopeRadius_pos (c := 1 / 16) γ hε' hH' (by norm_num)
  refine ⟨min ρ' (min (min ε' ((1 / 16 / (H' + 1)) ^ (1 / (γ : ℝ)))) ε') / 2,
    1 + (d : ℝ) ^ 2 * (1 + 2 * d), div_pos (lt_min hρ' (lt_min hr₁ hε')) two_pos, by positivity,
    fun W hW h0 hch => ?_⟩
  obtain ⟨Q, i, ψ, hch', hD⟩ := hnormal W hW.1 h0 hch
  exact Lemma331DataExtension.exists_chartExtension_of_chartBall hd hW h0 hch' hr₁
    fun z hz => by
      simpa [hD] using (hch'.slope_lt_of_holder hγ hH' (c := 1 / 16) (by norm_num) z hz).le

/-- B4b. **Uniform form of `exists_graphCylinder_sandwich`**: its `T` is explicit in the chart of
B1 and the radius of B3a. -/
theorem exists_graphCylinder_sandwich_uniform (d : ℕ) {γ : ℝ≥0} (hγ : 0 < γ) {L H r : ℝ}
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hr : 0 < r) :
    ∃ T : ℝ, 0 < T ∧ ∀ W : Set (Vec d), IsOpen W → (0 : Vec d) ∈ frontier W →
      C1HolderChartAt W γ L H r →
      ∀ t : ℝ, 0 < t → t ≤ T → ∃ V : Set (Vec d),
        InGraphClass (1 / 20) (3 / 10) V ∧ IsOpen V ∧ V ⊆ ball 0 (7 / 16) ∧
        ball 0 (t / 2) ∩ W ⊆ (2 * t) • V ∧ (2 * t) • V ⊆ ball 0 (7 / 8 * t) ∩ W ∧
        volume (ball (0 : Vec d) (t / 16)) ≤ volume (ball 0 (t / 2) ∩ W) := by
  obtain ⟨H', ρ', ε', hH', hρ', hε', hnormal⟩ := exists_normalChart_uniform d hγ hL hH hr
  obtain ⟨ρ₀, hρ₀, hstar⟩ := exists_starShaped_ball_inter_uniform d hγ (L := L) hH hr
  refine ⟨min (min (ρ' / 2) (ε' / 2)) (min (2 * ρ₀) ((1 / 20 / (H' + 1)) ^ (1 / (γ : ℝ)))),
    lt_min (lt_min (half_pos hρ') (half_pos hε')) (lt_min (mul_pos two_pos hρ₀)
      (Real.rpow_pos_of_pos (div_pos (by norm_num) (by linarith)) _)),
    fun W hWo h0 hch => ?_⟩
  obtain ⟨Q, i, ψ, hch', hD⟩ := hnormal W hWo h0 hch
  exact graphCylinder_sandwich_of_chartBall hWo hγ h0 hH' hch' hD
    fun ρ h1 h2 => (hstar W hWo h0 hch ρ h1 h2).imp fun _ hp => hp.1

/-- B2. **Quantitative form of `Lemma332.exists_chart_at_zero`**: its `δ` and `L` are the
numbers of the Lipschitz chart (`Lemma332.exists_chart_at_zero_of_chart`). -/
theorem exists_chart_at_zero_of_lipschitzChartAt {W : Set (Vec d)} (hWo : IsOpen W)
    (h0 : (0 : Vec d) ∈ frontier W) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hch : LipschitzChartAt W L δ) :
    ∃ ν : Vec d, euclideanNorm ν = 1 ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ W) ∧
      (∀ x ∈ W, (2 * L + 2) * euclideanNorm x < δ →
        (∀ s : ℝ, 0 < s → s ≤ (2 * L + 1) * euclideanNorm x → s • ν ∈ W) ∧
        (∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ((2 * L + 1) * euclideanNorm x) • ν + μ • x ∈ W) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (2 * L + 1) * euclideanNorm x → x + s • ν ∈ W)) := by
  obtain ⟨N, Q, i, ψ, V, hNo, hN, hQ, hNV, hψ, hWN⟩ := hch
  have h := Lemma332.exists_chart_at_zero_of_chart hWo h0 hNo hδ hN hQ hNV hψ hWN
  rwa [Real.coe_toNNReal _ hL] at h

/-! ## Translates -/

theorem isBounded_preimage_add {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (z : Vec d) :
    Bornology.IsBounded ((· + z) ⁻¹' U) := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := R + ‖z‖)).subset fun x hx => ?_
  have h := hR (show x + z ∈ U from hx)
  rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
  have := norm_sub_le (x + z) z
  rw [add_sub_cancel_right] at this
  linarith

theorem zero_mem_frontier_preimage_add {U : Set (Vec d)} {z : Vec d} (hz : z ∈ frontier U) :
    (0 : Vec d) ∈ frontier ((· + z) ⁻¹' U) := by
  have h := (Homeomorph.addRight z).preimage_frontier U
  have hc : ⇑(Homeomorph.addRight z) = fun x => x + z := rfl
  rw [hc] at h
  rw [← h]
  show 0 + z ∈ frontier U
  rwa [zero_add]

/-- The `C^{1,α}` regularity of a translated chart function `a ↦ γ(a + p) − c`.
For `k = 1` only (the chain of Theorem 3.26 needs only `k = 1`). -/
theorem isCkAlphaOn_one_comp_add_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {γ : E → ℝ} {S T : Set E} {p : E} (c : ℝ) (h : IsCkAlphaOn 1 α γ S)
    (hT : MapsTo (· + p) T S) : IsCkAlphaOn 1 α (fun a => γ (a + p) - c) T := by
  obtain ⟨hC, M, hM⟩ := HolderCalculus.isCkAlphaOn_one_iff.1 h
  have hfd : ∀ a, fderiv ℝ (fun a => γ (a + p) - c) a = fderiv ℝ γ (a + p) := fun a => by
    rw [fderiv_sub_const, fderiv_comp_add_right]
  refine HolderCalculus.isCkAlphaOn_one_iff.2
    ⟨(hC.comp (contDiffOn_id.add contDiffOn_const) hT).sub contDiffOn_const, M,
      fun x hx y hy => ?_⟩
  rw [hfd x, hfd y]
  have := hM (x + p) (hT hx) (y + p) (hT hy)
  rwa [edist_add_right] at this

/-- B6b. **Translates of `C^{1,α}` domains** (Definition B.1: the chart
`((· + z)⁻¹' N, Q, i, a ↦ γ(a + (Qz)') − (Qz)_i)` at `x` from the chart `(N, Q, i, γ)` at
`x + z`). For `k = 1` only (the chain of Theorem 3.26 needs only `k = 1`). -/
theorem isCkAlphaDomain_one_preimage_add {α : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 α U) (z : Vec d) : IsCkAlphaDomain 1 α ((· + z) ⁻¹' U) := by
  have hc : ⇑(Homeomorph.addRight z) = fun x => x + z := rfl
  refine ⟨hU.1.preimage (continuous_id.add continuous_const), ?_, fun x hx => ?_⟩
  · have h := (Homeomorph.addRight z).isConnected_preimage (s := U)
    rw [hc] at h
    exact h.2 hU.2.1
  have hxz : x + z ∈ frontier U := by
    have h := (Homeomorph.addRight z).preimage_frontier U
    rw [hc] at h
    rw [← h] at hx
    exact hx
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, hNW, hγ, hUN⟩ := hU.2.2 (x + z) hxz
  set p : {j : Fin d // j ≠ i} → ℝ := coordsExcept i (Q *ᵥ z) with hp
  have hcadd : ∀ y : Vec d, coordsExcept i (Q *ᵥ (y + z)) = coordsExcept i (Q *ᵥ y) + p :=
    fun y => by rw [Matrix.mulVec_add]; rfl
  refine ⟨(· + z) ⁻¹' N, hNo.preimage (continuous_id.add continuous_const), hxN, Q, hQ, i,
    fun a => γ (a + p) - (Q *ᵥ z) i, (· + p) ⁻¹' W,
    hWo.preimage (continuous_id.add continuous_const), fun y hy => ?_,
    isCkAlphaOn_one_comp_add_sub _ hγ fun a ha => ha, ?_⟩
  · show coordsExcept i (Q *ᵥ y) + p ∈ W
    rw [← hcadd]
    exact hNW hy
  · ext y
    have hUy := Set.ext_iff.1 hUN (y + z)
    simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq] at hUy ⊢
    rw [hUy, hcadd, Matrix.mulVec_add, Pi.add_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith⟩

/-! ## One set of chart numbers at every boundary point -/

open BoundaryChartNormal ConvexChart in
/-- B0. **One set of chart numbers at every boundary point** of a bounded `C^{1,γ}` domain. The
finite chart cover `exists_c1GammaChartBalls` of the compact `∂U` gives chart balls
`B_{ρ_j}(x_j)` with one bound `L₀` of `∇g_j` and one Hölder constant `M`, whose half balls cover
`∂U`. With `r₁ = min_j ρ_j / 2`, `B_{r₁}(z) ⊆ B_{ρ_j}(x_j)` when `z ∈ B_{ρ_j/2}(x_j)`, and with
`r = r₁ / (d + 1)` the horizontal ball of radius `r` around `(Qz)'` lies in the open set of the
chart `j`. The chart `a ↦ g_j(a + (Qz)') − (Qz)_i` of `U − z` at `0` has the numbers
`(L₀, M, r)` (`C1HolderChartAt`), and the Lipschitz chart `(L₀ + M r^γ, r)`
(`C1HolderChartAt.lipschitzChartAt`). -/
theorem exists_boundaryChartDataAt_uniform {U : Set (Vec d)} {γ : ℝ≥0}
    (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U) :
    ∃ L H r δ : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ 0 < r ∧ 0 < δ ∧
      ∀ z ∈ frontier U, BoundaryChartDataAt ((· + z) ⁻¹' U) γ L H r δ := by
  have hK : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨J, L₀, M, x, ρ, Q, i, g, W, -, hch, hcov⟩ := exists_c1GammaChartBalls hU hK subset_rfl
  obtain ⟨r₁, hr₁, hr₁le⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ j, r₁ ≤ ρ j / 2 := by
    rcases isEmpty_or_nonempty (Fin J) with hJ | hJ
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun j => ρ j / 2), ?_,
        fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
      rw [Finset.lt_inf'_iff]
      exact fun j _ => half_pos (hch j).1
  set r : ℝ := r₁ / (d + 1) with hrdef
  have hr : 0 < r := div_pos hr₁ (by positivity)
  have hdr : (d : ℝ) * r < r₁ := by
    rw [hrdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hrr₁ : r ≤ r₁ := by
    rw [hrdef, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  set Lt : ℝ := (L₀ : ℝ) + M * r ^ (γ : ℝ) with hLt
  have hLt0 : (L₀ : ℝ) ≤ Lt := le_add_of_nonneg_right (mul_nonneg M.2 (Real.rpow_nonneg hr.le _))
  refine ⟨Lt, M, r, r, (L₀.2).trans hLt0, M.2, hr, hr, fun z hz => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hz)
  obtain ⟨-, hQ, -, hmaps, hgC, -, hgL, hgM, hset⟩ := hch j
  -- `B_{r₁}(z) ⊆ B_{ρ_j}(x_j)`
  have hsub : ∀ y : Vec d, euclideanNorm (y - z) < r₁ → y ∈ ball (x j) (ρ j) := fun y hy => by
    show euclideanNorm (y - x j) < ρ j
    have h1 : euclideanNorm (z - x j) < ρ j / 2 := hj
    have h2 := euclideanNorm_add_le (y - z) (z - x j)
    rw [sub_add_sub_cancel] at h2
    linarith [hr₁le j]
  set p : {k : Fin d // k ≠ i j} → ℝ := coordsExcept (i j) (Q j *ᵥ z) with hp
  have hcadd : ∀ y : Vec d,
      coordsExcept (i j) (Q j *ᵥ (y + z)) = coordsExcept (i j) (Q j *ᵥ y) + p :=
    fun y => by rw [Matrix.mulVec_add]; rfl
  -- the horizontal ball of radius `r` around `p` lies in `W_j`
  have hball : ∀ a ∈ Metric.ball (0 : {k : Fin d // k ≠ i j} → ℝ) r, a + p ∈ W j := by
    intro a ha
    set y : Vec d := (Q j)ᵀ *ᵥ embed (i j) a 0 with hy
    have hQy : Q j *ᵥ y = embed (i j) a 0 := mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _
    have hya : coordsExcept (i j) (Q j *ᵥ y) = a := by
      rw [hQy]
      funext k
      exact embed_apply_of_ne (i j) a 0 k.2
    have hyn : euclideanNorm y < r₁ := by
      rw [← euclideanNorm_mulVec hQ, hQy]
      refine (euclideanNorm_le_card_mul_of_abs_le (norm_nonneg a)
        fun k => (abs_embed_le (i j) a 0 k).trans (by rw [abs_zero, max_eq_left (norm_nonneg a)])).trans_lt ?_
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 ha).le (Nat.cast_nonneg d)).trans_lt
        hdr
    have h : coordsExcept (i j) (Q j *ᵥ (y + z)) ∈ W j :=
      hmaps (hsub (y + z) (by rwa [add_sub_cancel_right]))
    rw [hcadd, hya] at h
    exact h
  have hp0 : p ∈ W j := by simpa using hball 0 (Metric.mem_ball_self hr)
  -- the chart of `U - z` at `0`
  set ψ : ({k : Fin d // k ≠ i j} → ℝ) → ℝ := fun a => g j (a + p) - (Q j *ᵥ z) (i j) with hψ
  have hfd : ∀ a, fderiv ℝ ψ a = fderiv ℝ (g j) (a + p) := fun a => by
    rw [hψ, fderiv_sub_const, fderiv_comp_add_right]
  have hz0 : coordsExcept (i j) (Q j *ᵥ (0 : Vec d)) = 0 := by rw [Matrix.mulVec_zero]; rfl
  have hC1 : C1HolderChartAt ((· + z) ⁻¹' U) γ L₀ M r := by
    refine ⟨Q j, i j, ψ, ⟨hr, hQ, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro y hy
      show coordsExcept (i j) (Q j *ᵥ y) ∈ Metric.ball (coordsExcept (i j) (Q j *ᵥ 0)) r
      rw [hz0, mem_ball_zero_iff]
      refine (norm_coordsExcept_le (i j) _).trans_lt ?_
      rw [euclideanNorm_mulVec hQ]
      have h : euclideanNorm (y - 0) < r := hy
      rwa [sub_zero] at h
    · rw [hz0]
      exact isCkAlphaOn_one_comp_add_sub _ hgC fun a ha => hball a ha
    · rw [hz0]
      intro a ha b hb
      rw [hfd, hfd]
      have h := hgM.dist_le (hball a ha) (hball b hb)
      rwa [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub] at h
    · ext y
      constructor
      · rintro ⟨hyU, hyb⟩
        have hyb' : euclideanNorm (y + z - z) < r₁ := by
          rw [add_sub_cancel_right]
          have h : euclideanNorm (y - 0) < r := hyb
          rw [sub_zero] at h
          linarith
        have h := (Set.ext_iff.1 hset (y + z)).1 ⟨hyU, hsub _ hyb'⟩
        refine ⟨hyb, ?_⟩
        have h2 := h.2
        rw [hcadd, Matrix.mulVec_add, Pi.add_apply] at h2
        show g j (coordsExcept (i j) (Q j *ᵥ y) + p) - (Q j *ᵥ z) (i j) < (Q j *ᵥ y) (i j)
        linarith
      · rintro ⟨hyb, hlt⟩
        have hyb' : euclideanNorm (y + z - z) < r₁ := by
          rw [add_sub_cancel_right]
          have h : euclideanNorm (y - 0) < r := hyb
          rw [sub_zero] at h
          linarith
        have hlt' : g j (coordsExcept (i j) (Q j *ᵥ (y + z))) < (Q j *ᵥ (y + z)) (i j) := by
          rw [hcadd, Matrix.mulVec_add, Pi.add_apply]
          have h : g j (coordsExcept (i j) (Q j *ᵥ y) + p) - (Q j *ᵥ z) (i j) <
              (Q j *ᵥ y) (i j) := hlt
          linarith
        exact ⟨((Set.ext_iff.1 hset (y + z)).2 ⟨hsub _ hyb', hlt'⟩).1, hyb⟩
    · rw [hfd, zero_add]
      exact hgL p hp0
  exact ⟨hC1.mono_L hLt0, hC1.lipschitzChartAt M.2⟩

/-- The chart numbers at the boundary point `0` of a `C^{1,γ}` domain, by restricting
a single chart to the same radius in the domain and its horizontal coordinates. -/
theorem exists_boundaryChartDataAt_zero {U : Set (Vec d)} {γ : ℝ≥0}
    (hU : IsCkAlphaDomain 1 γ U) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ L H r δ : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ 0 < r ∧ 0 < δ ∧ BoundaryChartDataAt U γ L H r δ := by
  obtain ⟨H, ρ, ε, Q, i, ψ, hH, hρ, hQ, hmaps, hψ, hHolder, hset⟩ :=
    exists_c1HolderChartBall hU h0
  have hz : coordsExcept i (Q *ᵥ (0 : Vec d)) = 0 := by
    rw [Matrix.mulVec_zero]
    rfl
  rw [hz] at hmaps hψ hHolder
  have h0ρ : (0 : Vec d) ∈ ball 0 ρ := by
    show euclideanNorm ((0 : Vec d) - 0) < ρ
    simpa [euclideanNorm, euclideanSq, dot] using hρ
  have hε : 0 < ε := dist_nonneg.trans_lt (Metric.mem_ball.mp (hmaps h0ρ))
  let r := min ρ ε
  have hr : 0 < r := lt_min hρ hε
  have hcut : Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) r ⊆ Metric.ball 0 ε :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hcutU : ball (0 : Vec d) r ⊆ ball 0 ρ := fun y hy => by
    change euclideanNorm (y - 0) < ρ
    have hy' : euclideanNorm (y - 0) < r := hy
    exact hy'.trans_le (min_le_left _ _)
  let L := ‖fderiv ℝ ψ 0‖
  have hchart : C1HolderChartAt U γ L H r := by
    refine ⟨Q, i, ψ, ⟨hr, hQ, ?_, ?_, ?_, ?_⟩, le_rfl⟩
    · rw [hz]
      intro y hy
      apply mem_ball_zero_iff.2
      refine (BoundaryChartNormal.norm_coordsExcept_le i _).trans_lt ?_
      rw [LipschitzChart.euclideanNorm_mulVec_of_mem_orthogonalGroup hQ]
      have h : euclideanNorm (y - 0) < r := hy
      rwa [sub_zero] at h
    · rw [hz]
      exact ⟨hψ.1.mono hcut, hψ.2.imp fun _ hC x hx y hy => hC x (hcut hx) y (hcut hy)⟩
    · rw [hz]
      exact fun x hx y hy => hHolder x (hcut hx) y (hcut hy)
    · ext y
      exact ⟨fun h => ⟨h.2, ((Set.ext_iff.1 hset y).1 ⟨h.1, hcutU h.2⟩).2⟩,
        fun h => ⟨((Set.ext_iff.1 hset y).2 ⟨hcutU h.1, h.2⟩).1, h.1⟩⟩
  have hL : L ≤ L + H * r ^ (γ : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg hH (Real.rpow_nonneg hr.le _))
  exact ⟨_, H, r, r, (norm_nonneg _).trans hL, hH, hr, hr,
    hchart.mono_L hL, hchart.lipschitzChartAt hH⟩

end QSH
