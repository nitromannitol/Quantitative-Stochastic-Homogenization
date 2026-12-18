import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329to332Statements
import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68b
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QuantitativeStochasticHomogenization.AppB.TheoremB10

/-!
# Lemma 3.32: the boundary `C^{0,1}`-type iteration (pp. 112–114)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.5. The proof of Lemma 3.32 follows the proof of Lemma 3.4: the approximations `w_r` of
(3.137)-(3.138) give the decay (3.140); (3.119) of Lemma 3.29 applied to `w_r` gives (3.141); with
`E₁(r) = r⁻¹ inf_{p ∈ L_g} ‖u - p‖_{L̲²(B_r ∩ U)}` and `E₀(r) = r⁻¹ ‖u - g(0)‖_{L̲²(B_r ∩ U)}`
this is the recursion `E₁(θr) ≤ ½ E₁(r) + C (r^γ + (ε/r)^α) E₀(r) + …`; the sums over the radii
`θ^j r₀`, the slopes `∇p_j` of the minimizing affine functions and the reabsorption of
`M = max E₀` give (3.139).

The geometric facts about `B_r ∩ U` used along the way (implicit in the print) come from the
Lipschitz chart of the `C^{1,γ}` domain `U` at `0` (`exists_chart_at_zero`):
* an interior ball `B_{r/(2(L+2))}((r/2)ν) ⊆ B_r ∩ U` (so `|B_r ∩ U| ≥ c |B_r|` and the volume
  ratios of the sets `B_r ∩ U` at comparable radii are bounded, and an affine function `c + q·x` has
  `‖c + q·x‖_{L̲²(B_r ∩ U)} ≥ c |q| r`);
* a path from `0` to `x ∈ B_r ∩ U` of length `≤ C|x|` in `B_{C|x|} ∩ Ū`, so
  `|g(x) - g(0)| ≤ C |x| ‖∇g‖_{L^∞(B_R ∩ U)}`.

Here everything is proved for radii `R ≤ R₀` with `C` depending on `R₀` (`lemma_3_32_le`): the
reabsorption needs `r₀` below a scale of `U`, and the passage from `r₀` to `R` uses the volume ratio
`|B_R ∩ U| / |B_{r₀} ∩ U|`. Radii `R > R₀` (the filled gap for the last printed step) are treated
in `Lemma332Large`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Matrix Topology

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Lemma332

section Chart

theorem norm_coordsExcept_le (i : Fin d) (v : Vec d) : ‖coordsExcept i v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_euclideanNorm v j.1

theorem eq_zero_of_euclideanNorm_eq_zero {x : Vec d} (hx : euclideanNorm x = 0) : x = 0 := by
  funext j
  have h := abs_apply_le_euclideanNorm x j
  rw [hx] at h
  exact abs_nonpos_iff.1 h

theorem euclideanNorm_add_smul_le (a ν : Vec d) (hν : euclideanNorm ν = 1) {s : ℝ} (hs : 0 ≤ s) :
    euclideanNorm (a + s • ν) ≤ euclideanNorm a + s := by
  have h := euclideanNorm_add_le a (s • ν)
  rw [euclideanNorm_smul_abs, hν, mul_one, abs_of_nonneg hs] at h
  exact h

/-- **The Lipschitz chart of `U` at the boundary point `0`, with its numbers.** For a chart
`(N, Q, i, ψ)` of `U` at `0` with `ψ` `L`-Lipschitz on a set `W ⊇ (QN)'` and `B_ε ⊆ N`, the
conclusion of `exists_chart_at_zero` holds with `δ = ε` and this `L`. -/
theorem exists_chart_at_zero_of_chart {U : Set (Vec d)} (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) {N : Set (Vec d)} {Q : Mat d} {i : Fin d}
    {ψ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} {L : ℝ≥0} {ε : ℝ}
    (hNo : IsOpen N) (hε : 0 < ε) (hN : ∀ w : Vec d, euclideanNorm w < ε → w ∈ N)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hNW : MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W) (hL : LipschitzOnWith L ψ W)
    (hUN : U ∩ N = {y ∈ N | ψ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}) :
    ∃ ν : Vec d, euclideanNorm ν = 1 ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ ε → ball ((ρ / 2) • ν) (ρ / (2 * ((L : ℝ) + 2))) ⊆ ball 0 ρ ∩ U) ∧
      (∀ x ∈ U, (2 * (L : ℝ) + 2) * euclideanNorm x < ε →
        (∀ s : ℝ, 0 < s → s ≤ (2 * (L : ℝ) + 1) * euclideanNorm x → s • ν ∈ U) ∧
        (∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ((2 * (L : ℝ) + 1) * euclideanNorm x) • ν + μ • x ∈ U) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (2 * (L : ℝ) + 1) * euclideanNorm x → x + s • ν ∈ U)) := by
  have h0U : (0 : Vec d) ∉ U := fun h => by
    have h0' := h0
    rw [hUo.frontier_eq] at h0'
    exact h0'.2 h
  have h0N : (0 : Vec d) ∈ N := hN 0 (by simpa [euclideanNorm, euclideanSq, dot] using hε)
  have hgraph := frontier_inter_eq_graph_of_continuousOn hUo hNo hQ hL.continuousOn hNW hUN
  have hQ0 : Q *ᵥ (0 : Vec d) = 0 := Matrix.mulVec_zero Q
  have e0 : coordsExcept i (0 : Vec d) = 0 := by
    ext j
    rfl
  have hψ0 : ψ 0 = 0 := by
    have h : (0 : Vec d) ∈ frontier U ∩ N := ⟨h0, h0N⟩
    rw [hgraph] at h
    have h2 := h.2
    rw [hQ0, e0] at h2
    simpa using h2.symm
  have h0W : (0 : {j : Fin d // j ≠ i} → ℝ) ∈ W := by
    have h : coordsExcept i (Q *ᵥ (0 : Vec d)) ∈ W := hNW h0N
    rwa [hQ0, e0] at h
  have hlip : ∀ w : Vec d, euclideanNorm w < ε →
      |ψ (coordsExcept i (Q *ᵥ w))| ≤ L * euclideanNorm w := fun w hw => by
    have hwW : coordsExcept i (Q *ᵥ w) ∈ W := hNW (hN w hw)
    have h1 := hL.dist_le_mul _ hwW _ h0W
    rw [Real.dist_eq, dist_zero_right, hψ0, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    refine (norm_coordsExcept_le i _).trans ?_
    rw [LipschitzChart.euclideanNorm_mulVec_of_mem_orthogonalGroup hQ]
  set ν : Vec d := Qᵀ *ᵥ Pi.single i 1 with hνdef
  have hQν : Q *ᵥ ν = Pi.single i 1 := mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _
  have hν : euclideanNorm ν = 1 := by
    rw [← LipschitzChart.euclideanNorm_mulVec_of_mem_orthogonalGroup hQ, hQν]
    exact euclideanNorm_unitVector_eq_one_of_coord i
  have hmem : ∀ (a : Vec d) (s : ℝ), euclideanNorm (a + s • ν) < ε →
      ψ (coordsExcept i (Q *ᵥ a)) < (Q *ᵥ a) i + s → a + s • ν ∈ U := by
    intro a s hw hlt
    have hw' : a + s • ν ∈ U ∩ N := by
      rw [hUN]
      refine ⟨hN _ hw, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hQν, coordsExcept_add_smul_single]
      simpa using hlt
    exact hw'.1
  have hL0 : (0 : ℝ) ≤ L := L.2
  refine ⟨ν, hν, ?_, ?_⟩
  · intro ρ hρ hρε
    have hz : (Q *ᵥ (0 : Vec d)) i = ψ (coordsExcept i (Q *ᵥ 0)) := by
      rw [hQ0, e0, hψ0]
      rfl
    have hsub : ball (0 : Vec d) ρ ⊆ N := fun w hw => hN w (by
      have h : euclideanNorm (w - 0) < ρ := hw
      rw [sub_zero] at h
      linarith)
    have h := (LipschitzChart.ball_subset_of_chart hQ hL hNW hUN hz hρ hsub).1
    rw [← hνdef] at h
    simpa using h
  · intro x hxU hxδ
    have hxpos : 0 < euclideanNorm x := by
      rcases (Real.sqrt_nonneg _ : 0 ≤ euclideanNorm x).eq_or_lt with h | h
      · exfalso
        apply h0U
        rw [← eq_zero_of_euclideanNorm_eq_zero h.symm]
        exact hxU
      · exact h
    set t := (2 * (L : ℝ) + 1) * euclideanNorm x with ht
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have hxε : euclideanNorm x < ε := by nlinarith
    have htε : euclideanNorm x + t < ε := by nlinarith
    have hxin : ψ (coordsExcept i (Q *ᵥ x)) < (Q *ᵥ x) i := by
      have h : x ∈ U ∩ N := ⟨hxU, hN x hxε⟩
      rw [hUN] at h
      exact h.2
    have hxl := hlip x hxε
    rw [abs_le] at hxl
    refine ⟨fun s hs hst => ?_, fun μ hμ0 hμ1 => ?_, fun s hs hst => ?_⟩
    · have h := hmem 0 s (by
        rw [zero_add, euclideanNorm_smul_abs, hν, mul_one, abs_of_pos hs]
        linarith) (by rw [hQ0, e0, hψ0]; simpa using hs)
      simpa using h
    · have hμx : euclideanNorm (μ • x) = μ * euclideanNorm x := by
        rw [euclideanNorm_smul_abs, abs_of_nonneg hμ0]
      have hnorm : euclideanNorm (μ • x + t • ν) < ε := by
        refine (euclideanNorm_add_smul_le _ ν hν ht0).trans_lt ?_
        rw [hμx]
        nlinarith
      have hl := hlip (μ • x) (by rw [hμx]; nlinarith)
      rw [abs_le, hμx] at hl
      have hQμ : (Q *ᵥ (μ • x)) i = μ * (Q *ᵥ x) i := by
        rw [Matrix.mulVec_smul]
        rfl
      have h := hmem (μ • x) t hnorm (by
        rw [hQμ]
        have h1 : μ * (-(L * euclideanNorm x)) ≤ μ * (Q *ᵥ x) i :=
          mul_le_mul_of_nonneg_left (by linarith) hμ0
        nlinarith)
      rwa [add_comm] at h
    · exact hmem x s ((euclideanNorm_add_smul_le x ν hν hs).trans_lt (by linarith))
        (by linarith)

/-- **The Lipschitz chart of `U` at the boundary point `0`.** There are `δ > 0`, `L ≥ 0` and a unit
vector `ν` (the inner direction of the chart) such that
* `B_{ρ/(2(L+2))}((ρ/2)ν) ⊆ B_ρ ∩ U` for `0 < ρ ≤ δ`;
* for `x ∈ U` with `(2L+2)|x| < δ` and `t = (2L+1)|x|`, the three segments `[0, tν]` (but `0`),
  `[tν, tν + x]` and `[x, x + tν]` lie in `U`. -/
theorem exists_chart_at_zero {U : Set (Vec d)} {γ : ℝ≥0} (hU : IsCkAlphaDomain 1 γ U)
    (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ δ L : ℝ, ∃ ν : Vec d, 0 < δ ∧ 0 ≤ L ∧ euclideanNorm ν = 1 ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U) ∧
      (∀ x ∈ U, (2 * L + 2) * euclideanNorm x < δ →
        (∀ s : ℝ, 0 < s → s ≤ (2 * L + 1) * euclideanNorm x → s • ν ∈ U) ∧
        (∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ((2 * L + 1) * euclideanNorm x) • ν + μ • x ∈ U) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (2 * L + 1) * euclideanNorm x → x + s • ν ∈ U)) := by
  obtain ⟨N, hNo, h0N, Q, hQ, i, ψ, W, hWo, hNW, hψ, hUN⟩ :=
    (isLipschitzDomain_of_isCkAlphaDomain_one hU).2.2 0 h0
  obtain ⟨L, hL⟩ := isCkAlphaOn_zero_one_iff.1 hψ
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hNo 0 h0N
  have hN : ∀ w : Vec d, euclideanNorm w < ε → w ∈ N := fun w hw => by
    refine hεN ?_
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_le_euclideanNorm w).trans_lt hw
  obtain ⟨ν, hν, h1, h2⟩ := exists_chart_at_zero_of_chart hU.1 h0 hNo hε hN hQ hNW hL hUN
  exact ⟨ε, L, ν, hε, L.2, hν, h1, h2⟩

end Chart

section Gradient

theorem continuous_euclideanNorm_gradient {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous fun x => euclideanNorm (gradient g x) :=
  (Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)).comp
    (continuous_gradient_of_contDiff hg)

theorem euclideanNorm_gradient_le_of_mem_closure {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    {V : Set (Vec d)} {S : ℝ} (hS : ∀ y ∈ V, euclideanNorm (gradient g y) ≤ S) {y : Vec d}
    (hy : y ∈ closure V) : euclideanNorm (gradient g y) ≤ S :=
  closure_minimal (s := V) (t := {y | euclideanNorm (gradient g y) ≤ S}) hS
    (isClosed_le (continuous_euclideanNorm_gradient hg) continuous_const) hy

theorem msub {μ : Measure (Vec d)} {f₁ f₂ : Vec d → ℝ} (h₁ : MemLp f₁ 2 μ) (h₂ : MemLp f₂ 2 μ) :
    MemLp (fun x => f₁ x - f₂ x) 2 μ :=
  h₁.sub h₂

theorem holderSeminorm_mono {β : ℝ} {V W : Set (Vec d)} (h : V ⊆ W) (f : Vec d → Vec d) :
    holderSeminorm β V f ≤ holderSeminorm β W f := by
  unfold holderSeminorm
  exact iSup₂_mono' fun x hx => ⟨x, h hx, iSup₂_mono' fun y hy => ⟨y, h hy, le_rfl⟩⟩

/-- **`|g(x) - g(0)| ≤ (4L+3) |x| sup |∇g|`** along the three segments of the chart. -/
theorem abs_sub_zero_le {U : Set (Vec d)} {δ L : ℝ} {ν : Vec d} (hν : euclideanNorm ν = 1)
    (hL : 0 ≤ L)
    (hpath : ∀ x ∈ U, (2 * L + 2) * euclideanNorm x < δ →
        (∀ s : ℝ, 0 < s → s ≤ (2 * L + 1) * euclideanNorm x → s • ν ∈ U) ∧
        (∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ((2 * L + 1) * euclideanNorm x) • ν + μ • x ∈ U) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (2 * L + 1) * euclideanNorm x → x + s • ν ∈ U))
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {R S : ℝ}
    (hS : ∀ y ∈ closure (ball 0 R ∩ U), euclideanNorm (gradient g y) ≤ S)
    (h0 : (0 : Vec d) ∈ closure (ball 0 R ∩ U))
    {x : Vec d} (hxU : x ∈ U) (hxδ : (2 * L + 2) * euclideanNorm x < δ)
    (hxR : (2 * L + 2) * euclideanNorm x < R) :
    |g x - g 0| ≤ (4 * L + 3) * euclideanNorm x * S := by
  obtain ⟨ha, hb, hc⟩ := hpath x hxU hxδ
  set t := (2 * L + 1) * euclideanNorm x with ht
  have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := by positivity
  have hdiff : ∀ y, DifferentiableAt ℝ g y := fun y => (hg.differentiable (by norm_num)) y
  have hin : ∀ y ∈ U, euclideanNorm y < R → euclideanNorm (gradient g y) ≤ S := fun y hy hyR =>
    hS y (subset_closure ⟨by simpa [ball] using hyR, hy⟩)
  -- `[0, tν]`
  have h1 : |g (t • ν) - g 0| ≤ t * S := by
    have h := abs_sub_le_of_euclideanNorm_gradient_le (F := g) (x := 0) (y := t • ν) (M := S)
      (fun _ _ => hdiff _) (fun τ hτ => by
        have e : (0 : Vec d) + τ • (t • ν - 0) = (τ * t) • ν := by
          rw [zero_add, sub_zero, smul_smul]
        rw [e]
        rcases hτ.1.eq_or_lt with h | h
        · rw [← h, zero_mul, zero_smul]
          exact hS 0 h0
        · rcases ht0.eq_or_lt with h' | h'
          · rw [← h', mul_zero, zero_smul]
            exact hS 0 h0
          · refine hin _ (ha _ (mul_pos h h') (by nlinarith [hτ.2])) ?_
            rw [euclideanNorm_smul_abs, hν, mul_one, abs_of_pos (mul_pos h h')]
            nlinarith [hτ.2])
    rwa [sub_zero, euclideanNorm_smul_abs, hν, mul_one, abs_of_nonneg ht0] at h
  -- `[tν, tν + x]`
  have h2 : |g (t • ν + x) - g (t • ν)| ≤ euclideanNorm x * S := by
    have h := abs_sub_le_of_euclideanNorm_gradient_le (F := g) (x := t • ν) (y := t • ν + x)
      (M := S) (fun _ _ => hdiff _) (fun τ hτ => by
        rw [add_sub_cancel_left]
        refine hin _ (hb τ hτ.1 hτ.2) ?_
        refine (euclideanNorm_add_le _ _).trans_lt ?_
        rw [euclideanNorm_smul_abs, euclideanNorm_smul_abs, hν, mul_one, abs_of_nonneg ht0,
          abs_of_nonneg hτ.1]
        nlinarith [hτ.2])
    rwa [add_sub_cancel_left] at h
  -- `[x, x + tν]`
  have h3 : |g (x + t • ν) - g x| ≤ t * S := by
    have h := abs_sub_le_of_euclideanNorm_gradient_le (F := g) (x := x) (y := x + t • ν)
      (M := S) (fun _ _ => hdiff _) (fun τ hτ => by
        have e : x + τ • (x + t • ν - x) = x + (τ * t) • ν := by
          rw [add_sub_cancel_left, smul_smul]
        rw [e]
        refine hin _ (hc _ (by nlinarith [hτ.1]) (by nlinarith [hτ.2])) ?_
        refine (euclideanNorm_add_smul_le x ν hν (by nlinarith [hτ.1])).trans_lt ?_
        nlinarith [hτ.2])
    rwa [add_sub_cancel_left, euclideanNorm_smul_abs, hν, mul_one, abs_of_nonneg ht0] at h
  rw [add_comm (t • ν) x] at h2
  have e : g x - g 0 = (g (t • ν) - g 0) + (g (x + t • ν) - g (t • ν)) - (g (x + t • ν) - g x) := by
    ring
  rw [e]
  have e2 : (4 * L + 3) * euclideanNorm x * S = t * S + euclideanNorm x * S + t * S := by
    rw [ht]
    ring
  rw [e2]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Gradient

section Rms

theorem scalarRms_le_of_forall_abs_le {V : Set (Vec d)} (hV : volume V ≠ ⊤) {f : Vec d → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ x ∈ V, |f x| ≤ M) : scalarRms volume V f ≤ M := by
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul]
  have h1 : ∫ x in V, f x ^ 2 ≤ M ^ 2 * volume.real V := by
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := V)
      (f := fun x => f x ^ 2) hV.lt_top (fun x hx => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2)
    rw [Real.norm_eq_abs] at h2
    exact (le_abs_self _).trans h2
  have h2 : (volume.real V)⁻¹ * ∫ x in V, f x ^ 2 ≤ M ^ 2 := by
    rcases (measureReal_nonneg : 0 ≤ volume.real V).eq_or_lt with h0 | hpos
    · rw [← h0, inv_zero, zero_mul]
      positivity
    · rw [inv_mul_le_iff₀ hpos]
      linarith [mul_comm (M ^ 2) (volume.real V)]
  calc Real.sqrt _ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt h2
    _ = M := Real.sqrt_sq hM

end Rms

section Volume

variable {U : Set (Vec d)} {δ L : ℝ} {ν : Vec d}

theorem measurableSet_ball_inter (hUo : IsOpen U) (ρ : ℝ) :
    MeasurableSet (ball (0 : Vec d) ρ ∩ U) :=
  (measurableSet_ball 0 ρ).inter hUo.measurableSet

theorem volume_ball_inter_ne_top (ρ : ℝ) : volume (ball (0 : Vec d) ρ ∩ U) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_ball_ne_top' 0 ρ) (measure_mono inter_subset_left)

theorem memLp_const_inter (t c : ℝ) :
    MemLp (fun _ : Vec d => c) 2 (volume.restrict (ball (0 : Vec d) t ∩ U)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) t ∩ U)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_ball_inter_ne_top t).lt_top⟩
  exact memLp_const c

theorem volume_ball_inter_ne_zero (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {ρ : ℝ} (hρ : 0 < ρ) (hρδ : ρ ≤ δ) : volume (ball (0 : Vec d) ρ ∩ U) ≠ 0 := by
  have hs : 0 < ρ / (2 * (L + 2)) := by positivity
  have hpos := (isOpen_ball ((ρ / 2) • ν) (ρ / (2 * (L + 2)))).measure_pos volume
    ⟨_, mem_ball_self _ hs⟩
  exact (hpos.trans_le (measure_mono (hcork ρ hρ hρδ))).ne'

/-- `|B_t ∩ U| ≤ (t/s)^d (2(L+2))^d |B_r ∩ U|` for `s ≤ r ≤ t`, `s ≤ δ`. -/
theorem volume_real_ratio (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {s r t : ℝ} (hs : 0 < s) (hsδ : s ≤ δ) (hsr : s ≤ r) (hrt : r ≤ t) :
    volume.real (ball (0 : Vec d) t ∩ U) ≤
      ((t / s) ^ d * (2 * (L + 2)) ^ d) * volume.real (ball (0 : Vec d) r ∩ U) := by
  have ht : 0 < t := by linarith
  have hσ : 0 < s / (2 * (L + 2)) := by positivity
  have h1 : volume.real (ball (0 : Vec d) t ∩ U) ≤ volume.real (ball (0 : Vec d) t) :=
    measureReal_mono inter_subset_left (volume_ball_ne_top' 0 t)
  have h2 : volume.real (ball ((s / 2) • ν) (s / (2 * (L + 2)))) ≤
      volume.real (ball (0 : Vec d) r ∩ U) :=
    measureReal_mono ((hcork s hs hsδ).trans
      (inter_subset_inter_left _ (ball_zero_subset_ball_zero hsr))) (volume_ball_inter_ne_top r)
  rw [volume_real_ball_eq_unit _ ht] at h1
  rw [volume_real_ball_eq_unit _ hσ] at h2
  set ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal
  have hω : 0 ≤ ω := ENNReal.toReal_nonneg
  have e : t ^ d * ω = ((t / s) ^ d * (2 * (L + 2)) ^ d) * ((s / (2 * (L + 2))) ^ d * ω) := by
    rw [div_pow, div_pow]
    field_simp
  calc volume.real (ball (0 : Vec d) t ∩ U) ≤ t ^ d * ω := h1
    _ = _ := e
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `‖f‖_{L̲²(B_r ∩ U)} ≤ ((t/s)^d (2(L+2))^d)^{1/2} ‖f‖_{L̲²(B_t ∩ U)}` for `s ≤ r ≤ t`,
`s ≤ δ`. -/
theorem scalarRms_ratio_le (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {s r t : ℝ} (hs : 0 < s) (hsδ : s ≤ δ) (hsr : s ≤ r) (hrt : r ≤ t) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) t ∩ U))) :
    scalarRms volume (ball (0 : Vec d) r ∩ U) f ≤
      Real.sqrt ((t / s) ^ d * (2 * (L + 2)) ^ d) * scalarRms volume (ball (0 : Vec d) t ∩ U) f :=
  scalarRms_le_sqrt_mul_of_subset (inter_subset_inter_left _ (ball_zero_subset_ball_zero hrt))
    (fun h => volume_ball_inter_ne_zero hL hcork hs hsδ
      (measure_mono_null (inter_subset_inter_left _ (ball_zero_subset_ball_zero hsr)) h))
    (volume_ball_inter_ne_top t) (volume_real_ratio hL hcork hs hsδ hsr hrt)
    (mul_nonneg (pow_nonneg (div_nonneg (hs.le.trans (hsr.trans hrt)) hs.le) _)
      (pow_nonneg (by linarith) _))
    hf.integrable_sq

theorem dot_add_right' (q u v : Vec d) : dot q (u + v) = dot q u + dot q v := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub_right'' (q u v : Vec d) : dot q (u - v) = dot q u - dot q v := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_smul_right'' (q v : Vec d) (a : ℝ) : dot q (a • v) = a * dot q v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The slope of an affine function from its size on `B_ρ ∩ U`**: with `κ = (8(L+2))⁻¹`,
`κ (κ^d)^{1/2} ρ |q| ≤ ‖c + q·x‖_{L̲²(B_ρ ∩ U)}`. On one of two balls of radius `s/4` in the
interior ball `B_s((ρ/2)ν)`, `s = ρ/(2(L+2))`, the affine function has modulus at least
`|q| s/4`. -/
theorem slope_le_scalarRms (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {ρ : ℝ} (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (q : Vec d) (c : ℝ) :
    1 / (8 * (L + 2)) * Real.sqrt ((1 / (8 * (L + 2))) ^ d) * ρ * euclideanNorm q ≤
      scalarRms volume (ball (0 : Vec d) ρ ∩ U) (fun x => c + dot q x) := by
  set nq := euclideanNorm q with hnq
  rcases (Real.sqrt_nonneg _ : 0 ≤ nq).eq_or_lt with hq | hq
  · have hq0 : nq = 0 := hq.symm
    rw [hq0, mul_zero]
    exact scalarRms_nonneg _ _
  set s := ρ / (2 * (L + 2)) with hs
  have hs0 : 0 < s := by positivity
  set z : Vec d := (ρ / 2) • ν
  set c' := c + dot q z
  set σ : ℝ := if 0 ≤ c' then 1 else -1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hσc : 0 ≤ σ * c' := by
    rw [hσ]
    split_ifs with h
    · linarith
    · linarith
  set z' : Vec d := z + (σ * (s / (2 * nq))) • q
  have hqq : dot q q = nq ^ 2 := by
    have h0 : 0 ≤ euclideanSq q := by
      simp only [euclideanSq, dot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [hnq, euclideanNorm, Real.sq_sqrt h0]
    rfl
  have hzz : euclideanNorm (z' - z) = s / 2 := by
    rw [show z' - z = (σ * (s / (2 * nq))) • q by simp [z'], euclideanNorm_smul_abs, ← hnq, abs_mul,
      hσ1, one_mul, abs_of_pos (div_pos hs0 (mul_pos two_pos (show 0 < nq from hq)))]
    have hnq0 : nq ≠ 0 := (show 0 < nq from hq).ne'
    field_simp
  have hB : ball z' (s / 4) ⊆ ball (0 : Vec d) ρ ∩ U := by
    refine Subset.trans ?_ (hcork ρ hρ hρδ)
    refine ball_subset_ball_of_norm ?_
    rw [hzz]
    linarith
  have hval : ∀ y ∈ ball z' (s / 4), (nq * s / 4) ^ 2 ≤ (c + dot q y) ^ 2 := by
    intro y hy
    have hy' : euclideanNorm (y - z') < s / 4 := hy
    have hcs := abs_dot_le_euclideanNorm_mul_euclideanNorm q (y - z')
    rw [← hnq] at hcs
    have e : c + dot q y = c' + dot q (y - z') + σ * (s / 2 * nq) := by
      have e1 : dot q y = dot q (y - z') + dot q z' := by rw [dot_sub_right'']; ring
      have e2 : dot q z' = dot q z + σ * (s / (2 * nq)) * nq ^ 2 := by
        simp only [z']
        simp only [dot_add_right', dot_smul_right'', hqq]
      rw [e1, e2]
      field_simp
      ring
    have h1 : |dot q (y - z')| ≤ nq * (s / 4) :=
      hcs.trans (mul_le_mul_of_nonneg_left hy'.le hq.le)
    have h2 : nq * s / 4 ≤ |c + dot q y| := by
      rw [e]
      rw [abs_le] at h1
      have h3 : σ * (c' + dot q (y - z') + σ * (s / 2 * nq)) ≤
          |c' + dot q (y - z') + σ * (s / 2 * nq)| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hσ1, one_mul]
      have h4 : σ * (c' + dot q (y - z') + σ * (s / 2 * nq)) =
          σ * c' + σ * dot q (y - z') + σ ^ 2 * (s / 2 * nq) := by ring
      have hσsq : σ ^ 2 = 1 := by rw [← sq_abs, hσ1, one_pow]
      have h5 : -(nq * (s / 4)) ≤ σ * dot q (y - z') := by
        have := abs_le.1 (show |σ * dot q (y - z')| ≤ nq * (s / 4) by
          rw [abs_mul, hσ1, one_mul]; exact abs_le.2 h1)
        exact this.1
      rw [h4, hσsq] at h3
      nlinarith
    have h6 : 0 ≤ nq * s / 4 := by positivity
    calc (nq * s / 4) ^ 2 ≤ |c + dot q y| ^ 2 := pow_le_pow_left₀ h6 h2 2
      _ = (c + dot q y) ^ 2 := sq_abs _
  -- the integrals
  have hmem : MemLp (fun x => c + dot q x) 2 (volume.restrict (ball (0 : Vec d) ρ ∩ U)) :=
    (memLp_affine_ball c q ρ).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hint := hmem.integrable_sq
  have hB' : MeasurableSet (ball z' (s / 4)) := measurableSet_ball z' (s / 4)
  have hs4 : 0 < s / 4 := by positivity
  have hI1 : volume.real (ball z' (s / 4)) * (nq * s / 4) ^ 2 ≤
      ∫ x in ball z' (s / 4), (c + dot q x) ^ 2 := by
    have := setIntegral_ge_of_const_le (μ := volume) hB' (volume_ball_ne_top' z' (s / 4)) hval
      (IntegrableOn.mono_set hint hB)
    simpa [smul_eq_mul] using this
  have hI2 : ∫ x in ball z' (s / 4), (c + dot q x) ^ 2 ≤
      ∫ x in ball (0 : Vec d) ρ ∩ U, (c + dot q x) ^ 2 :=
    setIntegral_mono_set hint (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ hB)
  have hV0 : 0 < volume.real (ball (0 : Vec d) ρ ∩ U) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_inter_ne_zero hL hcork hρ hρδ)
      (volume_ball_inter_ne_top ρ)
  have hV1 : volume.real (ball (0 : Vec d) ρ ∩ U) ≤ volume.real (ball (0 : Vec d) ρ) :=
    measureReal_mono inter_subset_left (volume_ball_ne_top' 0 ρ)
  rw [volume_real_ball_eq_unit _ hs4] at hI1
  rw [volume_real_ball_eq_unit _ hρ] at hV1
  set ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal
  have hω : 0 < ω := by
    have h := hV0.trans_le hV1
    by_contra hω
    have : ω = 0 := le_antisymm (not_lt.1 hω) ENNReal.toReal_nonneg
    rw [this, mul_zero] at h
    exact lt_irrefl _ h
  set I := ∫ x in ball (0 : Vec d) ρ ∩ U, (c + dot q x) ^ 2
  have hkey : (1 / (8 * (L + 2)) * Real.sqrt ((1 / (8 * (L + 2))) ^ d) * ρ * nq) ^ 2 ≤
      (volume.real (ball (0 : Vec d) ρ ∩ U))⁻¹ * I := by
    rw [le_inv_mul_iff₀ hV0]
    have e1 : (1 / (8 * (L + 2)) * Real.sqrt ((1 / (8 * (L + 2))) ^ d) * ρ * nq) ^ 2 =
        (1 / (8 * (L + 2))) ^ d * (nq * s / 4) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hs]
      field_simp
      ring
    have e2 : (s / 4) ^ d = (1 / (8 * (L + 2))) ^ d * ρ ^ d := by
      rw [← mul_pow, hs]
      congr 1
      field_simp
      ring
    rw [e2] at hI1
    rw [e1]
    have h3 : volume.real (ball (0 : Vec d) ρ ∩ U) * ((1 / (8 * (L + 2))) ^ d * (nq * s / 4) ^ 2)
        ≤ ρ ^ d * ω * ((1 / (8 * (L + 2))) ^ d * (nq * s / 4) ^ 2) :=
      mul_le_mul_of_nonneg_right hV1 (by positivity)
    nlinarith
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul]
  calc 1 / (8 * (L + 2)) * Real.sqrt ((1 / (8 * (L + 2))) ^ d) * ρ * nq
      = Real.sqrt ((1 / (8 * (L + 2)) * Real.sqrt ((1 / (8 * (L + 2))) ^ d) * ρ * nq) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hkey

end Volume

section Step

variable {U : Set (Vec d)} {δ L : ℝ} {ν : Vec d}

theorem dot_sub_left'' (p q x : Vec d) : dot (p - q) x = dot p x - dot q x := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem bddBelow_range_scalarRms (V : Set (Vec d)) (f : Vec d → Vec d → ℝ) :
    BddBelow (range fun q : Vec d => scalarRms volume V (f q)) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact scalarRms_nonneg _ _⟩

/-- **(3.141) in real numbers**: the conclusion (3.119) of Lemma 3.29 for `w` at the radius `ρ`,
with the Hölder seminorm bounded by `H`, for any slope `q` on the right. -/
theorem flat_of_lemma_3_29 {C θ ρ γ H : ℝ} {g w : Vec d → ℝ}
    (h : ENNReal.ofReal (⨅ q : Vec d,
          scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => w x - (g 0 + dot q x))) ≤
        ENNReal.ofReal (C * θ ^ 2 * ⨅ q : Vec d,
          scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - (g 0 + dot q x))) +
        ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ) *
          (ENNReal.ofReal (scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - g x)) +
            ENNReal.ofReal ρ * holderSeminorm γ (ball 0 ρ ∩ U) (gradient g)))
    (hC : 0 ≤ C) (hθ : 0 < θ) (hρ : 0 ≤ ρ)
    (hH : holderSeminorm γ (ball 0 ρ ∩ U) (gradient g) ≤ ENNReal.ofReal H) (hH0 : 0 ≤ H)
    (q : Vec d) :
    ⨅ q : Vec d, scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => w x - (g 0 + dot q x)) ≤
      C * θ ^ 2 * scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - (g 0 + dot q x)) +
      C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ *
        (scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - g x) + ρ * H) := by
  set I := ⨅ q : Vec d, scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - (g 0 + dot q x))
  have hI0 : 0 ≤ I := Real.iInf_nonneg fun q => scalarRms_nonneg _ _
  have hIq : I ≤ scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - (g 0 + dot q x)) :=
    ciInf_le (bddBelow_range_scalarRms _ fun q x => w x - (g 0 + dot q x)) q
  have ha : 0 ≤ C * θ ^ 2 * I := by positivity
  have hb : 0 ≤ C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ := by
    have := Real.rpow_nonneg hθ.le (-(d : ℝ) / 2)
    have := Real.rpow_nonneg hρ γ
    positivity
  have hc := scalarRms_nonneg (ball (0 : Vec d) ρ ∩ U) (fun x => w x - g x)
  have h2 : ENNReal.ofReal ρ * holderSeminorm γ (ball 0 ρ ∩ U) (gradient g) ≤
      ENNReal.ofReal ρ * ENNReal.ofReal H := by gcongr
  have h3 : ENNReal.ofReal
      (⨅ q : Vec d, scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => w x - (g 0 + dot q x))) ≤
      ENNReal.ofReal (C * θ ^ 2 * I) + ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ) *
        (ENNReal.ofReal (scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - g x)) +
          ENNReal.ofReal ρ * ENNReal.ofReal H) := h.trans (by gcongr)
  rw [← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_add hc (by positivity), ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add ha (by positivity)] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h5 : C * θ ^ 2 * I ≤
      C * θ ^ 2 * scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - (g 0 + dot q x)) :=
    mul_le_mul_of_nonneg_left hIq (by positivity)
  linarith

/-- **One step of the iteration** ((3.140), (3.141) and the triangle inequality): from the
approximation `w` of `u` on `B_ρ ∩ U` and the affine function `g(0) + q·x`, a new slope `q'` with
`‖u - g(0) - q'·x‖_{L̲²(B_{θρ} ∩ U)}` bounded, and the change of slope `|q' - q|` bounded. -/
theorem step (hUo : IsOpen U) (hL : 0 ≤ L) (hν : euclideanNorm ν = 1)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    (hpath : ∀ x ∈ U, (2 * L + 2) * euclideanNorm x < δ →
        (∀ s : ℝ, 0 < s → s ≤ (2 * L + 1) * euclideanNorm x → s • ν ∈ U) ∧
        (∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ((2 * L + 1) * euclideanNorm x) • ν + μ • x ∈ U) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (2 * L + 1) * euclideanNorm x → x + s • ν ∈ U))
    {g u w : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {R S H C θ γ ρ σ : ℝ}
    (hS : ∀ y ∈ closure (ball 0 R ∩ U), euclideanNorm (gradient g y) ≤ S)
    (h0c : (0 : Vec d) ∈ closure (ball 0 R ∩ U))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hρ : 0 < ρ) (hρδ : (2 * L + 2) * ρ ≤ δ)
    (hρR : (2 * L + 2) * ρ < R) (h2ρR : 2 * ρ ≤ R)
    (hu : MemLp u 2 (volume.restrict (ball 0 R ∩ U)))
    (hw : MemLp w 2 (volume.restrict (ball 0 ρ ∩ U)))
    (hflat : ∀ q : Vec d,
      ⨅ q : Vec d, scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => w x - (g 0 + dot q x)) ≤
        C * θ ^ 2 * scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - (g 0 + dot q x)) +
        C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ *
          (scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - g x) + ρ * H))
    (hC : 0 ≤ C) (hσ : 0 < σ) (q : Vec d) :
    ∃ q' : Vec d,
      scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => u x - (g 0 + dot q' x)) ≤
        Real.sqrt ((1 / θ) ^ d * (2 * (L + 2)) ^ d) *
            scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - w x) +
          C * θ ^ 2 * (scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - w x) +
            Real.sqrt (2 ^ d * (2 * (L + 2)) ^ d) *
              scalarRms volume (ball 0 (2 * ρ) ∩ U) (fun x => u x - (g 0 + dot q x))) +
          C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ *
            (scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - w x) +
              Real.sqrt (2 ^ d * (2 * (L + 2)) ^ d) *
                scalarRms volume (ball 0 (2 * ρ) ∩ U) (fun x => u x - g 0) +
              (4 * L + 3) * ρ * S + ρ * H) + σ ∧
      1 / (8 * (L + 2)) * Real.sqrt ((1 / (8 * (L + 2))) ^ d) * (θ * ρ) * euclideanNorm (q' - q) ≤
        scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => u x - (g 0 + dot q' x)) +
          Real.sqrt ((2 / θ) ^ d * (2 * (L + 2)) ^ d) *
            scalarRms volume (ball 0 (2 * ρ) ∩ U) (fun x => u x - (g 0 + dot q x)) := by
  have hρ1 : ρ ≤ (2 * L + 2) * ρ := by nlinarith
  have hρδ' : ρ ≤ δ := hρ1.trans hρδ
  have hθρ : 0 < θ * ρ := mul_pos hθ0 hρ
  have hθρρ : θ * ρ ≤ ρ := by nlinarith
  have hθρδ : θ * ρ ≤ δ := hθρρ.trans hρδ'
  have h2ρ : ρ ≤ 2 * ρ := by linarith
  have hS0 : 0 ≤ S := (Real.sqrt_nonneg _ : 0 ≤ euclideanNorm (gradient g 0)).trans (hS 0 h0c)
  -- integrability
  have huV : ∀ t, t ≤ R → MemLp u 2 (volume.restrict (ball (0 : Vec d) t ∩ U)) := fun t ht =>
    hu.mono_measure (Measure.restrict_mono
      (inter_subset_inter_left _ (ball_zero_subset_ball_zero ht)) le_rfl)
  have haff : ∀ t (c : ℝ) (p : Vec d),
      MemLp (fun x => c + dot p x) 2 (volume.restrict (ball (0 : Vec d) t ∩ U)) := fun t c p =>
    (memLp_affine_ball c p t).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hconst : ∀ t (c : ℝ), MemLp (fun _ => c) 2 (volume.restrict (ball (0 : Vec d) t ∩ U)) :=
    fun t c => memLp_const_inter t c
  have hwθ : MemLp w 2 (volume.restrict (ball (0 : Vec d) (θ * ρ) ∩ U)) :=
    hw.mono_measure (Measure.restrict_mono
      (inter_subset_inter_left _ (ball_zero_subset_ball_zero hθρρ)) le_rfl)
  -- `g - g(0)` on `B_ρ ∩ U`
  have hgbound : ∀ x ∈ ball (0 : Vec d) ρ ∩ U, |g x - g 0| ≤ (4 * L + 3) * ρ * S := by
    intro x hx
    have hx' : euclideanNorm (x - 0) < ρ := hx.1
    rw [sub_zero] at hx'
    have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
    have h1 := abs_sub_zero_le hν hL hpath hg hS h0c hx.2 (by nlinarith) (by nlinarith)
    refine h1.trans ?_
    have : (4 * L + 3) * euclideanNorm x ≤ (4 * L + 3) * ρ :=
      mul_le_mul_of_nonneg_left hx'.le (by linarith)
    exact mul_le_mul_of_nonneg_right this hS0
  have hgm : MemLp (fun x => g x - g 0) 2 (volume.restrict (ball (0 : Vec d) ρ ∩ U)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ ∩ U)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_ball_inter_ne_top ρ).lt_top⟩
    refine MemLp.of_bound ((hg.continuous.sub continuous_const).aestronglyMeasurable)
      ((4 * L + 3) * ρ * S) ?_
    refine (ae_restrict_iff' (measurableSet_ball_inter hUo ρ)).2 (ae_of_all _ fun x hx => ?_)
    rw [Real.norm_eq_abs]
    exact hgbound x hx
  have hgrms : scalarRms volume (ball (0 : Vec d) ρ ∩ U) (fun x => g x - g 0) ≤
      (4 * L + 3) * ρ * S :=
    scalarRms_le_of_forall_abs_le (volume_ball_inter_ne_top ρ) (by positivity) hgbound
  -- the near-minimizing slope
  set Iθ := ⨅ q : Vec d,
    scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => w x - (g 0 + dot q x)) with hIθ
  obtain ⟨q', hq'⟩ := exists_lt_of_ciInf_lt (show Iθ < Iθ + σ by linarith)
  refine ⟨q', ?_, ?_⟩
  · -- `‖u - p'‖_{θρ} ≤ ‖u - w‖_{θρ} + ‖w - p'‖_{θρ}`
    have h1 : scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => u x - (g 0 + dot q' x)) ≤
        scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => u x - w x) +
          scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => w x - (g 0 + dot q' x)) := by
      have e : (fun x => u x - (g 0 + dot q' x)) =
          fun x => (u x - w x) + (w x - (g 0 + dot q' x)) := by funext x; ring
      rw [e]
      exact scalarRms_add_le (msub (huV _ (by linarith)) hwθ) (msub hwθ (haff _ _ _))
    have h2 := scalarRms_ratio_le hL hcork hθρ hθρδ le_rfl hθρρ
      (msub (huV ρ (by linarith)) hw)
    rw [show ρ / (θ * ρ) = 1 / θ by field_simp] at h2
    -- `‖w - p‖_ρ ≤ ‖u - p‖_ρ + ‖u - w‖_ρ`
    have h3 : scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - (g 0 + dot q x)) ≤
        scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - (g 0 + dot q x)) +
          scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - w x) := by
      have e : (fun x => w x - (g 0 + dot q x)) =
          fun x => (u x - (g 0 + dot q x)) - (u x - w x) := by funext x; ring
      rw [e]
      exact scalarRms_sub_le (msub (huV _ (by linarith)) (haff _ _ _))
        (msub (huV _ (by linarith)) hw)
    have h4 := scalarRms_ratio_le hL hcork hρ hρδ' le_rfl h2ρ
      (msub (huV (2 * ρ) h2ρR) (haff (2 * ρ) (g 0) q))
    rw [show 2 * ρ / ρ = 2 by field_simp] at h4
    -- `‖w - g‖_ρ ≤ ‖u - g(0)‖_ρ + ‖u - w‖_ρ + ‖g - g(0)‖_ρ`
    have h5 : scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - g x) ≤
        scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - g 0) +
          scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - w x) +
          scalarRms volume (ball 0 ρ ∩ U) (fun x => g x - g 0) := by
      have e : (fun x => w x - g x) =
          fun x => ((u x - g 0) - (u x - w x)) - (g x - g 0) := by funext x; ring
      rw [e]
      refine (scalarRms_sub_le (msub (msub (huV _ (by linarith)) (hconst _ _))
        (msub (huV _ (by linarith)) hw)) hgm).trans ?_
      have := scalarRms_sub_le (msub (huV ρ (by linarith)) (hconst ρ (g 0)))
        (msub (huV ρ (by linarith)) hw)
      linarith
    have h6 := scalarRms_ratio_le hL hcork hρ hρδ' le_rfl h2ρ
      (msub (huV (2 * ρ) h2ρR) (hconst (2 * ρ) (g 0)))
    rw [show 2 * ρ / ρ = 2 by field_simp] at h6
    have h7 := hflat q
    set e := scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - w x)
    set a₂ := Real.sqrt (2 ^ d * (2 * (L + 2)) ^ d)
    set P := C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ
    have hP : 0 ≤ P := by
      have := Real.rpow_nonneg hθ0.le (-(d : ℝ) / 2)
      positivity
    have h8 : C * θ ^ 2 * scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - (g 0 + dot q x)) ≤
        C * θ ^ 2 * (e + a₂ * scalarRms volume (ball 0 (2 * ρ) ∩ U)
          (fun x => u x - (g 0 + dot q x))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : P * (scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - g x) + ρ * H) ≤
        P * (e + a₂ * scalarRms volume (ball 0 (2 * ρ) ∩ U) (fun x => u x - g 0) +
          (4 * L + 3) * ρ * S + ρ * H) :=
      mul_le_mul_of_nonneg_left (by linarith) hP
    linarith
  · -- the change of slope
    have hsl := slope_le_scalarRms hL hcork hθρ hθρδ (q' - q) 0
    have e : (fun x => (0 : ℝ) + dot (q' - q) x) =
        fun x => (u x - (g 0 + dot q x)) - (u x - (g 0 + dot q' x)) := by
      funext x
      rw [dot_sub_left'']
      ring
    rw [e] at hsl
    have h1 := scalarRms_sub_le (U := ball (0 : Vec d) (θ * ρ) ∩ U)
      (msub (huV _ (by linarith)) (haff _ (g 0) q)) (msub (huV _ (by linarith)) (haff _ (g 0) q'))
    have h2 := scalarRms_ratio_le hL hcork hθρ hθρδ le_rfl (by linarith : θ * ρ ≤ 2 * ρ)
      (msub (huV (2 * ρ) h2ρR) (haff (2 * ρ) (g 0) q))
    rw [show 2 * ρ / (θ * ρ) = 2 / θ by field_simp] at h2
    linarith

/-- **The normalized step** (the recursion for `E₁` of the print): dividing the bound of `step` by
the radius `θρ`, with `r = 2ρ`, `e ≤ k (N + r S)` ((3.140)), `4 C θ a₂ ≤ 1` (the choice of `θ`)
and `ρ^γ ≤ r^γ ≤ 1`. -/
theorem normalize {F' F e N S H a₁ a₂ C θ P ρ ργ rγ k σ L B₁ : ℝ}
    (hF' : F' ≤ a₁ * e + C * θ ^ 2 * (e + a₂ * F) +
      P * ργ * (e + a₂ * N + (4 * L + 3) * ρ * S + ρ * H) + σ)
    (he : e ≤ k * (N + 2 * ρ * S)) (hcontr : 4 * C * θ * a₂ ≤ 1)
    (hB₁ : a₁ + C * θ ^ 2 + P ≤ B₁) (hργ0 : 0 ≤ ργ) (hργ : ργ ≤ rγ) (hrγ : rγ ≤ 1)
    (hθ : 0 < θ) (hρ : 0 < ρ) (hC : 0 ≤ C) (hP : 0 ≤ P) (ha₂ : 0 ≤ a₂) (hF : 0 ≤ F)
    (he0 : 0 ≤ e) (hN : 0 ≤ N) (hS : 0 ≤ S) (hH : 0 ≤ H) (hL : 0 ≤ L) (ha₁ : 0 ≤ a₁) :
    F' / (θ * ρ) ≤ F / (2 * ρ) / 2 + 2 / θ * (B₁ * k + P * a₂ * rγ) * (N / (2 * ρ)) +
      2 / θ * (B₁ * k * S + P * rγ * ((4 * L + 3) * S + H) / 2) + σ / (θ * ρ) := by
  have hT : 0 < θ * ρ := mul_pos hθ hρ
  have key : F' ≤ F * θ / 4 + (B₁ * k + P * a₂ * rγ) * N +
      2 * ρ * (B₁ * k * S + P * rγ * ((4 * L + 3) * S + H) / 2) + σ := by
    have h1 : (a₁ + C * θ ^ 2 + P * ργ) * e ≤ B₁ * (k * (N + 2 * ρ * S)) := by
      have : a₁ + C * θ ^ 2 + P * ργ ≤ B₁ := by
        have : P * ργ ≤ P := mul_le_of_le_one_right hP (hργ.trans hrγ)
        linarith
      exact mul_le_mul this he he0 ((by
        have := mul_nonneg hC (sq_nonneg θ)
        have := mul_nonneg hP hργ0
        linarith : 0 ≤ a₁ + C * θ ^ 2 + P * ργ).trans this)
    have h2 : C * θ ^ 2 * (a₂ * F) ≤ F * θ / 4 := by
      have := mul_le_mul_of_nonneg_right hcontr (mul_nonneg hθ.le hF)
      nlinarith
    have h3 : P * ργ * (a₂ * N) ≤ P * a₂ * rγ * N := by
      have := mul_le_mul_of_nonneg_left hργ (mul_nonneg (mul_nonneg hP ha₂) hN)
      nlinarith
    have h4 : P * ργ * ((4 * L + 3) * ρ * S + ρ * H) ≤
        P * rγ * ((4 * L + 3) * ρ * S + ρ * H) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hργ hP) (by positivity)
    nlinarith
  calc F' / (θ * ρ) ≤ (F * θ / 4 + (B₁ * k + P * a₂ * rγ) * N +
      2 * ρ * (B₁ * k * S + P * rγ * ((4 * L + 3) * S + H) / 2) + σ) / (θ * ρ) :=
        div_le_div_of_nonneg_right key hT.le
    _ = _ := by
      field_simp
      ring

/-- **One normalized step of the iteration**: `step` divided by the radii and combined with
(3.140) (`he`) through `normalize`; the change of slope is bounded by `κ` times the two normalized
flatnesses. -/
theorem step_normalized (hUo : IsOpen U) (hL : 0 ≤ L) (hν : euclideanNorm ν = 1)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    (hpath : ∀ x ∈ U, (2 * L + 2) * euclideanNorm x < δ →
        (∀ s : ℝ, 0 < s → s ≤ (2 * L + 1) * euclideanNorm x → s • ν ∈ U) ∧
        (∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ((2 * L + 1) * euclideanNorm x) • ν + μ • x ∈ U) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (2 * L + 1) * euclideanNorm x → x + s • ν ∈ U))
    {g u w : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    {R S H C θ γ ρ σ k c₀ a₁ a₂ a₃ P B₁ κs κ : ℝ}
    (hS : ∀ y ∈ closure (ball 0 R ∩ U), euclideanNorm (gradient g y) ≤ S)
    (h0c : (0 : Vec d) ∈ closure (ball 0 R ∩ U))
    (hθ0 : 0 < θ) (hθ8 : θ ≤ 1 / 8) (hρ : 0 < ρ) (hρδ : (2 * L + 2) * ρ ≤ δ)
    (hρR : (2 * L + 2) * ρ < R) (h2ρR : 2 * ρ ≤ R) (h2ρ1 : 2 * ρ ≤ 1)
    (hu : MemLp u 2 (volume.restrict (ball 0 R ∩ U)))
    (hw : MemLp w 2 (volume.restrict (ball 0 ρ ∩ U)))
    (hflat : ∀ q : Vec d,
      ⨅ q : Vec d, scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => w x - (g 0 + dot q x)) ≤
        C * θ ^ 2 * scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - (g 0 + dot q x)) +
        C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ *
          (scalarRms volume (ball 0 ρ ∩ U) (fun x => w x - g x) + ρ * H))
    (hC : 0 ≤ C) (hγ0 : 0 < γ) (hσ : 0 < σ) (hS0 : 0 ≤ S) (hH0 : 0 ≤ H)
    (hc₀ : c₀ = (2 * (L + 2)) ^ d) (ha₂ : a₂ = Real.sqrt (2 ^ d * c₀))
    (ha₁ : a₁ = Real.sqrt ((1 / θ) ^ d * c₀)) (ha₃ : a₃ = Real.sqrt ((2 / θ) ^ d * c₀))
    (hP : P = C * θ ^ (-(d : ℝ) / 2)) (hB₁ : B₁ = a₁ + C * θ ^ 2 + P)
    (hκs : κs = 1 / (8 * (L + 2)) * Real.sqrt ((1 / (8 * (L + 2))) ^ d))
    (hκ : κ = (1 + 2 * a₃ / θ) / κs) (hcontr : 4 * C * θ * a₂ ≤ 1)
    (he : scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - w x) ≤
      k * (scalarRms volume (ball 0 (2 * ρ) ∩ U) (fun x => u x - g 0) + 2 * ρ * S))
    (q : Vec d) :
    ∃ q' : Vec d,
      scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => u x - (g 0 + dot q' x)) / (θ * ρ) ≤
        scalarRms volume (ball 0 (2 * ρ) ∩ U) (fun x => u x - (g 0 + dot q x)) / (2 * ρ) / 2 +
        2 / θ * (B₁ * k + P * a₂ * (2 * ρ) ^ γ) *
          (scalarRms volume (ball 0 (2 * ρ) ∩ U) (fun x => u x - g 0) / (2 * ρ)) +
        2 / θ * (B₁ * k * S + P * (2 * ρ) ^ γ * ((4 * L + 3) * S + H) / 2) + σ / (θ * ρ) ∧
      euclideanNorm (q' - q) ≤ κ *
        (scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => u x - (g 0 + dot q' x)) / (θ * ρ) +
          scalarRms volume (ball 0 (2 * ρ) ∩ U) (fun x => u x - (g 0 + dot q x)) / (2 * ρ)) := by
  obtain ⟨q', hq1, hq2⟩ := step hUo hL hν hcork hpath hg hS h0c hθ0 (by linarith) hρ hρδ hρR
    h2ρR hu hw hflat hC hσ q
  rw [← hc₀, ← ha₂, ← ha₁, ← hP] at hq1
  rw [← hc₀, ← ha₃, ← hκs] at hq2
  have hP0 : 0 ≤ P := by
    have := Real.rpow_nonneg hθ0.le (-(d : ℝ) / 2)
    rw [hP]
    positivity
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; exact Real.sqrt_nonneg _
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; exact Real.sqrt_nonneg _
  have ha₃0 : 0 ≤ a₃ := by rw [ha₃]; exact Real.sqrt_nonneg _
  have hκs0 : 0 < κs := by
    have : 0 < Real.sqrt ((1 / (8 * (L + 2))) ^ d) := Real.sqrt_pos.2 (by positivity)
    rw [hκs]
    positivity
  refine ⟨q', ?_, ?_⟩
  · exact normalize hq1 he hcontr hB₁.symm.le (Real.rpow_nonneg hρ.le _)
      (Real.rpow_le_rpow hρ.le (by linarith) hγ0.le)
      (Real.rpow_le_one (by linarith) h2ρ1 hγ0.le) hθ0 hρ hC hP0 ha₂0
      (scalarRms_nonneg _ _) (scalarRms_nonneg _ _) (scalarRms_nonneg _ _) hS0 hH0 hL ha₁0
  · set F := scalarRms volume (ball (0 : Vec d) (2 * ρ) ∩ U) (fun x => u x - (g 0 + dot q x))
    set F' := scalarRms volume (ball (0 : Vec d) (θ * ρ) ∩ U) (fun x => u x - (g 0 + dot q' x))
    have hF0 : 0 ≤ F := scalarRms_nonneg _ _
    have hF'0 : 0 ≤ F' := scalarRms_nonneg _ _
    have hpos : 0 < κs * (θ * ρ) := mul_pos hκs0 (mul_pos hθ0 hρ)
    have key : F' + a₃ * F ≤ κs * (θ * ρ) * (κ * (F' / (θ * ρ) + F / (2 * ρ))) := by
      have e : κs * (θ * ρ) * (κ * (F' / (θ * ρ) + F / (2 * ρ))) =
          F' + F * θ / 2 + 2 * a₃ / θ * F' + a₃ * F := by
        rw [hκ]
        field_simp
        ring
      rw [e]
      have : 0 ≤ 2 * a₃ / θ * F' := by positivity
      have : 0 ≤ F * θ / 2 := by positivity
      linarith
    exact le_of_mul_le_mul_left (hq2.trans key) hpos

end Step

section Iteration

/-- **The discrete iteration of the proof of Lemma 3.32** (the sums and the reabsorption): normalized flatnesses `G_j` contracting by `½` up to `a_j D_j + b_j`, slopes `Q_j`
growing by `κ (G_{j+1} + G_j)` from `Q_0 = 0`, and `D_j ≤ G_j + Q_j`; if `Σ a_j` is small, then
`D_j ≤ 2(1 + 2κ)(2 G_0 + 2 Σ b_j)`. -/
theorem discrete_iteration {G D Q a b : ℕ → ℝ} {J : ℕ} {κ A B : ℝ} (hκ : 0 ≤ κ)
    (hG : ∀ j, 0 ≤ G j) (hD : ∀ j, 0 ≤ D j) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hrecG : ∀ j < J, G (j + 1) ≤ G j / 2 + a j * D j + b j)
    (hrecQ : ∀ j < J, Q (j + 1) ≤ Q j + κ * (G (j + 1) + G j))
    (hDQ : ∀ j ≤ J, D j ≤ G j + Q j) (hQ0 : Q 0 = 0)
    (hA : ∑ j ∈ Finset.range J, a j ≤ A) (hB : ∑ j ∈ Finset.range J, b j ≤ B)
    (hsmall : 2 * (1 + 2 * κ) * A ≤ 1 / 2) :
    ∀ j ≤ J, D j ≤ 2 * (1 + 2 * κ) * (2 * G 0 + 2 * B) := by
  have hne : (Finset.range (J + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos J)⟩
  set Mx := (Finset.range (J + 1)).sup' hne D with hMx
  have hDM : ∀ j ≤ J, D j ≤ Mx := fun j hj =>
    Finset.le_sup' D (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hM0 : 0 ≤ Mx := (hD 0).trans (hDM 0 (Nat.zero_le _))
  have hsuma : ∀ n ≤ J, ∑ j ∈ Finset.range n, a j ≤ A := fun n hn =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ => ha j).trans hA
  have hsumb : ∀ n ≤ J, ∑ j ∈ Finset.range n, b j ≤ B := fun n hn =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ => hb j).trans hB
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun j _ => ha j).trans hA
  -- the sums of the flatnesses
  have hS : ∀ n ≤ J, ∑ j ∈ Finset.range (n + 1), G j ≤ 2 * G 0 + 2 * (A * Mx + B) := by
    intro n hn
    have hrec : ∀ j ∈ Finset.range n, G (j + 1) ≤ G j / 2 + (a j * Mx + b j) := fun j hj => by
      have hj' : j < J := lt_of_lt_of_le (Finset.mem_range.1 hj) hn
      have h1 := hrecG j hj'
      have h2 : a j * D j ≤ a j * Mx := mul_le_mul_of_nonneg_left (hDM j hj'.le) (ha j)
      linarith
    have h1 := Finset.sum_le_sum hrec
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul] at h1
    have hS' : ∑ j ∈ Finset.range (n + 1), G j = ∑ j ∈ Finset.range n, G (j + 1) + G 0 :=
      Finset.sum_range_succ' _ _
    have h2 : ∑ j ∈ Finset.range n, G j ≤ ∑ j ∈ Finset.range (n + 1), G j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
        fun j _ _ => hG j
    have h3 : (∑ j ∈ Finset.range n, a j) * Mx ≤ A * Mx :=
      mul_le_mul_of_nonneg_right (hsuma n hn) hM0
    have h4 := hsumb n hn
    linarith
  -- the slopes
  have hQ : ∀ n ≤ J, Q n ≤ κ * (∑ j ∈ Finset.range n, (G (j + 1) + G j)) := by
    intro n
    induction n with
    | zero => intro _; simp [hQ0]
    | succ n ih =>
      intro hn
      have h1 := hrecQ n (by omega)
      have h2 := ih (by omega)
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have hT : ∀ n, ∑ j ∈ Finset.range n, (G (j + 1) + G j) ≤
      2 * ∑ j ∈ Finset.range (n + 1), G j := by
    intro n
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range n, G (j + 1) ≤ ∑ j ∈ Finset.range (n + 1), G j := by
      rw [Finset.sum_range_succ']
      linarith [hG 0]
    have h2 : ∑ j ∈ Finset.range n, G j ≤ ∑ j ∈ Finset.range (n + 1), G j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
        fun j _ _ => hG j
    linarith
  have hbound : ∀ n ≤ J, D n ≤ (1 + 2 * κ) * (2 * G 0 + 2 * B) + 1 / 2 * Mx := by
    intro n hn
    have hGn : G n ≤ ∑ j ∈ Finset.range (n + 1), G j :=
      Finset.single_le_sum (fun j _ => hG j) (Finset.mem_range.2 (Nat.lt_succ_self n))
    have h1 := hDQ n hn
    have h2 := hQ n hn
    have h3 := hT n
    have h4 := hS n hn
    set Sn := ∑ j ∈ Finset.range (n + 1), G j
    have h5 : Q n ≤ 2 * κ * Sn := by
      have := mul_le_mul_of_nonneg_left h3 hκ
      linarith
    have h6 : D n ≤ (1 + 2 * κ) * Sn := by linarith
    have h7 : (1 + 2 * κ) * Sn ≤ (1 + 2 * κ) * (2 * G 0 + 2 * (A * Mx + B)) :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    have h8 : (1 + 2 * κ) * (2 * (A * Mx)) ≤ 1 / 2 * Mx := by
      have := mul_le_mul_of_nonneg_right hsmall hM0
      linarith
    linarith
  obtain ⟨k, hk, hkM⟩ := Finset.exists_mem_eq_sup' hne D
  have hkJ : k ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hMb : Mx ≤ (1 + 2 * κ) * (2 * G 0 + 2 * B) + 1 / 2 * Mx := by
    have := hbound k hkJ
    rw [← hkM] at this
    exact this
  intro j hj
  have := hDM j hj
  linarith

end Iteration

section Main

theorem sum_rpow_le_geom {τ r γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hr : 0 ≤ r) (hγ : 0 < γ)
    (J : ℕ) : ∑ j ∈ Finset.range J, (τ ^ j * r) ^ γ ≤ r ^ γ / (1 - τ ^ γ) := by
  have hτγ0 : 0 ≤ τ ^ γ := Real.rpow_nonneg hτ0.le γ
  have hτγ1 : τ ^ γ < 1 := Real.rpow_lt_one hτ0.le hτ1 hγ
  have e : ∀ j : ℕ, (τ ^ j * r) ^ γ = r ^ γ * (τ ^ γ) ^ j := fun j => by
    rw [Real.mul_rpow (by positivity) hr, ← Real.rpow_natCast τ j, ← Real.rpow_mul hτ0.le,
      mul_comm (j : ℝ) γ, Real.rpow_mul hτ0.le, Real.rpow_natCast]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum]
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := J) hτγ0 hτγ1
  rw [pow_zero, ← Finset.range_eq_Ico] at h
  calc r ^ γ * ∑ i ∈ Finset.range J, (τ ^ γ) ^ i ≤ r ^ γ * (1 / (1 - τ ^ γ)) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr γ)
    _ = r ^ γ / (1 - τ ^ γ) := by ring

theorem sum_half_pow_le (J : ℕ) : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := J) (x := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)
  rw [pow_zero, ← Finset.range_eq_Ico] at h
  have e : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j + 1) =
      1 / 2 * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  norm_num at h ⊢
  linarith

theorem mul_sqrt_pow_le {d : ℕ} {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hc : 0 ≤ c) :
    x * Real.sqrt (x ^ d * c) ≤ y * Real.sqrt (y ^ d * c) :=
  mul_le_mul hxy (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hx hxy d) hc)) (Real.sqrt_nonneg _) (hx.trans hxy)

/-- **The sum of the approximation errors** `Σ_j K (ε/r_j)^α` over the radii `r_j = τ^j r_t ≥ λεX`
(the choice of `λ`). -/
theorem sum_kk_le {θ B₁ K ε α τ rt lam X μ η₀ η₁ : ℝ} {J : ℕ} (hθ0 : 0 < θ) (hB₁ : 0 < B₁)
    (hK0 : 0 < K) (hε : 0 < ε) (hX : 1 ≤ X) (hα0 : 0 < α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hrt0 : 0 < rt) (hlam1 : 1 ≤ lam) (hμ : μ = τ ^ (-α)) (hμ1 : 1 < μ)
    (hη₁ : η₁ = η₀ / 2 * (μ - 1) / (2 / θ * B₁ * K)) (hlam : lam ^ (-α) ≤ η₁)
    (hJ : lam * ε * X ≤ τ ^ J * rt) :
    2 / θ * B₁ * ∑ j ∈ Finset.range J, K * (ε / (τ ^ j * rt)) ^ α ≤ η₀ / 2 := by
  have hlεX : 0 < lam * ε * X := by positivity
  have h1 : ∀ j : ℕ, K * (ε / (τ ^ j * rt)) ^ α = K * ε ^ α * (τ ^ j * rt) ^ (-α) := fun j => by
    rw [Real.div_rpow hε.le (by positivity), Real.rpow_neg (by positivity)]
    ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum]
  have h2 := sum_rpow_neg_le hτ0 hτ1 hα0 hrt0 hlεX hJ
  rw [← hμ] at h2
  have h3 : ε ^ α * (lam * ε * X) ^ (-α) ≤ lam ^ (-α) := by
    rw [show lam * ε * X = (lam * X) * ε by ring, Real.mul_rpow (by positivity) hε.le,
      Real.rpow_neg hε.le (x := ε)]
    have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
    have h4 : (lam * X) ^ (-α) ≤ lam ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (le_mul_of_one_le_right (by linarith) hX)
        (by linarith)
    calc ε ^ α * ((lam * X) ^ (-α) * (ε ^ α)⁻¹) = (lam * X) ^ (-α) := by field_simp
      _ ≤ _ := h4
  have hμ0 : 0 < μ - 1 := by linarith
  calc 2 / θ * B₁ * (K * ε ^ α * ∑ j ∈ Finset.range J, (τ ^ j * rt) ^ (-α))
      ≤ 2 / θ * B₁ * (K * ε ^ α * ((lam * ε * X) ^ (-α) / (μ - 1))) := by
        gcongr
    _ = 2 / θ * B₁ * K * (ε ^ α * (lam * ε * X) ^ (-α)) / (μ - 1) := by ring
    _ ≤ 2 / θ * B₁ * K * lam ^ (-α) / (μ - 1) := by gcongr
    _ ≤ 2 / θ * B₁ * K * η₁ / (μ - 1) := by gcongr
    _ = η₀ / 2 := by
        rw [hη₁]
        field_simp

/-- **The sum of the inhomogeneous terms** of the recursion for `E₁`. -/
theorem sum_bb_le {kk rr : ℕ → ℝ} {J : ℕ} {B Q₁ S H σ η₀ γ rt R ν₁ c_S c_H L : ℝ}
    (hsk : B * ∑ j ∈ Finset.range J, kk j ≤ η₀ / 2) (hη₀1 : η₀ ≤ 1 / 4)
    (hsg : ∑ j ∈ Finset.range J, rr j ^ γ ≤ rt ^ γ / (1 - ν₁)) (hν0 : 0 < 1 - ν₁)
    (hc_S : c_S = Q₁ / (1 - ν₁) * ((4 * L + 3) / 2)) (hc_H : c_H = Q₁ / (1 - ν₁) / 2)
    (hrtγ1 : rt ^ γ ≤ 1) (hrtγR : rt ^ γ ≤ R ^ γ) (hS0 : 0 ≤ S)
    (hH0 : 0 ≤ H) (hσ : 0 ≤ σ) (hQ₁ : 0 ≤ Q₁) (hL : 0 ≤ L) :
    ∑ j ∈ Finset.range J, (B * S * kk j + Q₁ * ((4 * L + 3) * S + H) / 2 * rr j ^ γ +
      σ * (1 / 2) ^ (j + 1)) ≤ (1 + c_S) * S + c_H * (R ^ γ * H) + σ := by
  have e : ∑ j ∈ Finset.range J, (B * S * kk j + Q₁ * ((4 * L + 3) * S + H) / 2 * rr j ^ γ +
      σ * (1 / 2) ^ (j + 1)) = S * (B * ∑ j ∈ Finset.range J, kk j) +
      Q₁ * ((4 * L + 3) * S + H) / 2 * ∑ j ∈ Finset.range J, rr j ^ γ +
      σ * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun j _ => by ring) rfl) rfl
  rw [e]
  have h1 : S * (B * ∑ j ∈ Finset.range J, kk j) ≤ S :=
    (mul_le_mul_of_nonneg_left hsk hS0).trans (mul_le_of_le_one_right hS0 (by linarith))
  have hx : 0 ≤ Q₁ * ((4 * L + 3) * S + H) / 2 := by positivity
  have hcS : 0 ≤ c_S := by rw [hc_S]; positivity
  have hcH : 0 ≤ c_H := by rw [hc_H]; positivity
  have h2 : Q₁ * ((4 * L + 3) * S + H) / 2 * ∑ j ∈ Finset.range J, rr j ^ γ ≤
      c_S * S + c_H * (R ^ γ * H) := by
    calc Q₁ * ((4 * L + 3) * S + H) / 2 * ∑ j ∈ Finset.range J, rr j ^ γ
        ≤ Q₁ * ((4 * L + 3) * S + H) / 2 * (rt ^ γ / (1 - ν₁)) :=
          mul_le_mul_of_nonneg_left hsg hx
      _ = c_S * S * rt ^ γ + c_H * (rt ^ γ * H) := by
          rw [hc_S, hc_H]
          field_simp
      _ ≤ c_S * S * 1 + c_H * (R ^ γ * H) := by gcongr
      _ = c_S * S + c_H * (R ^ γ * H) := by ring
  have h3 : σ * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j + 1) ≤ σ :=
    (mul_le_mul_of_nonneg_left (sum_half_pow_le J) hσ).trans (by rw [mul_one])
  linarith

/-- `‖u - c‖_{L̲²(B_ρ ∩ U)} / ρ ≤ ‖u - c - q·x‖_{L̲²(B_ρ ∩ U)} / ρ + |q|`. -/
theorem div_le_div_add_norm {U : Set (Vec d)} {u : Vec d → ℝ} {c ρ : ℝ} (hρ : 0 < ρ)
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) ρ ∩ U))) (q : Vec d) :
    scalarRms volume (ball (0 : Vec d) ρ ∩ U) (fun x => u x - c) / ρ ≤
      scalarRms volume (ball (0 : Vec d) ρ ∩ U) (fun x => u x - (c + dot q x)) / ρ +
        euclideanNorm q := by
  have hm1 := msub hu ((memLp_affine_ball c q ρ).mono_measure
    (Measure.restrict_mono inter_subset_left le_rfl))
  have hm2 : MemLp (fun x => dot q x) 2 (volume.restrict (ball (0 : Vec d) ρ ∩ U)) :=
    (memLp_dot_ball q ρ).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have h1 := scalarRms_add_le hm1 hm2
  have e : (fun x => (u x - (c + dot q x)) + dot q x) = fun x => u x - c := by
    funext x
    ring
  rw [e] at h1
  have h2 : scalarRms volume (ball (0 : Vec d) ρ ∩ U) (fun x => dot q x) ≤
      euclideanNorm q * ρ := by
    refine scalarRms_le_of_forall_abs_le (volume_ball_inter_ne_top _)
      (mul_nonneg (Real.sqrt_nonneg _) hρ.le) fun x hx => ?_
    have hx' : euclideanNorm (x - 0) < ρ := hx.1
    rw [sub_zero] at hx'
    exact (abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans
      (mul_le_mul_of_nonneg_left hx'.le (Real.sqrt_nonneg _))
  rw [div_add' _ _ _ hρ.ne', div_le_div_iff_of_pos_right hρ]
  exact h1.trans (by linarith)

/-- **The radii of the iteration** `r_j = τ^j r_t`: the last index `J` with `r_J ≥ λεX`, and an
index `j_r ≤ J` with `r ≤ r_{j_r} ≤ m r`, where `m = λ/τ` (step of the proof of `iteration`). -/
private theorem exists_last_radius {τ rt lam ε X r m : ℝ} {rr : ℕ → ℝ}
    (hrr : ∀ j, rr j = τ ^ j * rt) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hrt0 : 0 < rt)
    (hlεX : 0 < lam * ε * X) (hlarge : lam * ε * X ≤ rt) (hr0 : 0 < r) (hrrt : r < rt)
    (hr1 : ε * X ≤ r) (hlam1 : 1 ≤ lam) (hm : m = lam / τ) :
    ∃ J jr : ℕ, (∀ j ≤ J, lam * ε * X ≤ rr j) ∧ jr ≤ J ∧ r ≤ rr jr ∧ rr jr ≤ m * r := by
  have hrr_succ' : ∀ j, rr (j + 1) = τ * rr j := fun j => by
    simp only [hrr]; rw [pow_succ]; ring
  have hrr_anti : ∀ i j, i ≤ j → rr j ≤ rr i := fun i j hij => by
    simp only [hrr]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hτ0.le hτ1.le hij) hrt0.le
  have hex : ∀ t : ℝ, 0 < t → ∃ n, rr (n + 1) < t := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ht hrt0) hτ1
    refine ⟨n, lt_of_le_of_lt (hrr_anti n (n + 1) (Nat.le_succ n)) ?_⟩
    simp only [hrr]
    rwa [lt_div_iff₀ hrt0] at hn
  classical
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, rr (J + 1) < lam * ε * X ∧ ∀ j ≤ J, lam * ε * X ≤ rr j := by
    refine ⟨Nat.find (hex _ hlεX), Nat.find_spec (hex _ hlεX), fun j hj => ?_⟩
    rcases j with _ | i
    · simp only [hrr, pow_zero, one_mul]
      exact hlarge
    · exact not_lt.1 (Nat.find_min (hex _ hlεX) (show i < Nat.find (hex _ hlεX) by omega))
  refine ⟨J, ?_⟩
  obtain ⟨j₀, hj₀1, hj₀2⟩ : ∃ j₀, rr (j₀ + 1) < r ∧ r ≤ rr j₀ := by
    refine ⟨Nat.find (hex r hr0), Nat.find_spec (hex r hr0), ?_⟩
    rcases hk : Nat.find (hex r hr0) with _ | i
    · simp only [hrr, pow_zero, one_mul]
      exact hrrt.le
    · exact not_lt.1 (Nat.find_min (hex r hr0) (show i < Nat.find (hex r hr0) by omega))
  have hmτ : ∀ j, rr (j + 1) < lam * r → rr j ≤ m * r := fun j hj => by
    rw [hrr_succ'] at hj
    rw [hm, div_mul_eq_mul_div, le_div_iff₀ hτ0]
    linarith
  rcases le_or_gt j₀ J with hj | hj
  · refine ⟨j₀, hJ2, hj, hj₀2, hmτ j₀ ?_⟩
    have : r ≤ lam * r := le_mul_of_one_le_left hr0.le hlam1
    linarith
  · refine ⟨J, hJ2, le_rfl, hj₀2.trans (hrr_anti J j₀ hj.le), hmτ J ?_⟩
    have : lam * ε * X ≤ lam * r := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hr1 (by linarith)
    linarith

/-- **One step of the iteration** at a radius `ρ ∈ [Xε, r_t]`: (3.138) at `ρ` and Lemma 3.29 for
`w_ρ` at `ρ/2` and `θ`, through `step_normalized`, from `B_ρ ∩ U` to `B_{τρ} ∩ U` (step of the
proof of `iteration`). -/
private theorem iteration_step {U : Set (Vec d)} {δ L : ℝ} {ν : Vec d}
    {Λ α K C₂ θ τ B₁ P a₁ a₂ a₃ κs κ ρs c₀ X ε R S H rt ρ σ : ℝ} {γ : ℝ≥0} {A : Mat d}
    {g u : Vec d → ℝ}
    (h29 : ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ R : ℝ, 0 < R → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 R ∩ U) u G →
        HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
          ENNReal.ofReal (⨅ q : Vec d,
              scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
            ENNReal.ofReal (C₂ * θ ^ 2 * ⨅ q : Vec d,
              scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
            ENNReal.ofReal (C₂ * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
              (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
                ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g)))
    (hC₂ : 0 ≤ C₂) (hsym : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ)
    (hUo : IsOpen U) (hL : 0 ≤ L) (hν : euclideanNorm ν = 1)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    (hpath : ∀ x ∈ U, (2 * L + 2) * euclideanNorm x < δ →
        (∀ s : ℝ, 0 < s → s ≤ (2 * L + 1) * euclideanNorm x → s • ν ∈ U) ∧
        (∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ((2 * L + 1) * euclideanNorm x) • ν + μ • x ∈ U) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (2 * L + 1) * euclideanNorm x → x + s • ν ∈ U))
    (hg : ContDiff ℝ 1 g)
    (hS' : ∀ y ∈ closure (ball (0 : Vec d) R ∩ U), euclideanNorm (gradient g y) ≤ S)
    (h0c : (0 : Vec d) ∈ closure (ball (0 : Vec d) R ∩ U))
    (hu : MemLp u 2 (volume.restrict (ball 0 R ∩ U)))
    (hyp : ∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x) ≤
          K * (ε / r) ^ α * (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) + r * S))
    (hH : holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) ≤ ENNReal.ofReal H)
    (hS0 : 0 ≤ S) (hH0 : 0 ≤ H) (hγ0 : 0 < γ)
    (hθ0 : 0 < θ) (hθ8 : θ ≤ 1 / 8) (hτ : τ = θ / 2)
    (hc₀ : c₀ = (2 * (L + 2)) ^ d) (ha₂ : a₂ = Real.sqrt (2 ^ d * c₀))
    (ha₁ : a₁ = Real.sqrt ((1 / θ) ^ d * c₀)) (ha₃ : a₃ = Real.sqrt ((2 / θ) ^ d * c₀))
    (hP : P = C₂ * θ ^ (-(d : ℝ) / 2)) (hB₁ : B₁ = a₁ + C₂ * θ ^ 2 + P)
    (hκs : κs = 1 / (8 * (L + 2)) * Real.sqrt ((1 / (8 * (L + 2))) ^ d))
    (hκ : κ = (1 + 2 * a₃ / θ) / κs) (hcontr : 4 * C₂ * θ * a₂ ≤ 1)
    (hρsδ : ρs ≤ δ / (2 * L + 2)) (hrtρs : rt ≤ ρs) (hrtR4 : rt ≤ R / (2 * L + 4))
    (hrt1 : rt ≤ 1) (hR : 0 < R) (hρ0 : 0 < ρ) (hρX : X * ε ≤ ρ) (hρrt : ρ ≤ rt) (hσ : 0 < σ)
    (q : Vec d) :
    ∃ q' : Vec d,
      scalarRms volume (ball 0 (τ * ρ) ∩ U) (fun x => u x - (g 0 + dot q' x)) / (τ * ρ) ≤
        scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - (g 0 + dot q x)) / ρ / 2 +
        2 / θ * (B₁ * (K * (ε / ρ) ^ α) + P * a₂ * ρ ^ (γ : ℝ)) *
          (scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - g 0) / ρ) +
        2 / θ * (B₁ * (K * (ε / ρ) ^ α) * S + P * ρ ^ (γ : ℝ) * ((4 * L + 3) * S + H) / 2) +
        σ ∧
      euclideanNorm (q' - q) ≤ κ *
        (scalarRms volume (ball 0 (τ * ρ) ∩ U) (fun x => u x - (g 0 + dot q' x)) / (τ * ρ) +
          scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - (g 0 + dot q x)) / ρ) := by
  have hγr0 : 0 < (γ : ℝ) := by exact_mod_cast hγ0
  have hR4 : R / (2 * L + 4) ≤ R / 4 :=
    div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
  have hρR2 : ρ ≤ R / 2 := by linarith
  obtain ⟨w, W, hw1, hw2, hw3, hw4⟩ := hyp ρ hρX hρR2
  have hρ2 : 0 < ρ / 2 := by positivity
  have h29' := h29 A hsym hA (ρ / 2) hρ2 g hg w W hw1 hw2 hw3 θ hθ0 hθ8
  have hhold : holderSeminorm (γ : ℝ) (ball 0 (ρ / 2) ∩ U) (gradient g) ≤ ENNReal.ofReal H :=
    (holderSeminorm_mono (inter_subset_inter_left _
      (ball_zero_subset_ball_zero (by linarith : ρ / 2 ≤ R))) _).trans hH
  have hflat := fun q => flat_of_lemma_3_29 h29' hC₂ hθ0 hρ2.le hhold hH0 q
  have hρδ : (2 * L + 2) * (ρ / 2) ≤ δ := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L + 2)).1 hρsδ
    have h2 : (2 * L + 2) * (ρ / 2) ≤ (2 * L + 2) * ρs :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hρR : (2 * L + 2) * (ρ / 2) < R := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L + 4)).1 hrtR4
    have h2 : (2 * L + 2) * (ρ / 2) ≤ (2 * L + 2) * rt :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hσj : 0 < σ * (τ * ρ) := by rw [hτ]; positivity
  have e2 : 2 * (ρ / 2) = ρ := by ring
  have he : scalarRms volume (ball 0 (ρ / 2) ∩ U) (fun x => u x - w x) ≤
      K * (ε / ρ) ^ α * (scalarRms volume (ball 0 (2 * (ρ / 2)) ∩ U) (fun x => u x - g 0) +
        2 * (ρ / 2) * S) := by
    rw [e2]
    exact hw4
  obtain ⟨q', hq1, hq2⟩ := step_normalized hUo hL hν hcork hpath hg hS' h0c hθ0 hθ8 hρ2
    hρδ hρR (by linarith) (by linarith) hu hw1.1 hflat hC₂ hγr0 hσj hS0 hH0
    hc₀ ha₂ ha₁ ha₃ hP hB₁ hκs hκ hcontr he q
  have eθ : θ * (ρ / 2) = τ * ρ := by rw [hτ]; ring
  rw [e2, eθ] at hq1 hq2
  have eσ : σ * (τ * ρ) / (τ * ρ) = σ := mul_div_cancel_right₀ _ (by rw [hτ]; positivity)
  rw [eσ] at hq1
  exact ⟨q', hq1, hq2⟩

/-- **The sum of the coefficients `a_j`** of the iteration is at most `η₀` (the choice of `λ` for
the sum of `K (ε/r_j)^α`, and of `ρ_s` for the sum of `r_j^γ`; step of the proof of `iteration`). -/
private theorem sum_aa_le {kk rr : ℕ → ℝ} {J : ℕ} {θ B₁ P a₂ η₀ η₂ ν₁ rt γ : ℝ}
    (hθ0 : 0 < θ) (hP0 : 0 ≤ P) (ha₂0 : 0 ≤ a₂) (hν0 : 0 < 1 - ν₁) (hη₀0 : 0 < η₀)
    (hη₂ : η₂ = η₀ / 2 * (1 - ν₁) / (2 / θ * P * a₂ + 1))
    (hsk : 2 / θ * B₁ * ∑ j ∈ Finset.range J, kk j ≤ η₀ / 2)
    (hsg : ∑ j ∈ Finset.range J, rr j ^ γ ≤ rt ^ γ / (1 - ν₁)) (hrtγ : rt ^ γ ≤ η₂) :
    ∑ j ∈ Finset.range J, (2 / θ * B₁ * kk j + 2 / θ * P * a₂ * rr j ^ γ) ≤ η₀ := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : 2 / θ * P * a₂ * ∑ j ∈ Finset.range J, rr j ^ γ ≤ η₀ / 2 := by
    have hx : 0 ≤ 2 / θ * P * a₂ := by positivity
    calc 2 / θ * P * a₂ * ∑ j ∈ Finset.range J, rr j ^ γ
        ≤ 2 / θ * P * a₂ * (rt ^ γ / (1 - ν₁)) := mul_le_mul_of_nonneg_left hsg hx
      _ ≤ 2 / θ * P * a₂ * (η₂ / (1 - ν₁)) := by gcongr
      _ = η₀ / 2 * (2 / θ * P * a₂ / (2 / θ * P * a₂ + 1)) := by
          rw [hη₂]
          field_simp
      _ ≤ η₀ / 2 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = η₀ / 2 := mul_one _
  linarith

/-- **The iteration of the proof of Lemma 3.32** (pp. 113–114) along the radii `τ^j r_t`, from
the top radius `r_t` down to `r ≥ εX`: the recursion of `step_normalized`, the sums `sum_kk_le` and
`sum_bb_le`, and `discrete_iteration`, with the comparison `hbot` at a radius `t ∈ [r, m r]`. -/
theorem iteration {U : Set (Vec d)} {δ L : ℝ} {ν : Vec d} {Λ α K C₂ θ τ B₁ P a₁ a₂ a₃ κs κ η₀ μ η₁
    lam ν₁ η₂ ρs m c_S c_H Tbot Φ c₀ X ε R S H r rt : ℝ} {γ : ℝ≥0} {A : Mat d}
    {g u : Vec d → ℝ} {N : ℝ → ℝ}
    (hN : N = fun t => scalarRms volume (ball (0 : Vec d) t ∩ U) (fun x => u x - g 0))
    (h29 : ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ R : ℝ, 0 < R → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 R ∩ U) u G →
        HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
          ENNReal.ofReal (⨅ q : Vec d,
              scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
            ENNReal.ofReal (C₂ * θ ^ 2 * ⨅ q : Vec d,
              scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
            ENNReal.ofReal (C₂ * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
              (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
                ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g)))
    (hC₂ : 0 ≤ C₂) (hsym : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ)
    (hUo : IsOpen U) (hL : 0 ≤ L) (hν : euclideanNorm ν = 1)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    (hpath : ∀ x ∈ U, (2 * L + 2) * euclideanNorm x < δ →
        (∀ s : ℝ, 0 < s → s ≤ (2 * L + 1) * euclideanNorm x → s • ν ∈ U) ∧
        (∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ((2 * L + 1) * euclideanNorm x) • ν + μ • x ∈ U) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (2 * L + 1) * euclideanNorm x → x + s • ν ∈ U))
    (hg : ContDiff ℝ 1 g)
    (hS' : ∀ y ∈ closure (ball (0 : Vec d) R ∩ U), euclideanNorm (gradient g y) ≤ S)
    (h0c : (0 : Vec d) ∈ closure (ball (0 : Vec d) R ∩ U))
    (hu : MemLp u 2 (volume.restrict (ball 0 R ∩ U)))
    (huV : ∀ t, t ≤ R → MemLp u 2 (volume.restrict (ball (0 : Vec d) t ∩ U)))
    (hyp : ∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x) ≤
          K * (ε / r) ^ α * (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) + r * S))
    (hH : holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) ≤ ENNReal.ofReal H)
    (hS0 : 0 ≤ S) (hH0 : 0 ≤ H) (hγ0 : 0 < γ)
    (hX : 1 ≤ X) (hε : 0 < ε) (hεX : 0 < ε * X) (hr0 : 0 < r) (hr1 : ε * X ≤ r)
    (hrrt : r < rt) (hK0 : 0 < K) (hα0 : 0 < α)
    (hθ0 : 0 < θ) (hθ8 : θ ≤ 1 / 8) (hτ : τ = θ / 2) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hc₀ : c₀ = (2 * (L + 2)) ^ d) (ha₂ : a₂ = Real.sqrt (2 ^ d * c₀))
    (ha₁ : a₁ = Real.sqrt ((1 / θ) ^ d * c₀)) (ha₃ : a₃ = Real.sqrt ((2 / θ) ^ d * c₀))
    (hP : P = C₂ * θ ^ (-(d : ℝ) / 2)) (hP0 : 0 ≤ P) (hB₁ : B₁ = a₁ + C₂ * θ ^ 2 + P)
    (hB₁0 : 0 < B₁) (ha₂0 : 0 ≤ a₂)
    (hκs : κs = 1 / (8 * (L + 2)) * Real.sqrt ((1 / (8 * (L + 2))) ^ d))
    (hκ : κ = (1 + 2 * a₃ / θ) / κs) (hκ0 : 0 ≤ κ) (hcontr : 4 * C₂ * θ * a₂ ≤ 1)
    (hη₀ : η₀ = 1 / (4 * (1 + 2 * κ))) (hη₀1 : η₀ ≤ 1 / 4)
    (hμ : μ = τ ^ (-α)) (hμ1 : 1 < μ) (hη₁ : η₁ = η₀ / 2 * (μ - 1) / (2 / θ * B₁ * K))
    (hlam : lam ^ (-α) ≤ η₁) (hlam1 : 1 ≤ lam)
    (hν₁ : ν₁ = τ ^ (γ : ℝ)) (hν0 : 0 < 1 - ν₁)
    (hη₂ : η₂ = η₀ / 2 * (1 - ν₁) / (2 / θ * P * a₂ + 1)) (hρsγ : ρs ^ (γ : ℝ) ≤ η₂)
    (hρsδ : ρs ≤ δ / (2 * L + 2)) (hm : m = lam / τ)
    (hc_S : c_S = 2 / θ * P / (1 - ν₁) * ((4 * L + 3) / 2))
    (hc_H : c_H = 2 / θ * P / (1 - ν₁) / 2) (hΦ : Φ = 2 * (1 + 2 * κ)) (hTbot1 : 1 ≤ Tbot)
    (hrt0 : 0 < rt) (hrtρs : rt ≤ ρs) (hrtR4 : rt ≤ R / (2 * L + 4)) (hrtR : rt ≤ R)
    (hrt1 : rt ≤ 1) (hlarge : lam * ε * X ≤ rt)
    (hbot : ∀ t, r ≤ t → t ≤ m * r → t ≤ rt → N r / r ≤ Tbot * (N t / t)) :
    N r / r ≤ Tbot * (Φ * (2 * (N rt / rt) +
      2 * ((1 + c_S) * S + c_H * (R ^ (γ : ℝ) * H)))) := by
  subst hN
  set γr : ℝ := (γ : ℝ) with hγr
  have hγr0 : 0 < γr := by exact_mod_cast hγ0
  set N : ℝ → ℝ := fun t => scalarRms volume (ball (0 : Vec d) t ∩ U) (fun x => u x - g 0)
    with hN
  have hN0 : ∀ t, 0 ≤ N t := fun t => scalarRms_nonneg _ _
  have hΦ2 : 2 ≤ Φ := by rw [hΦ]; linarith
  have hTbotp : 0 < Tbot := by linarith
  have hR : 0 < R := lt_of_lt_of_le hrt0 hrtR
  -- the iteration along the radii `τ^j rt`
  set rr : ℕ → ℝ := fun j => τ ^ j * rt with hrr
  have hrr0 : ∀ j, 0 < rr j := fun j => by simp only [hrr]; positivity
  have hrr_succ' : ∀ j, rr (j + 1) = τ * rr j := fun j => by simp only [hrr]; rw [pow_succ]; ring
  have hrr_le : ∀ j, rr j ≤ rt := fun j => by
    simp only [hrr]
    have : τ ^ j ≤ 1 := pow_le_one₀ hτ0.le hτ1.le
    exact mul_le_of_le_one_left hrt0.le this
  -- the last radius `J` and the radius `t ∈ {τ^j rt : j ≤ J}` with `r ≤ t ≤ m r`
  obtain ⟨J, jr, hJ2, hjrJ, hjr1, hjr2⟩ := exists_last_radius (rr := rr) (fun _ => rfl) hτ0 hτ1
    hrt0 (by positivity) hlarge hr0 hrrt hr1 hlam1 hm
  -- the quantities of the iteration
  set Fq : ℕ → Vec d → ℝ := fun j q =>
    scalarRms volume (ball (0 : Vec d) (rr j) ∩ U) (fun x => u x - (g 0 + dot q x)) / rr j
    with hFq
  set Dj : ℕ → ℝ := fun j => N (rr j) / rr j with hDj
  set kk : ℕ → ℝ := fun j => K * (ε / rr j) ^ α with hkk
  have hkk0 : ∀ j, 0 ≤ kk j := fun j => by
    have := Real.rpow_nonneg (div_nonneg hε.le (hrr0 j).le) α
    simp only [hkk]
    exact mul_nonneg (by linarith) this
  set aa : ℕ → ℝ := fun j => 2 / θ * B₁ * kk j + 2 / θ * P * a₂ * rr j ^ γr with haa
  -- the sums of `kk` and of `rr^γ`
  have hsk : 2 / θ * B₁ * ∑ j ∈ Finset.range J, kk j ≤ η₀ / 2 :=
    sum_kk_le hθ0 hB₁0 hK0 hε hX hα0 hτ0 hτ1 hrt0 hlam1 hμ hμ1 hη₁ hlam (hJ2 J le_rfl)
  have hsg : ∑ j ∈ Finset.range J, rr j ^ γr ≤ rt ^ γr / (1 - ν₁) := by
    have := sum_rpow_le_geom hτ0 hτ1 hrt0.le hγr0 J
    rwa [← hν₁] at this
  have hrtγ : rt ^ γr ≤ η₂ := (Real.rpow_le_rpow hrt0.le hrtρs hγr0.le).trans hρsγ
  have hrtγ1 : rt ^ γr ≤ 1 := Real.rpow_le_one hrt0.le hrt1 hγr0.le
  have hrtγR : rt ^ γr ≤ R ^ γr := Real.rpow_le_rpow hrt0.le hrtR hγr0.le
  have hAsum : ∑ j ∈ Finset.range J, aa j ≤ η₀ :=
    sum_aa_le hθ0 hP0 ha₂0 hν0 (by rw [hη₀]; positivity) hη₂ hsk hsg hrtγ
  have hsmall : 2 * (1 + 2 * κ) * η₀ ≤ 1 / 2 := by
    have h1 : 0 < 4 * (1 + 2 * κ) := by linarith
    have e : 2 * (1 + 2 * κ) * η₀ = 1 / 2 := by
      rw [hη₀, mul_one_div, div_eq_iff h1.ne']
      ring
    exact e.le
  have hiter : ∀ σ : ℝ, 0 < σ → N r / r ≤ Tbot * (Φ * (2 * (N rt / rt) +
      2 * ((1 + c_S) * S + c_H * (R ^ γr * H) + σ))) := by
    intro σ hσ
    set bb : ℕ → ℝ := fun j => 2 / θ * B₁ * S * kk j +
      2 / θ * P * ((4 * L + 3) * S + H) / 2 * rr j ^ γr + σ * (1 / 2) ^ (j + 1) with hbb
    have hbb0 : ∀ j, 0 ≤ bb j := fun j => by
      have := hkk0 j
      have := Real.rpow_nonneg (hrr0 j).le γr
      simp only [hbb]
      positivity
    have hB : ∑ j ∈ Finset.range J, bb j ≤ (1 + c_S) * S + c_H * (R ^ γr * H) + σ :=
      sum_bb_le hsk hη₀1 hsg hν0 hc_S hc_H hrtγ1 hrtγR hS0 hH0
        hσ.le (by positivity) hL
    -- one step
    have hstep : ∀ (j : ℕ) (q : Vec d), ∃ q' : Vec d, j < J →
        Fq (j + 1) q' ≤ Fq j q / 2 + aa j * Dj j + bb j ∧
        euclideanNorm (q' - q) ≤ κ * (Fq (j + 1) q' + Fq j q) := by
      intro j q
      by_cases hj : j < J
      swap
      · exact ⟨q, fun h => absurd h hj⟩
      have hrjX : X * ε ≤ rr j := by
        have := hJ2 j hj.le
        have h2 := mul_le_mul_of_nonneg_right hlam1 hεX.le
        linarith
      obtain ⟨q', hq1, hq2⟩ := iteration_step h29 hC₂ hsym hA hUo hL hν hcork hpath hg hS' h0c
        hu hyp hH hS0 hH0 hγ0 hθ0 hθ8 hτ hc₀ ha₂ ha₁ ha₃ hP hB₁ hκs hκ hcontr hρsδ hrtρs hrtR4
        hrt1 hR (hrr0 j) hrjX (hrr_le j) (by positivity : 0 < σ * (1 / 2 : ℝ) ^ (j + 1)) q
      rw [← hrr_succ'] at hq1 hq2
      refine ⟨q', fun _ => ⟨le_of_le_of_eq hq1 ?_, hq2⟩⟩
      simp only [hFq, haa, hDj, hbb, hkk, hN]
      ring
    choose stp hstp using hstep
    obtain ⟨qs, hqs0, hqss⟩ : ∃ qs : ℕ → Vec d, qs 0 = 0 ∧ ∀ j, qs (j + 1) = stp j (qs j) :=
      ⟨fun j => Nat.rec (0 : Vec d) (fun j q => stp j q) j, rfl, fun j => rfl⟩
    set G : ℕ → ℝ := fun j => Fq j (qs j) with hG
    set Q : ℕ → ℝ := fun j => euclideanNorm (qs j) with hQ
    have hG0 : ∀ j, 0 ≤ G j := fun j => div_nonneg (scalarRms_nonneg _ _) (hrr0 j).le
    have hD0 : ∀ j, 0 ≤ Dj j := fun j => div_nonneg (hN0 _) (hrr0 j).le
    have haa0 : ∀ j, 0 ≤ aa j := fun j => by
      have := hkk0 j
      have := Real.rpow_nonneg (hrr0 j).le γr
      simp only [haa]
      positivity
    have hrecG : ∀ j < J, G (j + 1) ≤ G j / 2 + aa j * Dj j + bb j := fun j hj => by
      have h := (hstp j (qs j) hj).1
      rw [← hqss] at h
      exact h
    have hrecQ : ∀ j < J, Q (j + 1) ≤ Q j + κ * (G (j + 1) + G j) := fun j hj => by
      have h := (hstp j (qs j) hj).2
      rw [← hqss] at h
      have htri := euclideanNorm_add_le (qs j) (qs (j + 1) - qs j)
      rw [add_sub_cancel] at htri
      simp only [hQ, hG]
      linarith
    have hDQ : ∀ j ≤ J, Dj j ≤ G j + Q j := fun j _ =>
      div_le_div_add_norm (hrr0 j) (huV (rr j) ((hrr_le j).trans hrtR)) (qs j)
    have hQ0 : Q 0 = 0 := by
      simp [hQ, hqs0, euclideanNorm, euclideanSq, dot]
    have hit := discrete_iteration hκ0 hG0 hD0 haa0 hbb0 hrecG hrecQ hDQ hQ0 hAsum hB hsmall
    have hG00 : G 0 = N rt / rt := by
      simp only [hG, hFq, hqs0, hrr, pow_zero, one_mul, hN]
      congr 2
      funext x
      simp [dot]
    rw [hG00] at hit
    have h1 := hbot (rr jr) hjr1 hjr2 (hrr_le jr)
    have h2 := hit jr hjrJ
    rw [← hΦ] at h2
    calc N r / r ≤ Tbot * Dj jr := h1
      _ ≤ Tbot * (Φ * (2 * (N rt / rt) + 2 * ((1 + c_S) * S + c_H * (R ^ γr * H) + σ))) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
  -- `σ → 0`
  have hfin : N r / r ≤ Tbot * (Φ * (2 * (N rt / rt) +
      2 * ((1 + c_S) * S + c_H * (R ^ γr * H)))) := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < Tbot * Φ * 2 := by positivity
    have := hiter (η / (Tbot * Φ * 2)) (div_pos hη hc)
    have e : Tbot * (Φ * (2 * (N rt / rt) + 2 * ((1 + c_S) * S + c_H * (R ^ γr * H) +
        η / (Tbot * Φ * 2)))) = Tbot * (Φ * (2 * (N rt / rt) +
          2 * ((1 + c_S) * S + c_H * (R ^ γr * H)))) + η := by
      field_simp
      ring
    linarith
  exact hfin

/-- **The choice of `θ`** in the proof of Lemma 3.32: `θ ≤ 1/8` small enough for the contraction
`4 C θ a ≤ 1` (step of the proof of `lemma_3_32_real`). -/
private theorem exists_theta {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 4 * C * θ * a ≤ 1 := by
  refine ⟨min (1 / 8) (1 / (4 * C * a + 1)), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  have h1 : min (1 / 8) (1 / (4 * C * a + 1)) ≤ 1 / (4 * C * a + 1) := min_le_right _ _
  have h2 : 0 ≤ 4 * C * a := by positivity
  have h3 : 0 < min (1 / 8 : ℝ) (1 / (4 * C * a + 1)) := lt_min (by norm_num) (by positivity)
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith

/-- **The choice of `λ`** in the proof of Lemma 3.32: `λ ≥ 1` with `λ^{-α} ≤ η` (step of the proof
of `lemma_3_32_real`). -/
private theorem exists_lam {α η : ℝ} (hα0 : 0 < α) (hη : 0 < η) :
    ∃ lam : ℝ, 1 ≤ lam ∧ lam ^ (-α) ≤ η := by
  refine ⟨max 1 (η ^ (-(1 / α))), le_max_left _ _, ?_⟩
  have h1 : η ^ (-(1 / α)) ≤ max 1 (η ^ (-(1 / α))) := le_max_right _ _
  have h2 : 0 < η ^ (-(1 / α)) := Real.rpow_pos_of_pos hη _
  calc max 1 (η ^ (-(1 / α))) ^ (-α) ≤ (η ^ (-(1 / α))) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos h2 h1 (by linarith)
    _ = η := by
        rw [← Real.rpow_mul hη.le, show -(1 / α) * -α = 1 by field_simp, Real.rpow_one]

/-- **The choice of `ρ_s`** in the proof of Lemma 3.32: `ρ_s ≤ min(a, 1)` with `ρ_s^γ ≤ η` (step of
the proof of `lemma_3_32_real`). -/
private theorem exists_rho_s {a η γ : ℝ} (ha : 0 < a) (hη : 0 < η) (hγ : 0 < γ) :
    ∃ ρs : ℝ, 0 < ρs ∧ ρs ≤ 1 ∧ ρs ≤ a ∧ ρs ^ γ ≤ η := by
  have h0 : 0 < min (min a 1) (η ^ (1 / γ)) :=
    lt_min (lt_min ha one_pos) (Real.rpow_pos_of_pos hη _)
  refine ⟨_, h0, (min_le_left _ _).trans (min_le_right _ _),
    (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  refine (Real.rpow_le_rpow h0.le (min_le_right _ _) hγ.le).trans (le_of_eq ?_)
  rw [← Real.rpow_mul hη.le, one_div_mul_cancel hγ.ne', Real.rpow_one]

/-- **Comparison of normalized norms on two radii** `s ≤ r ≤ t` with `t/s ≤ M`:
`‖f‖_{L̲²(B_r ∩ U)}/r ≤ M (M^d c₀)^{1/2} ‖f‖_{L̲²(B_t ∩ U)}/t` (the volume ratio
`scalarRms_ratio_le`; step of the proof of `lemma_3_32_real`). -/
private theorem div_le_mul_div {U : Set (Vec d)} {δ L : ℝ} {ν : Vec d} (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {s r t M c₀ : ℝ} {f : Vec d → ℝ} (hs : 0 < s) (hsδ : s ≤ δ) (hsr : s ≤ r) (hrt : r ≤ t)
    (hc₀ : c₀ = (2 * (L + 2)) ^ d) (hM : t / s ≤ M)
    (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) t ∩ U))) :
    scalarRms volume (ball (0 : Vec d) r ∩ U) f / r ≤
      M * Real.sqrt (M ^ d * c₀) * (scalarRms volume (ball (0 : Vec d) t ∩ U) f / t) := by
  have ht : 0 < t := by linarith
  have h1 := scalarRms_ratio_le hL hcork hs hsδ hsr hrt hf
  rw [← hc₀] at h1
  have h2 : scalarRms volume (ball (0 : Vec d) r ∩ U) f / r ≤
      scalarRms volume (ball (0 : Vec d) r ∩ U) f / s :=
    div_le_div_of_nonneg_left (scalarRms_nonneg _ _) hs hsr
  have h3 : scalarRms volume (ball (0 : Vec d) r ∩ U) f / s ≤
      (t / s) * Real.sqrt ((t / s) ^ d * c₀) *
        (scalarRms volume (ball (0 : Vec d) t ∩ U) f / t) := by
    rw [div_le_iff₀ hs]
    have e : (t / s) * Real.sqrt ((t / s) ^ d * c₀) *
        (scalarRms volume (ball (0 : Vec d) t ∩ U) f / t) * s =
        Real.sqrt ((t / s) ^ d * c₀) * scalarRms volume (ball (0 : Vec d) t ∩ U) f := by
      field_simp
    rw [e]
    exact h1
  have h4 := mul_sqrt_pow_le (d := d) (div_nonneg ht.le hs.le) hM
    (show (0 : ℝ) ≤ c₀ by rw [hc₀]; exact pow_nonneg (by linarith) _)
  exact h2.trans (h3.trans (mul_le_mul_of_nonneg_right h4
    (div_nonneg (scalarRms_nonneg _ _) ht.le)))

/-- **The constant `C` of Lemma 3.32 at the end of the iteration**:
`T_bot Φ (2 D₀ + 2((1 + c_S) S + c_H Y)) ≤ C n + C S + C Y` when `D₀ ≤ T_top n` (step of the
proof of `lemma_3_32_real`). -/
private theorem final_combine {Tbot Φ Ttop c_S c_H Cf n nrt S Y : ℝ}
    (hCf : Cf = Ttop + Tbot * Φ * 2 * Ttop + Tbot * Φ * 2 * (1 + c_S + c_H))
    (hTΦ : 0 ≤ Tbot * Φ * 2) (hTtop0 : 0 ≤ Ttop) (hc_S0 : 0 ≤ c_S) (hc_H0 : 0 ≤ c_H)
    (hn : 0 ≤ n) (hS0 : 0 ≤ S) (hY : 0 ≤ Y) (hD₀ : nrt ≤ Ttop * n) :
    Tbot * (Φ * (2 * nrt + 2 * ((1 + c_S) * S + c_H * Y))) ≤ Cf * n + Cf * S + Cf * Y := by
  have hCfa : 0 ≤ Tbot * Φ * 2 * Ttop := mul_nonneg hTΦ hTtop0
  have hCfb : 0 ≤ Tbot * Φ * 2 * (1 + c_S + c_H) := mul_nonneg hTΦ (by linarith)
  have h1 : Tbot * (Φ * (2 * nrt)) ≤ Tbot * Φ * 2 * Ttop * n := by
    have := mul_le_mul_of_nonneg_left hD₀ hTΦ
    have e1 : Tbot * (Φ * (2 * nrt)) = Tbot * Φ * 2 * nrt := by ring
    have e2 : Tbot * Φ * 2 * Ttop * n = Tbot * Φ * 2 * (Ttop * n) := by ring
    rw [e1, e2]
    exact this
  have h2 : Tbot * Φ * 2 * Ttop ≤ Cf := by rw [hCf]; linarith
  have h3 : Tbot * Φ * 2 * (1 + c_S) ≤ Cf := by
    have : 0 ≤ Tbot * Φ * 2 * c_H := mul_nonneg hTΦ hc_H0
    rw [hCf]
    linarith
  have h4 : Tbot * Φ * 2 * c_H ≤ Cf := by
    have : 0 ≤ Tbot * Φ * 2 * (1 + c_S) := mul_nonneg hTΦ (by linarith)
    rw [hCf]
    linarith
  have h5 := mul_le_mul_of_nonneg_right h2 hn
  have h6 := mul_le_mul_of_nonneg_right h3 hS0
  have h7 := mul_le_mul_of_nonneg_right h4 hY
  have e : Tbot * (Φ * (2 * nrt + 2 * ((1 + c_S) * S + c_H * Y))) =
      Tbot * (Φ * (2 * nrt)) + Tbot * Φ * 2 * (1 + c_S) * S + Tbot * Φ * 2 * c_H * Y := by ring
  rw [e]
  linarith

/-- **The constant `C` of Lemma 3.32 without iteration**: `T_bot D₀ ≤ C n + C S + C Y` when
`D₀ ≤ T_top n` (step of the proof of `lemma_3_32_real`). -/
private theorem bot_combine {Tbot Φ Ttop c_S c_H Cf n nrt S Y : ℝ}
    (hCf : Cf = Ttop + Tbot * Φ * 2 * Ttop + Tbot * Φ * 2 * (1 + c_S + c_H))
    (hTbot0 : 0 ≤ Tbot) (hΦ2 : 2 ≤ Φ) (hTtop0 : 0 ≤ Ttop) (hc_S0 : 0 ≤ c_S) (hc_H0 : 0 ≤ c_H)
    (hn : 0 ≤ n) (hS0 : 0 ≤ S) (hY : 0 ≤ Y) (hD₀ : nrt ≤ Ttop * n) :
    Tbot * nrt ≤ Cf * n + Cf * S + Cf * Y := by
  have hTΦ : 0 ≤ Tbot * Φ * 2 := by positivity
  have hCfb : 0 ≤ Tbot * Φ * 2 * (1 + c_S + c_H) := mul_nonneg hTΦ (by linarith)
  have hCf0 : 0 ≤ Cf := by rw [hCf]; have := mul_nonneg hTΦ hTtop0; linarith
  have h2 : Tbot * nrt ≤ Tbot * (Ttop * n) := mul_le_mul_of_nonneg_left hD₀ hTbot0
  have h3 : Tbot * Ttop ≤ Cf := by
    have : Tbot * Ttop ≤ Tbot * Φ * 2 * Ttop := by
      have : 0 ≤ Tbot * Ttop := mul_nonneg hTbot0 hTtop0
      have e : Tbot * Φ * 2 * Ttop = (Tbot * Ttop) * (Φ * 2) := by ring
      rw [e]
      exact le_mul_of_one_le_right this (by linarith)
    rw [hCf]
    linarith
  have := mul_le_mul_of_nonneg_right h3 hn
  have : 0 ≤ Cf * S := by positivity
  have : 0 ≤ Cf * Y := by positivity
  have e : Tbot * (Ttop * n) = Tbot * Ttop * n := by ring
  linarith

/-- `1 ≤ m (m^d c)^{1/2}` for `m, c ≥ 1` (the constants `T_top`, `T_bot` of `lemma_3_32_real`). -/
private theorem one_le_mul_sqrt {m c : ℝ} (hm : 1 ≤ m) (hc : 1 ≤ c) :
    1 ≤ m * Real.sqrt (m ^ d * c) := by
  have h1 : 1 ≤ m ^ d * c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) hc
  have h2 : 1 ≤ Real.sqrt (m ^ d * c) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt h1
  exact one_le_mul_of_one_le_of_one_le hm h2

/-- **Lemma 3.32 for radii up to `R₀`, in real numbers** (the `g`-seminorms bounded by `S` and `H`).
There is `C`, depending on `α, K, U, d, Λ` (through Lemma 3.29) and `R₀`, such that (3.137)-(3.138)
for every `r ∈ [Xε, R/2]`, `R ≤ R₀`, give
`r⁻¹ ‖u - g(0)‖_{L̲²(B_r ∩ U)} ≤ C R⁻¹ ‖u - g(0)‖_{L̲²(B_R ∩ U)} + C S + C R^γ H` for
`r ∈ [εX, R]`. Uniform form: `C` depends on `U` only through the constant `C₂` of Lemma 3.29
and the numbers `(δ, L)` of the Lipschitz chart at `0` (`exists_chart_at_zero`), given before
`U`. -/
theorem lemma_3_32_real_uniform {Λ α K : ℝ} {γ : ℝ≥0} (hα0 : 0 < α) (hK : 1 ≤ K)
    (hγ0 : 0 < γ) {C₂ δ L : ℝ} (hC₂ : 0 ≤ C₂) (hδ : 0 < δ) (hL : 0 ≤ L) (R₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Set (Vec d), IsOpen U → (0 : Vec d) ∈ frontier U →
    (∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ R : ℝ, 0 < R → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 R ∩ U) u G →
        HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
          ENNReal.ofReal (⨅ q : Vec d,
              scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
            ENNReal.ofReal (C₂ * θ ^ 2 * ⨅ q : Vec d,
              scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
            ENNReal.ofReal (C₂ * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
              (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
                ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g))) →
    (∃ ν : Vec d, euclideanNorm ν = 1 ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U) ∧
      (∀ x ∈ U, (2 * L + 2) * euclideanNorm x < δ →
        (∀ s : ℝ, 0 < s → s ≤ (2 * L + 1) * euclideanNorm x → s • ν ∈ U) ∧
        (∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ((2 * L + 1) * euclideanNorm x) • ν + μ • x ∈ U) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (2 * L + 1) * euclideanNorm x → x + s • ν ∈ U))) →
    ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ X ε R : ℝ, 1 ≤ X → 0 < ε → 2 * ε * X ≤ R → R ≤ R₀ →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g → ∀ S H : ℝ, 0 ≤ S → 0 ≤ H →
    (∀ y ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g y) ≤ S) →
    holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) ≤ ENNReal.ofReal H →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ U)) →
    (∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x) ≤
          K * (ε / r) ^ α * (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) + r * S)) →
    ∀ r : ℝ, ε * X ≤ r → r ≤ R →
      1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) ≤
        C * (1 / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) + C * S +
          C * (R ^ (γ : ℝ) * H) := by
  -- the constants
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (2 * (L + 2)) ^ d := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨a₂, ha₂⟩ : ∃ c : ℝ, c = Real.sqrt (2 ^ d * c₀) := ⟨_, rfl⟩
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; exact Real.sqrt_nonneg _
  obtain ⟨θ, hθ0, hθ8, hcontr⟩ := exists_theta hC₂ ha₂0
  obtain ⟨τ, hτ⟩ : ∃ c : ℝ, c = θ / 2 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ < 1 := by rw [hτ]; linarith
  obtain ⟨a₁, ha₁⟩ : ∃ c : ℝ, c = Real.sqrt ((1 / θ) ^ d * c₀) := ⟨_, rfl⟩
  have ha₁0 : 0 < a₁ := by rw [ha₁]; exact Real.sqrt_pos.2 (by positivity)
  obtain ⟨a₃, ha₃⟩ : ∃ c : ℝ, c = Real.sqrt ((2 / θ) ^ d * c₀) := ⟨_, rfl⟩
  have ha₃0 : 0 ≤ a₃ := by rw [ha₃]; exact Real.sqrt_nonneg _
  obtain ⟨P, hP⟩ : ∃ c : ℝ, c = C₂ * θ ^ (-(d : ℝ) / 2) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    have := Real.rpow_nonneg hθ0.le (-(d : ℝ) / 2)
    rw [hP]
    positivity
  obtain ⟨B₁, hB₁⟩ : ∃ c : ℝ, c = a₁ + C₂ * θ ^ 2 + P := ⟨_, rfl⟩
  have hB₁0 : 0 < B₁ := by rw [hB₁]; positivity
  obtain ⟨κs, hκs⟩ : ∃ c : ℝ, c = 1 / (8 * (L + 2)) * Real.sqrt ((1 / (8 * (L + 2))) ^ d) :=
    ⟨_, rfl⟩
  have hκs0 : 0 < κs := by
    have : 0 < Real.sqrt ((1 / (8 * (L + 2))) ^ d) := Real.sqrt_pos.2 (by positivity)
    rw [hκs]
    positivity
  obtain ⟨κ, hκ⟩ : ∃ c : ℝ, c = (1 + 2 * a₃ / θ) / κs := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨η₀, hη₀⟩ : ∃ c : ℝ, c = 1 / (4 * (1 + 2 * κ)) := ⟨_, rfl⟩
  have hη₀0 : 0 < η₀ := by rw [hη₀]; positivity
  have hη₀1 : η₀ ≤ 1 / 4 := by
    rw [hη₀]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨μ, hμ⟩ : ∃ c : ℝ, c = τ ^ (-α) := ⟨_, rfl⟩
  have hμ1 : 1 < μ := by
    rw [hμ]
    exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hτ0 hτ1 (by linarith)
  have hK0 : 0 < K := by linarith
  obtain ⟨η₁, hη₁⟩ : ∃ c : ℝ, c = η₀ / 2 * (μ - 1) / (2 / θ * B₁ * K) := ⟨_, rfl⟩
  have hη₁0 : 0 < η₁ := by
    have : 0 < μ - 1 := by linarith
    rw [hη₁]
    positivity
  obtain ⟨lam, hlam1, hlam⟩ := exists_lam hα0 hη₁0
  set γr : ℝ := (γ : ℝ) with hγr
  have hγr0 : 0 < γr := by exact_mod_cast hγ0
  obtain ⟨ν₁, hν₁⟩ : ∃ c : ℝ, c = τ ^ γr := ⟨_, rfl⟩
  have hν₁1 : ν₁ < 1 := by rw [hν₁]; exact Real.rpow_lt_one hτ0.le hτ1 hγr0
  have hν₁0 : 0 ≤ ν₁ := by rw [hν₁]; exact Real.rpow_nonneg hτ0.le _
  have hν0 : 0 < 1 - ν₁ := by linarith
  obtain ⟨η₂, hη₂⟩ : ∃ c : ℝ, c = η₀ / 2 * (1 - ν₁) / (2 / θ * P * a₂ + 1) := ⟨_, rfl⟩
  have hη₂0 : 0 < η₂ := by rw [hη₂]; positivity
  obtain ⟨ρs, hρs0, hρs1, hρsδ, hρsγ⟩ :=
    exists_rho_s (a := δ / (2 * L + 2)) (div_pos hδ (by linarith)) hη₂0 hγr0
  obtain ⟨m, hm⟩ : ∃ c : ℝ, c = lam / τ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm, le_div_iff₀ hτ0]
    linarith
  obtain ⟨mt, hmt⟩ : ∃ c : ℝ, c = max (R₀ / ρs) (2 * L + 4) := ⟨_, rfl⟩
  have hmt1 : 1 ≤ mt := by
    rw [hmt]
    exact (by linarith : (1 : ℝ) ≤ 2 * L + 4).trans (le_max_right _ _)
  obtain ⟨c_S, hc_S⟩ : ∃ c : ℝ, c = 2 / θ * P / (1 - ν₁) * ((4 * L + 3) / 2) := ⟨_, rfl⟩
  obtain ⟨c_H, hc_H⟩ : ∃ c : ℝ, c = 2 / θ * P / (1 - ν₁) / 2 := ⟨_, rfl⟩
  have hc_S0 : 0 ≤ c_S := by rw [hc_S]; positivity
  have hc_H0 : 0 ≤ c_H := by rw [hc_H]; positivity
  obtain ⟨Ttop, hTtop⟩ : ∃ c : ℝ, c = mt * Real.sqrt (mt ^ d * c₀) := ⟨_, rfl⟩
  obtain ⟨Tbot, hTbot⟩ : ∃ c : ℝ, c = m * Real.sqrt (m ^ d * c₀) := ⟨_, rfl⟩
  have hc₀1 : 1 ≤ c₀ := by rw [hc₀]; exact one_le_pow₀ (by linarith)
  have hTtop0 : 0 ≤ Ttop := hTtop ▸ zero_le_one.trans (one_le_mul_sqrt hmt1 hc₀1)
  have hTbot1 : 1 ≤ Tbot := hTbot ▸ one_le_mul_sqrt hm1 hc₀1
  have hTbot0 : 0 ≤ Tbot := by linarith
  obtain ⟨Φ, hΦ⟩ : ∃ c : ℝ, c = 2 * (1 + 2 * κ) := ⟨_, rfl⟩
  have hΦ2 : 2 ≤ Φ := by rw [hΦ]; linarith
  have hΦ0 : 0 ≤ Φ := by linarith
  have hTΦ : 0 ≤ Tbot * Φ * 2 := by positivity
  obtain ⟨Cf, hCf⟩ : ∃ c : ℝ, c = Ttop + Tbot * Φ * 2 * Ttop + Tbot * Φ * 2 * (1 + c_S + c_H) :=
    ⟨_, rfl⟩
  have hCfa : 0 ≤ Tbot * Φ * 2 * Ttop := mul_nonneg hTΦ hTtop0
  have hCfb : 0 ≤ Tbot * Φ * 2 * (1 + c_S + c_H) := mul_nonneg hTΦ (by linarith)
  have hCf0 : 0 ≤ Cf := by rw [hCf]; linarith
  refine ⟨Cf, hCf0, fun U hUo h0 h29 hch => ?_⟩
  obtain ⟨ν, hν, hcork, hpath⟩ := hch
  intro A hsym hA X ε R hX hε hR2 hRR₀ g hg S H hS0 hH0 hS hH u hu hyp r hr1 hr2
  have hεX : 0 < ε * X := by positivity
  have hR : 0 < R := by
    have : 0 < 2 * ε * X := by positivity
    linarith
  have hr0 : 0 < r := lt_of_lt_of_le hεX hr1
  have hS' : ∀ y ∈ closure (ball (0 : Vec d) R ∩ U), euclideanNorm (gradient g y) ≤ S :=
    fun y hy => euclideanNorm_gradient_le_of_mem_closure hg hS hy
  have h0c : (0 : Vec d) ∈ closure (ball (0 : Vec d) R ∩ U) :=
    (isOpen_ball 0 R).inter_closure ⟨mem_ball_self 0 hR, frontier_subset_closure h0⟩
  set N : ℝ → ℝ := fun t => scalarRms volume (ball (0 : Vec d) t ∩ U) (fun x => u x - g 0)
    with hN
  have hN0 : ∀ t, 0 ≤ N t := fun t => scalarRms_nonneg _ _
  have huV : ∀ t, t ≤ R → MemLp u 2 (volume.restrict (ball (0 : Vec d) t ∩ U)) := fun t ht =>
    hu.mono_measure (Measure.restrict_mono
      (inter_subset_inter_left _ (ball_zero_subset_ball_zero ht)) le_rfl)
  have hmemN : ∀ t, t ≤ R → MemLp (fun x => u x - g 0) 2
      (volume.restrict (ball (0 : Vec d) t ∩ U)) := fun t ht =>
    msub (huV t ht) (memLp_const_inter t (g 0))
  -- the top radius
  obtain ⟨rt, hrt⟩ : ∃ c : ℝ, c = min ρs (R / (2 * L + 4)) := ⟨_, rfl⟩
  have hrt0 : 0 < rt := by rw [hrt]; exact lt_min hρs0 (by positivity)
  have hrtρs : rt ≤ ρs := by rw [hrt]; exact min_le_left _ _
  have hrtR4 : rt ≤ R / (2 * L + 4) := by rw [hrt]; exact min_le_right _ _
  have hR4 : R / (2 * L + 4) ≤ R / 4 := div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
  have hrtR : rt ≤ R := by linarith
  have hδ' : δ / (2 * L + 2) ≤ δ := div_le_self hδ.le (by linarith)
  have hrtδ : rt ≤ δ := hrtρs.trans (hρsδ.trans hδ')
  have hrt1 : rt ≤ 1 := hrtρs.trans hρs1
  have hRrt : R / rt ≤ mt := by
    rcases min_cases ρs (R / (2 * L + 4)) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hrt, h]
      rw [hmt]
      exact (div_le_div_of_nonneg_right hRR₀ hρs0.le).trans (le_max_left _ _)
    · rw [hrt, h, div_div_cancel₀ hR.ne', hmt]
      exact le_max_right _ _
  -- the bound above `rt`
  have htop : ∀ t, rt ≤ t → t ≤ R → N t / t ≤ Ttop * (1 / R * N R) := fun t ht1 ht2 => by
    rw [hTtop, one_div_mul_eq_div]
    exact div_le_mul_div hL hcork hrt0 hrtδ ht1 ht2 hc₀ hRrt (hmemN R le_rfl)
  have hgoal_of : ∀ Y : ℝ, N r / r ≤ Y → Y ≤ Cf * (1 / R * N R) + Cf * S + Cf * (R ^ γr * H) →
      1 / r * N r ≤ Cf * (1 / R * N R) + Cf * S + Cf * (R ^ γr * H) := fun Y h1 h2 => by
    rw [one_div_mul_eq_div]
    exact h1.trans h2
  have hRγ : 0 ≤ R ^ γr := Real.rpow_nonneg hR.le _
  have hNR : 0 ≤ 1 / R * N R := by have := hN0 R; positivity
  rcases le_or_gt rt r with hrrt | hrrt
  · -- `r ≥ rt`
    refine hgoal_of _ (htop r hrrt hr2) ?_
    have h1 : Ttop ≤ Cf := by rw [hCf]; linarith
    have := mul_le_mul_of_nonneg_right h1 hNR
    have : 0 ≤ Cf * S := by positivity
    have : 0 ≤ Cf * (R ^ γr * H) := by positivity
    linarith
  -- `r < rt`: the comparison with a larger radius `t ≤ m r`
  have hbot : ∀ t, r ≤ t → t ≤ m * r → t ≤ rt → N r / r ≤ Tbot * (N t / t) :=
    fun t ht1 ht2 ht3 => by
      rw [hTbot]
      exact div_le_mul_div hL hcork hr0 (by linarith) le_rfl ht1 hc₀
        (by rw [div_le_iff₀ hr0]; exact ht2) (hmemN t (ht3.trans hrtR))
  have hD₀ : N rt / rt ≤ Ttop * (1 / R * N R) := htop rt le_rfl hrtR
  rcases lt_or_ge rt (lam * ε * X) with hsmall | hlarge
  · -- no iteration: `rt < λ ε X ≤ λ r`
    have h1 : rt ≤ m * r := by
      have : lam * ε * X ≤ lam * r := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hr1 (by linarith)
      have h2 : lam * r ≤ m * r := by
        refine mul_le_mul_of_nonneg_right ?_ hr0.le
        rw [hm, le_div_iff₀ hτ0]
        exact mul_le_of_le_one_right (by linarith) hτ1.le
      linarith
    refine hgoal_of _ (hbot rt hrrt.le h1 le_rfl) ?_
    exact bot_combine hCf hTbot0 hΦ2 hTtop0 hc_S0 hc_H0 hNR hS0 (mul_nonneg hRγ hH0) hD₀
  have hfin := iteration (N := N) rfl (h29 := h29) hC₂ hsym hA hUo hL hν hcork hpath hg hS' h0c hu
    huV hyp hH hS0 hH0 hγ0 hX hε hεX hr0 hr1 hrrt hK0 hα0 hθ0 hθ8 hτ hτ0 hτ1 hc₀ ha₂ ha₁ ha₃ hP
    hP0 hB₁ hB₁0 ha₂0 hκs hκ hκ0 hcontr hη₀ hη₀1 hμ hμ1 hη₁ hlam hlam1 hν₁ hν0 hη₂ hρsγ hρsδ hm
    hc_S hc_H hΦ hTbot1 hrt0 hrtρs hrtR4 hrtR hrt1 hlarge hbot
  refine hgoal_of _ hfin ?_
  exact final_combine hCf hTΦ hTtop0 hc_S0 hc_H0 hNR hS0 (mul_nonneg hRγ hH0) hD₀

/-- **Lemma 3.32 for radii up to `R₀`, in real numbers** (`lemma_3_32_real_uniform` with Lemma 3.29
and the Lipschitz chart of `U` at `0`). -/
theorem lemma_3_32_real (h329 : lemma_3_29_statement) {Λ α K : ℝ} {γ : ℝ≥0}
    {U : Set (Vec d)} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hα0 : 0 < α) (hK : 1 ≤ K)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U)
    (h0 : (0 : Vec d) ∈ frontier U) (R₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ X ε R : ℝ, 1 ≤ X → 0 < ε → 2 * ε * X ≤ R → R ≤ R₀ →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g → ∀ S H : ℝ, 0 ≤ S → 0 ≤ H →
    (∀ y ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g y) ≤ S) →
    holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) ≤ ENNReal.ofReal H →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ U)) →
    (∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x) ≤
          K * (ε / r) ^ α * (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) + r * S)) →
    ∀ r : ℝ, ε * X ≤ r → r ≤ R →
      1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) ≤
        C * (1 / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) + C * S +
          C * (R ^ (γ : ℝ) * H) := by
  obtain ⟨C₂, hC₂, h29⟩ := h329 d Λ γ U hd hΛ hγ0 hγ1 hU hUb h0
  obtain ⟨δ, L, ν, hδ, hL, hν, hcork, hpath⟩ := exists_chart_at_zero hU h0
  obtain ⟨C, hC, h⟩ := lemma_3_32_real_uniform (d := d) (Λ := Λ) hα0 hK hγ0 hC₂ hδ hL R₀
  exact ⟨C, hC, h U hU.1 h0 h29 ⟨ν, hν, hcork, hpath⟩⟩

/-- **From the real form to the form (3.139)**: the `g`-seminorms in `ℝ≥0∞`; if they are finite,
the real bound with `S = sup |∇g|` and `H = [∇g]_{C^{0,γ}}` gives (3.139) with `C + 1`. -/
theorem ennreal_of_real {α K C X ε R : ℝ} {γ : ℝ≥0} {U : Set (Vec d)} {A : Mat d}
    {g u : Vec d → ℝ} (hC : 0 ≤ C) (hK : 1 ≤ K) (hε : 0 < ε) (hX : 1 ≤ X) (hR : 0 < R)
    (hg : ContDiff ℝ 1 g)
    (hmain : ∀ S H : ℝ, 0 ≤ S → 0 ≤ H →
      (∀ y ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g y) ≤ S) →
      holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) ≤ ENNReal.ofReal H →
      (∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x) ≤
          K * (ε / r) ^ α * (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) + r * S)) →
      ∀ r : ℝ, ε * X ≤ r → r ≤ R →
        1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) ≤
          C * (1 / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) + C * S +
            C * (R ^ (γ : ℝ) * H))
    (hyp : ∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x)) ≤
          ENNReal.ofReal (K * (ε / r) ^ α) *
            (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) +
              ENNReal.ofReal r *
                ⨆ x ∈ ball (0 : Vec d) r ∩ frontier U,
                  ENNReal.ofReal (euclideanNorm (gradient g x))))
    (r : ℝ) (hr1 : ε * X ≤ r) (hr2 : r ≤ R) :
    ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) ≤
      ENNReal.ofReal ((C + 1) / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) +
      ENNReal.ofReal ((C + 1) * R ^ (γ : ℝ)) * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) +
      ENNReal.ofReal (C + 1) *
        ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x)) := by
  have hC1 : 0 < C + 1 := by linarith
  have hRγ : 0 < R ^ (γ : ℝ) := Real.rpow_pos_of_pos hR _
  set Hs := holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) with hHs
  set Ss := ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x)) with hSs
  by_cases hHt : Hs = ⊤
  · have h : ENNReal.ofReal ((C + 1) * R ^ (γ : ℝ)) * Hs = ⊤ := by
      rw [hHt]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [h, add_top, top_add]
    exact le_top
  by_cases hSt : Ss = ⊤
  · have h : ENNReal.ofReal (C + 1) * Ss = ⊤ := by
      rw [hSt]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.2 hC1).ne'
    rw [h, add_top]
    exact le_top
  set H := Hs.toReal with hH
  set S := Ss.toReal with hS
  have hSb : ∀ y ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g y) ≤ S := fun y hy =>
    (ENNReal.ofReal_le_iff_le_toReal hSt).1
      (le_iSup₂ (f := fun x (_ : x ∈ ball (0 : Vec d) R ∩ U) =>
        ENNReal.ofReal (euclideanNorm (gradient g x))) y hy)
  have hHb : Hs ≤ ENNReal.ofReal H := by rw [hH, ENNReal.ofReal_toReal hHt]
  have hyp' : ∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
      H1 (ball 0 (r / 2) ∩ U) w W ∧
      HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
        (fun x => W x - gradient g x) ∧
      scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x) ≤
        K * (ε / r) ^ α * (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0) + r * S) := by
    intro r' h1 h2
    have hr' : 0 < r' := lt_of_lt_of_le (mul_pos (by linarith) hε) h1
    obtain ⟨w, W, ha, hb, hc, he⟩ := hyp r' h1 h2
    refine ⟨w, W, ha, hb, hc, ?_⟩
    have hsup : (⨆ x ∈ ball (0 : Vec d) r' ∩ frontier U,
        ENNReal.ofReal (euclideanNorm (gradient g x))) ≤ ENNReal.ofReal S := by
      refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
      have hxR : x ∈ ball (0 : Vec d) R := ball_zero_subset_ball_zero (by linarith) hx.1
      exact euclideanNorm_gradient_le_of_mem_closure hg hSb
        ((isOpen_ball 0 R).inter_closure ⟨hxR, frontier_subset_closure hx.2⟩)
    have hk : 0 ≤ K * (ε / r') ^ α := by
      have := Real.rpow_nonneg (div_nonneg hε.le hr'.le) α
      have : 0 ≤ K := by linarith
      positivity
    have hN := scalarRms_nonneg (ball (0 : Vec d) r' ∩ U) (fun x => u x - g 0)
    have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
    have h3 : ENNReal.ofReal (scalarRms volume (ball 0 (r' / 2) ∩ U) (fun x => u x - w x)) ≤
        ENNReal.ofReal (K * (ε / r') ^ α) *
          (ENNReal.ofReal (scalarRms volume (ball 0 r' ∩ U) (fun x => u x - g 0)) +
            ENNReal.ofReal r' * ENNReal.ofReal S) := he.trans (by gcongr)
    rw [← ENNReal.ofReal_mul hr'.le, ← ENNReal.ofReal_add hN (by positivity),
      ← ENNReal.ofReal_mul hk] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have hmain' := hmain S H ENNReal.toReal_nonneg ENNReal.toReal_nonneg hSb hHb hyp' r hr1 hr2
  have hNR := scalarRms_nonneg (ball (0 : Vec d) R ∩ U) (fun x => u x - g 0)
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have hSs : Ss = ENNReal.ofReal S := (ENNReal.ofReal_toReal hSt).symm
  have hHs' : Hs = ENNReal.ofReal H := (ENNReal.ofReal_toReal hHt).symm
  rw [hSs, hHs', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC1.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hmain'.trans ?_)
  have e1 : (C + 1) / R * scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g 0) =
      (C + 1) * (1 / R * scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g 0)) := by
    ring
  rw [e1]
  have h1 : 0 ≤ 1 / R * scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g 0) := by
    positivity
  have h2 : 0 ≤ R ^ (γ : ℝ) * H := by positivity
  nlinarith

/-- **Lemma 3.32 for radii `R ≤ R₀`** ((3.137)-(3.139), the constant `C` depending also on `R₀`),
from Lemma 3.29. This is the printed proof; the print's last step "From this (3.114) follows easily"
covers the radii `R` up to a scale of `U` (the range `R → ∞` is not covered by this statement).

Departure from the printed proof (erratum E-3.29-gnorm): the seminorms of `∇g` in
(3.139) are taken on `B_R ∩ U`, as in (3.114), not on `∂B_R ∩ U`. -/
theorem lemma_3_32_le (h329 : lemma_3_29_statement) {Λ α K : ℝ} {γ : ℝ≥0} {U : Set (Vec d)}
    (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hα0 : 0 < α) (hK : 1 ≤ K) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U) (h0 : (0 : Vec d) ∈ frontier U)
    (R₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ X ε R : ℝ, 1 ≤ X → 0 < ε → 2 * ε * X ≤ R → R ≤ R₀ →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ U)) →
    (∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x)) ≤
          ENNReal.ofReal (K * (ε / r) ^ α) *
            (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) +
              ENNReal.ofReal r *
                ⨆ x ∈ ball (0 : Vec d) r ∩ frontier U,
                  ENNReal.ofReal (euclideanNorm (gradient g x)))) →
    ∀ r : ℝ, ε * X ≤ r → r ≤ R →
      ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) ≤
        ENNReal.ofReal (C / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) +
        ENNReal.ofReal (C * R ^ (γ : ℝ)) * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) +
        ENNReal.ofReal C *
          ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x)) := by
  obtain ⟨C, hC, hmain⟩ := lemma_3_32_real h329 hd hΛ hα0 hK hγ0 hγ1 hU hUb h0 R₀
  refine ⟨C + 1, by linarith, ?_⟩
  intro A hsym hA X ε R hX hε hR2 hRR₀ g hg u hu hyp r hr1 hr2
  have hR : 0 < R := by nlinarith
  exact ennreal_of_real hC hK hε hX hR hg
    (fun S H hS0 hH0 hSb hHb hyp' => hmain A hsym hA X ε R hX hε hR2 hRR₀ g hg S H hS0 hH0 hSb
      hHb u hu hyp') hyp r hr1 hr2

end Main

end Lemma332

end QSH
