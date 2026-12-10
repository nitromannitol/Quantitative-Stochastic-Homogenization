import QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoliLemma

/-!
# Bounded Lipschitz domains have boundary density

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, after (C.13): "The assumption that `U` is Lipschitz ensures that `κ_U < ∞`." The part of
`κ_U` used by Lemma C.8 and Corollary C.9 is the interior and exterior density of `U` at its
boundary, `HasBoundaryDensity`.

For a bounded Lipschitz domain `U` (Definition B.1) and every scale `R₀` there is `c ∈ (0, 1]` with
`c |B_r| ≤ |B_r(z) ∩ U|` and `c |B_r| ≤ |B_r(z) \ U|` for `z ∈ ∂U` and `0 < r ≤ R₀`
(`hasBoundaryDensity_of_isLipschitzDomain`). In a chart `U ∩ N = {γ(y') < y_i}` with `γ`
`L`-Lipschitz and `z ∈ ∂U`, so that `y_i = γ(y')` at `z`, the balls of radius `r/(2(L+2))` centered at
`z ± (r/2) ν`, `ν = Qᵀ e_i`, lie in `B_r(z) ∩ U` and in `B_r(z) \ U` (`ball_subset_of_chart`); the
charts at finitely many points cover the compact set `∂U`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Matrix Topology

noncomputable section

namespace QSH

variable {d : ℕ}

namespace LipschitzChart

theorem euclideanNorm_mulVec_of_mem_orthogonalGroup {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) :
    euclideanNorm (Q *ᵥ v) = euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  change (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ, Matrix.vecMul_one]

/-- **Two balls in a chart.** Let `U ∩ N = {x ∈ N : γ(y') < y_i}` with `y = Qx`, `Q` orthogonal and
`γ` `L`-Lipschitz on a set containing the horizontal coordinates of `N`, let `z` satisfy `y_i = γ(y')` and `B_ρ(z) ⊆ N`, and let `ν = Qᵀ e_i`. The balls of
radius `ρ/(2(L+2))` centered at `z + (ρ/2) ν` and at `z - (ρ/2) ν` lie in `B_ρ(z) ∩ U` and in
`B_ρ(z) \ U`. -/
theorem ball_subset_of_chart {U N : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {L : ℝ≥0}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hγ : LipschitzOnWith L γ W)
    (hNW : MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W)
    (hUN : U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {z : Vec d} (hz : (Q *ᵥ z) i = γ (coordsExcept i (Q *ᵥ z))) {ρ : ℝ} (hρ : 0 < ρ)
    (hzN : ball z ρ ⊆ N) :
    ball (z + (ρ / 2) • (Qᵀ *ᵥ Pi.single i 1)) (ρ / (2 * (L + 2))) ⊆ ball z ρ ∩ U ∧
      ball (z - (ρ / 2) • (Qᵀ *ᵥ Pi.single i 1)) (ρ / (2 * (L + 2))) ⊆ ball z ρ \ U := by
  set ν : Vec d := Qᵀ *ᵥ Pi.single i 1 with hνdef
  set s : ℝ := ρ / (2 * (L + 2)) with hsdef
  have hL : (0 : ℝ) ≤ L := L.2
  have hs : 0 < s := by positivity
  have hsρ : (L + 1) * s < ρ / 2 := by
    rw [hsdef, mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hs4 : s ≤ ρ / 2 := by nlinarith
  have hQν : Q *ᵥ ν = Pi.single i 1 := mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _
  have hν : euclideanNorm ν = 1 := by
    rw [← euclideanNorm_mulVec_of_mem_orthogonalGroup hQ, hQν]
    exact euclideanNorm_unitVector_eq_one_of_coord i
  have hsub : ∀ σ : ℝ, |σ| = 1 → ball (z + (ρ / 2 * σ) • ν) s ⊆ ball z ρ := fun σ hσ => by
    refine ball_subset_ball_of_norm ?_
    rw [add_sub_cancel_left, euclideanNorm_smul_abs, hν, abs_mul, hσ,
      abs_of_pos (by positivity : 0 < ρ / 2)]
    linarith
  have hcoord : ∀ σ : ℝ, ∀ w ∈ ball (z + (ρ / 2 * σ) • ν) s,
      |(Q *ᵥ w) i - ((Q *ᵥ z) i + ρ / 2 * σ)| < s ∧
        ‖coordsExcept i (Q *ᵥ w) - coordsExcept i (Q *ᵥ z)‖ ≤ s := fun σ w hw => by
    have hw' : euclideanNorm (w - (z + (ρ / 2 * σ) • ν)) < s := hw
    rw [← euclideanNorm_mulVec_of_mem_orthogonalGroup hQ, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_smul, hQν] at hw'
    refine ⟨?_, ?_⟩
    · have := (abs_apply_le_euclideanNorm _ i).trans_lt hw'
      simpa [Pi.single_apply] using this
    · refine (pi_norm_le_iff_of_nonneg hs.le).2 fun j => ?_
      have := (abs_apply_le_euclideanNorm _ j.1).trans_lt hw'
      rw [Real.norm_eq_abs]
      simpa [coordsExcept, Pi.single_apply, j.2] using this.le
  have hlip : ∀ w ∈ ball z ρ, |γ (coordsExcept i (Q *ᵥ w)) - γ (coordsExcept i (Q *ᵥ z))| ≤
      L * ‖coordsExcept i (Q *ᵥ w) - coordsExcept i (Q *ᵥ z)‖ := fun w hw => by
    have := hγ.dist_le_mul _ (hNW (hzN hw)) _ (hNW (hzN (QSH.mem_ball_self z hρ)))
    rwa [Real.dist_eq, dist_eq_norm] at this
  constructor
  · intro w hw
    have hw1 : w ∈ ball (z + (ρ / 2 * 1) • ν) s := by rwa [mul_one]
    have hwρ := hsub 1 (by simp) hw1
    obtain ⟨h1, h2⟩ := hcoord 1 w hw1
    have h3 := hlip w hwρ
    rw [abs_lt] at h1
    rw [abs_le] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hL
    refine ⟨hwρ, ?_⟩
    have : w ∈ U ∩ N := by
      rw [hUN]
      refine ⟨hzN hwρ, ?_⟩
      linarith
    exact this.1
  · intro w hw
    have hw1 : w ∈ ball (z + (ρ / 2 * (-1)) • ν) s := by
      rwa [mul_neg_one, neg_smul, ← sub_eq_add_neg]
    have hwρ := hsub (-1) (by simp) hw1
    obtain ⟨h1, h2⟩ := hcoord (-1) w hw1
    have h3 := hlip w hwρ
    rw [abs_lt] at h1
    rw [abs_le] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hL
    refine ⟨hwρ, fun hwU => ?_⟩
    have : w ∈ U ∩ N := ⟨hwU, hzN hwρ⟩
    rw [hUN] at this
    have h5 := this.2
    linarith

/-- **Local boundary density.** Near each point `x ∈ ∂U` of a Lipschitz domain there are `r > 0`
and `c > 0` with `c |B_ρ| ≤ |B_ρ(z) ∩ U|` and `c |B_ρ| ≤ |B_ρ(z) \ U|` for `z ∈ ∂U ∩ B_r(x)` and
`0 < ρ ≤ r`.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `exists_local_density`. -/
theorem exists_local_density_of_isLipschitzOpenSet {U : Set (Vec d)} (hU : IsCkAlphaOpenSet 0 1 U)
    {x : Vec d}
    (hx : x ∈ frontier U) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ z ∈ frontier U, z ∈ ball x r → ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      c * volume.real (ball z ρ) ≤ volume.real (ball z ρ ∩ U) ∧
        c * volume.real (ball z ρ) ≤ volume.real (ball z ρ \ U) := by
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, hNW, hγ, hUN⟩ := hU.2 x hx
  obtain ⟨L, hL⟩ := isCkAlphaOn_zero_one_iff.1 hγ
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hNo x hxN
  have hgraph := frontier_inter_eq_graph_of_continuousOn hU.1 hNo hQ hγ.1.continuousOn hNW hUN
  set c : ℝ := (1 / (2 * ((L : ℝ) + 2))) ^ d with hcdef
  have hL0 : (0 : ℝ) ≤ L := L.2
  refine ⟨ε / 2, c, by linarith, by positivity, fun z hz hzx ρ hρ hρr => ?_⟩
  have hzx' : euclideanNorm (z - x) < ε / 2 := hzx
  have hzN : ball z ρ ⊆ N := fun w hw => by
    have hw' : euclideanNorm (w - z) < ρ := hw
    refine hεN ?_
    rw [Metric.mem_ball, dist_eq_norm]
    refine (norm_le_euclideanNorm _).trans_lt ?_
    have := euclideanNorm_add_le (w - z) (z - x)
    rw [show w - z + (z - x) = w - x by abel] at this
    linarith
  have hzg : z ∈ frontier U ∩ N := ⟨hz, hzN (QSH.mem_ball_self z hρ)⟩
  rw [hgraph] at hzg
  obtain ⟨hin, hout⟩ := ball_subset_of_chart hQ hL hNW hUN hzg.2 hρ hzN
  have hs : 0 < ρ / (2 * ((L : ℝ) + 2)) := by positivity
  have hvol : ∀ y : Vec d, volume.real (ball y (ρ / (2 * ((L : ℝ) + 2)))) =
      c * volume.real (ball z ρ) := fun y => by
    rw [volume_real_ball_eq_unit y hs, volume_real_ball_eq_unit z hρ, hcdef, div_eq_mul_one_div ρ, mul_pow]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hvol (z + (ρ / 2) • (Qᵀ *ᵥ Pi.single i 1))]
    exact measureReal_mono hin
      (ne_top_of_le_ne_top (volume_ball_ne_top' z ρ) (measure_mono inter_subset_left))
  · rw [← hvol (z - (ρ / 2) • (Qᵀ *ᵥ Pi.single i 1))]
    exact measureReal_mono hout
      (ne_top_of_le_ne_top (volume_ball_ne_top' z ρ) (measure_mono sdiff_subset))

/-- `exists_local_density_of_isLipschitzOpenSet` for a Lipschitz domain (Definition B.1). -/
theorem exists_local_density {U : Set (Vec d)} (hU : IsLipschitzDomain U) {x : Vec d}
    (hx : x ∈ frontier U) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ z ∈ frontier U, z ∈ ball x r → ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      c * volume.real (ball z ρ) ≤ volume.real (ball z ρ ∩ U) ∧
        c * volume.real (ball z ρ) ≤ volume.real (ball z ρ \ U) :=
  exists_local_density_of_isLipschitzOpenSet (IsCkAlphaDomain.isCkAlphaOpenSet hU) hx

/-- Local boundary density up to an arbitrary scale `R₀`, from the density up to `r`.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `exists_local_density_le`. -/
theorem exists_local_density_le_of_isLipschitzOpenSet {U : Set (Vec d)}
    (hU : IsCkAlphaOpenSet 0 1 U) (R₀ : ℝ) {x : Vec d}
    (hx : x ∈ frontier U) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ z ∈ frontier U, z ∈ ball x r → ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
      c * volume.real (ball z ρ) ≤ volume.real (ball z ρ ∩ U) ∧
        c * volume.real (ball z ρ) ≤ volume.real (ball z ρ \ U) := by
  obtain ⟨r, c, hr, hc, h⟩ := exists_local_density_of_isLipschitzOpenSet hU hx
  set M := max r R₀ with hM
  have hMr : r ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le hr hMr
  refine ⟨r, c * (r / M) ^ d, hr, by positivity, fun z hz hzx ρ hρ hρR => ?_⟩
  have hfac : (r / M) ^ d ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hMpos).2 hMr)
  rcases le_or_gt ρ r with hρr | hρr
  · obtain ⟨h1, h2⟩ := h z hz hzx ρ hρ hρr
    have hB : 0 ≤ volume.real (ball z ρ) := measureReal_nonneg
    have hcc : c * (r / M) ^ d ≤ c := by simpa using mul_le_mul_of_nonneg_left hfac hc.le
    exact ⟨(mul_le_mul_of_nonneg_right hcc hB).trans h1, (mul_le_mul_of_nonneg_right hcc hB).trans h2⟩
  · obtain ⟨h1, h2⟩ := h z hz hzx r hr le_rfl
    have hρM : ρ ≤ M := hρR.trans (le_max_right _ _)
    have hsub : ball z r ⊆ ball z ρ := ball_subset_ball_of_norm (by
      simp only [sub_self, euclideanNorm, euclideanSq, dot, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, Real.sqrt_zero, zero_add]; exact hρr.le)
    have hω : 0 ≤ (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ENNReal.toReal_nonneg
    have hcmp : c * (r / M) ^ d * volume.real (ball z ρ) ≤ c * volume.real (ball z r) := by
      rw [volume_real_ball_eq_unit z hρ, volume_real_ball_eq_unit z hr]
      have : (r / M) ^ d * ρ ^ d ≤ r ^ d := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
        exact mul_le_mul_of_nonneg_left hρM hr.le
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hω) hc.le
      calc c * (r / M) ^ d * (ρ ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal)
          = c * ((r / M) ^ d * ρ ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal) := by
            ring
        _ ≤ _ := h3
    constructor
    · refine hcmp.trans (h1.trans (measureReal_mono (inter_subset_inter_left _ hsub)
        (ne_top_of_le_ne_top (volume_ball_ne_top' z ρ) (measure_mono inter_subset_left))))
    · refine hcmp.trans (h2.trans (measureReal_mono (sdiff_subset_sdiff_left hsub)
        (ne_top_of_le_ne_top (volume_ball_ne_top' z ρ) (measure_mono sdiff_subset))))

/-- `exists_local_density_le_of_isLipschitzOpenSet` for a Lipschitz domain (Definition B.1). -/
theorem exists_local_density_le {U : Set (Vec d)} (hU : IsLipschitzDomain U) (R₀ : ℝ) {x : Vec d}
    (hx : x ∈ frontier U) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ z ∈ frontier U, z ∈ ball x r → ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
      c * volume.real (ball z ρ) ≤ volume.real (ball z ρ ∩ U) ∧
        c * volume.real (ball z ρ) ≤ volume.real (ball z ρ \ U) :=
  exists_local_density_le_of_isLipschitzOpenSet (IsCkAlphaDomain.isCkAlphaOpenSet hU) R₀ hx

end LipschitzChart

open LipschitzChart in
/-- **Bounded Lipschitz domains have boundary density.** For a bounded Lipschitz domain `U`
(Definition B.1) and every `R₀` there is `c ∈ (0, 1]` with `c |B_r| ≤ |B_r(z) ∩ U|` and
`c |B_r| ≤ |B_r(z) \ U|` for every `z ∈ ∂U` and `0 < r ≤ R₀`. This is the finiteness of the
boundary part of `κ_U` in (C.13), which the book attributes to `U` being Lipschitz.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `hasBoundaryDensity_of_isLipschitzDomain`. -/
theorem hasBoundaryDensity_of_isLipschitzOpenSet {U : Set (Vec d)} (hU : IsCkAlphaOpenSet 0 1 U)
    (hUb : Bornology.IsBounded U) (R₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ HasBoundaryDensity U c R₀ := by
  have hK : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure)
  choose! r c hr hc hloc using fun x (hx : x ∈ frontier U) =>
      exists_local_density_le_of_isLipschitzOpenSet hU R₀ hx
  obtain ⟨t, htU, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx =>
    (isOpen_ball x (r x)).mem_nhds (QSH.mem_ball_self x (hr x hx))
  by_cases ht : t.Nonempty
  · set c₀ := t.inf' ht c with hc₀
    have hc₀pos : 0 < c₀ := (Finset.lt_inf'_iff ht).2 fun x hx => hc x (htU x hx)
    refine ⟨min c₀ 1, lt_min hc₀pos one_pos, min_le_right _ _, fun z hz ρ hρ hρR => ?_⟩
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hcov hz)
    obtain ⟨h1, h2⟩ := hloc x (htU x hxt) z hz hzx ρ hρ hρR
    have hle : min c₀ 1 ≤ c x := (min_le_left _ _).trans (Finset.inf'_le c hxt)
    have hB : 0 ≤ volume.real (ball z ρ) := measureReal_nonneg
    exact ⟨(mul_le_mul_of_nonneg_right hle hB).trans h1,
      (mul_le_mul_of_nonneg_right hle hB).trans h2⟩
  · refine ⟨1, one_pos, le_rfl, fun z hz => ?_⟩
    obtain ⟨x, hxt, -⟩ := mem_iUnion₂.1 (hcov hz)
    exact absurd ⟨x, hxt⟩ ht

/-- `hasBoundaryDensity_of_isLipschitzOpenSet` for a Lipschitz domain (Definition B.1). -/
theorem hasBoundaryDensity_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (R₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ HasBoundaryDensity U c R₀ :=
  hasBoundaryDensity_of_isLipschitzOpenSet (IsCkAlphaDomain.isCkAlphaOpenSet hU) hUb R₀

end QSH
