import QuantitativeStochasticHomogenization.Ch06.Sec04.LayerFacts
import QuantitativeStochasticHomogenization.Ch06.Sec03.Theorem611Final
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma613Final
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Identity
import QuantitativeStochasticHomogenization.Ch06.Sec04.LayerHolder

/-!
# Section 6.4: Proposition 6.18 (Dirichlet boundary layer estimate)

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, Proposition 6.18 and its proof.

`proposition_6_18 : proposition_6_18_statement`.

The proof is that of the book, with the corrections recorded in `proposition_6_18_statement`.
Write `m = α ∧ 1/2`, `R = R(ε)` and `q = (p + 2)/2`. With the explicit weak gradient `Dw` of the
two-scale expansion (`twoScaleExpansionGradient`) the pointwise bound

`|∇u^ε| ≤ |∇u| + ∑_k (|ζ_ε ∗ ∂_k u| |∇φ_{e_k}(·/ε)| + ε |φ^ε_{e_k}| |∇(ζ_ε ∗ ∂_k u)|)
  + ∑_i |(∇u^ε - Dw)_i|`

holds everywhere, and the four groups of terms are bounded on `U \ U_r ⊆ L = {dist(·, ∂U) < 2r}`:

* the last one by Theorem 6.11, `‖∇u^ε - Dw‖_{L²(U)} ≤ C X_ε ‖u‖ ≤ C r^m R^{-m} X_ε ‖u‖`;
* `‖∇u‖_{L²(U \ U_r)} ≤ C r^m ‖u‖` by Lemma 6.14 (`q = 2`, `β = m`);
* the term with `∇φ` (Step 2, (6.68) as corrected, erratum E-d) by Jensen
  `(ζ_ε ∗ g)² ≤ ζ_ε ∗ g²`, Fubini and Hölder with `‖g‖²_{L^q}` and
  `‖ζ_ε ∗ (1_L |∇φ(·/ε)|²)‖_{L^{q/(q-2)}}` (`LayerHolder.lean`), the last norm compared with the
  lattice norm of the statement, and Lemma 6.14 with `(p, q)` and `β = α ∧ 1/q` (for `p = ∞`,
  `q = ∞` and the trivial bound): `r^{1/2 - 1/q + β} ≤ r^m`;
* the term with `φ^ε` by (6.34) of Lemma 6.9 with the exponent `p`:
  `ε^α r^{1/2 - 1/p} ≤ 2 ε^{α ∧ (1/2 - 1/p)} r^m`, since `ε ≤ 2R ≤ 2r`.

Radii: Lemma 6.14 is applied up to radius `5` (`exists_eLpNorm_thickening_le_of_le`), since
`2r + 3ε/2 ≤ 5r` can exceed `1`. In `[0, ∞]` every step is valid for `0` and `∞`: nothing is
divided by a norm, and `R^{-m} r^m ≥ 1` is used on the real constant only.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The exponent `q = (p + 2)/2` -/

/-- `(p + 2)/2 = ofReal ((p.toReal + 2)/2)` for `p ≠ ∞`. -/
theorem half_add_two_eq_ofReal {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    (p + 2) / 2 = ENNReal.ofReal ((p.toReal + 2) / 2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hp]
  simp

/-- `(∞ + 2)/2 = ∞`. -/
theorem top_add_two_div_two : ((⊤ : ℝ≥0∞) + 2) / 2 = ⊤ := by
  rw [top_add]
  exact ENNReal.top_div_of_ne_top (by simp)

/-- `p > 2` gives `(p + 2)/2 > 2`. -/
theorem two_lt_half_add_two {p : ℝ≥0∞} (hp : 2 < p) : 2 < (p + 2) / 2 := by
  by_cases hpt : p = ⊤
  · subst hpt
    rw [top_add_two_div_two]
    simp
  · rw [half_add_two_eq_ofReal hpt]
    have h := two_lt_toReal hp hpt
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith

/-- `p > 2` gives `(p + 2)/2 ≤ p`. -/
theorem half_add_two_le {p : ℝ≥0∞} (hp : 2 < p) : (p + 2) / 2 ≤ p := by
  by_cases hpt : p = ⊤
  · subst hpt
    rw [top_add_two_div_two]
  · rw [half_add_two_eq_ofReal hpt, ENNReal.ofReal_le_iff_le_toReal hpt]
    linarith [two_lt_toReal hp hpt]

/-- `p > 2` gives `1/p < 1/2` (with `1/∞ = 0`). -/
theorem one_div_toReal_lt_half {p : ℝ≥0∞} (hp : 2 < p) : 1 / p.toReal < 1 / 2 := by
  by_cases hpt : p = ⊤
  · subst hpt
    simp
  · have h := two_lt_toReal hp hpt
    exact one_div_lt_one_div_of_lt (by norm_num) h

/-! ## Lemma 6.14 on the layers needed for the term with `∇φ` -/

/-- **The `L^q` norm of `∂_k u` on `U ∩ (layer of width 2r) + 3ε □₀`**, `q = (p + 2)/2`: there
are `C` and `β ≥ 0` with `α ∧ 1/2 ≤ β + 1/2 - 1/q` such that for `ε ≤ 2r`, `r ≤ 1`, this norm is at
most `C r^β (‖g‖_{L^p} + [g]_{W^{α,p}})` (Lemma 6.14 with `(p, q)` and `β = α ∧ 1/q`; for
`p = ∞` the trivial bound with `β = 0`). -/
theorem exists_eLpNorm_cubeThickening_layer_le_pow (h14 : lemma_6_14_statement) [NeZero d]
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {α : ℝ}
    {p : ℝ≥0∞} (hp : 2 < p) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 ≤ β ∧ min α (1 / 2) ≤ β + 1 / 2 - 1 / ((p + 2) / 2).toReal ∧
      ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d), MemLp g p volume →
        (α = 1 → HasWeakGradient Set.univ g Dg) → ∀ ε r : ℝ, 0 < ε → 0 < r → r ≤ 1 →
        ε ≤ 2 * r →
        eLpNorm g ((p + 2) / 2)
            (volume.restrict (cubeThickening (boundaryLayer U (2 * r)) (3 * ε))) ≤
          ENNReal.ofReal (C * r ^ β) *
            (eLpNorm g p volume + sobolevSeminorm α p Set.univ g Dg) := by
  by_cases hpt : p = ⊤
  · subst hpt
    refine ⟨1, 0, one_pos, le_rfl, ?_, fun g Dg hg hDg ε r hε hr hr1 hεr => ?_⟩
    · rw [top_add_two_div_two]
      simp
    · rw [top_add_two_div_two, Real.rpow_zero, mul_one, ENNReal.ofReal_one, one_mul]
      exact (eLpNorm_mono_measure g Measure.restrict_le_self).trans le_self_add
  · have hP := two_lt_toReal hp hpt
    have hp1 : 1 < p := lt_trans (by norm_num) hp
    obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (p.toReal + 2) / 2 := ⟨_, rfl⟩
    have hQ2 : 2 < Q := by rw [hQdef]; linarith
    have hQP : Q < p.toReal := by rw [hQdef]; linarith
    have hqeq : (p + 2) / 2 = ENNReal.ofReal Q := by
      rw [hQdef]
      exact half_add_two_eq_ofReal hpt
    have hqr : ((p + 2) / 2).toReal = Q := by
      rw [hqeq, ENNReal.toReal_ofReal (by linarith)]
    obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = min α (1 / Q) := ⟨_, rfl⟩
    have hβ0 : 0 < β := by rw [hβdef]; exact lt_min hα0 (by positivity)
    have hβα : β ≤ α := by rw [hβdef]; exact min_le_left _ _
    have hβQ : β ≤ 1 / Q := by rw [hβdef]; exact min_le_right _ _
    have h1Q : 1 / p.toReal < 1 / Q := one_div_lt_one_div_of_lt (by linarith) hQP
    have hq1 : 1 ≤ ((p + 2) / 2) := by
      rw [hqeq]
      exact ENNReal.one_le_ofReal.2 (by linarith)
    have hqp : ((p + 2) / 2) ≤ p := by
      rw [hqeq, ENNReal.ofReal_le_iff_le_toReal hpt]
      exact hQP.le
    obtain ⟨C0, hC0, hC⟩ := exists_eLpNorm_thickening_le_of_le h14 hU hb hα0 hα1 hp1 hq1 hqp
      hβ0 (by rw [hqr]; exact hβQ) (by rw [hqr]; linarith) (T := 5) (by norm_num)
    have hne := compl_nonempty_of_isBounded_of_neZero hb
    refine ⟨C0 * 5 ^ β, β, by positivity, hβ0.le, ?_, fun g Dg hg hDg ε r hε hr hr1 hεr => ?_⟩
    · rw [hqr]
      rcases le_total α (1 / Q) with h | h
      · have : 1 / Q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ2.le
        have h' := min_le_left α (1 / 2 : ℝ)
        rw [hβdef, min_eq_left h]
        linarith
      · have h' := min_le_right α (1 / 2 : ℝ)
        rw [hβdef, min_eq_right h]
        linarith
    · have hsub : cubeThickening (boundaryLayer U (2 * r)) (3 * ε) ⊆
          Metric.thickening (5 * r) (frontier U) :=
        (cubeThickening_boundaryLayer_subset_thickening_three_eps hU.1 hne _ hε).trans
          (Metric.thickening_mono (by linarith) _)
      refine (eLpNorm_mono_measure g (Measure.restrict_mono hsub le_rfl)).trans ?_
      refine (hC g Dg hg hDg (5 * r) (by positivity) (by linarith)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc]

/-! ## The three groups of terms on the layer -/

/-- **The term with `∇φ`** (Step 2 of the proof): for `f` (the length of `(∇φ_{e_k})(·/ε)`) and
`g = ∂_k u`, `‖f |ζ_ε ∗ g|‖_{L²(L)} ≤ C r^{α ∧ 1/2} Y²_{2r} ‖g‖_{W^{α,p}}`, `L` the open layer of
width `2r` and `Y²_{2r}` the layer norm with the exponent `q = (p + 2)/2`.

Departure from the printed proof (erratum E-d): (6.68) (p. 269) is printed as
`‖(∂_k u ∗ ζ_ε)∇φ^ε‖_{L²} ≤ ‖|∇u|(∇φ^ε ∗ ζ_ε)‖_{L²}`, then Hölder; no bound
`‖(g ∗ ζ_ε)h‖_{L²} ≤ C‖g(|h| ∗ ζ_ε)‖_{L²}` holds (`g = 1_{B_ε}`, `h = 1_{B_δ}`, `δ ≪ ε`). Replaced
by Jensen `(g ∗ ζ_ε)² ≤ g² ∗ ζ_ε` and Fubini, `‖(g ∗ ζ_ε)h‖²_{L²(L)} ≤ ∫ g² (1_L h² ∗ ζ_ε)`, then
the printed Hölder with `‖∇u‖²_{L^q}` ((6.66), Lemma 6.14) and `‖1_L |∇φ^ε|² ∗ ζ_ε‖_{L^{q/(q-2)}}`
(`exists_eLpNorm_mul_mollifierConv_le_holder`).

Difference of form: the norm `‖1_L |∇φ^ε|² ∗ ζ_ε‖_{L^{q/(q-2)}}` is bounded by `C` times the square
of the lattice norm `Y²_{2r}` of the statement (the cube majorant of
`lintegral_scaledMollifier_mul_indicator_le`). -/
theorem exists_eLpNorm_mul_mollifierConv_layer_le (h14 : lemma_6_14_statement) [NeZero d]
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {α : ℝ}
    {p : ℝ≥0∞} (hp : 2 < p) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : Vec d → ℝ) (Dg : Vec d → Vec d), MemLp g p volume →
      (α = 1 → HasWeakGradient Set.univ g Dg) → ∀ ε r : ℝ, 0 < ε → 0 < r → r ≤ 1 →
      ε ≤ 2 * r →
      eLpNorm (fun x => f x * mollifierConv ε g x) 2
          (volume.restrict (boundaryLayer U (2 * r))) ≤
        ENNReal.ofReal (C * r ^ min α (1 / 2)) *
          layerLatticeNorm U (2 * r) ε ((p + 2) / 2) (cubeMeanL2 ε f) *
          (eLpNorm g p volume + sobolevSeminorm α p Set.univ g Dg) := by
  obtain ⟨Cq, β, hCq, hβ0, hβm, hq⟩ :=
    exists_eLpNorm_cubeThickening_layer_le_pow h14 hU hb hp hα0 hα1
  have hq2 : 2 < (p + 2) / 2 := two_lt_half_add_two hp
  obtain ⟨C69, hC69, h69⟩ := exists_eLpNorm_mul_mollifierConv_le_holder (d := d) hq2
  refine ⟨C69 * 2 * Cq, by positivity, fun f g Dg hg hDg ε r hε hr hr1 hεr => ?_⟩
  have hLo : IsOpen (boundaryLayer U (2 * r)) := isOpen_boundaryLayer hU.1 _
  have hLb : Bornology.IsBounded (boundaryLayer U (2 * r)) := hb.subset fun x hx => hx.1
  have hgT : MemLp g ((p + 2) / 2)
      (volume.restrict (cubeThickening (boundaryLayer U (2 * r)) (3 * ε))) := by
    have : IsFiniteMeasure
        (volume.restrict (cubeThickening (boundaryLayer U (2 * r)) (3 * ε))) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (isBounded_cubeThickening hLb _).measure_lt_top⟩
    exact (hg.restrict _).mono_exponent (half_add_two_le hp)
  have h1 := h69 _ hLo hLb ε hε f g hg.aestronglyMeasurable hgT
  rw [latticeLqNorm_eq_ofReal_rpow_mul_layerLatticeNorm (U := U) (ρ := 2 * r) ε
    (by positivity)] at h1
  have hgq := hq g Dg hg hDg ε r hε hr hr1 hεr
  set s : ℝ := 1 / dualExponent ((p + 2) / 2)
  have hs_eq : s = 1 / 2 - 1 / ((p + 2) / 2).toReal := one_div_dualExponent hq2
  have hQ0 : 0 ≤ 1 / ((p + 2) / 2).toReal := by positivity
  have hs0 : 0 ≤ s := by
    rw [hs_eq]
    linarith [one_div_toReal_lt_half hq2]
  have hs1 : s ≤ 1 := by
    rw [hs_eq]
    linarith
  have e1 : (2 * r) ^ s ≤ 2 * r ^ s := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
  have e2 : r ^ s * r ^ β ≤ r ^ min α (1 / 2) := by
    rw [← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by rw [hs_eq]; linarith)
  have hreal : C69 * (2 * r) ^ s * (Cq * r ^ β) ≤ C69 * 2 * Cq * r ^ min α (1 / 2) := by
    calc C69 * (2 * r) ^ s * (Cq * r ^ β) ≤ C69 * (2 * r ^ s) * (Cq * r ^ β) := by gcongr
      _ = C69 * 2 * Cq * (r ^ s * r ^ β) := by ring
      _ ≤ C69 * 2 * Cq * r ^ min α (1 / 2) := by gcongr
  have hA : 0 ≤ C69 * (2 * r) ^ s := mul_nonneg hC69.le (Real.rpow_nonneg (by positivity) _)
  calc eLpNorm (fun x => f x * mollifierConv ε g x) 2 (volume.restrict (boundaryLayer U (2 * r)))
      ≤ ENNReal.ofReal C69 * (ENNReal.ofReal ((2 * r) ^ s) *
          layerLatticeNorm U (2 * r) ε ((p + 2) / 2) (cubeMeanL2 ε f)) *
        (ENNReal.ofReal (Cq * r ^ β) * (eLpNorm g p volume +
          sobolevSeminorm α p Set.univ g Dg)) := h1.trans (mul_le_mul' le_rfl hgq)
    _ = ENNReal.ofReal (C69 * (2 * r) ^ s * (Cq * r ^ β)) *
          layerLatticeNorm U (2 * r) ε ((p + 2) / 2) (cubeMeanL2 ε f) *
        (eLpNorm g p volume + sobolevSeminorm α p Set.univ g Dg) := by
        rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hC69.le]
        ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl) le_rfl

/-- **An elementary bound**: for `ε ≤ 2 r`, `r ≤ 1` and `0 ≤ θ ≤ 1/2`,
`ε^α r^θ ≤ 2 ε^{α ∧ θ} r^{α ∧ 1/2}` (step (f) of the proof). -/
theorem rpow_mul_rpow_le_two_mul {α θ ε r : ℝ} (hα1 : α ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 1 / 2)
    (hε : 0 < ε) (hr : 0 < r) (hr1 : r ≤ 1) (hεr : ε ≤ 2 * r) :
    ε ^ α * r ^ θ ≤ 2 * (ε ^ min α θ * r ^ min α (1 / 2)) := by
  rcases le_total α θ with h | h
  · have hm : min α (1 / 2) = α := min_eq_left (h.trans hθ)
    rw [min_eq_left h, hm]
    have h1 : r ^ θ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_ge hr hr1 h
    have h0 : 0 ≤ ε ^ α := by positivity
    have h2 : 0 < ε ^ α * r ^ α :=
      mul_pos (Real.rpow_pos_of_pos hε α) (Real.rpow_pos_of_pos hr α)
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · rw [min_eq_right h]
    have e1 : ε ^ α = ε ^ θ * ε ^ (α - θ) := by
      rw [← Real.rpow_add hε]
      congr 1
      ring
    have e3 : (2 * r) ^ (α - θ) = 2 ^ (α - θ) * r ^ (α - θ) := Real.mul_rpow (by norm_num) hr.le
    have e2 : ε ^ (α - θ) ≤ (2 * r) ^ (α - θ) := Real.rpow_le_rpow hε.le hεr (by linarith)
    have e4 : (2 : ℝ) ^ (α - θ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show α - θ ≤ 1 by linarith)
    have e5 : r ^ α ≤ r ^ min α (1 / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (min_le_left _ _)
    have e6 : r ^ (α - θ) * r ^ θ = r ^ α := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    calc ε ^ α * r ^ θ = ε ^ θ * (ε ^ (α - θ) * r ^ θ) := by rw [e1]; ring
      _ ≤ ε ^ θ * ((2 * r) ^ (α - θ) * r ^ θ) := by gcongr
      _ = ε ^ θ * (2 ^ (α - θ) * r ^ α) := by rw [e3, mul_assoc, e6]
      _ ≤ ε ^ θ * (2 * r ^ min α (1 / 2)) := by gcongr
      _ = 2 * (ε ^ θ * r ^ min α (1 / 2)) := by ring

/-- **The term with `φ^ε`** (Step 3 of the proof, with (6.34)): for `f` (the corrector `φ^ε_{e_k}`)
and `g = ∂_k u`, `ε ‖f |∇(ζ_ε ∗ g)|‖_{L²(L)} ≤ C ε^{α ∧ (1/2 - 1/p)} r^{α ∧ 1/2} Y¹_{2r}
[g]_{W^{α,p}}`, with `Y¹_{2r}` the layer norm with the exponent `p`.

Departure from the printed proof (erratum E-e): (6.69) (p. 269) is printed as "almost identical" to (6.68),
`‖εφ^ε∇(∂_k u ∗ ζ_ε)‖_{L²(U\U_r)} ≤ Cr^{α-1/2}‖u‖ ε‖φ^ε ∗ ζ_ε‖_{L^{q/(q-2)}}`; the analogue of (6.66)
would need `‖∇(∂_k u ∗ ζ_ε)‖_{L^q} ≤ Cr^{α-1/2}‖u‖_{W^{1+α,p}}`, of order `ε^{α-1}` for `α < 1`.
Replaced by (6.34) of Lemma 6.9, as in Lemma 6.13: the gradient falls on `ζ_ε` and uses up the
factor `ε`, with the rate `ε^{α ∧ (1/2 - 1/p)} r^{α ∧ 1/2}`. -/
theorem exists_eLpNorm_mul_gradient_mollifierConv_layer_le [NeZero d] {U : Set (Vec d)}
    (hUo : IsOpen U) (hb : Bornology.IsBounded U) {α : ℝ} {p : ℝ≥0∞} (hp : 2 < p)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : Vec d → ℝ) (Dg : Vec d → Vec d), MemLp g p volume →
      (α = 1 → HasWeakGradient Set.univ g Dg) → ∀ ε r : ℝ, 0 < ε → 0 < r → r ≤ 1 →
      ε ≤ 2 * r →
      ENNReal.ofReal ε * eLpNorm (fun x => f x * euclideanNorm (gradient (mollifierConv ε g) x)) 2
          (volume.restrict (boundaryLayer U (2 * r))) ≤
        ENNReal.ofReal (C * (ε ^ min α (1 / 2 - 1 / p.toReal) * r ^ min α (1 / 2))) *
          layerLatticeNorm U (2 * r) ε p (cubeMeanL2 ε f) *
          sobolevSeminorm α p Set.univ g Dg := by
  obtain ⟨C69, hC69, h69⟩ :=
    lemma_6_9 d p α (Nat.pos_of_ne_zero (NeZero.ne d)) hp hα0.le hα1
  refine ⟨C69 * 4, by positivity, fun f g Dg hg hDg ε r hε hr hr1 hεr => ?_⟩
  have hLo : IsOpen (boundaryLayer U (2 * r)) := isOpen_boundaryLayer hUo _
  have hLb : Bornology.IsBounded (boundaryLayer U (2 * r)) := hb.subset fun x hx => hx.1
  have h2 := (h69 _ hLo hLb ε hε f g Dg).2 (hg.restrict _)
    (fun h => (hDg h).mono (Set.subset_univ _))
  rw [latticeLqNorm_eq_ofReal_rpow_mul_layerLatticeNorm (U := U) (ρ := 2 * r) ε
    (by positivity)] at h2
  have hsem : sobolevSeminorm α p
      (cubeThickening (boundaryLayer U (2 * r)) (3 * ε)) g Dg ≤
      sobolevSeminorm α p Set.univ g Dg := sobolevSeminorm_mono (Set.subset_univ _) g Dg
  set θ : ℝ := 1 / dualExponent p
  have hθ_eq : θ = 1 / 2 - 1 / p.toReal := one_div_dualExponent hp
  have hθ0 : 0 ≤ θ := by
    rw [hθ_eq]
    linarith [one_div_toReal_lt_half hp]
  have hθ1 : θ ≤ 1 / 2 := by
    rw [hθ_eq]
    have : 0 ≤ 1 / p.toReal := by positivity
    linarith
  have e1 : (2 * r) ^ θ ≤ 2 * r ^ θ := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show θ ≤ 1 by linarith)
  have e2 := rpow_mul_rpow_le_two_mul (θ := θ) hα1 hθ0 hθ1 hε hr hr1 hεr
  have hmin : min α θ = min α (1 / 2 - 1 / p.toReal) := by rw [hθ_eq]
  rw [hmin] at e2
  have e3 : ε * ε ^ (α - 1) = ε ^ α := by
    have h := Real.rpow_add hε 1 (α - 1)
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have hA : 0 ≤ ε * (C69 * ε ^ (α - 1)) :=
    mul_nonneg hε.le (mul_nonneg hC69.le (Real.rpow_nonneg hε.le _))
  have hreal : ε * (C69 * ε ^ (α - 1)) * (2 * r) ^ θ ≤
      C69 * 4 * (ε ^ min α (1 / 2 - 1 / p.toReal) * r ^ min α (1 / 2)) := by
    calc ε * (C69 * ε ^ (α - 1)) * (2 * r) ^ θ
        = C69 * (ε ^ α * (2 * r) ^ θ) := by rw [← e3]; ring
      _ ≤ C69 * (ε ^ α * (2 * r ^ θ)) := by gcongr
      _ = C69 * 2 * (ε ^ α * r ^ θ) := by ring
      _ ≤ C69 * 2 * (2 * (ε ^ min α (1 / 2 - 1 / p.toReal) * r ^ min α (1 / 2))) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by ring
  calc ENNReal.ofReal ε * eLpNorm (fun x => f x * euclideanNorm (gradient (mollifierConv ε g) x))
        2 (volume.restrict (boundaryLayer U (2 * r)))
      ≤ ENNReal.ofReal ε * (ENNReal.ofReal (C69 * ε ^ (α - 1)) *
          (ENNReal.ofReal ((2 * r) ^ θ) *
            layerLatticeNorm U (2 * r) ε p (cubeMeanL2 ε f)) *
          sobolevSeminorm α p Set.univ g Dg) :=
        mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl hsem))
    _ = ENNReal.ofReal (ε * (C69 * ε ^ (α - 1)) * (2 * r) ^ θ) *
          layerLatticeNorm U (2 * r) ε p (cubeMeanL2 ε f) *
          sobolevSeminorm α p Set.univ g Dg := by
        rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hε.le]
        ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl) le_rfl

/-- **The term `∇u`** (Step 1): `‖g‖_{L²(U \ U_r)} ≤ C r^{α ∧ 1/2} ‖g‖_{W^{α,p}}` for `g = ∂_k u`
(Lemma 6.14 with `q = 2` and `β = α ∧ 1/2`, up to the radius `2r ≤ 2`). -/
theorem exists_eLpNorm_diff_innerParallelSet_le (h14 : lemma_6_14_statement) [NeZero d]
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {α : ℝ}
    {p : ℝ≥0∞} (hp : 2 < p) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d), MemLp g p volume →
      (α = 1 → HasWeakGradient Set.univ g Dg) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      eLpNorm g 2 (volume.restrict (U \ innerParallelSet U r)) ≤
        ENNReal.ofReal (C * r ^ min α (1 / 2)) *
          (eLpNorm g p volume + sobolevSeminorm α p Set.univ g Dg) := by
  have hm0 : 0 < min α (1 / 2) := lt_min hα0 (by norm_num)
  have hm1 : min α (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hmα : min α (1 / 2) ≤ α := min_le_left _ _
  have h1P := one_div_toReal_lt_half hp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  obtain ⟨C0, hC0, hC⟩ := exists_eLpNorm_thickening_le_of_le h14 hU hb hα0 hα1
    (lt_trans ENNReal.one_lt_two hp) one_le_two hp.le hm0 (by rw [h2]; exact hm1)
    (by rw [h2]; linarith) (T := 2) (by norm_num)
  have hne := compl_nonempty_of_isBounded_of_neZero hb
  refine ⟨C0 * 2, by positivity, fun g Dg hg hDg r hr hr1 => ?_⟩
  have hS : U \ innerParallelSet U r ⊆ Metric.thickening (2 * r) (frontier U) :=
    (diff_innerParallelSet_subset_boundaryLayer hr).trans
      (boundaryLayer_subset_thickening hU.1 hne _)
  refine (eLpNorm_mono_measure g (Measure.restrict_mono hS le_rfl)).trans
    ((hC g Dg hg hDg (2 * r) (by positivity) (by linarith)).trans ?_)
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [Real.mul_rpow (by norm_num) hr.le]
  have h3 : (2 : ℝ) ^ min α (1 / 2) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show min α (1 / 2) ≤ 1 by linarith)
  have h4 : 0 ≤ r ^ min α (1 / 2) := Real.rpow_nonneg hr.le _
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h4) hC0.le]

/-! ## The pointwise bound and the conclusion -/

/-- **The pointwise bound of `∇w^ε`** (the display (6.65)): for `ε ≥ 0`,
`|∇w^ε| ≤ |∇u| + ∑_k (|∇φ_{e_k}(·/ε)| |ζ_ε ∗ ∂_k u| + ε |φ^ε_{e_k}| |∇(ζ_ε ∗ ∂_k u)|)`. -/
theorem euclideanNorm_twoScaleExpansionGradient_le {ε : ℝ} (hε : 0 ≤ ε) (Du : Vec d → Vec d)
    (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) (x : Vec d) :
    euclideanNorm (twoScaleExpansionGradient ε Du φ Dφ x) ≤
      euclideanNorm (Du x) + ∑ k : Fin d, (‖boundaryLayerGradTerm ε Dφ Du k x‖ +
        ε * ‖boundaryLayerHessTerm ε φ Du k x‖) := by
  unfold twoScaleExpansionGradient
  refine (euclideanNorm_add_le _ _).trans (add_le_add le_rfl
    ((euclideanNorm_finsetSum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)))
  refine (euclideanNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hn : 0 ≤ euclideanNorm (Dφ (unitVector k) (ε⁻¹ • x)) := Real.sqrt_nonneg _
    rw [euclideanNorm_smul_abs, boundaryLayerGradTerm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hn]
    exact le_of_eq (mul_comm _ _)
  · have hn : 0 ≤ euclideanNorm (gradient (mollifierConv ε fun y => Du y k) x) :=
      Real.sqrt_nonneg _
    rw [euclideanNorm_smul_abs, boundaryLayerHessTerm, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hε, abs_of_nonneg hn]
    exact le_of_eq (by ring)

/-- The Euclidean length of an almost everywhere strongly measurable vector field is. -/
theorem aestronglyMeasurable_euclideanNorm_of_vec {μ : Measure (Vec d)} {G : Vec d → Vec d}
    (h : AEStronglyMeasurable G μ) : AEStronglyMeasurable (fun x => euclideanNorm (G x)) μ := by
  have hc : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) μ := fun i =>
    (continuous_apply i).comp_aestronglyMeasurable h
  have hsq : AEStronglyMeasurable (fun x => euclideanSq (G x)) μ := by
    unfold euclideanSq dot
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hc i).mul (hc i)
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq

/-- The first three terms in the proof of Proposition 6.18, namely the gradient of the
microscopically smoothed two-scale expansion on the boundary layer. -/
theorem exists_eLpNorm_twoScaleExpansionGradient_layer_le {d : ℕ} {α : ℝ} {p : ℝ≥0∞}
    (hd : 2 ≤ d) (hα0 : 0 < α) (hα1 : α ≤ 1) (hp : 2 < p)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
      (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ r : ℝ, boundaryLayerWidth d ε ≤ r → r ≤ 1 →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
      eLpNorm (fun x => euclideanNorm (twoScaleExpansionGradient ε Du D.φ D.Dφ x)) 2
        (volume.restrict (U \ innerParallelSet U r)) ≤
      ENNReal.ofReal (C * r ^ min α (1 / 2)) *
        (1 + layerCorrectorGradX U (2 * r) ε ((p + 2) / 2) D.Dφ +
          ENNReal.ofReal (ε ^ min α (1 / 2 - 1 / p.toReal)) * layerCorrectorX U (2 * r) ε p D.φ) *
        sobolevOnePlusNorm α p u Du D2u := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C1, hC1, h1⟩ := exists_eLpNorm_diff_innerParallelSet_le lemma_6_14 hU hb hp hα0 hα1
  obtain ⟨C2, hC2, h2⟩ := exists_eLpNorm_mul_mollifierConv_layer_le lemma_6_14 hU hb hp hα0 hα1
  obtain ⟨C3, hC3, h3⟩ :=
    exists_eLpNorm_mul_gradient_mollifierConv_layer_le hU.1 hb hp hα0 hα1
  refine ⟨C1 + C2 + C3, by positivity, ?_⟩
  intro Λ a aBar D ε hε hε2 r hRr hr1 u Du D2u hu hu1
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hr : 0 < r := lt_of_lt_of_le hR hRr
  have hεr : ε ≤ 2 * r :=
    (le_two_mul_boundaryLayerWidth (d := d) hε hε2).trans (by linarith)
  have hu' : IsH1Loc u Du := IsW1p.isH1Loc hp.le hu
  have hDwU := (hasWeakGradient_twoScaleExpansion D hε hu').mono (Set.subset_univ U)
  -- the data `∂_k u`
  have hgk : ∀ k : Fin d, MemLp (fun x => Du x k) p volume := fun k => by
    have := hu.2.1.eval k
    rwa [Measure.restrict_univ] at this
  have hDk : ∀ k : Fin d, α = 1 → HasWeakGradient Set.univ (fun x => Du x k) (D2u k) :=
    fun k h => (hu1 h k).2.2
  have hNk : ∀ k : Fin d, eLpNorm (fun x => Du x k) p volume +
      sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k) ≤ sobolevOnePlusNorm α p u Du D2u := by
    intro k
    have a1 : eLpNorm (fun x => Du x k) p volume ≤ ∑ k, eLpNorm (fun x => Du x k) p volume :=
      Finset.single_le_sum (f := fun k => eLpNorm (fun x => Du x k) p volume)
        (fun _ _ => zero_le) (Finset.mem_univ k)
    have a2 : sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k) ≤
        ∑ k, sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k) :=
      Finset.single_le_sum (f := fun k => sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k))
        (fun _ _ => zero_le) (Finset.mem_univ k)
    unfold sobolevOnePlusNorm
    exact (add_le_add a1 a2).trans (add_le_add le_add_self le_rfl)
  have hNsum : ∑ k : Fin d, (eLpNorm (fun x => Du x k) p volume +
      sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k)) ≤ sobolevOnePlusNorm α p u Du D2u := by
    rw [Finset.sum_add_distrib]
    unfold sobolevOnePlusNorm
    exact add_le_add le_add_self le_rfl
  have hSk : ∀ k : Fin d, sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k) ≤
      sobolevOnePlusNorm α p u Du D2u := fun k => le_add_self.trans (hNk k)
  -- the sets
  have hSL : U \ innerParallelSet U r ⊆ boundaryLayer U (2 * r) :=
    diff_innerParallelSet_subset_boundaryLayer hr
  have hSU : U \ innerParallelSet U r ⊆ U := Set.sdiff_subset
  have hμSL : volume.restrict (U \ innerParallelSet U r) ≤ volume.restrict (boundaryLayer U (2 * r)) :=
    Measure.restrict_mono hSL le_rfl
  have hμSU : volume.restrict (U \ innerParallelSet U r) ≤ volume.restrict U :=
    Measure.restrict_mono hSU le_rfl
  -- the term `∇u`
  have hT1 : ∑ k : Fin d, eLpNorm (fun x => ‖Du x k‖) 2 (volume.restrict (U \ innerParallelSet U r)) ≤
      ENNReal.ofReal (C1 * r ^ min α (1 / 2)) * sobolevOnePlusNorm α p u Du D2u := by
    calc _ ≤ ∑ k : Fin d, eLpNorm (fun x => Du x k) 2 (volume.restrict (U \ innerParallelSet U r)) :=
          Finset.sum_le_sum fun k _ => eLpNorm_two_norm_le _ _
      _ ≤ ∑ k : Fin d, ENNReal.ofReal (C1 * r ^ min α (1 / 2)) *
            (eLpNorm (fun x => Du x k) p volume +
              sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k)) :=
          Finset.sum_le_sum fun k _ => h1 _ _ (hgk k) (hDk k) r hr hr1
      _ = ENNReal.ofReal (C1 * r ^ min α (1 / 2)) * ∑ k : Fin d, (eLpNorm (fun x => Du x k) p volume +
              sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k)) := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul' le_rfl hNsum
  -- the term with `∇φ`
  have hT2 : ∑ k : Fin d, eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2
        (volume.restrict (U \ innerParallelSet U r)) ≤
      ENNReal.ofReal (C2 * r ^ min α (1 / 2)) *
        layerCorrectorGradX U (2 * r) ε ((p + 2) / 2) D.Dφ * sobolevOnePlusNorm α p u Du D2u := by
    calc _ ≤ ∑ k : Fin d, eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2
            (volume.restrict (boundaryLayer U (2 * r))) :=
          Finset.sum_le_sum fun k _ => eLpNorm_mono_measure _ hμSL
      _ ≤ ∑ k : Fin d, ENNReal.ofReal (C2 * r ^ min α (1 / 2)) *
            layerLatticeNorm U (2 * r) ε ((p + 2) / 2)
              (cubeMeanL2 ε fun x => euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x))) *
            sobolevOnePlusNorm α p u Du D2u := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (h2 (fun x => euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x)))
            (fun y => Du y k) (D2u k) (hgk k) (hDk k) ε r hε hr hr1 hεr).trans ?_
          exact mul_le_mul' le_rfl (hNk k)
      _ = _ := by
          unfold layerCorrectorGradX
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  -- the term with `φ^ε`
  have hT3 : ENNReal.ofReal ε * ∑ k : Fin d, eLpNorm (boundaryLayerHessTerm ε D.φ Du k) 2
        (volume.restrict (U \ innerParallelSet U r)) ≤
      ENNReal.ofReal (C3 * r ^ min α (1 / 2)) *
        (ENNReal.ofReal (ε ^ min α (1 / 2 - 1 / p.toReal)) * layerCorrectorX U (2 * r) ε p D.φ) *
        sobolevOnePlusNorm α p u Du D2u := by
    calc _ = ∑ k : Fin d, ENNReal.ofReal ε * eLpNorm (boundaryLayerHessTerm ε D.φ Du k) 2
            (volume.restrict (U \ innerParallelSet U r)) := by rw [Finset.mul_sum]
      _ ≤ ∑ k : Fin d, ENNReal.ofReal ε * eLpNorm (boundaryLayerHessTerm ε D.φ Du k) 2
            (volume.restrict (boundaryLayer U (2 * r))) :=
          Finset.sum_le_sum fun k _ => mul_le_mul' le_rfl (eLpNorm_mono_measure _ hμSL)
      _ ≤ ∑ k : Fin d, ENNReal.ofReal (C3 * (ε ^ min α (1 / 2 - 1 / p.toReal) * r ^ min α (1 / 2))) *
            layerLatticeNorm U (2 * r) ε p
              (cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k)))) *
            sobolevOnePlusNorm α p u Du D2u := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (h3 (rescaledCorrector ε (D.φ (unitVector k))) (fun y => Du y k) (D2u k)
            (hgk k) (hDk k) ε r hε hr hr1 hεr).trans ?_
          exact mul_le_mul' le_rfl (hSk k)
      _ = _ := by
          have e : ∀ k : Fin d, ENNReal.ofReal (C3 * (ε ^ min α (1 / 2 - 1 / p.toReal) *
                r ^ min α (1 / 2))) *
              layerLatticeNorm U (2 * r) ε p
                (cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k)))) *
              sobolevOnePlusNorm α p u Du D2u =
              (ENNReal.ofReal (C3 * r ^ min α (1 / 2)) *
                ENNReal.ofReal (ε ^ min α (1 / 2 - 1 / p.toReal)) *
                sobolevOnePlusNorm α p u Du D2u) *
              layerLatticeNorm U (2 * r) ε p
                (cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k)))) := by
            intro k
            have e1 : ENNReal.ofReal (C3 * (ε ^ min α (1 / 2 - 1 / p.toReal) *
                r ^ min α (1 / 2))) = ENNReal.ofReal (C3 * r ^ min α (1 / 2)) *
                ENNReal.ofReal (ε ^ min α (1 / 2 - 1 / p.toReal)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
            rw [e1]
            ring
          rw [Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d)) = Finset.univ)
            fun k _ => e k, ← Finset.mul_sum]
          unfold layerCorrectorX
          ring
  have hDw2 := (memLp_twoScaleExpansion_sub_of_isBounded D hε hu' hU.1 hb hDwU).2
  have hDu2 : MemLp Du 2 (volume.restrict U) := by
    obtain ⟨R, hR, hsub⟩ := exists_subset_ball_zero hb
    exact ((hu'.1 R hR).2).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hDm : AEStronglyMeasurable (twoScaleExpansionGradient ε Du D.φ D.Dφ)
      (volume.restrict (U \ innerParallelSet U r)) := by
    have hm := (memLp_pi_iff.mpr hDw2).aestronglyMeasurable.add hDu2.aestronglyMeasurable
    have he : (fun x => twoScaleExpansionGradient ε Du D.φ D.Dφ x - Du x) + Du =
        twoScaleExpansionGradient ε Du D.φ D.Dφ := funext fun _ => sub_add_cancel _ _
    rw [he] at hm
    exact hm.mono_measure hμSU
  have hmeas := aestronglyMeasurable_euclideanNorm_of_vec hDm
  -- the middle sum
  have hmid : eLpNorm (fun x => ∑ k : Fin d, (‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
        ε * ‖boundaryLayerHessTerm ε D.φ Du k x‖)) 2
        (volume.restrict (U \ innerParallelSet U r)) ≤
      (∑ k : Fin d, eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2
          (volume.restrict (U \ innerParallelSet U r))) +
        ENNReal.ofReal ε * ∑ k : Fin d, eLpNorm (boundaryLayerHessTerm ε D.φ Du k) 2
          (volume.restrict (U \ innerParallelSet U r)) := by
    refine (eLpNorm_two_sum_fun_le _ (fun k x => ‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
      ε * ‖boundaryLayerHessTerm ε D.φ Du k x‖) _).trans ?_
    calc _ ≤ ∑ k : Fin d, (eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2
            (volume.restrict (U \ innerParallelSet U r)) +
          ENNReal.ofReal ε * eLpNorm (boundaryLayerHessTerm ε D.φ Du k) 2
            (volume.restrict (U \ innerParallelSet U r))) :=
          Finset.sum_le_sum fun k _ =>
            (eLpNorm_two_add_fun_le (fun x => ‖boundaryLayerGradTerm ε D.Dφ Du k x‖)
              (fun x => ε * ‖boundaryLayerHessTerm ε D.φ Du k x‖) _).trans
              (add_le_add (eLpNorm_two_norm_le _ _) (eLpNorm_two_const_mul_norm_le hε.le _ _))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hKmono : ∀ C' : ℝ, C' ≤ C1 + C2 + C3 →
      ENNReal.ofReal (C' * r ^ min α (1 / 2)) ≤
        ENNReal.ofReal ((C1 + C2 + C3) * r ^ min α (1 / 2)) := fun C' h =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le _))
  set K := ENNReal.ofReal ((C1 + C2 + C3) * r ^ min α (1 / 2))
  set N := sobolevOnePlusNorm α p u Du D2u
  calc eLpNorm (fun x => euclideanNorm (twoScaleExpansionGradient ε Du D.φ D.Dφ x)) 2
          (volume.restrict (U \ innerParallelSet U r))
      ≤ eLpNorm (fun x => (∑ k : Fin d, ‖Du x k‖) +
          ∑ k : Fin d, (‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
            ε * ‖boundaryLayerHessTerm ε D.φ Du k x‖)) 2
          (volume.restrict (U \ innerParallelSet U r)) := by
        refine eLpNorm_mono_ae_real hmeas (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm _ from Real.sqrt_nonneg _)]
        exact (euclideanNorm_twoScaleExpansionGradient_le hε.le Du D.φ D.Dφ x).trans
          (add_le_add (by simpa [Real.norm_eq_abs] using euclideanNorm_le_sum_abs_apply (Du x)) le_rfl)
    _ ≤ eLpNorm (fun x => ∑ k : Fin d, ‖Du x k‖) 2
          (volume.restrict (U \ innerParallelSet U r)) +
        eLpNorm (fun x => ∑ k : Fin d, (‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
          ε * ‖boundaryLayerHessTerm ε D.φ Du k x‖)) 2
          (volume.restrict (U \ innerParallelSet U r)) := eLpNorm_two_add_fun_le _ _ _
    _ ≤ _ := (add_le_add ((eLpNorm_two_sum_fun_le _ (fun k x => ‖Du x k‖) _).trans hT1)
        (hmid.trans (add_le_add hT2 hT3))).trans (by
          calc _ ≤ K * 1 * N + (K * layerCorrectorGradX U (2 * r) ε ((p + 2) / 2) D.Dφ * N +
              K * (ENNReal.ofReal (ε ^ min α (1 / 2 - 1 / p.toReal)) *
                layerCorrectorX U (2 * r) ε p D.φ) * N) := by
                  rw [mul_one]
                  exact add_le_add (mul_le_mul' (hKmono C1 (by linarith)) le_rfl)
                    (add_le_add (mul_le_mul' (mul_le_mul' (hKmono C2 (by linarith)) le_rfl) le_rfl)
                      (mul_le_mul' (mul_le_mul' (hKmono C3 (by linarith)) le_rfl) le_rfl))
            _ = _ := by ring)

/-- **Proposition 6.18** (Dirichlet boundary layer estimate), in the deterministic form
`proposition_6_18_statement`.

Departure from the printed proof (erratum E-c): Step 4 (p. 268) says that `R(ε)^{-1/2} X_ε` has the desired
integrability by (6.37); for `α < 1/2`, (6.37) gives `X_ε` of size `ε^α`, so this is of size
`ε^{α-1/2}` (`a = ā = I`, `φ = S = 0`). Replaced by `r^{-1/2} ≤ r^{α-1/2} R(ε)^{-α}` for `r ≥ R(ε)`:
the term of Theorem 6.11 is bounded by `r^{α ∧ 1/2} R(ε)^{-(α ∧ 1/2)} X_ε`, the first term of
`dirichletLayerY`. The terms with `∇φ` and `φ^ε` carry the errata E-d and E-e
(`exists_eLpNorm_mul_mollifierConv_layer_le`, `exists_eLpNorm_mul_gradient_mollifierConv_layer_le`). -/
theorem proposition_6_18 : proposition_6_18_statement := by
  intro d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hU hb
  obtain ⟨C11, hC11, h11⟩ := theorem_6_11 d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hU hb
  obtain ⟨Cw, hCw, hw⟩ := exists_eLpNorm_twoScaleExpansionGradient_layer_le hd hα0 hα1 hp hU hb
  refine ⟨C11 + Cw, by positivity, ?_⟩
  intro a aBar hsym hell D ε hε hε2 r hRr hr1 u Du D2u hu hu1 uε gε hH hdiv
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hr : 0 < r := hR.trans_le hRr
  have hu' : IsH1Loc u Du := hu.isH1Loc hp.le
  have hDwU := (hasWeakGradient_twoScaleExpansion D hε hu').mono (Set.subset_univ U)
  have hth := h11 a aBar hsym hell D ε hε hε2 u Du D2u hu hu1 uε gε hH hdiv _ hDwU
  set W := twoScaleExpansionGradient ε Du D.φ D.Dφ
  have hDw2 := (memLp_twoScaleExpansion_sub_of_isBounded D hε hu' hU.1 hb hDwU).2
  obtain ⟨R₀, hR₀, hsub⟩ := exists_subset_ball_zero hb
  have hDu2 : MemLp Du 2 (volume.restrict U) := (hu'.1 R₀ hR₀).2.mono_measure
    (Measure.restrict_mono hsub le_rfl)
  have hw2 : MemLp W 2 (volume.restrict U) := by
    have h := (memLp_pi_iff.mpr hDw2).add hDu2
    have e : (fun x => W x - Du x) + Du = W := funext fun x => sub_add_cancel _ _
    rwa [e] at h
  have hg2 : MemLp gε 2 (volume.restrict U) := by
    have h := hH.2.1.add hDu2
    have e : (fun x => gε x - Du x) + Du = gε := funext fun x => sub_add_cancel _ _
    rwa [e] at h
  let L := U \ innerParallelSet U r
  have hμ : volume.restrict L ≤ volume.restrict U := Measure.restrict_mono Set.sdiff_subset le_rfl
  have hsum : eLpNorm (fun x => euclideanNorm (gε x)) 2 (volume.restrict L) ≤
      eLpNorm (fun x => euclideanNorm (W x)) 2 (volume.restrict L) +
        eLpNorm (fun x => euclideanNorm (gε x - W x)) 2 (volume.restrict L) := by
    have hg := hg2.mono_measure hμ
    have h := memLp_euclideanNorm_of_memLp_two hg
    refine (eLpNorm_mono_real h.aestronglyMeasurable (fun x => ?_)).trans (eLpNorm_add_le one_le_two)
    change ‖euclideanNorm (gε x)‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm (gε x) from Real.sqrt_nonneg _)]
    have e : gε x = W x + (gε x - W x) := by abel
    calc euclideanNorm (gε x) = _ := congrArg euclideanNorm e
      _ ≤ _ := euclideanNorm_add_le _ _
  have hdif : eLpNorm (fun x => euclideanNorm (gε x - W x)) 2 (volume.restrict L) ≤
      ENNReal.ofReal C11 * dirichletTwoScaleX U ε p α γ D.φ D.Dφ D.S * sobolevOnePlusNorm α p u Du D2u := by
    calc _ ≤ eLpNorm (fun x => euclideanNorm (gε x - W x)) 2 (volume.restrict U) :=
          eLpNorm_mono_measure _ hμ
      _ ≤ eLpNorm (fun x => ∑ i : Fin d, ‖(gε x - W x) i‖) 2 (volume.restrict U) := by
          refine eLpNorm_mono_real
            (memLp_euclideanNorm_of_memLp_two (hg2.sub hw2)).aestronglyMeasurable (fun x => ?_)
          change ‖euclideanNorm (gε x - W x)‖ ≤ _
          rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm (gε x - W x) from Real.sqrt_nonneg _)]
          simpa only [Real.norm_eq_abs] using euclideanNorm_le_sum_abs_apply (gε x - W x)
      _ ≤ ∑ i : Fin d, eLpNorm (fun x => ‖(gε x - W x) i‖) 2 (volume.restrict U) :=
          eLpNorm_two_sum_fun_le Finset.univ _ _
      _ ≤ w1pNorm U 2 (fun x => uε x - twoScaleExpansion ε u Du D.φ x)
          (fun x => gε x - W x) := by
          unfold w1pNorm
          exact (Finset.sum_le_sum fun i _ => eLpNorm_two_norm_le _ _).trans le_add_self
      _ ≤ _ := hth
  have hRm : boundaryLayerWidth d ε ^ min α (1 / 2) ≤ r ^ min α (1 / 2) :=
    Real.rpow_le_rpow hR.le hRr (le_min hα0.le (by norm_num))
  have hone : (1 : ℝ) ≤ r ^ min α (1 / 2) * boundaryLayerWidth d ε ^ (-min α (1 / 2)) := by
    calc (1 : ℝ) = boundaryLayerWidth d ε ^ min α (1 / 2) *
        boundaryLayerWidth d ε ^ (-min α (1 / 2)) := by rw [← Real.rpow_add hR]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hRm (by positivity)
  have hC : ENNReal.ofReal C11 ≤ ENNReal.ofReal ((C11 + Cw) * r ^ min α (1 / 2)) *
      ENNReal.ofReal (boundaryLayerWidth d ε ^ (-min α (1 / 2))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc C11 = C11 * 1 := (mul_one _).symm
      _ ≤ C11 * (r ^ min α (1 / 2) * boundaryLayerWidth d ε ^ (-min α (1 / 2))) :=
        mul_le_mul_of_nonneg_left hone hC11.le
      _ ≤ (C11 + Cw) * (r ^ min α (1 / 2) * boundaryLayerWidth d ε ^ (-min α (1 / 2))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hW := hw D ε hε hε2 r hRr hr1 u Du D2u hu hu1
  have hCw' : ENNReal.ofReal (Cw * r ^ min α (1 / 2)) ≤
      ENNReal.ofReal ((C11 + Cw) * r ^ min α (1 / 2)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.le _))
  refine hsum.trans ((add_le_add hW hdif).trans ?_)
  unfold dirichletLayerY
  calc _ ≤ ENNReal.ofReal ((C11 + Cw) * r ^ min α (1 / 2)) *
        (1 + layerCorrectorGradX U (2 * r) ε ((p + 2) / 2) D.Dφ +
          ENNReal.ofReal (ε ^ min α (1 / 2 - 1 / p.toReal)) * layerCorrectorX U (2 * r) ε p D.φ) *
        sobolevOnePlusNorm α p u Du D2u +
      (ENNReal.ofReal ((C11 + Cw) * r ^ min α (1 / 2)) *
        ENNReal.ofReal (boundaryLayerWidth d ε ^ (-min α (1 / 2)))) *
          dirichletTwoScaleX U ε p α γ D.φ D.Dφ D.S * sobolevOnePlusNorm α p u Du D2u := by
            exact add_le_add (mul_le_mul' (mul_le_mul' hCw' le_rfl) le_rfl)
              (mul_le_mul' (mul_le_mul' hC le_rfl) le_rfl)
    _ = _ := by ring

end QSH
