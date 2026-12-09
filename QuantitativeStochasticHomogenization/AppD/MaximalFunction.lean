import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity
import PDEFoundation.Analysis.Inequalities.Trudinger.CenteredMaximal
import QuantitativeStochasticHomogenization.AppC.VitaliCovering

/-!
# Appendix D: the maximal function, Lemma D.4

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Lemma D.4: for `p ∈ (1, ∞]` and `f ∈ L^p(ℝ^d)`, the centered maximal function
`M f(x) = sup_{r > 0} ⨍_{B_r(x)} |f|` satisfies the strong `(p, p)`-type estimate (D.16),
`‖M f‖_{L^p(ℝ^d)} ≤ 2 (5^d p/(p - 1))^{1/p} ‖f‖_{L^p(ℝ^d)}`, where the constant is read as `2` for
`p = ∞` (`lemmaD4`).

The proof for `p < ∞` is the printed one (AKM.txt 29701-29760):
* (D.17), `|{M f > 2λ}| ≤ 5^d λ^{-1} ∫_{{|f|>λ}} |f|` (`volume_lt_maximalFunction_le`): for each
  `x` with `M f(x) > 2λ`, a radius `r_x` with `2λ < ⨍_{B_{r_x}(x)} |f|`, hence (D.20)
  (`volume_ball_le_upperPart`); the radii are bounded by Hölder's inequality
  (`volume_ball_lt_of_lt_average`); Vitali's covering Lemma C.5 (`lemma_C_5`) and disjointness.
* FILL: `M f` is finite a.e. by (D.17) (`ae_maximalFunction_ne_top`).
* (D.18), the layer-cake formula for `M f` (`lintegral_rpow_maximalFunction_eq`), and (D.19), the
  layer-cake formula for `|f|` with Tonelli's theorem (`lintegral_rpow_eq_tail`), combined with
  (D.17) in `lintegral_rpow_maximalFunction_le`.

For `p = ∞` every average is at most the essential supremum. The centered maximal function is lower
semicontinuous, hence measurable (`lowerSemicontinuous_maximalFunction`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The centered maximal function `M f(x) = sup_{r > 0} ⨍_{B_r(x)} |f|` of Lemma D.4, with
extended values. -/
def maximalFunction (f : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : 0 < r), (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ

/-- The constant `2 (5^d p/(p - 1))^{1/p}` of (D.16), read as `2` for `p = ∞`. -/
def maximalConstant (d : ℕ) (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 2 else 2 * ((5 : ℝ) ^ d * p.toReal / (p.toReal - 1)) ^ (1 / p.toReal)

theorem maximalFunction_eq_centeredBallMaximal (f : Vec d → ℝ) :
    maximalFunction f = PDE.Trudinger.centeredBallMaximal f := by
  funext x
  unfold maximalFunction PDE.Trudinger.centeredBallMaximal
  refine iSup_congr fun r => iSup_congr fun hr => ?_
  simp_rw [ball_eq_euclideanBall x hr, Real.enorm_eq_ofReal_abs]

/-- The integral of a function over the round ball `B_r(x)` is lower semicontinuous in the center. -/
theorem lowerSemicontinuous_setLIntegral_euclideanBall (g : Vec d → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    LowerSemicontinuous fun x : Vec d => ∫⁻ y in PDE.euclideanBall x r, g y := by
  intro x c hc
  set s : ℕ → ℝ := fun n => r - r / ((n : ℝ) + 2) with hs
  have hgap : ∀ n : ℕ, 0 < r / ((n : ℝ) + 2) := fun n => div_pos hr (by positivity)
  have hs_pos : ∀ n, 0 < s n := fun n => by
    have : r / ((n : ℝ) + 2) < r := div_lt_self hr (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    simp only [hs]
    linarith
  have hs_mono : Monotone fun n => PDE.euclideanBall x (s n) := by
    intro m n hmn
    refine PDE.euclideanBall_mono (hs_pos m).le ?_
    have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    have : r / ((n : ℝ) + 2) ≤ r / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left hr.le (by positivity) hmn'
    simp only [hs]
    linarith
  have hunion : (⋃ n, PDE.euclideanBall x (s n)) = PDE.euclideanBall x r := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      refine PDE.euclideanBall_mono (hs_pos n).le ?_ hn
      simp only [hs]
      linarith [hgap n]
    · intro hz
      rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr] at hz
      have hpos : 0 < r - PDE.vecEuclideanNorm (z - x) := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - PDE.vecEuclideanNorm (z - x)))
      refine ⟨n, ?_⟩
      rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (hs_pos n)]
      have hlt : r / ((n : ℝ) + 2) < r - PDE.vecEuclideanNorm (z - x) := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpos] at hn
        nlinarith
      simp only [hs]
      linarith
  have hν : ∀ S : Set (Vec d), ∫⁻ y in S, g y = volume.withDensity g S := fun S =>
    (withDensity_apply' g S).symm
  change c < ∫⁻ y in PDE.euclideanBall x r, g y at hc
  rw [hν, ← hunion, hs_mono.measure_iUnion] at hc
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hc
  filter_upwards [(PDE.isOpen_euclideanBall x (r / ((n : ℝ) + 2))).mem_nhds
    (PDE.center_mem_euclideanBall x (hgap n))] with x' hx'
  show c < ∫⁻ y in PDE.euclideanBall x' r, g y
  rw [hν]
  refine hn.trans_le (measure_mono fun z hz => ?_)
  rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (hgap n)] at hx'
  rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (hs_pos n)] at hz
  rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
  have htri := PDE.vecEuclideanNorm_add_le (z - x) (x - x')
  rw [show z - x + (x - x') = z - x' by abel, PDE.vecEuclideanNorm_sub_comm x x'] at htri
  simp only [hs] at hz
  linarith

/-- The centered maximal function is lower semicontinuous. -/
theorem lowerSemicontinuous_maximalFunction (f : Vec d → ℝ) :
    LowerSemicontinuous (maximalFunction f) := by
  rw [maximalFunction_eq_centeredBallMaximal]
  unfold PDE.Trudinger.centeredBallMaximal
  refine lowerSemicontinuous_iSup fun r => lowerSemicontinuous_iSup fun hr => ?_
  have hv : ∀ x : Vec d,
      volume (PDE.euclideanBall x r) = volume (PDE.euclideanBall (0 : Vec d) r) := fun x => by
    rw [PDE.volume_euclideanBall_eq_unit_mul_of_pos x hr,
      PDE.volume_euclideanBall_eq_unit_mul_of_pos 0 hr]
  simp_rw [hv]
  exact (ENNReal.continuous_const_mul
    (ENNReal.inv_ne_top.2 (PDE.volume_euclideanBall_pos 0 hr).ne')).comp_lowerSemicontinuous
    (lowerSemicontinuous_setLIntegral_euclideanBall _ hr) fun a b hab => by dsimp only; gcongr

theorem measurable_maximalFunction (f : Vec d → ℝ) : Measurable (maximalFunction f) :=
  (lowerSemicontinuous_maximalFunction f).measurable

/-- Every average of `|f|` over a ball is at most the essential supremum of `f`. -/
theorem maximalFunction_le_eLpNormEssSup (f : Vec d → ℝ) (x : Vec d) :
    maximalFunction f x ≤ eLpNormEssSup f volume := by
  refine iSup₂_le fun r hr => ?_
  have h0 : volume (ball x r) ≠ 0 := by
    rw [ball_eq_euclideanBall x hr]
    exact (PDE.volume_euclideanBall_pos x hr).ne'
  have htop : volume (ball x r) ≠ ⊤ := by
    rw [ball_eq_euclideanBall x hr]
    exact PDE.volume_euclideanBall_ne_top x hr.le
  calc (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ
      ≤ (volume (ball x r))⁻¹ * ∫⁻ _ in ball x r, eLpNormEssSup f volume :=
        mul_le_mul_of_nonneg_left
          (lintegral_mono_ae (ae_restrict_of_ae (ae_le_eLpNormEssSup (f := f)))) zero_le
    _ = eLpNormEssSup f volume := by
        rw [setLIntegral_const, mul_comm (eLpNormEssSup f volume), ← mul_assoc,
          ENNReal.inv_mul_cancel h0 htop, one_mul]

/-! ## (D.17): the distribution estimate, by Vitali's covering lemma -/

/-- `|B_r(x)| = r^d |B_1|`. -/
theorem volume_ball_eq_unit_mul (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d) * volume (PDE.euclideanBall (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall x hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos x hr]

/-- `|B_{5r}(x)| = 5^d |B_r(x)|`. -/
theorem volume_ball_five_mul (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball x (5 * r)) = ENNReal.ofReal ((5 : ℝ) ^ d) * volume (ball x r) := by
  rw [volume_ball_eq_unit_mul x (by positivity), volume_ball_eq_unit_mul x hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- The part `|f| 1_{|f| > λ}` of `|f|` above the level `λ`. -/
def upperPart (f : Vec d → ℝ) (l : ℝ) (y : Vec d) : ℝ≥0∞ :=
  {y | l < |f y|}.indicator (fun y => ENNReal.ofReal |f y|) y

/-- `|f| ≤ λ + |f| 1_{|f| > λ}`. -/
theorem enorm_le_add_upperPart (f : Vec d → ℝ) (l : ℝ) (y : Vec d) :
    ‖f y‖ₑ ≤ ENNReal.ofReal l + upperPart f l y := by
  rw [Real.enorm_eq_ofReal_abs]
  by_cases h : l < |f y|
  · simp only [upperPart, Set.indicator_of_mem (show y ∈ {y | l < |f y|} from h)]
    exact le_add_self
  · exact (ENNReal.ofReal_le_ofReal (not_lt.mp h)).trans le_self_add

/-- **(D.20)**: if `2λ < ⨍_{B_r(x)} |f|`, then `|B_r(x)| ≤ λ^{-1} ∫_{{|f|>λ} ∩ B_r(x)} |f|`, in the
form `λ |B_r(x)| ≤ ∫_{B_r(x)} |f| 1_{|f|>λ}`. -/
theorem volume_ball_le_upperPart {f : Vec d → ℝ} {l : ℝ} (hl : 0 < l) {x : Vec d} {r : ℝ}
    (h : ENNReal.ofReal (2 * l) * volume (ball x r) < ∫⁻ y in ball x r, ‖f y‖ₑ) :
    ENNReal.ofReal l * volume (ball x r) ≤ ∫⁻ y in ball x r, upperPart f l y := by
  have hfin : ENNReal.ofReal l * volume (ball x r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_ball_lt_top x r).ne
  have h2 : ENNReal.ofReal (2 * l) * volume (ball x r) =
      ENNReal.ofReal l * volume (ball x r) + ENNReal.ofReal l * volume (ball x r) := by
    rw [two_mul, ENNReal.ofReal_add hl.le hl.le, add_mul]
  have hle : ∫⁻ y in ball x r, ‖f y‖ₑ ≤
      ENNReal.ofReal l * volume (ball x r) + ∫⁻ y in ball x r, upperPart f l y := by
    calc ∫⁻ y in ball x r, ‖f y‖ₑ ≤ ∫⁻ y in ball x r, (ENNReal.ofReal l + upperPart f l y) :=
          lintegral_mono fun y => enorm_le_add_upperPart f l y
      _ = _ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const]
  rw [h2] at h
  exact ((ENNReal.add_lt_add_iff_left hfin).mp (h.trans_le hle)).le

/-- **The radii are bounded** (AKM.txt 29733-29741): by Hölder's inequality, `2λ < ⨍_{B_r(x)} |f|`
gives `2λ |B_r|^{1/p} < ‖f‖_{L^p}`, so `|B_r| ≤ (‖f‖_{L^p}/(2λ))^p`. -/
theorem volume_ball_lt_of_lt_average {p : ℝ} (hp : 1 < p) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) {l : ℝ} (hl : 0 < l) {x : Vec d} {r : ℝ}
    (hr : 0 < r)
    (h : ENNReal.ofReal (2 * l) * volume (ball x r) < ∫⁻ y in ball x r, ‖f y‖ₑ) :
    volume (ball x r) < (eLpNorm f (ENNReal.ofReal p) volume / ENNReal.ofReal (2 * l)) ^ p := by
  set B := volume (ball x r)
  set N := eLpNorm f (ENNReal.ofReal p) volume
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hB0 : B ≠ 0 := (volume_ball_pos x hr).ne'
  have hBt : B ≠ ⊤ := (volume_ball_lt_top x r).ne
  have hp1 : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  -- Hölder: `∫_B |f| ≤ ‖f‖_{L^p(B)} |B|^{1 - 1/p}`
  have hH : ∫⁻ y in ball x r, ‖f y‖ₑ ≤ N * B ^ (1 - 1 / p) := by
    have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp.le
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (ball x r))
      (p := 1) (q := ENNReal.ofReal p) h1p (hf.aestronglyMeasurable.restrict (s := ball x r))
    rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ, hp1, ENNReal.toReal_one,
      div_one] at this
    · exact this.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl)
    · exact hf.aestronglyMeasurable.restrict
  have hsplit : B = B ^ (1 / p) * B ^ (1 - 1 / p) := by
    rw [← ENNReal.rpow_add _ _ hB0 hBt, add_sub_cancel, ENNReal.rpow_one]
  have h1 : ENNReal.ofReal (2 * l) * B ^ (1 / p) < N := by
    have h' := h.trans_le hH
    have h'' : ENNReal.ofReal (2 * l) * B ^ (1 / p) * B ^ (1 - 1 / p) < N * B ^ (1 - 1 / p) := by
      rw [mul_assoc, ← hsplit]
      exact h'
    exact lt_of_mul_lt_mul_right h'' zero_le
  have h2 : B ^ (1 / p) < N / ENNReal.ofReal (2 * l) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  calc B = (B ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ < _ := ENNReal.rpow_lt_rpow h2 hp0

/-- **(D.17)** (AKM.txt 29701-29760): for `p ∈ (1, ∞)`, `f ∈ L^p(ℝ^d)` and `λ > 0`,
`|{M f > 2λ}| ≤ 5^d λ^{-1} ∫_{{|f| > λ}} |f|`, written at the level `t = 2λ`. The proof is the
book's: for every `x ∈ {M f > 2λ}` a radius `r_x` with `2λ < ⨍_{B_{r_x}(x)} |f|`, so (D.20); the
radii are bounded by Hölder's inequality; Vitali's covering Lemma C.5 (`lemma_C_5`) gives disjoint
balls `B_{r_j}(x_j)` with `{M f > 2λ} ⊆ ⋃_j B_{5 r_j}(x_j)`; then
`|{M f > 2λ}| ≤ 5^d ∑_j |B_{r_j}(x_j)| ≤ 5^d λ^{-1} ∫_{{|f|>λ}} |f|` by (D.20) and disjointness. -/
theorem volume_lt_maximalFunction_le {p : ℝ} (hp : 1 < p) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < maximalFunction f x} ≤
      ENNReal.ofReal (2 * (5 : ℝ) ^ d / t) *
        ∫⁻ x in {x | t / 2 < |f x|}, ENNReal.ofReal |f x| := by
  set l := t / 2 with hl_def
  have hl : 0 < l := half_pos ht
  have ht2 : t = 2 * l := by rw [hl_def]; ring
  set S := {x | ENNReal.ofReal t < maximalFunction f x}
  -- the radii `r_x`
  have hrad : ∀ x : S, ∃ r : ℝ, 0 < r ∧
      ENNReal.ofReal (2 * l) * volume (ball (x : Vec d) r) < ∫⁻ y in ball (x : Vec d) r, ‖f y‖ₑ := by
    rintro ⟨x, hx⟩
    have hx' : ENNReal.ofReal t < maximalFunction f x := hx
    obtain ⟨r, hr'⟩ := lt_iSup_iff.mp hx'
    obtain ⟨hr, hlt⟩ := lt_iSup_iff.mp hr'
    refine ⟨r, hr, ?_⟩
    rw [← ht2]
    rw [← ENNReal.div_eq_inv_mul] at hlt
    exact ENNReal.mul_lt_of_lt_div hlt
  choose r hr0 hr using hrad
  -- the bound `R` on the radii (Hölder)
  set ω := volume (PDE.euclideanBall (0 : Vec d) 1)
  have hω0 : ω ≠ 0 := (PDE.volume_euclideanBall_pos (0 : Vec d) one_pos).ne'
  have hωt : ω ≠ ⊤ := PDE.volume_euclideanBall_ne_top (0 : Vec d) zero_le_one
  set K := (eLpNorm f (ENNReal.ofReal p) volume / ENNReal.ofReal (2 * l)) ^ p
  set R : ℝ := max 1 (K.toReal / ω.toReal)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hrR : ∀ x : S, d ≠ 0 → r x ≤ R := by
    intro x hd
    by_contra hcon
    rw [not_le] at hcon
    have hK := volume_ball_lt_of_lt_average hp hf hl (hr0 x) (hr x)
    have hKt : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp.le)
      (ENNReal.div_ne_top hf.eLpNorm_ne_top (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    rw [volume_ball_eq_unit_mul _ (hr0 x)] at hK
    have hRle : R ≤ r x ^ d := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ r x ^ 1 := by gcongr
        _ ≤ r x ^ d := pow_le_pow_right₀ (hR1.trans hcon.le) (Nat.one_le_iff_ne_zero.mpr hd)
    have : K ≤ ENNReal.ofReal (r x ^ d) * ω := by
      calc K = ENNReal.ofReal (K.toReal / ω.toReal) * ω := by
            rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hω0 hωt), ENNReal.ofReal_toReal hKt,
              ENNReal.ofReal_toReal hωt, ENNReal.div_mul_cancel hω0 hωt]
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans hRle)) le_rfl
    exact absurd hK (not_lt.mpr this)
  -- the radii `ρ_x = min r_x R` give the same balls (for `d = 0` every ball is `ℝ^0`)
  set ρ : S → ℝ := fun x => min (r x) R
  have hρ0 : ∀ x, 0 < ρ x := fun x => lt_min (hr0 x) (zero_lt_one.trans_le hR1)
  have hball : ∀ x : S, ball (x : Vec d) (ρ x) = ball (x : Vec d) (r x) := by
    intro x
    by_cases hd : d = 0
    · subst hd
      ext y
      have h0 : ∀ v : Vec 0, euclideanNorm v = 0 := fun v => by simp [euclideanNorm, euclideanSq, dot]
      change euclideanNorm _ < _ ↔ euclideanNorm _ < _
      simp only [h0]
      exact ⟨fun _ => hr0 x, fun _ => hρ0 x⟩
    · rw [show ρ x = r x from min_eq_left (hrR x hd)]
  -- (D.20) for the balls `B_{ρ_x}(x)`
  have hD20 : ∀ x : S, ENNReal.ofReal l * volume (ball (x : Vec d) (ρ x)) ≤
      ∫⁻ y in ball (x : Vec d) (ρ x), upperPart f l y := fun x => by
    rw [hball x]
    exact volume_ball_le_upperPart hl (hr x)
  -- Vitali's covering Lemma C.5
  obtain ⟨J, hJc, hJd, hcov⟩ := lemma_C_5 (fun x : S => (x : Vec d)) ρ R (fun x => min_le_right _ _)
  have hJc' : Countable J := hJc.to_subtype
  have hSsub : S ⊆ ⋃ j ∈ J, ball ((j : S) : Vec d) (5 * ρ j) := by
    intro x hx
    exact hcov (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self x (hρ0 ⟨x, hx⟩)⟩)
  have hdisj : Pairwise (Function.onFun Disjoint fun j : J => ball (((j : S) : Vec d)) (ρ j)) :=
    fun i j hij => hJd i.2 j.2 (fun h => hij (Subtype.ext h))
  -- `λ ∑_j |B_{ρ_j}| ≤ ∫_{{|f|>λ}} |f|`
  have hsum : ENNReal.ofReal l * ∑' j : J, volume (ball (((j : S) : Vec d)) (ρ j)) ≤
      ∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x| := by
    have hT : NullMeasurableSet {x | l < |f x|} volume :=
      (hf.aestronglyMeasurable.norm.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi :)
    calc ENNReal.ofReal l * ∑' j : J, volume (ball (((j : S) : Vec d)) (ρ j))
        = ∑' j : J, ENNReal.ofReal l * volume (ball (((j : S) : Vec d)) (ρ j)) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' j : J, ∫⁻ y in ball (((j : S) : Vec d)) (ρ j), upperPart f l y :=
          ENNReal.tsum_le_tsum fun j => hD20 j
      _ = ∫⁻ y in ⋃ j : J, ball (((j : S) : Vec d)) (ρ j), upperPart f l y :=
          (lintegral_iUnion (fun j => measurableSet_ball _ _) hdisj _).symm
      _ ≤ ∫⁻ y, upperPart f l y := setLIntegral_le_lintegral _ _
      _ = _ := by
          simp only [upperPart]
          rw [lintegral_indicator₀ (by simpa only [Real.norm_eq_abs] using hT)]
  calc volume S ≤ volume (⋃ j ∈ J, ball ((j : S) : Vec d) (5 * ρ j)) := measure_mono hSsub
    _ ≤ ∑' j : J, volume (ball (((j : S) : Vec d)) (5 * ρ j)) := measure_biUnion_le _ hJc _
    _ = ENNReal.ofReal ((5 : ℝ) ^ d) * ∑' j : J, volume (ball (((j : S) : Vec d)) (ρ j)) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => volume_ball_five_mul _ (hρ0 j)
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ d) * ((ENNReal.ofReal l)⁻¹ *
          ∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x|) := by
        refine mul_le_mul' le_rfl ?_
        rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.mpr hl).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hsum
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos hl, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [ht2]
        field_simp

/-- Chebyshev's step: `∫_{{|f|>λ}} |f| ≤ λ^{1-p} ∫ |f|^p` for `λ > 0` and `p ≥ 1`. -/
theorem setLIntegral_upper_le {p : ℝ} (hp : 1 ≤ p) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) {l : ℝ} (hl : 0 < l) :
    ∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x| ≤
      ENNReal.ofReal (l ^ (1 - p)) * ∫⁻ x, ENNReal.ofReal (|f x| ^ p) := by
  have hT : NullMeasurableSet {x | l < |f x|} volume :=
    hf.norm.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  calc ∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x|
      ≤ ∫⁻ x in {x | l < |f x|}, ENNReal.ofReal (l ^ (1 - p)) * ENNReal.ofReal (|f x| ^ p) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem₀ hT] with x hx
        have hx' : l < |f x| := hx
        have hf0 : 0 < |f x| := hl.trans hx'
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |f x| = |f x| ^ (1 - p) * |f x| ^ p := by
              rw [← Real.rpow_add hf0, sub_add_cancel, Real.rpow_one]
          _ ≤ l ^ (1 - p) * |f x| ^ p :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos hl hx'.le (by linarith)) (Real.rpow_nonneg hf0.le _)
    _ ≤ ∫⁻ x, ENNReal.ofReal (l ^ (1 - p)) * ENNReal.ofReal (|f x| ^ p) :=
        setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- `∫ |f|^p < ∞` for `f ∈ L^p`, `p ∈ (0, ∞)`. -/
theorem lintegral_ofReal_abs_rpow_lt_top {p : ℝ} (hp : 0 < p) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∫⁻ x, ENNReal.ofReal (|f x| ^ p) < ⊤ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  simpa only [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le] using h

/-- **`M f` is finite almost everywhere.** FILL: the book uses the formula (D.18) for `M f` without
comment; it needs `M f < ∞` a.e., which follows from (D.17): `|{M f = ∞}| ≤ |{M f > 2λ}| ≤
5^d λ^{-1} ∫_{{|f|>λ}} |f| ≤ 5^d λ^{-p} ∫ |f|^p → 0` as `λ → ∞`. -/
theorem ae_maximalFunction_ne_top {p : ℝ} (hp : 1 < p) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) : ∀ᵐ x, maximalFunction f x ≠ ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set A := ∫⁻ x, ENNReal.ofReal (|f x| ^ p)
  have hA : A ≠ ⊤ := (lintegral_ofReal_abs_rpow_lt_top hp0 hf).ne
  have hbound : ∀ t : ℝ, 0 < t → volume {x | maximalFunction f x = ⊤} ≤
      ENNReal.ofReal (2 * (5 : ℝ) ^ d / t * (t / 2) ^ (1 - p)) * A := fun t ht => by
    calc volume {x | maximalFunction f x = ⊤}
        ≤ volume {x | ENNReal.ofReal t < maximalFunction f x} :=
          measure_mono fun x hx => by
            change maximalFunction f x = ⊤ at hx
            change ENNReal.ofReal t < maximalFunction f x
            rw [hx]
            exact ENNReal.ofReal_lt_top
      _ ≤ ENNReal.ofReal (2 * (5 : ℝ) ^ d / t) *
            ∫⁻ x in {x | t / 2 < |f x|}, ENNReal.ofReal |f x| :=
          volume_lt_maximalFunction_le hp hf ht
      _ ≤ ENNReal.ofReal (2 * (5 : ℝ) ^ d / t) * (ENNReal.ofReal ((t / 2) ^ (1 - p)) * A) :=
          mul_le_mul' le_rfl (setLIntegral_upper_le hp.le hf.aestronglyMeasurable (half_pos ht))
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (2 * (5 : ℝ) ^ d / t * (t / 2) ^ (1 - p)) * A)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 2 * (5 : ℝ) ^ d / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun t : ℝ => (t / 2) ^ (1 - p)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp (tendsto_id.atTop_div_const two_pos)
      simpa only [Function.comp_def, neg_sub, id] using this
    have h3 := ENNReal.tendsto_ofReal (by simpa using h1.mul h2)
    rw [ENNReal.ofReal_zero] at h3
    simpa using ENNReal.Tendsto.mul_const h3 (Or.inr hA)
  have h0 : volume {x | maximalFunction f x = ⊤} ≤ 0 :=
    ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun t ht => hbound t ht)
  rw [ae_iff]
  simpa only [ne_eq, not_not] using le_antisymm h0 zero_le

/-- **(D.18)**: `‖M f‖_{L^p}^p = 2^p p ∫_0^∞ λ^{p-1} |{M f > 2λ}| dλ`, by the layer-cake formula
for `M f/2` (finite a.e., `ae_maximalFunction_ne_top`). -/
theorem lintegral_rpow_maximalFunction_eq {q : ℝ} (hq0 : 0 < q) {f : Vec d → ℝ}
    (hfin : ∀ᵐ x, maximalFunction f x ≠ ⊤) :
    ∫⁻ x, maximalFunction f x ^ q = ENNReal.ofReal ((2 : ℝ) ^ q * q) *
      ∫⁻ l in Ioi (0 : ℝ), volume {x | ENNReal.ofReal (2 * l) < maximalFunction f x} *
        ENNReal.ofReal (l ^ (q - 1)) := by
  set F : Vec d → ℝ := fun x => (maximalFunction f x).toReal / 2
  have hF : AEMeasurable F volume :=
    ((measurable_maximalFunction f).ennreal_toReal.div_const 2).aemeasurable
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul volume
    (ae_of_all _ fun x => div_nonneg ENNReal.toReal_nonneg zero_le_two) hF hq0
  have hpt : ∀ᵐ x, maximalFunction f x ^ q =
      ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (F x ^ q) := by
    filter_upwards [hfin] with x hx
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow zero_le_two
      (div_nonneg ENNReal.toReal_nonneg zero_le_two), mul_div_cancel₀ _ two_ne_zero,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le, ENNReal.ofReal_toReal hx]
  have hsets : ∀ l : ℝ, 0 < l → volume {x | l < F x} =
      volume {x | ENNReal.ofReal (2 * l) < maximalFunction f x} := fun l hl => by
    refine measure_congr ?_
    filter_upwards [hfin] with x hx
    rw [← ENNReal.ofReal_toReal hx, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    simp only [F, eq_iff_iff]
    constructor <;> intro h <;> linarith
  rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlayer,
    setLIntegral_congr_fun measurableSet_Ioi (fun l hl => by rw [hsets l hl]),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **(D.19)**: `‖f‖_{L^p}^p = (p - 1) ∫_0^∞ λ^{p-2} ∫_{{|f|>λ}} |f| dλ`, by Tonelli's theorem
(the layer-cake formula for `|f|` with respect to the measure `|f| dx`). -/
theorem lintegral_rpow_eq_tail {q : ℝ} (hq : 1 < q) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, ENNReal.ofReal (|f x| ^ q) = ENNReal.ofReal (q - 1) *
      ∫⁻ l in Ioi (0 : ℝ), (∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x|) *
        ENNReal.ofReal (l ^ (q - 2)) := by
  set ν := (volume : Measure (Vec d)).withDensity fun x => ENNReal.ofReal |f x|
  have habs : AEMeasurable (fun x => |f x|) volume := by
    simpa only [Real.norm_eq_abs] using hf.norm.aemeasurable
  have hdens : AEMeasurable (fun x => ENNReal.ofReal |f x|) volume := habs.ennreal_ofReal
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul ν
    (ae_of_all _ fun x => abs_nonneg (f x)) (habs.mono_ac (withDensity_absolutelyContinuous _ _))
    (sub_pos.mpr hq)
  have htail : ∀ l : ℝ, ν {x | l < |f x|} = ∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x| :=
    fun l => withDensity_apply₀ _ (habs.nullMeasurableSet_preimage measurableSet_Ioi)
  simp_rw [htail, show q - 1 - 1 = q - 2 by ring] at hlayer
  rw [← hlayer, lintegral_withDensity_eq_lintegral_mul₀ hdens (habs.pow_const _).ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rcases (abs_nonneg (f x)).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
  · rw [← Real.rpow_one_add' h.le (by linarith), add_sub_cancel]

/-- **(D.16) for `q ∈ (1, ∞)`, as a moment bound**: (D.18), (D.17) at the levels `2λ`, (D.19). -/
theorem lintegral_rpow_maximalFunction_le {q : ℝ} (hq : 1 < q) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    ∫⁻ x, maximalFunction f x ^ q ≤
      ENNReal.ofReal ((2 : ℝ) ^ q * (5 : ℝ) ^ d * q / (q - 1)) * ∫⁻ x, ENNReal.ofReal (|f x| ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  set T := ∫⁻ l in Ioi (0 : ℝ), (∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x|) *
    ENNReal.ofReal (l ^ (q - 2))
  have hD19 := lintegral_rpow_eq_tail hq hf.aestronglyMeasurable
  rw [lintegral_rpow_maximalFunction_eq hq0 (ae_maximalFunction_ne_top hq hf)]
  calc ENNReal.ofReal ((2 : ℝ) ^ q * q) *
        ∫⁻ l in Ioi (0 : ℝ), volume {x | ENNReal.ofReal (2 * l) < maximalFunction f x} *
          ENNReal.ofReal (l ^ (q - 1))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ q * q) * ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal ((5 : ℝ) ^ d) *
          ((∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x|) * ENNReal.ofReal (l ^ (q - 2))) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun l hl => ?_)
        have hl0 : 0 < l := hl
        have h17 := volume_lt_maximalFunction_le hq hf (mul_pos two_pos hl0)
        rw [show 2 * l / 2 = l by ring] at h17
        calc volume {x | ENNReal.ofReal (2 * l) < maximalFunction f x} * ENNReal.ofReal (l ^ (q - 1))
            ≤ ENNReal.ofReal (2 * (5 : ℝ) ^ d / (2 * l)) *
                (∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x|) * ENNReal.ofReal (l ^ (q - 1)) :=
              mul_le_mul' h17 le_rfl
          _ = ENNReal.ofReal (2 * (5 : ℝ) ^ d / (2 * l) * l ^ (q - 1)) *
                (∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x|) := by
              rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal ((5 : ℝ) ^ d * l ^ (q - 2)) *
                (∫⁻ x in {x | l < |f x|}, ENNReal.ofReal |f x|) := by
              congr 2
              rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one hl0.ne',
                mul_div_mul_left _ _ (two_ne_zero' ℝ)]
              field_simp
          _ = _ := by
              rw [ENNReal.ofReal_mul (by positivity)]
              ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ q * q * (5 : ℝ) ^ d) * T := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((2 : ℝ) ^ q * (5 : ℝ) ^ d * q / (q - 1)) *
          (ENNReal.ofReal (q - 1) * T) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
    _ = _ := by rw [← hD19]

/-- The estimate (D.16) for a finite exponent `q ∈ (1, ∞)`. -/
theorem eLpNorm_maximalFunction_le {q : ℝ} (hq : 1 < q) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    eLpNorm (maximalFunction f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (2 * ((5 : ℝ) ^ d * q / (q - 1)) ^ (1 / q)) *
        eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hmoment := lintegral_rpow_maximalFunction_le hq hf
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
      (measurable_maximalFunction f).aestronglyMeasurable, hqReal,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable, hqReal]
  simp only [enorm_eq_self]
  simp_rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  refine (ENNReal.rpow_le_rpow hmoment (one_div_nonneg.mpr hq0.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq0.le)]
  congr 2
  have hbase : 0 ≤ (5 : ℝ) ^ d * q / (q - 1) := div_nonneg (by positivity) (sub_pos.mpr hq).le
  rw [show (2 : ℝ) ^ q * (5 : ℝ) ^ d * q / (q - 1) = (2 : ℝ) ^ q * ((5 : ℝ) ^ d * q / (q - 1)) by
      ring, Real.mul_rpow (by positivity) hbase, ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel hq0.ne', Real.rpow_one]

/-- **Lemma D.4.** For `p ∈ (1, ∞]` and `f ∈ L^p(ℝ^d)`, the maximal function satisfies the strong
`(p, p)`-type estimate (D.16), `‖M f‖_{L^p(ℝ^d)} ≤ 2 (5^d p/(p - 1))^{1/p} ‖f‖_{L^p(ℝ^d)}`, with
the constant read as `2` for `p = ∞`. -/
theorem lemmaD4 {p : ℝ≥0∞} (hp : 1 < p) {f : Vec d → ℝ} (hf : MemLp f p volume) :
    eLpNorm (maximalFunction f) p volume ≤
      ENNReal.ofReal (maximalConstant d p) * eLpNorm f p volume := by
  by_cases htop : p = ⊤
  · subst htop
    simp only [maximalConstant, ↓reduceIte]
    rw [eLpNorm_exponent_top (measurable_maximalFunction f).aestronglyMeasurable,
      eLpNorm_exponent_top hf.aestronglyMeasurable, ENNReal.ofReal_ofNat]
    calc eLpNormEssSup (maximalFunction f) volume ≤ eLpNormEssSup f volume :=
          eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => by
            simpa only [enorm_eq_self] using maximalFunction_le_eLpNormEssSup f x)
      _ ≤ 2 * eLpNormEssSup f volume := le_mul_of_one_le_left zero_le one_le_two
  · have hq : 1 < p.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hp
      simpa using this
    have hpq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal htop
    simp only [maximalConstant, htop, ↓reduceIte]
    have := eLpNorm_maximalFunction_le hq (f := f) (by rw [hpq]; exact hf)
    rwa [hpq] at this

end QSH
