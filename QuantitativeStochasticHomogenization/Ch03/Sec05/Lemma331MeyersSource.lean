import QuantitativeStochasticHomogenization.AppB.TheoremB9
import QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Lemma 3.31: the source terms of the cut-off Meyers estimate

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, proof of Lemma 3.31 (AKM 7678-7687),
the first display: `‖∇u‖_{L^{2+δ}(B_{εR/2} ∩ U)} ≤ C (‖∇u‖_{L²(B_{3εR/4} ∩ U)} + ‖∇g‖_{L^∞})` from
the global Meyers estimate (Theorem C.7). Theorem C.7 is applied to the cut-off solution
`v = φ (u - g̃)` on a domain `D`, which solves `-∇·(a∇v) = f + ∇·F` with
`f = -∇φ · a∇(u - g̃)` and `F` containing `-(u - g̃) a∇φ`. The right side of Theorem C.7 needs
`‖f + ∇·F‖_{W̲^{-1,p}(D)}` for some `p > 2`; this file gives the two bounds that go into it:

* `negativeSobolevOneNorm_le_of_sobolev` (and `negativeSobolevOneNorm_le_of_subset_ball`): for
  `2 < p` with `(d - 2) p ≤ 2d` (every `p > 2` if `d = 2`),
  `‖f‖_{W̲^{-1,p}(D)} ≤ C |D|^{1/d} ‖f‖_{L̲²(D)}`, hence `≤ C t ‖f‖_{L̲²(D)}` for `D ⊆ B_t(z)`.
  The tests `ψ` have `‖ψ‖_{W̲^{1,p'}(D)} ≤ 1`, `p' = p/(p-1) ≥ 2d/(d+2)`, and the
  Gagliardo–Nirenberg–Sobolev inequality in `W^{1,2d/(d+2)}_0(D)` bounds `‖ψ‖_{L̲²(D)}`.
* `eLpMeanNormOn_cutoff_source_le`: the `L̲^p(D)` bound of `(u - g̃)∇φ` through the Sobolev
  inequality for `φ₂ (u - g̃) ∈ H¹₀(D)`, `φ₂ = 1` where `∇φ ≠ 0`:
  `‖(u - g̃)∇φ‖_{L̲^p(D)} ≤ C M₁ |D|^{1/d} (M₂ ‖u - g̃‖_{L̲²(D)} + ‖∇(u - g̃)‖_{L̲²(W)})`,
  `W ⊇ {φ₂ ≠ 0} ∩ D`. The last term is then bounded by the Caccioppoli estimate with data
  (`caccioppoli_of_cutoff`, `boundaryCaccioppoli_data`).

The inputs about `g̃` and about `φ₂ (u - g̃) ∈ H¹₀(D)` are hypotheses here.

The Sobolev inequality is the zero-boundary Gagliardo–Nirenberg–Sobolev inequality of the
elliptic regularity library, `PDE.exists_sobolev_constant`, rescaled to the normalized norms as in
Theorem B.9 (`theorem_B_9_one`), on a general open set of finite measure (`sobolev_zero_mean`).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Lemma331MeyersSource

variable {d : ℕ}

/-- Filled gap (L331-unif): an `H¹₀(D)` function is in `W^{1,r}_0(D)` for `1 ≤ r ≤ 2` when
`|D| < ∞`, with the same weak gradient. -/
theorem isW01p_of_h01 {D : Set (Vec d)} (hDt : volume D ≠ ⊤) {r : ℝ≥0∞} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) {w : Vec d → ℝ} {G : Vec d → Vec d} (h : H01 D w G) : IsW01p D r w G := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 hDt
  obtain ⟨hw, hG, hgrad, v, hv, hv1, hv2⟩ := h
  refine ⟨⟨hw.mono_exponent hr2, hG.mono_exponent hr2, hgrad⟩, v, hv, ?_⟩
  set K : ℝ≥0∞ := volume D ^ (1 / r.toReal - 1 / (2 : ℝ≥0∞).toReal) with hKdef
  have hK : K ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hDt
    have hr0 : 0 < r.toReal := ENNReal.toReal_pos (by positivity)
      (ne_top_of_le_ne_top (by simp) hr2)
    have hr2' : r.toReal ≤ 2 := by
      have := ENNReal.toReal_mono (by simp) hr2
      simpa using this
    simp only [ENNReal.toReal_ofNat]
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hr0 hr2'
  have key : ∀ f : Vec d → ℝ, AEStronglyMeasurable f (volume.restrict D) →
      eLpNorm f r (volume.restrict D) ≤ eLpNorm f 2 (volume.restrict D) * K := fun f hf => by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr2 hf
    rwa [Measure.restrict_apply_univ] at h
  have lim : ∀ F : ℕ → Vec d → ℝ, (∀ n, AEStronglyMeasurable (F n) (volume.restrict D)) →
      Tendsto (fun n => eLpNorm (F n) 2 (volume.restrict D)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (F n) r (volume.restrict D)) atTop (𝓝 0) := fun F hF hlim => by
    have h := ENNReal.Tendsto.mul_const (b := K) hlim (Or.inr hK)
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => key _ (hF n)
  have hval : Tendsto (fun n => eLpNorm (fun x => v n x - w x) 2 (volume.restrict D)) atTop
      (𝓝 0) :=
    tendsto_eLpNorm_two_of_tendsto_integral_sq (fun n => ((hv n).memLp_two _).sub hw) hv1
  have hgr : ∀ i : Fin d, Tendsto
      (fun n => eLpNorm (fun x => (gradient (v n) x - G x) i) 2 (volume.restrict D)) atTop
      (𝓝 0) := fun i => by
    refine tendsto_eLpNorm_two_of_tendsto_integral_sq
      (fun n => MemLp.eval (((hv n).memLp_gradient _).sub hG) i) ?_
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hv2
    refine integral_mono
      ((MemLp.eval (((hv n).memLp_gradient _).sub hG) i).integrable_sq) ?_ fun x => ?_
    · exact integrable_euclideanSq_of_memLp (((hv n).memLp_gradient _).sub hG)
    · exact sq_apply_le_vecNormSq _ i
  unfold w1pNorm
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
    lim _ (fun n => MemLp.aestronglyMeasurable
      (MemLp.eval (((hv n).memLp_gradient _).sub hG) i)) (hgr i)
  simp only [Finset.sum_const_zero] at hs
  have hs0 := (lim _ (fun n => (((hv n).memLp_two _).sub hw).aestronglyMeasurable) hval).add hs
  rw [add_zero] at hs0
  exact hs0

/-- Filled gap (L331-unif): the normalized norms are nondecreasing in the exponent on a set of
positive finite measure. -/
theorem eLpMeanNormOn_mono_exponent {D : Set (Vec d)} (hD0 : volume D ≠ 0) (hDt : volume D ≠ ⊤)
    {E : Type*} [NormedAddCommGroup E] {p q : ℝ≥0∞} (hpq : p ≤ q) (f : Vec d → E) :
    PDE.eLpMeanNormOn D p f ≤ PDE.eLpMeanNormOn D q f := by
  have := PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
    (pos_iff_ne_zero.2 hD0) (lt_top_iff_ne_top.2 hDt)
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- Filled gap (L331-unif): **the Sobolev inequality in `W^{1,r}_0(D)`, normalized**: for
`1 ≤ r < d` there is `C(r, d)` such that every `v ∈ W^{1,r}_0(D)`, `D` open with
`0 < |D| < ∞`, satisfies `‖v‖_{L̲^{dr/(d-r)}(D)} ≤ C |D|^{1/d} ‖∇v‖_{L̲^r(D)}`. The
zero-boundary Gagliardo–Nirenberg–Sobolev inequality `PDE.exists_sobolev_constant`, rescaled as in
`theorem_B_9_one`. -/
theorem sobolev_zero_mean (hd : 2 ≤ d) {r : ℝ} (hr : 1 ≤ r) (hrd : r < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Set (Vec d), IsOpen D → volume D ≠ 0 → volume D ≠ ⊤ →
      ∀ (v : Vec d → ℝ) (g : Vec d → Vec d), IsW01p D (ENNReal.ofReal r) v g →
        PDE.eLpMeanNormOn D (ENNReal.ofReal (d * r / (d - r))) v ≤
          ENNReal.ofReal C * volume D ^ (1 / (d : ℝ)) *
            PDE.eLpMeanNormOn D (ENNReal.ofReal r) (fun x => euclideanNorm (g x)) := by
  have hr0 : 0 < r := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C2, hC2, hS⟩ := PDE.exists_sobolev_constant d hd
  refine ⟨C2 * (r * ((d : ℝ) - 1) / ((d : ℝ) - r)),
    mul_pos hC2 (div_pos (mul_pos hr0 (by linarith)) (by linarith)),
    fun D hDo hD0 hDt v g hv => ?_⟩
  have hz := (hS r hr hrd).2 D hDo hv.1.toW1pFunction hv.hasSupportedSmoothApproximation
  exact eLpMeanNormOn_le_of_eLpNorm_le hD0 hDt hr0 (PDE.sobolevConjugate_pos hr0 hrd)
    (one_div_sobolevConjugate hr0 hrd) hz

/-- Filled gap (L331-unif): **the Sobolev inequality in `H¹₀(D)`, normalized**: for `2 ≤ q` with
`(d - 2) q ≤ 2d` there is `C(q, d)` such that every `w ∈ H¹₀(D)`, `D` open with `0 < |D| < ∞`,
satisfies `‖w‖_{L̲^q(D)} ≤ C |D|^{1/d} ‖∇w‖_{L̲²(D)}`. `sobolev_zero_mean` with
`r = dq/(d+q) ∈ [1, 2]`. -/
theorem sobolev_h01_mean (hd : 2 ≤ d) {q : ℝ} (hq : 2 ≤ q) (hqd : ((d : ℝ) - 2) * q ≤ 2 * d) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Set (Vec d), IsOpen D → volume D ≠ 0 → volume D ≠ ⊤ →
      ∀ (w : Vec d → ℝ) (G : Vec d → Vec d), H01 D w G →
        PDE.eLpMeanNormOn D (ENNReal.ofReal q) w ≤
          ENNReal.ofReal C * volume D ^ (1 / (d : ℝ)) *
            PDE.eLpMeanNormOn D 2 (fun x => euclideanNorm (G x)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdq : 0 < (d : ℝ) + q := by linarith
  set r := (d : ℝ) * q / (d + q) with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef, le_div_iff₀ hdq]; nlinarith
  have hrd : r < d := by rw [hrdef, div_lt_iff₀ hdq]; nlinarith
  have hr2 : r ≤ 2 := by rw [hrdef, div_le_iff₀ hdq]; nlinarith
  have hconj : (d : ℝ) * r / (d - r) = q := by
    have hdr : (d : ℝ) - r = d ^ 2 / (d + q) := by
      rw [hrdef]; field_simp; ring
    rw [hdr, hrdef]
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨C, hC, hS⟩ := sobolev_zero_mean hd hr1 hrd
  refine ⟨C, hC, fun D hDo hD0 hDt w G hw => ?_⟩
  have hr2' : ENNReal.ofReal r ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hr2
  have hr1' : 1 ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr1
  have h := hS D hDo hD0 hDt w G (isW01p_of_h01 hDt hr1' hr2' hw)
  rw [hconj] at h
  exact h.trans (mul_le_mul' le_rfl (eLpMeanNormOn_mono_exponent hD0 hDt hr2' _))

/-- Filled gap (L331-unif): the set average over `D` is the integral against the normalized volume on `D`. -/
theorem setAverage_eq_integral_normalizedVolumeOn (D : Set (Vec d)) (h : Vec d → ℝ) :
    ⨍ x in D, h x ∂volume = ∫ x, h x ∂(PDE.normalizedVolumeOn D) := by
  rw [average_eq', Measure.restrict_apply_univ]
  rfl

/-- Filled gap (L331-unif): **the `W̲^{-1,p}` norm of an `L²` source**: for `2 < p` with
`(d - 2) p ≤ 2d` (every `p > 2` if `d = 2`) there is `C(p, d)` such that
`‖f‖_{W̲^{-1,p}(D)} ≤ C |D|^{1/d} ‖f‖_{L̲²(D)}` for `D` open with `0 < |D| < ∞`. For a test `ψ`
with `‖ψ‖_{W̲^{1,p'}(D)} ≤ 1`, `p' = p/(p-1)`: `|⨍_D f ψ| ≤ ‖f‖_{L̲²(D)} ‖ψ‖_{L̲²(D)}`, and the
Sobolev inequality in `W^{1,r}_0(D)`, `r = 2d/(d+2) ≤ p'`, with `dr/(d-r) = 2`, gives
`‖ψ‖_{L̲²(D)} ≤ C |D|^{1/d} ‖∇ψ‖_{L̲^r(D)} ≤ C |D|^{1/d} ∑_i ‖∂_i ψ‖_{L̲^{p'}(D)}`. -/
theorem negativeSobolevOneNorm_le_of_sobolev (hd : 2 ≤ d) {p : ℝ} (hp : 2 < p)
    (hpd : ((d : ℝ) - 2) * p ≤ 2 * d) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Set (Vec d), IsOpen D → volume D ≠ 0 → volume D ≠ ⊤ →
      ∀ f : Vec d → ℝ, AEStronglyMeasurable f (volume.restrict D) →
        negativeSobolevOneNorm p D f 0 ≤
          ENNReal.ofReal C * volume D ^ (1 / (d : ℝ)) * PDE.eLpMeanNormOn D 2 f := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d + 2 := by linarith
  set r := 2 * (d : ℝ) / (d + 2) with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef, le_div_iff₀ hd0]; linarith
  have hrd : r < d := by rw [hrdef, div_lt_iff₀ hd0]; nlinarith
  have hconj : (d : ℝ) * r / (d - r) = 2 := by
    have hdr : (d : ℝ) - r = d ^ 2 / (d + 2) := by
      rw [hrdef]; field_simp; ring
    rw [hdr, hrdef]
    have hd0' : (d : ℝ) ≠ 0 := by positivity
    field_simp
  have hp1 : 0 < p - 1 := by linarith
  have hrp : r ≤ p / (p - 1) := by
    rw [hrdef, div_le_div_iff₀ hd0 hp1]
    nlinarith
  have hp'1 : 1 ≤ p / (p - 1) := hr1.trans hrp
  obtain ⟨C, hC, hS⟩ := sobolev_zero_mean hd hr1 hrd
  refine ⟨C, hC, fun D hDo hD0 hDt f hf => ?_⟩
  have := PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
    (pos_iff_ne_zero.2 hD0) (lt_top_iff_ne_top.2 hDt)
  set ν := PDE.normalizedVolumeOn D with hνdef
  set q := ENNReal.ofReal (p / (p - 1)) with hqdef
  have hq1 : 1 ≤ q := by
    rw [hqdef, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp'1
  have hfν : AEStronglyMeasurable f ν := hf.smul_measure _
  refine iSup_le fun ψ => ?_
  obtain ⟨ψ, hψ, hψn⟩ := ψ
  -- the pairing with `F = 0` is `∫ f ψ dν`
  have hpair : distributionPairing D f 0 ψ = ∫ x, f x * ψ x ∂ν := by
    simp only [distributionPairing, Pi.zero_apply, dot, zero_mul, Finset.sum_const_zero,
      sub_zero]
    exact setAverage_eq_integral_normalizedVolumeOn D _
  -- Hölder: `|∫ f ψ dν| ≤ ‖f‖_{L²(ν)} ‖ψ‖_{L²(ν)}`
  have hψc : Continuous ψ := hψ.1.continuous
  have hHol : ENNReal.ofReal |distributionPairing D f 0 ψ| ≤
      eLpNorm f 2 ν * eLpNorm ψ 2 ν := by
    rw [hpair, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1) (μ := ν)
      (fun a b : ℝ => a * b) 1 continuous_mul hfν hψc.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [one_mul, nnnorm_mul])
    rw [ENNReal.coe_one, one_mul, eLpNorm_one_eq_lintegral_enorm
      (show AEStronglyMeasurable (fun x => f x * ψ x) ν from hfν.mul hψc.aestronglyMeasurable)] at h
    exact h
  -- Sobolev for the test
  have hr2' : ENNReal.ofReal r ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by rw [hrdef, div_le_iff₀ hd0]; linarith)
  have hr1' : 1 ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr1
  have hSψ := hS D hDo hD0 hDt ψ (gradient ψ) (isW01p_of_h01 hDt hr1' hr2' hψ.h01)
  rw [hconj, ENNReal.ofReal_ofNat] at hSψ
  -- `‖∇ψ‖_{L̲^r} ≤ ‖∇ψ‖_{L̲^{p'}} ≤ ∑_i ‖∂_i ψ‖_{L̲^{p'}} ≤ ‖ψ‖_{W̲^{1,p'}} ≤ 1`
  have hgc : Continuous (gradient ψ) := hψ.continuous_gradient
  have hfin : ∀ i : Fin d, PDE.eLpMeanNormOn D q (coordinateDerivative i ψ) ≠ ⊤ := fun i => by
    have hc : Continuous (coordinateDerivative i ψ) := (continuous_apply i).comp hgc
    have hcs : HasCompactSupport (coordinateDerivative i ψ) :=
      hψ.hasCompactSupport_gradient.comp_left (g := fun v : Vec d => v i) rfl
    exact (hc.memLp_of_hasCompactSupport (μ := ν) (p := q) hcs).eLpNorm_lt_top.ne
  have hsum : ∑ i : Fin d, PDE.eLpMeanNormOn D q (coordinateDerivative i ψ) ≤ 1 := by
    have e : ∑ i : Fin d, PDE.eLpMeanNormOn D q (coordinateDerivative i ψ) =
        ENNReal.ofReal (∑ i : Fin d, (PDE.eLpMeanNormOn D q (coordinateDerivative i ψ)).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hfin i)).symm
    rw [e, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hψn)
    unfold sobolevOneTestNorm
    exact le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      ENNReal.toReal_nonneg)
  have hgrad : PDE.eLpMeanNormOn D (ENNReal.ofReal r) (fun x => euclideanNorm (gradient ψ x)) ≤ 1 :=
    calc PDE.eLpMeanNormOn D (ENNReal.ofReal r) (fun x => euclideanNorm (gradient ψ x))
        ≤ PDE.eLpMeanNormOn D q (fun x => euclideanNorm (gradient ψ x)) :=
          eLpMeanNormOn_mono_exponent hD0 hDt (ENNReal.ofReal_le_ofReal hrp) _
      _ ≤ ∑ i : Fin d, PDE.eLpMeanNormOn D q (coordinateDerivative i ψ) :=
          eLpNorm_euclideanNorm_le_sum hq1 hgc.aestronglyMeasurable
      _ ≤ 1 := hsum
  have hψ2 : eLpNorm ψ 2 ν ≤ ENNReal.ofReal C * volume D ^ (1 / (d : ℝ)) := by
    have h := hSψ.trans (mul_le_mul' le_rfl hgrad)
    rw [mul_one] at h
    exact h
  calc ENNReal.ofReal |distributionPairing D f 0 ψ| ≤ eLpNorm f 2 ν * eLpNorm ψ 2 ν := hHol
    _ ≤ eLpNorm f 2 ν * (ENNReal.ofReal C * volume D ^ (1 / (d : ℝ))) := mul_le_mul' le_rfl hψ2
    _ = ENNReal.ofReal C * volume D ^ (1 / (d : ℝ)) * PDE.eLpMeanNormOn D 2 f := by
        rw [mul_comm]
        rfl

/-- Filled gap (L331-unif): `negativeSobolevOneNorm_le_of_sobolev` on a domain `D ⊆ B_t(z)`:
`‖f‖_{W̲^{-1,p}(D)} ≤ C t ‖f‖_{L̲²(D)}`, with `|D|^{1/d} ≤ |B_t|^{1/d} ≤ 2t`. -/
theorem negativeSobolevOneNorm_le_of_subset_ball (hd : 2 ≤ d) {p : ℝ} (hp : 2 < p)
    (hpd : ((d : ℝ) - 2) * p ≤ 2 * d) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Set (Vec d), IsOpen D → volume D ≠ 0 →
      ∀ (z : Vec d) (t : ℝ), 0 < t → D ⊆ ball z t →
      ∀ f : Vec d → ℝ, AEStronglyMeasurable f (volume.restrict D) →
        negativeSobolevOneNorm p D f 0 ≤ ENNReal.ofReal (C * t) * PDE.eLpMeanNormOn D 2 f := by
  obtain ⟨C, hC, hS⟩ := negativeSobolevOneNorm_le_of_sobolev hd hp hpd
  refine ⟨2 * C, by positivity, fun D hDo hD0 z t ht hDB f hf => ?_⟩
  have hDt : volume D ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top_of_pos z ht) (measure_mono hDB)
  refine (hS D hDo hD0 hDt f hf).trans (mul_le_mul' ?_ le_rfl)
  calc ENNReal.ofReal C * volume D ^ (1 / (d : ℝ))
      ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * t) := by
        refine mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow (measure_mono hDB) (by positivity)).trans
          (volume_ball_rpow_le (by omega) z ht))
    _ = ENNReal.ofReal (2 * C * t) := by
        rw [← ENNReal.ofReal_mul hC.le]
        ring_nf

/-- Filled gap (L331-unif): a vector field dominated by `M |w|` on `D`, `w ∈ H¹₀(D)`, is in
`L^p(D)` for `2 ≤ p`, `(d - 2) p ≤ 2d`:
`‖F‖_{L̲^p(D)} ≤ C M |D|^{1/d} ‖∇w‖_{L̲²(D)}` (`sobolev_h01_mean`). -/
theorem eLpMeanNormOn_le_of_dominated (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (hpd : ((d : ℝ) - 2) * p ≤ 2 * d) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Set (Vec d), IsOpen D → volume D ≠ 0 → volume D ≠ ⊤ →
      ∀ (w : Vec d → ℝ) (G : Vec d → Vec d), H01 D w G →
      ∀ (F : Vec d → Vec d) (M : ℝ), 0 ≤ M → AEStronglyMeasurable F (volume.restrict D) →
        (∀ x ∈ D, euclideanNorm (F x) ≤ M * |w x|) →
        PDE.eLpMeanNormOn D (ENNReal.ofReal p) (fun x => euclideanNorm (F x)) ≤
          ENNReal.ofReal (C * M) * volume D ^ (1 / (d : ℝ)) *
            PDE.eLpMeanNormOn D 2 (fun x => euclideanNorm (G x)) := by
  obtain ⟨C, hC, hS⟩ := sobolev_h01_mean hd hp hpd
  refine ⟨C, hC, fun D hDo hD0 hDt w G hw F M hM hFm hFw => ?_⟩
  set ν := PDE.normalizedVolumeOn D
  have hae : ∀ᵐ x ∂ν, ‖euclideanNorm (F x)‖ ≤ M * ‖w x‖ := by
    refine Measure.ae_smul_measure ((ae_restrict_iff' hDo.measurableSet).2
      (Eventually.of_forall fun x hx => ?_)) _
    rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm _ from Real.sqrt_nonneg _), Real.norm_eq_abs]
    exact hFw x hx
  have hm : AEStronglyMeasurable (fun x => euclideanNorm (F x)) ν :=
    (PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hFm).smul_measure _
  have h1 : PDE.eLpMeanNormOn D (ENNReal.ofReal p) (fun x => euclideanNorm (F x)) ≤
      ENNReal.ofReal M * PDE.eLpMeanNormOn D (ENNReal.ofReal p) w := by
    refine (eLpNorm_mono_ae_real hm hae).trans (le_of_eq ?_)
    rw [show (fun x => M * ‖w x‖) = M • fun x => ‖w x‖ from rfl, eLpNorm_const_smul,
      eLpNorm_norm, Real.enorm_eq_ofReal hM]
    all_goals first | rfl | exact hw.1.aestronglyMeasurable.smul_measure _
  calc PDE.eLpMeanNormOn D (ENNReal.ofReal p) (fun x => euclideanNorm (F x))
      ≤ ENNReal.ofReal M * PDE.eLpMeanNormOn D (ENNReal.ofReal p) w := h1
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal C * volume D ^ (1 / (d : ℝ)) *
          PDE.eLpMeanNormOn D 2 (fun x => euclideanNorm (G x))) :=
        mul_le_mul' le_rfl (hS D hDo hD0 hDt w G hw)
    _ = ENNReal.ofReal (C * M) * volume D ^ (1 / (d : ℝ)) *
          PDE.eLpMeanNormOn D 2 (fun x => euclideanNorm (G x)) := by
        rw [ENNReal.ofReal_mul hC.le]
        ring

/-- Filled gap (L331-unif): on `W ⊆ D`, the normalized `L²(D)` norm of a function vanishing off `W` is at most its
normalized `L²(W)` norm. -/
theorem eLpMeanNormOn_indicator_le {D W : Set (Vec d)} (hW : MeasurableSet W) (hWD : W ⊆ D)
    (h : Vec d → ℝ) :
    PDE.eLpMeanNormOn D 2 (W.indicator h) ≤ PDE.eLpMeanNormOn W 2 h := by
  unfold PDE.eLpMeanNormOn PDE.normalizedVolumeOn
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hW, Measure.restrict_smul,
    Measure.restrict_restrict hW, inter_eq_left.2 hWD]
  refine eLpNorm_mono_measure _ (Measure.le_iff'.2 fun s => ?_)
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.inv_le_inv.2 (measure_mono hWD)) _

/-- Filled gap (L331-unif): **the `L^p` bound of `(u - g̃)∇φ`** in the cut-off Meyers estimate of
Lemma 3.31. Let `e = u - g̃` and `E = ∇(u - g̃)` on `D`, let `φ₂ (u - g̃) ∈ H¹₀(D)` with weak
gradient `φ₂ E + e ∇φ₂` (hypothesis), `φ₂ = 1` where `∇φ ≠ 0`, `|φ₂| ≤ 1`, `φ₂ = 0` on `D \ W`,
`|∇φ| ≤ M₁` and `|∇φ₂| ≤ M₂` on `D`. Then for `2 ≤ p`, `(d - 2) p ≤ 2d`:
`‖(u - g̃)∇φ‖_{L̲^p(D)} ≤ C M₁ |D|^{1/d} (M₂ ‖u - g̃‖_{L̲²(D)} + ‖∇(u - g̃)‖_{L̲²(W)})`. -/
theorem eLpMeanNormOn_cutoff_source_le (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (hpd : ((d : ℝ) - 2) * p ≤ 2 * d) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Set (Vec d), IsOpen D → volume D ≠ 0 → volume D ≠ ⊤ →
      ∀ W : Set (Vec d), MeasurableSet W → W ⊆ D →
      ∀ (e : Vec d → ℝ) (E : Vec d → Vec d) (φ φ₂ : Vec d → ℝ) (M₁ M₂ : ℝ), 0 ≤ M₁ → 0 ≤ M₂ →
        AEStronglyMeasurable e (volume.restrict D) →
        H01 D (fun x => φ₂ x * e x) (fun x => φ₂ x • E x + e x • gradient φ₂ x) →
        (∀ x ∈ D, gradient φ x ≠ 0 → φ₂ x = 1) → (∀ x ∈ D, |φ₂ x| ≤ 1) →
        (∀ x ∈ D \ W, φ₂ x = 0) →
        (∀ x ∈ D, euclideanNorm (gradient φ x) ≤ M₁) →
        (∀ x ∈ D, euclideanNorm (gradient φ₂ x) ≤ M₂) →
        AEStronglyMeasurable (gradient φ) (volume.restrict D) →
        PDE.eLpMeanNormOn D (ENNReal.ofReal p) (fun x => euclideanNorm (e x • gradient φ x)) ≤
          ENNReal.ofReal (C * M₁) * volume D ^ (1 / (d : ℝ)) *
            (ENNReal.ofReal M₂ * PDE.eLpMeanNormOn D 2 e +
              PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (E x))) := by
  obtain ⟨C, hC, hS⟩ := eLpMeanNormOn_le_of_dominated hd hp hpd
  refine ⟨C, hC, fun D hDo hD0 hDt W hW hWD e E φ φ₂ M₁ M₂ hM₁ hM₂ he hw h1 hφ₂1 hφ₂W
    hdφ hdφ₂ hdφm => ?_⟩
  have hDm : MeasurableSet D := hDo.measurableSet
  -- `|e ∇φ| ≤ M₁ |φ₂ e|` on `D`
  have hdom : ∀ x ∈ D, euclideanNorm (e x • gradient φ x) ≤ M₁ * |φ₂ x * e x| := fun x hx => by
    rw [euclideanNorm_smul_abs]
    by_cases h0 : gradient φ x = 0
    · rw [h0, show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot],
        mul_zero]
      positivity
    · rw [h1 x hx h0, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdφ x hx) (abs_nonneg _)
  have hFm : AEStronglyMeasurable (fun x => e x • gradient φ x) (volume.restrict D) :=
    he.smul hdφm
  refine (hS D hDo hD0 hDt _ _ hw _ M₁ hM₁ hFm hdom).trans (mul_le_mul' le_rfl ?_)
  -- `|φ₂ E + e ∇φ₂| ≤ 1_W |E| + M₂ |e|` on `D`
  set ν := PDE.normalizedVolumeOn D
  have hae : ∀ᵐ x ∂ν, ‖euclideanNorm (φ₂ x • E x + e x • gradient φ₂ x)‖ ≤
      W.indicator (fun x => euclideanNorm (E x)) x + M₂ * ‖e x‖ := by
    refine Measure.ae_smul_measure ((ae_restrict_iff' hDm).2 (Eventually.of_forall fun x hx => ?_)) _
    rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm _ from Real.sqrt_nonneg _), Real.norm_eq_abs]
    refine (euclideanNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [euclideanNorm_smul_abs]
      by_cases hxW : x ∈ W
      · rw [indicator_of_mem hxW]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (hφ₂1 x hx)
      · rw [indicator_of_notMem hxW, hφ₂W x ⟨hx, hxW⟩, abs_zero, zero_mul]
    · rw [euclideanNorm_smul_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdφ₂ x hx) (abs_nonneg _)
  have hGm : AEStronglyMeasurable (fun x => euclideanNorm (φ₂ x • E x + e x • gradient φ₂ x)) ν :=
    (PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hw.2.1.aestronglyMeasurable).smul_measure _
  calc PDE.eLpMeanNormOn D 2 (fun x => euclideanNorm (φ₂ x • E x + e x • gradient φ₂ x))
      ≤ eLpNorm (fun x => W.indicator (fun x => euclideanNorm (E x)) x + M₂ * ‖e x‖) 2 ν :=
        eLpNorm_mono_ae_real hGm hae
    _ ≤ eLpNorm (W.indicator fun x => euclideanNorm (E x)) 2 ν +
          eLpNorm (fun x => M₂ * ‖e x‖) 2 ν := eLpNorm_add_le one_le_two
    _ ≤ PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (E x)) +
          ENNReal.ofReal M₂ * PDE.eLpMeanNormOn D 2 e := by
        refine add_le_add (eLpMeanNormOn_indicator_le hW hWD _) (le_of_eq ?_)
        rw [show (fun x => M₂ * ‖e x‖) = M₂ • fun x => ‖e x‖ from rfl, eLpNorm_const_smul,
          eLpNorm_norm, Real.enorm_eq_ofReal hM₂]
        all_goals first | rfl | exact he.smul_measure _
    _ = _ := add_comm _ _

end Lemma331MeyersSource

end QSH
