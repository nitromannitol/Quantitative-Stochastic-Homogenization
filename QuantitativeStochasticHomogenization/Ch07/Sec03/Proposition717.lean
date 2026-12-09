import QuantitativeStochasticHomogenization.Ch07.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch07.Sec03.LocalTwoScaleBounds
import QuantitativeStochasticHomogenization.Ch06.Sec02.Theorem64
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68b
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientDilation
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy

/-!
# Proposition 7.17: `L^p`-type estimates for the two-scale expansion

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.3, Proposition 7.17, (7.44), in the deterministic form
`proposition_7_17_statement`: for a bounded open `V`, `L = V + B_1` (sup-metric thickening) and
`ε ∈ (0, 1/2]`,
`‖ζ_ε ∗ |F^ε|²‖^{1/2}_{L^{p/2}(V)} ≤ C ε^α (1 + X_{ε,p'}(L)) ‖u‖_{W^{1+α,q}(ℝ^d)}`.

The proof is the print's:

* `|F^ε| ≤ 2Λd ∑_j |∂_j u - ζ_ε ∗ ∂_j u| + ε ∑_k f_k |∇(ζ_ε ∗ ∂_k u)|` with
  `f_k = ∑_{ij} (|S^ε_{e_k, ij}| + Λ |φ^ε_{e_k}|)` (`euclideanNorm_twoScaleFlux_le`), hence
  `|F^ε|² ≤ (3Λd)² a² + (2dε)² ∑_k (f_k |∇(ζ_ε ∗ ∂_k u)|)²` with `a = ∑_j |∂_j u - ζ_ε ∗ ∂_j u|`;
* on `V` the mollification sees `L` only, and the mollification is monotone and linear on these
  (locally integrable) terms;
* the first term: Young's inequality `‖ζ_ε ∗ h‖_{L^{p/2}} ≤ ‖h‖_{L^{p/2}}`
  (`eLpNorm_mollifierConv_le_eLpNorm`), then Lemma 6.8 with exponent `q` and the factor
  `|L|^{1/p - 1/q}` (the reading `W^{α,q}` of the print's `W^{α,p}`, print slip E2 below);
* the second term: Lemma 6.9 "with `U = B_{2ε}(z)`" at every centre `z`, Hölder's inequality over the
  centres and Jensen's inequality for the local norms of `∇u`
  (`exists_eLpNorm_mollifierConv_indicator_sq_mul_gradient_le` with `κ = 2`), and the lattice norm of
  `f_k` is at most `(1 + d²Λ) X_{ε,p'}(L)`.

Print slip (E2, AKM 18351-18354): the display "`‖ζ_ε ∗ ∇u − ∇u‖_{L^p(B_2)} ⩽ Cε^α‖∇u‖_{W^{α,p}(R^d)}`"
has `W^{α,p}(ℝ^d)` for `W^{α,q}(ℝ^d)`; the proof concludes with `‖u‖_{W^{1+α,q}(ℝ^d)}`.

Form (deterministic statement, AKM 18333-18337, 18380-18390, 18396-18397): (7.45) by Lemma 6.7 is not
used (`F^ε` of (6.28) is bounded directly), the corrector norm is kept as `X_{ε,p'}(L)` in place of its
`O_s` bound (6.25), and the conclusion is `C ε^α (1 + X_{ε,p'})` in place of `Z`.

Difference of form (AKM 18380-18390): the print measures the correctors by the continuous norm
`‖‖S^ε + φ^ε‖_{L̲²(·+3ε□₀)}‖_{L^{qp/(q−p)}(B_3)}`; the approved statement measures them by the lattice norm
`X_{ε,p'}` of (6.23), which forces a comparison of the continuous and the lattice sums
(`lintegral_localLatticeMajorant_eq`, `LocalTwoScaleBounds.lean`).
-/

open MeasureTheory Filter
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Young's inequality for the mollifier in `L^t` -/

/-- **Young's inequality for `ζ_ε`, lower integral form**: for `t ≥ 1`,
`∫ |ζ_ε ∗ h|^t ≤ ∫ |h|^t`. -/
theorem lintegral_enorm_mollifierConv_rpow_le {ε : ℝ} (hε : 0 < ε) {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h volume) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ x, ‖mollifierConv ε h x‖ₑ ^ t ≤ ∫⁻ y, ‖h y‖ₑ ^ t := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  set k : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (scaledMollifier ε z) with hk_def
  have hk : Measurable k :=
    ENNReal.measurable_ofReal.comp (contDiff_scaledMollifier (ε := ε)).continuous.measurable
  have hmass : ∫⁻ z, k z = 1 := by
    rw [hk_def, ← ofReal_integral_eq_lintegral_ofReal (integrable_scaledMollifier hε)
      (Eventually.of_forall fun z => scaledMollifier_nonneg hε z), integral_scaledMollifier hε,
      ENNReal.ofReal_one]
  obtain ⟨G, hGm, hFG⟩ := hh.enorm
  have hG : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖h y‖ₑ = G y := hFG
  have hkx : ∀ x : Vec d, Measurable fun y => k (x - y) := fun x =>
    hk.comp (measurable_const.sub measurable_id)
  have hpt1 : ∀ x, ‖mollifierConv ε h x‖ₑ ≤ ∫⁻ y, k (x - y) * G y := by
    intro x
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    refine lintegral_congr_ae (hG.mono fun y hy => ?_)
    show ‖scaledMollifier ε (x - y) * h y‖ₑ = k (x - y) * G y
    rw [enorm_mul, Real.enorm_eq_ofReal (scaledMollifier_nonneg hε _), hy]
  have hpt2 : ∀ x, (∫⁻ y, k (x - y) * G y) ^ t ≤ ∫⁻ y, k (x - y) * G y ^ t := by
    intro x
    have hmx : ∫⁻ y, k (x - y) = 1 := by
      rw [lintegral_sub_left_eq_self k x, hmass]
    have hpt : ∀ y, k (x - y) ^ (1 - 1 / t) * (k (x - y) * G y ^ t) ^ (1 / t) =
        k (x - y) * G y := by
      intro y
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel ht0.ne', ENNReal.rpow_one, ← mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ (by rw [sub_nonneg]; exact (div_le_one ht0).2 ht)
          (by positivity), sub_add_cancel, ENNReal.rpow_one]
    have hH : ∫⁻ y, k (x - y) ^ (1 - 1 / t) * (k (x - y) * G y ^ t) ^ (1 / t) ≤
        (∫⁻ y, k (x - y)) ^ (1 - 1 / t) * (∫⁻ y, k (x - y) * G y ^ t) ^ (1 / t) :=
      ENNReal.lintegral_mul_norm_pow_le (μ := volume) (hkx x).aemeasurable
        ((hkx x).mul (hGm.pow_const t)).aemeasurable
        (by rw [sub_nonneg]; exact (div_le_one ht0).2 ht) (by positivity) (by ring)
    rw [lintegral_congr hpt, hmx, ENNReal.one_rpow, one_mul] at hH
    calc (∫⁻ y, k (x - y) * G y) ^ t
        ≤ ((∫⁻ y, k (x - y) * G y ^ t) ^ (1 / t)) ^ t :=
          ENNReal.rpow_le_rpow hH ht0.le
      _ = ∫⁻ y, k (x - y) * G y ^ t := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel ht0.ne', ENNReal.rpow_one]
  have hjoint : Measurable (Function.uncurry fun x y : Vec d => k (x - y) * G y ^ t) :=
    (hk.comp (measurable_fst.sub measurable_snd)).mul ((hGm.comp measurable_snd).pow_const t)
  calc ∫⁻ x, ‖mollifierConv ε h x‖ₑ ^ t
      ≤ ∫⁻ x, ∫⁻ y, k (x - y) * G y ^ t :=
        lintegral_mono fun x => (ENNReal.rpow_le_rpow (hpt1 x) ht0.le).trans (hpt2 x)
    _ = ∫⁻ y, ∫⁻ x, k (x - y) * G y ^ t := lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ y, G y ^ t := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const _
            (show Measurable fun x : Vec d => k (x - y) from hk.comp (measurable_id.sub_const y)),
          lintegral_sub_right_eq_self k y, hmass, one_mul]
    _ = ∫⁻ y, ‖h y‖ₑ ^ t := lintegral_congr_ae (hG.mono fun y hy => by
        show G y ^ t = ‖h y‖ₑ ^ t
        rw [hy])

/-- **Young's inequality for `ζ_ε` in `L^t`**, `1 ≤ t < ∞`: `‖ζ_ε ∗ h‖_{L^t} ≤ ‖h‖_{L^t}`. -/
theorem eLpNorm_mollifierConv_le_eLpNorm {ε : ℝ} (hε : 0 < ε) {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h volume) {t : ℝ≥0∞} (ht : 1 ≤ t) (htop : t ≠ ⊤) :
    eLpNorm (mollifierConv ε h) t volume ≤ eLpNorm h t volume := by
  have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have ht1 : 1 ≤ t.toReal := by
    have := ENNReal.toReal_mono htop ht
    simpa using this
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal ht0 htop
      (aestronglyMeasurable_mollifierConv_of_aestronglyMeasurable hh),
    eLpNorm_eq_lintegral_rpow_enorm_toReal ht0 htop hh]
  exact ENNReal.rpow_le_rpow (lintegral_enorm_mollifierConv_rpow_le hε hh ht1)
    (by have : 0 < t.toReal := by linarith
        positivity)

/-! ## Monotonicity and linearity of the mollification -/

private theorem mollifierConv_nonneg_of_nonneg {ε : ℝ} (hε : 0 < ε) {g : Vec d → ℝ}
    (hg : ∀ y, 0 ≤ g y) (x : Vec d) : 0 ≤ mollifierConv ε g x :=
  integral_nonneg fun y => mul_nonneg (scaledMollifier_nonneg hε _) (hg y)

private theorem mollifierConv_le_of_le {ε : ℝ} (hε : 0 < ε) {g h : Vec d → ℝ}
    (hg : ∀ y, 0 ≤ g y) (hgh : ∀ y, g y ≤ h y) (hh : Integrable h) (x : Vec d) :
    mollifierConv ε g x ≤ mollifierConv ε h x :=
  integral_mono_of_nonneg (Eventually.of_forall fun y =>
      mul_nonneg (scaledMollifier_nonneg hε _) (hg y))
    (integrable_scaledMollifier_sub_mul hε hh.integrableOn)
    (Eventually.of_forall fun y => mul_le_mul_of_nonneg_left (hgh y) (scaledMollifier_nonneg hε _))

private theorem mollifierConv_add_sum {ε : ℝ} (hε : 0 < ε) {h1 : Vec d → ℝ}
    {h2 : Fin d → Vec d → ℝ} (c1 c2 : ℝ) (hi1 : Integrable h1) (hi2 : ∀ k, Integrable (h2 k))
    (x : Vec d) :
    mollifierConv ε (fun y => c1 * h1 y + c2 * ∑ k, h2 k y) x =
      c1 * mollifierConv ε h1 x + c2 * ∑ k, mollifierConv ε (h2 k) x := by
  unfold mollifierConv
  have e : (fun y => scaledMollifier ε (x - y) * (c1 * h1 y + c2 * ∑ k, h2 k y)) =
      fun y => c1 * (scaledMollifier ε (x - y) * h1 y) +
        c2 * ∑ k, scaledMollifier ε (x - y) * h2 k y := by
    funext y
    rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have i1 := integrable_scaledMollifier_sub_mul hε (x := x) hi1.integrableOn
  have i2 := fun k => integrable_scaledMollifier_sub_mul hε (x := x) (hi2 k).integrableOn
  rw [e, integral_add (i1.const_mul c1) ((integrable_finsetSum _ fun k _ => i2 k).const_mul c2),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => i2 k]

/-! ## Local square integrability -/

private theorem memLp_two_of_continuous {L : Set (Vec d)} (hLb : Bornology.IsBounded L)
    (hLm : MeasurableSet L) {g : Vec d → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict L) := by
  have : IsFiniteMeasure (volume.restrict L) :=
    isFiniteMeasure_restrict.2 hLb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hLb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_mem hLm).mono fun x hx => hC x (subset_closure hx))

private theorem memLp_two_mul_continuous {L : Set (Vec d)} (hLb : Bornology.IsBounded L)
    (hLm : MeasurableSet L) {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict L))
    (hg : Continuous g) : MemLp (fun x => f x * g x) 2 (volume.restrict L) := by
  obtain ⟨C, hC⟩ := hLb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine hf.of_le_mul (c := C) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hLm] with x hx
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)

private theorem memLp_comp_inv_smul_ball' {f : Vec d → ℝ}
    (hf : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (hR : 0 < R) : MemLp (fun x => f (ε⁻¹ • x)) 2 (volume.restrict (ball 0 R)) := by
  have hsub : ε⁻¹ • ball (0 : Vec d) R ⊆ ball 0 (ε⁻¹ * R) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : euclideanNorm x < R := by simpa [ball] using hx
    show euclideanNorm (ε⁻¹ • x - 0) < ε⁻¹ * R
    rw [sub_zero, euclideanNorm_smul_of_zero_le _ (inv_nonneg.2 hε.le)]
    exact mul_lt_mul_of_pos_left hx' (inv_pos.2 hε)
  exact MemLp.comp_smul_restrict (inv_pos.2 hε).ne' (measurableSet_ball_zero (d := d) R)
    ((hf (ε⁻¹ * R) (mul_pos (inv_pos.2 hε) hR)).mono_measure (Measure.restrict_mono hsub le_rfl))

/-- A bounded set lies in a Euclidean ball around the origin. -/
private theorem exists_subset_ball_zero {L : Set (Vec d)} (hLb : Bornology.IsBounded L) :
    ∃ R : ℝ, 0 < R ∧ L ⊆ ball 0 R := by
  obtain ⟨r, hr⟩ := hLb.subset_closedBall (0 : Vec d)
  refine ⟨d * |r| + 1, by positivity, fun x hx => ?_⟩
  have hxr : ‖x‖ ≤ |r| := (mem_closedBall_zero_iff.1 (hr hx)).trans (le_abs_self r)
  have h1 : euclideanNorm x ≤ d * |r| :=
    euclideanNorm_le_card_mul (abs_nonneg r) fun i =>
      (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hxr
  show euclideanNorm (x - 0) < d * |r| + 1
  rw [sub_zero]
  linarith

/-! ## Proposition 7.17 -/

private theorem euclideanSq_eq_sq_euclideanNorm (v : Vec d) :
    euclideanSq v = euclideanNorm v ^ 2 := by
  have h0 : 0 ≤ euclideanSq v := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact (Real.sq_sqrt h0).symm

/-- The pointwise algebra: `(P + ε ∑_k g_k)² ≤ (3Λd)² a² + (2dε)² ∑_k g_k²` for `P = 2Λd a`. -/
private theorem sq_twoScale_bound_le (hd : 1 ≤ d) {Λ ε a : ℝ} (g : Fin d → ℝ) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : N ≤ 2 * Λ * d * a + ε * ∑ k, g k) :
    N ^ 2 ≤ (3 * Λ * d) ^ 2 * a ^ 2 + (2 * d * ε) ^ 2 * ∑ k, g k ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcs : (∑ k, g k) ^ 2 ≤ d * ∑ k, g k ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := g)
    simpa using this
  have hs0 : 0 ≤ ∑ k, g k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h1 : N ^ 2 ≤ (2 * Λ * d * a + ε * ∑ k, g k) ^ 2 := pow_le_pow_left₀ hN0 hN 2
  have h2 : (2 * Λ * d * a + ε * ∑ k, g k) ^ 2 ≤
      2 * (2 * Λ * d * a) ^ 2 + 2 * (ε * ∑ k, g k) ^ 2 := by
    nlinarith [sq_nonneg (2 * Λ * d * a - ε * ∑ k, g k)]
  have h3 : 2 * (2 * Λ * d * a) ^ 2 ≤ (3 * Λ * d) ^ 2 * a ^ 2 := by
    have : 0 ≤ (Λ * d * a) ^ 2 := sq_nonneg _
    nlinarith
  have h4 : 2 * (ε * ∑ k, g k) ^ 2 ≤ (2 * d * ε) ^ 2 * ∑ k, g k ^ 2 := by
    have he : 0 ≤ ε ^ 2 := sq_nonneg _
    have h5 : 2 * (ε * ∑ k, g k) ^ 2 ≤ 2 * ε ^ 2 * (d * ∑ k, g k ^ 2) := by
      rw [mul_pow]
      nlinarith
    have h6 : 2 * ε ^ 2 * (d * ∑ k, g k ^ 2) ≤ (2 * d * ε) ^ 2 * ∑ k, g k ^ 2 := by
      have : 2 * (d : ℝ) ≤ 4 * d * d := by nlinarith
      have h7 : 0 ≤ ε ^ 2 * ∑ k, g k ^ 2 := mul_nonneg he hs0
      nlinarith
    linarith
  linarith

/-- `(x² + y²)^{1/2} ≤ x + y` in `[0, ∞]`. -/
private theorem rpow_half_sq_add_sq_le (x y : ℝ≥0∞) : (x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) ≤ x + y := by
  have h : x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 := by
    rw [add_sq]
    exact add_le_add (le_self_add : x ^ 2 ≤ x ^ 2 + 2 * x * y) le_rfl
  calc (x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) ≤ ((x + y) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = x + y := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- **Proposition 7.17** (7.44), deterministic form.
Print slip E2: the first term by Lemma 6.8 with `W^{α,q}(ℝ^d)` for the printed `W^{α,p}(ℝ^d)`.

Difference of form (lc-chk3, 8 Dec, ra24 F-a; AKM 18355-18379): the norm on `V` is passed to `ζ_ε∗(1_L ·)` on `ℝ^d`,
`L = V + B_1`, and Lemma 6.9 is applied on `B_{2ε}(z) ∩ L` at every centre; for `z ∈ V`, `ε ⩽ 1/2` this is the printed
`U = B_{2ε}(z)`; the extra centres only enlarge the right side, as the print's `B_2 → B_3`. -/
theorem proposition_7_17 : proposition_7_17_statement := by
  classical
  intro d Λ α p q hd hα hα1 hp hq V hVo hVb
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hp0 : 0 < p := by linarith
  have hq2 : 2 < q := by
    have h2 : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
    exact h2.trans hq
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq2.le
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hqp : 1 / q.toReal < 1 / p := by
    by_cases htop : q = ⊤
    · rw [htop, ENNReal.toReal_top, div_zero]
      exact one_div_pos.2 hp0
    · exact one_div_lt_one_div_of_lt hp0 ((ENNReal.ofReal_lt_iff_lt_toReal hp0.le htop).1 hq)
  have hr0 : 0 < (1 / p - 1 / q.toReal)⁻¹ := inv_pos.2 (by linarith)
  -- the neighbourhood `L = V + B_1`
  set L : Set (Vec d) := Metric.thickening 1 V with hL_def
  have hLo : IsOpen L := Metric.isOpen_thickening
  have hLb : Bornology.IsBounded L := hVb.thickening
  have hLm : MeasurableSet L := hLo.measurableSet
  have : IsFiniteMeasure (volume.restrict L) :=
    isFiniteMeasure_restrict.2 hLb.measure_lt_top.ne
  obtain ⟨R, hR, hLR⟩ := exists_subset_ball_zero hLb
  -- the constants
  obtain ⟨C8, hC8, h8⟩ := lemma_6_8_first d q α α hd0 hq1 hα le_rfl hα1
  obtain ⟨C3, hC3, h3⟩ :=
    exists_eLpNorm_mollifierConv_indicator_sq_mul_gradient_le hd0 hp hq hα.le hα1
      (κ := 2) (by norm_num)
  set K1 : ℝ := C8 * (volume L).toReal ^ (1 / p - 1 / q.toReal) with hK1_def
  have hK1 : 0 ≤ K1 := mul_nonneg hC8.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  set cx : ℝ := 3 * |Λ| * d * d * K1 with hcx_def
  set cy : ℝ := 2 * d * d * C3 * (1 + d * d * |Λ|) with hcy_def
  have hcx : 0 ≤ cx := by positivity
  have hcy : 0 < cy := by positivity
  refine ⟨cx + cy, by linarith, ?_⟩
  intro a aBar hsym hell D ε hε hε2 u Du D2u hW hW2
  have hΛ1 : 1 ≤ Λ := by
    have h := hell (unitVector ⟨0, hd0⟩)
    have e : euclideanSq (unitVector ⟨0, hd0⟩ : Vec d) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [e] at h
    linarith [h.1, h.2]
  have hΛ0 : 0 ≤ Λ := by linarith
  rw [abs_of_nonneg hΛ0] at hcx_def hcy_def
  set N := sobolevOnePlusNorm α q u Du D2u with hN_def
  set X := twoScaleXOn L ε (lpTwoScaleExponent p q) D.φ D.S with hX_def
  set t : ℝ≥0∞ := ENNReal.ofReal (p / 2) with ht_def
  have ht1 : 1 ≤ t := by
    rw [ht_def, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have httop : t ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the data
  have hDuMem : MemLp Du q volume := by
    have h := hW.2.1
    rwa [Measure.restrict_univ] at h
  have hDuk : ∀ k, MemLp (fun x => Du x k) q volume := fun k =>
    hDuMem.of_le ((continuous_apply k).comp_aestronglyMeasurable hDuMem.aestronglyMeasurable)
      (Eventually.of_forall fun x => norm_le_pi_norm (Du x) k)
  have hDuAE : ∀ k, AEStronglyMeasurable (fun x => Du x k) volume := fun k =>
    (hDuk k).aestronglyMeasurable
  have hDuLoc : ∀ k, LocallyIntegrable (fun x => Du x k) volume := fun k =>
    locallyIntegrableOn_univ.1 (hW.2.2 k).2.1
  have hmc : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (mollifierConv ε fun y => Du y k) := fun k =>
    contDiff_mollifierConv hε (hDuLoc k)
  have hHc : ∀ k, Continuous fun x => euclideanNorm (gradient (mollifierConv ε fun y => Du y k) x) :=
    fun k => mollifier_continuous_euclideanNorm.comp
      (continuous_pi fun j => (contDiff_coordinateDerivative_top (hmc k) j).continuous)
  have hgmem : ∀ k, MemLp (fun x => Du x k) q (volume.restrict (cubeThickening L (3 * ε))) :=
    fun k => (hDuk k).mono_measure Measure.restrict_le_self
  have hgw : ∀ k, α = 1 → HasWeakGradient (cubeThickening L (3 * ε)) (fun x => Du x k) (D2u k) :=
    fun k h1 => (hW2 h1 k).2.2.mono (Set.subset_univ _)
  have hT : ∀ k, sobolevSeminorm α q (cubeThickening L (3 * ε)) (fun x => Du x k) (D2u k) ≤ N :=
    fun k => by
      rw [hN_def]
      unfold sobolevOnePlusNorm
      exact (sobolevSeminorm_mono (Set.subset_univ _) _ _).trans
        ((Finset.single_le_sum (f := fun k => sobolevSeminorm α q Set.univ (fun x => Du x k)
          (D2u k)) (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_add_self)
  have hφ : ∀ k, AEStronglyMeasurable (rescaledCorrector ε (D.φ (unitVector k))) volume :=
    fun k => aestronglyMeasurable_rescaledCorrector_of_corrector_h1 D (euclideanNorm_unitVector k)
      hε ⟨0, hd0⟩
  have hS : ∀ k i j, AEStronglyMeasurable
      (fun x => rescaledFluxCorrector ε (D.S (unitVector k)) x i j) volume := fun k i j =>
    aestronglyMeasurable_rescaledFluxCorrector_of_flux_h1 D (euclideanNorm_unitVector k) hε i j
  -- the functions of the pointwise bound
  set A : Vec d → ℝ := fun x => ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖ with hA_def
  set f : Fin d → Vec d → ℝ := fun k x => ∑ i, ∑ j,
    (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
      Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖) with hf_def
  set H : Fin d → Vec d → ℝ := fun k x =>
    euclideanNorm (gradient (mollifierConv ε fun y => Du y k) x) with hH_def
  set h1 : Vec d → ℝ := L.indicator fun x => A x ^ 2 with hh1_def
  set h2 : Fin d → Vec d → ℝ := fun k => L.indicator fun x =>
    (f k x * euclideanNorm (gradient (mollifierConv ε fun y => Du y k) x)) ^ 2 with hh2_def
  -- square integrability on `L`
  have hAmem : MemLp A 2 (volume.restrict L) := by
    refine memLp_finsetSum _ fun j _ => ?_
    have h1' : MemLp (fun x => Du x j) 2 (volume.restrict L) :=
      ((hDuk j).mono_measure Measure.restrict_le_self).mono_exponent hq2.le
    exact (h1'.sub (memLp_two_of_continuous hLb hLm (hmc j).continuous)).norm
  have hA0 : ∀ x, 0 ≤ A x := fun x => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hSL : ∀ k i j, MemLp (fun x => rescaledFluxCorrector ε (D.S (unitVector k)) x i j) 2
      (volume.restrict L) := fun k i j =>
    ((memLp_comp_inv_smul_ball' (fun R hR =>
      ((D.flux_h1 _ (euclideanNorm_unitVector k) i j).1 R hR).1) hε hR).sub
        (memLp_const _)).mono_measure (Measure.restrict_mono hLR le_rfl)
  have hφL : ∀ k, MemLp (rescaledCorrector ε (D.φ (unitVector k))) 2 (volume.restrict L) :=
    fun k => ((memLp_comp_inv_smul_ball' (fun R hR =>
      ((D.corrector_h1 _ (euclideanNorm_unitVector k)).1 R hR).1) hε hR).sub
        (memLp_const _)).mono_measure (Measure.restrict_mono hLR le_rfl)
  have hfmem : ∀ k, MemLp (f k) 2 (volume.restrict L) := fun k =>
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      (hSL k i j).norm.add ((hφL k).norm.const_mul Λ)
  have hh1int : Integrable h1 := IntegrableOn.integrable_indicator hAmem.integrable_sq hLm
  have hh2int : ∀ k, Integrable (h2 k) := fun k =>
    IntegrableOn.integrable_indicator
      (memLp_two_mul_continuous hLb hLm (hfmem k) (hHc k)).integrable_sq hLm
  -- the pointwise bound
  set G : Vec d → ℝ := fun x => euclideanSq (twoScaleFlux a aBar ε u Du D.φ D.S x) with hG_def
  have hGae : AEStronglyMeasurable G volume :=
    ((aestronglyMeasurable_euclideanNorm_twoScaleFlux D hd0 hε hW.2.2 hDuAE).pow 2).congr
      (Eventually.of_forall fun x => (euclideanSq_eq_sq_euclideanNorm _).symm)
  have hG0 : ∀ y, 0 ≤ L.indicator G y := fun y =>
    Set.indicator_nonneg (fun x _ => by
      rw [hG_def]
      dsimp only
      rw [euclideanSq_eq_sq_euclideanNorm]
      exact sq_nonneg _) y
  have hpt : ∀ y, L.indicator G y ≤
      (3 * Λ * d) ^ 2 * h1 y + (2 * d * ε) ^ 2 * ∑ k, h2 k y := by
    intro y
    by_cases hy : y ∈ L
    · simp only [hh1_def, hh2_def, hG_def, Set.indicator_of_mem hy]
      rw [euclideanSq_eq_sq_euclideanNorm]
      exact sq_twoScale_bound_le hd1 (fun k => f k y * H k y)
        (Real.sqrt_nonneg _) (euclideanNorm_twoScaleFlux_le hsym hell D hε hW.2.2 y)
    · simp only [hh1_def, hh2_def, Set.indicator_of_notMem hy, mul_zero, Finset.sum_const_zero,
        add_zero, le_refl]
  have hRint : Integrable fun y => (3 * Λ * d) ^ 2 * h1 y + (2 * d * ε) ^ 2 * ∑ k, h2 k y :=
    (hh1int.const_mul _).add ((integrable_finsetSum _ fun k _ => hh2int k).const_mul _)
  have hmono : ∀ x, mollifierConv ε (L.indicator G) x ≤
      (3 * Λ * d) ^ 2 * mollifierConv ε h1 x +
        (2 * d * ε) ^ 2 * ∑ k, mollifierConv ε (h2 k) x := fun x =>
    (mollifierConv_le_of_le hε hG0 hpt hRint x).trans_eq
      (mollifierConv_add_sum hε _ _ hh1int hh2int x)
  -- from `V` to `ℝ^d`, and the triangle inequality
  have hVL : ∀ x ∈ V, ∀ y ∈ ball x ε, y ∈ L := fun x hx y hy =>
    Metric.mem_thickening_iff.2 ⟨x, hx, by
      have h1 : dist y x ≤ euclideanNorm (y - x) := by
        rw [dist_eq_norm]
        exact mollifier_norm_le_euclideanNorm _
      have h2 : euclideanNorm (y - x) < ε := hy
      linarith⟩
  have hstep : eLpNorm (mollifierConv ε G) t (volume.restrict V) ≤
      ENNReal.ofReal ((3 * Λ * d) ^ 2) * eLpNorm (mollifierConv ε h1) t volume +
        ENNReal.ofReal ((2 * d * ε) ^ 2) * ∑ k, eLpNorm (mollifierConv ε (h2 k)) t volume := by
    refine (eLpNorm_restrict_mollifierConv_le_indicator hε hVo.measurableSet hVL G t).trans ?_
    refine (eLpNorm_mono_real
      (aestronglyMeasurable_mollifierConv_of_aestronglyMeasurable (hGae.indicator hLm))
      (g := fun x => (3 * Λ * d) ^ 2 * mollifierConv ε h1 x +
        (2 * d * ε) ^ 2 * ∑ k, mollifierConv ε (h2 k) x) fun x => by
          rw [Real.norm_of_nonneg (mollifierConv_nonneg_of_nonneg hε hG0 x)]
          exact hmono x).trans ?_
    refine (eLpNorm_add_le (f := fun x => (3 * Λ * d) ^ 2 * mollifierConv ε h1 x)
      (g := fun x => (2 * d * ε) ^ 2 * ∑ k, mollifierConv ε (h2 k) x) ht1).trans ?_
    rw [eLpNorm_const_mul_eq (sq_nonneg _), eLpNorm_const_mul_eq (sq_nonneg _)]
    exact add_le_add le_rfl (mul_le_mul' le_rfl
      (eLpNorm_finset_sum_le_sum_eLpNorm _ (fun k => mollifierConv ε (h2 k)) ht1))
  -- the first term: Young's inequality and Lemma 6.8
  have hY1 : eLpNorm (mollifierConv ε h1) t volume ≤
      eLpNorm A (ENNReal.ofReal p) (volume.restrict L) ^ 2 := by
    calc eLpNorm (mollifierConv ε h1) t volume
        ≤ eLpNorm h1 t volume :=
          eLpNorm_mollifierConv_le_eLpNorm hε hh1int.aestronglyMeasurable ht1 httop
      _ = eLpNorm (fun x => A x ^ 2) t (volume.restrict L) :=
          eLpNorm_indicator_eq_eLpNorm_restrict hLm
      _ = eLpNorm (fun x => ‖A x‖ ^ (2 : ℝ)) t (volume.restrict L) := by
          congr 1
          funext x
          rw [Real.norm_of_nonneg (hA0 x), Real.rpow_two]
      _ = eLpNorm A (t * ENNReal.ofReal 2) (volume.restrict L) ^ (2 : ℝ) :=
          eLpNorm_norm_rpow A hAmem.aestronglyMeasurable two_pos
      _ = eLpNorm A (ENNReal.ofReal p) (volume.restrict L) ^ 2 := by
          rw [ht_def, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ p two_ne_zero,
            ENNReal.rpow_two]
  have hAle : eLpNorm A (ENNReal.ofReal p) (volume.restrict L) ≤
      (d : ℝ≥0∞) * (ENNReal.ofReal (K1 * ε ^ α) * N) := by
    refine (eLpNorm_finset_sum_le_sum_eLpNorm Finset.univ
      (fun j x => ‖Du x j - mollifierConv ε (fun y => Du y j) x‖) hp1).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans
      (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    have hm : AEStronglyMeasurable (fun x => Du x j - mollifierConv ε (fun y => Du y j) x)
        (volume.restrict L) :=
      ((hDuAE j).sub (hmc j).continuous.aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
    have h := h8 (ENNReal.ofReal p) hp1 hq.le L hLo hLb ε hε (fun y => Du y j) (D2u j)
      (hgmem j) (hgw j)
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact (eLpNorm_norm _ hm).trans_le (h.trans (mul_le_mul' le_rfl (hT j)))
  -- the second term: Lemma 6.9 after a second mollification
  have hLQ : ∀ k, latticeLqNorm ε (cubeThickening L ε) (1 / p - 1 / q.toReal)⁻¹
      (cubeMeanL2 ε (f k)) ≤ ENNReal.ofReal (1 + (d : ℝ) * d * Λ) * X := fun k =>
    calc _ ≤ latticeLqNorm ε (cubeThickening L ε) (1 / p - 1 / q.toReal)⁻¹
          (fun z => ENNReal.ofReal (1 + (d : ℝ) * d * Λ) *
            (cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S (unitVector k))) z +
              cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k))) z)) :=
          latticeLqNorm_mono hr0.le fun z =>
            cubeMeanL2_sumNorm_le_mul (S := rescaledFluxCorrector ε (D.S (unitVector k)))
              (φ := rescaledCorrector ε (D.φ (unitVector k))) z hΛ0 (hS k) (hφ k)
      _ = ENNReal.ofReal (1 + (d : ℝ) * d * Λ) *
          latticeLqNorm ε (cubeThickening L ε) (1 / p - 1 / q.toReal)⁻¹
            (fun z => cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S (unitVector k))) z +
              cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k))) z) :=
          latticeLqNorm_const_mul hr0 _ _
      _ ≤ _ := by
          refine mul_le_mul' le_rfl ?_
          rw [hX_def, twoScaleXOn, dualExponent_lpTwoScaleExponent hp hq]
          exact le_iSup (fun e : {e : Vec d // euclideanNorm e = 1} =>
            latticeLqNorm ε (cubeThickening L ε) (1 / p - 1 / q.toReal)⁻¹ fun z =>
              cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S e.1)) z +
                cubeMeanL2 ε (rescaledCorrector ε (D.φ e.1)) z)
            ⟨unitVector k, euclideanNorm_unitVector k⟩
  set B : ℝ≥0∞ := ENNReal.ofReal (C3 * ε ^ (α - 1)) *
    (ENNReal.ofReal (1 + (d : ℝ) * d * Λ) * X) * N with hB_def
  have hY2 : ∀ k, eLpNorm (mollifierConv ε (h2 k)) t volume ≤ B ^ 2 := fun k =>
    (h3 L hLo hLb ε hε (f k) (fun y => Du y k) (D2u k) (hgmem k) (hgw k)).trans
      (pow_le_pow_left₀ zero_le (mul_le_mul' (mul_le_mul' le_rfl (hLQ k)) (hT k)) 2)
  -- the bookkeeping
  have hdd : (d : ℝ≥0∞) ≤ (d : ℝ≥0∞) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast hd1)
  have hsq : eLpNorm (mollifierConv ε G) t (volume.restrict V) ≤
      (ENNReal.ofReal (3 * Λ * d) * ((d : ℝ≥0∞) * (ENNReal.ofReal (K1 * ε ^ α) * N))) ^ 2 +
        (ENNReal.ofReal (2 * d * ε) * ((d : ℝ≥0∞) * B)) ^ 2 := by
    refine hstep.trans (add_le_add ?_ ?_)
    · rw [ENNReal.ofReal_pow (by positivity), mul_pow (ENNReal.ofReal _)]
      exact mul_le_mul' le_rfl (hY1.trans (pow_le_pow_left₀ zero_le hAle 2))
    · rw [ENNReal.ofReal_pow (by positivity), mul_pow (ENNReal.ofReal _)]
      refine mul_le_mul' le_rfl ((Finset.sum_le_sum fun k _ => hY2 k).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow (d : ℝ≥0∞) B]
      exact mul_le_mul' hdd le_rfl
  have hrpow : ε ^ (α - 1) * ε = ε ^ α := by
    rw [Real.rpow_sub_one hε.ne', div_mul_cancel₀ _ hε.ne']
  have ex : ENNReal.ofReal (3 * Λ * d) * ((d : ℝ≥0∞) * (ENNReal.ofReal (K1 * ε ^ α) * N)) =
      ENNReal.ofReal (cx * ε ^ α) * N := by
    rw [hcx_def, show 3 * Λ * d * d * K1 * ε ^ α = (3 * Λ * d) * ((d : ℝ) * (K1 * ε ^ α)) by ring,
      ENNReal.ofReal_mul (p := 3 * Λ * d) (by positivity),
      ENNReal.ofReal_mul (p := (d : ℝ)) (by positivity), ENNReal.ofReal_natCast]
    ring
  have ey : ENNReal.ofReal (2 * d * ε) * ((d : ℝ≥0∞) * B) = ENNReal.ofReal (cy * ε ^ α) * X * N := by
    have hε1 : 0 ≤ ε ^ (α - 1) := Real.rpow_nonneg hε.le _
    rw [hB_def, hcy_def, show 2 * d * d * C3 * (1 + d * d * Λ) * ε ^ α =
        (2 * d * ε) * ((d : ℝ) * ((C3 * ε ^ (α - 1)) * (1 + d * d * Λ))) by rw [← hrpow]; ring,
      ENNReal.ofReal_mul (p := 2 * d * ε) (by positivity),
      ENNReal.ofReal_mul (p := (d : ℝ)) (by positivity),
      ENNReal.ofReal_mul (p := C3 * ε ^ (α - 1)) (by positivity), ENNReal.ofReal_natCast]
    ring
  rw [ex, ey] at hsq
  calc eLpNorm (mollifierConv ε G) t (volume.restrict V) ^ (1 / 2 : ℝ)
      ≤ ((ENNReal.ofReal (cx * ε ^ α) * N) ^ 2 + (ENNReal.ofReal (cy * ε ^ α) * X * N) ^ 2) ^
          (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsq (by norm_num)
    _ ≤ ENNReal.ofReal (cx * ε ^ α) * N + ENNReal.ofReal (cy * ε ^ α) * X * N :=
        rpow_half_sq_add_sq_le _ _
    _ ≤ (ENNReal.ofReal (cx * ε ^ α) * N + ENNReal.ofReal (cy * ε ^ α) * X * N) +
          (ENNReal.ofReal (cx * ε ^ α) * X * N + ENNReal.ofReal (cy * ε ^ α) * N) := le_self_add
    _ = ENNReal.ofReal ((cx + cy) * ε ^ α) * (1 + X) * N := by
        rw [add_mul, ENNReal.ofReal_add (mul_nonneg hcx (Real.rpow_nonneg hε.le _))
          (mul_nonneg hcy.le (Real.rpow_nonneg hε.le _))]
        ring

end QSH
