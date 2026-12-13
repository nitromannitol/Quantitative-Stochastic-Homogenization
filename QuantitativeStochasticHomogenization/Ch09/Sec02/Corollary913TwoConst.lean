import QuantitativeStochasticHomogenization.Ch09.Sec02.Corollary913TwoTime
import QuantitativeStochasticHomogenization.Ch09.Sec02.Corollary913TwoBar

/-!
# Corollary 9.13 for `d = 2`: the constant `c(y)` and the identity `G − Ḡ + c = ∫_0^∞ (P − P̄)`

Armstrong–Kuusi–Mourrat, (8.50), AKM.txt 19913–19917, and Corollary 9.13 in the form of erratum
C913-d2, `c(y) = ∫_0^∞ (((P − P̄)(t, ·, y)) ∗ Φ(1, ·))(0) dt` (`greenConstant2`).

* `ae_integrableOn_heatAverage_of_osBound`: if `F(t, z) = (P − P̄)(t, z, y)` has heat averages
  bounded by `B` for `t ⩽ 1`, and `|F(t, z)| ⩽ O_σ(C log^{1/2}(1 + t) t^{-3/2})` for `t ⩾ 1` and
  every `z` (Theorem 9.12 (9.51) for `d = 2`, with `exp ⩽ 1`), then the integrand of `c(y)` is
  a.s. integrable on `(0, ∞)`. For `t > 1` this is the first conclusion of Lemma A.4
  (`osBound_integral_lemmaA4`) on `(1, ∞) × ℝ^d` with the weight
  `C log^{1/2}(1 + t) t^{-3/2} Φ(1, −z)`, followed by Fubini.
* `ellipticGreenOf_sub_add_greenConstant2`: with `h = P − P̄` at `(x, y)`, `g`, `ḡ` the integrands
  of (8.50) and `k` the integrand of `c(y)`, `g − ḡ + k = h`. So if `h`, `k`, `ḡ` are integrable
  on `(0, ∞)`, so is `g`, each limit of (8.50) is the integral over `(0, ∞)`, and
  `G(x, y) − Ḡ(x − y) + c(y) = ∫_0^∞ (P − P̄)(t, x, y) dt`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Corollary913

variable {d : ℕ}

theorem heatKernelOne_sub_pos (z : Vec d) : 0 < euclideanHeatKernel 1 (0 - z) := by
  unfold euclideanHeatKernel
  have : 0 < 4 * Real.pi * 1 := by positivity
  positivity

/-- The limit of `∫_0^T f` as `T → ∞` is `∫_0^∞ f` for `f` integrable on `(0, ∞)`. -/
theorem limUnder_intervalIntegral_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    limUnder atTop (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) = ∫ t in Ioi 0, f t :=
  (intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id).limUnder_eq

/-- **The integrand of `c(y)` is a.s. integrable on `(0, ∞)`** (Lemma A.4 on `(1, ∞) × ℝ^d`,
then Fubini; bounded for `t ⩽ 1`). -/
theorem ae_integrableOn_heatAverage_of_osBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ → Vec d → ℝ}
    (hF : Measurable (fun q : Ω × ℝ × Vec d => F q.1 q.2.1 q.2.2)) {B C σ : ℝ} (hC : 0 < C)
    (hsmall : ∀ a, ∀ t ∈ Ioc (0 : ℝ) 1, |∫ z, F a t z * euclideanHeatKernel 1 (0 - z)| ≤ B)
    (hb : ∀ s : ℝ, 1 ≤ s → ∀ z, AEOsBound P (fun a => |F a s z|) σ
      (C * (Real.log (1 + s) ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))))) :
    ∀ᵐ a ∂P, IntegrableOn (fun t => ∫ z, F a t z * euclideanHeatKernel 1 (0 - z)) (Ioi 0) := by
  set Φ : Vec d → ℝ := fun z => euclideanHeatKernel 1 (0 - z) with hΦ
  have hΦc : Continuous Φ := continuous_euclideanHeatKernel_one_sub
  set w : ℝ → ℝ := fun s => C * (Real.log (1 + s) ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))) with hw
  set μ : Measure (ℝ × Vec d) := (volume.restrict (Ioi (1 : ℝ))).prod volume with hμ
  set X : ℝ × Vec d → Ω → ℝ := fun p a => Φ p.2 * |F a (max p.1 1) p.2| with hX
  set θ : ℝ × Vec d → ℝ := fun p => w (max p.1 1) * Φ p.2 with hθ
  have hmax : Measurable fun p : ℝ × Vec d => max p.1 1 := measurable_fst.max measurable_const
  have hXm : Measurable (Function.uncurry X) := by
    have h1 : Measurable fun q : (ℝ × Vec d) × Ω => F q.2 (max q.1.1 1) q.1.2 :=
      hF.comp (measurable_snd.prodMk ((hmax.comp measurable_fst).prodMk
        measurable_fst.snd))
    exact (hΦc.measurable.comp measurable_fst.snd).mul (continuous_abs.measurable.comp h1)
  have hX0 : ∀ p a, 0 ≤ X p a := fun p a =>
    mul_nonneg (euclideanHeatKernel_nonneg zero_le_one _) (abs_nonneg _)
  have hwm : Measurable w := by rw [hw]; fun_prop
  have hθm : Measurable θ := (hwm.comp hmax).mul (hΦc.measurable.comp measurable_snd)
  have hwi : IntegrableOn (fun t => w (max t 1)) (Ioi 1) := by
    refine IntegrableOn.congr_fun (integrableOn_log_rpow_Ioi_one.const_mul C) (fun t ht => ?_)
      measurableSet_Ioi
    simp only [hw, max_eq_left (mem_Ioi.mp ht).le]
  have hθi : Integrable θ μ :=
    Integrable.mul_prod (f := fun t => w (max t 1)) hwi
      (integrable_euclideanHeatKernel_one_sub (d := d)).1
  have hwpos : ∀ s : ℝ, 1 ≤ s → 0 < w s := fun s hs => by
    have hl : 0 < Real.log (1 + s) := Real.log_pos (by linarith)
    have := Real.rpow_pos_of_pos hl (1 / 2 : ℝ)
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < s) (-(3 / 2 : ℝ))
    simp only [hw]
    positivity
  have hθpos : ∀ p, 0 < θ p := fun p =>
    mul_pos (hwpos _ (le_max_right _ _)) (heatKernelOne_sub_pos p.2)
  have hθint : 0 < ∫ p, θ p ∂μ := by
    refine (integral_pos_iff_support_of_nonneg (fun p => (hθpos p).le) hθi).mpr ?_
    have hsupp : Function.support θ = univ := eq_univ_of_forall fun p => (hθpos p).ne'
    rw [hsupp, ← univ_prod_univ, hμ, Measure.prod_prod, Measure.restrict_apply_univ,
      Real.volume_Ioi]
    exact ENNReal.mul_pos ENNReal.top_ne_zero
      (Measure.measure_univ_pos.mpr (NeZero.ne _)).ne'
  have hXb : ∀ p, OsBound P (X p) σ (θ p) := by
    intro p
    have h := hb (max p.1 1) (le_max_right _ _) p.2
    have hc : Measurable fun _ : Ω => ((max p.1 1, p.2) : ℝ × Vec d) := measurable_const
    have hmeas : Measurable fun a => |F a (max p.1 1) p.2| :=
      continuous_abs.measurable.comp (hF.comp (measurable_id.prodMk hc))
    have h1 : OsBound P (fun a => |F a (max p.1 1) p.2|) σ (w (max p.1 1)) := ⟨hmeas, h.2⟩
    exact (h1.const_mul (heatKernelOne_sub_pos p.2)).mono_scale (le_of_eq (by simp only [hθ]; ring))
  obtain ⟨hae, -⟩ := osBound_integral_lemmaA4 (P := P) (μ := μ) hXm hX0 hθm hθi hθint hXb
  filter_upwards [hae] with a ha
  have hfub : IntegrableOn (fun t => ∫ z, X (t, z) a) (Ioi 1) := ha.integral_prod_left
  have hm : AEStronglyMeasurable (fun t => ∫ z, F a t z * euclideanHeatKernel 1 (0 - z))
      (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_heatAverage (F := F a)
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hs : IntegrableOn (fun t => ∫ z, F a t z * euclideanHeatKernel 1 (0 - z)) (Ioc 0 1) := by
    refine Integrable.mono' (integrableOn_const measure_Ioc_lt_top.ne (C := B))
      (hm.mono_set Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact hsmall a t ht
  have hl : IntegrableOn (fun t => ∫ z, F a t z * euclideanHeatKernel 1 (0 - z)) (Ioi 1) := by
    refine Integrable.mono' hfub (hm.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (Eventually.of_forall fun z => ?_)))
    simp only [hX, hΦ, max_eq_left (mem_Ioi.mp ht).le, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (euclideanHeatKernel_nonneg zero_le_one (0 - z))]
    ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hs.union hl

/-- **`G(x, y) − Ḡ(x − y) + c(y) = ∫_0^∞ (P − P̄)(t, x, y) dt`** for `d ⩽ 2` (the branch (8.50)
of `ellipticGreenOf`), when `h = P − P̄` at `(x, y)`, the integrand `k` of `c(y)` and the integrand
`ḡ` of `Ḡ` are integrable on `(0, ∞)` and the heat averages exist. -/
theorem ellipticGreenOf_sub_add_greenConstant2 (hd : ¬ 2 < d) {Pt Pb : ℝ → Vec d → Vec d → ℝ}
    {x y : Vec d}
    (hPz : ∀ t : ℝ, 0 < t → Integrable (fun z => Pt t z y * euclideanHeatKernel 1 (0 - z)))
    (hPbz : ∀ t : ℝ, 0 < t → Integrable (fun z => Pb t z y * euclideanHeatKernel 1 (0 - z)))
    (hh : IntegrableOn (fun t => Pt t x y - Pb t x y) (Ioi 0))
    (hk : IntegrableOn (fun t => ∫ z, (Pt t z y - Pb t z y) * euclideanHeatKernel 1 (0 - z))
      (Ioi 0))
    (hgb : IntegrableOn (fun t => Pb t x y - ∫ z, Pb t z y * euclideanHeatKernel 1 (0 - z))
      (Ioi 0)) :
    ellipticGreenOf Pt x y - ellipticGreenOf Pb x y + greenConstant2 Pt Pb y =
      ∫ t in Ioi 0, (Pt t x y - Pb t x y) := by
  have hkeq : ∀ t ∈ Ioi (0 : ℝ),
      ∫ z, (Pt t z y - Pb t z y) * euclideanHeatKernel 1 (0 - z) =
        (∫ z, Pt t z y * euclideanHeatKernel 1 (0 - z)) -
          ∫ z, Pb t z y * euclideanHeatKernel 1 (0 - z) := fun t ht => by
    simp_rw [sub_mul]
    exact integral_sub (hPz t ht) (hPbz t ht)
  have hg : IntegrableOn (fun t => Pt t x y - ∫ z, Pt t z y * euclideanHeatKernel 1 (0 - z))
      (Ioi 0) := by
    refine ((hh.add hgb).sub hk).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hkeq t ht]
    ring
  simp only [ellipticGreenOf, greenConstant2, hd, ↓reduceIte]
  rw [limUnder_intervalIntegral_eq hg, limUnder_intervalIntegral_eq hgb,
    limUnder_intervalIntegral_eq hk, ← integral_sub hg hgb]
  have hadd := integral_add (hg.sub hgb) hk
  simp only [Pi.sub_apply] at hadd
  rw [← hadd]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [hkeq t ht]
  ring

end Corollary913

end QSH
