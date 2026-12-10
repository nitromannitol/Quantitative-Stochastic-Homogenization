import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma915ThreeLe

/-!
# Lemma 9.15 in dimension `d = 2`, and Lemma 9.15

Armstrong–Kuusi–Mourrat, Lemma 9.15 (AKM.txt 23271-23312): printed step proved; inputs open
((9.70) via Lemma 9.14; (4.147) of Proposition 4.27, team A, for `d = 2`).

## Route table, `d = 2` (AKM.txt 23305-23312)

* "On the other hand, in dimension `d = 2`, Theorem 4.1 and Remark 3.19 yield
  `∑_k |φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)| ⩽ O_σ(C log^{1/2}(2 + √t + |x − y|))`": in the form
  `O_s(C log^{1/2}(1 + t)(1 + |x − y|/√t))` (`corrector_bound_two`). Filled gap (the book does not
  write the step): the split of `Lemma915ThreeLe.lean`, with Remark 3.19 for the local term
  (`local_term`); the change of scale from `1` to `ρ = √t` by (4.148) for `ρ < 4`
  (`aeOsBound_abs_heatAverage_sub_log`, at most six steps) and, for `ρ ≥ 4`, from `1` to `2` by
  (4.148) and from `2` to `ρ` by (4.147) (the input `h427`, team A's Proposition 4.27, approved
  statement qa-269, at the centre `0` for the correctors of homogenization data); the change of
  centre by (4.133) and (4.2).
* Filled gap (ruling lc-coord2 07:05Z, 10 Dec: (4.147) at a general centre is the stationarity
  transfer): (4.147) at the centre `x` (`scale_two`) from the centre `0`: the difference of the two
  averages does not see the additive constant of the potential, so it is the same for every
  corrector of the slope (`ae_heatAverage_sub_eq_corrector`, `Corrector.ae_grad_eq`); at the
  lattice point `k = ⌊x⌋` it is the difference at `0` for the translated field `T_k a`
  (`ae_heatAverage_sub_shift`, `Corrector.stationary`), whose law is `P` (`LawHypotheses`,
  `OsBound.comp_measurePreserving`); from `k` to `x` by (4.133) and (4.2), `|x − k| ≤ 2`.
* "Combining this with the bound (9.70) for `∂_{x_k}Q` yields the result": `assemble`.

`lemma_9_15_of` puts together `d ≥ 3` (`lemma_9_15_three_le`), `d = 2` (`lemma_9_15_two`) and
`Λ = 1` (`lemma_9_15_one`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

namespace Lemma915

variable {d : ℕ}

/-! ## The additive constant and the lattice shift -/

/-- The difference of two heat averages does not see an additive constant. -/
theorem heatAverage_sub_eq_of_ae_eq_add {f g : Vec d → ℝ} {c : ℝ}
    (hfg : f =ᵐ[volume] fun x => g x + c) {p q : Vec d} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hgr : Integrable (fun z => heatKernel p r z * g z))
    (hgR : Integrable (fun z => heatKernel q R z * g z)) :
    (∫ z, heatKernel p r z * f z) - ∫ z, heatKernel q R z * f z =
      (∫ z, heatKernel p r z * g z) - ∫ z, heatKernel q R z * g z := by
  have key : ∀ (p : Vec d) (r : ℝ), 0 < r → Integrable (fun z => heatKernel p r z * g z) →
      ∫ z, heatKernel p r z * f z = (∫ z, heatKernel p r z * g z) + c := by
    intro p r hr hg
    have e1 : ∫ z, heatKernel p r z * f z = ∫ z, heatKernel p r z * (g z + c) :=
      integral_congr_ae (hfg.mono fun z hz => by simp only [hz])
    rw [e1]
    simp_rw [mul_add]
    rw [integral_add hg ((integrable_heatKernel p hr).mul_const c), integral_mul_const,
      integral_heatKernel p hr, one_mul]
  rw [key p r hr hgr, key q R hR hgR]
  ring

section Shift

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {e : Vec d}

/-- The difference of heat averages is the same for every corrector of the slope. -/
theorem ae_heatAverage_sub_eq_corrector (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (ψ ψ' : Corrector P e) (p q : Vec d) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∀ᵐ a ∂P, (∫ z, heatKernel p r z * ψ.potential a z) - ∫ z, heatKernel q R z * ψ.potential a z =
      (∫ z, heatKernel p r z * ψ'.potential a z) - ∫ z, heatKernel q R z * ψ'.potential a z := by
  filter_upwards [Corrector.ae_grad_eq hd hΛ hP ψ ψ', ψ.weak_gradient, ψ'.weak_gradient,
    ψ'.ae_heatCalculus hΛ] with a hg h1 h2 hH
  obtain ⟨c, hc⟩ := exists_ae_eq_comp_sub_add_const (by omega) h1 h2 0
    (hg.mono fun x hx => by simp only [sub_zero, hx])
  have hc' : ψ.potential a =ᵐ[volume] fun x => ψ'.potential a x + c :=
    hc.mono fun x hx => by simpa only [sub_zero] using hx
  exact heatAverage_sub_eq_of_ae_eq_add hc' hr hR (hH.2.1 p r hr) (hH.2.1 q R hR)

/-- **The lattice shift** (`Corrector.stationary`): almost surely the difference of the heat
averages at the centre `k ∈ ℤ^d` is the difference at the centre `0` for the field `T_k a`. -/
theorem ae_heatAverage_sub_shift (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (ψ : Corrector P e) (k : LatticeIndex d) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∀ᵐ a ∂P, (∫ w, heatKernel (latticeShift k) r w * ψ.potential a w) -
        ∫ w, heatKernel (latticeShift k) R w * ψ.potential a w =
      (∫ w, heatKernel 0 r w * ψ.potential (translate (latticeShift k) a) w) -
        ∫ w, heatKernel 0 R w * ψ.potential (translate (latticeShift k) a) w := by
  set v := latticeShift k with hv
  have hT : MeasurePreserving (translate v) P P := ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  have hq := hT.quasiMeasurePreserving
  filter_upwards [ψ.stationary k, ψ.weak_gradient, hq.ae ψ.weak_gradient,
    hq.ae (ψ.ae_heatCalculus hΛ)] with a hst h1 h2 hH
  have hqv : Measure.QuasiMeasurePreserving (fun x : Vec d => x - v) volume volume :=
    (measurePreserving_sub_right volume v).quasiMeasurePreserving
  have hG : ∀ᵐ x ∂(volume : Measure (Vec d)),
      ψ.grad a x = ψ.grad (translate v a) (x - v) := by
    filter_upwards [hqv.ae hst] with x hx
    rw [← hv, sub_add_cancel] at hx
    exact hx
  obtain ⟨c, hc⟩ := exists_ae_eq_comp_sub_add_const (by omega) h1 h2 v hG
  have hshift : ∀ ρ : ℝ, 0 < ρ →
      Integrable (fun w => heatKernel v ρ w * ψ.potential (translate v a) (w - v)) ∧
      ∫ w, heatKernel v ρ w * ψ.potential (translate v a) (w - v) =
        ∫ w, heatKernel 0 ρ w * ψ.potential (translate v a) w := by
    intro ρ hρ
    have hk : ∀ w, heatKernel v ρ w = heatKernel 0 ρ (w - v) := fun w => by
      simp only [heatKernel, sub_zero]
    simp_rw [hk]
    exact ⟨(hH.2.1 0 ρ hρ).comp_sub_right v,
      integral_sub_right_eq_self (fun w => heatKernel 0 ρ w * ψ.potential (translate v a) w) v⟩
  rw [heatAverage_sub_eq_of_ae_eq_add (g := fun x => ψ.potential (translate v a) (x - v)) hc hr hR
    (hshift r hr).1 (hshift R hR).1, (hshift r hr).2, (hshift R hR).2]

end Shift

/-! ## (4.147) at every centre -/

/-- The integer part of a point of `ℝ^d`, at distance at most `√d` from it. -/
def floorIndex (x : Vec d) : LatticeIndex d := fun i => ⌊x i⌋

theorem euclideanNorm_sub_floorIndex_le (x : Vec d) :
    euclideanNorm (x - latticeShift (floorIndex x)) ≤ Real.sqrt d := by
  unfold euclideanNorm euclideanSq dot
  apply Real.sqrt_le_sqrt
  calc ∑ i, (x - latticeShift (floorIndex x)) i * (x - latticeShift (floorIndex x)) i
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        simp only [Pi.sub_apply, latticeShift, floorIndex]
        have h0 := Int.floor_le (x i)
        have h1 := Int.lt_floor_add_one (x i)
        nlinarith
    _ = d := by simp

/-- **(4.147) at the centre `x`** (Filled gap, stationarity transfer, see the module docstring):
from team A's (4.147) at the centre `0` (`h427`), for every corrector `ψ` of a slope in `B₁`,
every `x ∈ ℝ²` and `2 ≤ r`, `2r ≤ R`:
`|(ψ ∗ Φ_{x,r})(x) − (ψ ∗ Φ_{x,R})(x)| ≤ O_s(C(log^{1/2}(R/r) + 1))`. -/
theorem scale_two {Λ : ℝ} (hΛ : 1 < Λ)
    (h427 : ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ e : Vec 2, euclideanNorm e < 1 → ∀ (ψ : Corrector P e) (x : Vec 2) (r R : ℝ),
        2 ≤ r → 2 * r ≤ R →
        AEOsBound P (fun a => |(∫ z, heatKernel x r z * ψ.potential a z) -
            ∫ z, heatKernel x R z * ψ.potential a z|) s
          (C * (Real.sqrt (Real.log (R / r)) + 1)) := by
  obtain ⟨C4, hC4, h4⟩ := h427 s (by linarith) hs2
  obtain ⟨Cg, hCg, hg⟩ := grad_bound le_rfl hΛ (by linarith) hs2
  refine ⟨C4 + 4 * Cg, by positivity, fun P hP e he ψ x r R hr hrR => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨S⟩ := homogenizationDataExists 2 le_rfl Λ hΛ P hP
  set k := floorIndex x with hk
  set v := latticeShift k with hv
  set T := translate v (Λ := Λ) (d := 2) with hT
  have hTm : MeasurePreserving T P P := ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  -- (4.147) at `0` for `ψ`
  have B0 : AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * ψ.potential a z) -
      ∫ z, heatKernel 0 R z * ψ.potential a z|) s (C4 * Real.sqrt (Real.log (R / r))) := by
    obtain ⟨Y, hY, hYos⟩ := ((h4 P hP S e he r R hr hrR).2).exists_osBound
    refine hYos.aeOsBound_of_ae_eq ?_
    filter_upwards [ae_heatAverage_sub_eq_corrector le_rfl hΛ.le hP ψ (S.corrector e) 0 0 hr0 hR0,
      hY] with a h1 h2
    rw [h1]
    exact h2
  -- at `k`
  have Bk : AEOsBound P (fun a => |(∫ z, heatKernel v r z * ψ.potential a z) -
      ∫ z, heatKernel v R z * ψ.potential a z|) s (C4 * Real.sqrt (Real.log (R / r))) := by
    obtain ⟨Y, hY, hYos⟩ := B0.exists_osBound
    refine (hYos.comp_measurePreserving hTm).aeOsBound_of_ae_eq ?_
    filter_upwards [ae_heatAverage_sub_shift le_rfl hΛ.le hP ψ k hr0 hR0,
      hTm.quasiMeasurePreserving.ae hY] with a h1 h2
    rw [h1]
    exact h2
  -- from `k` to `x`
  have hxv : euclideanNorm (x - v) ≤ 2 := by
    refine (euclideanNorm_sub_floorIndex_le x).trans ?_
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have Bseg : ∀ ρ : ℝ, 2 ≤ ρ → OsBound P (fun a => 2 * ψ.segmentGrad ρ v x a) s (2 * Cg) := by
    intro ρ hρ
    have h := (ψ.osBound_segmentGrad hs1 (fun p => (hg P hP e he ψ p ρ (by linarith)).osBound_of_measurable
      (measurable_euclideanNorm_integral_heatKernel_grad ψ p ρ)) v x).const_mul two_pos
    refine h.mono_scale (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    have : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith
  have hsum := ((Bseg r hr).aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)).add
    (Bk.add ((Bseg R (by linarith)).aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)) hs1)
    hs1
  have hD := continuous_abs.measurable.comp_aemeasurable
    (ψ.aemeasurable_heatAverage_sub hΛ.le x x hr0 hR0)
  refine (hsum.of_le_ae hD ?_).mono_scale ?_
  · filter_upwards [ψ.ae_abs_heatAverage_sub_le hΛ.le] with a ha
    simp only [Function.comp_apply]
    have h1 : |(∫ z, heatKernel x r z * ψ.potential a z) -
        ∫ z, heatKernel v r z * ψ.potential a z| ≤ 2 * ψ.segmentGrad r v x a :=
      (ha r hr0 v x).trans (mul_le_mul_of_nonneg_right hxv (ψ.segmentGrad_nonneg _ _ _ _))
    have h2 : |(∫ z, heatKernel x R z * ψ.potential a z) -
        ∫ z, heatKernel v R z * ψ.potential a z| ≤ 2 * ψ.segmentGrad R v x a :=
      (ha R hR0 v x).trans (mul_le_mul_of_nonneg_right hxv (ψ.segmentGrad_nonneg _ _ _ _))
    have h3 := abs_sub_le (∫ z, heatKernel x r z * ψ.potential a z)
      (∫ z, heatKernel v r z * ψ.potential a z) (∫ z, heatKernel x R z * ψ.potential a z)
    have h4 := abs_sub_le (∫ z, heatKernel v r z * ψ.potential a z)
      (∫ z, heatKernel v R z * ψ.potential a z) (∫ z, heatKernel x R z * ψ.potential a z)
    rw [abs_sub_comm (∫ z, heatKernel v R z * ψ.potential a z)
      (∫ z, heatKernel x R z * ψ.potential a z)] at h4
    linarith
  · have hl := Real.sqrt_nonneg (Real.log (R / r))
    nlinarith

/-! ## The corrector term in `d = 2` -/

theorem sqrt_log_le {ρ : ℝ} (hρ : 1 ≤ ρ) {r : ℝ} (hr : 1 ≤ r) :
    Real.sqrt (Real.log (ρ / r)) ≤ Real.sqrt (Real.log (1 + ρ ^ 2)) := by
  apply Real.sqrt_le_sqrt
  apply Real.log_le_log (by positivity)
  calc ρ / r ≤ ρ := div_le_self (by linarith) hr
    _ ≤ 1 + ρ ^ 2 := by nlinarith

/-- **Theorem 4.1 in `d = 2` for the change of scale and of centre**: for `s ∈ [1, 2)` there is
`C` such that for every corrector `ψ` of a slope in `B₁`, `x, y` and `ρ ≥ 1`,
`|(ψ ∗ Φ_{x,1})(x) − (ψ ∗ Φ_{y,ρ})(y)| ≤ O_s(C(log^{1/2}(1 + ρ²) + 1)(1 + |x − y|/ρ))`. -/
theorem scale_centre_two {Λ : ℝ} (hΛ : 1 < Λ)
    (h427 : ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ e : Vec 2, euclideanNorm e < 1 → ∀ (ψ : Corrector P e) (x y : Vec 2) (ρ : ℝ), 1 ≤ ρ →
        AEOsBound P (fun a => |(∫ z, heatKernel x 1 z * ψ.potential a z) -
            ∫ z, heatKernel y ρ z * ψ.potential a z|) s
          (C * (Real.sqrt (Real.log (1 + ρ ^ 2)) + 1) * (1 + euclideanNorm (x - y) / ρ)) := by
  obtain ⟨C2, hC2, h2⟩ := scale_two hΛ h427 hs1 hs2
  obtain ⟨Cg, hCg, hg⟩ := grad_bound le_rfl hΛ (by linarith) hs2
  set K : ℝ := 2 ^ (((2 : ℕ) : ℝ) / 2) * Real.exp 2 * Cg with hK
  have hK0 : 0 < K := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨10 * K + C2 + Cg, by positivity, fun P hP e he ψ x y ρ hρ => ?_⟩
  have := hP.1
  have hρ0 : 0 < ρ := by linarith
  set u := euclideanNorm (x - y) with hu
  have hu0 : 0 ≤ u := euclideanNorm_nonneg_915 _
  set l := Real.sqrt (Real.log (1 + ρ ^ 2)) with hl
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have h1u : 1 ≤ 1 + u / ρ := le_add_of_nonneg_right (div_nonneg hu0 hρ0.le)
  have hb := fun p ρ' (hρ' : 1 ≤ ρ') => hg P hP e he ψ p ρ' hρ'
  -- the centre term
  have hRu : 0 < ρ + u := by linarith
  have T5 : OsBound P (fun a => (ρ + u) * ψ.segmentGrad ρ x y a) s (Cg * (1 + u / ρ)) := by
    have h := (ψ.osBound_segmentGrad hs1 (fun p => (hg P hP e he ψ p ρ hρ).osBound_of_measurable
      (measurable_euclideanNorm_integral_heatKernel_grad ψ p ρ)) x y).const_mul hRu
    rwa [show (ρ + u) * (Cg * ρ⁻¹) = Cg * (1 + u / ρ) by field_simp] at h
  -- the scale term: `|(ψ ∗ Φ_{x,1})(x) − (ψ ∗ Φ_{x,ρ})(x)| ≤ O_s(10K + C2(l + 1))`
  have Bscale : AEOsBound P (fun a => |(∫ z, heatKernel x 1 z * ψ.potential a z) -
      ∫ z, heatKernel x ρ z * ψ.potential a z|) s (10 * K + C2 * (l + 1)) := by
    have hD := continuous_abs.measurable.comp_aemeasurable
      (ψ.aemeasurable_heatAverage_sub hΛ.le x x one_pos hρ0)
    rcases lt_or_ge ρ 4 with h4 | h4
    · have B := aeOsBound_abs_heatAverage_sub_log hΛ.le ψ hs1 hb le_rfl hρ x
      have hN := logStepCount_le one_pos hρ
      have hlog : Real.log (ρ / 1) ≤ 2 * Real.log 2 := by
        rw [div_one, show 2 * Real.log 2 = Real.log 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
        exact Real.log_le_log hρ0 h4.le
      have hN6 : (logStepCount 1 ρ : ℝ) ≤ 6 := by
        have : 2 * Real.log (ρ / 1) / Real.log 2 ≤ 4 := by
          rw [div_le_iff₀ hl2]; linarith
        linarith
      refine (B.of_le_ae hD (Eventually.of_forall fun a => by
        simp only [Function.comp_apply]
        exact (abs_sub_comm _ _).le)).mono_scale ?_
      have := mul_le_mul_of_nonneg_right hN6 hK0.le
      nlinarith [mul_nonneg hC2.le (by linarith : (0 : ℝ) ≤ l + 1)]
    · have B1 := aeOsBound_abs_heatAverage_sub_log hΛ.le ψ hs1 hb le_rfl one_le_two x
      have hN := logStepCount_le one_pos one_le_two
      have hN4 : (logStepCount 1 2 : ℝ) ≤ 4 := by
        have : 2 * Real.log (2 / 1) / Real.log 2 = 2 := by
          rw [div_one]; field_simp
        linarith
      have B2 := h2 P hP e he ψ x 2 ρ le_rfl (by linarith)
      have hsl := sqrt_log_le hρ one_le_two
      have hsum := B1.add B2 hs1
      have hD' := continuous_abs.measurable.comp_aemeasurable
        (ψ.aemeasurable_heatAverage_sub hΛ.le x x one_pos hρ0)
      refine (hsum.of_le_ae hD' (Eventually.of_forall fun a => ?_)).mono_scale ?_
      · have := abs_sub_le (∫ z, heatKernel x 1 z * ψ.potential a z)
          (∫ z, heatKernel x 2 z * ψ.potential a z) (∫ z, heatKernel x ρ z * ψ.potential a z)
        rw [abs_sub_comm (∫ z, heatKernel x 1 z * ψ.potential a z)
          (∫ z, heatKernel x 2 z * ψ.potential a z)] at this
        simp only [Function.comp_apply]
        exact this
      · have := mul_le_mul_of_nonneg_right hN4 hK0.le
        have := mul_le_mul_of_nonneg_left (add_le_add_right hsl 1) hC2.le
        nlinarith
  have hsum := Bscale.add (T5.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)) hs1
  have hD := continuous_abs.measurable.comp_aemeasurable
    (ψ.aemeasurable_heatAverage_sub hΛ.le x y one_pos hρ0)
  refine (hsum.of_le_ae hD ?_).mono_scale ?_
  · filter_upwards [ψ.ae_abs_heatAverage_sub_le hΛ.le] with a ha
    simp only [Function.comp_apply]
    have h5 := ha ρ hρ0 x y
    have hyx : euclideanNorm (y - x) ≤ ρ + u := by
      rw [euclideanNorm_sub_comm_915]; linarith
    have h5' := h5.trans (mul_le_mul_of_nonneg_right hyx (ψ.segmentGrad_nonneg _ _ _ _))
    have h0 := abs_sub_le (∫ z, heatKernel x 1 z * ψ.potential a z)
      (∫ z, heatKernel x ρ z * ψ.potential a z) (∫ z, heatKernel y ρ z * ψ.potential a z)
    have h5'' : |(∫ z, heatKernel x ρ z * ψ.potential a z) -
        ∫ z, heatKernel y ρ z * ψ.potential a z| ≤ (ρ + u) * ψ.segmentGrad ρ x y a := by
      rw [abs_sub_comm]; exact h5'
    linarith
  · have e0 : 10 * K + C2 * (l + 1) ≤ (10 * K + C2) * (l + 1) := by
      nlinarith [mul_nonneg hK0.le hl0]
    have e1 : (10 * K + C2) * (l + 1) ≤ (10 * K + C2) * (l + 1) * (1 + u / ρ) :=
      le_mul_of_one_le_right (by positivity) h1u
    have e2 : Cg * (1 + u / ρ) ≤ Cg * (l + 1) * (1 + u / ρ) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCg.le (by linarith)) (by linarith)
    have e3 : (10 * K + C2 + Cg) * (l + 1) * (1 + u / ρ) =
        (10 * K + C2) * (l + 1) * (1 + u / ρ) + Cg * (l + 1) * (1 + u / ρ) := by ring
    linarith

/-- **The corrector term in `d = 2`** (`Λ > 1`): for `s ∈ [1, 2)` there is `M` with
`|φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)| ≤ O_s(M log^{1/2}(1 + t)(1 + |x − y|/√t))` for `t ≥ 1`. -/
theorem corrector_bound_two {Λ : ℝ} (hΛ : 1 < Λ)
    (h427 : ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
    ∀ (φ : (k : Fin 2) → Corrector P (unitVector k)),
      (∀ k, Measurable (fun p : CoefficientField 2 Λ × Vec 2 => (φ k).potential p.1 p.2)) →
      (∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (k : Fin 2) (x y : Vec 2) (t : ℝ), 1 ≤ t →
        AEOsBound P (fun a => |(φ k).potential a x -
          correctorHeatAverage ((φ k).potential a) t y|) s
          (M * dimLog 2 (1 + t) * (1 + euclideanNorm (x - y) / Real.sqrt t)) := by
  obtain ⟨C₁, hC₁, h1⟩ := local_term le_rfl hΛ.le (by linarith : (0 : ℝ) < s)
    (by push_cast; linarith : s < ((2 : ℕ) : ℝ))
  obtain ⟨C₂, hC₂, h2⟩ := scale_centre_two hΛ h427 hs1 hs2
  set l₀ := Real.sqrt (Real.log 2) with hl₀
  have hl₀0 : 0 < l₀ := Real.sqrt_pos.2 (Real.log_pos one_lt_two)
  refine ⟨C₁ / l₀ + 2 * C₂ * (1 + 1 / l₀), by positivity,
    fun P hP φ hφm hφc k x y t ht => ?_⟩
  have := hP.1
  have hst : 1 ≤ Real.sqrt t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht
  have A := h1 P hP φ hφm hφc k x
  have B := (h2 P hP _ (euclideanNorm_half_smul_unitVector_lt_one k) (halfCorrector (φ k)) x y
    (Real.sqrt t) hst).const_mul (by norm_num : (0 : ℝ) < 2)
  have hsum := A.add B hs1
  have hmeas : AEMeasurable (fun a => |(φ k).potential a x -
      correctorHeatAverage ((φ k).potential a) t y|) P := by
    have h1 : Measurable (fun a => (φ k).potential a x) :=
      (hφm k).comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable (fun a => correctorHeatAverage ((φ k).potential a) t y) := by
      unfold correctorHeatAverage
      exact (((hφm k).mul ((continuous_euclideanHeatKernel t).measurable.comp
        (measurable_const.sub measurable_snd))).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure (Vec 2)))).measurable
    exact (h1.sub h2).abs.aemeasurable
  refine (hsum.of_le_ae hmeas (Eventually.of_forall fun a =>
    corrector_split (φ k) a x y (by linarith))).mono_scale ?_
  -- the scale
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
  rw [hsq]
  set l := Real.sqrt (Real.log (1 + t)) with hl
  have hdl : dimLog 2 (1 + t) = l := by
    unfold dimLog
    split_ifs with h
    · exact absurd h (lt_irrefl 2)
    · rw [hl, Real.sqrt_eq_rpow]
  rw [hdl]
  have hll₀ : l₀ ≤ l := Real.sqrt_le_sqrt (Real.log_le_log two_pos (by linarith))
  set w := 1 + euclideanNorm (x - y) / Real.sqrt t with hw
  have hw1 : 1 ≤ w := le_add_of_nonneg_right
    (div_nonneg (euclideanNorm_nonneg_915 _) (Real.sqrt_nonneg _))
  have hl1 : 1 ≤ l / l₀ := (one_le_div hl₀0).2 hll₀
  have e1 : C₁ ≤ C₁ / l₀ * l * w := by
    have : C₁ ≤ C₁ * (l / l₀) := le_mul_of_one_le_right hC₁.le hl1
    calc C₁ ≤ C₁ * (l / l₀) := this
      _ = C₁ / l₀ * l := by ring
      _ ≤ C₁ / l₀ * l * w := le_mul_of_one_le_right (by positivity) hw1
  have e2 : 2 * (C₂ * (l + 1) * w) ≤ 2 * C₂ * (1 + 1 / l₀) * l * w := by
    have : l + 1 ≤ (1 + 1 / l₀) * l := by
      have : 1 ≤ l / l₀ := hl1
      have e : (1 + 1 / l₀) * l = l + l / l₀ := by ring
      linarith
    have h0 : 0 ≤ 2 * C₂ * w := by positivity
    nlinarith
  nlinarith

/-! ## Lemma 9.15 -/

/-- **Lemma 9.15 for `d = 2`, `Λ > 1`**, from (9.70) and (4.147). -/
theorem lemma_9_15_two (h970 : estimate_9_70_statement) {Λ : ℝ} (hΛ : 1 < Λ)
    (h427 : ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField 2 Λ)) (G : CoefficientField 2 Λ → ℝ → Vec 2 → Vec 2 → ℝ)
      (DxG DyG : CoefficientField 2 Λ → ℝ → Vec 2 → Vec 2 → Vec 2)
      (φ : (k : Fin 2) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin 2, Measurable
        (fun p : CoefficientField 2 Λ × Vec 2 => (φ k).potential p.1 p.2)) →
      (∀ k : Fin 2, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ x y : Vec 2, ∀ t : ℝ, 1 ≤ t →
        AEOsBound P (fun a =>
            |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t x y -
              firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y|) σ
          (C * dimLog 2 (1 + t) * t ^ (-(1 / 2 : ℝ) - ((2 : ℕ) : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
  obtain ⟨M, hM, hb⟩ := corrector_bound_two hΛ h427 (le_max_right σ 1)
    (max_lt hσ.2 (by norm_num))
  have hL : ∀ t : ℝ, 1 ≤ t → 0 < dimLog 2 (1 + t) := by
    intro t ht
    unfold dimLog
    split_ifs with h
    · exact absurd h (lt_irrefl 2)
    · exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  refine assemble h970 le_rfl hΛ.le hσ hα (L := fun t => dimLog 2 (1 + t)) hL hM ?_
  intro P G DxG DyG φ hdata hφm hφc k x y t ht
  exact hb P hdata.law φ hφm hφc k x y t ht

/-- **Lemma 9.15** (AKM.txt 23271-23312): printed step proved; inputs open ((9.70) via
Lemma 9.14; (4.147) of Proposition 4.27, team A's approved statement qa-269, for `d = 2`), in the
form of `proposition_4_27_statement_l269` for every `Λ > 1`. -/
theorem lemma_9_15_of (h970 : estimate_9_70_statement)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r)))) :
    lemma_9_15_statement := by
  intro d hd Λ hΛ σ hσ α hα
  rcases hΛ.eq_or_lt with h1 | hΛ1
  · subst h1
    exact lemma_9_15_one h970 hd hσ hα
  rcases hd.eq_or_lt with h2 | h3
  · subst h2
    exact lemma_9_15_two h970 hΛ1 (h427 Λ hΛ1) hσ hα
  · exact lemma_9_15_three_le h970 h3 hΛ1 hσ hα

end Lemma915

end QSH
