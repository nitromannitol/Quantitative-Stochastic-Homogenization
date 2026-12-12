import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelSingular
import QuantitativeStochasticHomogenization.AppE.PropositionE1Holds
import QuantitativeStochasticHomogenization.Ch09.Sec02.Theorem820Supplied

/-!
# The Duhamel identity b20 (piece D7 of c80p)

Filled gap: the proof of the Duhamel identity for the two-scale class, named input b20
(`duhamelTwoScale_statement`), behind (9.74) (AKM.txt 23340–23353) and (9.84) (AKM.txt
23676–23693). The book says only "by an integration by parts" and (AKM.txt 23701–23704) that the
interval near `t′ = t + s` is "tricky". FILL check lc-chk2 c80pfill: ACCEPT.

The assembly (end of R5, piece D7; tasks/c80.report.md, 'c80p plan'): almost surely the
correctors are admissible potentials (`corrector_ae_classPotentials`) and solve the corrector
equation (`Corrector.harmonic`); `∇_yP` is replaced by its measurable version
(`gradYVersion_data`, `integrand_ae_eq_gradYVersion`); then, with `T = t + s`,
* the space integrand is integrable for `t′ < T` (`integrable_duhamel_space`);
* the time integrand is integrable on `[t, T]` (`intervalIntegrable_duhamel_integrand`, D5);
* for `t < t₂ < T`, `∫ W(t₂) P(T − t₂) − ∫ W(t) P(s) = ∫_t^{t₂} h` (piece D3,
  `class_green_sub_eq_integral`); as `t₂ → T`, the left side tends to `W(T, x) − ∫ W(t) P(s)`
  (piece D4, `tendsto_class_green_terminal`) and the right side to `∫_t^T h` (continuity of the
  primitive of an integrable function).
Proposition E.1 is `propositionE1_holds`.

Composition: `Lemma919.lemma_9_19_of_remaining_inputs`, Lemma 9.19 proved from b23b and (4.147)
(named inputs), `lemma_9_19_of_proved_inputs` with b20 supplied.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

open Duhamel CorrectorRepresentation in
/-- **The Duhamel identity for the two-scale class** (b20, (9.84)), proved (FILL check lc-chk2
c80pfill: ACCEPT). -/
theorem duhamelTwoScale : duhamelTwoScale_statement := by
  intro d _ Λ hΛ P G DxG DyG φ hGd
  have hE1 := propositionE1_holds d Λ
  filter_upwards [corrector_ae_classPotentials hΛ φ, ae_all_iff.2 fun k => (φ k).harmonic]
    with a hφ hdiv hφc t s _ hs x A A' B B' hW
  have hY0 := hGd.family.sliceGradY a
  obtain ⟨hG, hm, hY⟩ := gradYVersion_data (hGd.family.green a) hY0
  set D := GreenGradientVersion.gradYVersion (G a) with hD
  have hT : t < t + s := by linarith
  set ψ : Fin d → Vec d → ℝ := fun k => (φ k).potential a with hψ
  set Dψ : Fin d → Vec d → Vec d := fun k => (φ k).grad a with hDψ
  set h : ℝ → ℝ := fun t' => ∫ z, (twoScaleClassTime A' B' ψ t' z * G a (t + s - t') x z +
    dot ((a z).mulVec (twoScaleClassGrad A B ψ Dψ t' z)) (D (t + s - t') x z)) with hh
  have hsp : ∀ t' ∈ Ico t (t + s), (fun z => twoScaleClassTime A' B' ψ t' z *
      G a (t + s - t') x z + dot ((a z).mulVec (twoScaleClassGrad A B ψ Dψ t' z))
        (DyG a (t + s - t') x z)) =ᵐ[volume] fun z => twoScaleClassTime A' B' ψ t' z *
      G a (t + s - t') x z + dot ((a z).mulVec (twoScaleClassGrad A B ψ Dψ t' z))
        (D (t + s - t') x z) := fun t' ht' =>
    integrand_ae_eq_gradYVersion a hY0 _ _ (sub_pos.2 ht'.2) x
  have heq : ∀ t' ∈ Ico t (t + s), (∫ z, (twoScaleClassTime A' B' ψ t' z *
      G a (t + s - t') x z + dot ((a z).mulVec (twoScaleClassGrad A B ψ Dψ t' z))
        (DyG a (t + s - t') x z))) = h t' := fun t' ht' => integral_congr_ae (hsp t' ht')
  have hII : IntervalIntegrable h volume t (t + s) :=
    intervalIntegrable_duhamel_integrand hE1 hΛ a hG hm hY hφ hφc hdiv hW x hT
  refine ⟨fun t' ht' => ?_, hII.congr_uIoo fun t' ht' => ?_, ?_⟩
  · obtain ⟨i1, i2⟩ := integrable_duhamel_space hE1 hΛ a hG hm hY hφ hW x ht'
    exact (i1.add i2).congr (hsp t' ht').symm
  · rw [uIoo_of_le hT.le] at ht'
    exact (heq t' ⟨ht'.1.le, ht'.2⟩).symm
  have hae : ∀ᵐ t' ∂(volume : Measure ℝ), t' ≠ t + s :=
    compl_mem_ae_iff.2 (measure_singleton (t + s))
  rw [intervalIntegral.integral_congr_ae (g := h) (hae.mono fun t' hne hmem => by
      rw [uIoc_of_le hT.le] at hmem
      exact heq t' ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne⟩)]
  -- the limit `t₂ → T`
  have := right_nhdsWithin_Ioo_neBot hT
  have hprim : Tendsto (fun b => ∫ r in t..b, h r) (𝓝[Ioo t (t + s)] (t + s))
      (𝓝 (∫ r in t..(t + s), h r)) :=
    ((intervalIntegral.continuousOn_primitive_interval' hII left_mem_uIcc) (t + s)
      right_mem_uIcc).mono fun b hb => by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hb
  have hterm := ((tendsto_class_green_terminal hE1 hΛ a hG hY hφ hφc hW hT x).mono_left
    (nhdsWithin_mono _ (Ioo_subset_Iio_self (a := t)))).sub_const
      (∫ z, twoScaleClass A B ψ t z * G a (t + s - t) x z)
  rw [add_sub_cancel_left] at hterm
  refine tendsto_nhds_unique hprim (hterm.congr' (eventually_nhdsWithin_of_forall fun b hb => ?_))
  obtain ⟨h1, h2, h3⟩ := class_green_sub_eq_integral hE1 hΛ a hG hm hY hφ hW x le_rfl hb.1 hb.2
  rw [add_sub_cancel_left] at h3
  rw [h3, ← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hb.1.le] at hr
  obtain ⟨i1, i2⟩ := integrable_duhamel_space hE1 hΛ a hG hm hY hφ hW x
    ⟨hr.1, hr.2.trans_lt hb.2⟩
  exact (integral_add i1 i2).symm

namespace Lemma919

/-- **Lemma 9.19** proved from b23b and (4.147) (named inputs): `lemma_9_19_of_proved_inputs`
with b20 supplied (`duhamelTwoScale`). -/
theorem lemma_9_19_of_remaining_inputs (h428 : remark_4_28_statement)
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
    lemma_9_19_statement :=
  lemma_9_19_of_proved_inputs h428 duhamelTwoScale h427

end Lemma919

end QSH
