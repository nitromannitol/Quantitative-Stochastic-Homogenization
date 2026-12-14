import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317AllCorrectors

/-!
# Corrector bounds of Lemma 3.17 at an arbitrary center

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 3.17, (3.85)-(3.86) (AKM 6974-7056), at the center `z` instead of the origin:
`exists_translated_corrector_bounds`, from `exists_corrector_bounds` (Lemma317AllCorrectors.lean,
from `lemma_3_17`) and the translation lemmas of TranslatedCorrectorBounds.lean. The declaration
was moved here verbatim from TranslatedCorrectorBounds.lean, which lies below Lemma 3.17 in the
imports.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The corrector bounds of Lemma 3.17 at an arbitrary center.** There are `β, C > 0` such
that for every `s ∈ (0, d)` there is `C_s` with: for every law, homogenization data `S` and
center `z` there is a random radius `X ≥ 1` with `X ≤ O_s(C_s)` such that almost surely, for
every `i` and every `t ≥ X + d`, the corrector `φ_{e_i}` satisfies
`∫_{B_t(z)} (φ_{e_i} - c)² ≤ 2^d (C (2t)^{1-β(d-s)})² |B_t|` for some constant `c` and
`∫_{B_t(z)} |e_i + ∇φ_{e_i}|² ≤ 2^{d+1} (1 + C²) |B_t|`. -/
theorem exists_translated_corrector_bounds (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < d → ∃ Cs : ℝ, 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
        ∀ z : Vec d, ∃ X : CoefficientField d Λ → ℝ, Measurable X ∧ OsBound P X s Cs ∧
          (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ i : Fin d, ∀ t : ℝ, X a + d ≤ t →
            (∃ c : ℝ, ∫ x in ball z t, ((S.corrector (unitVector i)).potential a x - c) ^ 2 ≤
              2 ^ d * (C * (2 * t) ^ (1 - β * ((d : ℝ) - s))) ^ 2 * volume.real (ball z t)) ∧
            ∫ x in ball z t, euclideanSq (correctorColumn S a i x) ≤
              2 ^ (d + 1) * (1 + C ^ 2) * volume.real (ball z t) := by
  obtain ⟨β, C, hβ, hC, hE8⟩ := exists_corrector_bounds d hd Λ hΛ
  refine ⟨β, C, hβ, hC, fun s hs hsd => ?_⟩
  obtain ⟨Cs, hCs, hP8⟩ := hE8 s hs hsd
  refine ⟨Cs, hCs, fun P hP S z => ?_⟩
  obtain ⟨X, hXm, hXos, hX1, hXae⟩ := hP8 P hP
  obtain ⟨m, hm⟩ := exists_latticeShift_near z
  have hT : MeasurePreserving (translate (latticeShift m)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 m⟩
  refine ⟨fun a => X (translate (latticeShift m) a), hXm.comp hT.measurable,
    hXos.comp_measurePreserving hT, fun a => hX1 _, ?_⟩
  have hunit : ∀ i : Fin d, euclideanNorm (unitVector i) = 1 := fun i => by
    rw [euclideanNorm, euclideanSq_unitVector, Real.sqrt_one]
  have h8 := hT.quasiMeasurePreserving.ae
    (ae_all_iff.2 fun i : Fin d => hXae (unitVector i) (hunit i) (S.corrector (unitVector i)))
  have hwgT := hT.quasiMeasurePreserving.ae
    (ae_all_iff.2 fun i : Fin d => (S.corrector (unitVector i)).weak_gradient)
  have hlocT := hT.quasiMeasurePreserving.ae
    (ae_all_iff.2 fun i : Fin d => (S.corrector (unitVector i)).locally_square_integrable)
  filter_upwards [h8, hwgT, hlocT,
    ae_all_iff.2 fun i : Fin d => (S.corrector (unitVector i)).weak_gradient,
    ae_all_iff.2 fun i : Fin d => (S.corrector (unitVector i)).stationary m]
    with a h8a hwgTa hlocTa hwga hsta
  intro i t ht
  set b := translate (latticeShift m) a with hb
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hX1a : 1 ≤ X b := hX1 b
  have ht0 : 0 < t := by linarith
  have hzy : euclideanNorm (z - latticeShift m) ≤ t := by linarith
  have h2t : X b ≤ 2 * t := by linarith
  obtain ⟨hosc8, hen8⟩ := h8a i (2 * t) h2t
  have hG : ∀ᵐ x, (S.corrector (unitVector i)).grad a x =
      (S.corrector (unitVector i)).grad b (x - latticeShift m) := by
    have := (measurePreserving_sub_right volume (latticeShift m)).quasiMeasurePreserving.ae
      (hsta i)
    filter_upwards [this] with x hx
    simpa only [sub_add_cancel] using hx
  obtain ⟨c, hc⟩ := exists_ae_eq_comp_sub_add_const hd0 (hwga i) (hwgTa i) (latticeShift m) hG
  have hloc2 := hlocTa i (2 * t) (by positivity)
  refine ⟨⟨_, integral_ball_sq_sub_le_of_translate hc ht0 hzy hloc2.1 hosc8⟩, ?_⟩
  have hint : IntegrableOn (fun x => euclideanSq ((S.corrector (unitVector i)).grad b x))
      (ball 0 (2 * t)) := by
    have hk : ∀ k, MemLp (fun x => (S.corrector (unitVector i)).grad b x k) 2
        (volume.restrict (ball 0 (2 * t))) := fun k =>
      hloc2.2.of_le (((measurable_pi_apply k).comp
        ((S.corrector (unitVector i)).measurable_grad.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact norm_le_pi_norm ((S.corrector (unitVector i)).grad b x) k)
    exact (integrable_finsetSum Finset.univ fun k _ => (hk k).integrable_sq).congr
      (Eventually.of_forall fun x => by simp only [euclideanSq, dot, sq])
  exact integral_ball_euclideanSq_unitVector_add_le hG ht0 hzy hint hen8 i

end QSH
