import QuantitativeStochasticHomogenization.Ch06.Sec01.SublinearCorrectorsPrinted

/-!
# Common-scale bounds for basis flux correctors

The estimates for finitely many coordinate directions hold simultaneously above one
random scale with a stretched exponential moment.
-/

open MeasureTheory

namespace QSH

private noncomputable def finiteMaxScale (s θ : ℝ) : ℕ → ℝ
  | 0 => 1 / Real.log 2 ^ s⁻¹
  | n + 1 => (2 : ℝ) ^ s⁻¹ * max θ (finiteMaxScale s θ n)

private theorem finiteMaxScale_pos {s θ : ℝ} (n : ℕ) :
    0 < finiteMaxScale s θ n := by
  induction n with
  | zero => exact div_pos one_pos (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  | succ n ih =>
      exact mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_right ih)

private theorem exists_finite_osBound_max {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P] {s θ : ℝ}
    (hs : 0 < s) (Y : ι → Ω → ℝ)
    (I : Finset ι) (hY : ∀ i ∈ I, OsBound P (Y i) s θ) :
    ∃ X : Ω → ℝ, OsBound P X s (finiteMaxScale s θ I.card) ∧
      (∀ ω, 1 ≤ X ω) ∧ ∀ i ∈ I, ∀ ω, Y i ω ≤ X ω := by
  induction I using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => 1, ?_, fun _ => le_rfl, ?_⟩
      · simpa [finiteMaxScale] using
          (osBound_of_le_const (P := P) (X := fun _ : Ω => (1 : ℝ))
            measurable_const hs one_pos (Filter.Eventually.of_forall fun _ => le_rfl))
      · simp
  | @insert i I hi ih =>
      have hYi : OsBound P (Y i) s θ := hY i (Finset.mem_insert_self _ _)
      obtain ⟨X, hX, hXone, hXY⟩ := ih (fun j hj => hY j (Finset.mem_insert_of_mem hj))
      refine ⟨fun ω => max (Y i ω) (X ω), ?_, ?_, ?_⟩
      · simpa only [Finset.card_insert_of_notMem hi, finiteMaxScale] using osBound_max hYi hX
      · intro ω
        exact (hXone ω).trans (le_max_right _ _)
      · intro j hj ω
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact le_max_left _ _
        · exact (hXY j hj ω).trans (le_max_right _ _)

/-- Any finite family of unit-slope flux correctors obeys the oscillation estimate
on one almost-sure event above a common random scale. -/
theorem exists_basis_fluxCorrector_common_scale (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ s : ℝ, 0 < s → s < d → ∃ Cs : ℝ, 0 < Cs ∧
        ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ φ : ∀ i : Fin d, Corrector P (unitVector i),
        ∀ S : ∀ i : Fin d, FluxCorrector (φ i),
          ∃ X : CoefficientField d K → ℝ, Measurable X ∧ OsBound P X s Cs ∧
            ∀ᵐ a ∂P, 1 ≤ X a ∧
              (∀ i : Fin d, IsHeatSelectedFluxGradient (centeredFlux (φ i) a) ((S i).grad a)) ∧
              ∀ i : Fin d, ∀ r : ℝ, X a ≤ r →
              Real.sqrt (⨍ x in ball 0 r,
                frobeniusNorm ((S i).potential a x -
                  (Matrix.of fun j k => ⨍ y in ball 0 r, (S i).potential a y j k)) ^ 2) ≤
                    C * r ^ (1 - β * ((d : ℝ) - s)) := by
  classical
  obtain ⟨β, C, hβ, hC, hsub⟩ := sublinearCorrectors_printed d hd K hK
  refine ⟨β, C, hβ, hC, fun s hs hsd => ?_⟩
  obtain ⟨θ, _hθ, hsub⟩ := hsub s hs hsd
  refine ⟨finiteMaxScale s θ d, finiteMaxScale_pos (s := s) (θ := θ) d, ?_⟩
  intro P hP φ S
  have : IsProbabilityMeasure P := hP.1
  have hunit (i : Fin d) : euclideanNorm (unitVector i) = 1 := by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  have hscale (i : Fin d) := (hsub P hP _ (hunit i) (φ i)).2 (S i)
  choose Y hYm hY hYa using hscale
  obtain ⟨X, hX, hXone, hXY⟩ := exists_finite_osBound_max P hs Y Finset.univ
    (fun i _ => hY i)
  refine ⟨X, hX.1, ?_, ?_⟩
  · simpa using hX
  · filter_upwards [ae_all_iff.mpr hYa,
      ae_all_iff.mpr (fun i => (S i).heat_selected)] with a ha hheat
    refine ⟨hXone a, hheat, ?_⟩
    intro i r hr
    have hbound := (ha i).2 r ((hXY i (Finset.mem_univ i) a).trans hr)
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hbound.1

end QSH
