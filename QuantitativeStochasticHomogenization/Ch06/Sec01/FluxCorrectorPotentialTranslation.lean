import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientStationarity
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestCorrectorTranslation

/-!
# Translation of the flux potential up to constants

Gradient stationarity makes the difference of the two translated potentials
spatially constant. Its unit-ball average is a measurable choice of that constant.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}
  {φ : Corrector P e}

/-- Unit-ball average of the difference between spatial and coefficient translations
of a flux-corrector potential. -/
def FluxCorrector.latticePotentialOffset (S : FluxCorrector φ)
    (z : LatticeIndex d) (i j : Fin d) (a : CoefficientField d K) : ℝ :=
  ⨍ x in ball 0 1, S.potential a (x + latticeShift z) i j -
    S.potential (translate (latticeShift z) a) x i j

theorem FluxCorrector.measurable_latticePotentialOffset (S : FluxCorrector φ)
    (z : LatticeIndex d) (i j : Fin d) : Measurable (S.latticePotentialOffset z i j) := by
  have hent : Continuous (fun M : Mat d => M i j) := by
    change Continuous (fun M : Fin d → Fin d → ℝ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  have hpot : Measurable (fun p : CoefficientField d K × Vec d => S.potential p.1 p.2 i j) :=
    hent.measurable.comp S.measurable_potential
  have hleft : Measurable (fun p : CoefficientField d K × Vec d =>
      S.potential p.1 (p.2 + latticeShift z) i j) :=
    hpot.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  have hright : Measurable (fun p : CoefficientField d K × Vec d =>
      S.potential (translate (latticeShift z) p.1) p.2 i j) :=
    hpot.comp (((measurable_translateCoefficient _).comp measurable_fst).prodMk measurable_snd)
  have hm := ((hleft.sub hright).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)).restrict (ball 0 1))).measurable
  unfold FluxCorrector.latticePotentialOffset
  simp_rw [setAverage_eq, smul_eq_mul]
  exact measurable_const.mul hm

/-- The actual potential has the indicated additive translation constant on a
common event for all lattice shifts and coordinate pairs. -/
theorem FluxCorrector.ae_potential_add_latticeShift (hd : 1 ≤ d)
    (S : FluxCorrector φ) (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (i j : Fin d), ∀ᵐ x ∂(volume : Measure (Vec d)),
      S.potential a (x + latticeShift z) i j =
        S.potential (translate (latticeShift z) a) x i j + S.latticePotentialOffset z i j a := by
  apply ae_all_iff.mpr
  intro z
  let v := latticeShift z
  have hT : MeasurePreserving (translate v) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  filter_upwards [S.grad_stationary hP z, S.weak_gradient,
    hT.quasiMeasurePreserving.ae S.weak_gradient] with a hstat hw hwt
  intro i j
  have hleft : HasWeakGradient univ
      (fun x => S.potential a (x + v) i j) (fun x => S.grad a i j (x + v)) := by
    simpa only [add_comm] using (hw i j).comp_add_left v
  have hleft' : HasWeakGradient univ
      (fun x => S.potential a (x + v) i j) (S.grad (translate v a) i j) := by
    apply hasWeakGradient_congr_ae isOpen_univ hleft (ae_eq_refl _)
    rw [Measure.restrict_univ]
    exact hstat.mono fun x hx => hx i j
  let f : Vec d → ℝ := fun x => S.potential a (x + v) i j -
    S.potential (translate v a) x i j
  have hwf := hasWeakGradient_sub hleft' (hwt i j)
  have hloc : LocallyIntegrable f volume :=
    locallyIntegrableOn_univ.mp (hwf ⟨0, hd⟩).1
  obtain ⟨c, hc⟩ := ae_eq_const_of_zero_weak_gradient hloc
    (fun l ψ hψ => by
      have h := (hwf l).2.2 ψ hψ
      simpa only [f, Measure.restrict_univ, Pi.sub_apply, sub_self, zero_mul,
        integral_zero, neg_zero] using h)
  have hconstant : S.latticePotentialOffset z i j a = c := by
    unfold FluxCorrector.latticePotentialOffset
    change (⨍ x in ball (0 : Vec d) 1, f x) = c
    rw [average_congr (ae_restrict_of_ae hc)]
    exact setAverage_const (volume_ball_zero_pos (d := d) zero_lt_one).ne'
      (volume_ball_zero_lt_top (d := d) 1).ne c
  filter_upwards [hc] with x hx
  change S.potential a (x + v) i j - S.potential (translate v a) x i j = c at hx
  rw [hconstant]
  linarith

end QSH
