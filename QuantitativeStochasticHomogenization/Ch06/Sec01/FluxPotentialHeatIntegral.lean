import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialLargeTimeL2

/-!
# The stationary heat integral of the corrector flux

The signed potential obtained by integrating the heat gradients is compatible
with lattice translation of the given first-order corrector.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

/-- The two heat-gradient time integrals giving a flux potential. -/
def Corrector.fluxHeatPotential (φ : Corrector P e) (a : CoefficientField d K)
    (x : Vec d) : Mat d := fun i j =>
  (∫ t in Ioi (0 : ℝ), heatGradConv t i (fun y => representativeFlux φ a y j) x) -
    ∫ t in Ioi (0 : ℝ), heatGradConv t j (fun y => representativeFlux φ a y i) x

theorem Corrector.measurable_fluxHeatPotential (φ : Corrector P e) :
    Measurable (fun p : CoefficientField d K × Vec d => φ.fluxHeatPotential p.1 p.2) := by
  have hm (i j : Fin d) : Measurable (fun p : CoefficientField d K × Vec d =>
      ∫ t in Ioi (0 : ℝ), heatGradConv t i (fun y => representativeFlux φ p.1 y j) p.2) := by
    have h := (measurable_representativeFlux_heatGradConv φ i j).comp
      ((measurable_swap.comp measurable_fst).prodMk measurable_snd)
    exact (h.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable
  apply measurable_borel_mat
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => (hm i j).sub (hm j i)

/-- The heat integral is pointwise skew-symmetric. -/
theorem Corrector.fluxHeatPotential_apply_swap (φ : Corrector P e)
    (a : CoefficientField d K) (x : Vec d) (i j : Fin d) :
    φ.fluxHeatPotential a x j i = -φ.fluxHeatPotential a x i j := by
  simp only [Corrector.fluxHeatPotential]
  ring

/-- On one event for all lattice shifts, every heat-gradient convolution
translates with the given first-order corrector. -/
theorem Corrector.ae_heatGradConv_representativeFlux_translate (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (t : ℝ) (i j : Fin d) (x : Vec d),
      heatGradConv t i (fun y => representativeFlux φ a y j) (x + latticeShift z) =
        heatGradConv t i (fun y => representativeFlux φ (translate (latticeShift z) a) y j) x := by
  apply ae_all_iff.mpr
  intro z
  let v := latticeShift z
  filter_upwards [φ.stationary z] with a ha
  have hrep : ∀ᵐ y ∂(volume : Measure (Vec d)),
      representativeFlux φ a (y + v) = centeredFlux φ a (y + v) :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae (representativeFlux_ae_eq φ a)
  have hF : ∀ᵐ y ∂volume,
      representativeFlux φ a (y + v) = representativeFlux φ (translate v a) y := by
    filter_upwards [hrep, representativeFlux_ae_eq φ (translate v a), ha] with y hy hyt hg
    rw [hy, hyt]
    simp only [centeredFlux, translate, v, hg, add_comm]
  intro t i j x
  simp only [heatGradConv_eq_kernel]
  rw [← integral_add_right_eq_self (μ := volume)
    (fun y => heatGradKernel t i (x + v - y) * representativeFlux φ a y j) v]
  apply integral_congr_ae
  filter_upwards [hF] with y hy
  rw [add_sub_add_right_eq_sub, hy]

/-- The heat integral is lattice stationary on a common event for all shifts
and all spatial points. -/
theorem Corrector.ae_fluxHeatPotential_translate (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
      φ.fluxHeatPotential a (x + latticeShift z) =
        φ.fluxHeatPotential (translate (latticeShift z) a) x := by
  filter_upwards [φ.ae_heatGradConv_representativeFlux_translate] with a ha
  intro z x
  ext i j
  simp only [Corrector.fluxHeatPotential, ha z]

end QSH
