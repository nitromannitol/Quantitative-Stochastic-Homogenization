import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorSliceIdentification

/-!
# Identification on the inner caloric cylinder

The unit commutator integral represents the weak caloric datum almost
everywhere on the inner space-time cylinder.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- The unit commutator integral agrees almost everywhere with the weak caloric datum on the
inner cylinder, including its terminal time. -/
theorem ae_eq_caloricUnitCommutatorIntegral_cylinder {d : ℕ}
    (w : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    (hw : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
      (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) w) :
    ∀ᵐ p ∂(volume.restrict
      (ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4 : ℝ)) 0)),
      w.toFun p = caloricUnitCommutatorIntegral w.toFun p := by
  let U : Set (Vec d) := ball 0 (1 / 2)
  let J : Set ℝ := Ioc (-(1 / 4 : ℝ)) 0
  let μ : Measure (Vec d) := volume.restrict U
  let ν : Measure ℝ := volume.restrict J
  have hprod : μ.prod ν = volume.restrict (U ×ˢ J) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hU : MeasurableSet U := (isOpen_ball_zero _).measurableSet
  have hJ : MeasurableSet J := measurableSet_Ioc
  have hsub : U ×ˢ J ⊆ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0 := by
    intro p hp
    exact ⟨ball_subset_ball_of_le (by norm_num) hp.1,
      ⟨by linarith [hp.2.1], hp.2.2⟩⟩
  have hneighborhood : U ×ˢ J ⊆ caloricUnitCutoffNeighborhood d := by
    intro p hp
    exact mem_caloricUnitCutoffNeighborhood hp.1 ⟨hp.2.1.le, hp.2.2⟩
  have hw₁ : IntegrableOn w.toFun (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    have h := integrableOn_parH1_ball_time_slab (a := (-1 : ℝ)) (b := 0) w
    have hsubI : Ioc (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 0 :=
      fun _ hs => ⟨hs.1.le, hs.2⟩
    rwa [inter_eq_left.mpr hsubI] at h
  have hwmeas : AEMeasurable w.toFun (μ.prod ν) := by
    rw [hprod]
    exact (w.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable.aemeasurable
  have hcmeas : AEMeasurable (caloricUnitCommutatorIntegral w.toFun) (μ.prod ν) := by
    rw [hprod]
    exact ((continuousOn_caloricUnitCommutatorIntegral hw₁).mono hneighborhood).aemeasurable
      (hU.prod hJ)
  have hwslice : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      w.toFun (x, t) = hwmeas.mk w.toFun (x, t) := by
    simpa only [Function.comp_def, Prod.swap_prod_mk] using
      (Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
          hwmeas.ae_eq_mk))
  have hcslice : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      caloricUnitCommutatorIntegral w.toFun (x, t) =
        hcmeas.mk (caloricUnitCommutatorIntegral w.toFun) (x, t) := by
    simpa only [Function.comp_def, Prod.swap_prod_mk] using
      (Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
          hcmeas.ae_eq_mk))
  have hrepmeas : MeasurableSet {p | hwmeas.mk w.toFun p =
      hcmeas.mk (caloricUnitCommutatorIntegral w.toFun) p} :=
    measurableSet_eq_fun hwmeas.measurable_mk hcmeas.measurable_mk
  have hrepslice : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      hwmeas.mk w.toFun (x, t) =
        hcmeas.mk (caloricUnitCommutatorIntegral w.toFun) (x, t) := by
    filter_upwards [ae_restrict_mem hJ, hwslice, hcslice] with t ht hwt hct
    have hs := ae_eq_caloricUnitCommutatorIntegral_spatial w hw ⟨ht.1.le, ht.2⟩
    filter_upwards [hwt, hct, hs] with x hxw hxc hx
    exact hxw.symm.trans (hx.trans hxc)
  have hrep : hwmeas.mk w.toFun =ᵐ[μ.prod ν]
      hcmeas.mk (caloricUnitCommutatorIntegral w.toFun) :=
    (Measure.ae_prod_iff_ae_ae hrepmeas).2 ((Measure.ae_ae_comm hrepmeas).2 hrepslice)
  have hresult : w.toFun =ᵐ[μ.prod ν] caloricUnitCommutatorIntegral w.toFun :=
    hwmeas.ae_eq_mk.trans (hrep.trans hcmeas.ae_eq_mk.symm)
  rw [hprod] at hresult
  filter_upwards [hresult] with p hp
  exact hp

end QSH
