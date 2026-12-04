import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorTestedTrace
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorIntegralContinuous
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction

/-!
# Identification of caloric slices

The unit commutator integral represents every inner time slice of a weak
caloric function almost everywhere on the inner ball.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- The unit commutator integral agrees almost everywhere with each inner time slice. -/
theorem ae_eq_caloricUnitCommutatorIntegral_spatial {d : ℕ}
    (w : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    (hw : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
      (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) w)
    {τ : ℝ} (hτ : τ ∈ Icc (-(1 / 4 : ℝ)) 0) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / 2))),
      w.toFun (x, τ) = caloricUnitCommutatorIntegral w.toFun (x, τ) := by
  have hU : IsOpen (ball (0 : Vec d) (1 / 2)) := isOpen_ball_zero _
  have hsub : ball (0 : Vec d) (1 / 2) ⊆ ball 0 1 :=
    ball_subset_ball_of_le (by norm_num)
  have hτI : τ ∈ Ioc (-1 : ℝ) 0 := by
    constructor
    · linarith [hτ.1]
    · exact hτ.2
  have hw₁ : IntegrableOn w.toFun (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    have h := integrableOn_parH1_ball_time_slab (a := (-1 : ℝ)) (b := 0) w
    have hsubI : Ioc (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 0 :=
      fun _ hs => ⟨hs.1.le, hs.2⟩
    rwa [inter_eq_left.mpr hsubI] at h
  have hwloc : LocallyIntegrableOn (fun x => w.toFun (x, τ))
      (ball (0 : Vec d) (1 / 2)) volume := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
    exact (w.sliceL2loc τ hτI K hK (hKU.trans hsub)).integrable (by norm_num)
  have hcloc : LocallyIntegrableOn
      (fun x => caloricUnitCommutatorIntegral w.toFun (x, τ))
      (ball (0 : Vec d) (1 / 2)) volume :=
    (continuousOn_caloricUnitCommutatorIntegral_spatial hw₁ hτ).locallyIntegrableOn
      hU.measurableSet
  have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hwloc.sub hcloc)
    fun ψ hψ hψc hψU => by
      have htest : IsSpatialTest (ball (0 : Vec d) (1 / 2)) ψ := ⟨hψ, hψc, hψU⟩
      have hψB : tsupport ψ ⊆ ball (0 : Vec d) 1 := hψU.trans hsub
      have htrace := (integral_caloricUnitCommutatorIntegral_eq_trace w hw hτ
        ⟨hψ, hψc⟩ hψU).2
      have i1 : IntegrableOn (fun x => w.toFun (x, τ) * ψ x)
          (ball (0 : Vec d) (1 / 2)) := integrableOn_mul_spatialTest hwloc htest
      have i2 : IntegrableOn (fun x => caloricUnitCommutatorIntegral w.toFun (x, τ) * ψ x)
          (ball (0 : Vec d) (1 / 2)) := integrableOn_mul_spatialTest hcloc htest
      have hpair :
          (∫ x in ball (0 : Vec d) (1 / 2), w.toFun (x, τ) * ψ x) =
            ∫ x in ball (0 : Vec d) (1 / 2),
              caloricUnitCommutatorIntegral w.toFun (x, τ) * ψ x := by
        calc
          _ = ∫ x, w.toFun (x, τ) * ψ x :=
            setIntegral_eq_integral_of_tsupport_subset hψU _
          _ = ∫ x in ball (0 : Vec d) 1, w.toFun (x, τ) * ψ x :=
            (setIntegral_eq_integral_of_tsupport_subset hψB _).symm
          _ = ∫ x in ball (0 : Vec d) 1, ψ x *
              caloricUnitCommutatorIntegral w.toFun (x, τ) := htrace
          _ = ∫ x in ball (0 : Vec d) 1,
              caloricUnitCommutatorIntegral w.toFun (x, τ) * ψ x := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact mul_comm _ _
          _ = ∫ x, caloricUnitCommutatorIntegral w.toFun (x, τ) * ψ x :=
            setIntegral_eq_integral_of_tsupport_subset hψB _
          _ = ∫ x in ball (0 : Vec d) (1 / 2),
              caloricUnitCommutatorIntegral w.toFun (x, τ) * ψ x :=
            (setIntegral_eq_integral_of_tsupport_subset hψU _).symm
      have e0 : (∫ x, ψ x • (w.toFun (x, τ) -
          caloricUnitCommutatorIntegral w.toFun (x, τ))) =
          ∫ x in ball (0 : Vec d) (1 / 2),
            (w.toFun (x, τ) - caloricUnitCommutatorIntegral w.toFun (x, τ)) * ψ x := by
        rw [setIntegral_eq_integral_of_tsupport_subset hψU]
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [smul_eq_mul]
        ring
      change (∫ x, ψ x • (w.toFun (x, τ) -
        caloricUnitCommutatorIntegral w.toFun (x, τ))) = 0
      rw [e0]
      calc
        _ = ∫ x in ball (0 : Vec d) (1 / 2),
            (w.toFun (x, τ) * ψ x -
              caloricUnitCommutatorIntegral w.toFun (x, τ) * ψ x) := by
          apply integral_congr_ae
          filter_upwards [] with x
          ring
        _ = (∫ x in ball (0 : Vec d) (1 / 2), w.toFun (x, τ) * ψ x) -
            ∫ x in ball (0 : Vec d) (1 / 2),
              caloricUnitCommutatorIntegral w.toFun (x, τ) * ψ x := integral_sub i1 i2
        _ = 0 := sub_eq_zero.mpr hpair
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hzero] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

end QSH
