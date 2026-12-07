import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeErgodicity
import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeCellNorms
import QuantitativeStochasticHomogenization.Ch03.Sec04.StationaryFields
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroWeakGradientConstant
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence

/-!
# Uniqueness of the stationary scalar potential with zero expected cell mean

Two stationary scalar potentials of the same gradient field differ almost everywhere by a constant
depending measurably on the coefficient field. That constant is lattice invariant, hence almost
surely constant by ergodicity, and the zero expected cell mean forces it to vanish. This is the
uniqueness clause of Theorem 4.1 (4.5) of Armstrong, Kuusi and Mourrat. No local integrability
beyond that carried by `HasWeakGradient` is assumed.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

private theorem volume_unitCell_eq_one_sp {d : ℕ} : volume (unitCell d) = 1 := by
  have h := volume_latticeCell_one (0 : LatticeIndex d)
  rw [latticeCell_one_eq_translate_unitCell] at h
  have hz : latticeShift (0 : LatticeIndex d) = 0 := by
    ext i
    simp [latticeShift]
  simpa only [hz, sub_zero, Set.ofPred_mem_eq] using h

private theorem integral_unitCell_of_ae_eq_const_sp {d : ℕ} {f : Vec d → ℝ} {κ : ℝ}
    (h : f =ᵐ[volume] fun _ => κ) : ∫ x in unitCell d, f x = κ := by
  rw [integral_congr_ae (ae_restrict_of_ae h), setIntegral_const, Measure.real,
    volume_unitCell_eq_one_sp, ENNReal.toReal_one, one_smul]

private theorem integrableOn_unitCell_of_locallyIntegrable {d : ℕ} {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) : IntegrableOn f (unitCell d) volume := by
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine (hf.integrableOn_isCompact hc).mono_set ?_
  intro x hx i hi
  exact Set.Ico_subset_Icc_self (hx i hi)

/-- Two weak potentials of the same gradient on `ℝ^d` differ by an almost everywhere constant. -/
private theorem ae_sub_const_of_hasWeakGradient {d : ℕ} (hd : 2 ≤ d) {f₁ f₂ : Vec d → ℝ}
    {g : Vec d → Vec d} (h₁ : HasWeakGradient Set.univ f₁ g)
    (h₂ : HasWeakGradient Set.univ f₂ g) :
    ∃ c : ℝ, (fun x => f₁ x - f₂ x) =ᵐ[volume] fun _ => c := by
  have hweak := hasWeakGradient_sub h₁ h₂
  have hweak0 := hasWeakGradient_congr_ae isOpen_univ hweak (ae_eq_refl _)
    (f' := fun x => f₁ x - f₂ x) (G' := fun _ => (0 : Vec d))
    (Eventually.of_forall fun x => by ext l; simp)
  have hloc : LocallyIntegrable (fun x => f₁ x - f₂ x) volume :=
    locallyIntegrableOn_univ.mp (hweak ⟨0, by omega⟩).1
  exact ae_eq_const_of_zero_weak_gradient hloc
    (fun l ψ hψ => by
      have h := (hweak0 l).2.2 ψ hψ
      simpa only [Measure.restrict_univ, Pi.zero_apply, zero_mul,
        integral_zero, neg_zero] using h)

/-- **Uniqueness of the stationary scalar potential** (the uniqueness clause of Theorem 4.1,
(4.5)): two `ℤ^d`-stationary random fields with the same weak gradient on `ℝ^d` almost surely,
whose unit-cell means are integrable with expectation zero, agree almost everywhere in space,
almost surely. The only local integrability used is the one in `HasWeakGradient`. -/
theorem ae_eq_of_stationary_potential {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ}
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {g : CoefficientField d Λ → Vec d → Vec d} {ψ₁ ψ₂ : CoefficientField d Λ → Vec d → ℝ}
    (hs₁ : IsStationaryRandomField P ψ₁) (hs₂ : IsStationaryRandomField P ψ₂)
    (hg₁ : ∀ᵐ a ∂P, HasWeakGradient Set.univ (ψ₁ a) (g a))
    (hg₂ : ∀ᵐ a ∂P, HasWeakGradient Set.univ (ψ₂ a) (g a))
    (hi₁ : Integrable (fun a => ∫ x in unitCell d, ψ₁ a x) P)
    (hi₂ : Integrable (fun a => ∫ x in unitCell d, ψ₂ a x) P)
    (hm₁ : (∫ a, ∫ x in unitCell d, ψ₁ a x ∂volume ∂P) = 0)
    (hm₂ : (∫ a, ∫ x in unitCell d, ψ₂ a x ∂volume ∂P) = 0) :
    ∀ᵐ a ∂P, ψ₁ a =ᵐ[volume] ψ₂ a := by
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure P := hP.1
  have hconst : ∀ᵐ a ∂P, ∃ c : ℝ, (fun x => ψ₁ a x - ψ₂ a x) =ᵐ[volume] fun _ => c := by
    filter_upwards [hg₁, hg₂] with a h1 h2
    exact ae_sub_const_of_hasWeakGradient hd h1 h2
  have hwm : Measurable (fun p : CoefficientField d Λ × Vec d => ψ₁ p.1 p.2 - ψ₂ p.1 p.2) :=
    hs₁.1.sub hs₂.1
  let c : CoefficientField d Λ → ℝ := fun a => ∫ x in unitCell d, ψ₁ a x - ψ₂ a x
  have hcm : Measurable c :=
    (hwm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (unitCell d))).measurable
  have hinv : ∀ z : LatticeIndex d,
      (fun a => c (translate (latticeShift z) a)) =ᵐ[P] c := by
    intro z
    filter_upwards [hs₁.2 z, hs₂.2 z, hconst] with a h1 h2 hc
    obtain ⟨κ, hκ⟩ := hc
    have hκ' : (fun x => ψ₁ a (x + latticeShift z) - ψ₂ a (x + latticeShift z)) =ᵐ[volume]
        fun _ => κ :=
      (measurePreserving_add_right volume (latticeShift z)).quasiMeasurePreserving.ae_eq_comp hκ
    have e1 : c (translate (latticeShift z) a) =
        ∫ x in unitCell d, ψ₁ a (x + latticeShift z) - ψ₂ a (x + latticeShift z) := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, hx2]
    have e2 : c a = κ := integral_unitCell_of_ae_eq_const_sp hκ
    rw [e1, e2]
    exact integral_unitCell_of_ae_eq_const_sp hκ'
  obtain ⟨c₀, hc₀⟩ := hP.ae_eq_const_of_lattice_invariant hcm hinv
  have hint : ∀ ψ : CoefficientField d Λ → Vec d → ℝ,
      (∀ᵐ a ∂P, HasWeakGradient Set.univ (ψ a) (g a)) →
      ∀ᵐ a ∂P, IntegrableOn (ψ a) (unitCell d) volume := by
    intro ψ hψ
    filter_upwards [hψ] with a ha
    exact integrableOn_unitCell_of_locallyIntegrable
      (locallyIntegrableOn_univ.mp (ha ⟨0, by omega⟩).1)
  have hceq : c =ᵐ[P] fun a => (∫ x in unitCell d, ψ₁ a x) - ∫ x in unitCell d, ψ₂ a x := by
    filter_upwards [hint ψ₁ hg₁, hint ψ₂ hg₂] with a h1 h2
    exact integral_sub h1 h2
  have hc0 : ∫ a, c a ∂P = 0 := by
    rw [integral_congr_ae hceq, integral_sub hi₁ hi₂, hm₁, hm₂, sub_zero]
  have hc₀0 : c₀ = 0 := by
    have : ∫ a, c a ∂P = c₀ := by
      rw [integral_congr_ae hc₀, integral_const, probReal_univ, one_smul]
    linarith
  filter_upwards [hconst, hc₀] with a ha hca
  obtain ⟨κ, hκ⟩ := ha
  have e2 : c a = κ := integral_unitCell_of_ae_eq_const_sp hκ
  have : κ = 0 := by rw [← e2, hca, hc₀0]
  rw [this] at hκ
  filter_upwards [hκ] with x hx
  exact sub_eq_zero.mp hx

end QSH
