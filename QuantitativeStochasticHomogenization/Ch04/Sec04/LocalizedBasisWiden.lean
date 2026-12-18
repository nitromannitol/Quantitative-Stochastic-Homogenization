import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep6
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden

/-!
# Localized harmonic families under unchanged coefficient fields

Both the local harmonic optimization and the whole-space harmonic growth
class depend on the coefficient matrix alone. Changing the upper bound
therefore preserves the potential and gradient of every competitor, the
selected minimizers, the localized energy, and the two directed distances.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace QSH
variable {d : ℕ} {Λ Λ' : ℝ} {a : CoefficientField d Λ} {b : CoefficientField d Λ'}

/-- Transport a local harmonic function to another coefficient parameter with
the same pointwise field. -/
def LocalHarmonic.transport {z : Vec d} {T : ℝ} (h : ∀ x, a x = b x)
    (w : LocalHarmonic a z T) : LocalHarmonic b z T where
  potential := w.potential
  grad := w.grad
  square_integrable := w.square_integrable
  gradient_square_integrable := w.gradient_square_integrable
  weak_gradient := w.weak_gradient
  harmonic := by simpa only [h] using w.harmonic

/-- Transport a whole-space first-order harmonic function. -/
def HarmonicA1.transport (h : ∀ x, a x = b x) (w : HarmonicA1 a) : HarmonicA1 b where
  potential := w.potential
  grad := w.grad
  weak_gradient := w.weak_gradient
  local_energy := w.local_energy
  harmonic := by simpa only [h] using w.harmonic
  growth := w.growth

/-- The transport identifies the two classes of local harmonic functions. -/
def LocalHarmonic.equivOfFieldEq {z : Vec d} {T : ℝ} (h : ∀ x, a x = b x) :
    LocalHarmonic a z T ≃ LocalHarmonic b z T where
  toFun := LocalHarmonic.transport h
  invFun := LocalHarmonic.transport (fun x => (h x).symm)
  left_inv := by intro w; cases w; rfl
  right_inv := by intro w; cases w; rfl

/-- The transport identifies the two classes of global first-order harmonic functions. -/
def HarmonicA1.equivOfFieldEq (h : ∀ x, a x = b x) : HarmonicA1 a ≃ HarmonicA1 b where
  toFun := HarmonicA1.transport h
  invFun := HarmonicA1.transport (fun x => (h x).symm)
  left_inv := by intro w; cases w; rfl
  right_inv := by intro w; cases w; rfl

/-- The same competitors and objective values give the coordinate minimizer
on the transported coefficient field. -/
theorem LocalHarmonic.isCoordinateMinimizer_transport_iff {z : Vec d} {T S σ θ C : ℝ}
    (h : ∀ x, a x = b x) (i : Fin d) (w : LocalHarmonic a z T) :
    IsCoordinateMinimizer S σ θ C i (w.transport h) ↔ IsCoordinateMinimizer S σ θ C i w := by
  constructor
  · intro hw
    exact ⟨hw.1, fun v hv => hw.2 (v.transport h) hv⟩
  · intro hw
    exact ⟨hw.1, fun v hv => hw.2 (v.transport (fun x => (h x).symm)) hv⟩

/-- Least-norm minimizers are identified by the same transport. -/
theorem LocalHarmonic.isLeastNormCoordinateMinimizer_transport {z : Vec d} {T S σ θ C : ℝ}
    (h : ∀ x, a x = b x) (i : Fin d) (w : LocalHarmonic a z T)
    (hw : IsLeastNormCoordinateMinimizer S σ θ C i w) :
    IsLeastNormCoordinateMinimizer S σ θ C i (w.transport h) := by
  refine ⟨(LocalHarmonic.isCoordinateMinimizer_transport_iff h i w).2 hw.1, fun v hv => ?_⟩
  exact hw.2 (v.transport (fun x => (h x).symm)) ((LocalHarmonic.isCoordinateMinimizer_transport_iff (fun x => (h x).symm) i v).2 hv)

/-- The coordinate minimizers transport without changing their gradients. -/
def LocalizedBasis.transport {z : Vec d} {T S σ θ C : ℝ} (h : ∀ x, a x = b x)
    (W : LocalizedBasis a z T S σ θ C) : LocalizedBasis b z T S σ θ C where
  coordinate := fun i => (W.coordinate i).transport h
  selected := fun i => (W.coordinate i).isLeastNormCoordinateMinimizer_transport h i (W.selected i)

/-- Localized energy is invariant under unchanged coefficients. -/
theorem localizedJ1_transport {z : Vec d} {T S σ θ C : ℝ} (h : ∀ x, a x = b x)
    (W : LocalizedBasis a z T S σ θ C) (r : ℝ) (p q : Vec d) :
    localizedJ1 (W.transport h) r p q = localizedJ1 W r p q := by
  unfold localizedJ1
  have hg (c : Vec d) : localizedGradient (W.transport h) c = localizedGradient W c := rfl
  simp_rw [hg, ← h]

/-- Full-space heat energy is unchanged under field transport. -/
theorem J1Heat_transport (h : ∀ x, a x = b x) (z : Vec d) (r : ℝ) (p q : Vec d) :
    J1Heat b z r p q = J1Heat a z r p q := by
  unfold J1Heat J1
  apply congrArg sSup
  ext e
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v.transport (fun x => (h x).symm), ?_⟩
    simp only [HarmonicA1.transport, h]
  · rintro ⟨v, rfl⟩
    refine ⟨v.transport h, ?_⟩
    simp only [HarmonicA1.transport, h]

/-- The two directed distances in (4.91) are invariant under unchanged
coefficients. The global competitors are transported bijectively. -/
theorem localizationDistance491_transport {T S σ θ C : ℝ} (h : ∀ x, a x = b x)
    (W : LocalizedBasis a 0 T S σ θ C) (r : ℝ) :
    localizationDistance491 (W.transport h) r = localizationDistance491 W r := by
  have hg (c : Vec d) : localizedGradient (W.transport h) c = localizedGradient W c := rfl
  simp only [localizationDistance491, hg]
  congr 1
  · apply le_antisymm
    · refine iSup_le fun u => iSup_le fun hu => ?_
      let u' := u.transport (fun x => (h x).symm)
      have hu' : ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x * euclideanSq (u'.grad x)) ≤ 1 := hu
      exact le_iSup_of_le u' (le_iSup_of_le hu' le_rfl)
    · refine iSup_le fun u => iSup_le fun hu => ?_
      let u' := u.transport h
      have hu' : ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x * euclideanSq (u'.grad x)) ≤ 1 := hu
      exact le_iSup_of_le u' (le_iSup_of_le hu' le_rfl)
  · congr 1
    funext c
    congr 1
    funext hc
    apply le_antisymm
    · refine le_iInf fun u => ?_
      exact iInf_le _ (u.transport h)
    · refine le_iInf fun u => ?_
      exact iInf_le _ (u.transport (fun x => (h x).symm))

end QSH
