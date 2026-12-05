import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1111
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyTranslation
import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24

/-!
# Lemma 11.11 on the lattice translates of the triadic cubes

Armstrong–Kuusi–Mourrat, Chapter 11, Section 11.4, Lemma 11.11 on the cubes `z + □ₘ`,
`z ∈ ℤᵈ`, deduced from the case `z = 0` by the stationarity of the law.

* `vectorHatNegativeSobolevNorm_preimage_sub`: the `Ĥ⁻¹` norm of a translated set and a translated
  field is the `Ĥ⁻¹` norm on the original set.
* `Lagrangian.IsMinimizer.translate`: a minimizer on `y + U` is a minimizer on `U` for the
  translated Lagrangian.
* `lemma_11_11_translate`: Lemma 11.11 with `□ₘ` replaced by `z + □ₘ`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

section Translation

variable {U : Set (Vec d)}

/-- Set averages are invariant under the translation `x ↦ x - y`. -/
theorem setAverage_preimage_sub (y : Vec d) (U : Set (Vec d)) (F : Vec d → ℝ) :
    ⨍ x in {x | x - y ∈ U}, F (x - y) = ⨍ u in U, F u := by
  rw [setAverage_eq, setAverage_eq, volumeReal_preimage_sub, setIntegral_preimage_sub]

private theorem h1Norm_preimage_sub (y : Vec d) (U : Set (Vec d)) (u : Vec d → ℝ)
    (g : Vec d → Vec d) :
    h1Norm {x | x - y ∈ U} (fun x => u (x - y)) (fun x => g (x - y)) = h1Norm U u g := by
  unfold h1Norm scalarRms vectorRms
  rw [show (volume {x | x - y ∈ U}).toReal = (volume U).toReal from volumeReal_preimage_sub y U,
    setAverage_preimage_sub y U (fun x => u x ^ 2),
    setAverage_preimage_sub y U (fun x => euclideanSq (g x))]

/-- Translation of `H¹`: the translate of a function of `H¹(U - y)` lies in `H¹(U)`. -/
theorem H1.comp_add_of_isOpen (hU : IsOpen U) (y : Vec d) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (h : H1 {x | x - y ∈ U} u g) :
    H1 U (fun x => u (x + y)) (fun x => g (x + y)) := by
  have := H1.comp_sub_of_isOpen (-y) (isOpen_preimage_sub y hU) h
  rw [preimage_sub_neg_preimage_sub] at this
  simpa only [sub_neg_eq_add] using this

private theorem hatNegativeSobolevNorm_preimage_sub_le (hU : IsOpen U) (y : Vec d)
    (f : Vec d → ℝ) :
    hatNegativeSobolevNorm {x | x - y ∈ U} f ≤
      hatNegativeSobolevNorm U (fun x => f (x + y)) := by
  refine iSup_le fun w => ?_
  have hw := H1.comp_add_of_isOpen hU y w.2.1
  have hn := h1Norm_preimage_sub y U (fun x => w.1.1 (x + y)) (fun x => w.1.2 (x + y))
  simp only [sub_add_cancel] at hn
  refine le_iSup_of_le ⟨(fun x => w.1.1 (x + y), fun x => w.1.2 (x + y)), hw, hn ▸ w.2.2⟩ ?_
  refine le_of_eq ?_
  have := setAverage_preimage_sub y U (fun u => f (u + y) * w.1.1 (u + y))
  simp only [sub_add_cancel] at this
  simp only [this]

private theorem hatNegativeSobolevNorm_le_preimage_sub (hU : IsOpen U) (y : Vec d)
    (f : Vec d → ℝ) :
    hatNegativeSobolevNorm U (fun x => f (x + y)) ≤
      hatNegativeSobolevNorm {x | x - y ∈ U} f := by
  refine iSup_le fun w => ?_
  have hw := H1.comp_sub_of_isOpen y hU w.2.1
  have hn := h1Norm_preimage_sub y U w.1.1 w.1.2
  refine le_iSup_of_le ⟨(fun x => w.1.1 (x - y), fun x => w.1.2 (x - y)), hw, hn ▸ w.2.2⟩ ?_
  refine le_of_eq ?_
  have := setAverage_preimage_sub y U (fun u => f (u + y) * w.1.1 u)
  simp only [sub_add_cancel] at this
  simp only [this]

/-- **Translation invariance of `Ĥ⁻¹`**: the norm on `y + U` of `f` is the norm on `U` of
`f(· + y)`, for an open set `U`. -/
theorem hatNegativeSobolevNorm_preimage_sub (hU : IsOpen U) (y : Vec d) (f : Vec d → ℝ) :
    hatNegativeSobolevNorm {x | x - y ∈ U} f = hatNegativeSobolevNorm U (fun x => f (x + y)) :=
  le_antisymm (hatNegativeSobolevNorm_preimage_sub_le hU y f)
    (hatNegativeSobolevNorm_le_preimage_sub hU y f)

/-- **Translation invariance of the vector `Ĥ⁻¹` norm**. -/
theorem vectorHatNegativeSobolevNorm_preimage_sub (hU : IsOpen U) (y : Vec d)
    (F : Vec d → Vec d) :
    vectorHatNegativeSobolevNorm {x | x - y ∈ U} F =
      vectorHatNegativeSobolevNorm U (fun x => F (x + y)) :=
  Finset.sum_congr rfl fun j _ => hatNegativeSobolevNorm_preimage_sub hU y fun x => F x j

private theorem H01.comp_sub_of_isOpen (hU : IsOpen U) (y : Vec d) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (h : H01 U u g) :
    H01 {x | x - y ∈ U} (fun x => u (x - y)) (fun x => g (x - y)) := by
  obtain ⟨hu, hg, hw, v, hv, hvu, hvg⟩ := h
  refine ⟨memLp_comp_sub_restrict y hu, memLp_comp_sub_restrict y hg,
    hw.comp_sub_of_isOpen y hU, fun n x => v n (x - y), fun n => (hv n).comp_sub y, ?_, ?_⟩
  · refine hvu.congr fun n => ?_
    exact (setIntegral_preimage_sub y U (fun x => (v n x - u x) ^ 2)).symm
  · refine hvg.congr fun n => ?_
    have := setIntegral_preimage_sub y U (fun x => euclideanSq (gradient (v n) x - g x))
    simp only [IsSpatialTest.gradient_comp_sub]
    exact this.symm

/-- Translation of `H¹₀`: the translate of a function of `H¹₀(U - y)` lies in `H¹₀(U)`. -/
theorem H01.comp_add_of_isOpen (hU : IsOpen U) (y : Vec d) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (h : H01 {x | x - y ∈ U} u g) :
    H01 U (fun x => u (x + y)) (fun x => g (x + y)) := by
  have := H01.comp_sub_of_isOpen (isOpen_preimage_sub y hU) (-y) h
  rw [preimage_sub_neg_preimage_sub] at this
  simpa only [sub_neg_eq_add] using this

/-- **Translation of minimizers**: a minimizer of `μ(y + U, p)` for `L` gives a minimizer of
`μ(U, p)` for `T_y L`, for an open set `U`. -/
theorem Lagrangian.IsMinimizer.translate {Λ K : ℝ} (hU : IsOpen U) {L : Lagrangian d Λ K}
    {y p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (h : L.IsMinimizer {x | x - y ∈ U} p v g) :
    (L.translate y).IsMinimizer U p (fun x => v (x + y) - dot p y) (fun x => g (x + y)) := by
  refine ⟨?_, ?_⟩
  · have h1 := H01.comp_add_of_isOpen hU y h.1
    have e : (fun x => v (x + y) - dot p y - dot p x) = fun x => v (x + y) - dot p (x + y) := by
      funext x
      rw [dot_add_right_eq]
      ring
    rw [e]
    exact h1
  · rw [Lagrangian.mu_translate, ← h.2]
    have := setAverage_preimage_sub y U (fun u => L.toFun (g (u + y)) (u + y))
    simp only [sub_add_cancel] at this
    exact this.symm

end Translation

namespace Lagrangian

variable {Λ K : ℝ}

private theorem translate_neg_translate (y : Vec d) (L : Lagrangian d Λ K) :
    (L.translate y).translate (-y) = L := by
  cases L
  simp [Lagrangian.translate]

private theorem translate_flux (y : Vec d) (L : Lagrangian d Λ K) (p x : Vec d) :
    (L.translate y).flux p x = L.flux p (x + y) := rfl

end Lagrangian

/-- **Lemma 11.11 on the lattice translates `z + □ₘ`, `z ∈ ℤᵈ`**, by stationarity. -/
theorem lemma_11_11_translate [NeZero d] {Λ : ℝ} :
    ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ m : ℕ, ∀ z : LatticeIndex d,
      ∀ (v : Lagrangian d Λ K → Vec d → Vec d → ℝ) (g : Lagrangian d Λ K → Vec d → Vec d → Vec d),
        (∀ L : Lagrangian d Λ K, ∀ p ∈ originBall d M,
          L.IsMinimizer {x | x - latticeShift z ∈ triadicCube d m} p (v L p) (g L p)) →
        (∀ L : Lagrangian d Λ K, ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) *
            (⨆ p : originBall d M,
              (vectorHatNegativeSobolevNorm {x | x - latticeShift z ∈ triadicCube d m}
                  (fun x => g L p x - p) +
                vectorHatNegativeSobolevNorm {x | x - latticeShift z ∈ triadicCube d m}
                  (fun x => L.flux (g L p x) x - effFlux P p))) ≠ ⊤) ∧
        OsBound P (fun L : Lagrangian d Λ K =>
          (ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) *
            (⨆ p : originBall d M,
              (vectorHatNegativeSobolevNorm {x | x - latticeShift z ∈ triadicCube d m}
                  (fun x => g L p x - p) +
                vectorHatNegativeSobolevNorm {x | x - latticeShift z ∈ triadicCube d m}
                  (fun x => L.flux (g L p x) x - effFlux P p)))).toReal -
            C * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * α * ((d : ℝ) - s)))) 1
          (C * (K + M) * (3 : ℝ) ^ (-((m : ℝ) * s))) := by
  obtain ⟨α, hα, h⟩ := lemma_11_11 (d := d) (Λ := Λ)
  refine ⟨α, hα, fun s hs hsd => ?_⟩
  obtain ⟨C, hC, h2⟩ := h s hs hsd
  refine ⟨C, hC, fun K hK P hP M hM m z v g hv => ?_⟩
  have hT : MeasurePreserving (Lagrangian.translate (latticeShift z) :
      Lagrangian d Λ K → Lagrangian d Λ K) P P :=
    ⟨Lagrangian.measurable_translate _, hP.2.1 z⟩
  have hU : IsOpen (triadicCube d m) := isOpen_triadicCube' m
  have hmin : ∀ L : Lagrangian d Λ K, ∀ p ∈ originBall d M,
      L.IsMinimizer (triadicCube d m) p
        ((fun L p x => v (L.translate (-latticeShift z)) p (x + latticeShift z) -
          dot p (latticeShift z)) L p)
        ((fun L p x => g (L.translate (-latticeShift z)) p (x + latticeShift z)) L p) := by
    intro L p hp
    have h1 := Lagrangian.IsMinimizer.translate hU (hv (L.translate (-latticeShift z)) p hp)
    have e : (L.translate (-latticeShift z)).translate (latticeShift z) = L := by
      simpa using Lagrangian.translate_neg_translate (-latticeShift z) L
    rw [e] at h1
    exact h1
  obtain ⟨hfin, hos⟩ := h2 K hK P hP M hM m _ _ hmin
  have key : ∀ L : Lagrangian d Λ K, ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) *
      (⨆ p : originBall d M,
        (vectorHatNegativeSobolevNorm {x | x - latticeShift z ∈ triadicCube d m}
            (fun x => g L p x - p) +
          vectorHatNegativeSobolevNorm {x | x - latticeShift z ∈ triadicCube d m}
            (fun x => L.flux (g L p x) x - effFlux P p))) =
      ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) *
        (⨆ p : originBall d M,
          (vectorHatNegativeSobolevNorm (triadicCube d m)
              (fun x => g ((L.translate (latticeShift z)).translate (-latticeShift z)) p
                (x + latticeShift z) - p) +
            vectorHatNegativeSobolevNorm (triadicCube d m)
              (fun x => (L.translate (latticeShift z)).flux
                (g ((L.translate (latticeShift z)).translate (-latticeShift z)) p
                  (x + latticeShift z)) x - effFlux P p))) := by
    intro L
    rw [Lagrangian.translate_neg_translate]
    simp only [vectorHatNegativeSobolevNorm_preimage_sub hU, Lagrangian.translate_flux]
  refine ⟨fun L => ?_, ?_⟩
  · rw [key L]
    exact hfin (L.translate (latticeShift z))
  · have h5 := hos.comp_measurePreserving hT
    convert h5 using 3
    rw [key]
