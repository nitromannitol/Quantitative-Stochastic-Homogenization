import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113
import QuantitativeStochasticHomogenization.Ch11.Sec04.TranslatedLemma1111

/-!
# Lemma 1.13 on the translates of the triadic cubes

Armstrong–Kuusi–Mourrat, Chapter 1, Lemma 1.13 on the sets `y + □ₘ`, deduced from the case
`y = 0` by translation invariance of the `L̲²` norm, of set averages and of the `Ĥ⁻¹` norm.

* `scalarRms_preimage_sub`: the normalized `L²` norm of a function on a translated set.
* `lemma_1_13_translate`: Lemma 1.13 with `□ₘ` replaced by `y + □ₘ`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The normalized `L²` norm on a translated set is the norm on the original set of the
translated function. -/
theorem scalarRms_preimage_sub (y : Vec d) (U : Set (Vec d)) (f : Vec d → ℝ) :
    scalarRms volume {x | x - y ∈ U} f = scalarRms volume U (fun x => f (x + y)) := by
  unfold scalarRms
  have := setAverage_preimage_sub y U (fun u => f (u + y) ^ 2)
  simp only [sub_add_cancel] at this
  rw [this]

/-- **Lemma 1.13 on the translates `y + □ₘ`**, by translation invariance. -/
theorem lemma_1_13_translate [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (y : Vec d) (u : Vec d → ℝ) (g : Vec d → Vec d),
      (H1 {x | x - y ∈ triadicCube d m} u g →
        ENNReal.ofReal (scalarRms volume {x | x - y ∈ triadicCube d m}
            (fun x => u x - ⨍ z in {x | x - y ∈ triadicCube d m}, u z)) ≤
          ENNReal.ofReal C * vectorHatNegativeSobolevNorm {x | x - y ∈ triadicCube d m} g) ∧
      (H01 {x | x - y ∈ triadicCube d m} u g →
        ENNReal.ofReal (scalarRms volume {x | x - y ∈ triadicCube d m} u) ≤
          ENNReal.ofReal C * vectorHatNegativeSobolevNorm {x | x - y ∈ triadicCube d m} g) := by
  obtain ⟨C, hC, h⟩ := lemma_1_13 (d := d)
  refine ⟨C, hC, fun m y u g => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · have hU : IsOpen (triadicCube d m) := isOpen_triadicCube m
    have h1 := (h m (fun x => u (x + y)) (fun x => g (x + y))).1
      (H1.comp_add_of_isOpen hU y hu)
    have hav : ⨍ z in {x | x - y ∈ triadicCube d m}, u z =
        ⨍ z in triadicCube d m, u (z + y) := by
      have := setAverage_preimage_sub y (triadicCube d m) (fun z => u (z + y))
      simpa only [sub_add_cancel] using this
    rw [scalarRms_preimage_sub, vectorHatNegativeSobolevNorm_preimage_sub hU, hav]
    exact h1
  · have hU : IsOpen (triadicCube d m) := isOpen_triadicCube m
    have h1 := (h m (fun x => u (x + y)) (fun x => g (x + y))).2
      (H01.comp_add_of_isOpen hU y hu)
    rw [scalarRms_preimage_sub, vectorHatNegativeSobolevNorm_preimage_sub hU]
    exact h1

end QSH
