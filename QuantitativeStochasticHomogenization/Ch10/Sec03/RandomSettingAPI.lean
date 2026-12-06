import QuantitativeStochasticHomogenization.Ch10.Sec03.Setting
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma

/-!
# Section 10.3: the API of the random setting

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3: elementary facts about the random setting on the set `Ω` of (10.2)
(`GeneralCoefficientField`) fixed in `Ch10.Sec03.Setting`.

* the test integrals are `F`-measurable, and `F(U)`-measurable when the test is supported in `U`;
* `F(U)` is contained in `F` and increases with `U`;
* the translations `T_y` are `F`-measurable, send `F(U)` into `F(y + U)` and compose additively;
* the assumptions (0.10)-(0.11) on the law give a unit range of dependence for the family `F(·)`.
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace GeneralCoefficientField

variable {d : ℕ} {Λ : ℝ}

/-- Two fields of `Ω` with the same pointwise values are equal. -/
theorem ext_field {a b : GeneralCoefficientField d Λ} (h : a.field = b.field) : a = b := by
  cases a
  cases b
  cases h
  rfl

@[simp]
theorem translate_field (y : Vec d) (a : GeneralCoefficientField d Λ) (x : Vec d) :
    (a.translate y).field x = a.field (y + x) :=
  rfl

/-- The translation by `0` is the identity. -/
@[simp]
theorem translate_zero (a : GeneralCoefficientField d Λ) : a.translate 0 = a :=
  ext_field (funext fun x => by simp)

/-- The translations compose additively: `T_y (T_z a) = T_{z + y} a`. -/
theorem translate_translate (y z : Vec d) (a : GeneralCoefficientField d Λ) :
    (a.translate z).translate y = a.translate (z + y) :=
  ext_field (funext fun x => by simp [add_assoc])

/-- The test integral of the translated field is the test integral of the original field against
the translated test (the change of variables `x ↦ y + x`). -/
theorem testIntegral_translate (y : Vec d) (a : GeneralCoefficientField d Λ)
    (u : SmoothCompactTest d) (i j : Fin d) :
    (a.translate y).testIntegral u i j = a.testIntegral (translateTest y u) i j := by
  let e := translateDomain y
  have hmp : MeasurePreserving e volume volume := by
    simpa [e, translateDomain] using measurePreserving_add_left (volume : Measure (Vec d)) y
  have h := hmp.integral_comp e.measurableEmbedding
    (fun x => u (e.symm x) * a.field x i j)
  simpa [testIntegral, translate, translateTest, e, translateDomain, add_assoc] using h

end GeneralCoefficientField

variable {d : ℕ} {Λ : ℝ}

/-- A map into `Ω` is measurable for the local σ-algebra `F(U)` on `Ω` as soon as every test
integral against a test supported in `U` is measurable along it. -/
theorem measurable_generalLocalSigma_of_testIntegral {α : Type*} {m : MeasurableSpace α}
    {U : Set (Vec d)} {f : α → GeneralCoefficientField d Λ}
    (h : ∀ u : SmoothCompactTest d, tsupport u.toFun ⊆ U → ∀ i j : Fin d,
      Measurable fun x => (f x).testIntegral u i j) :
    @Measurable α (GeneralCoefficientField d Λ) m (generalLocalSigma U) f := by
  rw [measurable_iff_comap_le]
  unfold generalLocalSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun u => iSup_le fun i => iSup_le fun j => ?_
  exact Measurable.comap_le (h u.1 u.2 i j)

/-- A map into `Ω` is measurable for the σ-algebra `F` as soon as every test integral is
measurable along it. -/
theorem measurable_of_testIntegral {α : Type*} [MeasurableSpace α]
    {f : α → GeneralCoefficientField d Λ}
    (h : ∀ (u : SmoothCompactTest d) (i j : Fin d), Measurable fun x => (f x).testIntegral u i j) :
    Measurable f := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap f (⨆ u : SmoothCompactTest d, ⨆ i : Fin d, ⨆ j : Fin d,
    MeasurableSpace.comap (fun a : GeneralCoefficientField d Λ => a.testIntegral u i j)
      inferInstance) ≤ _
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_le fun u => iSup_le fun i => iSup_le fun j => Measurable.comap_le (h u i j)

/-- Every test integral `a ↦ ∫ u a_{ij}` is `F`-measurable. -/
theorem measurable_testIntegral_general (u : SmoothCompactTest d) (i j : Fin d) :
    Measurable fun a : GeneralCoefficientField d Λ => a.testIntegral u i j := by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le u (le_iSup_of_le i (le_iSup_of_le j le_rfl))

/-- A test integral against a test supported in `U` is `F(U)`-measurable. -/
theorem measurable_testIntegral_generalLocalSigma {U : Set (Vec d)} (u : SmoothCompactTest d)
    (hu : tsupport u.toFun ⊆ U) (i j : Fin d) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma U) _
      fun a => a.testIntegral u i j := by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le ⟨u, hu⟩ (le_iSup_of_le i (le_iSup_of_le j le_rfl))

/-- The local σ-algebra `F(U)` is contained in `F`. -/
theorem generalLocalSigma_le (U : Set (Vec d)) :
    generalLocalSigma (Λ := Λ) U ≤ instMeasurableSpaceGeneralCoefficientField := by
  unfold generalLocalSigma
  exact iSup_le fun u => iSup_le fun i => iSup_le fun j =>
    le_iSup_of_le u.1 (le_iSup_of_le i (le_iSup_of_le j le_rfl))

/-- The local σ-algebras `F(U)` increase with `U`. -/
theorem monotone_generalLocalSigma : Monotone (generalLocalSigma (d := d) (Λ := Λ)) := by
  intro U W hUW
  unfold generalLocalSigma
  exact iSup_le fun u => iSup_le fun i => iSup_le fun j =>
    le_iSup_of_le (⟨u.1, u.2.trans hUW⟩ : {u : SmoothCompactTest d // tsupport u.toFun ⊆ W})
      (le_iSup_of_le i (le_iSup_of_le j le_rfl))

/-- The support of the translated test `x ↦ u (-y + x)` is the translate of the support. -/
theorem tsupport_translateTest_subset {U : Set (Vec d)} {u : SmoothCompactTest d}
    (hu : tsupport u.toFun ⊆ U) (y : Vec d) :
    tsupport (translateTest y u).toFun ⊆ (fun x => y + x) '' U := by
  have h := tsupport_comp_eq_preimage u.toFun (Homeomorph.addLeft (-y))
  change tsupport (u.toFun ∘ (Homeomorph.addLeft (-y))) ⊆ _
  rw [h]
  intro x hx
  exact ⟨-y + x, hu hx, by simp⟩

/-- The translation `T_y` is measurable for the σ-algebra `F`. -/
theorem measurable_translate_general (y : Vec d) :
    Measurable (GeneralCoefficientField.translate (d := d) (Λ := Λ) y) :=
  measurable_of_testIntegral fun u i j => by
    have heq : (fun a : GeneralCoefficientField d Λ =>
        (GeneralCoefficientField.translate y a).testIntegral u i j) =
        fun a => a.testIntegral (translateTest y u) i j :=
      funext fun a => GeneralCoefficientField.testIntegral_translate y a u i j
    rw [heq]
    exact measurable_testIntegral_general _ i j

/-- The translation `T_y` sends `F(y + U)` measurably into `F(U)`: the pullback of an event local
to `U` under `T_y` is local to `y + U`. -/
theorem measurable_translate_generalLocalSigma (y : Vec d) (U : Set (Vec d)) :
    @Measurable (GeneralCoefficientField d Λ) (GeneralCoefficientField d Λ)
      (generalLocalSigma ((fun x => y + x) '' U)) (generalLocalSigma U)
      (GeneralCoefficientField.translate y) :=
  measurable_generalLocalSigma_of_testIntegral fun u hu i j => by
    have heq : (fun a : GeneralCoefficientField d Λ =>
        (GeneralCoefficientField.translate y a).testIntegral u i j) =
        fun a => a.testIntegral (translateTest y u) i j :=
      funext fun a => GeneralCoefficientField.testIntegral_translate y a u i j
    rw [heq]
    exact measurable_testIntegral_generalLocalSigma _ (tsupport_translateTest_subset hu y) i j

/-- Under the assumptions (0.10)-(0.11) on the law, the local σ-algebras have a unit range of
dependence. -/
theorem GeneralLawHypotheses.hasUnitRange {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) : HasUnitRange P (generalLocalSigma (d := d) (Λ := Λ)) :=
  fun U W hU hW hsep => hP.2.2 U W hU hW hsep

end QSH
