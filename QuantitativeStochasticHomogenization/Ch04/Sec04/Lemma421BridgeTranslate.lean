import QuantitativeStochasticHomogenization.Ch04.Sec04.PilotLocalization
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationTranslation
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationPerturbation
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedCoordinate
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Energy
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Translate
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma

/-!
# Lemma 4.22: the passage from the origin to every centre

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.22 (AKM 10496-10500). The book proves Lemma 4.21 and Lemma 4.22 at the origin; the
statement used afterwards is at every centre `z` (the frozen form of qa-270).

Filled gap: the passage from the origin to the centre `z` is by the translation `T_z a = a(z + ·)`
of the coefficient field, with a real (not lattice) vector `z`:
* `HarmonicA1.shift`, `J1Heat_translate`: `J₁(Φ_{z,r}, p, q)` of `T_c a` is that of `a` at the
  centre `c + z` (the class `A₁` is mapped onto itself by `u ↦ u(c + ·)`);
* `flucLaw_map_translate`: the push-forward of a law of `FlucLaw s α C` by `T_c` is again in
  `FlucLaw s α C` (the lattice stationarity commutes with `T_c`, the unit range of dependence is
  translation invariant, and the bounded version of `J₁` is moved with the law);
* `OsBound.comp_of_map`: an `O_s` bound for the push-forward law is an `O_s` bound for the
  composition.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The class `A₁` and `J₁` under translation -/

/-- The weak gradient on `ℝ^d` of `f(c + ·)` is `g(c + ·)`. -/
theorem hasWeakGradient_univ_shift {f : Vec d → ℝ} {g : Vec d → Vec d}
    (h : HasWeakGradient Set.univ f g) (c : Vec d) :
    HasWeakGradient Set.univ (fun y => f (c + y)) (fun y => g (c + y)) := fun i => by
  obtain ⟨h1, h2, h3⟩ := h i
  refine ⟨locallyIntegrableOn_univ.2 (locallyIntegrable_translate c
      (locallyIntegrableOn_univ.1 h1)),
    locallyIntegrableOn_univ.2 (locallyIntegrable_translate c (f := fun x => g x i)
      (locallyIntegrableOn_univ.1 h2)), fun φ hφ => ?_⟩
  have hψ : IsSpatialTest Set.univ fun y => φ (y + -c) :=
    ⟨hφ.1.comp (contDiff_id.add contDiff_const),
      hφ.2.1.comp_homeomorph (Homeomorph.addRight (-c)), Set.subset_univ _⟩
  have h := h3 _ hψ
  simp only [Measure.restrict_univ] at h ⊢
  have e1 := integral_add_left_eq_self
    (fun y => f y * coordinateDerivative i (fun y => φ (y + -c)) y) c (μ := volume)
  have e2 := integral_add_left_eq_self (fun y => g y i * φ (y + -c)) c (μ := volume)
  simp only [coordinateDerivative_shift, add_neg_cancel_comm] at e1 e2
  rw [e1, e2]
  simp only [coordinateDerivative_shift] at h
  exact h

/-- The equation `∇·(a∇u) = 0` on `ℝ^d` is moved by the translation. -/
theorem hasWeakDivergence_univ_shift {a : CoefficientField d Λ} {g : Vec d → Vec d}
    (h : HasWeakDivergence Set.univ (fun x => (a x).mulVec (g x)) (fun _ => 0)) (c : Vec d) :
    HasWeakDivergence Set.univ (fun y => (translate c a y).mulVec (g (c + y))) (fun _ => 0) := by
  obtain ⟨h1, -, h3⟩ := h
  refine ⟨fun k => locallyIntegrableOn_univ.2 (locallyIntegrable_translate c
      (f := fun x => ((a x).mulVec (g x)) k) (locallyIntegrableOn_univ.1 (h1 k))),
    locallyIntegrableOn_const 0, fun φ hφ => ?_⟩
  have hψ : IsSpatialTest Set.univ fun y => φ (y + -c) :=
    ⟨hφ.1.comp (contDiff_id.add contDiff_const),
      hφ.2.1.comp_homeomorph (Homeomorph.addRight (-c)), Set.subset_univ _⟩
  have h := h3 _ hψ
  simp only [Measure.restrict_univ, zero_mul, integral_zero, neg_zero] at h ⊢
  have e1 := integral_add_left_eq_self
    (fun y => dot ((a y).mulVec (g y)) (gradient (fun y => φ (y + -c)) y)) c (μ := volume)
  simp only [gradient_shift, add_neg_cancel_comm] at e1
  have hb : ∀ y, translate c a y = a (c + y) := fun y => rfl
  simp only [hb]
  rw [e1]
  simp only [gradient_shift] at h
  exact h

/-- **The translate of an element of `A₁`**: `u(c + ·) ∈ A₁(T_c a)` for `u ∈ A₁(a)`. -/
def HarmonicA1.shift {a : CoefficientField d Λ} (w : HarmonicA1 a) (c : Vec d) :
    HarmonicA1 (translate c a) where
  potential := fun y => w.potential (c + y)
  grad := fun y => w.grad (c + y)
  weak_gradient := hasWeakGradient_univ_shift w.weak_gradient c
  local_energy := fun R hR => by
    have hR' : 0 < euclideanNorm c + |R| + 1 := by
      have := zero_le_euclideanNorm c; have := abs_nonneg R; linarith
    obtain ⟨h1, h2⟩ := w.local_energy _ hR'
    have hsub := Measure.restrict_mono (ball_subset_originBall' c R)
      (le_refl (volume : Measure (Vec d)))
    have hc : c + 0 = c := add_zero c
    exact ⟨MemLp.ball_add hc (h1.mono_measure hsub), MemLp.ball_add hc (h2.mono_measure hsub)⟩
  harmonic := hasWeakDivergence_univ_shift w.harmonic c
  growth := by
    have hu := comp_add_mem_solutionGrowthSpace w.potential_mem_solutionGrowthSpace c
    refine hu.2.congr' (Eventually.of_forall fun R => ?_)
    simp only [scalarRms, sq_abs, zpow_neg, zpow_ofNat]

@[simp] theorem HarmonicA1.shift_grad {a : CoefficientField d Λ} (w : HarmonicA1 a) (c y : Vec d) :
    (w.shift c).grad y = w.grad (c + y) := rfl

theorem a1Energy_shift (a : CoefficientField d Λ) (w : HarmonicA1 a) (c z : Vec d) (r : ℝ)
    (p q : Vec d) : a1Energy (translate c a) z r p q (w.shift c) = a1Energy a (c + z) r p q w := by
  unfold a1Energy
  rw [← integral_add_left_eq_self (μ := volume) (fun y => heatKernel (c + z) r y *
    (-(1 / 2 : ℝ) * dot (w.grad y) ((a y).mulVec (w.grad y)) -
      dot p ((a y).mulVec (w.grad y)) + dot q (w.grad y))) c]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [HarmonicA1.shift_grad, heatKernel_add_add]
  rfl

theorem range_a1Energy_subset_translate (a : CoefficientField d Λ) (c z : Vec d) (r : ℝ)
    (p q : Vec d) :
    Set.range (a1Energy a (c + z) r p q) ⊆ Set.range (a1Energy (translate c a) z r p q) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨w.shift c, a1Energy_shift a w c z r p q⟩

/-- **Translation covariance of `J₁`**: `J₁(Φ_{z,r}, p, q)` of `T_c a` is `J₁(Φ_{c+z,r}, p, q)`
of `a`. -/
theorem J1Heat_translate (a : CoefficientField d Λ) (c z : Vec d) (r : ℝ) (p q : Vec d) :
    J1Heat (translate c a) z r p q = J1Heat a (c + z) r p q := by
  rw [J1Heat_eq_sSup_range, J1Heat_eq_sSup_range]
  congr 1
  refine (Set.Subset.antisymm ?_ (range_a1Energy_subset_translate a c z r p q))
  have h := range_a1Energy_subset_translate (translate c a) (-c) (c + z) r p q
  rwa [neg_add_cancel_left, translate_neg_translate] at h

/-! ## `O_s` bounds under a push-forward -/

theorem osBound_map_iff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {T : Ω → Ω'} (hT : Measurable T) {X : Ω' → ℝ} (hX : Measurable X)
    {s θ : ℝ} : OsBound (P.map T) X s θ ↔ OsBound P (X ∘ T) s θ := by
  have hF : Measurable fun ω' => ENNReal.ofReal (Real.exp ((θ⁻¹ * max (X ω') 0) ^ s)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (hX.max measurable_const)).pow_const s))
  unfold OsBound
  rw [lintegral_map hF hT]
  exact ⟨fun ⟨_, hs, hθ, h⟩ => ⟨hX.comp hT, hs, hθ, h⟩,
    fun ⟨_, hs, hθ, h⟩ => ⟨hX, hs, hθ, h⟩⟩

/-- An `O_s` bound for the push-forward law is an `O_s` bound for the composition. -/
theorem OsBound.comp_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {T : Ω → Ω'} (hT : Measurable T) {X : Ω' → ℝ} {s θ : ℝ}
    (h : OsBound (P.map T) X s θ) : OsBound P (X ∘ T) s θ :=
  (osBound_map_iff hT h.1).1 h

/-! ## The laws under a real translation -/

theorem translate_translate_bridge (c y : Vec d) (a : CoefficientField d Λ) :
    translate y (translate c a) = translate (c + y) a := by
  rcases a with ⟨f, h1, h2, h3⟩
  simp only [translate, add_assoc]

/-- The translation `T_c` as a measurable equivalence (inverse `T_{−c}`). -/
def translateEquiv (c : Vec d) : CoefficientField d Λ ≃ᵐ CoefficientField d Λ where
  toFun := translate c
  invFun := translate (-c)
  left_inv a := translate_neg_translate c a
  right_inv a := by simpa only [neg_neg] using translate_neg_translate (-c) a
  measurable_toFun := measurable_translateCoefficient c
  measurable_invFun := measurable_translateCoefficient (-c)

theorem measurableEmbedding_translate (c : Vec d) :
    MeasurableEmbedding (translate (d := d) (Λ := Λ) c) :=
  (translateEquiv c).measurableEmbedding

theorem tsupport_translateTest_subset_bridge {U : Set (Vec d)} {u : SmoothCompactTest d}
    (hu : tsupport u.toFun ⊆ U) (y : Vec d) :
    tsupport (translateTest y u).toFun ⊆ (fun x => y + x) '' U := by
  have h := tsupport_comp_eq_preimage u.toFun (Homeomorph.addLeft (-y))
  change tsupport (u.toFun ∘ (Homeomorph.addLeft (-y))) ⊆ _
  rw [h]
  intro x hx
  exact ⟨-y + x, hu hx, by simp⟩

/-- `T_c⁻¹ F(U) ⊆ F(c + U)`. -/
theorem comap_translate_localSigma_le (c : Vec d) (U : Set (Vec d)) :
    (localSigma (Λ := Λ) U).comap (translate c) ≤ localSigma ((fun x => c + x) '' U) := by
  unfold localSigma
  simp only [MeasurableSpace.comap_iSup]
  refine iSup_le fun u => iSup_le fun i => iSup_le fun j => ?_
  rw [MeasurableSpace.comap_comp]
  have hcomp : (fun A : CoefficientField d Λ => testIntegral A u.1 i j) ∘ translate c =
      fun A => testIntegral A (translateTest c u.1) i j :=
    funext fun A => testIntegral_translate c A u.1 i j
  rw [hcomp]
  exact le_iSup_of_le ⟨translateTest c u.1, tsupport_translateTest_subset_bridge u.2 c⟩
    (le_iSup_of_le i (le_iSup_of_le j le_rfl))

private theorem localSigma_le_bridge (U : Set (Vec d)) :
    localSigma (Λ := Λ) U ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) := by
  unfold localSigma
  refine iSup_le fun u => ?_
  exact le_iSup_of_le u.1 le_rfl

/-- **The assumptions on the law are invariant under a real translation.** -/
theorem lawHypotheses_map_translate {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (c : Vec d) : LawHypotheses (P.map (translate c)) := by
  have hT := measurable_translateCoefficient (d := d) (K := Λ) c
  have : IsProbabilityMeasure P := hP.1
  refine ⟨inferInstance, fun k => ?_, fun U W hU hW hUW => ?_⟩
  · rw [Measure.map_map (measurable_translateCoefficient _) hT]
    have e : translate (latticeShift k) ∘ translate c =
        translate c ∘ translate (Λ := Λ) (latticeShift k) := funext fun a => by
      simp only [Function.comp, translate_translate_bridge, add_comm]
    rw [e, ← Measure.map_map hT (measurable_translateCoefficient _), hP.2.1 k]
  · obtain ⟨t, ht, hdist⟩ := hUW
    have himg : ∀ V : Set (Vec d), MeasurableSet V → MeasurableSet ((fun x => c + x) '' V) :=
      fun V hV => (measurableEmbedding_addLeft c).measurableSet_image.2 hV
    have hind := hP.2.2 _ _ (himg U hU) (himg W hW) ⟨t, ht, by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [add_sub_add_left_eq_sub]
      exact hdist x hx y hy⟩
    rw [ProbabilityTheory.Indep_iff] at hind ⊢
    intro t1 t2 ht1 ht2
    have hm1 : MeasurableSet t1 := localSigma_le_bridge U t1 ht1
    have hm2 : MeasurableSet t2 := localSigma_le_bridge W t2 ht2
    rw [Measure.map_apply hT hm1, Measure.map_apply hT hm2, Measure.map_apply hT (hm1.inter hm2),
      Set.preimage_inter]
    exact hind _ _ (comap_translate_localSigma_le c U _ ⟨t1, ht1, rfl⟩)
      (comap_translate_localSigma_le c W _ ⟨t2, ht2, rfl⟩)

/-- **`Fluc(s, α)` is invariant under a real translation**: the push-forward of a law of
`FlucLaw s α C` by `T_c` is in `FlucLaw s α C`, with the version `J(T_{−c} a, c + z, r, p, q)` of
`J₁`. -/
theorem flucLaw_map_translate {s α C : ℝ} {P : Measure (CoefficientField d Λ)}
    (hP : FlucLaw s α C P) (c : Vec d) : FlucLaw s α C (P.map (translate c)) := by
  obtain ⟨hL, J, hJ, hF⟩ := hP
  have hT := measurable_translateCoefficient (d := d) (K := Λ) c
  have hTm := measurable_translateCoefficient (d := d) (K := Λ) (-c)
  have : IsProbabilityMeasure P := hL.1
  refine ⟨lawHypotheses_map_translate hL c, fun a z r p q => J (translate (-c) a) (c + z) r p q,
    ⟨?_, fun a z r p q hp hq => hJ.2.1 _ _ r p q hp hq, ?_⟩, fun z r hr p q hp hq => ?_⟩
  · exact hJ.1.comp ((hTm.comp measurable_fst).prodMk
      ((measurable_const.add (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  · rw [(measurableEmbedding_translate c).ae_map_iff]
    filter_upwards [hJ.2.2] with a ha
    intro z r p q
    rw [translate_neg_translate, ha, J1Heat_translate]
  · obtain ⟨hi, hos⟩ := hF (c + z) r hr p q hp hq
    have hmeas : Measurable fun a => J a (c + z) r p q :=
      (hJ.measurable_slice r p q).comp (measurable_id.prodMk measurable_const)
    have hmeas' : Measurable fun a => J (translate (-c) a) (c + z) r p q := hmeas.comp hTm
    have hcomp : (fun a => J (translate (-c) a) (c + z) r p q) ∘ translate c =
        fun a => J a (c + z) r p q := funext fun a => by
      simp only [Function.comp, translate_neg_translate]
    have hint : ∫ a, J (translate (-c) a) (c + z) r p q ∂(P.map (translate c)) =
        ∫ a, J a (c + z) r p q ∂P := by
      rw [integral_map hT.aemeasurable hmeas'.aestronglyMeasurable]
      simp only [translate_neg_translate]
    refine ⟨(integrable_map_measure hmeas'.aestronglyMeasurable hT.aemeasurable).2
      (by rw [hcomp]; exact hi), ?_⟩
    rw [hint, osBound_map_iff (X := fun a => |J (translate (-c) a) (c + z) r p q -
      ∫ a', J a' (c + z) r p q ∂P|) hT
      (continuous_abs.measurable.comp (hmeas'.sub measurable_const))]
    convert hos using 2 with a
    simp only [Function.comp, translate_neg_translate]

end QSH
