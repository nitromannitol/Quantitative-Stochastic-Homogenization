import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Limit

/-!
# Proposition 5.21: translation of tests and of white-noise samples

Armstrong–Kuusi–Mourrat, Section 5.2. The book's remark on translation invariance (the law of `W`
is invariant under translations, and `P_ā` commutes with them) carries the bounds proved near the
origin to every center. This file has the tools on smooth tests:

* `translateNoiseTest p f = f(· + p)` and the continuous linear map `translateNoiseCLM p`;
* `shiftSample p w`, the sample `g ↦ w(g(· − p))`: a vector white noise of covariance `Q` is
  carried to one (`isVectorWhiteNoiseLaw_map_shiftSample`), since `∫ f · Q f` is translation
  invariant;
* `smoothSobolevOneNorm_translateNoiseTest`: the `W^{α,1}` norm is translation invariant.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## Translation of tests -/

/-- The test `f(· + p)`. -/
def translateNoiseTest (p : Vec d) (f : NoiseTest d) : NoiseTest d where
  toFun := fun x => f (x + p)
  contDiff' := f.contDiff.comp (contDiff_id.add contDiff_const)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight p)
  tsupport_subset' := by simp

theorem translateNoiseTest_apply (p : Vec d) (f : NoiseTest d) (x : Vec d) :
    translateNoiseTest p f x = f (x + p) := rfl

/-- **Translation of tests, a continuous linear map.** On `𝓓_K`, `K ⊆ B̄_R`, it factors through
`𝓓_{B̄_{R + ‖p‖}}`, with the same seminorms. -/
def translateNoiseCLM (p : Vec d) : NoiseTest d →L[ℝ] NoiseTest d :=
  TestFunction.mkCLM ℝ (translateNoiseTest p) (fun _ _ => TestFunction.ext fun _ => rfl)
    (fun _ _ => TestFunction.ext fun _ => rfl)
    fun K hK => by
      obtain ⟨R, hR⟩ :=
        (Metric.isBounded_iff_subset_closedBall (0 : Vec d)).1 K.isCompact.isBounded
      let L : 𝓓_{K}(Vec d, ℝ) →L[ℝ] 𝓓_{closedBallCompacts (R + ‖p‖)}(Vec d, ℝ) :=
        ContDiffMapSupportedIn.mkCLM ℝ (fun f x => f (x + p))
          (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun f => f.contDiff.comp (contDiff_id.add contDiff_const))
          (fun f x hx => by
            refine ContDiffMapSupportedIn.zero_on_compl f fun hxK => hx ?_
            have h1 := hR hxK
            rw [Metric.mem_closedBall, dist_zero_right] at h1
            change x ∈ Metric.closedBall 0 (R + ‖p‖)
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖x‖ = ‖(x + p) - p‖ := by rw [add_sub_cancel_right]
              _ ≤ ‖x + p‖ + ‖p‖ := norm_sub_le _ _
              _ ≤ R + ‖p‖ := by linarith)
          fun l _ => by
            refine ⟨Finset.range (l + 1), 1, zero_le_one, fun f x _ => ?_⟩
            rw [iteratedFDeriv_comp_add_right, one_mul]
            exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
              (Seminorm.le_finset_sup_apply (Finset.mem_range.2 (by omega)))
      have e : translateNoiseTest p ∘ TestFunction.ofSupportedIn hK =
          TestFunction.ofSupportedInCLM ℝ (K := closedBallCompacts (R + ‖p‖))
            (by simp) ∘ L :=
        funext fun f => TestFunction.ext fun x => rfl
      rw [e]
      exact (TestFunction.ofSupportedInCLM ℝ _).continuous.comp L.continuous

theorem translateNoiseCLM_apply (p : Vec d) (f : NoiseTest d) :
    translateNoiseCLM p f = translateNoiseTest p f := rfl

theorem translateNoiseTest_translateNoiseTest (p q : Vec d) (f : NoiseTest d) :
    translateNoiseTest p (translateNoiseTest q f) = translateNoiseTest (p + q) f :=
  TestFunction.ext fun x => by simp only [translateNoiseTest_apply, add_assoc]

theorem translateNoiseTest_zero (f : NoiseTest d) : translateNoiseTest 0 f = f :=
  TestFunction.ext fun x => by simp only [translateNoiseTest_apply, add_zero]

/-- The support of `f(· − p)` is that of `f` moved by `p`. -/
theorem tsupport_translateNoiseTest_neg_subset {f : NoiseTest d} {p : Vec d} {S : Set (Vec d)}
    (hf : tsupport (f : Vec d → ℝ) ⊆ S) :
    tsupport (translateNoiseTest (-p) f : Vec d → ℝ) ⊆ {x | x - p ∈ S} := by
  have e : (translateNoiseTest (-p) f : Vec d → ℝ) = (f : Vec d → ℝ) ∘ (Homeomorph.addRight (-p)) :=
    rfl
  rw [e, tsupport_comp_eq_preimage]
  intro x hx
  have := hf hx
  simpa [sub_eq_add_neg] using this

/-! ## The `W^{α,1}` norm is translation invariant -/

theorem foldr_coordinateDerivative_comp_add_right (q : Vec d) (l : List (Fin d))
    (g : Vec d → ℝ) :
    l.foldr coordinateDerivative (fun x => g (x + q)) =
      fun x => l.foldr coordinateDerivative g (x + q) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [List.foldr_cons]
    rw [ih, coordinateDerivative, coordinateDerivative, fderiv_comp_add_right]

theorem multiIndexDerivative_translateNoiseTest {m : ℕ} (w : Fin d → Fin (m + 1)) (q : Vec d)
    (f : NoiseTest d) :
    multiIndexDerivative w (translateNoiseTest q f : Vec d → ℝ) =
      fun x => multiIndexDerivative w (f : Vec d → ℝ) (x + q) :=
  foldr_coordinateDerivative_comp_add_right q _ _

theorem fractionalSeminorm_comp_add_right (β s : ℝ) (q : Vec d) (v : Vec d → ℝ) :
    fractionalSeminorm β s (fun x => v (x + q)) = fractionalSeminorm β s v := by
  unfold fractionalSeminorm
  congr 2
  set G : Vec d → Vec d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (|v x - v y| ^ s / euclideanNorm (x - y) ^ ((d : ℝ) + β * s)) with hG
  have h2 : ∫⁻ x, ∫⁻ y, G (x + q) (y + q) = ∫⁻ x, ∫⁻ y, G x y := by
    rw [← lintegral_add_right_eq_self (μ := volume) (fun x => ∫⁻ y, G x y) q]
    refine lintegral_congr fun x => ?_
    exact lintegral_add_right_eq_self (μ := volume) (fun y => G (x + q) y) q
  refine Eq.trans ?_ h2
  simp only [hG, add_sub_add_right_eq_sub]

/-- **The `W^{α,1}` norm is translation invariant.** -/
theorem smoothSobolevOneNorm_translateNoiseTest (α : ℝ≥0) (q : Vec d) (f : NoiseTest d) :
    smoothSobolevOneNorm α (translateNoiseTest q f) = smoothSobolevOneNorm α f := by
  unfold smoothSobolevOneNorm
  simp only [multiIndexDerivative_translateNoiseTest, fractionalSeminorm_comp_add_right]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · have hm : AEStronglyMeasurable (multiIndexDerivative w (f : Vec d → ℝ)) volume := by
      rw [multiIndexDerivative_eq_foldrLineDeriv]
      exact (foldrLineDeriv (multiIndexList w) f).continuous.aestronglyMeasurable
    exact eLpNorm_comp_measurePreserving (g := multiIndexDerivative w (f : Vec d → ℝ))
      (f := fun x => x + q) hm (measurePreserving_add_right volume q)
  · rfl

/-! ## Translation of samples -/

/-- The sample `g ↦ w(g(· − p))`: the white noise seen from the center `p`. -/
def shiftSample (p : Vec d) (w : VecNoiseSample d) : VecNoiseSample d :=
  fun i => (w i).comp (translateNoiseCLM (-p))

theorem shiftSample_apply (p : Vec d) (w : VecNoiseSample d) (i : Fin d) (g : NoiseTest d) :
    shiftSample p w i g = w i (translateNoiseTest (-p) g) := rfl

theorem vecPairing_shiftSample (p : Vec d) (w : VecNoiseSample d) (f : Fin d → NoiseTest d) :
    vecPairing (shiftSample p w) f = vecPairing w fun i => translateNoiseTest (-p) (f i) := rfl

theorem measurable_shiftSample (p : Vec d) : Measurable (shiftSample (d := d) p) :=
  measurable_pi_iff.2 fun i => measurable_noiseSample_of_eval
    (Y := fun w : VecNoiseSample d => shiftSample p w i) fun g =>
      (measurable_noiseSample_eval (translateNoiseTest (-p) g)).comp (measurable_pi_apply i)

theorem vecTestVariance_translateNoiseTest (Q : Mat d) (q : Vec d) (f : Fin d → NoiseTest d) :
    vecTestVariance Q (fun i => translateNoiseTest q (f i)) = vecTestVariance Q f := by
  unfold vecTestVariance
  simp only [translateNoiseTest_apply]
  exact integral_add_right_eq_self (μ := volume)
    (fun y => ∑ i, ∑ k, f i y * Q i k * f k y) q

/-- **The law of white noise is translation invariant** (on smooth tests). -/
theorem isVectorWhiteNoiseLaw_map_shiftSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Mat d} {W : Ω → VecNoiseSample d} (hW : Measurable W)
    (hlaw : IsVectorWhiteNoiseLaw Q (P.map W)) (p : Vec d) :
    IsVectorWhiteNoiseLaw Q (P.map fun ω => shiftSample p (W ω)) := by
  have e : (P.map fun ω => shiftSample p (W ω)) = (P.map W).map (shiftSample p) :=
    (Measure.map_map (measurable_shiftSample p) hW).symm
  rw [e]
  have hP := hlaw.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_shiftSample p).aemeasurable).2 hP,
    fun f r => ?_⟩
  have hm : Measurable fun w : VecNoiseSample d => vecPairing w f := measurable_vecPairing f
  rw [integral_map (φ := shiftSample p) (measurable_shiftSample p).aemeasurable
    (f := fun w : VecNoiseSample d => Complex.exp (Complex.I * (r : ℂ) * (vecPairing w f : ℂ)))
    (Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp hm))).aestronglyMeasurable]
  simp only [vecPairing_shiftSample]
  rw [hlaw.2, vecTestVariance_translateNoiseTest]

end QSH.WhiteNoise
