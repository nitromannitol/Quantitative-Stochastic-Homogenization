import QuantitativeStochasticHomogenization.Ch05.Sec02.GradientGFFCutoff

/-!
# Proposition 5.21: the localization `G_r(f) := ∇_r(χ f)`

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21 (AKM 13359-13362): "By the
translation invariance of the law of `∇_r`, we may localize the field `∇_r` in a neighborhood of the
origin by setting `G_r(f) := ∇_r(χ f)`", with `χ` the cutoff of the proof (`χ ≡ 1` on `B₁`,
`χ ≡ 0` outside `B₂`, `euclideanCutoff 1`).

* `cutoffTest f = χ f` for a scalar test, `cutoffVecTest f = χ f` for a vector test;
* `localizedField hr w f = G_r(f) = ∇_r(χ f)` (`cutoffGradientField`);
* `localizedField_eq_of_tsupport_subset`: `G_r(f) = ∇_r(f)` for tests supported in `B₁`, where
  `χ ≡ 1`; so `G_r` and `∇_r` agree on the tests of (5.48).
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- The test `χ f`, with `χ = euclideanCutoff 1`. -/
def cutoffTest (f : NoiseTest d) : NoiseTest d :=
  ⟨fun x => euclideanCutoff 1 x * f x, (contDiff_euclideanCutoff 1).mul f.contDiff,
    f.hasCompactSupport.mul_left, by simp⟩

theorem cutoffTest_apply (f : NoiseTest d) (x : Vec d) :
    cutoffTest f x = euclideanCutoff 1 x * f x := rfl

/-- The vector test `χ f`. -/
def cutoffVecTest (f : Fin d → NoiseTest d) : Fin d → NoiseTest d := fun i => cutoffTest (f i)

/-- `χ f = f` for a test supported in `B₁` (`χ ≡ 1` there). -/
theorem cutoffTest_eq_of_tsupport_subset {f : NoiseTest d}
    (hf : tsupport (f : Vec d → ℝ) ⊆ ball 0 1) : cutoffTest f = f := by
  refine TestFunction.ext fun x => ?_
  rw [cutoffTest_apply]
  by_cases hx : x ∈ tsupport (f : Vec d → ℝ)
  · have hx1 : euclideanNorm (x - 0) < 1 := hf hx
    rw [sub_zero] at hx1
    rw [euclideanCutoff_eq_one one_pos hx1.le, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

section Localization

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

/-- **The localized field** `G_r(f) := ∇_r(χ f)` (AKM 13361). -/
def localizedField {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d) (f : Fin d → NoiseTest d) : ℝ :=
  cutoffGradientField hd hsym ha hr w (cutoffVecTest f)

/-- `G_r(f) = ∇_r(f)` for vector tests supported in `B₁`. -/
theorem localizedField_eq_of_tsupport_subset {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d)
    {f : Fin d → NoiseTest d} (hf : ∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 1) :
    localizedField hd hsym ha hr w f = cutoffGradientField hd hsym ha hr w f := by
  have h : cutoffVecTest f = f := funext fun i => cutoffTest_eq_of_tsupport_subset (hf i)
  rw [localizedField, h]

end Localization

end QSH.WhiteNoise
