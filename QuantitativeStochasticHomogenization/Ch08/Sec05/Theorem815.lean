import QuantitativeStochasticHomogenization.Ch08.Sec05.SolutionSlice

/-!
# Section 8.5: the assembly of Theorem 8.15

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.5, Theorem 8.15 (AKM.txt 20010-20046), proof 20097-20181.

* `theorem_8_15_mixed_of_parts`: (8.53) with the constant chosen before the data, from
  `Theorem815FirstSecond` (p30m5's `theorem_8_15_first_second`), `GreenSliceLargeBound` (p30m5's
  `green_slice_large`) and `SolutionSliceBound` (step 2 of the proof of (8.53));
* `theorem_8_15_of_parts`: (8.51)-(8.53) with one constant.

The exchange of integrals of AKM 20158-20168 and the `MemLp` part of (8.53) need the joint
measurability of `∇ₓP` and of `∇ₓ∇_yP`. As ruled (lc-coord, 10 Dec), `theorem_8_15_statement`
takes it as two hypotheses right after `IsParabolicGreenRegular`; `theorem_8_15_of_parts` has
them in that place, and `GreenDerivMeasurable` is their conjunction.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

open Theorem815Mixed Theorem815Random in
/-- **(8.53)** (AKM 20034-20046, proof 20134-20181), with the constant chosen before the data as
in `theorem_8_15_statement`, from (8.51) (`Theorem815FirstSecond`), the large-radius bound
(`GreenSliceLargeBound`) and the slice bound for a general solution (`SolutionSliceBound`), under
the joint measurability `GreenDerivMeasurable` (ruled, 10 Dec). The exponent of (8.51) is
`β = (α + α₁)/2` and the cylinder is `B_{2√t}(y) × (t/2, (1+ε)t)` with `ε = min(1, (β-α)/(3α))`. -/
theorem theorem_8_15_mixed_of_parts (h815 : Theorem815FirstSecond)
    (hlarge : GreenSliceLargeBound) (hsol : SolutionSliceBound) (d : ℕ) (Λ α α₁ K CL : ℝ)
    (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hα : 0 < α) (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      GreenDerivMeasurable DxP DDP →
      ∀ (x y : Vec d) (t : ℝ), 0 < t → max (X x) (X y) ≤ Real.sqrt t →
        ∀ r r' : ℝ, X x ≤ r → r ≤ Real.sqrt t → X y ≤ r' → r' ≤ Real.sqrt t →
          MemLp (fun q : Vec d × Vec d => fun i j => DDP t q.1 q.2 i j) 2
            (volume.restrict (ball x r ×ˢ ball y r')) ∧
          setMeanLpNorm volume (ball x r ×ˢ ball y r') 2
              (fun q => matFrobeniusNorm (DDP t q.1 q.2)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (α + α₁) / 2 := ⟨_, rfl⟩
  have hαβ : α < β := by rw [hβ]; linarith
  have hβα₁ : β < α₁ := by rw [hβ]; linarith
  have hβ0 : 0 < β := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min 1 ((β - α) / (3 * α)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact lt_min one_pos (div_pos (by linarith) (by positivity))
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact min_le_left _ _
  have hε2 : ε * (3 * α) ≤ β - α := by
    have h : ε ≤ (β - α) / (3 * α) := by rw [hεdef]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h
  have hαε : α * (1 + ε) ^ 2 ≤ β := by
    nlinarith [mul_le_mul_of_nonneg_left hε1 (mul_nonneg hα.le hε0.le)]
  obtain ⟨C, hC, h51⟩ := h815 d Λ β α₁ K CL hd hΛ hβ0 hβα₁ hK hCL
  obtain ⟨C₁, -, hcr⟩ := hlarge d Λ β α₁ K hd hΛ hβ0 hβα₁ hK
  obtain ⟨C₂, hC₂, hs⟩ := hsol d Λ CL ε hd hΛ hCL hε0 hε1
  refine ⟨C₂ * Real.sqrt (coverCount d) * max C C₁ * greenShift d β ε,
    mul_pos (mul_pos (mul_pos hC₂ (Real.sqrt_pos.2 (by linarith [one_le_coverCount d])))
      (lt_max_of_lt_left hC)) (mul_pos (by positivity) (Real.exp_pos _)), ?_⟩
  intro a P DxP DyP DDP X hG hR hNA hX1 hL hmeas x y t ht hX r r' hXr hr hXr' hr'
  have hR' := hR
  obtain ⟨-, -, hreg⟩ := hR'
  exact mixed_bound hα.le hε0 hαε hC.le hC₂.le hX1 hmeas hreg
    (h51 a P DxP DyP DDP X hG hR hNA hX1 hL).1 (hcr a P DxP DyP DDP hG hR hNA)
    (fun v Dv hv hw => hs a X v Dv hX1 hL hv hw) ht hX hXr hr hXr' hr'

theorem Theorem815Mixed.ofReal_mono_const {c c' A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : c ≤ c') : ENNReal.ofReal (c * A * B) ≤ ENNReal.ofReal (c' * A * B) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hA) hB)

open Theorem815Mixed Theorem815Random in
/-- **Theorem 8.15, (8.51)-(8.53)**, the three conjuncts of `theorem_8_15_statement` with one
constant (the maximum of the constants of (8.51)-(8.52) and of (8.53)). The two measurability
hypotheses after `IsParabolicGreenRegular` are the two lines of the ruled statement (lc-coord,
10 Dec); together they are `GreenDerivMeasurable DxP DDP`. -/
theorem theorem_8_15_of_parts (h815 : Theorem815FirstSecond) (hlarge : GreenSliceLargeBound)
    (hsol : SolutionSliceBound) (d : ℕ) (Λ α α₁ K CL : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      (∀ i : Fin d, Measurable (fun p : Vec d × (Vec d × ℝ) => DxP p.2.2 p.1 p.2.1 i)) →
      (∀ (t : ℝ) (i j : Fin d), Measurable (fun q : Vec d × Vec d => DDP t q.1 q.2 i j)) →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
        ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
          MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
        ∀ r : ℝ, X y ≤ r → r ≤ Real.sqrt t →
          MemLp (fun y' => DyP t x y') 2 (volume.restrict (ball y r)) ∧
          setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
      ∀ (x y : Vec d) (t : ℝ), 0 < t → max (X x) (X y) ≤ Real.sqrt t →
        ∀ r r' : ℝ, X x ≤ r → r ≤ Real.sqrt t → X y ≤ r' → r' ≤ Real.sqrt t →
          MemLp (fun q : Vec d × Vec d => fun i j => DDP t q.1 q.2 i j) 2
            (volume.restrict (ball x r ×ˢ ball y r')) ∧
          setMeanLpNorm volume (ball x r ×ˢ ball y r') 2
              (fun q => matFrobeniusNorm (DDP t q.1 q.2)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) := by
  obtain ⟨C, hC, h12⟩ := h815 d Λ α α₁ K CL hd hΛ hα hαα hK hCL
  obtain ⟨C₃, -, h3⟩ :=
    theorem_8_15_mixed_of_parts h815 hlarge hsol d Λ α α₁ K CL hd hΛ hα hαα hK hCL
  refine ⟨max C C₃, lt_max_of_lt_left hC, ?_⟩
  intro a P DxP DyP DDP X hG hR hm1 hm2 hNA hX1 hL
  have hmeas : GreenDerivMeasurable DxP DDP := ⟨hm1, hm2⟩
  obtain ⟨h1, h2⟩ := h12 a P DxP DyP DDP X hG hR hNA hX1 hL
  refine ⟨fun x y t ht hx r hr1 hr2 => ?_, fun x y t ht hy r hr1 hr2 => ?_,
    fun x y t ht hxy r r' a1 a2 a3 a4 => ?_⟩
  · obtain ⟨hm, hb⟩ := h1 x y t ht hx r hr1 hr2
    exact ⟨hm, hb.trans (ofReal_mono_const (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
      (le_max_left _ _))⟩
  · obtain ⟨hm, hb⟩ := h2 x y t ht hy r hr1 hr2
    exact ⟨hm, hb.trans (ofReal_mono_const (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
      (le_max_left _ _))⟩
  · obtain ⟨hm, hb⟩ := h3 a P DxP DyP DDP X hG hR hNA hX1 hL hmeas x y t ht hxy r r' a1 a2 a3 a4
    exact ⟨hm, hb.trans (ofReal_mono_const (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
      (le_max_right _ _))⟩

open Theorem815Mixed Theorem815Random in
/-- **Theorem 8.15, (8.51)-(8.53)**, the conclusion of `theorem_8_15_statement` in the ruled form
(lc-coord, 10 Dec), from (8.51)-(8.52) (`Theorem815FirstSecond`, p30m5's
`theorem_8_15_first_second`) and the large-radius bound (`GreenSliceLargeBound`, p30m5's
`green_slice_large`) only: step 2 of the proof of (8.53) is `SolutionSlice.solutionSliceBound`. -/
theorem theorem_8_15_of_first_second (h815 : Theorem815FirstSecond)
    (hlarge : GreenSliceLargeBound) (d : ℕ) (Λ α α₁ K CL : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      (∀ i : Fin d, Measurable (fun p : Vec d × (Vec d × ℝ) => DxP p.2.2 p.1 p.2.1 i)) →
      (∀ (t : ℝ) (i j : Fin d), Measurable (fun q : Vec d × Vec d => DDP t q.1 q.2 i j)) →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
        ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
          MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
        ∀ r : ℝ, X y ≤ r → r ≤ Real.sqrt t →
          MemLp (fun y' => DyP t x y') 2 (volume.restrict (ball y r)) ∧
          setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
      ∀ (x y : Vec d) (t : ℝ), 0 < t → max (X x) (X y) ≤ Real.sqrt t →
        ∀ r r' : ℝ, X x ≤ r → r ≤ Real.sqrt t → X y ≤ r' → r' ≤ Real.sqrt t →
          MemLp (fun q : Vec d × Vec d => fun i j => DDP t q.1 q.2 i j) 2
            (volume.restrict (ball x r ×ˢ ball y r')) ∧
          setMeanLpNorm volume (ball x r ×ˢ ball y r') 2
              (fun q => matFrobeniusNorm (DDP t q.1 q.2)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) :=
  theorem_8_15_of_parts h815 hlarge SolutionSlice.solutionSliceBound d Λ α α₁ K CL hd hΛ hα hαα
    hK hCL

end QSH
