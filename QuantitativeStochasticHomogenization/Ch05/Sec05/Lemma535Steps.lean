import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesAll
import QuantitativeStochasticHomogenization.Ch05.Sec03.Lemma524
import QuantitativeStochasticHomogenization.Ch05.Sec04.UniformExpectationJ1
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Joint

/-!
# Lemma 5.35: the coarsened coefficients in terms of `J₁`

Armstrong–Kuusi–Mourrat, Section 5.5, Lemma 5.35, (5.128). The print proves the lemma in one
sentence: it is "immediate from Theorem 5.26 and the definition of `b_r(z)`, see Definition 5.23".
This file contains the two parts of that sentence which do not use Theorem 5.26.

* **The definition of `b_r(z)`.** (5.62) with `p = e_j` and `p' = e` gives
  `F·b_ρ(z)e = Σ_j F_j ½ (J₁(Φ_{z,ρ}, e_j + e, ā e_j) - J₁(Φ_{z,ρ}, e_j - e, ā e_j))`. The library
  defines `b` by its entries. (5.62) for every `p, p'` uses the linear structure (4.12) of `A₁`,
  which holds almost surely. See `dot_coarsenedCoefficient_mulVec_eq_sum`.
* **Centring.** (5.77) is centred and (5.128) is not. So the left side of (5.128) is the
  combination of the left sides of (5.77) at `(F_j, e_j ± e, āe_j)`, plus the deterministic
  `m_r = r^{d/2} ∫ Σ_j F_j ½ (E J₁(e_j + e, āe_j) - E J₁(e_j - e, āe_j))` (`coarsenedMean`). See
  `coarsenedFluctuation_eq`.
* **`m_r → 0`.** `ā` is symmetric, so the homogenized parts cancel. Theorem 4.6 (ii) (after the
  scaling of `J₁`) bounds the rest by `C r^{-ηd}`. So `|m_r| ≤ C r^{d/2 - ηd}`, which tends to `0`
  because `η > 1/2` (`tendsto_coarsenedMean`).

Filled gap (AKM 14877-14880, "immediate"): the print does not write the centring step and the
limit `m_r → 0`; they are filled here (`coarsenedFluctuation_eq`, `tendsto_coarsenedMean`).

## Main results
* `coarsenedFluctuation`: the left side of (5.128) (the approved definition).
* `dot_coarsenedCoefficient_mulVec_eq_sum`, `coarsenedFluctuation_eq`, `tendsto_coarsenedMean`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The left side of (5.128): `r^{d/2} ∫ F(x)·b_{r^η}(rx) e dx`, with `b_ρ(z)` the coarsened
coefficient of Definition 5.23 for `ā = A` (`coarsenedCoefficient`). It is not centred, as in the
book. -/
def coarsenedFluctuation (A : Mat d) (η r : ℝ) (F : Vec d → Vec d) (e : Vec d)
    (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) * ∫ x, dot (F x) ((coarsenedCoefficient a A (r • x) (r ^ η)).mulVec e)

/-- The deterministic part of (5.128) once (5.77) is centred:
`r^{d/2} ∫ Σ_j F_j(x) ½ (E J₁(Φ_{rx,r^η}, e_j + e, Ae_j) - E J₁(Φ_{rx,r^η}, e_j - e, Ae_j)) dx`. -/
def coarsenedMean (P : Measure (CoefficientField d Λ)) (A : Mat d) (η r : ℝ)
    (F : Vec d → Vec d) (e : Vec d) : ℝ :=
  r ^ ((d : ℝ) / 2) * ∫ x, ∑ j, F x j *
    ((∫ a', J1Heat a' (r • x) (r ^ η) (unitVector j + e) (A.mulVec (unitVector j)) ∂P -
      ∫ a', J1Heat a' (r • x) (r ^ η) (unitVector j - e) (A.mulVec (unitVector j)) ∂P) / 2)

private theorem euclideanNorm_smul' (t : ℝ) (p : Vec d) :
    euclideanNorm (t • p) = |t| * euclideanNorm p := by
  have h : euclideanSq (t • p) = t ^ 2 * euclideanSq p := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [euclideanNorm, euclideanNorm, h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

section Identity

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
  {a : CoefficientField d Λ} (hcorr : GradientsOfA1AreCorrected S a)
  (hint : ∀ (i : Fin d) (z : Vec d) (r : ℝ), 0 < r → Integrable (fun x => heatKernel z r x *
    euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a x)))

include hcorr hint in
/-- **(5.62) with `p = e_j`, `p' = e`, summed against `u`**: on the event of (4.12), for every
`z` and `ρ > 0`,
`u·b_ρ(z) e = Σ_j u_j ½ (J₁(Φ_{z,ρ}, e_j + e, āe_j) - J₁(Φ_{z,ρ}, e_j - e, āe_j))`. -/
theorem dot_coarsenedCoefficient_mulVec_eq_sum (z : Vec d) {ρ : ℝ} (hρ : 0 < ρ) (u e : Vec d) :
    dot u ((coarsenedCoefficient a S.homogenized z ρ).mulVec e) =
      ∑ j, u j * ((J1Heat a z ρ (unitVector j + e) (S.homogenized.mulVec (unitVector j)) -
        J1Heat a z ρ (unitVector j - e) (S.homogenized.mulVec (unitVector j))) / 2) := by
  obtain ⟨G, h1, h2, h3⟩ := linearA1Gradients_of_corrected S hcorr hint z hρ
  unfold dot
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← dot_coarsenedCoefficient_mulVec a S.homogenized z hρ G h1 h2 h3 S.symmetric
    (unitVector j) e, dot_unitVector_left]

include hcorr hint in
/-- On the event of (4.12), `x ↦ J₁(Φ_{rx,ρ}, p, q)` is measurable (it equals the jointly
measurable version). -/
theorem measurable_J1Heat_smul (r : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p q : Vec d) :
    Measurable fun x : Vec d => J1Heat a (r • x) ρ p q := by
  have he : (fun x : Vec d => J1Heat a (r • x) ρ p q) =
      fun x => j1HeatVersion S (r • x) ρ a p q :=
    funext fun x => J1Heat_eq_j1HeatVersion S (r • x) hρ (fun i => hint i _ ρ hρ) hcorr p q
  rw [he]
  have hf : Measurable fun x : Vec d => (a, r • x) :=
    (measurable_const (a := a)).prodMk (measurable_id.const_smul r)
  have h := (measurable_j1HeatVersion_uncurry S ρ p q).comp hf
  exact h

end Identity

section Splitting

variable {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (S : HomogenizationData P)
  (hcorrP : ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a) (hen : HasGaussianCorrectorEnergy S)

include hcorrP hen in
/-- `x ↦ E[J₁(Φ_{rx,ρ}, p, q)]` is measurable. -/
theorem measurable_integral_J1Heat_smul (r : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (p q : Vec d) :
    Measurable fun x : Vec d => ∫ a', J1Heat a' (r • x) ρ p q ∂P := by
  have he : (fun x : Vec d => ∫ a', J1Heat a' (r • x) ρ p q ∂P) =
      fun x => ∫ a', j1HeatVersion S (r • x) ρ a' p q ∂P := by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [hcorrP, hen] with a' h1 h2
    exact J1Heat_eq_j1HeatVersion S (r • x) hρ (fun i => h2 i _ ρ hρ) h1 p q
  rw [he]
  have hf : Measurable fun w : Vec d × CoefficientField d Λ => (w.2, r • w.1) :=
    measurable_snd.prodMk (measurable_fst.const_smul r)
  have hm := (measurable_j1HeatVersion_uncurry S ρ p q).comp hf
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

/-- `|E[J₁(Φ_{z,ρ}, p, q)]| ≤ Λ|p|² + |q|²`. -/
theorem abs_integral_J1Heat_le (z : Vec d) {ρ : ℝ} (hρ : 0 < ρ) (p q : Vec d) :
    |∫ a', J1Heat a' z ρ p q ∂P| ≤ Λ * euclideanSq p + euclideanSq q := by
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun a' => J1Heat a' z ρ p q) (C := Λ * euclideanSq p + euclideanSq q) ?_
  · simpa using h
  · refine Eventually.of_forall fun a' => ?_
    obtain ⟨h0, h1, -⟩ := J1Heat_bounds a' z ρ hρ p q
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1

/-- The splitting of the integral, for abstract integrands. -/
private theorem integral_split {F : Vec d → Vec d} (Jp Jm mp mm : Fin d → Vec d → ℝ)
    (hJp : ∀ j, Integrable fun x => F x j * Jp j x) (hJm : ∀ j, Integrable fun x => F x j * Jm j x)
    (hmp : ∀ j, Integrable fun x => F x j * mp j x)
    (hmm : ∀ j, Integrable fun x => F x j * mm j x) :
    ∫ x, ∑ j, F x j * ((Jp j x - Jm j x) / 2) =
      ∑ j, (1 / 2 : ℝ) * ((∫ x, F x j * (Jp j x - mp j x)) - ∫ x, F x j * (Jm j x - mm j x)) +
        ∫ x, ∑ j, F x j * ((mp j x - mm j x) / 2) := by
  have hIp : ∀ j, Integrable fun x => F x j * (Jp j x - mp j x) := fun j => by
    simp only [mul_sub]
    exact (hJp j).sub (hmp j)
  have hIm : ∀ j, Integrable fun x => F x j * (Jm j x - mm j x) := fun j => by
    simp only [mul_sub]
    exact (hJm j).sub (hmm j)
  have hImean : ∀ j, Integrable fun x => F x j * ((mp j x - mm j x) / 2) := fun j => by
    simp only [mul_div_assoc', mul_sub, sub_div]
    exact ((hmp j).div_const 2).sub ((hmm j).div_const 2)
  have hpt : ∀ x, ∑ j, F x j * ((Jp j x - Jm j x) / 2) =
      (∑ j, (1 / 2 : ℝ) * (F x j * (Jp j x - mp j x) - F x j * (Jm j x - mm j x))) +
        ∑ j, F x j * ((mp j x - mm j x) / 2) := by
    intro x
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hS : ∀ j, Integrable fun x =>
      (1 / 2 : ℝ) * (F x j * (Jp j x - mp j x) - F x j * (Jm j x - mm j x)) := fun j =>
    ((hIp j).sub (hIm j)).const_mul _
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add (integrable_finsetSum _ fun j _ => hS j)
      (integrable_finsetSum _ fun j _ => hImean j),
    integral_finsetSum _ fun j _ => hS j]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_sub (hIp j) (hIm j)]

include hcorrP hen in
/-- **The left side of (5.128), centred** (Filled gap (AKM 14877-14880, "immediate"): the print
does not write this splitting): on the event of (4.12), for `r > 0` and `F` with
integrable components, the left side of (5.128) is `Σ_j ½ (X_j⁺ - X_j⁻) + m_r`, where `X_j^±` is the
left side of (5.77) at `(F_j, e_j ± e, āe_j)` and `m_r = coarsenedMean`. -/
theorem coarsenedFluctuation_eq {a : CoefficientField d Λ} (hcorr : GradientsOfA1AreCorrected S a)
    (hint : ∀ (i : Fin d) (z : Vec d) (r : ℝ), 0 < r → Integrable (fun x => heatKernel z r x *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a x)))
    (η : ℝ) {r : ℝ} (hr : 0 < r) (F : Vec d → Vec d) (hF : ∀ j, Integrable fun x => F x j)
    (e : Vec d) :
    coarsenedFluctuation S.homogenized η r F e a =
      ∑ j, (1 / 2 : ℝ) *
        ((r ^ ((d : ℝ) / 2) * ∫ x, F x j *
          (J1Heat a (r • x) (r ^ η) (unitVector j + e) (S.homogenized.mulVec (unitVector j)) -
            ∫ a', J1Heat a' (r • x) (r ^ η) (unitVector j + e)
              (S.homogenized.mulVec (unitVector j)) ∂P)) -
        r ^ ((d : ℝ) / 2) * ∫ x, F x j *
          (J1Heat a (r • x) (r ^ η) (unitVector j - e) (S.homogenized.mulVec (unitVector j)) -
            ∫ a', J1Heat a' (r • x) (r ^ η) (unitVector j - e)
              (S.homogenized.mulVec (unitVector j)) ∂P)) +
      coarsenedMean P S.homogenized η r F e := by
  have hρ : 0 < r ^ η := Real.rpow_pos_of_pos hr η
  have hJ : ∀ j (p q : Vec d), Integrable fun x => F x j * J1Heat a (r • x) (r ^ η) p q := by
    intro j p q
    refine (hF j).mul_bdd (c := Λ * euclideanSq p + euclideanSq q)
      (measurable_J1Heat_smul S hcorr hint r hρ p q).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    obtain ⟨h0, h1, -⟩ := J1Heat_bounds a (r • x) (r ^ η) hρ p q
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hM : ∀ j (p q : Vec d),
      Integrable fun x => F x j * ∫ a', J1Heat a' (r • x) (r ^ η) p q ∂P := by
    intro j p q
    refine (hF j).mul_bdd (c := Λ * euclideanSq p + euclideanSq q)
      (measurable_integral_J1Heat_smul S hcorrP hen r hρ p q).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_integral_J1Heat_le (r • x) hρ p q
  rw [coarsenedFluctuation, coarsenedMean, integral_congr_ae (Eventually.of_forall fun x =>
      dot_coarsenedCoefficient_mulVec_eq_sum S hcorr hint (r • x) hρ (F x) e),
    integral_split
      (fun j x => J1Heat a (r • x) (r ^ η) (unitVector j + e) (S.homogenized.mulVec (unitVector j)))
      (fun j x => J1Heat a (r • x) (r ^ η) (unitVector j - e) (S.homogenized.mulVec (unitVector j)))
      (fun j x => ∫ a', J1Heat a' (r • x) (r ^ η) (unitVector j + e)
        (S.homogenized.mulVec (unitVector j)) ∂P)
      (fun j x => ∫ a', J1Heat a' (r • x) (r ^ η) (unitVector j - e)
        (S.homogenized.mulVec (unitVector j)) ∂P)
      (fun j => hJ j _ _) (fun j => hJ j _ _) (fun j => hM j _ _) (fun j => hM j _ _),
    mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

end Splitting

/-! ## The deterministic part tends to zero -/

section Mean

private theorem abs_sub_le_of_eq {X Y h₁ h₂ : ℝ} (h : h₁ - h₂ = 0) :
    |X - Y| ≤ |X - h₁| + |Y - h₂| :=
  calc |X - Y| = |(X - h₁) + -(Y - h₂)| := by congr 1; linarith
    _ ≤ |X - h₁| + |-(Y - h₂)| := abs_add_le _ _
    _ = |X - h₁| + |Y - h₂| := by rw [abs_neg]

variable {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)

include hP in
/-- **Theorem 4.6 (ii) at every `(p, q)`**: `|E[J₁(Φ_{z,ρ}, p, q)] - h(p, q)| ≤ C ρ^{-d}` for
`ρ ≥ 1`, with `C` depending on `p, q` (through the scaling `J₁(tp, tq) = t² J₁(p, q)`, which
holds almost surely). -/
theorem exists_abs_integral_J1Heat_sub_le (hd : 2 ≤ d) (hΛ : 1 < Λ) (p q : Vec d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (ρ : ℝ), 1 ≤ ρ →
      |(∫ a, J1Heat a z ρ p q ∂P) - homogenizedJ1 S.homogenized p q| ≤ C * ρ ^ (-(d : ℝ)) := by
  have := hP.1
  obtain ⟨C₀, hC₀, hE⟩ := uniformExpectationJ1_holds d hd Λ hΛ
  have hp0 : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ euclideanNorm q := Real.sqrt_nonneg _
  have hD : 0 < 1 + euclideanNorm p + euclideanNorm q := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + euclideanNorm p + euclideanNorm q)⁻¹ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact inv_pos.2 hD
  have ht2 : 0 < t ^ 2 := pow_pos ht0 2
  have hsmall : ∀ v : Vec d, euclideanNorm v ≤ euclideanNorm p + euclideanNorm q →
      euclideanNorm (t • v) < 1 := by
    intro v hv
    rw [euclideanNorm_smul', abs_of_pos ht0, ht, inv_mul_lt_iff₀ hD]
    linarith
  have htp := hsmall p (by linarith)
  have htq := hsmall q (by linarith)
  refine ⟨(t ^ 2)⁻¹ * C₀, mul_nonneg (inv_nonneg.2 ht2.le) hC₀.le, fun z ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨-, hb⟩ := hE P hP S z ρ hρ (t • p) (t • q) htp htq
  have hscale : ∀ᵐ a ∂P, J1Heat a z ρ (t • p) (t • q) = t ^ 2 * J1Heat a z ρ p q := by
    filter_upwards [ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville hd hΛ hP S,
      hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S] with a h1 h2
    obtain ⟨G, g1, g2, g3⟩ := linearA1Gradients_of_corrected S h1 h2 z hρ0
    exact J1Heat_smul a z hρ0 G g1 g2 g3 t p q
  rw [integral_congr_ae hscale, integral_const_mul, homogenizedJ1_smul, ← mul_sub, abs_mul,
    abs_of_pos ht2] at hb
  rw [mul_assoc, le_inv_mul_iff₀ ht2]
  exact hb

include hP in
/-- **The cancellation in the mean of `b_ρ(z)`**: `|E J₁(e_j + e, āe_j) - E J₁(e_j - e, āe_j)| ≤
C ρ^{-d}` for `ρ ≥ 1`, uniformly in `z` and `j`. -/
theorem exists_abs_integral_J1Heat_add_sub_le (hd : 2 ≤ d) (hΛ : 1 < Λ) (e : Vec d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin d) (z : Vec d) (ρ : ℝ), 1 ≤ ρ →
      |(∫ a, J1Heat a z ρ (unitVector j + e) (S.homogenized.mulVec (unitVector j)) ∂P) -
        ∫ a, J1Heat a z ρ (unitVector j - e) (S.homogenized.mulVec (unitVector j)) ∂P| ≤
        C * ρ ^ (-(d : ℝ)) := by
  choose Cp hCp hp using fun j : Fin d =>
    exists_abs_integral_J1Heat_sub_le hP S hd hΛ (unitVector j + e)
      (S.homogenized.mulVec (unitVector j))
  choose Cm hCm hm using fun j : Fin d =>
    exists_abs_integral_J1Heat_sub_le hP S hd hΛ (unitVector j - e)
      (S.homogenized.mulVec (unitVector j))
  refine ⟨∑ j, (Cp j + Cm j), Finset.sum_nonneg fun j _ => add_nonneg (hCp j) (hCm j),
    fun j z ρ hρ => ?_⟩
  have h0 := homogenizedJ1_add_sub_sub S.symmetric (unitVector j) e
  have h1 := hp j z ρ hρ
  have h2 := hm j z ρ hρ
  have hρd : 0 ≤ ρ ^ (-(d : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hle : Cp j + Cm j ≤ ∑ j, (Cp j + Cm j) :=
    Finset.single_le_sum (f := fun j => Cp j + Cm j)
      (fun j _ => add_nonneg (hCp j) (hCm j)) (Finset.mem_univ j)
  calc _ ≤ _ := abs_sub_le_of_eq h0
    _ ≤ (Cp j + Cm j) * ρ ^ (-(d : ℝ)) := by rw [add_mul]; exact add_le_add h1 h2
    _ ≤ _ := mul_le_mul_of_nonneg_right hle hρd

include hP in
/-- **`m_r → 0`** for `η > 1/2`: `|m_r| ≤ C ‖F‖₁ r^{d/2 - ηd}` (Filled gap (AKM 14877-14880,
"immediate"): unprinted). -/
theorem tendsto_coarsenedMean (hd : 2 ≤ d) (hΛ : 1 < Λ) {η : ℝ} (hη : 1 / 2 < η)
    (F : Vec d → Vec d) (hF : ∀ j, Integrable fun x => F x j) (e : Vec d) :
    Tendsto (fun r => coarsenedMean P S.homogenized η r F e) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_integral_J1Heat_add_sub_le hP S hd hΛ e
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ j, ∫ x, |F x j| := ⟨_, rfl⟩
  have hexp : 0 < (d : ℝ) * η - (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have := mul_pos (by linarith : (0 : ℝ) < d) (by linarith : 0 < η - 1 / 2)
    linarith
  have hlim : Tendsto (fun r : ℝ => C / 2 * B * r ^ (-((d : ℝ) * η - (d : ℝ) / 2))) atTop
      (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hexp).const_mul (C / 2 * B)
    rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 < r := by linarith
  have hρ : 1 ≤ r ^ η := Real.one_le_rpow hr (by linarith)
  have hpow : (r ^ η) ^ (-(d : ℝ)) = r ^ (-((d : ℝ) * η)) := by
    rw [← Real.rpow_mul hr0.le]; ring_nf
  have hbound : ∀ x, ‖∑ j, F x j *
      ((∫ a', J1Heat a' (r • x) (r ^ η) (unitVector j + e)
          (S.homogenized.mulVec (unitVector j)) ∂P -
        ∫ a', J1Heat a' (r • x) (r ^ η) (unitVector j - e)
          (S.homogenized.mulVec (unitVector j)) ∂P) / 2)‖ ≤
      ∑ j, |F x j| * (C / 2 * r ^ (-((d : ℝ) * η))) := by
    intro x
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := hb j (r • x) (r ^ η) hρ
    rw [hpow] at this
    linarith
  have hint : Integrable fun x => ∑ j, |F x j| * (C / 2 * r ^ (-((d : ℝ) * η))) :=
    integrable_finsetSum _ fun j _ => (hF j).abs.mul_const _
  have hI := norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
  rw [integral_finsetSum _ fun j _ => (hF j).abs.mul_const _] at hI
  simp only [integral_mul_const] at hI
  rw [coarsenedMean, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
  calc r ^ ((d : ℝ) / 2) * ‖_‖ ≤ r ^ ((d : ℝ) / 2) *
        ∑ j, (∫ x, |F x j|) * (C / 2 * r ^ (-((d : ℝ) * η))) :=
        mul_le_mul_of_nonneg_left hI (Real.rpow_pos_of_pos hr0 _).le
    _ = C / 2 * B * (r ^ ((d : ℝ) / 2) * r ^ (-((d : ℝ) * η))) := by
        rw [hBdef]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = C / 2 * B * r ^ (-((d : ℝ) * η - (d : ℝ) / 2)) := by
        rw [← Real.rpow_add hr0]; ring_nf

end Mean

end QSH
