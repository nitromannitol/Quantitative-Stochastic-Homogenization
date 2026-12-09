import QuantitativeStochasticHomogenization.Ch10.Sec04.TwoScaleDeviation
import QuantitativeStochasticHomogenization.Ch10.Sec04.LipschitzTwoScaleGeneral
import QuantitativeStochasticHomogenization.Ch02.Sec03.Theorem218

/-!
# Section 10.4: the Dirichlet bound and the random rate of Theorem 10.20

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.4, the proof of Theorem 10.20 (the proof of Theorem 2.18 in Section 2.3,
(2.73), without the energy density term).

* `exists_dirichlet_bound_general`: the deterministic bound, for a Lipschitz domain `U ⊆ □_0`.
  From the estimates of the proof of Theorem 1.17 for a general field
  (`exists_twoScale_estimate_general_of_isLipschitzDomain`, applied to the field relaxed to
  `Λ' = max Λ C₁₇` and to `A = ā`, for which `|ξ|² ≤ ξ·āξ` and `|āξ| ≤ C₁₇ |ξ|`) the three terms
  of (10.73) are at most `C ‖∇f‖ (r^β + r^{-2-d/2} E'(ε)^{1/2})`. As in (2.73), the book's
  "fact that `E(m) ≤ C(d, Λ)`" is used: for correctors with `E'(ε) ≤ c₀` (those of Section 10.4
  have `E'(ε) ≤ C(d, Λ)`, `exists_generalTwoScaleDeviation_le`), the squared bound
  `3 C² ‖∇f‖² (r^β + r^{-2-d/2} E'(ε)^{1/2})²` is at most
  `‖∇f‖²_{L̲^{2+δ}(U)} K (r^{β∧1} + r^{-4-d} w)` for every `w ≥ E'(ε)^{1/2}`
  (`dirichlet_bound_general_real`). This linear form in `E'(ε)^{1/2}` is what the random
  variables of scale `m` need.
* `exists_random_rate_general`: from (2.68) in the form of random variables `V_m = O₁(C 3^{-m s'})`,
  `s' = (s + d)/2`, and Lemma A.4 for the counting measure on `ℕ`, one random variable
  `0 ≤ X ≤ O₁(C)` such that almost surely, for every `m`, some `r ∈ (0, 1)` has
  `K₁ r^{β₁} + K₂ r^{-4-d} (3^{-mα(d-s')} + V_m) ≤ C (3^{-mβ(d-s)} + 3^{-ms} X)`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace TwoScale

variable {d : ℕ} {Λ : ℝ}

/-! ## The deterministic bound -/

/-- **The real inequality behind (2.73)**: with `e ≤ c` (the bound `E'(ε) ≤ c²`) and `e ≤ w`,
`3 (C F (r^β + r^{-2-d/2} e))² ≤ F² · 6 C² (1 + c) (r^{β∧1} + r^{-4-d} w)`, since
`(x + y)² ≤ 2x² + 2y²`, `r^{2β} ≤ r^{β∧1}`, `(r^{-2-d/2})² = r^{-4-d}` and `e² ≤ c e ≤ c w`. -/
theorem dirichlet_bound_general_real {C F r β e c w : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hβ : 0 ≤ β) (he0 : 0 ≤ e) (hec : e ≤ c) (hew : e ≤ w) :
    3 * (C * (F * (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) * e))) ^ 2 ≤
      F ^ 2 * (6 * C ^ 2 * (1 + c) * (r ^ (min β 1) + r ^ (-(4 + (d : ℝ))) * w)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = r ^ β := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = r ^ (-(2 + (d : ℝ) / 2)) := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, R₂ = r ^ (-(4 + (d : ℝ))) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = r ^ (min β 1) := ⟨_, rfl⟩
  rw [← hA, ← hR, ← hR₂, ← hb]
  have hA0 : 0 ≤ A := by rw [hA]; exact Real.rpow_nonneg hr0.le _
  have hAb : A ≤ b := by
    rw [hA, hb]; exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (min_le_left _ _)
  have hb1 : b ≤ 1 := by
    rw [hb]; exact Real.rpow_le_one hr0.le hr1.le (le_min hβ zero_le_one)
  have hRR : R ^ 2 = R₂ := by
    rw [hR, hR₂, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    ring
  have hR₂0 : 0 ≤ R₂ := by rw [← hRR]; positivity
  have hc0 : 0 ≤ c := he0.trans hec
  have hw0 : 0 ≤ w := he0.trans hew
  have hb0 : 0 ≤ b := hA0.trans hAb
  have hA2 : A ^ 2 ≤ b := by nlinarith [mul_le_mul_of_nonneg_left (hAb.trans hb1) hA0]
  have he2 : e ^ 2 ≤ c * w := by nlinarith [mul_le_mul hec hew he0 hc0]
  have hsq : (A + R * e) ^ 2 ≤ 2 * A ^ 2 + 2 * (R ^ 2 * e ^ 2) := by
    nlinarith [sq_nonneg (A - R * e)]
  have hRe : R ^ 2 * e ^ 2 ≤ R₂ * (c * w) := by
    rw [hRR]; exact mul_le_mul_of_nonneg_left he2 hR₂0
  have hY : (A + R * e) ^ 2 ≤ 2 * (1 + c) * (b + R₂ * w) := by
    nlinarith [mul_nonneg hc0 hb0, mul_nonneg hR₂0 hw0]
  calc 3 * (C * (F * (A + R * e))) ^ 2 = 3 * C ^ 2 * F ^ 2 * (A + R * e) ^ 2 := by ring
    _ ≤ 3 * C ^ 2 * F ^ 2 * (2 * (1 + c) * (b + R₂ * w)) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
    _ = F ^ 2 * (6 * C ^ 2 * (1 + c) * (b + R₂ * w)) := by ring

/-- **The deterministic Dirichlet bound of Theorem 10.20**, (2.73) in the proof of Theorem 2.18:
for `d ≥ 2`, a Lipschitz domain `U ⊆ □_0`, `δ > 0` and `c₀ ≥ 0` there are `β₁ ∈ (0, 1]` and
`K ≥ 0` such that for every law, every matrix `ā` of Lemma 10.17, every field `a`, every
`ε ∈ (0, 1]`, every choice of correctors `φ_k, Dφ_k ∈ H¹(□_{m(ε)})` with
`∇·(a(e_k + Dφ_k)) = 0` weakly and `E'(ε) ≤ c₀` (the analogue of `E(m) ≤ C(d, Λ)`), every
`w ≥ 0` with `E'(ε)^{1/2} ≤ w`, every `f ∈ W^{1,2+δ}(U)`, every pair of solutions
`u^ε, u ∈ f + H¹₀(U)` and every `r ∈ (0, 1)`, the sum of the three squared terms of (10.73) is at
most `‖∇f‖²_{L̲^{2+δ}(U)} K (r^{β₁} + r^{-4-d} w)`. The proof is the book's: Theorem 1.17 for
the general field (each term at most `C ‖∇f‖ (r^β + r^{-2-d/2} E'(ε)^{1/2})`), squared, and
`E'(ε) ≤ c₀` turns `E'(ε)` into `c₀^{1/2} E'(ε)^{1/2}` (`dirichlet_bound_general_real`). -/
theorem exists_dirichlet_bound_general (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hU : U ⊆ triadicCube d 0) {δ : ℝ} (hδ : 0 < δ) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) :
    ∃ β₁ K : ℝ, 0 < β₁ ∧ β₁ ≤ 1 ∧ 0 ≤ K ∧
      ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ abar : Mat d, IsEffectiveMatrix P abar →
      ∀ (a : GeneralCoefficientField d Λ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d),
      (∀ k, H1 (triadicCube d (triadicScale ε)) (φ k) (Dφ k)) →
      (∀ k, HasWeakDivergence (triadicCube d (triadicScale ε))
        (fun x => (a x).mulVec (unitVector k + Dφ k x)) (fun _ => 0)) →
      generalTwoScaleDeviation a abar ε φ Dφ ≤ ENNReal.ofReal c₀ →
      ∀ w : ℝ, 0 ≤ w → generalTwoScaleDeviation a abar ε φ Dφ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal w →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
      HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
      H01 U (fun x => u x - f x) (fun x => g x - F x) →
      HasWeakDivergence U (fun x => abar.mulVec (g x)) (fun _ => 0) →
      ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
          vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 +
          vectorHatNegativeSobolevNorm U
            (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - abar.mulVec (g x)) ^ 2 ≤
        PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ^ 2 *
          ENNReal.ofReal (K * (r ^ β₁ + r ^ (-(4 + (d : ℝ))) * w)) := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨C₁₇, hC₁₇, hbd⟩ := exists_effectiveMatrix_bounds d Λ
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : ℝ, Λ' = max Λ C₁₇ := ⟨_, rfl⟩
  have hΛΛ' : Λ ≤ Λ' := hΛ' ▸ le_max_left _ _
  have hC₁₇Λ' : C₁₇ ≤ Λ' := hΛ' ▸ le_max_right _ _
  have hΛ'1 : 1 ≤ Λ' := hΛ.trans hΛΛ'
  obtain ⟨β, C, _, hβ, hC, _, h117⟩ :=
    exists_twoScale_estimate_general_of_isLipschitzDomain hd hΛ'1 hUL hU hδ
  refine ⟨min β 1, 6 * C ^ 2 * (1 + Real.sqrt c₀), lt_min hβ one_pos, min_le_right _ _,
    by positivity, ?_⟩
  intro P hP abar hrep a ε hε hε1 φ Dφ hH1 hdiv hEc w hw hE f F hf uε u gε g h1 h2 h3 h4 r hr0 hr1
  obtain ⟨hA, hB⟩ := hbd P hP abar hrep
  have hAΛ : ∀ ξ, euclideanNorm (abar.mulVec ξ) ≤ Λ' * euclideanNorm ξ := fun ξ =>
    (hB ξ).trans (mul_le_mul_of_nonneg_right hC₁₇Λ' (euclideanNorm_nonneg ξ))
  obtain ⟨-, hF0, -, -, hS1, hS2, hS3, -, -⟩ :=
    h117 (a.relaxEllipticity hΛΛ') abar hA hAΛ ε hε hε1 φ Dφ hH1 hdiv f F hf uε u gε g h1 h2 h3 h4
      r hr0 hr1
  have hEeq : generalTwoScaleDeviation (a.relaxEllipticity hΛΛ') abar ε φ Dφ =
      generalTwoScaleDeviation a abar ε φ Dφ := rfl
  rw [hEeq] at hS1 hS2 hS3
  -- the norm of `∇f`
  obtain ⟨Fq, hFq⟩ : ∃ Fq : ℝ,
      Fq = (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal :=
    ⟨_, rfl⟩
  have hFq0 : 0 ≤ Fq := by rw [hFq]; exact ENNReal.toReal_nonneg
  have hFe : PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) =
      ENNReal.ofReal Fq := by
    rw [hFq, ENNReal.ofReal_toReal hF0]
  rw [← hFq] at hS1 hS2 hS3
  rw [hFe]
  -- `E'(ε)^{1/2} ≤ c₀^{1/2}` (from `E'(ε) ≤ c₀`) and `E'(ε)^{1/2} ≤ w`
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (generalTwoScaleDeviation a abar ε φ Dφ ^ (1 / 2 : ℝ)).toReal :=
    ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; exact ENNReal.toReal_nonneg
  have hew : e ≤ w := by rw [he]; exact ENNReal.toReal_le_of_le_ofReal hw hE
  have hec : e ≤ Real.sqrt c₀ := by
    rw [he]
    refine ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) ?_
    refine (ENNReal.rpow_le_rpow hEc (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg hc₀ (by norm_num), Real.sqrt_eq_rpow]
  rw [← he] at hS1 hS2 hS3
  -- each of the three terms is at most `Q = C ‖∇f‖ (r^β + r^{-2-d/2} E'(ε)^{1/2})`
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = C * (Fq * (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) * e)) :=
    ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQdef]
    exact mul_nonneg hC (mul_nonneg hFq0
      (add_nonneg (Real.rpow_nonneg hr0.le _) (mul_nonneg (Real.rpow_nonneg hr0.le _) he0)))
  rw [← hQdef] at hS1 hS2 hS3
  have hT1 : ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ≤ ENNReal.ofReal Q :=
    ENNReal.ofReal_le_ofReal hS1
  have h3Q : ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
        vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 +
        vectorHatNegativeSobolevNorm U
          (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - abar.mulVec (g x)) ^ 2 ≤
      ENNReal.ofReal (3 * Q ^ 2) := by
    calc _ ≤ ENNReal.ofReal Q ^ 2 + ENNReal.ofReal Q ^ 2 + ENNReal.ofReal Q ^ 2 :=
          add_le_add (add_le_add (pow_le_pow_left₀ zero_le hT1 2)
            (pow_le_pow_left₀ zero_le hS2 2)) (pow_le_pow_left₀ zero_le hS3 2)
      _ = ENNReal.ofReal (3 * Q ^ 2) := by
          rw [← ENNReal.ofReal_pow hQ0, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  -- the squared bound, with `E'(ε) ≤ c₀`
  rw [← ENNReal.ofReal_pow hFq0, ← ENNReal.ofReal_mul (sq_nonneg Fq)]
  refine h3Q.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hQdef]
  exact dirichlet_bound_general_real hr0 hr1 hβ.le he0 hec hew

/-! ## The random rate -/

/-- **The random variable of Theorem 10.20**, the analogue of `exists_random_rate`: from random
variables `V_m ≥ 0` with `V_m = O₁(C₆ 3^{-m s'})`, `s' = (s + d)/2`, for `α ∈ (0, 1/d]` and
`β₁ ∈ (0, 1]` there is `β > 0` such that for every `s ∈ (0, d)`, `C₆ > 0` and `K₁, K₂ ≥ 0` there
is `C` with, for every probability measure, a random variable `0 ≤ X ≤ O₁(C)` such that almost surely, for every `m`,
some `r ∈ (0, 1)` has `K₁ r^{β₁} + K₂ r^{-4-d} (3^{-mα(d-s')} + V_m) ≤
C (3^{-mβ(d-s)} + 3^{-ms} X)`. -/
theorem exists_random_rate_general (hd : 2 ≤ d) {α β₁ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1 / d) (hβ₁ : 0 < β₁) (hβ₁1 : β₁ ≤ 1) :
    ∃ β : ℝ, 0 < β ∧ ∀ s : ℝ, 0 < s → s < d → ∀ C₆ K₁ K₂ : ℝ, 0 < C₆ → 0 ≤ K₁ → 0 ≤ K₂ →
      ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (GeneralCoefficientField d Λ), IsProbabilityMeasure P →
      ∀ V : ℕ → GeneralCoefficientField d Λ → ℝ,
        (∀ m, OsBound P (V m) 1 (C₆ * (3 : ℝ) ^ (-((m : ℝ) * ((s + d) / 2))))) →
        (∀ m a, 0 ≤ V m a) →
      ∃ X : GeneralCoefficientField d Λ → ℝ, OsBound P X 1 C ∧ (∀ a, 0 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ m : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
          K₁ * r ^ β₁ + K₂ * r ^ (-(4 + (d : ℝ))) *
              ((3 : ℝ) ^ (-((m : ℝ) * (α * ((d : ℝ) - (s + d) / 2)))) + V m a) ≤
            C * ((3 : ℝ) ^ (-((m : ℝ) * (β * ((d : ℝ) - s)))) +
              (3 : ℝ) ^ (-((m : ℝ) * s)) * X a) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h31 : (1 : ℝ) ≤ 3 := by norm_num
  have hαd : α * d ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hα1 (by linarith : (0 : ℝ) ≤ d)
    rwa [one_div, inv_mul_cancel₀ (by linarith)] at this
  have hk : (0 : ℝ) < 4 + d := by linarith
  refine ⟨β₁ * α / (4 * (4 + d)), by positivity, fun s hs hsd C₆ K₁ K₂ hC₆ hK₁ hK₂ => ?_⟩
  have hds : 0 < (d : ℝ) - s := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = α * ((d : ℝ) - s) / 4 := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hTd : T ≤ ((d : ℝ) - s) / 4 := by
    rw [hT]
    have : α * ((d : ℝ) - s) ≤ 1 * ((d : ℝ) - s) :=
      mul_le_mul_of_nonneg_right (hα1.trans (by
        rw [div_le_one (by linarith)]; linarith)) hds.le
    linarith
  have hT1 : T ≤ 1 / 4 := by
    rw [hT]
    have : α * ((d : ℝ) - s) ≤ α * d := mul_le_mul_of_nonneg_left (by linarith) hα.le
    linarith
  have hβT : β₁ * α / (4 * (4 + d)) * ((d : ℝ) - s) = β₁ * T / (4 + d) := by
    rw [hT]; field_simp
  have hβT' : β₁ * T / (4 + d) ≤ T := by
    rw [div_le_iff₀ hk]
    nlinarith
  -- the weights of the scales
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (3 : ℝ) ^ (-(((d : ℝ) - s) / 4)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by
    rw [hρ]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK₂1 : 0 < K₂ + 1 := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (K₂ + 1) * C₆ * 3 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact mul_pos (mul_pos hK₂1 hC₆) h3
  have hρ' : 0 < (1 - ρ)⁻¹ := inv_pos.2 (by linarith)
  have hcρ : 0 < c * (1 - ρ)⁻¹ := mul_pos hc0 hρ'
  refine ⟨K₁ + 3 * K₂ + 1 + c * (1 - ρ)⁻¹, by linarith, fun P hP V hVos hV0 => ?_⟩
  have : IsProbabilityMeasure P := hP
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℝ, κ = fun m : ℕ =>
      (3 : ℝ) ^ ((m : ℝ) * s) * ((K₂ + 1) * (3 : ℝ) ^ (((m : ℝ) + 1) * T)) := ⟨_, rfl⟩
  have hκ0 : ∀ m, 0 < κ m := fun m => by rw [hκ]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → GeneralCoefficientField d Λ → ℝ, Y = fun m a => κ m * V m a :=
    ⟨_, rfl⟩
  have hY0 : ∀ m a, 0 ≤ Y m a := fun m a => by
    rw [hY]; exact mul_nonneg (hκ0 m).le (hV0 m a)
  have hYos : ∀ m, OsBound P (Y m) 1 (c * ρ ^ m) := by
    intro m
    have h := (hVos m).const_mul (hκ0 m)
    have hYm : Y m = fun a => κ m * V m a := by rw [hY]
    rw [hYm]
    refine h.mono_scale ?_
    have e1 : κ m * (C₆ * (3 : ℝ) ^ (-((m : ℝ) * ((s + d) / 2)))) = (K₂ + 1) * C₆ *
        (3 : ℝ) ^ ((m : ℝ) * s + ((m : ℝ) + 1) * T + -((m : ℝ) * ((s + d) / 2))) := by
      rw [hκ, Real.rpow_add h3, Real.rpow_add h3]
      ring
    have e2 : c * ρ ^ m = (K₂ + 1) * C₆ * (3 : ℝ) ^ (1 + -(((d : ℝ) - s) / 4) * m) := by
      rw [hc, hρ, ← Real.rpow_natCast, ← Real.rpow_mul h3.le, Real.rpow_add h3, Real.rpow_one]
      ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h31 ?_)
      (mul_pos hK₂1 hC₆).le
    have := mul_le_mul_of_nonneg_left hTd (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    nlinarith
  have hYmeas : Measurable (Function.uncurry Y) :=
    (measurable_from_prod_countable_left
      (f := fun p : GeneralCoefficientField d Λ × ℕ => Y p.2 p.1)
      (fun m => (hYos m).1)).comp measurable_swap
  have hsumθ : Summable (fun m : ℕ => c * ρ ^ m) :=
    (summable_geometric_of_lt_one hρ0.le hρ1).mul_left c
  have hθi : Integrable (fun m : ℕ => c * ρ ^ m) Measure.count :=
    integrable_count_iff.2 (by simpa only [Real.norm_eq_abs] using hsumθ.abs)
  have hθint : ∫ m, c * ρ ^ m ∂Measure.count = c * (1 - ρ)⁻¹ := by
    rw [integral_countable hθi]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]
  obtain ⟨hint, hXos⟩ := osBound_integral (P := P) (μ := Measure.count) le_rfl hYmeas hY0
    measurable_from_nat hθi (by rw [hθint]; exact hcρ) hYos
  rw [hθint] at hXos
  refine ⟨fun a => ∫ m, Y m a ∂Measure.count, hXos.mono_scale (by linarith),
    fun a => integral_nonneg fun m => hY0 m a, ?_⟩
  filter_upwards [hint] with a ha m
  have hsumY : Summable (fun m => Y m a) := (integrable_count_iff.1 ha).of_norm
  have hXa : ∫ m, Y m a ∂Measure.count = ∑' m, Y m a := by
    rw [integral_countable ha]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hYX : Y m a ≤ ∫ m, Y m a ∂Measure.count := by
    rw [hXa]; exact hsumY.le_tsum m (fun j _ => hY0 j a)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- the choice of `r`
  refine ⟨(3 : ℝ) ^ (-(((m : ℝ) + 1) * (T / (4 + d)))), by positivity,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity)), ?_⟩
  have hrβ : ((3 : ℝ) ^ (-(((m : ℝ) + 1) * (T / (4 + d))))) ^ β₁ ≤
      (3 : ℝ) ^ (-((m : ℝ) * (β₁ * α / (4 * (4 + d)) * ((d : ℝ) - s)))) := by
    rw [← Real.rpow_mul h3.le, hβT]
    refine Real.rpow_le_rpow_of_exponent_le h31 ?_
    have : (m : ℝ) * (β₁ * T / (4 + d)) ≤ ((m : ℝ) + 1) * (T / (4 + d)) * β₁ := by
      rw [show ((m : ℝ) + 1) * (T / (4 + d)) * β₁ = (m : ℝ) * (β₁ * T / (4 + d)) +
        β₁ * T / (4 + d) by ring]
      have : 0 ≤ β₁ * T / (4 + d) := by positivity
      linarith
    linarith
  have hrk : ((3 : ℝ) ^ (-(((m : ℝ) + 1) * (T / (4 + d))))) ^ (-(4 + (d : ℝ))) =
      (3 : ℝ) ^ (((m : ℝ) + 1) * T) := by
    rw [← Real.rpow_mul h3.le]
    congr 1
    field_simp
  rw [hrk]
  have hexp : (3 : ℝ) ^ (-((m : ℝ) * (α * ((d : ℝ) - (s + d) / 2)))) =
      (3 : ℝ) ^ (-((m : ℝ) * (2 * T))) := by
    congr 1; rw [hT]; ring
  rw [hexp]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (3 : ℝ) ^ (((m : ℝ) + 1) * T) := ⟨_, rfl⟩
  rw [← hR]
  have hR0 : 0 < R := by rw [hR]; positivity
  have h3T : (3 : ℝ) ^ T ≤ 3 := by
    calc (3 : ℝ) ^ T ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h31 (by linarith)
      _ = 3 := Real.rpow_one 3
  have hR3 : R * (3 : ℝ) ^ (-((m : ℝ) * (2 * T))) ≤
      3 * (3 : ℝ) ^ (-((m : ℝ) * (β₁ * α / (4 * (4 + d)) * ((d : ℝ) - s)))) := by
    rw [hR, ← Real.rpow_add h3, hβT]
    calc (3 : ℝ) ^ (((m : ℝ) + 1) * T + -((m : ℝ) * (2 * T))) =
          (3 : ℝ) ^ T * (3 : ℝ) ^ (-((m : ℝ) * T)) := by
          rw [← Real.rpow_add h3]; congr 1; ring
      _ ≤ 3 * (3 : ℝ) ^ (-((m : ℝ) * (β₁ * T / (4 + d)))) := by
          refine mul_le_mul h3T (Real.rpow_le_rpow_of_exponent_le h31 ?_) (by positivity)
            (by norm_num)
          have := mul_le_mul_of_nonneg_left hβT' hm0
          linarith
  -- the random part
  have hS : (3 : ℝ) ^ (-((m : ℝ) * s)) * (3 : ℝ) ^ ((m : ℝ) * s) = 1 := by
    rw [← Real.rpow_add h3, neg_add_cancel, Real.rpow_zero]
  have hYm : Y m a = (3 : ℝ) ^ ((m : ℝ) * s) * ((K₂ + 1) * R) * V m a := by
    rw [hY, hκ, hR]
  have hmx : 0 ≤ V m a := hV0 m a
  have h4 : K₂ * R * V m a ≤ (3 : ℝ) ^ (-((m : ℝ) * s)) * Y m a := by
    rw [hYm]
    calc K₂ * R * V m a ≤ (K₂ + 1) * R * V m a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hR0.le) hmx
      _ = ((3 : ℝ) ^ (-((m : ℝ) * s)) * (3 : ℝ) ^ ((m : ℝ) * s)) *
          ((K₂ + 1) * R * V m a) := by rw [hS, one_mul]
      _ = _ := by ring
  have h5 : (3 : ℝ) ^ (-((m : ℝ) * s)) * Y m a ≤
      (3 : ℝ) ^ (-((m : ℝ) * s)) * ∫ m, Y m a ∂Measure.count :=
    mul_le_mul_of_nonneg_left hYX (by positivity)
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = (3 : ℝ) ^ (-((m : ℝ) * (β₁ * α / (4 * (4 + d)) * ((d : ℝ) - s)))) := ⟨_, rfl⟩
  rw [← hD] at hrβ hR3 ⊢
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hSX : 0 ≤ (3 : ℝ) ^ (-((m : ℝ) * s)) * ∫ m, Y m a ∂Measure.count :=
    mul_nonneg (by positivity) (integral_nonneg fun m => hY0 m a)
  have h2 : K₂ * R * ((3 : ℝ) ^ (-((m : ℝ) * (2 * T))) + V m a) ≤
      K₂ * (3 * D) + (3 : ℝ) ^ (-((m : ℝ) * s)) * ∫ m, Y m a ∂Measure.count := by
    calc K₂ * R * ((3 : ℝ) ^ (-((m : ℝ) * (2 * T))) + V m a)
        = K₂ * (R * (3 : ℝ) ^ (-((m : ℝ) * (2 * T)))) + K₂ * R * V m a := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hR3 hK₂) (h4.trans h5)
  have h1 := mul_le_mul_of_nonneg_left hrβ hK₁
  have e : (K₁ + 3 * K₂ + 1 + c * (1 - ρ)⁻¹) *
      (D + (3 : ℝ) ^ (-((m : ℝ) * s)) * ∫ m, Y m a ∂Measure.count) =
        K₁ * D + (K₂ * (3 * D) + (3 : ℝ) ^ (-((m : ℝ) * s)) * ∫ m, Y m a ∂Measure.count) +
          ((1 + c * (1 - ρ)⁻¹) * D + (K₁ + 3 * K₂ + c * (1 - ρ)⁻¹) *
            ((3 : ℝ) ^ (-((m : ℝ) * s)) * ∫ m, Y m a ∂Measure.count)) := by ring
  calc K₁ * ((3 : ℝ) ^ (-(((m : ℝ) + 1) * (T / (4 + d))))) ^ β₁ +
        K₂ * R * ((3 : ℝ) ^ (-((m : ℝ) * (2 * T))) + V m a) ≤
        K₁ * D + (K₂ * (3 * D) +
          (3 : ℝ) ^ (-((m : ℝ) * s)) * ∫ m, Y m a ∂Measure.count) := add_le_add h1 h2
    _ ≤ _ := by
        rw [e]
        exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (by linarith) hD0)
          (mul_nonneg (by linarith) hSX))

end TwoScale

end QSH
