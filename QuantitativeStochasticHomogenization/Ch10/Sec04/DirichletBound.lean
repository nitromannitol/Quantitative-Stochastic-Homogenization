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
  of (10.73) are at most `C ‖∇f‖ (r^β + r^{-2-d/2} E'(ε)^{1/2})`. Together with the energy
  bounds `‖∇u^ε‖_{L̲²(U)}, ‖∇u‖_{L̲²(U)} ≤ C ‖∇f‖` and the Poincaré inequality, the sum of the
  three squared terms is also at most `C ‖∇f‖²`; as `min(x², c) ≤ √c x`, it follows that the sum
  is at most `‖∇f‖²_{L̲^{2+δ}(U)} K (r^β + r^{-2-d/2} w)` for every `w` with
  `E'(ε)^{1/2} ≤ w`. This linear form is what the random variables of scale `m` need: `E'(ε)` is
  bounded only by the square of a quantity of order `O₁`.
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

/-- If `|G|² ≤ c₁ |h₁|² + c₂ |h₂|²` pointwise, then `‖G‖²_{L̲²(U)} ≤ c₁ ‖h₁‖²_{L̲²(U)} +
c₂ ‖h₂‖²_{L̲²(U)}` (the left side is trivially bounded when `|G|²` is not integrable). -/
theorem vectorRms_sq_le_of_pointwise {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    {G h₁ h₂ : Vec d → Vec d} (hh₁ : ∀ i, MemLp (fun x => h₁ x i) 2 (volume.restrict U))
    (hh₂ : ∀ i, MemLp (fun x => h₂ x i) 2 (volume.restrict U)) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂)
    (hpt : ∀ x, euclideanSq (G x) ≤ c₁ * euclideanSq (h₁ x) + c₂ * euclideanSq (h₂ x)) :
    vectorRms volume U G ^ 2 ≤
      c₁ * vectorRms volume U h₁ ^ 2 + c₂ * vectorRms volume U h₂ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hint : ∀ {Q : Vec d → Vec d}, (∀ i, MemLp (fun x => Q x i) 2 (volume.restrict U)) →
      Integrable (fun x => euclideanSq (Q x)) (volume.restrict U) := fun {Q} hQ => by
    have h' : Integrable (fun x => ∑ i, Q x i ^ 2) (volume.restrict U) :=
      integrable_finsetSum _ fun i _ => (hQ i).integrable_sq
    refine h'.congr (Eventually.of_forall fun x => ?_)
    simp [euclideanSq, dot, sq]
  have hnn : ∀ Q : Vec d → Vec d, 0 ≤ ⨍ x in U, euclideanSq (Q x) ∂volume := fun Q => by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun x => euclideanSq_nonneg _)
  unfold vectorRms
  rw [Real.sq_sqrt (hnn G), Real.sq_sqrt (hnn h₁), Real.sq_sqrt (hnn h₂), setAverage_eq,
    setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hmono : ∫ x in U, euclideanSq (G x) ≤
      ∫ x in U, (c₁ * euclideanSq (h₁ x) + c₂ * euclideanSq (h₂ x)) := by
    by_cases hG : Integrable (fun x => euclideanSq (G x)) (volume.restrict U)
    · exact integral_mono hG (((hint hh₁).const_mul c₁).add ((hint hh₂).const_mul c₂)) hpt
    · rw [integral_undef hG]
      exact integral_nonneg fun x => add_nonneg (mul_nonneg hc₁ (euclideanSq_nonneg _))
        (mul_nonneg hc₂ (euclideanSq_nonneg _))
  rw [integral_add ((hint hh₁).const_mul c₁) ((hint hh₂).const_mul c₂), integral_const_mul,
    integral_const_mul] at hmono
  have h := mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (measureReal_nonneg (μ := volume) (s := U)))
  nlinarith [h]

/-- The vector `Ĥ⁻¹(U)` norm is at most `d |U|^{1/d}` times the normalized `L²(U)` norm. -/
theorem vectorHatNegativeSobolevNorm_le_dim_mul_rms {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {F : Vec d → Vec d}
    (hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) :
    vectorHatNegativeSobolevNorm U F ≤
      ENNReal.ofReal (d * (volume U).toReal ^ ((1 : ℝ) / d) * vectorRms volume U F) := by
  have hV : 0 ≤ (volume U).toReal ^ ((1 : ℝ) / d) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  unfold vectorHatNegativeSobolevNorm
  calc ∑ j : Fin d, hatNegativeSobolevNorm U (fun x => F x j)
      ≤ ∑ _j : Fin d, ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d) *
          vectorRms volume U F) := Finset.sum_le_sum fun j _ =>
        (hatNegativeSobolevNorm_le_rms hU0 hUt (hF j)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (scalarRms_apply_le_vectorRms hUt hU0 hF j) hV))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
        congr 1
        ring

/-- **The energy bound for the sum of the three squared terms of (10.73)**: for `u^ε - u` in
`H¹₀(U)`, `U ⊆ □_0`, and gradients and fluxes bounded by `|b ξ| ≤ Λ |ξ|`, `|A ξ| ≤ Λ |ξ|`, the
sum of the three squared terms is at most `M B²` if `‖∇u^ε‖_{L̲²(U)}, ‖∇u‖_{L̲²(U)} ≤ B`, with
`M = 4 C_P + 4 (d |U|^{1/d})² (1 + Λ²)`. -/
theorem sum_sq_le_of_energy_bound [NeZero d] {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) (hUcube : U ⊆ cube 0 1) (b : GeneralCoefficientField d Λ) (A : Mat d)
    (hA : ∀ ξ, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ) {uε u : Vec d → ℝ}
    {gε g : Vec d → Vec d} (hε : H1 U uε gε) (h : H1 U u g)
    (hdiff : H01 U (fun x => uε x - u x) (fun x => gε x - g x)) {B : ℝ}
    (hgε : vectorRms volume U gε ≤ B) (hg : vectorRms volume U g ≤ B) :
    ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
        vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 +
        vectorHatNegativeSobolevNorm U (fun x => (b x).mulVec (gε x) - A.mulVec (g x)) ^ 2 ≤
      ENNReal.ofReal ((4 * testPoincareConstant d +
        4 * ((d : ℝ) * (volume U).toReal ^ ((1 : ℝ) / d)) ^ 2 * (1 + Λ ^ 2)) * B ^ 2) := by
  have hgε2 : ∀ i, MemLp (fun x => gε x i) 2 (volume.restrict U) := fun i => hε.2.1.eval i
  have hg2 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => h.2.1.eval i
  have hdf2 : ∀ i, MemLp (fun x => (gε x - g x) i) 2 (volume.restrict U) := fun i =>
    hdiff.2.1.eval i
  have hAg : ∀ i, MemLp (fun x => (A.mulVec (g x)) i) 2 (volume.restrict U) := fun i => by
    have e : (fun x => (A.mulVec (g x)) i) = fun x => ∑ j, A i j * g x j := by
      funext x
      simp [Matrix.mulVec, dotProduct]
    rw [e]
    exact memLp_finsetSum _ fun j _ => (hg2 j).const_mul (A i j)
  have hfl2 : ∀ i, MemLp (fun x => ((b x).mulVec (gε x) - A.mulVec (g x)) i) 2
      (volume.restrict U) := fun i =>
    (memLp_generalCoefficient_mulVec_apply b hε.2.1 i).sub (hAg i)
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hgε
  have hgε' : vectorRms volume U gε ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgε 2
  have hg' : vectorRms volume U g ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg 2
  -- the difference of the gradients
  have hR1 : vectorRms volume U (fun x => gε x - g x) ^ 2 ≤ 4 * B ^ 2 := by
    have := vectorRms_sq_le_of_pointwise hUt hgε2 hg2 (c₁ := 2) (c₂ := 2) (by norm_num)
      (by norm_num) (G := fun x => gε x - g x) fun x => euclideanSq_sub_le_two_mul_add _ _
    linarith
  -- the difference of the fluxes
  have hR2 : vectorRms volume U (fun x => (b x).mulVec (gε x) - A.mulVec (g x)) ^ 2 ≤
      4 * Λ ^ 2 * B ^ 2 := by
    have hpt : ∀ x, euclideanSq ((b x).mulVec (gε x) - A.mulVec (g x)) ≤
        (2 * Λ ^ 2) * euclideanSq (gε x) + (2 * Λ ^ 2) * euclideanSq (g x) := fun x => by
      have h1 := euclideanSq_sub_le_two_mul_add ((b x).mulVec (gε x)) (A.mulVec (g x))
      have h2 := b.euclideanSq_mulVec_le x (gε x)
      have h3 : euclideanSq (A.mulVec (g x)) ≤ Λ ^ 2 * euclideanSq (g x) := by
        rw [← euclideanNorm_mul_self, ← euclideanNorm_mul_self (g x)]
        calc euclideanNorm (A.mulVec (g x)) * euclideanNorm (A.mulVec (g x))
            ≤ (Λ * euclideanNorm (g x)) * (Λ * euclideanNorm (g x)) :=
              mul_self_le_mul_self (euclideanNorm_nonneg _) (hA _)
          _ = Λ ^ 2 * (euclideanNorm (g x) * euclideanNorm (g x)) := by ring
      linarith
    have := vectorRms_sq_le_of_pointwise hUt hgε2 hg2 (by positivity) (by positivity)
      (G := fun x => (b x).mulVec (gε x) - A.mulVec (g x)) hpt
    have h2Λ : 0 ≤ 2 * Λ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hgε' h2Λ, mul_le_mul_of_nonneg_left hg' h2Λ]
  -- the three terms
  have hCP0 : 0 ≤ testPoincareConstant d := testPoincareConstant_nonneg d
  have hP := setIntegral_sq_le_of_H01 (0 : Vec d) one_pos hUcube hdiff
  rw [one_pow, mul_one] at hP
  have hT1 := scalarRms_le_of_setIntegral_sq_le hCP0 hP
  have hT1' : scalarRms volume U (fun x => uε x - u x) ^ 2 ≤
      testPoincareConstant d * (4 * B ^ 2) := by
    calc scalarRms volume U (fun x => uε x - u x) ^ 2
        ≤ (Real.sqrt (testPoincareConstant d) *
            vectorRms volume U (fun x => gε x - g x)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hT1 2
      _ = testPoincareConstant d * vectorRms volume U (fun x => gε x - g x) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hCP0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hR1 hCP0
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (d : ℝ) * (volume U).toReal ^ ((1 : ℝ) / d) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact mul_nonneg (Nat.cast_nonneg d) (Real.rpow_nonneg
    ENNReal.toReal_nonneg _)
  have hT2 : vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 ≤
      ENNReal.ofReal (D ^ 2 * (4 * B ^ 2)) := by
    have h := vectorHatNegativeSobolevNorm_le_dim_mul_rms hU0 hUt hdf2
    rw [← hD] at h
    calc _ ≤ ENNReal.ofReal (D * vectorRms volume U (fun x => gε x - g x)) ^ 2 :=
          pow_le_pow_left₀ zero_le h 2
      _ = ENNReal.ofReal ((D * vectorRms volume U (fun x => gε x - g x)) ^ 2) :=
          (ENNReal.ofReal_pow (mul_nonneg hD0 (Real.sqrt_nonneg _)) 2).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hR1 (sq_nonneg D))
  have hT3 : vectorHatNegativeSobolevNorm U (fun x => (b x).mulVec (gε x) - A.mulVec (g x)) ^ 2 ≤
      ENNReal.ofReal (D ^ 2 * (4 * Λ ^ 2 * B ^ 2)) := by
    have h := vectorHatNegativeSobolevNorm_le_dim_mul_rms hU0 hUt hfl2
    rw [← hD] at h
    calc _ ≤ ENNReal.ofReal (D * vectorRms volume U
          (fun x => (b x).mulVec (gε x) - A.mulVec (g x))) ^ 2 :=
          pow_le_pow_left₀ zero_le h 2
      _ = ENNReal.ofReal ((D * vectorRms volume U
          (fun x => (b x).mulVec (gε x) - A.mulVec (g x))) ^ 2) :=
          (ENNReal.ofReal_pow (mul_nonneg hD0 (Real.sqrt_nonneg _)) 2).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hR2 (sq_nonneg D))
  have hT1e : ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 ≤
      ENNReal.ofReal (testPoincareConstant d * (4 * B ^ 2)) := by
    rw [← ENNReal.ofReal_pow (show 0 ≤ scalarRms volume U (fun x => uε x - u x) from
      Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hT1'
  calc _ ≤ ENNReal.ofReal (testPoincareConstant d * (4 * B ^ 2)) +
        ENNReal.ofReal (D ^ 2 * (4 * B ^ 2)) + ENNReal.ofReal (D ^ 2 * (4 * Λ ^ 2 * B ^ 2)) :=
        add_le_add (add_le_add hT1e hT2) hT3
    _ = ENNReal.ofReal (testPoincareConstant d * (4 * B ^ 2) + D ^ 2 * (4 * B ^ 2) +
          D ^ 2 * (4 * Λ ^ 2 * B ^ 2)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = _ := by
        rw [hD]
        congr 1
        ring

/-- `min(x, y) ≤ √(x y)` for `x, y ≥ 0`, in the form: if `z ≥ 0` and `√(x y) ≤ z` then one of
`x, y` is at most `z`. -/
theorem le_sqrt_mul_of_le_left {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ≤ Real.sqrt (x * y) := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (x * y) := Real.sqrt_le_sqrt (by nlinarith)

/-- **The deterministic Dirichlet bound of Theorem 10.20**: for `d ≥ 2`, a Lipschitz domain
`U ⊆ □_0` and `δ > 0` there are `β₁ ∈ (0, 1]` and `K ≥ 0` such that for every law, every matrix
`ā` of Lemma 10.17, every field `a`, every `ε ∈ (0, 1]`, every choice of correctors
`φ_k, Dφ_k ∈ H¹(□_{m(ε)})` with `∇·(a(e_k + Dφ_k)) = 0` weakly, every `w ≥ 0` with
`E'(ε)^{1/2} ≤ w`, every `f ∈ W^{1,2+δ}(U)`, every pair of solutions `u^ε, u ∈ f + H¹₀(U)` and
every `r ∈ (0, 1)`, the sum of the three squared terms of (10.73) is at most
`‖∇f‖²_{L̲^{2+δ}(U)} K (r^{β₁} + r^{-2-d/2} w)`. -/
theorem exists_dirichlet_bound_general (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hU : U ⊆ triadicCube d 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β₁ K : ℝ, 0 < β₁ ∧ β₁ ≤ 1 ∧ 0 ≤ K ∧
      ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ abar : Mat d, IsEffectiveMatrix P abar →
      ∀ (a : GeneralCoefficientField d Λ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d),
      (∀ k, H1 (triadicCube d (triadicScale ε)) (φ k) (Dφ k)) →
      (∀ k, HasWeakDivergence (triadicCube d (triadicScale ε))
        (fun x => (a x).mulVec (unitVector k + Dφ k x)) (fun _ => 0)) →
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
          ENNReal.ofReal (K * (r ^ β₁ + r ^ (-(2 + (d : ℝ) / 2)) * w)) := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨C₁₇, hC₁₇, hbd⟩ := exists_effectiveMatrix_bounds d Λ
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : ℝ, Λ' = max Λ C₁₇ := ⟨_, rfl⟩
  have hΛΛ' : Λ ≤ Λ' := hΛ' ▸ le_max_left _ _
  have hC₁₇Λ' : C₁₇ ≤ Λ' := hΛ' ▸ le_max_right _ _
  have hΛ'1 : 1 ≤ Λ' := hΛ.trans hΛΛ'
  obtain ⟨β, C, Ce, hβ, hC, hCe, h117⟩ :=
    exists_twoScale_estimate_general_of_isLipschitzDomain hd hΛ'1 hUL hU hδ
  have hU0 : volume U ≠ 0 := hUL.1.measure_ne_zero volume hUL.2.1.nonempty
  have hUt : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_triadicCube_ne_top d 0) (measure_mono hU)
  have hUcube := subset_cube_of_subset_triadicCube_zero hU
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (4 * testPoincareConstant d +
      4 * ((d : ℝ) * (volume U).toReal ^ ((1 : ℝ) / d)) ^ 2 * (1 + Λ' ^ 2)) * Ce ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    have := testPoincareConstant_nonneg d
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * Real.sqrt (3 * M) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact mul_nonneg hC (Real.sqrt_nonneg _)
  have hK2 : K ^ 2 = C ^ 2 * (3 * M) := by
    rw [hK, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨min β 1, K, lt_min hβ one_pos, min_le_right _ _, hK0, ?_⟩
  intro P hP abar hrep a ε hε hε1 φ Dφ hH1 hdiv w hw hE f F hf uε u gε g h1 h2 h3 h4 r hr0 hr1
  obtain ⟨hA, hB⟩ := hbd P hP abar hrep
  have hAΛ : ∀ ξ, euclideanNorm (abar.mulVec ξ) ≤ Λ' * euclideanNorm ξ := fun ξ =>
    (hB ξ).trans (mul_le_mul_of_nonneg_right hC₁₇Λ' (euclideanNorm_nonneg ξ))
  have hεne : ε ≠ 0 := hε.ne'
  obtain ⟨-, hF0, hH1ε, hH1u, hS1, hS2, hS3, hRε, hRu⟩ :=
    h117 (a.relaxEllipticity hΛΛ') abar hA hAΛ ε hε hε1 φ Dφ hH1 hdiv f F hf uε u gε g h1 h2 h3 h4
      r hr0 hr1
  have hEeq : generalTwoScaleDeviation (a.relaxEllipticity hΛΛ') abar ε φ Dφ =
      generalTwoScaleDeviation a abar ε φ Dφ := rfl
  rw [hEeq] at hS1 hS2 hS3
  have hdiff : H01 U (fun x => uε x - u x) (fun x => gε x - g x) :=
    (h1.sub h3).congr (fun x => sub_sub_sub_cancel_right _ _ _)
      (fun x => sub_sub_sub_cancel_right _ _ _)
  -- the deterministic bound
  have hdet := sum_sq_le_of_energy_bound hU0 hUt hUcube
    (rescaledGeneralCoefficientField (a.relaxEllipticity hΛΛ') hεne) abar hAΛ hH1ε hH1u hdiff hRε
    hRu
  -- the norm of `∇f`
  obtain ⟨Fq, hFq⟩ : ∃ Fq : ℝ,
      Fq = (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal :=
    ⟨_, rfl⟩
  have hFq0 : 0 ≤ Fq := by rw [hFq]; exact ENNReal.toReal_nonneg
  have hFe : PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) =
      ENNReal.ofReal Fq := by
    rw [hFq, ENNReal.ofReal_toReal hF0]
  rw [← hFq] at hS1 hS2 hS3 hRε hRu
  rw [hFe]
  -- `E'^{1/2} ≤ w`
  have hw' : (generalTwoScaleDeviation a abar ε φ Dφ ^ (1 / 2 : ℝ)).toReal ≤ w :=
    ENNReal.toReal_le_of_le_ofReal hw hE
  have hR0 : 0 ≤ r ^ (-(2 + (d : ℝ) / 2)) := Real.rpow_nonneg hr0.le _
  have hrβ0 : 0 ≤ r ^ β := Real.rpow_nonneg hr0.le _
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = r ^ β + r ^ (-(2 + (d : ℝ) / 2)) * w := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hZ' : r ^ β + r ^ (-(2 + (d : ℝ) / 2)) *
      (generalTwoScaleDeviation a abar ε φ Dφ ^ (1 / 2 : ℝ)).toReal ≤ Z := by
    rw [hZ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hw' hR0)
  have hQ : ∀ t : ℝ, t ≤ C * (Fq * (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) *
      (generalTwoScaleDeviation a abar ε φ Dφ ^ (1 / 2 : ℝ)).toReal)) → t ≤ C * (Fq * Z) :=
    fun t ht => ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ' hFq0) hC)
  have hQ0 : 0 ≤ C * (Fq * Z) := by positivity
  have hT1 : ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ≤
      ENNReal.ofReal (C * (Fq * Z)) := ENNReal.ofReal_le_ofReal (hQ _ hS1)
  have hT2 := hS2.trans (ENNReal.ofReal_le_ofReal (hQ _ le_rfl))
  have hT3 := hS3.trans (ENNReal.ofReal_le_ofReal (hQ _ le_rfl))
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = C * (Fq * Z) := ⟨_, rfl⟩
  rw [← hQdef] at hT1 hT2 hT3 hQ0
  -- the bound by the two-scale estimate
  have h3Q : ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
        vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 +
        vectorHatNegativeSobolevNorm U
          (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - abar.mulVec (g x)) ^ 2 ≤
      ENNReal.ofReal (3 * Q ^ 2) := by
    calc _ ≤ ENNReal.ofReal Q ^ 2 + ENNReal.ofReal Q ^ 2 + ENNReal.ofReal Q ^ 2 :=
          add_le_add (add_le_add (pow_le_pow_left₀ zero_le hT1 2)
            (pow_le_pow_left₀ zero_le hT2 2)) (pow_le_pow_left₀ zero_le hT3 2)
      _ = ENNReal.ofReal (3 * Q ^ 2) := by
          rw [← ENNReal.ofReal_pow hQ0, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  -- the bound by the energy estimates
  have hdet' : ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
        vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 +
        vectorHatNegativeSobolevNorm U
          (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - abar.mulVec (g x)) ^ 2 ≤
      ENNReal.ofReal (M * Fq ^ 2) := by
    refine hdet.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hM, hFq]
    ring
  have hxy : 3 * Q ^ 2 * (M * Fq ^ 2) = (K * Z * Fq ^ 2) ^ 2 := by
    calc 3 * Q ^ 2 * (M * Fq ^ 2) = C ^ 2 * (3 * M) * Z ^ 2 * (Fq ^ 2) ^ 2 := by
          rw [hQdef]; ring
      _ = (K * Z * Fq ^ 2) ^ 2 := by rw [← hK2]; ring
  have hsq : Real.sqrt (3 * Q ^ 2 * (M * Fq ^ 2)) = K * Z * Fq ^ 2 := by
    rw [hxy]
    exact Real.sqrt_sq (by positivity)
  have hsq' : Real.sqrt ((M * Fq ^ 2) * (3 * Q ^ 2)) = K * Z * Fq ^ 2 := by
    rw [mul_comm (M * Fq ^ 2) (3 * Q ^ 2)]
    exact hsq
  have hfinal : ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
        vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 +
        vectorHatNegativeSobolevNorm U
          (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - abar.mulVec (g x)) ^ 2 ≤
      ENNReal.ofReal (K * Z * Fq ^ 2) := by
    by_cases hxy' : 3 * Q ^ 2 ≤ M * Fq ^ 2
    · refine h3Q.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← hsq]
      exact le_sqrt_mul_of_le_left (by positivity) hxy'
    · refine hdet'.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← hsq']
      exact le_sqrt_mul_of_le_left (by positivity) (not_le.1 hxy').le
  rw [← ENNReal.ofReal_pow hFq0, ← ENNReal.ofReal_mul (sq_nonneg Fq)]
  refine hfinal.trans (ENNReal.ofReal_le_ofReal ?_)
  have hrb : r ^ β ≤ r ^ (min β 1) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (min_le_left _ _)
  calc K * Z * Fq ^ 2 = Fq ^ 2 * (K * Z) := by ring
    _ ≤ Fq ^ 2 * (K * (r ^ (min β 1) + r ^ (-(2 + (d : ℝ) / 2)) * w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by rw [hZ]; linarith) hK0)
          (sq_nonneg _)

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
