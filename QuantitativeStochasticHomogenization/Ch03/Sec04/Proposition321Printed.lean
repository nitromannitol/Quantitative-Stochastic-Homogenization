import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma322
import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRate

/-!
# Proposition 3.21 by the printed proof, first part

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 3.21 (AKM 7184-7203): Lemma 3.22 with `β = 2d`, `ψ(x) = exp(−|x|²/4)`, and
Lemma 3.17 (3.85) under the `t`-integral.

* `p321Gauss`, `heatKernel_eq_p321Gauss`: the mask `Φ_{c,r}` is `(4π)^{-d/2} r^{-d} ψ_b(x/r)` with
  `ψ_b(y) = exp(−|y − b|²/4)`, `b = c/r` (the printed `ψ` is `ψ_0`).
* `p321_lintegral_le`: the printed computation
  `r^{-1} ∫₁^∞ t^{-d-1} (tr)^{1−δ} dt/t ≤ C r^{-δ}` (AKM 7193-7196).
* `p321_pairing_le`: Lemma 3.22 at `k = 1`, `β = 2d`, followed by that computation: if
  `‖f‖_{W̲^{-1,p}(B_{tr})} ≤ K (tr)^{1−γ}` for `t > 1`, then
  `|∫ f r^{-d} ψ(·/r)| ≤ C A K/(d + γ) r^{-γ}` (AKM 7189-7197).
* `p321_homogenized_eq_homogenizedMatrix`: the matrix `ā` of the data `S` is the matrix of
  Definition 1.2 (fill: both are given by the limit (1.22)).
* `p321_add_linearize_grad_eq`: `e + ∇φ_e` for `S.linearize` is the corrected field of `S`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The Gaussian of the printed proof -/

/-- The Gaussian `ψ_b(y) = exp(−|y − b|²/4)`; the printed `ψ` (AKM 7187) is `ψ_0`. -/
def p321Gauss (b y : Vec d) : ℝ := Real.exp (-(euclideanSq (y - b)) / 4)

/-- The mask `Φ_{c,r}` in terms of the printed `ψ`: `Φ_{c,r}(x) = (4π)^{-d/2} r^{-d} ψ_b(x/r)`,
`b = c/r`. -/
theorem heatKernel_eq_p321Gauss (c : Vec d) {r : ℝ} (hr : 0 < r) (x : Vec d) :
    heatKernel c r x =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ (-(d : ℝ)) * p321Gauss (r⁻¹ • c) (r⁻¹ • x)) := by
  unfold heatKernel euclideanHeatKernel p321Gauss
  have hsq : euclideanSq (r⁻¹ • x - r⁻¹ • c) = (r ^ 2)⁻¹ * euclideanSq (x - c) := by
    rw [← smul_sub]
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsq, Real.mul_rpow (by positivity) (sq_nonneg r)]
  have hpow : (r ^ 2) ^ (-(d : ℝ) / 2) = r ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  rw [hpow]
  have hexp : -euclideanSq (x - c) / (4 * r ^ 2) = -((r ^ 2)⁻¹ * euclideanSq (x - c)) / 4 := by
    ring
  rw [hexp]
  ring

/-! ## The printed computation under the `t`-integral -/

/-- The printed computation of AKM 7193-7196 (fill: the integral of a power):
if `N(t) ≤ K (tr)^{1−γ}` for `t > 1`, then
`∫₁^∞ t^{D−β−k} N(t) dt/t ≤ K r^{1−γ} / (β + k + γ − D − 1)`. -/
theorem p321_lintegral_le {D β k K γ r : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (hconv : D - β - k + 1 - γ < 0) {N : ℝ → ℝ≥0∞}
    (hN : ∀ t : ℝ, 1 < t → N t ≤ ENNReal.ofReal (K * (t * r) ^ (1 - γ))) :
    ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (D - β - k) / t) * N t ≤
      ENNReal.ofReal (K * r ^ (1 - γ) / (β + k + γ - D - 1)) := by
  have ha1 : D - β - k - γ < -1 := by linarith
  have hpt : ∀ t ∈ Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (D - β - k) / t) * N t ≤
      ENNReal.ofReal (K * r ^ (1 - γ) * t ^ (D - β - k - γ)) := by
    intro t ht
    have ht0 : 0 < t := lt_trans one_pos ht
    calc ENNReal.ofReal (t ^ (D - β - k) / t) * N t
        ≤ ENNReal.ofReal (t ^ (D - β - k) / t) * ENNReal.ofReal (K * (t * r) ^ (1 - γ)) := by
          gcongr
          exact hN t ht
      _ = ENNReal.ofReal (t ^ (D - β - k) / t * (K * (t * r) ^ (1 - γ))) :=
          (ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ht0.le _) ht0.le)).symm
      _ = ENNReal.ofReal (K * r ^ (1 - γ) * t ^ (D - β - k - γ)) := by
          congr 1
          rw [Real.mul_rpow ht0.le hr.le, div_eq_mul_inv, ← Real.rpow_neg_one t]
          have e : t ^ (D - β - k - γ) = t ^ (D - β - k) * t ^ (-1 : ℝ) * t ^ (1 - γ) := by
            rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
            congr 1
            ring
          rw [e]
          ring
  have hint : IntegrableOn (fun t : ℝ => K * r ^ (1 - γ) * t ^ (D - β - k - γ)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha1 one_pos).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))]
      fun t : ℝ => K * r ^ (1 - γ) * t ^ (D - β - k - γ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg (lt_trans one_pos ht).le _)
  have h1 : D - β - k - γ + 1 ≠ 0 := by linarith
  have h2 : β + k + γ - D - 1 ≠ 0 := by linarith
  calc _ ≤ ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (K * r ^ (1 - γ) * t ^ (D - β - k - γ)) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (∫ t in Set.Ioi (1 : ℝ), K * r ^ (1 - γ) * t ^ (D - β - k - γ)) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = _ := by
        congr 1
        rw [integral_const_mul, integral_Ioi_rpow_of_lt ha1 one_pos, Real.one_rpow]
        field_simp
        ring

/-- **Lemma 3.22 at `k = 1`, `β = 2d`, with the printed computation** (AKM 7186-7197): under
(3.104) for `ψ` with constant `A`, if
`‖f‖_{W̲^{-1,p}(B_{tr})} ≤ K (tr)^{1−γ}` for every `t > 1`, then
`|∫ f r^{-d} ψ(·/r)| ≤ C A K/(d + γ) r^{-γ}`. The printed `k = 2` is not used (ruling qa-228,
item 2). -/
theorem p321_pairing_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∀ r A K γ : ℝ, 0 < r → 0 < A → 0 ≤ K → 0 < γ →
      ∀ ψ f : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        sobolevTestNormK 1 p.conjExponent (ball 0 1) ψ +
            ⨆ t ∈ Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (2 * (d : ℝ) + ((1 : ℕ) : ℝ))) *
              sobolevTestNormK 1 p.conjExponent (ball 0 (2 * t) \ ball 0 t) ψ ≤
          ENNReal.ofReal A →
        Integrable (fun x => f x * ψ (r⁻¹ • x)) →
        (∀ t : ℝ, 1 < t →
          negativeSobolevNormK 1 p (ball 0 (t * r)) f ≤ ENNReal.ofReal (K * (t * r) ^ (1 - γ))) →
        |∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x))| ≤ C * A * K / ((d : ℝ) + γ) * r ^ (-γ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨C, hC, h⟩ := lemma_3_22 hd 1 (β := 2 * (d : ℝ)) (by linarith)
  refine ⟨C, hC, fun p hp r A K γ hr hA hK hγ ψ f hψ hψA hint hN => ?_⟩
  have h1 := h p hp r A hr hA ψ f hψ hψA hint
  have h2 := p321_lintegral_le (D := (d : ℝ)) (β := 2 * (d : ℝ)) (k := ((1 : ℕ) : ℝ))
    (N := fun t => negativeSobolevNormK 1 p (ball 0 (t * r)) f) hK hr
    (by push_cast; linarith) hN
  have hc0 : 0 ≤ C * A * r ^ (-((1 : ℕ) : ℝ)) :=
    mul_nonneg (mul_nonneg hC.le hA.le) (Real.rpow_nonneg hr.le _)
  have hden : 2 * (d : ℝ) + ((1 : ℕ) : ℝ) + γ - d - 1 = d + γ := by
    push_cast
    ring
  have hq0 : 0 ≤ K * r ^ (1 - γ) / (2 * (d : ℝ) + ((1 : ℕ) : ℝ) + γ - d - 1) := by
    rw [hden]
    exact div_nonneg (mul_nonneg hK (Real.rpow_nonneg hr.le _)) (by linarith)
  have h3 : ENNReal.ofReal |∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x))| ≤
      ENNReal.ofReal (C * A * r ^ (-((1 : ℕ) : ℝ))) *
        ENNReal.ofReal (K * r ^ (1 - γ) / (2 * (d : ℝ) + ((1 : ℕ) : ℝ) + γ - d - 1)) :=
    h1.trans (by gcongr)
  rw [← ENNReal.ofReal_mul hc0] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 hq0)).mp h3
  have hr' : r ^ (-((1 : ℕ) : ℝ)) * r ^ (1 - γ) = r ^ (-γ) := by
    rw [← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  refine h4.trans (le_of_eq ?_)
  rw [hden, ← hr']
  ring

/-! ## The matrix `ā` and the corrected fields -/

/-- Two symmetric matrices with the same quadratic form are equal. -/
theorem p321_eq_of_dot_mulVec_eq {M N : Mat d} (hM : M.transpose = M) (hN : N.transpose = N)
    (h : ∀ v : Vec d, dot v (M.mulVec v) = dot v (N.mulVec v)) : M = N := by
  ext i j
  have expand : ∀ A : Mat d,
      dot (unitVector i + unitVector j) (A.mulVec (unitVector i + unitVector j)) =
        dot (unitVector i) (A.mulVec (unitVector i)) + A i j + A j i +
          dot (unitVector j) (A.mulVec (unitVector j)) := by
    intro A
    have e1 : dot (unitVector i) (A.mulVec (unitVector j)) = A i j := by
      simp [dot, Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]
    have e2 : dot (unitVector j) (A.mulVec (unitVector i)) = A j i := by
      simp [dot, Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]
    rw [← e1, ← e2]
    simp only [dot, Matrix.mulVec_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  have h1 := h (unitVector i + unitVector j)
  have h2 := h (unitVector i)
  have h3 := h (unitVector j)
  rw [expand M, expand N] at h1
  have hMs : M j i = M i j := by
    have := congrFun (congrFun hM i) j
    rwa [Matrix.transpose_apply] at this
  have hNs : N j i = N i j := by
    have := congrFun (congrFun hN i) j
    rwa [Matrix.transpose_apply] at this
  linarith

/-- The matrix `ā` of the data `S` is the homogenized matrix of Definition 1.2 (fill: the limit
(1.22) of `E[μ(□_n, e)]` is `½ e·S.ā e` by `variational_limit` and `½ e·āe` by Definition 1.2). -/
theorem p321_homogenized_eq_homogenizedMatrix {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 0 ≤ Λ) (S : HomogenizationData P) :
    S.homogenized = homogenizedMatrix P := by
  have hq : ∀ v : Vec d,
      dot v (S.homogenized.mulVec v) = dot v ((homogenizedMatrix P).mulVec v) := by
    intro v
    have h1 := S.variational_limit v
    have h2 := tendsto_expectedDirichletEnergy hP hΛ v
    have h3 := tendsto_nhds_unique h1 h2
    rw [limitDirichletEnergy_eq_homogenizedMatrix hP hΛ v] at h3
    linarith
  exact p321_eq_of_dot_mulVec_eq S.symmetric (homogenizedMatrix_transpose hP hΛ) hq

/-- `e + ∇φ_e` for the data `S.linearize` of Lemma 3.17 is the corrected field `G e` of `S`. -/
theorem p321_add_linearize_grad_eq {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (a : CoefficientField d Λ) (x : Vec d) :
    e + (S.linearize.corrector e).grad a x = correctedField S a e x := by
  simp only [correctedField, correctedCoordinate, smul_add, Finset.sum_add_distrib,
    sum_smul_unitVector_eq, HomogenizationData.linearize_grad]

end QSH
