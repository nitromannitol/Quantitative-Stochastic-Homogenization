import QuantitativeStochasticHomogenization.Ch10.Sec04.CorrectorAlgebra
import QuantitativeStochasticHomogenization.Ch10.Sec04.Proposition1019
import QuantitativeStochasticHomogenization.Ch10.Sec04.EffectiveMatrix
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113

/-!
# Section 10.4: the correctors `φ_{e,n}`, (10.63)-(10.70)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.4, (10.63)-(10.70).

For `d ≥ 2`, the exponent `α` of `proposition_10_19` and every `s ∈ (0, d)` there is `C` such that,
for every law `P` with `GeneralLawHypotheses P`, every matrix `ā` with `IsEffectiveMatrix P ā` and
every `m`, there is a random variable `Y_m ≥ 0` with `Y_m = O₁(C 3^{m - ms})` such that for every
field `a` and every `k` there are `φ_k, Dφ_k ∈ H¹(□_m)` with `∇·(a(e_k + Dφ_k)) = 0` weakly in
`□_m`, `φ_k` of mean zero on `□_m`, and
`‖Dφ_k‖_{Ĥ⁻¹(□_m)} + ‖a(e_k + Dφ_k) - ā e_k‖_{Ĥ⁻¹(□_m)} ≤ C 3^{m - mα(d-s)} + C Y_m(a)` (10.69),
`‖φ_k‖_{L̲²(□_m)} ≤ C 3^{m - mα(d-s)} + C Y_m(a)` (10.70).

The proof is the book's: the maximizer `S = S(·, □_m, X_e/K, 0)` with `X_e = -(e, ā e)` and
`K = 2(1 + C₁₇)` (`X_e/K ∈ B₁`), `G = ½(π₁S + π₂AS)`, `aG = ½(π₂S + π₁AS)`
(`exists_corrector_of_responseField`), `Dφ = K G - e`, and Proposition 10.19 with the limits
`S(X_e/K, 0) = (e, ā e)/K` and `Ā S(X_e/K, 0) = (ā e, e)/K` (`blockMatVecMul_effective_eq`). The
corrector is built on `□_m` itself, not on `□_{n+1}`; Proposition 10.19 holds on every `□_m`.

The `Ĥ⁻¹(□_m)` norms are the (unnormalized) norms of `vectorHatNegativeSobolevNorm`, of order
`3^m` for a bounded field, as in `proposition_10_19_statement`.
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec blockMatVecMul blockMatVecMul_smul)

variable {d : ℕ} {Λ : ℝ}

/-- For `X* = 0` the constant `S(X, 0)` of Section 10.4 is `-X`. -/
theorem effectiveMeanVec_zero_right (P : Measure (GeneralCoefficientField d Λ)) (X : BlockVec d) :
    effectiveMeanVec P X 0 = -X := by
  have h0 : blockMatVecMul (_root_.Homogenization.Book.Ch02.blockMatInv (effectiveBlockMatrix P))
      (0 : BlockVec d) = 0 := by
    simpa using _root_.Homogenization.blockMatVecMul_smul
      (_root_.Homogenization.Book.Ch02.blockMatInv (effectiveBlockMatrix P)) 0 (0 : BlockVec d)
  unfold effectiveMeanVec
  rw [h0, zero_sub]

/-- **The correctors `φ_{e,n}`, (10.63)-(10.70)**, for `e = e_k`; see the module docstring. -/
theorem exists_correctors (hd : 2 ≤ d) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / d ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ abar : Mat d, IsEffectiveMatrix P abar → ∀ m : ℕ,
      ∃ Y : GeneralCoefficientField d Λ → ℝ,
        OsBound P Y 1 (C * (3 : ℝ) ^ ((m : ℝ) - m * s)) ∧ (∀ a, 0 ≤ Y a) ∧
        ∀ a : GeneralCoefficientField d Λ, ∀ k : Fin d,
          ∃ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d), H1 (triadicCube d m) φ Dφ ∧
            HasWeakDivergence (triadicCube d m)
              (fun x => (a x).mulVec (unitVector k + Dφ x)) (fun _ => 0) ∧
            (⨍ x in triadicCube d m, φ x) = 0 ∧
            vectorHatNegativeSobolevNorm (triadicCube d m) Dφ +
                vectorHatNegativeSobolevNorm (triadicCube d m)
                  (fun x => (a x).mulVec (unitVector k + Dφ x) - abar.mulVec (unitVector k)) ≤
              ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + C * Y a) ∧
            ENNReal.ofReal (scalarRms volume (triadicCube d m) φ) ≤
              ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + C * Y a) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨α, hα0, hα1, hP⟩ := proposition_10_19 d Λ hd
  obtain ⟨C₁₇, hC₁₇, hbd⟩ := exists_effectiveMatrix_bounds d Λ
  obtain ⟨C₁₃, hC₁₃, h113⟩ := lemma_1_13 (d := d)
  refine ⟨α, hα0, hα1, fun s hs hsd => ?_⟩
  obtain ⟨C₀, hC₀, hP'⟩ := hP s hs hsd
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = (1 + C₁₃) * (1 + C₁₇) * (C₀ + 1) := ⟨_, rfl⟩
  have hq0 : 0 < 1 + C₁₇ := by linarith
  have hCf0 : 0 < Cf := by rw [hCf]; positivity
  have hc1 : (1 + C₁₇) ≤ Cf := by
    rw [hCf]; nlinarith [mul_nonneg hC₁₃ hq0.le, mul_nonneg (mul_nonneg hC₁₃ hq0.le) hC₀.le,
      mul_nonneg hq0.le hC₀.le]
  have hc0 : (1 + C₁₇) * C₀ ≤ Cf := by
    rw [hCf]; nlinarith [mul_nonneg hC₁₃ hq0.le, mul_nonneg (mul_nonneg hC₁₃ hq0.le) hC₀.le,
      mul_nonneg hq0.le hC₀.le]
  have hc3 : C₁₃ * (1 + C₁₇) ≤ Cf := by
    rw [hCf]; nlinarith [mul_nonneg hC₁₃ hq0.le, mul_nonneg (mul_nonneg hC₁₃ hq0.le) hC₀.le,
      mul_nonneg hq0.le hC₀.le]
  have hc2 : C₁₃ * ((1 + C₁₇) * C₀) ≤ Cf := by
    rw [hCf]; nlinarith [mul_nonneg hC₁₃ hq0.le, mul_nonneg (mul_nonneg hC₁₃ hq0.le) hC₀.le,
      mul_nonneg hq0.le hC₀.le]
  refine ⟨Cf, hCf0, fun P hP abar hrep m => ?_⟩
  obtain ⟨Y₀, hY₀, hmain⟩ := hP' P hP m
  have hT : (0 : ℝ) < (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) := by positivity
  have hC₀Cf : C₀ ≤ Cf := by
    rw [hCf]; nlinarith [mul_nonneg hC₁₃ hq0.le, mul_nonneg (mul_nonneg hC₁₃ hq0.le) hC₀.le,
      mul_nonneg hq0.le hC₀.le]
  refine ⟨fun a => max (Y₀ a) 0, ?_, fun a => le_max_right _ _, fun a k => ?_⟩
  · exact hY₀.max_zero_right.mono_scale
      (mul_le_mul_of_nonneg_right hC₀Cf (by positivity))
  have key : ∀ e : Vec d, euclideanSq e = 1 → ∃ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d),
      H1 (triadicCube d m) φ Dφ ∧
      HasWeakDivergence (triadicCube d m) (fun x => (a x).mulVec (e + Dφ x)) (fun _ => 0) ∧
      (⨍ x in triadicCube d m, φ x) = 0 ∧
      vectorHatNegativeSobolevNorm (triadicCube d m) Dφ +
          vectorHatNegativeSobolevNorm (triadicCube d m)
            (fun x => (a x).mulVec (e + Dφ x) - abar.mulVec e) ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Cf * max (Y₀ a) 0) ∧
      ENNReal.ofReal (scalarRms volume (triadicCube d m) φ) ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Cf * max (Y₀ a) 0) := by
    intro e he
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (1 + C₁₇) := ⟨_, rfl⟩
    have hK0 : 0 < K := by rw [hK]; positivity
    obtain ⟨b, hb⟩ : ∃ b : Vec d, b = abar.mulVec e := ⟨_, rfl⟩
    have hbn : euclideanNorm b ≤ C₁₇ * euclideanNorm e := hb ▸ (hbd P hP abar hrep).2 e
    have hen : euclideanNorm e = 1 := by
      have h1 := euclideanNorm_mul_self e
      have h2 := euclideanNorm_nonneg e
      nlinarith
    have hbsq : euclideanSq b ≤ C₁₇ ^ 2 := by
      have h1 := euclideanNorm_mul_self b
      have h2 := euclideanNorm_nonneg b
      rw [hen, mul_one] at hbn
      nlinarith
    -- `X = -(e, ā e)/K ∈ B₁` and `X* = 0`
    have hX : ((-K⁻¹) • e, (-K⁻¹) • b) ∈ blockUnitBall d := by
      show euclideanSq ((-K⁻¹) • e) + euclideanSq ((-K⁻¹) • b) < 1
      rw [euclideanSq_neg_smul_aux, euclideanSq_neg_smul_aux, he]
      have : (K⁻¹) ^ 2 * (1 + C₁₇ ^ 2) < 1 := by
        rw [inv_pow, inv_mul_lt_iff₀ (by positivity), hK]
        nlinarith
      nlinarith [sq_nonneg K⁻¹]
    have h0ball : (0 : BlockVec d) ∈ blockUnitBall d := by
      show euclideanSq (0 : BlockVec d).1 + euclideanSq (0 : BlockVec d).2 < 1
      simp [euclideanSq, dot]
    obtain ⟨S₁, S₂, hSmax⟩ := (a.exists_isResponseMaximizer (triadicCubeDomain d m)
      ((-K⁻¹) • e, (-K⁻¹) • b).1 ((-K⁻¹) • e, (-K⁻¹) • b).2 (0 : BlockVec d).1
      (0 : BlockVec d).2)
    have hm := hmain a _ hX 0 h0ball S₁ S₂ hSmax
    have hc : effectiveMeanVec P ((-K⁻¹) • e, (-K⁻¹) • b) 0 = (K⁻¹ • e, K⁻¹ • b) := by
      rw [effectiveMeanVec_zero_right]
      exact Prod.ext (by simp) (by simp)
    have hAc : blockMatVecMul (effectiveBlockMatrix P) (K⁻¹ • e, K⁻¹ • b) =
        (K⁻¹ • b, K⁻¹ • e) := by
      rw [hb]
      have h := blockMatVecMul_smul (effectiveBlockMatrix P) K⁻¹
        ((e, abar.mulVec e) : BlockVec d)
      rw [blockMatVecMul_effective_eq hP hrep e] at h
      exact h
    rw [hc, hAc] at hm
    obtain ⟨φ, Dφ, hH, hdiv, hmean, hnorm⟩ :=
      exists_corrector_of_responseField a m hSmax.1 e b hK0
    have hY : ENNReal.ofReal (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Y₀ a) ≤
        ENNReal.ofReal (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + max (Y₀ a) 0) :=
      ENNReal.ofReal_le_ofReal (by linarith [le_max_left (Y₀ a) 0])
    have hqK : K / 2 = 1 + C₁₇ := by rw [hK]; ring
    have hsum : vectorHatNegativeSobolevNorm (triadicCube d m) Dφ +
        vectorHatNegativeSobolevNorm (triadicCube d m)
          (fun x => (a x).mulVec (e + Dφ x) - b) ≤
        ENNReal.ofReal ((1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) +
          max (Y₀ a) 0)) := by
      refine hnorm.trans ?_
      rw [hqK, ENNReal.ofReal_mul hq0.le]
      exact mul_le_mul' le_rfl (hm.trans hY)
    have hYn : 0 ≤ max (Y₀ a) 0 := le_max_right _ _
    have hfin : (1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + max (Y₀ a) 0) ≤
        Cf * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Cf * max (Y₀ a) 0 := by
      nlinarith [mul_le_mul_of_nonneg_right hc0 hT.le, mul_le_mul_of_nonneg_right hc1 hYn]
    have hfin' : C₁₃ * ((1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) +
        max (Y₀ a) 0)) ≤
        Cf * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Cf * max (Y₀ a) 0 := by
      nlinarith [mul_le_mul_of_nonneg_right hc2 hT.le, mul_le_mul_of_nonneg_right hc3 hYn]
    subst hb
    refine ⟨φ, Dφ, hH, hdiv, hmean, ?_, ?_⟩
    · exact hsum.trans (ENNReal.ofReal_le_ofReal hfin)
    · have h13 := (h113 m φ Dφ).1 hH
      simp only [hmean, sub_zero] at h13
      have hD : vectorHatNegativeSobolevNorm (triadicCube d m) Dφ ≤
          ENNReal.ofReal ((1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) +
            max (Y₀ a) 0)) := le_self_add.trans hsum
      refine h13.trans ((mul_le_mul' le_rfl hD).trans ?_)
      rw [← ENNReal.ofReal_mul hC₁₃]
      exact ENNReal.ofReal_le_ofReal hfin'
  exact key (unitVector k) (euclideanSq_unitVector k)

end QSH
