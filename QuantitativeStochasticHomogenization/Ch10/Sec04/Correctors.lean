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
They are also bounded deterministically, with a constant `C(d, Λ)` independent of `s`:
`‖Dφ_k‖_{Ĥ⁻¹(□_m)} + ‖a(e_k + Dφ_k) - ā e_k‖_{Ĥ⁻¹(□_m)} ≤ C 3^m` and `‖φ_k‖_{L̲²(□_m)} ≤ C 3^m`,
since the maximizer and its flux have `⨍_{□_m} |S - c|² ≤ C J(□_m, X, 0) + 2|c|² ≤ C`
(`hatNegativeBlockNorm_responseMaximizer_le_const`); this gives `E'(ε) ≤ C(d, Λ)`, the analogue
of `E(m) ≤ C(d, Λ)` in the proof of Theorem 2.18.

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

/-- On `□_m`, the vector `Ĥ⁻¹` norm is at most `d 3^m` times the normalized `L²` norm. -/
theorem vectorHatNegativeSobolevNorm_triadicCube_le_dim_mul_rms [NeZero d] (m : ℕ)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict (triadicCube d m))) :
    vectorHatNegativeSobolevNorm (triadicCube d m) F ≤
      ENNReal.ofReal ((d : ℝ) * (3 : ℝ) ^ m * vectorRms volume (triadicCube d m) F) := by
  have hU0 := volume_triadicCube_ne_zero d m
  have hUt := volume_triadicCube_ne_top d m
  have hV : (volume (triadicCube d m)).toReal ^ ((1 : ℝ) / d) = (3 : ℝ) ^ m := by
    rw [← measureReal_def, volumeReal_triadicCube, one_div]
    exact Real.pow_rpow_inv_natCast (by positivity) (NeZero.ne d)
  unfold vectorHatNegativeSobolevNorm
  calc ∑ j : Fin d, hatNegativeSobolevNorm (triadicCube d m) (fun x => F x j)
      ≤ ∑ _j : Fin d, ENNReal.ofReal ((3 : ℝ) ^ m * vectorRms volume (triadicCube d m) F) :=
        Finset.sum_le_sum fun j _ => by
          refine (hatNegativeSobolevNorm_le_rms hU0 hUt (hF.eval j)).trans
            (ENNReal.ofReal_le_ofReal ?_)
          rw [hV]
          exact mul_le_mul_of_nonneg_left (scalarRms_apply_le_vectorRms hF j) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
        congr 1
        ring

/-- The block `Ĥ⁻¹(□_m)` norm of a pair `G = (G₁, G₂)` with
`⨍_{□_m} |G₁ - c₁|² + ⨍_{□_m} |G₂ - c₂|² ≤ L²` is at most `2 d 3^m L`. -/
theorem hatNegativeBlockNorm_triadicCube_le_of_setAverage_le [NeZero d] (m : ℕ)
    {G₁ G₂ : Vec d → Vec d} (hG₁ : MemLp G₁ 2 (volume.restrict (triadicCube d m)))
    (hG₂ : MemLp G₂ 2 (volume.restrict (triadicCube d m))) (c : BlockVec d) {L : ℝ}
    (hL : 0 ≤ L)
    (h : (⨍ x in triadicCube d m, euclideanSq (G₁ x - c.1)) +
        (⨍ x in triadicCube d m, euclideanSq (G₂ x - c.2)) ≤ L ^ 2) :
    hatNegativeBlockNorm (triadicCube d m) G₁ G₂ c ≤
      ENNReal.ofReal (2 * (d : ℝ) * (3 : ℝ) ^ m * L) := by
  have hnn : ∀ F : Vec d → Vec d, 0 ≤ ⨍ x in triadicCube d m, euclideanSq (F x) := fun F => by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun x => euclideanSq_nonneg _)
  have hr : ∀ F : Vec d → Vec d, (⨍ x in triadicCube d m, euclideanSq (F x)) ≤ L ^ 2 →
      vectorRms volume (triadicCube d m) F ≤ L := fun F hF => by
    unfold vectorRms
    calc Real.sqrt (⨍ x in triadicCube d m, euclideanSq (F x)) ≤ Real.sqrt (L ^ 2) :=
          Real.sqrt_le_sqrt hF
      _ = L := Real.sqrt_sq hL
  have h1 : (⨍ x in triadicCube d m, euclideanSq (G₁ x - c.1)) ≤ L ^ 2 := by
    linarith [hnn (fun x => G₂ x - c.2)]
  have h2 : (⨍ x in triadicCube d m, euclideanSq (G₂ x - c.2)) ≤ L ^ 2 := by
    linarith [hnn (fun x => G₁ x - c.1)]
  have hdm : (0 : ℝ) ≤ (d : ℝ) * (3 : ℝ) ^ m := by positivity
  have : IsFiniteMeasure (volume.restrict (triadicCube d m)) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d m)
  have k1 := vectorHatNegativeSobolevNorm_triadicCube_le_dim_mul_rms m
    (F := fun x => G₁ x - c.1) (hG₁.sub (memLp_const c.1))
  have k2 := vectorHatNegativeSobolevNorm_triadicCube_le_dim_mul_rms m
    (F := fun x => G₂ x - c.2) (hG₂.sub (memLp_const c.2))
  unfold hatNegativeBlockNorm
  calc _ ≤ ENNReal.ofReal ((d : ℝ) * (3 : ℝ) ^ m * L) +
        ENNReal.ofReal ((d : ℝ) * (3 : ℝ) ^ m * L) :=
        add_le_add
          (k1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hr _ h1) hdm)))
          (k2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hr _ h2) hdm)))
    _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hdm hL) (mul_nonneg hdm hL)]
        congr 1
        ring

/-- **The maximizer and its flux are bounded** (`J(□_m, X, X*) ≤ C` for `X, X* ∈ B₁`): for the
maximizer `S = S(·, □_m, X, X*)` and constants `c, c'` with `|c|², |c'|² ≤ 1`, the block
`Ĥ⁻¹(□_m)` norms of `S - c` and of `AS - c'` are at most `2 d 3^m (8 K₀² + 2)^{1/2}` and
`2 d 3^m (8 K K₀ + 2)^{1/2}`, through `⨍_{□_m} |S - c|² ≤ 4 K₀ J + 2 |c|²` and
`⨍_{□_m} |AS - c'|² ≤ 4 K J + 2 |c'|²`. -/
theorem hatNegativeBlockNorm_responseMaximizer_le_const [NeZero d]
    (a : GeneralCoefficientField d Λ) (m : ℕ) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂) {c c' : BlockVec d}
    (hc : euclideanSq c.1 + euclideanSq c.2 ≤ 1) (hc' : euclideanSq c'.1 + euclideanSq c'.2 ≤ 1) :
    hatNegativeBlockNorm (triadicCube d m) S₁ S₂ c ≤
        ENNReal.ofReal (2 * (d : ℝ) * (3 : ℝ) ^ m *
          Real.sqrt (8 * blockBoundConst Λ ^ 2 + 2)) ∧
      hatNegativeBlockNorm (triadicCube d m)
          (fun x => (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).1)
          (fun x => (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).2) c' ≤
        ENNReal.ofReal (2 * (d : ℝ) * (3 : ℝ) ^ m *
          Real.sqrt (8 * fluxBoundConst Λ * blockBoundConst Λ + 2)) := by
  have hCb := blockBoundConst_pos Λ
  have hK := fluxBoundConst_pos Λ
  have hJ := a.blockJ_triadicCube_le_of_mem_blockUnitBall m hX hXs
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d m)) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d m)) := hS.1.2.1.1
  have hQ := volume_triadicCube_ne_top d m
  have hF₁ : MemLp (fun x => (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).1) 2
      (volume.restrict (triadicCube d m)) :=
    memLp_pi_iff.mpr fun i => memLp_blockFluxField_fst a (triadicCubeDomain d m) hQ hS₁ hS₂ i
  have hF₂ : MemLp (fun x => (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).2) 2
      (volume.restrict (triadicCube d m)) :=
    memLp_pi_iff.mpr fun i => memLp_blockFluxField_snd a (triadicCubeDomain d m) hQ hS₁ hS₂ i
  constructor
  · refine hatNegativeBlockNorm_triadicCube_le_of_setAverage_le m hS₁ hS₂ c
      (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by positivity)]
    have h := setAverage_euclideanSq_sub_pair_le a m hS c
    have h2 := mul_le_mul_of_nonneg_left hJ (by linarith : (0 : ℝ) ≤ 4 * blockBoundConst Λ)
    nlinarith
  · refine hatNegativeBlockNorm_triadicCube_le_of_setAverage_le m hF₁ hF₂ c'
      (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by nlinarith [mul_pos hK hCb])]
    have h := setAverage_euclideanSq_sub_blockFluxField_le a (triadicCubeDomain d m) m hS c'
    have h2 := mul_le_mul_of_nonneg_left hJ (by linarith : (0 : ℝ) ≤ 4 * fluxBoundConst Λ)
    nlinarith

/-- **The deterministic bound of the corrector norms**: for the maximizer
`S = S(·, □_m, -(e, b)/K, 0)` with `-(e, b)/K ∈ B₁`, the right side of the bound of
`exists_corrector_of_responseField` is at most `K d (L₁ + L₂) 3^m`, with
`L₁ = (8 K₀² + 2)^{1/2}` and `L₂ = (8 K K₀ + 2)^{1/2}` (`hatNegativeBlockNorm_responseMaximizer_le_const`). -/
theorem hatNegativeBlockNorm_corrector_pair_le [NeZero d] (a : GeneralCoefficientField d Λ)
    (m : ℕ) {e b : Vec d} {K : ℝ} (hK0 : 0 < K)
    (hX : ((-K⁻¹) • e, (-K⁻¹) • b) ∈ blockUnitBall d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d m) ((-K⁻¹) • e, (-K⁻¹) • b).1
      ((-K⁻¹) • e, (-K⁻¹) • b).2 (0 : BlockVec d).1 (0 : BlockVec d).2 S₁ S₂) :
    ENNReal.ofReal (K / 2) *
        (hatNegativeBlockNorm (triadicCube d m) S₁ S₂ (K⁻¹ • e, K⁻¹ • b) +
          hatNegativeBlockNorm (triadicCube d m)
            (fun x => (blockMatVecMul (_root_.Homogenization.Book.Ch02.blockMatrixField
              (a.toCGCoeffOn (triadicCubeDomain d m)) x) (S₁ x, S₂ x)).1)
            (fun x => (blockMatVecMul (_root_.Homogenization.Book.Ch02.blockMatrixField
              (a.toCGCoeffOn (triadicCubeDomain d m)) x) (S₁ x, S₂ x)).2)
            (K⁻¹ • b, K⁻¹ • e)) ≤
      ENNReal.ofReal (K * (d : ℝ) * (Real.sqrt (8 * blockBoundConst Λ ^ 2 + 2) +
        Real.sqrt (8 * fluxBoundConst Λ * blockBoundConst Λ + 2)) * (3 : ℝ) ^ m) := by
  have h0ball : (0 : BlockVec d) ∈ blockUnitBall d := by
    show euclideanSq (0 : BlockVec d).1 + euclideanSq (0 : BlockVec d).2 < 1
    simp [euclideanSq, dot]
  have hcn : euclideanSq (K⁻¹ • e) + euclideanSq (K⁻¹ • b) ≤ 1 := by
    have h := hX
    change euclideanSq ((-K⁻¹) • e) + euclideanSq ((-K⁻¹) • b) < 1 at h
    have e1 := euclideanSq_neg_smul_aux (-K⁻¹) e
    have e2 := euclideanSq_neg_smul_aux (-K⁻¹) b
    rw [neg_neg, neg_sq] at e1 e2
    rw [euclideanSq_neg_smul_aux, euclideanSq_neg_smul_aux] at h
    rw [e1, e2]
    linarith
  obtain ⟨hB1, hB2⟩ := hatNegativeBlockNorm_responseMaximizer_le_const a m hX h0ball hS
    (c := (K⁻¹ • e, K⁻¹ • b)) (c' := (K⁻¹ • b, K⁻¹ • e)) hcn
    (show euclideanSq (K⁻¹ • b) + euclideanSq (K⁻¹ • e) ≤ 1 by linarith)
  refine (mul_le_mul' le_rfl (add_le_add hB1 hB2)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (div_nonneg hK0.le zero_le_two)]
  congr 1
  ring

/-- **The correctors `φ_{e,n}`, (10.63)-(10.70)**, for `e = e_k`; see the module docstring. -/
theorem exists_correctors (hd : 2 ≤ d) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / d ∧ ∃ Cd : ℝ, 0 ≤ Cd ∧
      ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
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
              ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + C * Y a) ∧
            vectorHatNegativeSobolevNorm (triadicCube d m) Dφ +
                vectorHatNegativeSobolevNorm (triadicCube d m)
                  (fun x => (a x).mulVec (unitVector k + Dφ x) - abar.mulVec (unitVector k)) ≤
              ENNReal.ofReal (Cd * (3 : ℝ) ^ m) ∧
            ENNReal.ofReal (scalarRms volume (triadicCube d m) φ) ≤
              ENNReal.ofReal (Cd * (3 : ℝ) ^ m) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨α, hα0, hα1, hP⟩ := proposition_10_19 d Λ hd
  obtain ⟨C₁₇, hC₁₇, hbd⟩ := exists_effectiveMatrix_bounds d Λ
  obtain ⟨C₁₃, hC₁₃, h113⟩ := lemma_1_13 (d := d)
  -- the deterministic constant: `K d (L₁ + L₂)` with `K = 2(1 + C₁₇)`, and Lemma 1.13
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℝ, Lc = 2 * (1 + C₁₇) * (d : ℝ) *
      (Real.sqrt (8 * blockBoundConst Λ ^ 2 + 2) +
        Real.sqrt (8 * fluxBoundConst Λ * blockBoundConst Λ + 2)) := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by
    rw [hLc]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg d))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨α, hα0, hα1, (1 + C₁₃) * Lc, mul_nonneg (by linarith) hLc0, fun s hs hsd => ?_⟩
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
        ENNReal.ofReal (Cf * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Cf * max (Y₀ a) 0) ∧
      vectorHatNegativeSobolevNorm (triadicCube d m) Dφ +
          vectorHatNegativeSobolevNorm (triadicCube d m)
            (fun x => (a x).mulVec (e + Dφ x) - abar.mulVec e) ≤
        ENNReal.ofReal ((1 + C₁₃) * Lc * (3 : ℝ) ^ m) ∧
      ENNReal.ofReal (scalarRms volume (triadicCube d m) φ) ≤
        ENNReal.ofReal ((1 + C₁₃) * Lc * (3 : ℝ) ^ m) := by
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
    -- the deterministic bound: `‖S‖_{L̲²(□_m)}, ‖AS‖_{L̲²(□_m)} ≤ C J^{1/2} ≤ C`
    have hdet : vectorHatNegativeSobolevNorm (triadicCube d m) Dφ +
        vectorHatNegativeSobolevNorm (triadicCube d m)
          (fun x => (a x).mulVec (e + Dφ x) - b) ≤ ENNReal.ofReal (Lc * (3 : ℝ) ^ m) := by
      refine (hnorm.trans (hatNegativeBlockNorm_corrector_pair_le a m hK0 hX hSmax)).trans
        (le_of_eq ?_)
      congr 1
      rw [hLc, hK]
    have h3m : (0 : ℝ) ≤ Lc * (3 : ℝ) ^ m := mul_nonneg hLc0 (by positivity)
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
    have h13 := (h113 m φ Dφ).1 hH
    simp only [hmean, sub_zero] at h13
    refine ⟨φ, Dφ, hH, hdiv, hmean, ?_, ?_, ?_, ?_⟩
    · exact hsum.trans (ENNReal.ofReal_le_ofReal hfin)
    · have hD : vectorHatNegativeSobolevNorm (triadicCube d m) Dφ ≤
          ENNReal.ofReal ((1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) +
            max (Y₀ a) 0)) := le_self_add.trans hsum
      refine h13.trans ((mul_le_mul' le_rfl hD).trans ?_)
      rw [← ENNReal.ofReal_mul hC₁₃]
      exact ENNReal.ofReal_le_ofReal hfin'
    · refine hdet.trans (ENNReal.ofReal_le_ofReal ?_)
      calc Lc * (3 : ℝ) ^ m = 1 * (Lc * (3 : ℝ) ^ m) := (one_mul _).symm
        _ ≤ (1 + C₁₃) * (Lc * (3 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁₃) h3m
        _ = (1 + C₁₃) * Lc * (3 : ℝ) ^ m := (mul_assoc _ _ _).symm
    · refine h13.trans ((mul_le_mul' le_rfl (le_self_add.trans hdet)).trans ?_)
      rw [← ENNReal.ofReal_mul hC₁₃]
      refine ENNReal.ofReal_le_ofReal ?_
      calc C₁₃ * (Lc * (3 : ℝ) ^ m) ≤ (1 + C₁₃) * (Lc * (3 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h3m
        _ = (1 + C₁₃) * Lc * (3 : ℝ) ^ m := (mul_assoc _ _ _).symm
  exact key (unitVector k) (euclideanSq_unitVector k)

end QSH
