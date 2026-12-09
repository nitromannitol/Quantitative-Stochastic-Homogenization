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
field `a` and every `k` there are `φ_k, Dφ_k ∈ H¹(□_{m+1})` with `∇·(a(e_k + Dφ_k)) = 0` weakly in
`□_{m+1}`, `φ_k` of mean zero on `□_m`, and
`‖Dφ_k‖_{Ĥ⁻¹(□_{m+1})} + ‖a(e_k + Dφ_k) - ā e_k‖_{Ĥ⁻¹(□_{m+1})} ≤ C 3^{m - mα(d-s)} + C Y_m(a)` (10.69),
`‖φ_k‖_{L̲²(□_m)} ≤ C 3^{m - mα(d-s)} + C Y_m(a)` (10.70).
They are also bounded deterministically, with a constant `C(d, Λ)` independent of `s`:
`‖Dφ_k‖_{Ĥ⁻¹(□_{m+1})} + ‖a(e_k + Dφ_k) - ā e_k‖_{Ĥ⁻¹(□_{m+1})} ≤ C 3^m` and `‖φ_k‖_{L̲²(□_m)} ≤ C 3^m`,
since the maximizer and its flux have `⨍_{□_m} |S - c|² ≤ C J(□_m, X, 0) + 2|c|² ≤ C`
(`hatNegativeBlockNorm_responseMaximizer_le_const`); this gives `E'(ε) ≤ C(d, Λ)`, the analogue
of `E(m) ≤ C(d, Λ)` in the proof of Theorem 2.18.

The proof is the book's (25425-25496): the maximizer `S = S(·, □_{n+1}, X_e/K, 0)` with
`X_e = -(e, ā e)` and `K = 2(1 + C₁₇)` (`X_e/K ∈ B₁`), `G = ½(π₁S + π₂AS)`, `aG = ½(π₂S + π₁AS)`
(`exists_corrector_of_responseField`, (10.64)-(10.65)), `Dφ = K G - e`, the additive constant
chosen so that `(φ_{e,n})_{□_n} = 0`, and Proposition 10.19 on `□_{n+1}` with the limits
`S(X_e/K, 0) = (e, ā e)/K` and `Ā S(X_e/K, 0) = (ā e, e)/K` (`blockMatVecMul_effective_eq`), (10.66)
and (10.69). Then (10.70) "by the previous two displays, Lemma 1.13 and `(φ_{e,n})_{□_n} = 0`"
(`scalarRms_le_of_lemma_1_13_succ`): Lemma 1.13 on `□_{n+1}`, the comparison
`‖·‖_{L̲²(□_n)} ≤ 3^{d/2} ‖·‖_{L̲²(□_{n+1})}` and the zero mean on `□_n`.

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

/-- **`H̲⁻¹` on a subset by `Ĥ̲⁻¹` on the larger set**: for `U ⊆ V`,
`‖f‖_{H̲⁻¹(U)} ≤ (|V|/|U|) ‖f‖_{Ĥ̲⁻¹(V)}`. A test function of `U` is a test function of `V`, with a
smaller normalized `H¹(V)` norm, and `⨍_U f ψ = (|V|/|U|) ⨍_V f ψ`. -/
theorem negativeSobolevOneNorm_two_zero_le_hat_of_subset {U V : Set (Vec d)} (hUV : U ⊆ V)
    (hV : MeasurableSet V) (hU0 : volume U ≠ 0) (hVt : volume V ≠ ⊤) (f : Vec d → ℝ) :
    negativeSobolevOneNorm 2 U f 0 ≤
      ENNReal.ofReal ((volume V).toReal / (volume U).toReal) * hatNegativeSobolevNorm V f := by
  have hUt : volume U ≠ ⊤ := ne_top_of_le_ne_top hVt (measure_mono hUV)
  have hV0 : volume V ≠ 0 := fun h => hU0 (measure_mono_null hUV h)
  have hUp : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hVp : 0 < (volume V).toReal := ENNReal.toReal_pos hV0 hVt
  have hUV' : (volume U).toReal ≤ (volume V).toReal := ENNReal.toReal_mono hVt (measure_mono hUV)
  have havg : ∀ g : Vec d → ℝ, (∀ x, 0 ≤ g x) → (∀ x, x ∉ U → g x = 0) →
      ⨍ x in V, g x ≤ ⨍ x in U, g x := by
    intro g hg0 hz
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, measureReal_def, measureReal_def,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV hUV (fun x hx => hz x hx.2)]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hVp hUp).2 hUV')
      (integral_nonneg fun x => hg0 x)
  have hq : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = 2 := by norm_num
  refine iSup_le fun ⟨ψ, hψ, hψ1⟩ => ?_
  rw [hq] at hψ1
  have hψV : IsSpatialTest V ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hUV⟩
  have hH1U : H1 U ψ (gradient ψ) := hψ.h01.h1
  have hH1 : H1 V ψ (gradient ψ) := hψV.h01.h1
  have hzψ : ∀ x, x ∉ U → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2 h)
  have hzg : ∀ x, x ∉ U → gradient ψ x = 0 := fun x hx => by
    have h0 : fderiv ℝ ψ x = 0 :=
      Function.notMem_support.1 fun h => hx (hψ.2.2 (support_fderiv_subset ℝ h))
    funext i
    simp [gradient, coordinateDerivative, h0]
  -- the normalized `H¹(U)` norm of the test is at most its `W̲^{1,2}(U)` norm
  have hU1 : h1Norm U ψ (gradient ψ) ≤ 1 := by
    refine le_trans ?_ hψ1
    unfold h1Norm sobolevOneTestNorm
    have e1 : scalarRms volume U ψ = (PDE.eLpMeanNormOn U 2 ψ).toReal := by
      rw [eLpMeanNormOn_two_eq_ofReal_scalarRms hU0 hH1U.1,
        ENNReal.toReal_ofReal (show 0 ≤ scalarRms volume U ψ from Real.sqrt_nonneg _)]
    have hfin : ∀ i, PDE.eLpMeanNormOn U 2 (coordinateDerivative i ψ) ≠ ⊤ := fun i =>
      eLpMeanNormOn_ne_top_of_memLp hU0 hUt (hH1U.2.1.eval i)
    have e2 : vectorRms volume U (gradient ψ) ≤
        ∑ i, (PDE.eLpMeanNormOn U 2 (coordinateDerivative i ψ)).toReal := by
      have h := eLpMeanNormOn_two_euclideanNorm_eq_vectorRms hU0 hH1U.2.1
      rw [← ENNReal.toReal_ofReal
          (show 0 ≤ vectorRms volume U (gradient ψ) from Real.sqrt_nonneg _), ← h,
        ← ENNReal.toReal_sum fun i _ => hfin i]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => hfin i)
        (eLpNorm_euclideanNorm_le_sum one_le_two (hH1U.2.1.aestronglyMeasurable.smul_measure _))
    rw [e1]
    linarith
  -- on the larger set the normalized `H¹` norm is smaller
  have hnorm : h1Norm V ψ (gradient ψ) ≤ 1 := by
    refine le_trans ?_ hU1
    unfold h1Norm
    have e1 : scalarRms volume V ψ ≤ scalarRms volume U ψ :=
      Real.sqrt_le_sqrt (havg _ (fun x => sq_nonneg _) fun x hx => by simp [hzψ x hx])
    have e2 : vectorRms volume V (gradient ψ) ≤ vectorRms volume U (gradient ψ) :=
      Real.sqrt_le_sqrt (havg _ (fun x => euclideanSq_nonneg _) fun x hx => by
        simp [hzg x hx, euclideanSq, dot])
    have e3 : (volume V).toReal ^ ((-1 : ℝ) / d) ≤ (volume U).toReal ^ ((-1 : ℝ) / d) :=
      Real.rpow_le_rpow_of_nonpos hUp hUV'
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
    exact add_le_add (mul_le_mul e3 e1 (Real.sqrt_nonneg _) (Real.rpow_nonneg hUp.le _)) e2
  -- `⨍_U f ψ = (|V|/|U|) ⨍_V f ψ`
  have hp0 : distributionPairing U f 0 ψ = ⨍ x in U, f x * ψ x := by
    unfold distributionPairing
    simp [dot]
  have hp : ⨍ x in U, f x * ψ x =
      (volume V).toReal / (volume U).toReal * ⨍ x in V, f x * ψ x := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, measureReal_def, measureReal_def,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV hUV (fun x hx => by simp [hzψ x hx.2])]
    field_simp
  have hr : 0 ≤ (volume V).toReal / (volume U).toReal := div_nonneg hVp.le hUp.le
  show ENNReal.ofReal |distributionPairing U f 0 ψ| ≤ _
  rw [hp0, hp, abs_mul, abs_of_nonneg hr, ENNReal.ofReal_mul hr]
  exact mul_le_mul' le_rfl (le_iSup (fun v : {v : (Vec d → ℝ) × (Vec d → Vec d) //
      H1 V v.1 v.2 ∧ h1Norm V v.1 v.2 ≤ 1} => ENNReal.ofReal |⨍ x in V, f x * v.1.1 x ∂volume|)
    ⟨(ψ, gradient ψ), hH1, hnorm⟩)

/-- `|□_{m+1}| / |□_m| = 3^d`. -/
theorem volume_triadicCube_succ_div (m : ℕ) :
    (volume (triadicCube d (m + 1))).toReal / (volume (triadicCube d m)).toReal = 3 ^ d := by
  rw [volume_triadicCube, volume_triadicCube, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), pow_succ,
    mul_pow]
  have : (0 : ℝ) < ((3 : ℝ) ^ m) ^ d := by positivity
  field_simp

/-- **(10.70) from (10.69)**, as printed (25494-25496): "By the previous two displays, Lemma 1.13
and `(φ_{e,n})_{□_n} = 0`": for `φ ∈ H¹(□_{m+1})` with `(φ)_{□_m} = 0`, Lemma 1.13 on `□_{m+1}`
bounds `‖φ - (φ)_{□_{m+1}}‖_{L̲²(□_{m+1})}` by `C ‖∇φ‖_{Ĥ⁻¹(□_{m+1})}`; on `□_m`,
`‖·‖_{L̲²(□_m)} ≤ 3^{d/2} ‖·‖_{L̲²(□_{m+1})}`, and `(φ)_{□_m} = 0` gives
`|(φ)_{□_{m+1}}| ≤ ‖φ - (φ)_{□_{m+1}}‖_{L̲²(□_m)}`, so `‖φ‖_{L̲²(□_m)} ≤ 4 · 3^{d/2} C ‖∇φ‖_{Ĥ⁻¹(□_{m+1})}`. -/
theorem scalarRms_le_of_lemma_1_13_succ [NeZero d] {C₁₃ : ℝ}
    (h113 : ∀ (m : ℕ) (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (triadicCube d m) u g →
      ENNReal.ofReal (scalarRms volume (triadicCube d m)
          (fun x => u x - ⨍ y in triadicCube d m, u y)) ≤
        ENNReal.ofReal C₁₃ * vectorHatNegativeSobolevNorm (triadicCube d m) g)
    (m : ℕ) {φ : Vec d → ℝ} {Dφ : Vec d → Vec d} (hH : H1 (triadicCube d (m + 1)) φ Dφ)
    (hmean : (⨍ x in triadicCube d m, φ x) = 0) :
    ENNReal.ofReal (scalarRms volume (triadicCube d m) φ) ≤
      ENNReal.ofReal (4 * Real.sqrt (3 ^ d) * C₁₃) *
        vectorHatNegativeSobolevNorm (triadicCube d (m + 1)) Dφ := by
  have hsub : triadicCube d m ⊆ triadicCube d (m + 1) := triadicCube_subset_triadicCube_succ m
  have hU0 := volume_triadicCube_ne_zero d m
  have hUt := volume_triadicCube_ne_top d m
  have hVt := volume_triadicCube_ne_top d (m + 1)
  have : IsFiniteMeasure (volume.restrict (triadicCube d m)) := isFiniteMeasure_restrict.mpr hUt
  have : IsFiniteMeasure (volume.restrict (triadicCube d (m + 1))) :=
    isFiniteMeasure_restrict.mpr hVt
  set c := ⨍ y in triadicCube d (m + 1), φ y with hc
  have hHm := hH.mono hsub
  have hφc : MemLp (fun x => φ x - c) 2 (volume.restrict (triadicCube d (m + 1))) :=
    hH.1.sub (memLp_const c)
  have hφcm : MemLp (fun x => φ x - c) 2 (volume.restrict (triadicCube d m)) :=
    hHm.1.sub (memLp_const c)
  -- `(φ)_{□_m} = 0`: `|c| = |(φ - c)_{□_m}| ≤ ‖φ - c‖_{L̲²(□_m)}`
  have hcl : |c| ≤ scalarRms volume (triadicCube d m) (fun x => φ x - c) := by
    have h := abs_setAverage_le_scalarRms hU0 hUt hφcm
    have hv : volume.real (triadicCube d m) ≠ 0 := (ENNReal.toReal_pos hU0 hUt).ne'
    have e : ⨍ x in triadicCube d m, (φ x - c) = -c := by
      rw [setAverage_eq] at hmean
      rw [setAverage_eq, integral_sub (hHm.1.integrable one_le_two) (integrable_const c),
        setIntegral_const, smul_sub, smul_smul, inv_mul_cancel₀ hv, one_smul, hmean, zero_sub]
    rwa [e, abs_neg] at h
  have h2 := scalarRms_le_two_mul hU0 hUt hHm.1 c
  -- `‖·‖_{L̲²(□_m)} ≤ 3^{d/2} ‖·‖_{L̲²(□_{m+1})}`
  have hκ : volume.real (triadicCube d (m + 1)) ≤ 3 ^ d * volume.real (triadicCube d m) := by
    have h := volume_triadicCube_succ_div (d := d) m
    have hp : 0 < (volume (triadicCube d m)).toReal := ENNReal.toReal_pos hU0 hUt
    rw [div_eq_iff hp.ne'] at h
    rw [measureReal_def, measureReal_def, h]
  have h3 := scalarRms_le_sqrt_mul_of_subset hsub hU0 hVt hκ (by positivity) hφc.integrable_sq
  have hL := h113 (m + 1) φ Dφ hH
  have hR : scalarRms volume (triadicCube d m) φ ≤
      4 * Real.sqrt (3 ^ d) * scalarRms volume (triadicCube d (m + 1)) (fun x => φ x - c) := by
    linarith
  have hs : (0 : ℝ) ≤ 4 * Real.sqrt (3 ^ d) := by positivity
  calc ENNReal.ofReal (scalarRms volume (triadicCube d m) φ)
      ≤ ENNReal.ofReal (4 * Real.sqrt (3 ^ d)) *
          ENNReal.ofReal (scalarRms volume (triadicCube d (m + 1)) (fun x => φ x - c)) := by
        rw [← ENNReal.ofReal_mul hs]
        exact ENNReal.ofReal_le_ofReal hR
    _ ≤ ENNReal.ofReal (4 * Real.sqrt (3 ^ d)) *
          (ENNReal.ofReal C₁₃ * vectorHatNegativeSobolevNorm (triadicCube d (m + 1)) Dφ) :=
        mul_le_mul' le_rfl hL
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hs]

/-- **The correctors `φ_{e,n}`, (10.63)-(10.70)**, for `e = e_k` and `n = m`: `φ_{e,n} ∈ H¹(□_{n+1})`
from `S(·, □_{n+1}, X_e, 0)`, of mean zero on `□_n`, (10.69) in `Ĥ⁻¹(□_{n+1})` and (10.70) in `L̲²(□_n)`;
see the module docstring. -/
theorem exists_correctors (hd : 2 ≤ d) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / d ∧ ∃ Cd : ℝ, 0 ≤ Cd ∧
      ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ abar : Mat d, IsEffectiveMatrix P abar → ∀ m : ℕ,
      ∃ Y : GeneralCoefficientField d Λ → ℝ,
        OsBound P Y 1 (C * (3 : ℝ) ^ ((m : ℝ) - m * s)) ∧ (∀ a, 0 ≤ Y a) ∧
        ∀ a : GeneralCoefficientField d Λ, ∀ k : Fin d,
          ∃ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d), H1 (triadicCube d (m + 1)) φ Dφ ∧
            HasWeakDivergence (triadicCube d (m + 1))
              (fun x => (a x).mulVec (unitVector k + Dφ x)) (fun _ => 0) ∧
            (⨍ x in triadicCube d m, φ x) = 0 ∧
            vectorHatNegativeSobolevNorm (triadicCube d (m + 1)) Dφ +
                vectorHatNegativeSobolevNorm (triadicCube d (m + 1))
                  (fun x => (a x).mulVec (unitVector k + Dφ x) - abar.mulVec (unitVector k)) ≤
              ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + C * Y a) ∧
            ENNReal.ofReal (scalarRms volume (triadicCube d m) φ) ≤
              ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + C * Y a) ∧
            vectorHatNegativeSobolevNorm (triadicCube d (m + 1)) Dφ +
                vectorHatNegativeSobolevNorm (triadicCube d (m + 1))
                  (fun x => (a x).mulVec (unitVector k + Dφ x) - abar.mulVec (unitVector k)) ≤
              ENNReal.ofReal (Cd * (3 : ℝ) ^ m) ∧
            ENNReal.ofReal (scalarRms volume (triadicCube d m) φ) ≤
              ENNReal.ofReal (Cd * (3 : ℝ) ^ m) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨α, hα0, hα1, hP⟩ := proposition_10_19 d Λ hd
  obtain ⟨C₁₇, hC₁₇, hbd⟩ := exists_effectiveMatrix_bounds d Λ
  obtain ⟨C₁₃₀, hC₁₃₀, h113₀⟩ := lemma_1_13 (d := d)
  -- (10.70) from (10.69): Lemma 1.13 on `□_{n+1}` and `(φ)_{□_n} = 0`
  obtain ⟨C₁₃, hC₁₃def⟩ : ∃ C : ℝ, C = 4 * Real.sqrt (3 ^ d) * C₁₃₀ := ⟨_, rfl⟩
  have hC₁₃ : 0 ≤ C₁₃ := by rw [hC₁₃def]; positivity
  have h113 : ∀ (m : ℕ) {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}, H1 (triadicCube d (m + 1)) φ Dφ →
      (⨍ x in triadicCube d m, φ x) = 0 →
      ENNReal.ofReal (scalarRms volume (triadicCube d m) φ) ≤
        ENNReal.ofReal C₁₃ * vectorHatNegativeSobolevNorm (triadicCube d (m + 1)) Dφ := by
    intro m φ Dφ hH hmean
    rw [hC₁₃def]
    exact scalarRms_le_of_lemma_1_13_succ (fun m u g => (h113₀ m u g).1) m hH hmean
  -- the deterministic constant: `K d (L₁ + L₂)` with `K = 2(1 + C₁₇)`, and Lemma 1.13
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℝ, Lc = 2 * (1 + C₁₇) * (d : ℝ) *
      (Real.sqrt (8 * blockBoundConst Λ ^ 2 + 2) +
        Real.sqrt (8 * fluxBoundConst Λ * blockBoundConst Λ + 2)) := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by
    rw [hLc]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg d))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨α, hα0, hα1, (1 + C₁₃) * Lc * 3, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨C₀₀, hC₀₀, hP'⟩ := hP s hs hsd
  obtain ⟨C₀, hC₀def⟩ : ∃ C : ℝ, C = 3 * C₀₀ := ⟨_, rfl⟩
  have hC₀ : 0 < C₀ := by rw [hC₀def]; positivity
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
  -- Proposition 10.19 on `□_{m+1}`, with `3^{(m+1)(1-x)} ≤ 3 · 3^{m(1-x)}` for `x ≥ 0`
  obtain ⟨Y₀, hY₀₀, hmain⟩ := hP' P hP (m + 1)
  have h3exp : ∀ x : ℝ, 0 ≤ x → (3 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * x) ≤
      3 * (3 : ℝ) ^ ((m : ℝ) - m * x) := by
    intro x hx
    rw [show ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * x = (1 - x) + ((m : ℝ) - m * x) by
      push_cast; ring, Real.rpow_add (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (3 : ℝ) ^ (1 - x) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 := Real.rpow_one 3
  have hY₀ : OsBound P Y₀ 1 (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * s)) :=
    hY₀₀.mono_scale ((mul_le_mul_of_nonneg_left (h3exp s hs.le) hC₀₀.le).trans
      (le_of_eq (by rw [hC₀def]; ring)))
  have hle : ∀ a : GeneralCoefficientField d Λ,
      C₀₀ * (3 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * α * (d - s)) + Y₀ a ≤
        C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Y₀ a := by
    intro a
    have h := h3exp (α * (d - s)) (mul_nonneg hα0.le (by linarith))
    rw [← mul_assoc, ← mul_assoc] at h
    rw [hC₀def]
    linarith [mul_le_mul_of_nonneg_left h hC₀₀.le]
  have hT : (0 : ℝ) < (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) := by positivity
  have hC₀Cf : C₀ ≤ Cf := by
    rw [hCf]; nlinarith [mul_nonneg hC₁₃ hq0.le, mul_nonneg (mul_nonneg hC₁₃ hq0.le) hC₀.le,
      mul_nonneg hq0.le hC₀.le]
  refine ⟨fun a => max (Y₀ a) 0, ?_, fun a => le_max_right _ _, fun a k => ?_⟩
  · exact hY₀.max_zero_right.mono_scale
      (mul_le_mul_of_nonneg_right hC₀Cf (by positivity))
  have key : ∀ e : Vec d, euclideanSq e = 1 → ∃ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d),
      H1 (triadicCube d (m + 1)) φ Dφ ∧
      HasWeakDivergence (triadicCube d (m + 1)) (fun x => (a x).mulVec (e + Dφ x)) (fun _ => 0) ∧
      (⨍ x in triadicCube d m, φ x) = 0 ∧
      vectorHatNegativeSobolevNorm (triadicCube d (m + 1)) Dφ +
          vectorHatNegativeSobolevNorm (triadicCube d (m + 1))
            (fun x => (a x).mulVec (e + Dφ x) - abar.mulVec e) ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Cf * max (Y₀ a) 0) ∧
      ENNReal.ofReal (scalarRms volume (triadicCube d m) φ) ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Cf * max (Y₀ a) 0) ∧
      vectorHatNegativeSobolevNorm (triadicCube d (m + 1)) Dφ +
          vectorHatNegativeSobolevNorm (triadicCube d (m + 1))
            (fun x => (a x).mulVec (e + Dφ x) - abar.mulVec e) ≤
        ENNReal.ofReal ((1 + C₁₃) * Lc * 3 * (3 : ℝ) ^ m) ∧
      ENNReal.ofReal (scalarRms volume (triadicCube d m) φ) ≤
        ENNReal.ofReal ((1 + C₁₃) * Lc * 3 * (3 : ℝ) ^ m) := by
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
    obtain ⟨S₁, S₂, hSmax⟩ := (a.exists_isResponseMaximizer (triadicCubeDomain d (m + 1))
      ((-K⁻¹) • e, (-K⁻¹) • b).1 ((-K⁻¹) • e, (-K⁻¹) • b).2 (0 : BlockVec d).1
      (0 : BlockVec d).2)
    have hm := (hmain a _ hX 0 h0ball S₁ S₂ hSmax).trans (ENNReal.ofReal_le_ofReal (hle a))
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
    -- `u_{e,n}` from `S(·, □_{n+1}, X_e, 0)` (Lemma 10.9), with the additive constant chosen so
    -- that `(u_{e,n})_{□_n} = 0`, and `φ_{e,n} = u_{e,n} - e·x`
    obtain ⟨φ₁, Dφ, hH₁, hdiv, -, hnorm⟩ :=
      exists_corrector_of_responseField a (m + 1) hSmax.1 e b hK0
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ⨍ x in triadicCube d m, φ₁ x := ⟨_, rfl⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : Vec d → ℝ, φ = fun x => φ₁ x - M := ⟨_, rfl⟩
    have hH : H1 (triadicCube d (m + 1)) φ Dφ := by
      rw [hφ]
      exact hH₁.sub_const (volume_triadicCube_ne_top d (m + 1)) M
    have hmean : (⨍ x in triadicCube d m, φ x) = 0 := by
      have hUt := volume_triadicCube_ne_top d m
      have hv : volume.real (triadicCube d m) ≠ 0 :=
        (ENNReal.toReal_pos (volume_triadicCube_ne_zero d m) hUt).ne'
      have : IsFiniteMeasure (volume.restrict (triadicCube d m)) := isFiniteMeasure_restrict.mpr hUt
      have hfi : Integrable φ₁ (volume.restrict (triadicCube d m)) :=
        (hH₁.mono (triadicCube_subset_triadicCube_succ m)).1.integrable one_le_two
      rw [hφ, setAverage_eq, integral_sub hfi (integrable_const M), setIntegral_const, smul_sub,
        smul_smul, inv_mul_cancel₀ hv, one_smul, hM, setAverage_eq, sub_self]
    -- the deterministic bound: `‖S‖_{L̲²(□_m)}, ‖AS‖_{L̲²(□_m)} ≤ C J^{1/2} ≤ C`
    have hdet : vectorHatNegativeSobolevNorm (triadicCube d (m + 1)) Dφ +
        vectorHatNegativeSobolevNorm (triadicCube d (m + 1))
          (fun x => (a x).mulVec (e + Dφ x) - b) ≤ ENNReal.ofReal (Lc * (3 : ℝ) ^ (m + 1)) := by
      refine (hnorm.trans (hatNegativeBlockNorm_corrector_pair_le a (m + 1) hK0 hX hSmax)).trans
        (le_of_eq ?_)
      congr 1
      rw [hLc, hK]
    have h3m : (0 : ℝ) ≤ Lc * (3 : ℝ) ^ (m + 1) := mul_nonneg hLc0 (by positivity)
    have hY : ENNReal.ofReal (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Y₀ a) ≤
        ENNReal.ofReal (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + max (Y₀ a) 0) :=
      ENNReal.ofReal_le_ofReal (by linarith [le_max_left (Y₀ a) 0])
    have hqK : K / 2 = 1 + C₁₇ := by rw [hK]; ring
    have hsum : vectorHatNegativeSobolevNorm (triadicCube d (m + 1)) Dφ +
        vectorHatNegativeSobolevNorm (triadicCube d (m + 1))
          (fun x => (a x).mulVec (e + Dφ x) - b) ≤
        ENNReal.ofReal ((1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) +
          max (Y₀ a) 0)) := by
      refine hnorm.trans ?_
      rw [hqK, ENNReal.ofReal_mul hq0.le]
      exact mul_le_mul' le_rfl (hm.trans hY)
    have hYn : 0 ≤ max (Y₀ a) 0 := le_max_right _ _
    have hfin : (1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + max (Y₀ a) 0) ≤
        Cf * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Cf * max (Y₀ a) 0 :=
      calc (1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + max (Y₀ a) 0)
          = ((1 + C₁₇) * C₀) * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) +
              (1 + C₁₇) * max (Y₀ a) 0 := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hc0 hT.le)
              (mul_le_mul_of_nonneg_right hc1 hYn)
    have hfin' : C₁₃ * ((1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) +
        max (Y₀ a) 0)) ≤
        Cf * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Cf * max (Y₀ a) 0 :=
      calc C₁₃ * ((1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + max (Y₀ a) 0))
          = (C₁₃ * ((1 + C₁₇) * C₀)) * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) +
              (C₁₃ * (1 + C₁₇)) * max (Y₀ a) 0 := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hc2 hT.le)
              (mul_le_mul_of_nonneg_right hc3 hYn)
    subst hb
    have h13 := h113 m hH hmean
    refine ⟨φ, Dφ, hH, hdiv, hmean, ?_, ?_, ?_, ?_⟩
    · exact hsum.trans (ENNReal.ofReal_le_ofReal hfin)
    · have hD : vectorHatNegativeSobolevNorm (triadicCube d (m + 1)) Dφ ≤
          ENNReal.ofReal ((1 + C₁₇) * (C₀ * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) +
            max (Y₀ a) 0)) := le_self_add.trans hsum
      refine h13.trans ((mul_le_mul' le_rfl hD).trans ?_)
      rw [← ENNReal.ofReal_mul hC₁₃]
      exact ENNReal.ofReal_le_ofReal hfin'
    · refine hdet.trans (ENNReal.ofReal_le_ofReal ?_)
      calc Lc * (3 : ℝ) ^ (m + 1) = 1 * (Lc * (3 : ℝ) ^ (m + 1)) := (one_mul _).symm
        _ ≤ (1 + C₁₃) * (Lc * (3 : ℝ) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁₃) h3m
        _ = (1 + C₁₃) * Lc * 3 * (3 : ℝ) ^ m := by ring
    · refine h13.trans ((mul_le_mul' le_rfl (le_self_add.trans hdet)).trans ?_)
      rw [← ENNReal.ofReal_mul hC₁₃]
      refine ENNReal.ofReal_le_ofReal ?_
      calc C₁₃ * (Lc * (3 : ℝ) ^ (m + 1)) ≤ (1 + C₁₃) * (Lc * (3 : ℝ) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h3m
        _ = (1 + C₁₃) * Lc * 3 * (3 : ℝ) ^ m := by ring
  exact key (unitVector k) (euclideanSq_unitVector k)

end QSH
