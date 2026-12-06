import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma109
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108
import QuantitativeStochasticHomogenization.Ch02.Sec03.HatNormAlgebra
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound
import QuantitativeStochasticHomogenization.Ch10.Sec03.HatNegativeEstimate
import QuantitativeStochasticHomogenization.Ch10.Sec04.SymmetricPart

/-!
# Section 10.4: the correctors `φ_{e,n}` from a response field, the pointwise algebra

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.4, (10.64)-(10.68).

For `S = (S₁, S₂)` in `S(□_m)` Lemma 10.9 gives `S₁ = G + G'` and `S₂ = aG - aᵀG'` with `G`, `G'`
the gradients of solutions of the equation of `a` and of its adjoint. This file records

* `blockMatVecMul_blockMatrixField_response`: `A(x)(G + G', aG - aᵀG') = (aG + aᵀG', G - G')`, hence
  `G = ½(π₁S + π₂AS)` and `aG = ½(π₂S + π₁AS)` (10.64)-(10.65);
* `hasWeakDivergence_smul_of_isSolutionOn`: the flux `a (K G)` of a solution is weakly divergence
  free (the passage from `IsNegDivergenceOn` to `HasWeakDivergence`, (10.67)-(10.68));
* `vectorHatNegativeSobolevNorm_smul_add_le`: the triangle inequality of the `Ĥ⁻¹` norm for
  `c (u + v)`;
* `exists_corrector_of_responseField`: for `S ∈ S(□_m)` and constants `e`, `b` the correctors
  `φ`, `Dφ ∈ H¹(□_m)` with `Dφ = K G - e`, flux `a (e + Dφ)` weakly divergence free, `φ` of mean
  zero, and the `Ĥ⁻¹(□_m)` norms of `Dφ` and of `a(e + Dφ) - b` bounded by `K/2` times the
  block norms of `S - (e, b)/K` and of `AS - (b, e)/K`.
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec blockMatVecMul)
open _root_.Homogenization.Book.Ch02 (blockMatrixField)

variable {d : ℕ} {Λ : ℝ}

/-- The algebra of the block matrix: for `s` invertible and `a = s + m`, `aᵀ = s - m`,
`[[s + mᵀ s⁻¹ m, -mᵀ s⁻¹], [-s⁻¹ m, s⁻¹]] (G + G', aG - aᵀG') = (aG + aᵀG', G - G')`. -/
theorem block_algebra_aux (s m : Mat d) (hs : IsUnit s.det) (G G' : Vec d) :
    (s + (-m) * s⁻¹ * m).mulVec (G + G') +
        (-((-m) * s⁻¹)).mulVec ((s + m).mulVec G - (s - m).mulVec G') =
      (s + m).mulVec G + (s - m).mulVec G' ∧
    (-(s⁻¹ * m)).mulVec (G + G') + s⁻¹.mulVec ((s + m).mulVec G - (s - m).mulVec G') =
      G - G' := by
  have hinv : ∀ w : Vec d, s⁻¹.mulVec (s.mulVec w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hs, Matrix.one_mulVec]
  have key : (s + m).mulVec G - (s - m).mulVec G' - m.mulVec (G + G') = s.mulVec (G - G') := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub]
    abel
  have h2 : (-(s⁻¹ * m)).mulVec (G + G') + s⁻¹.mulVec ((s + m).mulVec G - (s - m).mulVec G') =
      s⁻¹.mulVec ((s + m).mulVec G - (s - m).mulVec G' - m.mulVec (G + G')) := by
    simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  have hw : s⁻¹.mulVec ((s + m).mulVec G - (s - m).mulVec G' - m.mulVec (G + G')) = G - G' := by
    rw [key, hinv]
  refine ⟨?_, by rw [h2, hw]⟩
  have h1 : (s + (-m) * s⁻¹ * m).mulVec (G + G') +
        (-((-m) * s⁻¹)).mulVec ((s + m).mulVec G - (s - m).mulVec G') =
      s.mulVec (G + G') + m.mulVec
        (s⁻¹.mulVec ((s + m).mulVec G - (s - m).mulVec G' - m.mulVec (G + G'))) := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.neg_mulVec,
      Matrix.neg_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, neg_neg]
    abel
  rw [h1, hw]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

/-- **(10.64)-(10.65), pointwise**: for `S₁ = G + G'` and `S₂ = aG - aᵀG'` the block matrix `A(x)`
of (10.19) gives `A(x)(S₁, S₂) = (aG + aᵀG', G - G')`. -/
theorem blockMatVecMul_blockMatrixField_response {D : _root_.Homogenization.Book.Ch02.Domain d}
    (a : GeneralCoefficientField d Λ) (x : Vec d) (G G' : Vec d) :
    blockMatVecMul (blockMatrixField (a.toCGCoeffOn D) x)
        (G + G', (a x).mulVec G - (a x).transpose.mulVec G') =
      ((a x).mulVec G + (a x).transpose.mulVec G', G - G') := by
  have hs := a.isUnit_det_symmetricPart' x
  have hax : a x = symmetricPart (a x) + antisymmetricPart (a x) :=
    (symmetricPart_add_antisymmetricPart (a x)).symm
  have hT : (a x).transpose = symmetricPart (a x) - antisymmetricPart (a x) := by
    unfold symmetricPart antisymmetricPart
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  have hmT := antisymmetricPart_transpose (a x)
  have hmv : ∀ (M : Mat d) (v : Vec d), _root_.Homogenization.matVecMul M v = M.mulVec v :=
    fun M v => rfl
  have hA : blockMatVecMul (blockMatrixField (a.toCGCoeffOn D) x)
        (G + G', (a x).mulVec G - (a x).transpose.mulVec G') =
      ((symmetricPart (a x) + (-antisymmetricPart (a x)) * (symmetricPart (a x))⁻¹ *
          antisymmetricPart (a x)).mulVec (G + G') +
        (-((-antisymmetricPart (a x)) * (symmetricPart (a x))⁻¹)).mulVec
          ((a x).mulVec G - (a x).transpose.mulVec G'),
       (-((symmetricPart (a x))⁻¹ * antisymmetricPart (a x))).mulVec (G + G') +
        (symmetricPart (a x))⁻¹.mulVec ((a x).mulVec G - (a x).transpose.mulVec G')) := by
    simp only [_root_.Homogenization.Book.Ch02.blockMatrixField, a.toCGCoeffOn_apply,
      GeneralCoefficientField.symmPart_eq, GeneralCoefficientField.skewPart_eq,
      blockMatVecMul, hmv, _root_.Homogenization.matTranspose, hmT]
  rw [hA]
  obtain ⟨hA1, hA2⟩ := block_algebra_aux (symmetricPart (a x)) (antisymmetricPart (a x)) hs G G'
  rw [← hax, ← hT] at hA1 hA2
  exact Prod.ext hA1 hA2

/-- **The flux of a solution is weakly divergence free** (the passage from `IsNegDivergenceOn` to
`HasWeakDivergence`, since a test function lies in `H¹₀`), for the flux `a (K G)`. -/
theorem hasWeakDivergence_smul_of_isSolutionOn (a : GeneralCoefficientField d Λ) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {u : Vec d → ℝ} {G : Vec d → Vec d}
    (h : IsSolutionOn (fun x => a x) U u G) (K : ℝ) :
    HasWeakDivergence U (fun x => (a x).mulVec (K • G x)) (fun _ => 0) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hG : MemLp (fun x => K • G x) 2 (volume.restrict U) := h.1.2.1.const_smul K
  have hF := a.memLp_mulVec hG
  refine ⟨fun i => IntegrableOn.locallyIntegrableOn ((hF.eval i).integrable one_le_two),
    locallyIntegrableOn_zero, fun φ hφ => ?_⟩
  simp only [zero_mul, integral_zero, neg_zero]
  have h0 := h.2 φ (gradient φ) hφ.h01
  have e : ∀ x, dot ((a x).mulVec (K • G x)) (gradient φ x) =
      K * dot (gradient φ x) ((a x).mulVec (G x)) := fun x => by
    show (a x).mulVec (K • G x) ⬝ᵥ gradient φ x = K * (gradient φ x ⬝ᵥ (a x).mulVec (G x))
    simp only [Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm]
  simp_rw [e]
  rw [integral_const_mul, h0, mul_zero]

/-- The triangle inequality of the vector `Ĥ⁻¹(U)` norm for `c (u + v)`, with `u`, `v` in `L²(U)`. -/
theorem vectorHatNegativeSobolevNorm_smul_add_le {U : Set (Vec d)} {F u v : Vec d → Vec d}
    (c : ℝ) (hu : ∀ j, MemLp (fun x => u x j) 2 (volume.restrict U))
    (hv : ∀ j, MemLp (fun x => v x j) 2 (volume.restrict U))
    (hF : F =ᵐ[volume.restrict U] fun x => c • (u x + v x)) :
    vectorHatNegativeSobolevNorm U F ≤
      ENNReal.ofReal |c| * (vectorHatNegativeSobolevNorm U u + vectorHatNegativeSobolevNorm U v) := by
  rw [vectorHatNegativeSobolevNorm_congr_ae hF]
  unfold vectorHatNegativeSobolevNorm
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := TwoScale.hatNegativeSobolevNorm_const_mul_le U c (fun x => u x j + v x j)
  have h2 := hatNegativeSobolevNorm_add_le (hu j) (hv j)
  have e : (fun x => (c • (u x + v x)) j) = fun x => c * (u x j + v x j) := rfl
  rw [e]
  exact h1.trans (mul_le_mul' le_rfl h2)

theorem euclideanSq_neg_smul_aux (t : ℝ) (v : Vec d) :
    euclideanSq ((-t) • v) = t ^ 2 * euclideanSq v := by
  unfold euclideanSq dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The correctors of (10.66) from a response field.** Let `S = (S₁, S₂) ∈ S(□_m)`, `e`, `b`
vectors and `K > 0`. There are `φ, Dφ ∈ H¹(□_m)` with `Dφ = K G - e` (`G` the gradient of
Lemma 10.9), the flux `a(e + Dφ) = K aG` weakly divergence free in `□_m`, `φ` of mean zero on
`□_m`, and `‖Dφ‖_{Ĥ⁻¹(□_m)} + ‖a(e + Dφ) - b‖_{Ĥ⁻¹(□_m)}` at most `K/2` times
`‖S - (e, b)/K‖ + ‖AS - (b, e)/K‖` (block norms), by `G = ½(π₁S + π₂AS)` and
`aG = ½(π₂S + π₁AS)`. -/
theorem exists_corrector_of_responseField (a : GeneralCoefficientField d Λ) [NeZero d] (m : ℕ)
    {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseField (triadicCube d m) S₁ S₂) (e b : Vec d)
    {K : ℝ} (hK : 0 < K) :
    ∃ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d), H1 (triadicCube d m) φ Dφ ∧
      HasWeakDivergence (triadicCube d m) (fun x => (a x).mulVec (e + Dφ x)) (fun _ => 0) ∧
      (⨍ x in triadicCube d m, φ x) = 0 ∧
      vectorHatNegativeSobolevNorm (triadicCube d m) Dφ +
          vectorHatNegativeSobolevNorm (triadicCube d m)
            (fun x => (a x).mulVec (e + Dφ x) - b) ≤
        ENNReal.ofReal (K / 2) *
          (hatNegativeBlockNorm (triadicCube d m) S₁ S₂ (K⁻¹ • e, K⁻¹ • b) +
            hatNegativeBlockNorm (triadicCube d m)
              (fun x => (blockMatVecMul
                (blockMatrixField (a.toCGCoeffOn (triadicCubeDomain d m)) x) (S₁ x, S₂ x)).1)
              (fun x => (blockMatVecMul
                (blockMatrixField (a.toCGCoeffOn (triadicCubeDomain d m)) x) (S₁ x, S₂ x)).2)
              (K⁻¹ • b, K⁻¹ • e)) := by
  obtain ⟨u, G, u', G', hu, hu', h1, h2⟩ := (a.lemma_10_9 (triadicCubeDomain d m) S₁ S₂).1 hS
  have hUt : volume (triadicCube d m) ≠ ⊤ := volume_triadicCube_ne_top d m
  have hU0 : volume (triadicCube d m) ≠ 0 := volume_triadicCube_ne_zero d m
  have hUb : Bornology.IsBounded (triadicCube d m) := isBounded_triadicCube m
  have : IsFiniteMeasure (volume.restrict (triadicCube d m)) := isFiniteMeasure_restrict.mpr hUt
  have h1' : S₁ =ᵐ[volume.restrict (triadicCube d m)] fun x => G x + G' x := h1
  have h2' : S₂ =ᵐ[volume.restrict (triadicCube d m)]
      fun x => (a x).mulVec (G x) - (a x).transpose.mulVec (G' x) := h2
  have hGu : H1 (triadicCube d m) u G := hu.1
  -- the correctors
  obtain ⟨f, hf⟩ : ∃ f : Vec d → ℝ, f = fun x => K * u x + (-1) * dot e x := ⟨_, rfl⟩
  have hH : H1 (triadicCube d m) f (fun x => K • G x + (-1 : ℝ) • e) := by
    rw [hf]; exact hGu.linearCombination (H1.linear hUb e) K (-1)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ⨍ x in triadicCube d m, f x := ⟨_, rfl⟩
  have hfi : Integrable f (volume.restrict (triadicCube d m)) := hH.1.integrable one_le_two
  have hmean : (⨍ x in triadicCube d m, (f x - M)) = 0 := by
    have hv : (volume.real (triadicCube d m)) ≠ 0 :=
      (ENNReal.toReal_pos hU0 hUt).ne'
    rw [setAverage_eq, integral_sub hfi (integrable_const M), setIntegral_const, smul_sub,
      smul_smul, inv_mul_cancel₀ hv, one_smul, hM, setAverage_eq, sub_self]
  have hfl : ∀ x, e + (K • G x + (-1 : ℝ) • e) = K • G x := fun x => by
    rw [neg_one_smul]; abel
  have hdiv : HasWeakDivergence (triadicCube d m)
      (fun x => (a x).mulVec (e + (K • G x + (-1 : ℝ) • e))) (fun _ => 0) := by
    simpa only [hfl] using hasWeakDivergence_smul_of_isSolutionOn a hUt hu K
  obtain ⟨AS, hASd⟩ : ∃ AS : Vec d → BlockVec d, ∀ x, AS x = blockMatVecMul
      (blockMatrixField (a.toCGCoeffOn (triadicCubeDomain d m)) x) (S₁ x, S₂ x) :=
    ⟨fun x => _, fun x => rfl⟩
  refine ⟨fun x => f x - M, fun x => K • G x + (-1 : ℝ) • e, hH.sub_const hUt M, hdiv, hmean, ?_⟩
  simp only [← hASd]
  have hgood : ∀ᵐ x ∂(volume.restrict (triadicCube d m)), S₁ x = G x + G' x ∧
      S₂ x = (a x).mulVec (G x) - (a x).transpose.mulVec (G' x) := by
    filter_upwards [h1', h2'] with x hx1 hx2 using ⟨hx1, hx2⟩
  have hAS : ∀ᵐ x ∂(volume.restrict (triadicCube d m)),
      AS x = ((a x).mulVec (G x) + (a x).transpose.mulVec (G' x), G x - G' x) := by
    filter_upwards [hgood] with x hx
    rw [hASd, hx.1, hx.2]
    exact blockMatVecMul_blockMatrixField_response a x _ _
  have hS1 : MemLp S₁ 2 (volume.restrict (triadicCube d m)) := hS.1.1
  have hS2 : MemLp S₂ 2 (volume.restrict (triadicCube d m)) := hS.2.1.1
  have hGL : MemLp G 2 (volume.restrict (triadicCube d m)) := hu.1.2.1
  have hG'L : MemLp G' 2 (volume.restrict (triadicCube d m)) := hu'.1.2.1
  have hFa := a.memLp_mulVec hGL
  have hv1 : MemLp (fun x => (AS x).2 - K⁻¹ • e) 2 (volume.restrict (triadicCube d m)) := by
    refine MemLp.ae_eq ?_ ((hGL.sub hG'L).sub (memLp_const (K⁻¹ • e)))
    filter_upwards [hAS] with x hx
    simp only [Pi.sub_apply, hx]
  have hv2 : MemLp (fun x => (AS x).1 - K⁻¹ • b) 2 (volume.restrict (triadicCube d m)) := by
    refine MemLp.ae_eq ?_ (((hFa.const_smul (2 : ℝ)).sub hS2).sub (memLp_const (K⁻¹ • b)))
    filter_upwards [hgood, hAS] with x hg ha
    simp only [Pi.sub_apply, Pi.smul_apply, ha, hg.2]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hDae : (fun x => K • G x + (-1 : ℝ) • e) =ᵐ[volume.restrict (triadicCube d m)]
      fun x => (K / 2) • ((S₁ x - K⁻¹ • e) + ((AS x).2 - K⁻¹ • e)) := by
    filter_upwards [hgood, hAS] with x hg ha
    simp only [ha, hg.1]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hFae : (fun x => (a x).mulVec (e + (K • G x + (-1 : ℝ) • e)) - b) =ᵐ[volume.restrict
      (triadicCube d m)] fun x => (K / 2) • ((S₂ x - K⁻¹ • b) + ((AS x).1 - K⁻¹ • b)) := by
    filter_upwards [hgood, hAS] with x hg ha
    simp only [hfl, Matrix.mulVec_smul, ha, hg.2]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hD := vectorHatNegativeSobolevNorm_smul_add_le (K / 2) (u := fun x => S₁ x - K⁻¹ • e)
    (v := fun x => (AS x).2 - K⁻¹ • e) (fun j => (hS1.sub (memLp_const (K⁻¹ • e))).eval j)
    (fun j => hv1.eval j) hDae
  have hF := vectorHatNegativeSobolevNorm_smul_add_le (K / 2) (u := fun x => S₂ x - K⁻¹ • b)
    (v := fun x => (AS x).1 - K⁻¹ • b) (fun j => (hS2.sub (memLp_const (K⁻¹ • b))).eval j)
    (fun j => hv2.eval j) hFae
  refine (add_le_add hD hF).trans (le_of_eq ?_)
  unfold hatNegativeBlockNorm
  dsimp only
  rw [abs_of_pos (by positivity)]
  ring

end QSH
