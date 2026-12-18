import QuantitativeStochasticHomogenization.Ch05.Sec05.CorrectorGFF
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521

/-!
# Covariance of the corrector noise at a fixed slope

For the map `Lₑ` in (5.126), the covariance of the resulting vector white noise
is `Lₑᵀ K Lₑ`. This identifies the local gradient GFF model from Proposition 5.21
with the pairings of the corrector limit in Theorem 5.32.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace QSH

variable {d : ℕ}

private def correctorNoiseMatrix (A : Mat d) (e : Vec d) :
    Matrix (Fin ((d + d) * (d + d))) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm (correctorNoiseMap A e).toLinearMap

/-- Covariance of `V(·, e)`, the noise in (5.126). -/
def correctorNoiseCovariance (A : Mat d) (e : Vec d)
    (K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ) : Mat d :=
  (correctorNoiseMatrix A e)ᴴ * K * correctorNoiseMatrix A e

theorem correctorNoiseCovariance_posSemidef (A : Mat d) (e : Vec d)
    {K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ}
    (hK : K.PosSemidef) : (correctorNoiseCovariance A e K).PosSemidef :=
  hK.conjTranspose_mul_mul_same (correctorNoiseMatrix A e)

/-- Pairing the covariance with two vectors is equivalent to first applying `Lₑ` to both. -/
theorem inner_toEuclideanLin_correctorNoiseCovariance (A : Mat d) (e : Vec d)
    (K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, Matrix.toEuclideanLin (correctorNoiseCovariance A e K) y⟫ =
      ⟪correctorNoiseMap A e x, Matrix.toEuclideanLin K (correctorNoiseMap A e y)⟫ := by
  let B := correctorNoiseMatrix A e
  have hB : Matrix.toEuclideanLin B = (correctorNoiseMap A e).toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  change inner ℝ x (Matrix.toEuclideanLin (Bᴴ * K * B) y) = _
  rw [toLpLin_mul 2 2 2 (Bᴴ * K) B, LinearMap.comp_apply,
    toLpLin_mul 2 2 2 Bᴴ K, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hB]
  rfl

/-- The covariance identity for the `L²` classes carrying the Helmholtz projections. -/
theorem integral_inner_correctorNoiseMap_compLp (A : Mat d) (e : Vec d)
    (K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ)
    (G H : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    (∫ x, ⟪(correctorNoiseMap A e).compLp G x, Matrix.toEuclideanLin K
      ((correctorNoiseMap A e).compLp H x)⟫) =
      ∫ x, dot (G x).ofLp ((correctorNoiseCovariance A e K).mulVec (H x).ofLp) := by
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp' (correctorNoiseMap A e) G,
    ContinuousLinearMap.coeFn_compLp' (correctorNoiseMap A e) H] with x hG hH
  rw [hG, hH, ← inner_toEuclideanLin_correctorNoiseCovariance]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, star_trivial, dot]
  exact dotProduct_comm _ _

/-- The real law of a corrector GFF pairing at a fixed slope, expressed with its
`d × d` covariance. -/
theorem map_correctorGFFPairing_covariance {Ω : Type*} [MeasurableSpace Ω]
    {Pw : Measure Ω} [IsProbabilityMeasure Pw]
    {K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ}
    {W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2
      (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W) (A : Mat d) (e : Vec d)
    (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    Pw.map (correctorGFFPairing W A e G) = gaussianReal 0
      (∫ x, dot (G x).ofLp ((correctorNoiseCovariance A e K).mulVec (G x).ofLp)).toNNReal := by
  rw [map_correctorGFFPairing hW, integral_inner_correctorNoiseMap_compLp]

/-- Finitely many corrector limit pairings at one slope with their common covariance.
The minus sign in (5.126) leaves the law centred and preserves the covariance. -/
theorem map_correctorGFFPairing_eq_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {Pw : Measure Ω} [IsProbabilityMeasure Pw]
    {K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ}
    {W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2
      (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W) (hK : K.PosSemidef)
    (A : Mat d) (e : Vec d) {n : ℕ}
    (G : Fin n → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    Pw.map (fun o => WithLp.toLp 2 fun k => correctorGFFPairing W A e (G k) o) =
      multivariateGaussian 0
        (WhiteNoise.fieldCovMatrix (correctorNoiseCovariance A e K) (fun k x => (G k x).ofLp)) := by
  let V := fun f o => -W f o
  have hV : WhiteNoise.IsVectorWhiteNoise d _ Pw K V := by
    refine ⟨fun f => (hW.1 f).neg, ?_, ?_⟩
    · intro c f g
      filter_upwards [hW.2.1 c f g] with o h
      simp only [V, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      rw [h]
      ring
    · intro f
      change Pw.map ((fun x : ℝ => -x) ∘ W f) = _
      rw [← Measure.map_map measurable_neg (hW.1 f), hW.2.2, gaussianReal_map_neg, neg_zero]
  change Pw.map (fun o => WithLp.toLp 2 fun k => V ((correctorNoiseMap A e).compLp (G k)) o) = _
  rw [hV.map_eq_multivariateGaussian hK]
  congr 1
  ext k l
  exact integral_inner_correctorNoiseMap_compLp A e K (G k) (G l)

end QSH
