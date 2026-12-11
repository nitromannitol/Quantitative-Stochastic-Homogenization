import QuantitativeStochasticHomogenization.Ch05.Sec04.QuadraticFormWhiteNoise

/-!
# The gradient GFF `∇Ψ_e` of (5.126) on `L²` families

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.5, the definition of `V(·, e)` and (5.126), the limit object of Theorem 5.32.

The book defines `V(·, e)` by `p · V(·, e) = ½ (W(·, p + e, ā p) − W(·, p − e, ā p))`, linear in
`p` and in `e`, and `∇Ψ_e` by `−∇ · ā∇Ψ_e = ∇ · V(·, e)`, understood as in (5.12) and (5.49). For a
vector white noise `W` with the covariance of the entries of `Q` ((5.75)-(5.76)),
`V(G, e) = W(L_e G)` with `L_e = correctorNoiseMap ā e` (the approved definition), and, for `F`
with Helmholtz projection `P_ā F = G`, `∫ F · ∇Ψ_e = −V(G, e)` ((5.49) and (5.141) with the sign
of ruling R3, item 3). We prove:
* `L_e u = ½ (c(u + e, ā u) − c(u − e, ā u))` with `c = quadCoeff`: the defining identity of `V`
  (`correctorNoiseMap_toLp`), and `L_e` is linear in `e` (`correctorNoiseMap_add`,
  `correctorNoiseMap_smul`);
* `correctorGFFPairing W ā e G = −W(L_e G)` is measurable, almost surely linear in `G` and in `e`,
  a centred Gaussian with variance `∫ ⟪L_e G, K L_e G⟫`, and finitely many of them are jointly
  Gaussian.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `V(G, e) = W(L_e G)` (Section 5.5, before (5.126)): `L_e` has the entries
`½ (c(e_j + e, ā e_j) - c(e_j - e, ā e_j))` with `c = quadCoeff` (approved definition). -/
def correctorNoiseMap (A : Mat d) (e : Vec d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin ((d + d) * (d + d))) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin fun l j =>
    (1 / 2 : ℝ) * ((quadCoeff (unitVector j + e) (A.mulVec (unitVector j))).ofLp l -
      (quadCoeff (unitVector j - e) (A.mulVec (unitVector j))).ofLp l))

/-- The entries of `L_e` by polarization of `c`. -/
private theorem correctorNoiseMap_entry (A : Mat d) (e : Vec d) (l : Fin ((d + d) * (d + d)))
    (j : Fin d) :
    (1 / 2 : ℝ) * ((quadCoeff (unitVector j + e) (A.mulVec (unitVector j))).ofLp l -
      (quadCoeff (unitVector j - e) (A.mulVec (unitVector j))).ofLp l) =
    (1 / 2 : ℝ) * (pairVec (unitVector j) (A.mulVec (unitVector j)) (quadIndex l).1 *
        pairVec e 0 (quadIndex l).2 +
      pairVec e 0 (quadIndex l).1 *
        pairVec (unitVector j) (A.mulVec (unitVector j)) (quadIndex l).2) := by
  have h := quadCoeff_polarization (unitVector j) (A.mulVec (unitVector j)) e 0 l
  simp only [add_zero, sub_zero, PiLp.sub_apply] at h
  rw [← h]

/-- `∑ⱼ uⱼ (eⱼ, ā eⱼ) = (u, ā u)`. -/
private theorem sum_pairVec_unitVector (A : Mat d) (u : Vec d) (i : Fin (d + d)) :
    ∑ j, u j * pairVec (unitVector j) (A.mulVec (unitVector j)) i = pairVec u (A.mulVec u) i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [pairVec, Fin.append_left, unitVector, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp only [pairVec, Fin.append_right, unitVector, Matrix.mulVec_single_one, Matrix.col_apply]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The entries of `M u` for a matrix acting on Euclidean space. -/
private theorem ofLp_toEuclideanLin_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (l : Fin m) :
    (Matrix.toEuclideanLin M u).ofLp l = ∑ j, M l j * u.ofLp j :=
  rfl

/-- The entries of `L_e u`. -/
theorem correctorNoiseMap_apply (A : Mat d) (e : Vec d) (u : EuclideanSpace ℝ (Fin d))
    (l : Fin ((d + d) * (d + d))) :
    (correctorNoiseMap A e u).ofLp l =
      (1 / 2 : ℝ) * (pairVec u.ofLp (A.mulVec u.ofLp) (quadIndex l).1 *
          pairVec e 0 (quadIndex l).2 +
        pairVec e 0 (quadIndex l).1 * pairVec u.ofLp (A.mulVec u.ofLp) (quadIndex l).2) := by
  rw [← sum_pairVec_unitVector A u.ofLp (quadIndex l).1,
    ← sum_pairVec_unitVector A u.ofLp (quadIndex l).2, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  simp only [correctorNoiseMap, LinearMap.coe_toContinuousLinearMap']
  refine (ofLp_toEuclideanLin_apply _ u l).trans ?_
  simp only [correctorNoiseMap_entry]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The definition of `V(·, e)`** (Section 5.5, before (5.126)):
`L_e u = ½ (c(u + e, ā u) - c(u - e, ā u))`, so that `u · V(·, e) = W(L_e u)`. -/
theorem correctorNoiseMap_toLp (A : Mat d) (e u : Vec d) :
    correctorNoiseMap A e (WithLp.toLp 2 u) =
      (1 / 2 : ℝ) • (quadCoeff (u + e) (A.mulVec u) - quadCoeff (u - e) (A.mulVec u)) := by
  ext l
  have h := quadCoeff_polarization u (A.mulVec u) e 0 l
  simp only [add_zero, sub_zero, PiLp.sub_apply] at h
  simp only [correctorNoiseMap_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h]

private theorem pairVec_add_zero (e e' : Vec d) :
    pairVec (e + e') 0 = pairVec e 0 + pairVec e' 0 := by
  simpa using pairVec_add e 0 e' 0

private theorem pairVec_smul_zero (c : ℝ) (e : Vec d) : pairVec (c • e) 0 = c • pairVec e 0 := by
  simpa using pairVec_smul c e 0

/-- `e ↦ V(·, e)` is additive (Section 5.5). -/
theorem correctorNoiseMap_add (A : Mat d) (e e' : Vec d) :
    correctorNoiseMap A (e + e') = correctorNoiseMap A e + correctorNoiseMap A e' := by
  ext u l
  simp only [FunLike.coe_add, Pi.add_apply, PiLp.add_apply, correctorNoiseMap_apply,
    pairVec_add_zero, Pi.add_apply]
  ring

/-- `e ↦ V(·, e)` is homogeneous (Section 5.5). -/
theorem correctorNoiseMap_smul (A : Mat d) (c : ℝ) (e : Vec d) :
    correctorNoiseMap A (c • e) = c • correctorNoiseMap A e := by
  ext u l
  simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, correctorNoiseMap_apply,
    pairVec_smul_zero, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The gradient GFF of (5.126) on `L²` fields**: for `G = P_ā F`, `∫ F · ∇Ψ_e = −V(G, e)`
`= −W(L_e G)` ((5.49), (5.126); sign of ruling R3, item 3). -/
def correctorGFFPairing {Ω : Type*}
    (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) → Ω → ℝ)
    (A : Mat d) (e : Vec d) (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    Ω → ℝ :=
  fun o => -W ((correctorNoiseMap A e).compLp G) o

section Pairing

variable {Ω : Type*} [MeasurableSpace Ω] {Pw : Measure Ω} [IsProbabilityMeasure Pw]
  {K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ}
  {W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) → Ω → ℝ}

theorem measurable_correctorGFFPairing (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W)
    (A : Mat d) (e : Vec d) (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    Measurable (correctorGFFPairing W A e G) :=
  (hW.1 _).neg

/-- `∇Ψ_e` is almost surely additive in the test field. -/
theorem correctorGFFPairing_add_ae (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W) (A : Mat d)
    (e : Vec d) (G G' : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    correctorGFFPairing W A e (G + G') =ᵐ[Pw]
      correctorGFFPairing W A e G + correctorGFFPairing W A e G' := by
  have e1 : (correctorNoiseMap A e).compLp (G + G') =
      (correctorNoiseMap A e).compLp G + (correctorNoiseMap A e).compLp G' := by
    simpa using map_add ((correctorNoiseMap A e).compLpₗ 2 (volume : Measure (Vec d))) G G'
  filter_upwards [hW.ae_eq_add ((correctorNoiseMap A e).compLp G)
    ((correctorNoiseMap A e).compLp G')] with o h
  simp only [correctorGFFPairing, Pi.add_apply, e1, h]
  ring

/-- `∇Ψ_e` is almost surely homogeneous in the test field. -/
theorem correctorGFFPairing_smul_ae (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W) (A : Mat d)
    (e : Vec d) (c : ℝ) (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    correctorGFFPairing W A e (c • G) =ᵐ[Pw] c • correctorGFFPairing W A e G := by
  have e1 : (correctorNoiseMap A e).compLp (c • G) = c • (correctorNoiseMap A e).compLp G := by
    exact map_smul ((correctorNoiseMap A e).compLpₗ 2 (volume : Measure (Vec d))) c G
  filter_upwards [hW.ae_eq_smul c ((correctorNoiseMap A e).compLp G)] with o h
  simp only [correctorGFFPairing, Pi.smul_apply, smul_eq_mul, e1, h]
  ring

/-- `∇Ψ_e` is almost surely additive in the slope `e`. -/
theorem correctorGFFPairing_add_slope_ae (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W)
    (A : Mat d) (e e' : Vec d) (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    correctorGFFPairing W A (e + e') G =ᵐ[Pw]
      correctorGFFPairing W A e G + correctorGFFPairing W A e' G := by
  filter_upwards [hW.ae_eq_add ((correctorNoiseMap A e).compLp G)
    ((correctorNoiseMap A e').compLp G)] with o h
  simp only [correctorGFFPairing, Pi.add_apply, correctorNoiseMap_add,
    ContinuousLinearMap.add_compLp, h]
  ring

/-- `∇Ψ_e` is almost surely homogeneous in the slope `e`. -/
theorem correctorGFFPairing_smul_slope_ae (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W)
    (A : Mat d) (c : ℝ) (e : Vec d)
    (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    correctorGFFPairing W A (c • e) G =ᵐ[Pw] c • correctorGFFPairing W A e G := by
  filter_upwards [hW.ae_eq_smul c ((correctorNoiseMap A e).compLp G)] with o h
  simp only [correctorGFFPairing, Pi.smul_apply, smul_eq_mul, correctorNoiseMap_smul,
    ContinuousLinearMap.smul_compLp, h]
  ring

/-- **The law of `∫ F · ∇Ψ_e`**: a centred Gaussian with variance `∫ ⟪L_e G, K L_e G⟫`. -/
theorem map_correctorGFFPairing (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W) (A : Mat d)
    (e : Vec d) (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    Pw.map (correctorGFFPairing W A e G) =
      gaussianReal 0 (∫ x, ⟪(correctorNoiseMap A e).compLp G x,
        Matrix.toEuclideanLin K ((correctorNoiseMap A e).compLp G x)⟫).toNNReal := by
  have hm := hW.1 ((correctorNoiseMap A e).compLp G)
  rw [show correctorGFFPairing W A e G =
      (fun x : ℝ => -x) ∘ W ((correctorNoiseMap A e).compLp G) from rfl,
    ← Measure.map_map measurable_neg hm, hW.2.2, gaussianReal_map_neg, neg_zero]

/-- **The joint law of finitely many `∫ F_k · ∇Ψ_{e_k}`**: `(−∇Ψ_{e_k}(F_k))_k` is the centred
Gaussian vector with covariance `(∫ ⟪L_{e_k} G_k, K L_{e_l} G_l⟫)_{kl}`. -/
theorem map_neg_correctorGFFPairing_eq_multivariateGaussian
    (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw K W) (hK : K.PosSemidef) (A : Mat d) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : ι → Vec d)
    (G : ι → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    Pw.map (fun o => WithLp.toLp 2 fun k => -correctorGFFPairing W A (e k) (G k) o) =
      multivariateGaussian 0 fun k l =>
        ∫ x, ⟪(correctorNoiseMap A (e k)).compLp (G k) x,
          Matrix.toEuclideanLin K ((correctorNoiseMap A (e l)).compLp (G l) x)⟫ := by
  simp only [correctorGFFPairing, neg_neg]
  exact hW.map_eq_multivariateGaussian hK fun k => (correctorNoiseMap A (e k)).compLp (G k)

end Pairing

end QSH
