import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Identity
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectorTensorIdentity
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Dimension
import QuantitativeStochasticHomogenization.Ch03.Sec03.EllipsoidSmoothTransfer

/-!
# Corollary 8.21, (8.75), regime L: the equation of the frozen two-scale expansion

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.6, proof of (8.75) for large radii ("Caccioppoli, (8.70) and Lemma 8.24",
AKM 21418-21432), in its elliptic form: the identity of Lemma 6.7 at `ε = 1` for an expansion
with a smooth macroscopic function `v` and frozen constants, the identity behind the elliptic
Lemma 8.24 (AKM 20885-20960; the ball statements are in `Corollary821RegimeLBall.lean`):

`F̂ = v + ∑_k φ_k ∂_k v`, `∇F̂ = ∇v + ∑_k (∂_k v ∇φ_k + φ_k ∇∂_k v)`,
`∇ · (a∇F̂ + 𝐅) = ∇ · (ā∇v)` weakly in `ℝ^d`, `𝐅_i = ∑_{j,k} ∂_j∂_k v (S_{k,ij} - a_{ij} φ_k)`,

for potentials `φ_k` with weak gradients `Dφ_k` and skew matrix fields `S_k` whose rows have the
weak divergences `(a(e_k + Dφ_k))_i - (ā e_k)_i` (the flux correctors of (6.6), possibly shifted
by constants: the identity only uses these two properties). This is the computation of the proof
of Lemma 6.7 (`hasWeakDivergence_twoScale_explicit`) with `ε = 1` and the smooth function `v` in
place of the mollified `ζ_ε ∗ u`:

* `regL_hasWeakGradient_twoScale_smooth`: the weak gradient of `F̂`;
* `regL_hasWeakDivergence_twoScale_smooth`: `∇ · (a∇F̂ - ā∇v + 𝐅) = 0`, by the skew matrix field
  `M = ∑_k ∂_k v S_k` whose rows have the weak divergences `G_i` and the pointwise identity
  `twoScale_pointwise_identity` at `ε = 1`;
* `regL_hasWeakDivergence_aBar_gradient`: `∇ · (ā∇v) = ∑_{i,j} ā_{ij} ∂_i∂_j v` for smooth `v`;
* `regL_hasWeakDivergence_frozen`: the sum of the two.

Filled gap: the book states Lemma 8.24 for the parabolic expansion and leaves the elliptic case of
(8.75) to the reader (AKM 21443-21445).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem mulVec_unitVector_apply_regL (M : Mat d) (i k : Fin d) :
    (M.mulVec (unitVector k)) i = M i k := by
  simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]

/-- The frozen two-scale expansion `F̂ = v + ∑_k φ_k ∂_k v` with a smooth `v`. -/
def regLExpansion (v : Vec d → ℝ) (φ : Fin d → Vec d → ℝ) (x : Vec d) : ℝ :=
  v x + ∑ k : Fin d, φ k x * coordinateDerivative k v x

/-- The weak gradient `∇v + ∑_k (∂_k v ∇φ_k + φ_k ∇∂_k v)` of `regLExpansion v φ`. -/
def regLExpansionGrad (v : Vec d → ℝ) (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (x : Vec d) : Vec d :=
  gradient v x + ∑ k : Fin d, (coordinateDerivative k v x • Dφ k x +
    φ k x • gradient (coordinateDerivative k v) x)

/-- The field `𝐅_i = ∑_{j,k} ∂_j∂_k v (S_{k,ij} - a_{ij} φ_k)`. -/
def regLFlux (A : Vec d → Mat d) (v : Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (S : Fin d → Vec d → Mat d) (x : Vec d) : Vec d := fun i =>
  ∑ j : Fin d, ∑ k : Fin d, coordinateDerivative j (coordinateDerivative k v) x *
    (S k x i j - A x i j * φ k x)

/-- **The weak gradient of `F̂`** in `ℝ^d`. -/
theorem regL_hasWeakGradient_twoScale_smooth {φ : Fin d → Vec d → ℝ}
    {Dφ : Fin d → Vec d → Vec d} (hφ : ∀ k, HasWeakGradient Set.univ (φ k) (Dφ k))
    {v : Vec d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    HasWeakGradient Set.univ (regLExpansion v φ) (regLExpansionGrad v φ Dφ) := by
  have hk : ∀ k : Fin d, HasWeakGradient Set.univ (fun x => φ k x * coordinateDerivative k v x)
      (fun x => coordinateDerivative k v x • Dφ k x +
        φ k x • gradient (coordinateDerivative k v) x) :=
    fun k => (hφ k).mul_smooth (contDiff_coordinateDerivative_top hv k)
  have hs := HasWeakGradient.finsetSum Finset.univ (fun _ => (1 : ℝ)) (fun k _ => hk k)
  have h := hasWeakGradient_add (hasWeakGradient_of_contDiff (U := Set.univ) hv) hs
  have e1 : regLExpansion v φ = fun x => v x + ∑ k : Fin d, 1 *
      (φ k x * coordinateDerivative k v x) := by
    funext x
    simp only [regLExpansion, one_mul]
  have e2 : regLExpansionGrad v φ Dφ = fun x => gradient v x + ∑ k : Fin d, (1 : ℝ) •
      (coordinateDerivative k v x • Dφ k x + φ k x • gradient (coordinateDerivative k v) x) := by
    funext x
    simp only [regLExpansionGrad, one_smul]
  rw [e1, e2]
  exact h

/-- **The identity of Lemma 6.7 at `ε = 1` for a smooth macroscopic function**:
`a∇F̂ - ā∇v + 𝐅` is weakly divergence free in `ℝ^d`. -/
theorem regL_hasWeakDivergence_twoScale_smooth {A : Vec d → Mat d} {B : Mat d}
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d} {S : Fin d → Vec d → Mat d}
    (hrow : ∀ k i, HasWeakDivergence Set.univ (fun x m => S k x i m)
      (fun x => ((A x).mulVec (unitVector k + Dφ k x)) i - (B.mulVec (unitVector k)) i))
    (hskewS : ∀ k x i m, S k x i m = -S k x m i) {v : Vec d → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    HasWeakDivergence Set.univ
      (fun x => (A x).mulVec (regLExpansionGrad v φ Dφ x) - B.mulVec (gradient v x) +
        regLFlux A v φ S x) (fun _ => 0) := by
  have hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative k v) := fun k =>
    contDiff_coordinateDerivative_top hv k
  obtain ⟨M, hM⟩ : ∃ M : Vec d → Mat d, ∀ x i m, M x i m = ∑ k : Fin d,
      coordinateDerivative k v x * S k x i m := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Vec d → Vec d, ∀ x i, G x i = ∑ k : Fin d,
      (coordinateDerivative k v x *
        (((A x).mulVec (unitVector k + Dφ k x)) i - (B.mulVec (unitVector k)) i) +
        ∑ j, S k x i j * gradient (coordinateDerivative k v) x j) := ⟨_, fun _ _ => rfl⟩
  have hskew : ∀ x i m, M x i m = -M x m i := by
    intro x i m
    simp only [hM, hskewS _ x m i, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have hrowM : ∀ i, HasWeakDivergence Set.univ (fun x m => M x i m) (fun x => G x i) := by
    intro i
    have h := hasWeakDivergence_finset_sum_of Finset.univ
      (F := fun k x => coordinateDerivative k v x • fun m => S k x i m)
      (f := fun k x => coordinateDerivative k v x *
        (((A x).mulVec (unitVector k + Dφ k x)) i - (B.mulVec (unitVector k)) i) +
        dot (fun m => S k x i m) (gradient (coordinateDerivative k v) x))
      fun k _ => (hrow k i).smul_smooth (hg k)
    have e1 : (fun x m => M x i m) = fun x => ∑ k : Fin d, coordinateDerivative k v x •
        fun m => S k x i m := by
      funext x m
      simp [hM, Finset.sum_apply]
    have e2 : (fun x => G x i) = fun x => ∑ k : Fin d, (coordinateDerivative k v x *
        (((A x).mulVec (unitVector k + Dφ k x)) i - (B.mulVec (unitVector k)) i) +
        dot (fun m => S k x i m) (gradient (coordinateDerivative k v) x)) := by
      funext x
      rw [hG]
      rfl
    rw [e1, e2]
    exact h
  have h0 := hasWeakDivergence_zero_of_skew_rows hskew hrowM
  have hfield : (fun x => (A x).mulVec (regLExpansionGrad v φ Dφ x) - B.mulVec (gradient v x) +
      regLFlux A v φ S x) = G := by
    funext x i
    rw [hG]
    have key := twoScale_pointwise_identity (A x) B 1 (gradient v x)
      (fun k => coordinateDerivative k v x) (fun k => gradient (coordinateDerivative k v) x)
      (fun k => φ k x) (fun k => Dφ k x) (fun k => S k x) i
    have hz : ∑ j, (A x i j - B i j) * (gradient v x j - coordinateDerivative j v x) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [gradient]
    have hF : regLFlux A v φ S x i = -∑ j, ∑ k, gradient (coordinateDerivative k v) x j *
        (-S k x i j + A x i j * φ k x) := by
      simp only [regLFlux, gradient, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hG' : ∑ k, (coordinateDerivative k v x *
        (((A x).mulVec (unitVector k + Dφ k x)) i - (B.mulVec (unitVector k)) i) +
        ∑ j, S k x i j * gradient (coordinateDerivative k v) x j) =
        ∑ k, (coordinateDerivative k v x *
        (((A x).mulVec (unitVector k + Dφ k x)) i - (B.mulVec (unitVector k)) i) +
        ∑ j, (1 * S k x i j) * gradient (coordinateDerivative k v) x j) := by
      simp only [one_mul]
    have hgrad : regLExpansionGrad v φ Dφ x = gradient v x + ∑ k, (coordinateDerivative k v x •
        Dφ k x + (1 * φ k x) • gradient (coordinateDerivative k v) x) := by
      simp only [regLExpansionGrad, one_mul]
    rw [hG', Pi.add_apply, hF, hgrad]
    rw [hz, zero_add, one_mul] at key
    linarith [key]
  rw [hfield]
  exact h0

/-- **`∇ · (ā∇v) = ∑_{i,j} ā_{ij} ∂_i∂_j v`** weakly in `ℝ^d`, for smooth `v`. -/
theorem regL_hasWeakDivergence_aBar_gradient (B : Mat d) {v : Vec d → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    HasWeakDivergence Set.univ (fun x => B.mulVec (gradient v x))
      (fun x => ∑ i, ∑ j, B i j * coordinateDerivative i (coordinateDerivative j v) x) := by
  have hg : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative j v) := fun j =>
    contDiff_coordinateDerivative_top hv j
  have hcomp : ∀ i, (fun x => (B.mulVec (gradient v x)) i) =
      fun x => ∑ j, B i j * coordinateDerivative j v x := fun i => by
    funext x
    simp [Matrix.mulVec, dotProduct, gradient]
  have hsm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => (B.mulVec (gradient v x)) i) := fun i => by
    rw [hcomp i]
    exact ContDiff.sum fun j _ => contDiff_const.mul (hg j)
  have h := hasWeakDivergence_of_hasWeakGradient (U := Set.univ)
    (F := fun x => B.mulVec (gradient v x))
    (G := fun i => gradient (fun x => (B.mulVec (gradient v x)) i))
    fun i => hasWeakGradient_of_contDiff (hsm i)
  have e : (fun x => ∑ i, gradient (fun x => (B.mulVec (gradient v x)) i) x i) =
      fun x => ∑ i, ∑ j, B i j * coordinateDerivative i (coordinateDerivative j v) x := by
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    show coordinateDerivative i (fun x => (B.mulVec (gradient v x)) i) x = _
    rw [hcomp i, coordinateDerivative_sum_const_mul Finset.univ (B i)
      (fun j => (hg j).differentiable (by simp)) i x]
  rw [e] at h
  exact h

/-- **The frozen expansion solves `-∇ · a∇F̂ = ∇ · 𝐅 - ∇ · ā∇v`**: `∇ · (a∇F̂ + 𝐅) =
∑_{i,j} ā_{ij} ∂_i∂_j v` weakly in `ℝ^d` (the right side vanishes where `v` is `ā`-harmonic). -/
theorem regL_hasWeakDivergence_frozen {A : Vec d → Mat d} {B : Mat d}
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d} {S : Fin d → Vec d → Mat d}
    (hrow : ∀ k i, HasWeakDivergence Set.univ (fun x m => S k x i m)
      (fun x => ((A x).mulVec (unitVector k + Dφ k x)) i - (B.mulVec (unitVector k)) i))
    (hskewS : ∀ k x i m, S k x i m = -S k x m i) {v : Vec d → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    HasWeakDivergence Set.univ
      (fun x => (A x).mulVec (regLExpansionGrad v φ Dφ x) + regLFlux A v φ S x)
      (fun x => ∑ i, ∑ j, B i j * coordinateDerivative i (coordinateDerivative j v) x) := by
  have h := hasWeakDivergence_add
    (regL_hasWeakDivergence_twoScale_smooth (φ := φ) (Dφ := Dφ) hrow hskewS hv)
    (regL_hasWeakDivergence_aBar_gradient B hv)
  have e1 : (fun x => ((A x).mulVec (regLExpansionGrad v φ Dφ x) - B.mulVec (gradient v x) +
      regLFlux A v φ S x) + B.mulVec (gradient v x)) =
      fun x => (A x).mulVec (regLExpansionGrad v φ Dφ x) + regLFlux A v φ S x := by
    funext x
    abel
  have e2 : (fun x => (0 : ℝ) + ∑ i, ∑ j, B i j *
      coordinateDerivative i (coordinateDerivative j v) x) =
      fun x => ∑ i, ∑ j, B i j * coordinateDerivative i (coordinateDerivative j v) x := by
    funext x
    simp
  rw [e1, e2] at h
  exact h

end QSH
