import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Terminal
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Identity
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeFromObservation
import QuantitativeStochasticHomogenization.AppB.W2pBasic

/-!
# Lemma 9.19, Step 1: the flux-corrector identity behind (9.87), at one coefficient field

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23766-23790:
"First, by an application of Lemma 6.7 with ε = (t′)^{−1/2} and some computations omitted for
brevity, we obtain, for each t′ ∈ (t, t + s − 1), [(9.87)] where f(t′, z, y) := ∑_{i,j,k}
|S_{e_k,ji}(z) − (S_{e_k,ji})_{E_{t′}}| (9.88), g(t′, z, y) := ∑_{i,j,k} |a_ij(z)(φ_{e_k}(z) −
(φ_{e_k} ∗ Φ(t′, ·))(y))| (9.89) ... We remark that Lemma 6.7 refers to the function
S_{e_k,ji}(z) − (S_{e_k,ji} ∗ Φ(t′, ·))(0) rather than S_{e_k,ji}(z) − (S_{e_k,ji})_{E_{t′}}, but we
are free to make this replacement while keeping the validity of the lemma by the skew-symmetry of
S_{e_k}."

Difference of form (lc-chk2 L919-RQ2, FORCED): Lemma 6.7 cannot be applied literally to K (no
mollifier); its identity (6.30) is done for K. The ∂ₜ/ā∇Q computations the book omits are written
out. Lemma 6.7 in the
library (`lemma_6_7_statement`) is the ε-scaled, mollified expansion, which `K` (9.59) is not, so
the computation is done directly for `K`, by the same identity (6.27): with the flux identity
`a(e_k + ∇φ_k) − ā e_k = ∇·S_k` (6.6) and the skew-symmetry of `S_k` (6.5),
`a∇K = ā∇Q + ∑_k ∂_kQ (a(e_k + ∇φ_k) − ā e_k) + ∑_k (φ_k − c_k) a∇∂_kQ`
(`mulVec_twoScaleGrad`, pointwise), and the field
`∂_kQ (a(e_k + ∇φ_k) − ā e_k) + (S_k − c)∇∂_kQ` (the row divergence of the skew field
`∂_kQ (S_k − c)`) is weakly divergence free (`hasWeakDivergence_fluxField`), so that, tested
against `P(t + s − t′, x, ·)`, the flux term is `−∫ (S_k − c)∇∂_kQ · ∇_zP` with any constant
matrix `c` (`integral_dot_eq_zero_of_divFree`); this is the replacement of the remark, since the
divergence-free field does not see `c`.

All statements here are deterministic, at one coefficient field `a`, with the flux correctors and
the Green function slice as data.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-! ## Product rule for weak divergences with a smooth factor on `ℝ^d` -/

/-- **Product rule for weak divergences on `ℝ^d`** with a smooth factor `ζ` (no compact support
needed: the tests are compactly supported). `∇·(ζF) = ζ ∇·F + F·∇ζ`. -/
theorem hasWeakDivergence_smooth_smul_univ {F : Vec d → Vec d} {f ζ : Vec d → ℝ}
    (H : HasWeakDivergence univ F f) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) :
    HasWeakDivergence univ (fun x => ζ x • F x)
      (fun x => ζ x * f x + dot (F x) (gradient ζ x)) := by
  have hdζ := contDiff_top_coordinateDerivative hζ
  have hLI : ∀ {g c : Vec d → ℝ}, LocallyIntegrableOn g univ volume → Continuous c →
      LocallyIntegrableOn (fun x => c x * g x) univ volume := by
    intro g c hg hc
    rw [locallyIntegrableOn_univ] at hg ⊢
    exact LocallyIntegrable.continuous_mul hc hg
  refine ⟨fun i => hLI (H.1 i) hζ.continuous, ?_, fun ψ hψ => ?_⟩
  · refine (hLI H.2.1 hζ.continuous).add ?_
    show LocallyIntegrableOn (fun x => ∑ i, F x i * coordinateDerivative i ζ x) univ volume
    rw [locallyIntegrableOn_univ]
    refine locallyIntegrable_finsetSum _ fun i _ => ?_
    have h := hLI (H.1 i) (hdζ i).continuous
    rw [locallyIntegrableOn_univ] at h
    simpa only [mul_comm] using h
  have hχ := hψ.smooth_mul hζ
  have key : (∫ x in univ, dot (F x) (gradient (fun y => ζ y * ψ y) x)) =
      -(∫ x in univ, f x * (ζ x * ψ x)) := H.2.2 _ hχ
  have IA : IntegrableOn (fun x => dot (F x) (gradient (fun y => ζ y * ψ y) x)) univ volume := by
    show IntegrableOn (fun x => ∑ i, F x i * coordinateDerivative i (fun y => ζ y * ψ y) x)
      univ volume
    exact integrable_finsetSum _ fun i _ =>
      integrableOn_mul_spatialTest (H.1 i) (isSpatialTest_coordinateDerivative hχ i)
  have IB : IntegrableOn (fun x => ∑ i, F x i * (coordinateDerivative i ζ x * ψ x)) univ volume :=
    integrable_finsetSum _ fun i _ =>
      integrableOn_mul_spatialTest (H.1 i) (hψ.smooth_mul (hdζ i))
  have IC : IntegrableOn (fun x => f x * (ζ x * ψ x)) univ volume :=
    integrableOn_mul_spatialTest H.2.1 hχ
  have e1 : ∀ x, dot (ζ x • F x) (gradient ψ x) =
      dot (F x) (gradient (fun y => ζ y * ψ y) x) -
        ∑ i, F x i * (coordinateDerivative i ζ x * ψ x) := by
    intro x
    simp only [dot, gradient, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordinateDerivative_mul' (hζ.differentiable (by simp)) (hψ.1.differentiable (by simp)) i x]
    ring
  have e2 : ∀ x, (ζ x * f x + dot (F x) (gradient ζ x)) * ψ x =
      f x * (ζ x * ψ x) + ∑ i, F x i * (coordinateDerivative i ζ x * ψ x) := by
    intro x
    simp only [dot, gradient, add_mul, Finset.sum_mul]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ => by ring)
  show (∫ x in univ, dot (ζ x • F x) (gradient ψ x)) =
    -(∫ x in univ, (ζ x * f x + dot (F x) (gradient ζ x)) * ψ x)
  simp_rw [e1, e2]
  rw [integral_sub IA IB, integral_add IC IB, key]
  ring

/-! ## The skew field `∂_kQ (S_k − c)` and its divergence-free row divergence -/

/-- **The centred flux corrector, made skew everywhere**: `((S_ij − c_ij) − (S_ji − c_ji))/2`.
Where `S + Sᵀ` is constant and `c + cᵀ` is the same constant, it equals `S − c`; in every case
`|M_ij| ≤ (|S_ij − c_ij| + |S_ji − c_ji|)/2` (`abs_skewCentered_le`). -/
def skewCentered (S : Vec d → Mat d) (c : Mat d) (x : Vec d) : Mat d :=
  Matrix.of fun i j => ((S x i j - c i j) - (S x j i - c j i)) / 2

theorem skewCentered_skew (S : Vec d → Mat d) (c : Mat d) (x : Vec d) (i j : Fin d) :
    skewCentered S c x i j = -skewCentered S c x j i := by
  simp only [skewCentered, Matrix.of_apply]
  ring

theorem abs_skewCentered_le (S : Vec d → Mat d) (c : Mat d) (x : Vec d) (i j : Fin d) :
    |skewCentered S c x i j| ≤ (|S x i j - c i j| + |S x j i - c j i|) / 2 := by
  simp only [skewCentered, Matrix.of_apply, abs_div, abs_two]
  gcongr
  exact abs_sub _ _

/-- **The columns of a flux corrector**: if every row `i` of `S` has weak divergence `F_i` and
`S + Sᵀ` is almost everywhere constant ((6.5)), then column `i` has weak divergence `−F_i`. -/
theorem hasWeakDivergence_column {S : Vec d → Mat d} {F : Vec d → Vec d}
    (hrow : ∀ i, HasWeakDivergence univ (fun x m => S x i m) (fun x => F x i))
    (hsym : ∀ i j, ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)), S x i j + S x j i = C) (i : Fin d) :
    HasWeakDivergence univ (fun x m => S x m i) (fun x => -F x i) := by
  choose C hC using hsym
  have hcol : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ m, S x i m + S x m i = C i m :=
    ae_all_iff.2 fun m => hC i m
  have h := hasWeakDivergence_sub (hasWeakDivergence_const (fun m => C i m)) (hrow i)
  refine h.congr_ae ?_ (Eventually.of_forall fun x => by simp)
  filter_upwards [hcol] with x hx
  funext m
  have := hx m
  simp only [Pi.sub_apply]
  linarith

/-- **The rows of `∂_kQ · skewCentered S c`**: row `i` has weak divergence
`ζ F_i + ∑_m M_im ∂_mζ`, `M = skewCentered S c`. -/
theorem hasWeakDivergence_skewCentered_row {S : Vec d → Mat d} {F : Vec d → Vec d}
    (hrow : ∀ i, HasWeakDivergence univ (fun x m => S x i m) (fun x => F x i))
    (hsym : ∀ i j, ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)), S x i j + S x j i = C)
    (c : Mat d) {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (i : Fin d) :
    HasWeakDivergence univ (fun x m => ζ x * skewCentered S c x i m)
      (fun x => ζ x * F x i + dot (fun m => skewCentered S c x i m) (gradient ζ x)) := by
  have h1 := hasWeakDivergence_sub (hrow i) (hasWeakDivergence_const (fun m => c i m))
  have h2 := hasWeakDivergence_sub (hasWeakDivergence_column hrow hsym i)
    (hasWeakDivergence_const (fun m => c m i))
  have h3 := hasWeakDivergence_const_smul (hasWeakDivergence_sub h1 h2) (1 / 2)
  have h4 : HasWeakDivergence univ (fun x m => skewCentered S c x i m) (fun x => F x i) := by
    refine h3.congr_ae (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · funext m
      simp only [skewCentered, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    · simp only
      ring
  have h5 := hasWeakDivergence_smooth_smul_univ h4 hζ
  refine h5.congr_ae (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => rfl)
  funext m
  simp only [Pi.smul_apply, smul_eq_mul]

/-- **The flux field of one corrector direction**:
`q = ζ F + (skewCentered S c)∇ζ`, the row divergence of `ζ (S − c)`; with `ζ = ∂_kQ` and
`F = a(e_k + ∇φ_k) − ā e_k` it is `∇·(∂_kQ (S_k − c))`. -/
def fluxField (S : Vec d → Mat d) (c : Mat d) (F : Vec d → Vec d) (ζ : Vec d → ℝ) (x : Vec d) :
    Vec d :=
  fun i => ζ x * F x i + dot (fun m => skewCentered S c x i m) (gradient ζ x)

/-- **The flux field is weakly divergence free**: the row divergence of a skew matrix field
(the computation behind (6.27), with the skew-symmetry (6.5) of `S`). -/
theorem hasWeakDivergence_fluxField {S : Vec d → Mat d} {F : Vec d → Vec d}
    (hrow : ∀ i, HasWeakDivergence univ (fun x m => S x i m) (fun x => F x i))
    (hsym : ∀ i j, ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)), S x i j + S x j i = C)
    (c : Mat d) {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) :
    HasWeakDivergence univ (fluxField S c F ζ) (fun _ => 0) := by
  refine hasWeakDivergence_zero_of_skew_rows
    (M := fun x => Matrix.of fun i m => ζ x * skewCentered S c x i m) (fun x i j => ?_)
    (fun i => ?_)
  · simp only [Matrix.of_apply]
    rw [skewCentered_skew S c x i j, mul_neg]
  · exact hasWeakDivergence_skewCentered_row hrow hsym c hζ i

/-- `dot (fluxField S c F ζ x) v = ζ x · (F x · v) + (skewCentered S c x ∇ζ) · v`. -/
theorem dot_fluxField (S : Vec d → Mat d) (c : Mat d) (F : Vec d → Vec d) (ζ : Vec d → ℝ)
    (x v : Vec d) :
    dot (fluxField S c F ζ x) v =
      ζ x * dot (F x) v + dot ((skewCentered S c x).mulVec (gradient ζ x)) v := by
  simp only [fluxField, dot, Matrix.mulVec, dotProduct, Finset.mul_sum, add_mul,
    Finset.sum_add_distrib, mul_assoc]

/-! ## A divergence-free field tested against a slice of the Green function -/

/-- **`∫ q · ∇u = 0`** for a weakly divergence-free `q ∈ L²_loc` and `u ∈ H¹_loc` with `q·∇u` and
`u q` integrable: `integral_mul_dot_grad_eq_neg` with the test `Φ ≡ 1` (a cut-off `χ(·/R)u` and
`R → ∞`). -/
theorem integral_dot_eq_zero_of_divFree {q : Vec d → Vec d}
    (hq : HasWeakDivergence univ q (fun _ => 0))
    (hqL : ∀ R : ℝ, 0 < R → ∀ i, MemLp (fun x => q x i) 2 (volume.restrict (ball 0 R)))
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ u g)
    (huL : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)))
    (hgL : ∀ R : ℝ, 0 < R → ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R)))
    (hA : Integrable fun x => dot (q x) (g x)) (hF' : ∀ k, Integrable fun x => u x * q x k) :
    ∫ x, dot (q x) (g x) = 0 := by
  have hg0 : ∀ x, gradient (fun _ : Vec d => (1 : ℝ)) x = 0 := fun x => by
    funext i
    simp [gradient, coordinateDerivative]
  have h := integral_mul_dot_grad_eq_neg hq hqL hw huL hgL (Φ := fun _ => 1) contDiff_const
    (by simpa using hA) (by simp only [hg0]; simp [dot])
    (fun k => by simpa using hF' k)
  simp only [hg0, one_mul] at h
  simpa [dot] using h

/-! ## The pointwise algebra of `a∇K` -/

/-- **`a∇K = ā∇Q + ∑_k ∂_kQ (a(e_k + ∇φ_k) − ā e_k) + ∑_k (φ_k − c_k) a∇∂_kQ`**, pointwise
(the first line of the computation (6.27) for `K`), with `∇K` written as in
`twoScaleFirstMomentGrad`: `∇Q + ∑_k (∂_kQ ∇φ_k + (φ_k − c_k)∇∂_kQ)`. -/
theorem mulVec_twoScaleGrad (a A : Mat d) (Q : Vec d → ℝ) (φv c : Fin d → ℝ)
    (Dφv : Fin d → Vec d) (z : Vec d) :
    a.mulVec (gradient Q z + ∑ k : Fin d,
        (coordinateDerivative k Q z • Dφv k +
          (φv k - c k) • gradient (coordinateDerivative k Q) z)) =
      A.mulVec (gradient Q z) +
        ∑ k : Fin d, coordinateDerivative k Q z •
          (a.mulVec (unitVector k + Dφv k) - A.mulVec (unitVector k)) +
        ∑ k : Fin d, (φv k - c k) • a.mulVec (gradient (coordinateDerivative k Q) z) := by
  have hg : gradient Q z = ∑ k : Fin d, coordinateDerivative k Q z • unitVector k := by
    rw [sum_smul_unitVector_919]
    rfl
  rw [hg]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-! ## The identity (9.87) at one time slice, before the bounds -/

/-- **The flux term of (9.87)**, tested against a slice `u = P(t + s − t′, x, ·)` with weak gradient
`g = ∇_zP`: for `K = Q + ∑_k (φ_k − c_k)∂_kQ` (`∇K` as in `twoScaleFirstMomentGrad`),
`∫ a∇K · g = ∫ ā∇Q · g − ∑_k ∫ (S_k − c'_k)∇∂_kQ · g + ∑_k ∫ (φ_k − c_k) a∇∂_kQ · g`,
with `S_k − c'_k` made skew (`skewCentered`) and any constant matrices `c'_k` (the remark after
(9.89)). Hypotheses: (6.6) (`hrow`) and (6.5) (`hsym`) for every `S_k`, and the integrability of
the terms. -/
theorem integral_flux_identity (a : Vec d → Mat d) (A : Mat d) {Q : Vec d → ℝ}
    (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (φv : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (c : Fin d → ℝ) (S : Fin d → Vec d → Mat d) (cS : Fin d → Mat d)
    (hrow : ∀ k i, HasWeakDivergence univ (fun x m => S k x i m)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) i - A.mulVec (unitVector k) i))
    (hsym : ∀ k i j, ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)), S k x i j + S k x j i = C)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ u g)
    (huL : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)))
    (hgL : ∀ R : ℝ, 0 < R → ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R)))
    (hqL : ∀ k, ∀ R : ℝ, 0 < R → ∀ i, MemLp (fun x => fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) x i) 2 (volume.restrict (ball 0 R)))
    (hq : ∀ k, Integrable fun x => dot (fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) x) (g x))
    (huq : ∀ k i, Integrable fun x => u x * fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) x i)
    (hS : ∀ k, Integrable fun x =>
      dot ((skewCentered (S k) (cS k) x).mulVec (gradient (coordinateDerivative k Q) x)) (g x))
    (hA : Integrable fun x => dot (A.mulVec (gradient Q x)) (g x))
    (hφ : ∀ k, Integrable fun x =>
      (φv k x - c k) * dot ((a x).mulVec (gradient (coordinateDerivative k Q) x)) (g x)) :
    ∫ x, dot ((a x).mulVec (gradient Q x + ∑ k : Fin d,
        (coordinateDerivative k Q x • Dφ k x +
          (φv k x - c k) • gradient (coordinateDerivative k Q) x))) (g x) =
      (∫ x, dot (A.mulVec (gradient Q x)) (g x)) -
        ∑ k : Fin d, (∫ x, dot ((skewCentered (S k) (cS k) x).mulVec
          (gradient (coordinateDerivative k Q) x)) (g x)) +
        ∑ k : Fin d, ∫ x,
          (φv k x - c k) * dot ((a x).mulVec (gradient (coordinateDerivative k Q) x)) (g x) := by
  have hζ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative k Q) :=
    fun k => contDiff_top_coordinateDerivative hQ k
  have hzero : ∀ k, ∫ x, dot (fluxField (S k) (cS k) (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k)) (coordinateDerivative k Q) x) (g x) = 0 :=
    fun k => integral_dot_eq_zero_of_divFree
      (hasWeakDivergence_fluxField (hrow k) (hsym k) (cS k) (hζ k)) (hqL k) hw huL hgL (hq k)
      (huq k)
  have hdot_add : ∀ v w x : Vec d, dot (v + w) x = dot v x + dot w x := fun v w x => by
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hdot_sum : ∀ (f : Fin d → Vec d) (x : Vec d), dot (∑ k, f k) x = ∑ k, dot (f k) x :=
    fun f x => by
      simp only [dot, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
  have hdot_smul : ∀ (r : ℝ) (v x : Vec d), dot (r • v) x = r * dot v x := fun r v x => by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hpt : ∀ x, dot ((a x).mulVec (gradient Q x + ∑ k : Fin d,
        (coordinateDerivative k Q x • Dφ k x +
          (φv k x - c k) • gradient (coordinateDerivative k Q) x))) (g x) =
      dot (A.mulVec (gradient Q x)) (g x) +
        ∑ k : Fin d, (dot (fluxField (S k) (cS k) (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k)) (coordinateDerivative k Q) x) (g x) -
          dot ((skewCentered (S k) (cS k) x).mulVec (gradient (coordinateDerivative k Q) x))
            (g x)) +
        ∑ k : Fin d,
          (φv k x - c k) * dot ((a x).mulVec (gradient (coordinateDerivative k Q) x)) (g x) := by
    intro x
    rw [mulVec_twoScaleGrad (a x) A Q (fun k => φv k x) c (fun k => Dφ k x) x, hdot_add,
      hdot_add, hdot_sum, hdot_sum]
    simp only [hdot_smul, dot_fluxField]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hpt]
  have hsub : ∀ k, Integrable fun x =>
      dot (fluxField (S k) (cS k) (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k)) (coordinateDerivative k Q) x) (g x) -
        dot ((skewCentered (S k) (cS k) x).mulVec (gradient (coordinateDerivative k Q) x)) (g x) :=
    fun k => (hq k).sub (hS k)
  have I2 : Integrable fun x => ∑ k : Fin d,
      (dot (fluxField (S k) (cS k) (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k)) (coordinateDerivative k Q) x) (g x) -
        dot ((skewCentered (S k) (cS k) x).mulVec (gradient (coordinateDerivative k Q) x))
          (g x)) := integrable_finsetSum _ fun k _ => hsub k
  have I3 : Integrable fun x => ∑ k : Fin d,
      (φv k x - c k) * dot ((a x).mulVec (gradient (coordinateDerivative k Q) x)) (g x) :=
    integrable_finsetSum _ fun k _ => hφ k
  have I1 : Integrable fun x => dot (A.mulVec (gradient Q x)) (g x) + ∑ k : Fin d,
      (dot (fluxField (S k) (cS k) (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k)) (coordinateDerivative k Q) x) (g x) -
        dot ((skewCentered (S k) (cS k) x).mulVec (gradient (coordinateDerivative k Q) x))
          (g x)) := hA.add I2
  rw [integral_add I1 I3, integral_add hA I2,
    integral_finsetSum _ fun k _ => hsub k, integral_finsetSum _ fun k _ => hφ k]
  have hk : ∀ k : Fin d, (∫ x, (dot (fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) x) (g x) -
        dot ((skewCentered (S k) (cS k) x).mulVec (gradient (coordinateDerivative k Q) x))
          (g x))) =
      -∫ x, dot ((skewCentered (S k) (cS k) x).mulVec (gradient (coordinateDerivative k Q) x))
        (g x) := fun k => by
    rw [integral_sub (hq k) (hS k), hzero k, zero_sub]
  simp only [hk, Finset.sum_neg_distrib]
  ring

/-! ## The pointwise bounds of the first term of (9.87) -/

private theorem abs_apply_le_euclideanNorm_919 (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v :=
  ((Real.norm_eq_abs (v i)) ▸ norm_le_pi_norm v i).trans (norm_le_euclideanNorm' v)

/-- `|∂_j∂_kQ| ≤ |∇²Q|` (Frobenius norm, `hessianNorm`). -/
theorem abs_secondDerivative_le_hessianNorm (Q : Vec d → ℝ) (j k : Fin d) (x : Vec d) :
    |coordinateDerivative j (coordinateDerivative k Q) x| ≤ hessianNorm Q x := by
  unfold hessianNorm
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 : coordinateDerivative j (coordinateDerivative k Q) x ^ 2 ≤
      ∑ k' : Fin d, coordinateDerivative j (coordinateDerivative k' Q) x ^ 2 :=
    Finset.single_le_sum (f := fun k' => coordinateDerivative j (coordinateDerivative k' Q) x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  exact h1.trans (Finset.single_le_sum
    (f := fun j' => ∑ k' : Fin d, coordinateDerivative j' (coordinateDerivative k' Q) x ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- **The flux-corrector term of (9.87), pointwise**:
`|(S − c)∇∂_kQ · v| ≤ (∑_{i,j} |S_ij − c_ij|) |∇²Q| |v|` (the summand `k` of `f` (9.88)). -/
theorem abs_dot_skewCentered_le (S : Vec d → Mat d) (c : Mat d) (Q : Vec d → ℝ) (k : Fin d)
    (x v : Vec d) :
    |dot ((skewCentered S c x).mulVec (gradient (coordinateDerivative k Q) x)) v| ≤
      (∑ i : Fin d, ∑ j : Fin d, |S x i j - c i j|) * hessianNorm Q x * euclideanNorm v := by
  have hH : ∀ j, |gradient (coordinateDerivative k Q) x j| ≤ hessianNorm Q x := fun j =>
    abs_secondDerivative_le_hessianNorm Q j k x
  have hH0 : 0 ≤ hessianNorm Q x := Real.sqrt_nonneg _
  have hv0 : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  have step : |dot ((skewCentered S c x).mulVec (gradient (coordinateDerivative k Q) x)) v| ≤
      (∑ i : Fin d, ∑ j : Fin d, |skewCentered S c x i j|) * hessianNorm Q x *
        euclideanNorm v := by
    unfold dot
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (abs_apply_le_euclideanNorm_919 v i)
      (abs_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hv0
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hH j) (abs_nonneg _)
  refine step.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hH0) hv0)
  calc (∑ i : Fin d, ∑ j : Fin d, |skewCentered S c x i j|)
      ≤ ∑ i : Fin d, ∑ j : Fin d, (|S x i j - c i j| + |S x j i - c j i|) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_skewCentered_le S c x i j
    _ = ∑ i : Fin d, ∑ j : Fin d, |S x i j - c i j| := by
        simp only [add_div, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => |S x j i - c j i| / 2), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- **The corrector term of (9.87), pointwise**:
`|(φ_k − c_k) a∇∂_kQ · v| ≤ (∑_{i,j} |a_ij (φ_k − c_k)|) |∇²Q| |v|` (the summand `k` of `g`
(9.89)). -/
theorem abs_corrector_dot_le (a : Mat d) (r : ℝ) (Q : Vec d → ℝ) (k : Fin d) (x v : Vec d) :
    |r * dot (a.mulVec (gradient (coordinateDerivative k Q) x)) v| ≤
      (∑ i : Fin d, ∑ j : Fin d, |a i j * r|) * hessianNorm Q x * euclideanNorm v := by
  have hH : ∀ j, |gradient (coordinateDerivative k Q) x j| ≤ hessianNorm Q x := fun j =>
    abs_secondDerivative_le_hessianNorm Q j k x
  have hv0 : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  unfold dot
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : r * ((∑ j, a i j * gradient (coordinateDerivative k Q) x j) * v i) =
      (∑ j, a i j * r * gradient (coordinateDerivative k Q) x j) * v i := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_apply_le_euclideanNorm_919 v i)
    (abs_nonneg _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hv0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hH j) (abs_nonneg _)

/-! ## The term `ā∇Q`, and (9.87) at one time slice -/

/-- `∇·(ā∇Q)`, the divergence of the smooth field `ā∇Q`. -/
def divMulVecGrad (A : Mat d) (Q : Vec d → ℝ) (z : Vec d) : ℝ :=
  ∑ k : Fin d, coordinateDerivative k (fun z' => A.mulVec (gradient Q z') k) z

theorem contDiff_mulVec_gradient (A : Mat d) {Q : Vec d → ℝ} (hQ : ContDiff ℝ (⊤ : ℕ∞) Q)
    (k : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun z => A.mulVec (gradient Q z) k) := by
  simp only [Matrix.mulVec, dotProduct, gradient]
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_top_coordinateDerivative hQ j)

/-- **`∫ ā∇Q · ∇u = −∫ ∇·(ā∇Q) u`** for a smooth `Q` and `u` with weak gradient `g`, under the
integrability of the terms (`integral_mul_grad_eq_neg` coordinatewise). -/
theorem integral_mulVec_gradient_dot (A : Mat d) {Q : Vec d → ℝ} (hQ : ContDiff ℝ (⊤ : ℕ∞) Q)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ u g)
    (h1 : ∀ k, Integrable fun z => A.mulVec (gradient Q z) k * g z k)
    (h2 : ∀ k, Integrable fun z =>
      u z * coordinateDerivative k (fun z' => A.mulVec (gradient Q z') k) z)
    (h3 : ∀ k, Integrable fun z => A.mulVec (gradient Q z) k * u z) :
    ∫ z, dot (A.mulVec (gradient Q z)) (g z) = -∫ z, divMulVecGrad A Q z * u z := by
  have hk : ∀ k, ∫ z, A.mulVec (gradient Q z) k * g z k =
      -∫ z, u z * coordinateDerivative k (fun z' => A.mulVec (gradient Q z') k) z := fun k =>
    integral_mul_grad_eq_neg hw k (contDiff_mulVec_gradient A hQ k) (h1 k) (h2 k) (h3 k)
  have e1 : (fun z => dot (A.mulVec (gradient Q z)) (g z)) =
      fun z => ∑ k : Fin d, A.mulVec (gradient Q z) k * g z k := rfl
  have e2 : (fun z => divMulVecGrad A Q z * u z) = fun z => ∑ k : Fin d,
      u z * coordinateDerivative k (fun z' => A.mulVec (gradient Q z') k) z := by
    funext z
    simp only [divMulVecGrad, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [e1, e2, integral_finsetSum _ fun k _ => h1 k, integral_finsetSum _ fun k _ => h2 k,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => hk k

/-- **(9.87) at one time slice**, deterministic: for `K = Q + ∑_k (φ_k − c_k)∂_kQ` with time
derivative `∂ₜK` (`τK`), a slice `u = P(t + s − t′, x, ·)` with weak gradient `g = ∇_zP`, and the
heat equation `∇·ā∇Q = ∂ₜP̄ − ∇·ā∇²P̄ m` written as `divMulVecGrad A Q = τP − W`,
`|∫ (∂ₜK u + a∇K · g)| ≤ ∫ (f + g)|∇²Q||∇_zP| + |∫ W u| + |∫ (∂ₜK − ∂ₜP̄) u|`,
with `f = ∑_{i,j,k} |S_{k,ij} − c'_{k,ij}|` (9.88) and `g = ∑_{i,j,k} |a_ij(φ_k − c_k)|` (9.89); the
first term on the right is a `lintegral`, so no integrability of `(f + g)|∇²Q||∇_zP|` is needed.
Difference of form (lc-chk2 L919-RQ2, FORCED): Lemma 6.7 cannot be applied literally to K (no
mollifier); its identity (6.30) is done for K. The ∂ₜ/ā∇Q computations the book omits are written
out. -/
theorem abs_integral_le_9_87 (a : Vec d → Mat d) (A : Mat d) {Q : Vec d → ℝ}
    (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (φv : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (c : Fin d → ℝ) (S : Fin d → Vec d → Mat d) (cS : Fin d → Mat d)
    (hrow : ∀ k i, HasWeakDivergence univ (fun x m => S k x i m)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) i - A.mulVec (unitVector k) i))
    (hsym : ∀ k i j, ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)), S k x i j + S k x j i = C)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ u g)
    (huL : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)))
    (hgL : ∀ R : ℝ, 0 < R → ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R)))
    (hqL : ∀ k, ∀ R : ℝ, 0 < R → ∀ i, MemLp (fun x => fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) x i) 2 (volume.restrict (ball 0 R)))
    (hq : ∀ k, Integrable fun x => dot (fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) x) (g x))
    (huq : ∀ k i, Integrable fun x => u x * fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) x i)
    (hS : ∀ k, Integrable fun x =>
      dot ((skewCentered (S k) (cS k) x).mulVec (gradient (coordinateDerivative k Q) x)) (g x))
    (hφ : ∀ k, Integrable fun x =>
      (φv k x - c k) * dot ((a x).mulVec (gradient (coordinateDerivative k Q) x)) (g x))
    (h1 : ∀ k, Integrable fun z => A.mulVec (gradient Q z) k * g z k)
    (h2 : ∀ k, Integrable fun z =>
      u z * coordinateDerivative k (fun z' => A.mulVec (gradient Q z') k) z)
    (h3 : ∀ k, Integrable fun z => A.mulVec (gradient Q z) k * u z)
    (τK τP W : Vec d → ℝ) (hheat : ∀ z, divMulVecGrad A Q z = τP z - W z)
    (hτK : Integrable fun z => τK z * u z) (hτP : Integrable fun z => τP z * u z)
    (hW : Integrable fun z => W z * u z) :
    ENNReal.ofReal |∫ z, (τK z * u z + dot ((a z).mulVec (gradient Q z + ∑ k : Fin d,
        (coordinateDerivative k Q z • Dφ k z +
          (φv k z - c k) • gradient (coordinateDerivative k Q) z))) (g z))| ≤
      (∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |S k z i j - cS k i j| +
          ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |a z i j * (φv k z - c k)|) *
          hessianNorm Q z * euclideanNorm (g z))) +
        ENNReal.ofReal |∫ z, W z * u z| + ENNReal.ofReal |∫ z, (τK z - τP z) * u z| := by
  have hA : Integrable fun x => dot (A.mulVec (gradient Q x)) (g x) :=
    integrable_finsetSum _ fun k _ => h1 k
  have hid := integral_flux_identity a A hQ φv Dφ c S cS hrow hsym hw huL hgL hqL hq huq hS hA hφ
  have hAQ := integral_mulVec_gradient_dot A hQ hw h1 h2 h3
  have hdiv : (fun z => divMulVecGrad A Q z * u z) = fun z => τP z * u z - W z * u z := by
    funext z
    rw [hheat z, sub_mul]
  rw [hdiv, integral_sub hτP hW] at hAQ
  -- the integrand of `a∇K · g` is integrable, as a combination of integrable terms
  set X : Vec d → ℝ := fun z => dot ((a z).mulVec (gradient Q z + ∑ k : Fin d,
      (coordinateDerivative k Q z • Dφ k z +
        (φv k z - c k) • gradient (coordinateDerivative k Q) z))) (g z) with hXdef
  have hXi : Integrable X := by
    have hpt : ∀ z, X z = dot (A.mulVec (gradient Q z)) (g z) +
        ∑ k : Fin d, (dot (fluxField (S k) (cS k)
          (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
          (coordinateDerivative k Q) z) (g z) -
          dot ((skewCentered (S k) (cS k) z).mulVec (gradient (coordinateDerivative k Q) z))
            (g z)) +
        ∑ k : Fin d,
          (φv k z - c k) * dot ((a z).mulVec (gradient (coordinateDerivative k Q) z)) (g z) := by
      intro z
      have hdot_add : ∀ v w x : Vec d, dot (v + w) x = dot v x + dot w x := fun v w x => by
        simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have hdot_sum : ∀ (f : Fin d → Vec d) (x : Vec d), dot (∑ k, f k) x = ∑ k, dot (f k) x :=
        fun f x => by
          simp only [dot, Finset.sum_apply, Finset.sum_mul]
          exact Finset.sum_comm
      have hdot_smul : ∀ (r : ℝ) (v x : Vec d), dot (r • v) x = r * dot v x := fun r v x => by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      simp only [hXdef]
      rw [mulVec_twoScaleGrad (a z) A Q (fun k => φv k z) c (fun k => Dφ k z) z, hdot_add,
        hdot_add, hdot_sum, hdot_sum]
      simp only [hdot_smul, dot_fluxField]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hsum1 : Integrable fun z => ∑ k : Fin d, (dot (fluxField (S k) (cS k)
          (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
          (coordinateDerivative k Q) z) (g z) -
          dot ((skewCentered (S k) (cS k) z).mulVec (gradient (coordinateDerivative k Q) z))
            (g z)) := integrable_finsetSum _ fun k _ => (hq k).sub (hS k)
    have hsum2 : Integrable fun z => ∑ k : Fin d,
        (φv k z - c k) * dot ((a z).mulVec (gradient (coordinateDerivative k Q) z)) (g z) :=
      integrable_finsetSum _ fun k _ => hφ k
    exact ((hA.add hsum1).add hsum2).congr (Eventually.of_forall fun z => (hpt z).symm)
  have hsplit : ∫ z, (τK z * u z + X z) =
      (∫ z, (τK z - τP z) * u z) + (∫ z, W z * u z) -
        ∑ k : Fin d, (∫ x, dot ((skewCentered (S k) (cS k) x).mulVec
          (gradient (coordinateDerivative k Q) x)) (g x)) +
        ∑ k : Fin d, ∫ x,
          (φv k x - c k) * dot ((a x).mulVec (gradient (coordinateDerivative k Q) x)) (g x) := by
    have e : (fun z => (τK z - τP z) * u z) = fun z => τK z * u z - τP z * u z := by
      funext z; ring
    rw [integral_add hτK hXi, e, integral_sub hτK hτP]
    simp only [hXdef]
    rw [hid, hAQ]
    ring
  -- bound the flux and corrector sums by the lintegral
  set Sk : Fin d → Vec d → ℝ := fun k x => dot ((skewCentered (S k) (cS k) x).mulVec
    (gradient (coordinateDerivative k Q) x)) (g x) with hSk
  set Pk : Fin d → Vec d → ℝ := fun k x =>
    (φv k x - c k) * dot ((a x).mulVec (gradient (coordinateDerivative k Q) x)) (g x) with hPk
  have hbound : |(∑ k : Fin d, ∫ x, Pk k x) - ∑ k : Fin d, ∫ x, Sk k x| ≤
      ∫ z, (∑ k : Fin d, |Sk k z| + ∑ k : Fin d, |Pk k z|) := by
    rw [integral_add (integrable_finsetSum _ fun k _ => (hS k).abs)
      (integrable_finsetSum _ fun k _ => (hφ k).abs),
      integral_finsetSum _ fun k _ => (hS k).abs, integral_finsetSum _ fun k _ => (hφ k).abs]
    refine (abs_sub _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      exact abs_integral_le_integral_abs
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      exact abs_integral_le_integral_abs
  have hmaj : ∀ z, ∑ k : Fin d, |Sk k z| + ∑ k : Fin d, |Pk k z| ≤
      (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |S k z i j - cS k i j| +
          ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |a z i j * (φv k z - c k)|) *
          hessianNorm Q z * euclideanNorm (g z) := by
    intro z
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact add_le_add (Finset.sum_le_sum fun k _ => abs_dot_skewCentered_le (S k) (cS k) Q k z (g z))
      (Finset.sum_le_sum fun k _ => abs_corrector_dot_le (a z) (φv k z - c k) Q k z (g z))
  have hI : Integrable fun z => ∑ k : Fin d, |Sk k z| + ∑ k : Fin d, |Pk k z| :=
    (integrable_finsetSum _ fun k _ => (hS k).abs).add
      (integrable_finsetSum _ fun k _ => (hφ k).abs)
  have hlin : ENNReal.ofReal (∫ z, (∑ k : Fin d, |Sk k z| + ∑ k : Fin d, |Pk k z|)) ≤
      ∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |S k z i j - cS k i j| +
          ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |a z i j * (φv k z - c k)|) *
          hessianNorm Q z * euclideanNorm (g z)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun z => by positivity)]
    exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hmaj z)
  show ENNReal.ofReal |∫ z, (τK z * u z + X z)| ≤ _
  rw [hsplit]
  have hreal : |(∫ z, (τK z - τP z) * u z) + (∫ z, W z * u z) - ∑ k : Fin d, (∫ x, Sk k x) +
        ∑ k : Fin d, ∫ x, Pk k x| ≤
      (∫ z, (∑ k : Fin d, |Sk k z| + ∑ k : Fin d, |Pk k z|)) +
        |∫ z, W z * u z| + |∫ z, (τK z - τP z) * u z| := by
    have e : (∫ z, (τK z - τP z) * u z) + (∫ z, W z * u z) - ∑ k : Fin d, (∫ x, Sk k x) +
        ∑ k : Fin d, ∫ x, Pk k x = ((∑ k : Fin d, ∫ x, Pk k x) - ∑ k : Fin d, ∫ x, Sk k x) +
          (∫ z, W z * u z) + (∫ z, (τK z - τP z) * u z) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hbound le_rfl)) le_rfl)
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  have h0 : 0 ≤ ∫ z, (∑ k : Fin d, |Sk k z| + ∑ k : Fin d, |Pk k z|) :=
    integral_nonneg fun z => by positivity
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add h0 (abs_nonneg _)]
  gcongr

end Lemma919

end QSH
