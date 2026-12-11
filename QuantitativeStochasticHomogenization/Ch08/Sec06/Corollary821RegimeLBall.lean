import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821RegimeLGreen
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Corollary 8.21, (8.75), regime L: the elliptic Lemma 8.24 on `B_{R/2}(x)`, `d ⩾ 2`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
the proof of (8.75) for large radii (AKM 21418-21432: "Caccioppoli, (8.70) and Lemma 8.24") in its
elliptic form, with `R = |x - y|`. Filled gap (the print leaves (8.75) to the reader, AKM
21443-21445; Lemma 8.24 is AKM 20885-20960): on `B_{R/2}(x)` the frozen expansion

`F̃(z) = Ḡ(z - y) + ∑_k (φ_k(z) - m_k) ∂_kḠ(z - y)`

has the weak gradient `∇Ḡ(z - y) + ∑_k (∂_kḠ(z - y) ∇φ_k + (φ_k - m_k) ∇∂_kḠ(z - y))` and

`∇ · (a∇F̃ + 𝐅) = 0`, `𝐅_i = ∑_{j,k} ∂_j∂_kḠ(· - y) (S_{k,ij} - c_{k,ij} - a_{ij}(φ_k - m_k))`,

for constants `m_k` and skew constant matrices `c_k` (the frozen heat averages and the averages
of the flux correctors).

* `regLCutoff`: a smooth function of `|z - x|²`, `1` on `B_{R/2}(x)` and `0` where
  `|z - x| ⩾ 3R/4`, so that `v = χ Ḡ(· - y)` is smooth on `ℝ^d` and equal to `Ḡ(· - y)` on
  `B_{R/2}(x)`;
* `regL_frozenExpansion_ball_of_two_le` (`d ⩾ 2`): the two statements above for abstract `φ_k`,
  `S_k` (from `regL_hasWeakGradient_twoScale_smooth`, `regL_hasWeakDivergence_frozen` for `v`, and
  `regL_sum_hessian_homogenizedEllipticGreen_eq_zero_of_two_le`);
* `regL_frozenExpansion_ball_correctorData_of_two_le` (`d ⩾ 2`): the same with
  `φ_k = φ_{e_k} - m_k`, `S_k = S_{e_k} - c_k` for a `CorrectorData a ā`.

`v` is smooth for `d ⩾ 2` since `Ḡ` is `C^∞` off `0`
(`regL_contDiffAt_homogenizedEllipticGreen_of_two_le`, by the closed form of `∂_kḠ`). The
statements `regL_contDiff_hat`, `regL_frozenExpansion_ball` and
`regL_frozenExpansion_ball_correctorData` are their cases `d > 2`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem continuous_euclideanSq_regL : Continuous (fun z : Vec d => euclideanSq z) := by
  unfold euclideanSq dot
  fun_prop

private theorem isOpen_ball_regL (x : Vec d) (r : ℝ) : IsOpen (ball x r) :=
  isOpen_lt (by
    unfold euclideanNorm
    exact (continuous_euclideanSq_regL.comp (continuous_id.sub continuous_const)).sqrt)
    continuous_const

/-! ## The cutoff -/

/-- `χ(z) = ψ((9R²/16 - |z - x|²)/(5R²/16))` with `ψ` the smooth transition: `1` on
`B_{R/2}(x)`, `0` where `|z - x|² ⩾ 9R²/16`. -/
def regLCutoff (x : Vec d) (R : ℝ) (z : Vec d) : ℝ :=
  Real.smoothTransition ((9 * R ^ 2 / 16 - euclideanSq (z - x)) / (5 * R ^ 2 / 16))

theorem regL_contDiff_cutoff (x : Vec d) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (regLCutoff x R) := by
  unfold regLCutoff
  refine Real.smoothTransition.contDiff.comp ?_
  refine (contDiff_const.sub ?_).div_const _
  unfold euclideanSq dot
  fun_prop

theorem regL_cutoff_eq_one {x : Vec d} {R : ℝ} (hR : 0 < R) {z : Vec d} (hz : z ∈ ball x (R / 2)) :
    regLCutoff x R z = 1 := by
  unfold regLCutoff
  refine Real.smoothTransition.one_of_one_le ?_
  have hz' : euclideanNorm (z - x) < R / 2 := hz
  have h0 := euclideanNorm_nonneg (z - x)
  have hsq : euclideanSq (z - x) = euclideanNorm (z - x) ^ 2 := by
    unfold euclideanNorm
    rw [Real.sq_sqrt (euclideanSq_nonneg' _)]
  rw [le_div_iff₀ (by positivity), hsq]
  nlinarith

theorem regL_cutoff_eq_zero {x : Vec d} {R : ℝ} (hR : 0 < R) {z : Vec d}
    (hz : 9 * R ^ 2 / 16 ≤ euclideanSq (z - x)) : regLCutoff x R z = 0 := by
  unfold regLCutoff
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-! ## The smooth function `v = χ Ḡ(· - y)` -/

/-- `v(z) = χ(z) Ḡ(z - y)`. -/
def regLHat (A : Mat d) (x y : Vec d) (z : Vec d) : ℝ :=
  regLCutoff x (euclideanNorm (x - y)) z * homogenizedEllipticGreen A (z - y)

private theorem euclideanSq_eq_sq_norm_regL (v : Vec d) :
    euclideanSq v = euclideanNorm v ^ 2 := by
  unfold euclideanNorm
  rw [Real.sq_sqrt (euclideanSq_nonneg' _)]

theorem regL_contDiff_hat_of_two_le (hd : 2 ≤ d) {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ}
    (hA : HomogenizedMatrixBounds A Λ') {x y : Vec d} (hR : 0 < euclideanNorm (x - y)) :
    ContDiff ℝ (⊤ : ℕ∞) (regLHat A x y) := by
  set R := euclideanNorm (x - y) with hRdef
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = y
  · subst hz
    have hopen : IsOpen {z' : Vec d | 9 * R ^ 2 / 16 < euclideanSq (z' - x)} :=
      isOpen_lt continuous_const (continuous_euclideanSq_regL.comp (continuous_id.sub
        continuous_const))
    have hmem : z ∈ {z' : Vec d | 9 * R ^ 2 / 16 < euclideanSq (z' - x)} := by
      show 9 * R ^ 2 / 16 < euclideanSq (z - x)
      rw [euclideanSq_eq_sq_norm_regL, euclideanNorm_sub_comm, ← hRdef]
      nlinarith
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with z' hz'
    simp only [regLHat]
    rw [regL_cutoff_eq_zero hR (le_of_lt hz'), zero_mul]
  · have hw : 0 < euclideanNorm (z - y) := by
      unfold euclideanNorm
      refine Real.sqrt_pos.2 ?_
      have : z - y ≠ 0 := sub_ne_zero.2 hz
      obtain ⟨i, hi⟩ := Function.ne_iff.1 this
      unfold euclideanSq dot
      exact lt_of_lt_of_le (mul_self_pos.2 hi)
        (Finset.single_le_sum (f := fun j => (z - y) j * (z - y) j)
          (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
    exact (regL_contDiff_cutoff x R).contDiffAt.mul
      ((regL_contDiffAt_homogenizedEllipticGreen_of_two_le hd hsymm hA hw).comp z
        (contDiffAt_id.sub contDiffAt_const))

theorem regL_contDiff_hat (hd : 2 < d) {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ}
    (hA : HomogenizedMatrixBounds A Λ') {x y : Vec d} (hR : 0 < euclideanNorm (x - y)) :
    ContDiff ℝ (⊤ : ℕ∞) (regLHat A x y) :=
  regL_contDiff_hat_of_two_le hd.le hsymm hA hR

/-- On `B_{R/2}(x)`, `|z - y| > R/2 > 0`. -/
theorem regL_pos_of_mem_ball {x y z : Vec d} (hR : 0 < euclideanNorm (x - y))
    (hz : z ∈ ball x (euclideanNorm (x - y) / 2)) : 0 < euclideanNorm (z - y) := by
  have hz' : euclideanNorm (z - x) < euclideanNorm (x - y) / 2 := hz
  have h := euclideanNorm_add_le (x - z) (z - y)
  rw [sub_add_sub_cancel, euclideanNorm_sub_comm x z] at h
  linarith

private theorem regL_hat_eventuallyEq {A : Mat d} {x y z : Vec d} (hR : 0 < euclideanNorm (x - y))
    (hz : z ∈ ball x (euclideanNorm (x - y) / 2)) :
    regLHat A x y =ᶠ[𝓝 z] fun z' => homogenizedEllipticGreen A (z' + -y) := by
  filter_upwards [(isOpen_ball_regL x _).mem_nhds hz] with z' hz'
  simp only [regLHat]
  rw [regL_cutoff_eq_one hR hz', one_mul, sub_eq_add_neg]

theorem regL_coordinateDerivative_hat {A : Mat d} {x y z : Vec d}
    (hR : 0 < euclideanNorm (x - y)) (hz : z ∈ ball x (euclideanNorm (x - y) / 2)) (k : Fin d) :
    coordinateDerivative k (regLHat A x y) z =
      coordinateDerivative k (homogenizedEllipticGreen A) (z - y) := by
  unfold coordinateDerivative
  rw [(regL_hat_eventuallyEq hR hz).fderiv_eq, fderiv_comp_add_right, sub_eq_add_neg]

theorem regL_coordinateDerivative_two_hat {A : Mat d} {x y z : Vec d}
    (hR : 0 < euclideanNorm (x - y)) (hz : z ∈ ball x (euclideanNorm (x - y) / 2)) (j k : Fin d) :
    coordinateDerivative j (coordinateDerivative k (regLHat A x y)) z =
      coordinateDerivative j (coordinateDerivative k (homogenizedEllipticGreen A)) (z - y) := by
  have hev : coordinateDerivative k (regLHat A x y) =ᶠ[𝓝 z]
      fun z' => coordinateDerivative k (homogenizedEllipticGreen A) (z' + -y) := by
    filter_upwards [(isOpen_ball_regL x _).mem_nhds hz] with z' hz'
    rw [regL_coordinateDerivative_hat hR hz' k, sub_eq_add_neg]
  show fderiv ℝ (coordinateDerivative k (regLHat A x y)) z (unitVector j) =
    fderiv ℝ (coordinateDerivative k (homogenizedEllipticGreen A)) (z - y) (unitVector j)
  rw [hev.fderiv_eq,
    fderiv_comp_add_right (f := coordinateDerivative k (homogenizedEllipticGreen A)),
    sub_eq_add_neg]

/-! ## The equation on `B_{R/2}(x)` -/

private theorem hasWeakDivergence_zero_of_eqOn_regL {U : Set (Vec d)} (hU : MeasurableSet U)
    {F : Vec d → Vec d} {h : Vec d → ℝ} (H : HasWeakDivergence U F h)
    (hh : ∀ z ∈ U, h z = 0) : HasWeakDivergence U F (fun _ => 0) := by
  refine ⟨H.1, ?_, fun ψ hψ => ?_⟩
  · exact (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U
  · rw [H.2.2 ψ hψ]
    congr 1
    exact setIntegral_congr_fun hU fun z hz => by simp only [hh z hz]

/-- The weak gradient of the frozen expansion on `B_{R/2}(x)`. -/
def regLFrozenGrad (A : Mat d) (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (y z : Vec d) : Vec d :=
  gradient (homogenizedEllipticGreen A) (z - y) + ∑ k : Fin d,
    (coordinateDerivative k (homogenizedEllipticGreen A) (z - y) • Dφ k z +
      φ k z • gradient (coordinateDerivative k (homogenizedEllipticGreen A)) (z - y))

/-- The field `𝐅_i = ∑_{j,k} ∂_j∂_kḠ(z - y) (S_{k,ij} - a_{ij} φ_k)`. -/
def regLFrozenFlux (a : Vec d → Mat d) (A : Mat d) (φ : Fin d → Vec d → ℝ)
    (S : Fin d → Vec d → Mat d) (y z : Vec d) : Vec d := fun i =>
  ∑ j : Fin d, ∑ k : Fin d,
    coordinateDerivative j (coordinateDerivative k (homogenizedEllipticGreen A)) (z - y) *
      (S k z i j - a z i j * φ k z)

/-- **The elliptic Lemma 8.24 on `B_{R/2}(x)`** (`d ⩾ 2`, `R = |x - y| > 0`), for potentials `φ_k`
with weak gradients `Dφ_k` and skew matrix fields `S_k` whose rows have the weak divergences
`(a(e_k + Dφ_k))_i - (ā e_k)_i`: the frozen expansion `Ḡ(· - y) + ∑_k φ_k ∂_kḠ(· - y)` has the weak
gradient `regLFrozenGrad` on `B_{R/2}(x)`, and `a∇F̃ + 𝐅` is weakly divergence free there. -/
theorem regL_frozenExpansion_ball_of_two_le (hd : 2 ≤ d) {A : Mat d} (hsymm : A.transpose = A)
    {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {a : Vec d → Mat d} {φ : Fin d → Vec d → ℝ}
    {Dφ : Fin d → Vec d → Vec d} {S : Fin d → Vec d → Mat d}
    (hφ : ∀ k, HasWeakGradient univ (φ k) (Dφ k))
    (hrow : ∀ k i, HasWeakDivergence univ (fun z m => S k z i m)
      (fun z => ((a z).mulVec (unitVector k + Dφ k z)) i - (A.mulVec (unitVector k)) i))
    (hskew : ∀ k z i m, S k z i m = -S k z m i) {x y : Vec d}
    (hR : 0 < euclideanNorm (x - y)) :
    HasWeakGradient (ball x (euclideanNorm (x - y) / 2))
        (fun z => homogenizedEllipticGreen A (z - y) + ∑ k : Fin d,
          φ k z * coordinateDerivative k (homogenizedEllipticGreen A) (z - y))
        (regLFrozenGrad A φ Dφ y) ∧
      HasWeakDivergence (ball x (euclideanNorm (x - y) / 2))
        (fun z => (a z).mulVec (regLFrozenGrad A φ Dφ y z) + regLFrozenFlux a A φ S y z)
        (fun _ => 0) := by
  set U := ball x (euclideanNorm (x - y) / 2) with hUdef
  have hU : IsOpen U := isOpen_ball_regL x _
  have hv := regL_contDiff_hat_of_two_le hd hsymm hA hR
  have hval : ∀ z ∈ U, regLHat A x y z = homogenizedEllipticGreen A (z - y) := fun z hz => by
    simp only [regLHat, regL_cutoff_eq_one hR hz, one_mul]
  have hgradEq : ∀ z ∈ U,
      regLExpansionGrad (regLHat A x y) φ Dφ z = regLFrozenGrad A φ Dφ y z := by
    intro z hz
    simp only [regLExpansionGrad, regLFrozenGrad]
    have h1 : gradient (regLHat A x y) z = gradient (homogenizedEllipticGreen A) (z - y) :=
      funext fun j => regL_coordinateDerivative_hat hR hz j
    have h2 : ∀ k, gradient (coordinateDerivative k (regLHat A x y)) z =
        gradient (coordinateDerivative k (homogenizedEllipticGreen A)) (z - y) := fun k =>
      funext fun j => regL_coordinateDerivative_two_hat hR hz j k
    simp only [h1, h2, regL_coordinateDerivative_hat hR hz]
  have hae : ∀ {f g : Vec d → ℝ}, (∀ z ∈ U, f z = g z) → f =ᵐ[volume.restrict U] g :=
    fun hfg => (ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall hfg)
  have haeV : ∀ {f g : Vec d → Vec d}, (∀ z ∈ U, f z = g z) → f =ᵐ[volume.restrict U] g :=
    fun hfg => (ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall hfg)
  refine ⟨?_, ?_⟩
  · refine hasWeakGradient_congr_ae hU
      ((regL_hasWeakGradient_twoScale_smooth hφ hv).mono_univ (U := U)) (hae fun z hz => ?_)
      (haeV hgradEq)
    simp only [regLExpansion, hval z hz, regL_coordinateDerivative_hat hR hz]
  · have H := (regL_hasWeakDivergence_frozen (φ := φ) hrow hskew hv).mono_univ (U := U)
    have H' := H.congr_ae_restrict hU (F' := fun z => (a z).mulVec (regLFrozenGrad A φ Dφ y z) +
      regLFrozenFlux a A φ S y z) (haeV fun z hz => by
      rw [hgradEq z hz]
      congr 1
      funext i
      simp only [regLFlux, regLFrozenFlux, regL_coordinateDerivative_two_hat hR hz])
    refine hasWeakDivergence_zero_of_eqOn_regL hU.measurableSet H' fun z hz => ?_
    simp only [regL_coordinateDerivative_two_hat hR hz]
    exact regL_sum_hessian_homogenizedEllipticGreen_eq_zero_of_two_le hd hsymm hA
      (regL_pos_of_mem_ball hR hz)

/-- **The elliptic Lemma 8.24 on `B_{R/2}(x)`** (`d > 2`): the case `d > 2` of
`regL_frozenExpansion_ball_of_two_le`. -/
theorem regL_frozenExpansion_ball (hd : 2 < d) {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ}
    (hA : HomogenizedMatrixBounds A Λ') {a : Vec d → Mat d} {φ : Fin d → Vec d → ℝ}
    {Dφ : Fin d → Vec d → Vec d} {S : Fin d → Vec d → Mat d}
    (hφ : ∀ k, HasWeakGradient univ (φ k) (Dφ k))
    (hrow : ∀ k i, HasWeakDivergence univ (fun z m => S k z i m)
      (fun z => ((a z).mulVec (unitVector k + Dφ k z)) i - (A.mulVec (unitVector k)) i))
    (hskew : ∀ k z i m, S k z i m = -S k z m i) {x y : Vec d}
    (hR : 0 < euclideanNorm (x - y)) :
    HasWeakGradient (ball x (euclideanNorm (x - y) / 2))
        (fun z => homogenizedEllipticGreen A (z - y) + ∑ k : Fin d,
          φ k z * coordinateDerivative k (homogenizedEllipticGreen A) (z - y))
        (regLFrozenGrad A φ Dφ y) ∧
      HasWeakDivergence (ball x (euclideanNorm (x - y) / 2))
        (fun z => (a z).mulVec (regLFrozenGrad A φ Dφ y z) + regLFrozenFlux a A φ S y z)
        (fun _ => 0) :=
  regL_frozenExpansion_ball_of_two_le hd.le hsymm hA hφ hrow hskew hR

/-- **The elliptic Lemma 8.24 on `B_{R/2}(x)` for corrector data with frozen constants**:
`φ_k = φ_{e_k} - m_k`, `S_k = S_{e_k} - c_k` with constants `m_k` and skew constant matrices
`c_k` (the print: `m_k` the heat average `(φ_{e_k} ∗ Φ(R², ·))(y)`, `c_k = (S_{e_k})_{B_R(y)}`),
`d ⩾ 2`. -/
theorem regL_frozenExpansion_ball_correctorData_of_two_le (hd : 2 ≤ d) {Λ : ℝ}
    {a : CoefficientField d Λ}
    {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ')
    (D : CorrectorData a A) (m : Fin d → ℝ) (c : Fin d → Mat d)
    (hc : ∀ k i j, c k j i = -c k i j) {x y : Vec d} (hR : 0 < euclideanNorm (x - y)) :
    HasWeakGradient (ball x (euclideanNorm (x - y) / 2))
        (fun z => homogenizedEllipticGreen A (z - y) + ∑ k : Fin d,
          (D.φ (unitVector k) z - m k) *
            coordinateDerivative k (homogenizedEllipticGreen A) (z - y))
        (regLFrozenGrad A (fun k z => D.φ (unitVector k) z - m k)
          (fun k => D.Dφ (unitVector k)) y) ∧
      HasWeakDivergence (ball x (euclideanNorm (x - y) / 2))
        (fun z => (a z).mulVec (regLFrozenGrad A (fun k z => D.φ (unitVector k) z - m k)
            (fun k => D.Dφ (unitVector k)) y z) +
          regLFrozenFlux (fun z => a z) A (fun k z => D.φ (unitVector k) z - m k)
            (fun k z => D.S (unitVector k) z - c k) y z)
        (fun _ => 0) := by
  have hφ : ∀ k, HasWeakGradient univ (fun z => D.φ (unitVector k) z - m k)
      (D.Dφ (unitVector k)) := fun k => by
    have h := hasWeakGradient_add (D.corrector_h1 (unitVector k) (euclideanNorm_unitVector k)).2
      (hasWeakGradient_const (d := d) (-m k))
    simpa [sub_eq_add_neg] using h
  have hrow : ∀ k i, HasWeakDivergence univ (fun z n => (D.S (unitVector k) z - c k) i n)
      (fun z => ((a z).mulVec (unitVector k + D.Dφ (unitVector k) z)) i -
        (A.mulVec (unitVector k)) i) := fun k i => by
    have h := (D.flux_divergence (unitVector k) (euclideanNorm_unitVector k) i).sub_const_field
      (fun n => c k i n)
    have e : (fun z n => (D.S (unitVector k) z - c k) i n) =
        fun z => (fun n => D.S (unitVector k) z i n) - fun n => c k i n := by
      funext z n
      simp [Matrix.sub_apply]
    rw [e]
    exact h
  have hskew : ∀ k z i n, (D.S (unitVector k) z - c k) i n = -(D.S (unitVector k) z - c k) n i :=
    fun k z i n => by
      simp only [Matrix.sub_apply, D.flux_skew (unitVector k) (euclideanNorm_unitVector k) z n i,
        hc k n i]
      ring
  exact regL_frozenExpansion_ball_of_two_le hd hsymm hA hφ hrow hskew hR

/-- **The elliptic Lemma 8.24 on `B_{R/2}(x)` for corrector data** (`d > 2`): the case `d > 2` of
`regL_frozenExpansion_ball_correctorData_of_two_le`. -/
theorem regL_frozenExpansion_ball_correctorData (hd : 2 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ')
    (D : CorrectorData a A) (m : Fin d → ℝ) (c : Fin d → Mat d)
    (hc : ∀ k i j, c k j i = -c k i j) {x y : Vec d} (hR : 0 < euclideanNorm (x - y)) :
    HasWeakGradient (ball x (euclideanNorm (x - y) / 2))
        (fun z => homogenizedEllipticGreen A (z - y) + ∑ k : Fin d,
          (D.φ (unitVector k) z - m k) *
            coordinateDerivative k (homogenizedEllipticGreen A) (z - y))
        (regLFrozenGrad A (fun k z => D.φ (unitVector k) z - m k)
          (fun k => D.Dφ (unitVector k)) y) ∧
      HasWeakDivergence (ball x (euclideanNorm (x - y) / 2))
        (fun z => (a z).mulVec (regLFrozenGrad A (fun k z => D.φ (unitVector k) z - m k)
            (fun k => D.Dφ (unitVector k)) y z) +
          regLFrozenFlux (fun z => a z) A (fun k z => D.φ (unitVector k) z - m k)
            (fun k z => D.S (unitVector k) z - c k) y z)
        (fun _ => 0) :=
  regL_frozenExpansion_ball_correctorData_of_two_le hd.le hsymm hA D m c hc hR

end QSH
