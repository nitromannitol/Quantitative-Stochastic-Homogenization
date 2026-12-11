import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomials
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineConstantEstimate
import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicPolynomials

/-!
# (8.33) for every `k`: from the unit cylinder to `Q_r` and to a constant matrix

Armstrong–Kuusi–Mourrat, Exercise 8.10, (8.33) (AKM 19722-19735; the change of variables of
AKM 19135-19136). The estimate is reduced, as for `k = 1`
(`exists_affine_ae_caloric_identity_estimate`, `exists_affine_ae_caloric_const_estimate`), to the
heat equation on the unit cylinder, where it is the parabolic Taylor estimate of the hint of
Exercise 8.10; that unit-scale estimate is the input `caloricPolyUnitEstimate_statement`.

* `comp_linear_mem_caloricPolys`: a linear change of variables `(x, t) ↦ (N x, a² t)` with
  `N A Nᵀ = a² B` maps `B`-caloric polynomials of parabolic degree at most `k` to `A`-caloric ones.
  It gives the invariance of `Ā_k` under the parabolic dilations `(x, t) ↦ (x / r, t / r²)`
  (`N = r⁻¹`, `A = B = 1`) and the change of matrix `P ↦ P(M⁻¹ x, t)` from `1` to `A = M Mᵀ`.
* `exists_caloricPoly_ae_identity_estimate`: the unit estimate rescaled to `Q_r`, `s ≤ r / 2`,
  for the heat equation.
* `caloricPolyApproximation_small`: (8.33) at ratios `s ≤ θ₀ r` for a constant symmetric `A` with
  `1 ≤ A ≤ Λ`, by the change of variables `v (y, t) = w (M y, t)`.
* `caloricPolyApproximation_of_small`: the printed range `s ∈ (0, r/2]`, from the small ratios by
  (8.30) (the interior bound `caloricInteriorBound_statement`) and the equivalence of norms on the
  polynomials of parabolic degree at most `k` (`parabolicPolyNormEquiv_statement`): for
  `s ∈ (θ₀ r, r/2]` both `w` and `p` are bounded on `Q_{r/2}` by `C ‖w‖_{L̲²(Q_r)}`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

section LinearSubstitution

/-- The substitution `t ↦ a² t`, `xᵢ ↦ ∑ₗ Nᵢₗ xₗ` on the variables of a space-time polynomial. -/
private def linearSubst (N : Mat d) (a : ℝ) : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ
  | none => MvPolynomial.C (a ^ 2) * MvPolynomial.X none
  | some i => ∑ l, MvPolynomial.C (N i l) * MvPolynomial.X (some l)

private theorem eval_bind₁_option (f : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ)
    (P : MvPolynomial (Option (Fin d)) ℝ) (v : Option (Fin d) → ℝ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem totalDegree_bind₁_le_option (f : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Option (Fin d)) ℝ) :
    (MvPolynomial.bind₁ f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, ((f i) ^ (s i)).totalDegree ≤ ∑ i ∈ s.support, s i :=
        Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (s i) (hf i))
    _ = s.sum fun _ e => e := rfl
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

private theorem totalDegree_sum_C_mul_X_le (c : Fin d → ℝ) :
    (∑ l, MvPolynomial.C (c l) * MvPolynomial.X (some l) :
      MvPolynomial (Option (Fin d)) ℝ).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun l _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

private theorem evalSpaceTime_bind₁_linearSubst (N : Mat d) (a : ℝ)
    (P : MvPolynomial (Option (Fin d)) ℝ) (z : Vec d × ℝ) :
    evalSpaceTime (MvPolynomial.bind₁ (linearSubst N a) P) z =
      evalSpaceTime P (N.mulVec z.1, a ^ 2 * z.2) := by
  unfold evalSpaceTime
  rw [eval_bind₁_option]
  have e : (fun i => MvPolynomial.eval (fun i : Option (Fin d) => i.elim z.2 z.1)
      (linearSubst N a i)) = fun i : Option (Fin d) =>
        i.elim (N.mulVec z.1, a ^ 2 * z.2).2 (N.mulVec z.1, a ^ 2 * z.2).1 := by
    funext i
    cases i with
    | none => simp [linearSubst]
    | some j => simp [linearSubst, Matrix.mulVec, dotProduct]
  rw [e]

private theorem parabolicDegree_bind₁_linearSubst_le (N : Mat d) (a : ℝ)
    (P : MvPolynomial (Option (Fin d)) ℝ) :
    parabolicDegree (MvPolynomial.bind₁ (linearSubst N a) P) ≤ parabolicDegree P := by
  set τ : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ := fun i =>
    Option.elim i (MvPolynomial.C a * MvPolynomial.X none) (fun j => linearSubst N a (some j))
    with hτdef
  have hτ : (fun i => MvPolynomial.bind₁ (parabolicSubstitution d) (linearSubst N a i)) =
      fun i => MvPolynomial.bind₁ τ (parabolicSubstitution d i) := by
    funext i
    cases i with
    | none => simp [linearSubst, parabolicSubstitution, τ, mul_pow, MvPolynomial.C_pow]
    | some j => simp [linearSubst, parabolicSubstitution, τ]
  unfold parabolicDegree
  rw [MvPolynomial.bind₁_bind₁, hτ, ← MvPolynomial.bind₁_bind₁]
  refine totalDegree_bind₁_le_option τ (fun i => ?_) _
  cases i with
  | none =>
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  | some j => exact totalDegree_sum_C_mul_X_le _

/-- `y ↦ N y` as a continuous linear map. -/
private def mulVecCLM (N : Mat d) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)

private theorem mulVecCLM_apply (N : Mat d) (v : Vec d) : mulVecCLM N v = N.mulVec v := rfl

private theorem mulVec_basisVec (N : Mat d) (i : Fin d) :
    N.mulVec (PDE.basisVec i) = ∑ k, N k i • PDE.basisVec k := by
  funext m
  simp [PDE.basisVec, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]

private theorem euclideanCoordDeriv_comp_mulVec {g : Vec d → ℝ} (hg : Differentiable ℝ g)
    (N : Mat d) (i : Fin d) :
    PDE.euclideanCoordDeriv i (fun y => g (N.mulVec y)) =
      fun y => ∑ k, N k i * PDE.euclideanCoordDeriv k g (N.mulVec y) := by
  funext y
  have hc : HasFDerivAt (fun y => g (N.mulVec y))
      ((fderiv ℝ g (N.mulVec y)).comp (mulVecCLM N)) y :=
    (hg (N.mulVec y)).hasFDerivAt.comp y (mulVecCLM N).hasFDerivAt
  unfold PDE.euclideanCoordDeriv
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, mulVecCLM_apply, mulVec_basisVec, map_sum]
  simp [smul_eq_mul]

private theorem euclideanCoordSecondDeriv_comp_mulVec {h : Vec d → ℝ} (hh : ContDiff ℝ 2 h)
    (N : Mat d) (i j : Fin d) (x : Vec d) :
    PDE.euclideanCoordSecondDeriv i j (fun y => h (N.mulVec y)) x =
      ∑ k, ∑ l, N k i * N l j * PDE.euclideanCoordSecondDeriv k l h (N.mulVec x) := by
  have h1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hD : ∀ k, Differentiable ℝ (PDE.euclideanCoordDeriv k h) := fun k =>
    ((hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun y => N k i * PDE.euclideanCoordDeriv k h (N.mulVec y))
        (N k i • (fderiv ℝ (PDE.euclideanCoordDeriv k h) (N.mulVec x)).comp (mulVecCLM N)) x :=
    fun k _ => ((hD k (N.mulVec x)).hasFDerivAt.comp x (mulVecCLM N).hasFDerivAt).const_mul
      (N k i)
  have hsum := HasFDerivAt.fun_sum hterm
  unfold PDE.euclideanCoordSecondDeriv
  rw [euclideanCoordDeriv_comp_mulVec h1 N i, hsum.fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, mulVecCLM_apply, mulVec_basisVec N j, map_sum, map_smul,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem parTimeDeriv_comp_linear {p : Vec d × ℝ → ℝ} (hp : Differentiable ℝ p)
    (N : Mat d) (c : ℝ) (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun z => p (N.mulVec z.1, c * z.2)) z =
      c * PDE.parTimeDeriv p (N.mulVec z.1, c * z.2) := by
  set L : Vec d × ℝ →L[ℝ] Vec d × ℝ := (mulVecCLM N).prodMap (c • ContinuousLinearMap.id ℝ ℝ)
    with hLdef
  have hLz : L z = (N.mulVec z.1, c * z.2) := rfl
  have hc : HasFDerivAt (fun z => p (N.mulVec z.1, c * z.2)) ((fderiv ℝ p (L z)).comp L) z :=
    (hp (L z)).hasFDerivAt.comp z L.hasFDerivAt
  have hL01 : L ((0 : Vec d), (1 : ℝ)) = c • ((0 : Vec d), (1 : ℝ)) := by
    simp [hLdef, mulVecCLM_apply]
  unfold PDE.parTimeDeriv
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, hL01, map_smul, smul_eq_mul, hLz]

private theorem sum_mul_sum_mul_transpose (A N : Mat d) (S : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, A i j * ∑ k, ∑ l, N k i * N l j * S k l =
      ∑ k, ∑ l, (N * A * N.transpose) k l * S k l := by
  calc ∑ i, ∑ j, A i j * ∑ k, ∑ l, N k i * N l j * S k l
      = ∑ i, ∑ j, ∑ k, ∑ l, N k i * A i j * N l j * S k l := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ i, ∑ k, ∑ j, ∑ l, N k i * A i j * N l j * S k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, N k i * A i j * N l j * S k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, N k i * A i j * N l j * S k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, N k i * A i j * N l j * S k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ l, (N * A * N.transpose) k l * S k l := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact Finset.sum_comm

/-- **Linear changes of variables between caloric polynomials.** If `N A Nᵀ = a² B`, then
`(x, t) ↦ p (N x, a² t)` is an `A`-caloric polynomial of parabolic degree at most `k` whenever
`p` is a `B`-caloric one: the parabolic degree does not grow under `t ↦ a² t`, `x ↦ N x`, and the
caloric residual is multiplied by `a²`. With `N = r⁻¹`, `A = B = 1` this is the invariance of
`Ā_k` under parabolic dilations; with `N = M⁻¹`, `a = 1`, `B = 1` it is the change of matrix from
the heat equation to `A = M Mᵀ`. -/
theorem comp_linear_mem_caloricPolys {A B N : Mat d} {a : ℝ} {k : ℕ} {p : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys B k) (hN : N * A * N.transpose = a ^ 2 • B) :
    (fun z : Vec d × ℝ => p (N.mulVec z.1, a ^ 2 * z.2)) ∈ caloricPolys A k := by
  obtain ⟨⟨P, hP, hPe⟩, hpc⟩ := hp
  have hpe : p = evalSpaceTime P := funext hPe
  have hsm : ContDiff ℝ 2 p := hpe ▸ contDiff_evalSpaceTime P
  refine ⟨⟨MvPolynomial.bind₁ (linearSubst N a) P,
    (parabolicDegree_bind₁_linearSubst_le N a P).trans hP, fun z => ?_⟩, fun z => ?_⟩
  · rw [evalSpaceTime_bind₁_linearSubst]
    exact hPe _
  · have hres := hpc (N.mulVec z.1, a ^ 2 * z.2)
    unfold caloricResidual at hres
    dsimp only at hres
    have hsl : ContDiff ℝ 2 (fun y : Vec d => p (y, a ^ 2 * z.2)) :=
      hsm.comp (contDiff_id.prodMk contDiff_const)
    show PDE.parTimeDeriv (fun z => p (N.mulVec z.1, a ^ 2 * z.2)) z -
      ∑ i, ∑ j, A i j * PDE.euclideanCoordSecondDeriv i j
        (fun y => p (N.mulVec y, a ^ 2 * z.2)) z.1 = 0
    rw [parTimeDeriv_comp_linear (hsm.differentiable (by norm_num)) N (a ^ 2) z]
    have hsec : ∀ i j, PDE.euclideanCoordSecondDeriv i j
        (fun y => p (N.mulVec y, a ^ 2 * z.2)) z.1 =
        ∑ k, ∑ l, N k i * N l j * PDE.euclideanCoordSecondDeriv k l
          (fun y => p (y, a ^ 2 * z.2)) (N.mulVec z.1) := fun i j =>
      euclideanCoordSecondDeriv_comp_mulVec hsl N i j z.1
    have hS : ∑ i, ∑ j, A i j * PDE.euclideanCoordSecondDeriv i j
        (fun y => p (N.mulVec y, a ^ 2 * z.2)) z.1 =
        ∑ i, ∑ j, A i j * ∑ k, ∑ l, N k i * N l j * PDE.euclideanCoordSecondDeriv k l
          (fun y => p (y, a ^ 2 * z.2)) (N.mulVec z.1) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsec i j]
    have hS2 : ∑ k, ∑ l, (a ^ 2 • B) k l * PDE.euclideanCoordSecondDeriv k l
        (fun y => p (y, a ^ 2 * z.2)) (N.mulVec z.1) =
        a ^ 2 * ∑ k, ∑ l, B k l * PDE.euclideanCoordSecondDeriv k l
          (fun y => p (y, a ^ 2 * z.2)) (N.mulVec z.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [hS]
    have key := sum_mul_sum_mul_transpose A N
      (fun k l => PDE.euclideanCoordSecondDeriv k l (fun y => p (y, a ^ 2 * z.2)) (N.mulVec z.1))
    rw [key, hN, hS2]
    linear_combination (a ^ 2) * hres

end LinearSubstitution

section Transfer

/-! ### Rescaling helpers (as in `CaloricAffineEstimate`) -/

private theorem pdeBall_eq_ball_zero (y : Vec d) {R : ℝ} (hR : 0 < R) :
    PDE.euclideanBall y R = ball y R := by
  ext x
  exact PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR

private def castParH1 {U V : Set (Vec d)} {I : Set ℝ} (h : U = V)
    (w : PDE.ParH1Function U I) : PDE.ParH1Function V I := h ▸ w

private theorem castParH1_toFun {U V : Set (Vec d)} {I : Set ℝ} (h : U = V)
    (w : PDE.ParH1Function U I) : (castParH1 h w).toFun = w.toFun := by
  subst h; rfl

private theorem castParH1_isWeakSolution {U V : Set (Vec d)} {I : Set ℝ}
    (a : PDE.ParCoeffField d) (h : U = V) (w : PDE.ParH1Function U I)
    (hw : PDE.IsParabolicWeakSolution a U I w) :
    PDE.IsParabolicWeakSolution a V I (castParH1 h w) := by
  subst h; exact hw

private theorem measurableSet_parabolicCylinder' (ρ : ℝ) :
    MeasurableSet (parabolicCylinder d ρ) :=
  (measurableSet_ball' 0 ρ).prod measurableSet_Ioc

/-- `∫_{Q_r} |f| ≤ |Q_r| ‖f‖_{L̲²(Q_r)}`. -/
private theorem setIntegral_abs_le_volume_mul_scalarRms' {r : ℝ} (hr : 0 < r)
    {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (parabolicCylinder d r))) :
    ∫ z in parabolicCylinder d r, |f z| ≤
      volume.real (parabolicCylinder d r) * scalarRms volume (parabolicCylinder d r) f := by
  have hp := volume_real_parabolicCylinder_pos (d := d) hr
  have ht : volume (parabolicCylinder d r) ≠ ⊤ := by
    intro h; simp [measureReal_def, h] at hp
  have : IsFiniteMeasure (volume.restrict (parabolicCylinder d r)) :=
    isFiniteMeasure_restrict.mpr ht
  have hμ : (volume.restrict (parabolicCylinder d r)).real univ ≠ 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]; exact hp.ne'
  have hfa : MemLp (fun z => |f z|) 2 (volume.restrict (parabolicCylinder d r)) := hf.abs
  have h0 : 0 ≤ ⨍ z in parabolicCylinder d r, (|f z| - ⨍ y in parabolicCylinder d r, |f y|) ^ 2 :=
    average_nonneg fun z => sq_nonneg _
  rw [average_sq_sub_const _ hμ hfa] at h0
  have hj : ⨍ z in parabolicCylinder d r, |f z| ≤ scalarRms volume (parabolicCylinder d r) f := by
    unfold scalarRms
    refine Real.le_sqrt_of_sq_le ?_
    simp only [sq_abs] at h0 ⊢
    linarith
  have hav : ∫ z in parabolicCylinder d r, |f z| =
      volume.real (parabolicCylinder d r) * ⨍ z in parabolicCylinder d r, |f z| := by
    rw [setAverage_eq, smul_eq_mul]; field_simp
  rw [hav]
  exact mul_le_mul_of_nonneg_left hj hp.le

private theorem timeMap_image_Ioc_zero' {r : ℝ} (hr : 0 < r) (s : ℝ) :
    PDE.Parabolic.Rescale.timeMap 0 r '' Ioc (-(s ^ 2)) 0 = Ioc (-((r * s) ^ 2)) 0 := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  ext t
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    rw [PDE.Parabolic.Rescale.timeMap_apply]
    constructor
    · have := mul_lt_mul_of_pos_left h1 hr2
      rw [mul_pow]
      linarith only [this]
    · have := mul_nonpos_of_nonneg_of_nonpos hr2.le h2
      linarith only [this]
  · rintro ⟨h1, h2⟩
    refine ⟨t / r ^ 2, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hr2, mul_pow] at *
      linarith only [h1]
    · exact div_nonpos_of_nonpos_of_nonneg h2 hr2.le
    · rw [PDE.Parabolic.Rescale.timeMap_apply]; field_simp; ring

private theorem cylMap_image_parabolicCylinder' {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 < s) :
    PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 '' parabolicCylinder d s =
      parabolicCylinder d (r * s) := by
  have hrs : 0 < r * s := mul_pos hr hs
  unfold parabolicCylinder
  rw [PDE.Parabolic.Rescale.cylMap_image_prod, timeMap_image_Ioc_zero' hr,
    ← pdeBall_eq_ball_zero 0 hs, ← pdeBall_eq_ball_zero 0 hrs,
    PDE.Parabolic.Rescale.spaceMap_image_euclideanBall 0 0 hr s]
  simp [PDE.Parabolic.Rescale.spaceMap_apply]

/-! ### The statements of the inputs -/

/-- **(8.33) on the unit cylinder for the heat equation** (rows T4 and T5 of the plan: the
commutator representative of `w` is smooth on `Q_{1/2}` with derivatives bounded by
`∫_{Q_1} |w|`, and its parabolic Taylor polynomial of order `k` at the origin is caloric and
approximates it to order `s^{k+1}`). For `k = 1` this is
`exists_affine_ae_caloric_unit_estimate`. The integral is a genuine one: an element of
`H¹_par(Q_1)` is integrable on `Q_1` (`integrableOn_parH1_ball_time_slab`). -/
def caloricPolyUnitEstimate_statement (d k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ w : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0),
    PDE.IsParabolicWeakSolution (fun _ => (1 : Mat d)) (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) w →
    ∃ p ∈ caloricPolys (1 : Mat d) k, ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) s ×ˢ Ioc (-(s ^ 2)) 0)),
        |w.toFun z - p z| ≤
          C * (∫ y in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w.toFun y|) * s ^ (k + 1)

/-- **(8.30) with `k = l = 0` for a constant symmetric matrix**: a weak solution of
`∂ₜ w - ∇·(A∇w) = 0` in `Q_r` is bounded on `Q_{r/2}` by `C ‖w‖_{L̲²(Q_r)}`, with `C(d, Λ)`. -/
def caloricInteriorBound_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ r : ℝ, 0 < r → ∀ w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0),
    PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0) w →
    ∀ᵐ z ∂(volume.restrict (parabolicCylinder d (r / 2))),
      |w.toFun z| ≤ C * scalarRms volume (parabolicCylinder d r) w.toFun

/-- **Equivalence of norms on the polynomials of parabolic degree at most `k`**, with parabolic
scaling: for every `θ ∈ (0, 1]` there is `C(θ, k, d)` such that a space-time polynomial of
parabolic degree at most `k` is bounded on `Q_r` by `C ‖p‖_{L̲²(Q_{θ r})}`. -/
def parabolicPolyNormEquiv_statement (d k : ℕ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ P : MvPolynomial (Option (Fin d)) ℝ, parabolicDegree P ≤ k →
    ∀ r : ℝ, 0 < r → ∀ z ∈ parabolicCylinder d r,
      |evalSpaceTime P z| ≤
        C * scalarRms volume (parabolicCylinder d (θ * r)) (evalSpaceTime P)

/-! ### From the unit cylinder to `Q_r` -/

/-- **(8.33) for the heat equation on `Q_r`, `s ≤ r / 2`**, from the unit-cylinder estimate by the
parabolic rescaling `ũ (y, σ) = w (r y, r² σ)`; the polynomial is `P (x / r, t / r²)`. For `k = 1`
this is `exists_affine_ae_caloric_identity_estimate`. -/
theorem exists_caloricPoly_ae_identity_estimate {k : ℕ}
    (hunit : caloricPolyUnitEstimate_statement d k) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      ∀ w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0),
      PDE.IsParabolicWeakSolution (fun _ => (1 : Mat d)) (ball (0 : Vec d) r)
        (Ioc (-(r ^ 2)) 0) w →
      ∃ p ∈ caloricPolys (1 : Mat d) k, ∀ s : ℝ, 0 < s → s ≤ r / 2 →
        ∀ᵐ z ∂(volume.restrict (parabolicCylinder d s)),
          |w.toFun z - p z| ≤
            C * (s / r) ^ (k + 1) * scalarRms volume (parabolicCylinder d r) w.toFun := by
  obtain ⟨C, hC, hunit⟩ := hunit
  have hV1 := volume_real_parabolicCylinder_pos (d := d) (r := 1) one_pos
  refine ⟨C * volume.real (parabolicCylinder d 1), mul_pos hC hV1, ?_⟩
  intro r hr w hw
  have hF := PDE.Parabolic.Rescale.cylMap_measurableEmbedding (0 : Vec d) hr 0
  have hI' : Ioc ((0 : ℝ) - r ^ 2) 0 ⊆ Ioc (-(r ^ 2)) 0 := by
    rw [zero_sub]
  set w' : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) r) (Ioc (-(r ^ 2)) 0) :=
    castParH1 (pdeBall_eq_ball_zero 0 hr).symm w with hw'def
  have hw' : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
      (PDE.euclideanBall (0 : Vec d) r) (Ioc (-(r ^ 2)) 0) w' :=
    castParH1_isWeakSolution _ _ w hw
  have hu1 := PDE.Parabolic.Rescale.isParabolicWeakSolution_rescale
    (fun _ => (1 : PDE.Mat d)) (0 : Vec d) hr 0 measurableSet_Ioc hI' w' hw'
  set u1 := PDE.Parabolic.Rescale.rescaleParH1 (0 : Vec d) hr 0 hI' w' with hu1def
  set u2 : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) :=
    castParH1 (pdeBall_eq_ball_zero 0 one_pos) u1 with hu2def
  have hu2 : PDE.IsParabolicWeakSolution (fun _ => (1 : Mat d)) (ball (0 : Vec d) 1)
      (Ioc (-1 : ℝ) 0) u2 :=
    castParH1_isWeakSolution _ _ u1 hu1
  have hu2fun : ∀ z, u2.toFun z =
      w.toFun (PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 z) := by
    intro z
    rw [hu2def, castParH1_toFun]
    show w'.toFun _ = _
    rw [hw'def, castParH1_toFun]
  obtain ⟨q, hq, hqe⟩ := hunit u2 hu2
  have hw2 : MemLp w.toFun 2 (volume.restrict (parabolicCylinder d r)) := w.memL2
  have hQ : PDE.euclideanBall (0 : Vec d) r ×ˢ Ioc ((0 : ℝ) - r ^ 2) 0 =
      parabolicCylinder d r := by
    unfold parabolicCylinder
    rw [pdeBall_eq_ball_zero 0 hr, zero_sub]
  have hint : ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |u2.toFun z| ≤
      volume.real (parabolicCylinder d 1) *
        scalarRms volume (parabolicCylinder d r) w.toFun := by
    have e1 : ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0 =
        PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0 := by
      rw [pdeBall_eq_ball_zero 0 one_pos]
    have e2 : ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |u2.toFun z| =
        ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
          |w.toFun (PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 z)| := by
      rw [e1]
      simp only [hu2fun]
    rw [e2]
    have := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul hF
      (PDE.Parabolic.Rescale.map_restrict_unitCylinder (0 : Vec d) hr 0)
      (fun y => |w.toFun y|)
    rw [this, hQ, ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg hr.le _)), smul_eq_mul]
    have hbound := setIntegral_abs_le_volume_mul_scalarRms' hr hw2
    have hvol : volume.real (parabolicCylinder d r) =
        r ^ (d + 2) * volume.real (parabolicCylinder d 1) := by
      have := volume_real_parabolicCylinder_mul (d := d) (L := r) (r := 1) hr
      rwa [mul_one] at this
    rw [hvol] at hbound
    have hrp : 0 < r ^ (d + 2) := pow_pos hr _
    calc (r ^ (d + 2))⁻¹ * ∫ z in parabolicCylinder d r, |w.toFun z|
        ≤ (r ^ (d + 2))⁻¹ * (r ^ (d + 2) * volume.real (parabolicCylinder d 1) *
            scalarRms volume (parabolicCylinder d r) w.toFun) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hrp.le)
      _ = _ := by field_simp
  -- the polynomial `q (x / r, t / r²)`
  set p : Vec d × ℝ → ℝ := fun z => q ((r⁻¹ • (1 : Mat d)).mulVec z.1, r⁻¹ ^ 2 * z.2) with hpdef
  have hp : p ∈ caloricPolys (1 : Mat d) k := by
    refine comp_linear_mem_caloricPolys hq ?_
    simp [Matrix.transpose_smul, smul_smul, sq]
  have hpq : ∀ x : Vec d × ℝ, p (PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 x) = q x := by
    intro x
    have h1 : (r⁻¹ • (1 : Mat d)).mulVec (0 + r • x.1) = x.1 := by
      rw [zero_add, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul]
    have h2 : r⁻¹ ^ 2 * (0 + r ^ 2 * x.2) = x.2 := by rw [zero_add]; field_simp
    show q ((r⁻¹ • (1 : Mat d)).mulVec (0 + r • x.1), r⁻¹ ^ 2 * (0 + r ^ 2 * x.2)) = q x
    rw [h1, h2]
  refine ⟨p, hp, ?_⟩
  intro s' hs' hs'r
  obtain ⟨s, rfl⟩ : ∃ s, s' = r * s := ⟨s' / r, by field_simp⟩
  have hs : 0 < s := pos_of_mul_pos_right hs' hr.le
  have hs1 : s ≤ 1 / 2 := by
    have : r * s ≤ r * (1 / 2) := by linarith
    exact le_of_mul_le_mul_left this hr
  have hae := hqe s hs hs1
  have hdiv : r * s / r = s := by field_simp
  rw [hdiv]
  have hbd : C * (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |u2.toFun z|) * s ^ (k + 1) ≤
      C * volume.real (parabolicCylinder d 1) * s ^ (k + 1) *
        scalarRms volume (parabolicCylinder d r) w.toFun := by
    have h1 := mul_le_mul_of_nonneg_left hint hC.le
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hs.le (k + 1))
    calc _ ≤ C * (volume.real (parabolicCylinder d 1) *
          scalarRms volume (parabolicCylinder d r) w.toFun) * s ^ (k + 1) := h2
      _ = _ := by ring
  have h1 : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) s ×ˢ Ioc (-(s ^ 2)) 0)),
      |w.toFun (PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 x) -
          p (PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 x)| ≤
        C * volume.real (parabolicCylinder d 1) * s ^ (k + 1) *
          scalarRms volume (parabolicCylinder d r) w.toFun := by
    filter_upwards [hae] with x hx
    rw [hpq x, ← hu2fun]
    exact hx.trans hbd
  have h2 := (hF.ae_map_iff (μ := volume.restrict (ball (0 : Vec d) s ×ˢ Ioc (-(s ^ 2)) 0))
    (p := fun y => |w.toFun y - p y| ≤
      C * volume.real (parabolicCylinder d 1) * s ^ (k + 1) *
        scalarRms volume (parabolicCylinder d r) w.toFun)).mpr h1
  rw [PDE.Parabolic.Rescale.map_restrict_cylMap (0 : Vec d) hr 0,
    Measure.ae_ennreal_smul_measure_iff
      (PDE.Parabolic.Rescale.ofReal_inv_pow_ne_zero hr _)] at h2
  have himg := cylMap_image_parabolicCylinder' (d := d) hr hs
  unfold parabolicCylinder at himg
  rw [himg] at h2
  exact h2

/-! ### Constant matrices -/

/-- **(8.33) at small ratios for a constant symmetric matrix** `1 ≤ A ≤ Λ`
(`caloricPolyApproximation_small_statement`), from the unit-cylinder estimate: with `A = M Mᵀ`,
`v (y, t) = w (M y, t)` solves the heat equation on `Q_{r/√Λ}`, and the polynomial is
`P (M⁻¹ x, t)`. For `k = 1` this is `exists_affine_ae_caloric_const_estimate`.

Filled gap (AKM 19729-19735, Exercise 8.10): the hint is applied to the heat equation on the unit
cylinder; (8.33) for `ā` on `Q_r` follows by the parabolic dilation and `x = My`, `MMᵀ = ā`
(AKM 19135-19136), which gives `s ≤ r/(2√Λ)`. Route audit ra224: PASS. -/
theorem caloricPolyApproximation_small {Λ : ℝ} (hΛ : 1 ≤ Λ) {k : ℕ}
    (hunit : caloricPolyUnitEstimate_statement d k) :
    caloricPolyApproximation_small_statement d Λ k := by
  obtain ⟨C₀, hC₀, hid⟩ := exists_caloricPoly_ae_identity_estimate hunit
  set a : ℝ := Real.sqrt Λ with ha
  have ha1 : 1 ≤ a := by
    rw [ha, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hΛ
  have hapos : 0 < a := by linarith
  have hκpos : 0 < Real.sqrt (a ^ (d + 2)) := Real.sqrt_pos.2 (pow_pos hapos _)
  refine ⟨C₀ * a ^ (k + 1) * Real.sqrt (a ^ (d + 2)), 1 / (2 * a), by positivity, by positivity,
    ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  intro A hAs hb r hr w hw
  obtain ⟨M, hdet, hMA⟩ := exists_mul_transpose_eq hAs hb
  set ρ : ℝ := r / a with hρdef
  have hρ : 0 < ρ := div_pos hr hapos
  have hρa : a * ρ = r := by rw [hρdef]; field_simp
  have hMV : matrixCLE M hdet '' ball (0 : Vec d) ρ ⊆ ball 0 r := by
    have h := matrixCLE_image_ball_subset hΛ hdet hMA hb ρ
    rwa [← ha, hρa] at h
  have hρr : ρ ≤ r := div_le_self hr.le ha1
  have hJI : Ioc (-(ρ ^ 2)) 0 ⊆ Ioc (-(r ^ 2)) 0 :=
    Ioc_subset_Ioc_left (by nlinarith)
  have hU : MeasurableSet (ball (0 : Vec d) r) := measurableSet_ball' 0 r
  have hvw := isParabolicWeakSolution_matrixParH1 M A hdet hMA hU measurableSet_Ioc
    hMV hJI w hw
  obtain ⟨q, hq, hqe⟩ := hid ρ hρ _ hvw
  -- the polynomial `q (M⁻¹ x, t)`
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet)
  set p : Vec d × ℝ → ℝ := fun z => q (M⁻¹.mulVec z.1, 1 ^ 2 * z.2) with hpdef
  have hp : p ∈ caloricPolys A k := by
    refine comp_linear_mem_caloricPolys hq ?_
    have h2 : M.transpose * M⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
    rw [← hMA, one_pow, one_smul, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one, hinv]
  have hpq : ∀ y : Vec d × ℝ, p (matrixCylCLE M hdet y) = q y := by
    intro y
    show q (M⁻¹.mulVec (M.mulVec y.1), 1 ^ 2 * y.2) = q y
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, one_pow, one_mul]
  refine ⟨p, hp, ?_⟩
  intro s hs hsθ
  have hs2 : s ≤ ρ / 2 := by
    have : 1 / (2 * a) * r = ρ / 2 := by rw [hρdef]; field_simp
    linarith
  have hae := hqe s hs hs2
  have hsub : matrixCylCLE M hdet '' parabolicCylinder d ρ ⊆ parabolicCylinder d r := by
    unfold parabolicCylinder
    rw [matrixCylCLE_image_prod]
    exact prod_mono hMV hJI
  have hκ : volume.real (parabolicCylinder d r) =
      a ^ (d + 2) * volume.real (parabolicCylinder d ρ) := by
    have := volume_real_parabolicCylinder_mul (d := d) (L := a) (r := ρ) hapos
    rwa [hρa] at this
  have hrms := scalarRms_comp_matrixCylCLE_le M hdet
    (one_le_abs_det_of_mul_transpose hdet hMA hb) hρ hr hsub hκ w.memL2
  have hbound : C₀ * (s / ρ) ^ (k + 1) * scalarRms volume (parabolicCylinder d ρ)
      (fun z => w.toFun (matrixCylCLE M hdet z)) ≤
      C₀ * a ^ (k + 1) * Real.sqrt (a ^ (d + 2)) * (s / r) ^ (k + 1) *
        scalarRms volume (parabolicCylinder d r) w.toFun := by
    have hs_ρ : (s / ρ) ^ (k + 1) = a ^ (k + 1) * (s / r) ^ (k + 1) := by
      rw [hρdef, div_div_eq_mul_div, mul_comm s a, mul_div_assoc, mul_pow]
    calc C₀ * (s / ρ) ^ (k + 1) * scalarRms volume (parabolicCylinder d ρ)
          (fun z => w.toFun (matrixCylCLE M hdet z))
        ≤ C₀ * (s / ρ) ^ (k + 1) * (Real.sqrt (a ^ (d + 2)) *
            scalarRms volume (parabolicCylinder d r) w.toFun) :=
          mul_le_mul_of_nonneg_left hrms (by positivity)
      _ = _ := by rw [hs_ρ]; ring
  have h1 : ∀ᵐ y ∂(volume.restrict (parabolicCylinder d s)),
      |w.toFun (matrixCylCLE M hdet y) - p (matrixCylCLE M hdet y)| ≤
        C₀ * a ^ (k + 1) * Real.sqrt (a ^ (d + 2)) * (s / r) ^ (k + 1) *
          scalarRms volume (parabolicCylinder d r) w.toFun := by
    filter_upwards [hae] with y hy
    rw [hpq y]
    exact hy.trans hbound
  have hGemb := matrixCylCLE_measurableEmbedding M hdet
  have h2 := (hGemb.ae_map_iff (μ := volume.restrict (parabolicCylinder d s))
    (p := fun y => |w.toFun y - p y| ≤
      C₀ * a ^ (k + 1) * Real.sqrt (a ^ (d + 2)) * (s / r) ^ (k + 1) *
        scalarRms volume (parabolicCylinder d r) w.toFun)).mpr h1
  rw [map_restrict_matrixCylCLE, Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hdet))).ne'] at h2
  have hQs : parabolicCylinder d s ⊆ matrixCylCLE M hdet '' parabolicCylinder d s := by
    unfold parabolicCylinder
    rw [matrixCylCLE_image_prod]
    exact prod_mono (ball_subset_matrixCLE_image hdet hMA hb s) subset_rfl
  exact ae_mono (Measure.restrict_mono hQs le_rfl) h2

/-! ### The printed range `s ∈ (0, r/2]` -/

/-- **(8.33) as printed, every `s ∈ (0, r/2]`, from the small ratios**: for `s ∈ (θ₀ r, r/2]`,
`|w - p| ≤ |w| + |p|` on `Q_s ⊆ Q_{r/2}`, where `|w| ≤ C ‖w‖_{L̲²(Q_r)}` by (8.30) and
`|p| ≤ C ‖p‖_{L̲²(Q_{θ₀ r})} ≤ C (‖w‖_{L̲²(Q_{θ₀ r})} + ‖w - p‖_{L̲²(Q_{θ₀ r})}) ≤ C ‖w‖_{L̲²(Q_r)}`
by the equivalence of norms on the polynomials of parabolic degree at most `k`; and
`(s/r)^{k+1} ≥ θ₀^{k+1}`.

Filled gap (AKM 19729-19735, Exercise 8.10): for `s ∈ (r/(2√Λ), r/2]`, `|w − p| ≤ |w| + |p|`
with (8.30) at order zero and the equivalence of norms on the polynomials of parabolic degree at
most `k`. Route audit ra224: PASS. -/
theorem caloricPolyApproximation_of_small {Λ : ℝ} {k : ℕ}
    (hsmall : caloricPolyApproximation_small_statement d Λ k)
    (hbd : caloricInteriorBound_statement d Λ) (hnorm : parabolicPolyNormEquiv_statement d k) :
    caloricPolyApproximation_statement d Λ k := by
  obtain ⟨C₁, θ₀, hC₁, hθ₀, hθ₀2, hsm⟩ := hsmall
  obtain ⟨C₂, hC₂, hb⟩ := hbd
  obtain ⟨C₃, hC₃, hn⟩ := hnorm θ₀ hθ₀ (by linarith)
  set K : ℝ := C₂ + C₃ * (Real.sqrt ((1 / θ₀) ^ (d + 2)) + C₁ * θ₀ ^ (k + 1)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hθk : 0 < θ₀ ^ (k + 1) := pow_pos hθ₀ _
  refine ⟨C₁ + K / θ₀ ^ (k + 1), by positivity, ?_⟩
  intro A hAs hAb r hr w hw
  obtain ⟨p, hp, hps⟩ := hsm A hAs hAb r hr w hw
  refine ⟨p, hp, ?_⟩
  obtain ⟨⟨P, hP, hPe⟩, -⟩ := hp
  intro s hs0 hsr
  set W := scalarRms volume (parabolicCylinder d r) w.toFun with hWdef
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hKθ : 0 ≤ K / θ₀ ^ (k + 1) := by positivity
  by_cases hsθ : s ≤ θ₀ * r
  · filter_upwards [hps s hs0 hsθ] with z hz
    refine hz.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hW)
  · rw [not_le] at hsθ
    have hθr : 0 < θ₀ * r := mul_pos hθ₀ hr
    have hθrr : θ₀ * r ≤ r := by nlinarith
    have hθsub := parabolicCylinder_subset (d := d) hθr.le hθrr
    have hwθ : MemLp w.toFun 2 (volume.restrict (parabolicCylinder d (θ₀ * r))) :=
      w.memL2.mono_measure (Measure.restrict_mono hθsub le_rfl)
    set Y := scalarRms volume (parabolicCylinder d (θ₀ * r)) (evalSpaceTime P) with hYdef
    have hpb : ∀ z ∈ parabolicCylinder d r, |p z| ≤ C₃ * Y := fun z hz => by
      rw [hPe z]; exact hn P hP r hr z hz
    have hVθ := volume_real_parabolicCylinder_pos (d := d) hθr
    have hfinθ : volume (parabolicCylinder d (θ₀ * r)) ≠ ⊤ := by
      intro h; simp [measureReal_def, h] at hVθ
    have : IsFiniteMeasure (volume.restrict (parabolicCylinder d (θ₀ * r))) :=
      isFiniteMeasure_restrict.mpr hfinθ
    have hpθ : MemLp p 2 (volume.restrict (parabolicCylinder d (θ₀ * r))) := by
      have hpe : p = evalSpaceTime P := funext hPe
      refine MemLp.of_bound ?_ (C₃ * Y) ?_
      · rw [hpe]
        exact (contDiff_evalSpaceTime P (n := 0)).continuous.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_parabolicCylinder' (θ₀ * r))] with z hz
        rw [Real.norm_eq_abs]
        exact hpb z (hθsub hz)
    have hY : Y ≤ Real.sqrt ((1 / θ₀) ^ (d + 2)) * W + C₁ * θ₀ ^ (k + 1) * W := by
      have e : evalSpaceTime P = fun z => w.toFun z - (w.toFun z - p z) := by
        funext z; rw [hPe z]; ring
      have h1 := scalarRms_sub_le_of_memLp (g := fun z => w.toFun z - p z) hwθ (hwθ.sub hpθ)
      have h1' : Y ≤ scalarRms volume (parabolicCylinder d (θ₀ * r)) w.toFun +
          scalarRms volume (parabolicCylinder d (θ₀ * r)) (fun z => w.toFun z - p z) := by
        rw [hYdef, e]; exact h1
      have h2 := scalarRms_parabolicCylinder_le (d := d) hθr hθrr w.memL2
      have hr1 : r / (θ₀ * r) = 1 / θ₀ := by field_simp
      rw [hr1] at h2
      have h3 : scalarRms volume (parabolicCylinder d (θ₀ * r)) (fun z => w.toFun z - p z) ≤
          C₁ * θ₀ ^ (k + 1) * W := by
        refine scalarRms_parabolicCylinder_le_of_ae_abs_le hθr (by positivity) ?_
        filter_upwards [hps (θ₀ * r) hθr le_rfl] with z hz
        rwa [mul_div_cancel_right₀ θ₀ hr.ne'] at hz
      linarith
    have hwb := (hb A hAs hAb r hr w hw).filter_mono
      (ae_mono (Measure.restrict_mono (parabolicCylinder_subset (d := d) hs0.le hsr) le_rfl))
    have hsrr : s ≤ r := by linarith
    filter_upwards [hwb, ae_restrict_mem (measurableSet_parabolicCylinder' (d := d) s)]
      with z hz hzs
    have hpz := hpb z (parabolicCylinder_subset (d := d) hs0.le hsrr hzs)
    have hθs : θ₀ ^ (k + 1) ≤ (s / r) ^ (k + 1) := by
      refine pow_le_pow_left₀ hθ₀.le ?_ _
      rw [le_div_iff₀ hr]; exact hsθ.le
    have hKW : K * W ≤ K / θ₀ ^ (k + 1) * (s / r) ^ (k + 1) * W := by
      have : K = K / θ₀ ^ (k + 1) * θ₀ ^ (k + 1) := (div_mul_cancel₀ K hθk.ne').symm
      calc K * W = K / θ₀ ^ (k + 1) * θ₀ ^ (k + 1) * W := by rw [← this]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hθs hKθ) hW
    have hmain : |w.toFun z - p z| ≤ K * W := by
      calc |w.toFun z - p z| ≤ |w.toFun z| + |p z| := abs_sub _ _
        _ ≤ C₂ * W + C₃ * Y := add_le_add hz hpz
        _ ≤ C₂ * W + C₃ * (Real.sqrt ((1 / θ₀) ^ (d + 2)) * W + C₁ * θ₀ ^ (k + 1) * W) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hY hC₃.le)
        _ = K * W := by rw [hK]; ring
    have hC1 : 0 ≤ C₁ * (s / r) ^ (k + 1) * W := by positivity
    calc |w.toFun z - p z| ≤ K / θ₀ ^ (k + 1) * (s / r) ^ (k + 1) * W := hmain.trans hKW
      _ ≤ (C₁ + K / θ₀ ^ (k + 1)) * (s / r) ^ (k + 1) * W := by
          rw [add_mul, add_mul]; linarith

/-- **(8.33) for every `k`, as printed** (`caloricPolyApproximation_statement`), from the
unit-cylinder estimate, (8.30) at order zero and the equivalence of norms on the polynomials of
parabolic degree at most `k`. -/
theorem caloricPolyApproximation {Λ : ℝ} (hΛ : 1 ≤ Λ) {k : ℕ}
    (hunit : caloricPolyUnitEstimate_statement d k) (hbd : caloricInteriorBound_statement d Λ)
    (hnorm : parabolicPolyNormEquiv_statement d k) :
    caloricPolyApproximation_statement d Λ k :=
  caloricPolyApproximation_of_small (caloricPolyApproximation_small hΛ hunit) hbd hnorm

end Transfer

end QSH
