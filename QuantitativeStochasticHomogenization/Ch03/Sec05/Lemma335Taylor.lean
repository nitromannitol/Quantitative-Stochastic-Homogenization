import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335Trace
import QuantitativeStochasticHomogenization.Ch03.Sec02.TaylorHarmonic
import PDEFoundation.Analysis.IteratedCoordDeriv
import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallNormal

/-!
# The Taylor polynomial at a boundary point (plan gap G5, Lemma 3.35)

The last step of the proof of Lemma 3.35 (AKM 7878-7880) applies Lemma 3.30 to `v_r`, which vanishes
on `B_r ∩ ∂H_e`, and takes the Taylor polynomial of `v_r` at the boundary point `0` (plan gap G5).
Lemma 3.30 bounds the derivatives of `v_r` on the open half ball only. This module gives the
Taylor polynomial at a point of the closure of a convex open set `U` from bounds on `U`:

* the derivatives `Dʲ v(y)` are Lipschitz on `U` (mean value theorem on the convex `U`), so they
  converge to limits `Bⱼ` along `yₙ → 0` (`yₙ = y₀ / (n + 1)`);
* `T(x) = ∑_{j ≤ k} Bⱼ(x, …, x)/j!` satisfies `|v(x) - T(x)| ≤ M_{k+1} ‖x‖^{k+1}/(k+1)!` on `U`
  (Taylor's formula at `yₙ` along segments in `U`, `PDE.taylor_line`, and `n → ∞`);
* `T` is `A`-harmonic when `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ v = 0` on `U`: `∑ᵢⱼ Aᵢⱼ Dʲ⁺² v(y)(…, eᵢ, eⱼ)` is the
  `j`-th derivative of `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ v` at `y ∈ U`, hence zero, and so is its limit
  (`exists_boundaryTaylorPoly`).
-/

open Set Filter Topology MvPolynomial

noncomputable section

namespace QSH

variable {d : ℕ}

open TaylorHarmonic

private theorem isSymm_iteratedFDeriv_of_contDiffOn' {U : Set (Vec d)} (hU : IsOpen U)
    {g : Vec d → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : Vec d} (hx : x ∈ U) (n : ℕ) :
    IsSymm (iteratedFDeriv ℝ n g x) := by
  intro σ w
  set B := iteratedFDeriv ℝ n g x with hBdef
  have hbasis : ∀ ι : Fin n → Fin d,
      (B fun k => PDE.basisVec (ι (σ k))) = B fun k => PDE.basisVec (ι k) := fun ι => by
    rw [hBdef, PDE.iteratedFDeriv_eq_iteratedCoordDeriv hU hg n (fun k => ι (σ k)) x hx,
      PDE.iteratedFDeriv_eq_iteratedCoordDeriv hU hg n ι x hx]
    exact PDE.iteratedCoordDeriv_comp_perm hU hg n ι σ x hx
  have hexp : ∀ u : Fin n → Vec d,
      B u = ∑ ι : Fin n → Fin d, (∏ k, u k (ι k)) * B fun k => PDE.basisVec (ι k) := fun u => by
    have hu : u = fun k => ∑ a, u k a • PDE.basisVec a :=
      funext fun k => PDE.vec_eq_sum_basisVec (u k)
    conv_lhs => rw [hu]
    rw [B.map_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [B.map_smul_univ, smul_eq_mul]
  rw [hexp (w ∘ σ), hexp w]
  conv_lhs => rw [← (σ.symm.arrowCongr (Equiv.refl (Fin d))).sum_comp]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp_apply, id_eq]
  rw [Equiv.prod_comp σ (fun k => w k (ι k)), hbasis]

/-- The derivatives of `v` are Lipschitz on a convex open set where the next derivative is
bounded. -/
theorem norm_iteratedFDeriv_sub_le_of_convex {U : Set (Vec d)} (hUo : IsOpen U)
    (hUc : Convex ℝ U) {v : Vec d → ℝ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) {j : ℕ} {C : ℝ}
    (hC : ∀ z ∈ U, ‖iteratedFDeriv ℝ (j + 1) v z‖ ≤ C) {x y : Vec d} (hx : x ∈ U)
    (hy : y ∈ U) : ‖iteratedFDeriv ℝ j v y - iteratedFDeriv ℝ j v x‖ ≤ C * ‖y - x‖ := by
  refine hUc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fderiv ℝ (iteratedFDeriv ℝ j v)) (fun z hz => ?_) (fun z hz => ?_) hx hy
  · exact ((hv.contDiffAt (hUo.mem_nhds hz)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top j)).hasFDerivAt.hasFDerivWithinAt
  · rw [norm_fderiv_iteratedFDeriv]; exact hC z hz

private theorem cauchySeq_iteratedFDeriv {U : Set (Vec d)} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {v : Vec d → ℝ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) {j : ℕ} {C : ℝ}
    (hC : ∀ z ∈ U, ‖iteratedFDeriv ℝ (j + 1) v z‖ ≤ C) {y : ℕ → Vec d} (hyU : ∀ n, y n ∈ U)
    (hy : CauchySeq y) : CauchySeq fun n => iteratedFDeriv ℝ j v (y n) := by
  rw [Metric.cauchySeq_iff] at hy ⊢
  intro ε hε
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (hyU 0))
  obtain ⟨N, hN⟩ := hy (ε / (C + 1)) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 := norm_iteratedFDeriv_sub_le_of_convex hUo hUc hv hC (hyU n) (hyU m)
  have h2 : ‖y m - y n‖ < ε / (C + 1) := by rw [← dist_eq_norm]; exact hN m hm n hn
  calc ‖iteratedFDeriv ℝ j v (y m) - iteratedFDeriv ℝ j v (y n)‖ ≤ C * ‖y m - y n‖ := h1
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h2.le hC0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- `∑ᵢⱼ Aᵢⱼ Dᵐ⁺² v(y)(x, …, x, eᵢ, eⱼ) = 0` at the points of an open set where
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ v = 0`. -/
theorem sum_iteratedFDeriv_snoc_snoc_eq_zero_of_divGrad {U : Set (Vec d)} (hUo : IsOpen U)
    {v : Vec d → ℝ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (A : Mat d)
    (hA : ∀ z ∈ U, ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ v) z (unitVector i) (unitVector j) = 0)
    {y : Vec d} (hy : y ∈ U) (m : ℕ) (x : Vec d) :
    ∑ i, ∑ j, A i j * iteratedFDeriv ℝ (m + 2) v y
      (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (unitVector i)) (unitVector j)) = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : (Vec d →L[ℝ] Vec d →L[ℝ] ℝ) →L[ℝ] ℝ,
      L = ∑ i : Fin d, ∑ j : Fin d, A i j • (ContinuousLinearMap.apply ℝ ℝ (unitVector j)).comp
        (ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] ℝ) (unitVector i)) := ⟨_, rfl⟩
  have hLapp : ∀ T : Vec d →L[ℝ] Vec d →L[ℝ] ℝ,
      L T = ∑ i, ∑ j, A i j * T (unitVector i) (unitVector j) := fun T => by
    rw [hL]; simp
  have hy0 : ContDiffAt ℝ (⊤ : ℕ∞) v y := hv.contDiffAt (hUo.mem_nhds hy)
  have hf2 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ v)) y :=
    (hy0.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hstep : ∀ i j : Fin d, iteratedFDeriv ℝ (m + 2) v y
      (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (unitVector i)) (unitVector j)) =
      iteratedFDeriv ℝ m (fderiv ℝ (fderiv ℝ v)) y (fun _ => x) (unitVector i)
        (unitVector j) := fun i j => by
    rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last,
      iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have hcomp : iteratedFDeriv ℝ m (⇑L ∘ fderiv ℝ (fderiv ℝ v)) y =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ (fderiv ℝ v)) y) :=
    L.iteratedFDeriv_comp_left hf2 (i := m) (by exact_mod_cast le_top)
  have hLf : (⇑L ∘ fderiv ℝ (fderiv ℝ v)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hUo.mem_nhds hy] with z hz
    rw [Function.comp_apply, hLapp]
    exact hA z hz
  rw [(hLf.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero] at hcomp
  have h := congrArg (fun T => T (fun _ : Fin m => x)) hcomp
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    hLapp] at h
  simp only [hstep]
  exact h.symm

/-- The homogeneous polynomial `x ↦ B(x, …, x)` of a symmetric `(m + 2)`-linear form is
`A`-harmonic when `∑ᵢⱼ Aᵢⱼ B(x, …, x, eᵢ, eⱼ) = 0` for every `x`. -/
private theorem polyDivGrad_multilinearPoly_eq_zero (A : Mat d) {m : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 2) => Vec d) ℝ) (hB : IsSymm B)
    (hAB : ∀ x : Vec d, ∑ i, ∑ j, A i j *
      B (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (unitVector i)) (unitVector j)) = 0) :
    polyDivGrad A (PDE.multilinearPoly B) = 0 := by
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero]
  have hdiag : (fun y => eval y (PDE.multilinearPoly B)) = fun y => B fun _ => y :=
    funext fun y => PDE.eval_multilinearPoly B y
  have hd1 : ∀ j, (fun y => eval y (pderiv j (PDE.multilinearPoly B))) =
      fun y => ((m : ℝ) + 2) * fixLast B (unitVector j) (fun _ => y) := by
    intro j; funext y
    rw [← coordinateDerivative_eval, coordinateDerivative, hdiag, fderiv_diag_apply B hB,
      fixLast_apply]
    push_cast; ring
  have hd2 : ∀ i j, eval x (pderiv i (pderiv j (PDE.multilinearPoly B))) =
      ((m : ℝ) + 2) * (((m : ℝ) + 1) *
        B (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (unitVector i)) (unitVector j))) := by
    intro i j
    have hdiff : DifferentiableAt ℝ (fun y : Vec d => fixLast B (unitVector j) fun _ => y) x :=
      (hasFDerivAt_diag _ (isSymm_fixLast B hB _) x).differentiableAt
    rw [← coordinateDerivative_eval, hd1, coordinateDerivative, fderiv_const_mul hdiff,
      smul_apply, smul_eq_mul,
      fderiv_diag_apply _ (isSymm_fixLast B hB _), fixLast_apply]
  rw [polyDivGrad_apply, map_sum]
  simp only [map_sum, smul_eval, hd2]
  have e : ∀ i j, A i j * (((m : ℝ) + 2) * (((m : ℝ) + 1) *
      B (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (unitVector i)) (unitVector j)))) =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * (A i j *
        B (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (unitVector i)) (unitVector j))) := by
    intro i j; ring
  simp only [e, ← Finset.mul_sum, hAB x, mul_zero]

/-- **The Taylor polynomial at a boundary point** (plan gap G5). Let `U` be convex and open,
`t y₀ ∈ U` for `t ∈ (0, 1]`, `v` smooth on `U` with `‖Dᵐ v‖ ≤ M m` on `U` for `m ≤ k + 1`. Then
there is a polynomial `P` of degree at most `k` (the Taylor polynomial of `v` at `0 ∈ ∂U`, with the
limits of the derivatives along `y₀/(n+1)`) with `|v(x) - P(x)| ≤ M_{k+1} ‖x‖^{k+1}/(k+1)!` on `U`,
`|P(x)| ≤ ∑_{j ≤ k} M_j ‖x‖^j/j!`, and `P ∈ Ā_k` when `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ v = 0` on `U`. -/
theorem exists_boundaryTaylorPoly {U : Set (Vec d)} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {y₀ : Vec d} (hy₀ : ∀ t : ℝ, 0 < t → t ≤ 1 → t • y₀ ∈ U) {v : Vec d → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (k : ℕ) {M : ℕ → ℝ}
    (hM : ∀ m ≤ k + 1, ∀ x ∈ U, ‖iteratedFDeriv ℝ m v x‖ ≤ M m) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧
      (∀ x ∈ U, |v x - eval x P| ≤ M (k + 1) * ‖x‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) ∧
      (∀ x, |eval x P| ≤ ∑ j ∈ Finset.range (k + 1), M j * ‖x‖ ^ j / (j.factorial : ℝ)) ∧
      ∀ A : Mat d, (∀ z ∈ U, ∑ i, ∑ j, A i j *
          fderiv ℝ (fderiv ℝ v) z (unitVector i) (unitVector j) = 0) →
        P ∈ harmonicPolySpace A k := by
  set y : ℕ → Vec d := fun n => (1 / ((n : ℝ) + 1)) • y₀ with hydef
  have hyU : ∀ n, y n ∈ U := fun n =>
    hy₀ _ (by positivity) (by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)])
  have hy0 : Tendsto y atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const y₀
    rwa [zero_smul] at this
  set B : ∀ j : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec d) ℝ :=
    fun j => limUnder atTop fun n => iteratedFDeriv ℝ j v (y n) with hBdef
  have hT : ∀ j ≤ k, Tendsto (fun n => iteratedFDeriv ℝ j v (y n)) atTop (𝓝 (B j)) :=
    fun j hj => (cauchySeq_iteratedFDeriv hUo hUc hv (hM (j + 1) (by omega)) hyU
      hy0.cauchySeq).tendsto_limUnder
  have hsym : ∀ j ≤ k, IsSymm (B j) := by
    intro j hj σ w
    have h1 := ((continuous_eval_const (w ∘ σ)).tendsto (B j)).comp (hT j hj)
    have h2 := ((continuous_eval_const w).tendsto (B j)).comp (hT j hj)
    have e : ((fun T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec d) ℝ => T (w ∘ σ)) ∘
        fun n => iteratedFDeriv ℝ j v (y n)) =
        ((fun T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec d) ℝ => T w) ∘
        fun n => iteratedFDeriv ℝ j v (y n)) :=
      funext fun n => isSymm_iteratedFDeriv_of_contDiffOn' hUo hv (hyU n) j σ w
    rw [e] at h1
    exact tendsto_nhds_unique h1 h2
  have hnorm : ∀ j ≤ k, ‖B j‖ ≤ M j := fun j hj =>
    le_of_tendsto' (hT j hj).norm fun n => hM j (by omega) _ (hyU n)
  set P : MvPolynomial (Fin d) ℝ := ∑ j ∈ Finset.range (k + 1),
    C ((j.factorial : ℝ)⁻¹) * PDE.multilinearPoly (B j) with hPdef
  have heval : ∀ x, eval x P = ∑ j ∈ Finset.range (k + 1),
      (j.factorial : ℝ)⁻¹ * B j (fun _ => x) := fun x => by
    rw [hPdef, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, PDE.eval_multilinearPoly, eval_C]
  have hdeg : P.totalDegree ≤ k := by
    refine totalDegree_finsetSum_le fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h : (C ((j.factorial : ℝ)⁻¹) * PDE.multilinearPoly (B j) :
        MvPolynomial (Fin d) ℝ).IsHomogeneous j := by
      simpa using (isHomogeneous_C (Fin d) ((j.factorial : ℝ)⁻¹)).mul
        (PDE.multilinearPoly_isHomogeneous (B j))
    exact h.totalDegree_le.trans hj'
  refine ⟨P, hdeg, fun x hx => ?_, fun x => ?_, fun A hA => ?_⟩
  · -- Taylor's formula at `yₙ`, then `n → ∞`
    have hstep : ∀ n, |v x - ∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ j v (y n) (fun _ => x - y n)| ≤
        M (k + 1) * ‖x - y n‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      intro n
      set V := {z : Vec d | z + y n ∈ U} with hV
      have hVo : IsOpen V := hUo.preimage (continuous_id.add continuous_const)
      have hstar : ∀ z ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ V := by
        intro z hz t ht
        have hc := hUc hz (hyU n) ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel t 1)
        have e : t • (z + y n) + (1 - t) • y n = t • z + y n := by
          rw [smul_add, sub_smul, one_smul]; abel
        show t • z + y n ∈ U
        rwa [← e]
      have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => v (z + y n)) V :=
        hv.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz => hz
      have hxV : x - y n ∈ V := by show x - y n + y n ∈ U; rwa [sub_add_cancel]
      obtain ⟨ξ, hξ, h⟩ := PDE.taylor_line hVo hstar hf hxV k
      have hξV : ξ • (x - y n) ∈ V := hstar _ hxV ξ (Ioo_subset_Icc_self hξ)
      simp only [iteratedFDeriv_comp_add_right, zero_add, sub_add_cancel] at h
      rw [h, add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) <
        ((k + 1).factorial : ℝ))]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← Real.norm_eq_abs]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hM (k + 1) le_rfl _ hξV) (by positivity)
    have hxy : Tendsto (fun n => x - y n) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub hy0
    have hS : Tendsto (fun n => ∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ j v (y n) (fun _ => x - y n)) atTop
        (𝓝 (∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ)⁻¹ * B j (fun _ => x))) := by
      refine tendsto_finsetSum _ fun j hj => (Tendsto.const_mul _ ?_)
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hp := (hT j hj').prodMk_nhds (tendsto_pi_nhds.2 fun _ : Fin j => hxy)
      exact (continuous_eval.tendsto _).comp hp
    have hL := ((tendsto_const_nhds (x := v x)).sub hS).abs
    have hR : Tendsto (fun n => M (k + 1) * ‖x - y n‖ ^ (k + 1) / ((k + 1).factorial : ℝ))
        atTop (𝓝 (M (k + 1) * ‖x‖ ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
      ((hxy.norm.pow _).const_mul _).div_const _
    rw [heval]
    exact le_of_tendsto_of_tendsto' hL hR hstep
  · rw [heval]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [abs_mul, abs_inv, Nat.abs_cast, div_eq_inv_mul, mul_comm (M j)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact mul_le_mul_of_nonneg_left (hnorm j hj') (by positivity)
  · refine Submodule.mem_inf.2 ⟨(mem_restrictTotalDegree _ _ _).2 hdeg,
      LinearMap.mem_ker.2 ?_⟩
    rw [hPdef, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [C_mul', map_smul]
    refine smul_eq_zero_of_right _ ?_
    match j, hj', hsym j hj' with
    | 0, _, _ =>
      exact polyDivGrad_eq_zero A (k := 0) zero_le_one ((mem_restrictTotalDegree _ _ _).2
        (PDE.multilinearPoly_isHomogeneous _).totalDegree_le)
    | 1, _, _ =>
      exact polyDivGrad_eq_zero A (k := 1) le_rfl ((mem_restrictTotalDegree _ _ _).2
        (PDE.multilinearPoly_isHomogeneous _).totalDegree_le)
    | m + 2, hmk, hBs =>
      refine polyDivGrad_multilinearPoly_eq_zero A _ hBs fun x => ?_
      have hlim : Tendsto (fun n => ∑ i, ∑ j, A i j * iteratedFDeriv ℝ (m + 2) v (y n)
          (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (unitVector i)) (unitVector j))) atTop
          (𝓝 (∑ i, ∑ j, A i j *
            B (m + 2) (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (unitVector i))
              (unitVector j)))) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          Tendsto.const_mul _ (((continuous_eval_const _).tendsto _).comp (hT (m + 2) hmk))
      have hzero : (fun n => ∑ i, ∑ j, A i j * iteratedFDeriv ℝ (m + 2) v (y n)
          (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (unitVector i)) (unitVector j))) =
          fun _ => 0 :=
        funext fun n => sum_iteratedFDeriv_snoc_snoc_eq_zero_of_divGrad hUo hv A hA (hyU n) m x
      rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The weak equation `∇·A∇w = 0` for `w` smooth on an open set gives the classical one in the form
`∑ᵢⱼ Aᵢⱼ D²w(z)(eᵢ, eⱼ) = 0` (`HasWeakDivergence.classical_of_contDiffOn`). -/
theorem sum_fderiv_fderiv_eq_zero_of_hasWeakDivergence {U : Set (Vec d)} (hU : IsOpen U)
    {A : Mat d} {w : Vec d → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U)
    (hdiv : HasWeakDivergence U (fun x => A.mulVec (gradient w x)) (fun _ => 0)) :
    ∀ z ∈ U, ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ w) z (unitVector i) (unitVector j) = 0 := by
  intro z hz
  have h := HasWeakDivergence.classical_of_contDiffOn hU hw hdiv z hz
  rw [Fintype.sum_prod_type] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hd : DifferentiableAt ℝ (fderiv ℝ w) z :=
    ((hw.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt
      (by simp)
  simp only [tangentialDeriv_cons, tangentialDeriv_nil]
  show fderiv ℝ (fderiv ℝ w) z (unitVector i) (unitVector j) =
    fderiv ℝ (fun y => fderiv ℝ w y (unitVector j)) z (unitVector i)
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

end QSH
