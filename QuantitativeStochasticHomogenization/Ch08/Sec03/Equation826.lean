import QuantitativeStochasticHomogenization.Ch08.Sec03.Equation827
import QuantitativeStochasticHomogenization.Ch08.Sec03.BallNeumann
import QuantitativeStochasticHomogenization.Ch08.Sec01.CaccioppoliEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec02.Mollifier

/-!
# (8.26): the spatial averages of a parabolic solution against its space-time average

Armstrong, Kuusi and Mourrat, *Quantitative Stochastic Homogenization and Large-Scale
Regularity*, Section 8.3, proof of Remark 8.8, AKM 19533-19588:
`R⁻² ∫_{−R²}^0 |(u(t, ·))_{B_R} − (u)_{Q_R}|² dt ⩽ C R² ‖∇u‖²_{L̲²(Q_R)}` (8.26).

The print selects `ϕ ∈ C_c^∞(B_R)` with `∫_{B_R} ϕ = 1` and
`‖∇ϕ‖_{L^∞} ⩽ C R^{−(d+1)}` (AKM 19540), proves (8.27) for it (AKM 19541-19561), takes the
solution `ψ` of the Neumann problem `−Δψ = |B_R|⁻¹ − ϕ` in `B_R`, `n · ∇ψ = 0` on `∂B_R`, with
`‖∇ψ‖²_{L²(B_R)} ⩽ C R^{2−d}` (AKM 19564-19570), and writes, for every `t` (AKM 19570-19579),
`R⁻² |(u(t))_{B_R} − ∫ ϕ u(t)|² = R⁻² |∫ ∇ψ · ∇u(t)|²`
`⩽ C R^{−2} ‖∇ψ‖² ‖∇u(t)‖² ⩽ C ‖∇u(t)‖²_{L̲²}`;
integration in `t` (AKM 19581-19586) and (8.27) give (8.26) (AKM 19588).

* Step 1, the function `ϕ = ζ_{R/2}`, the rescaled standard mollifier
  (`equation826_bump`): smooth, supported in `B_R`, `∫ ϕ = 1` and `|∇ϕ| ≤ K₁ R^{−(d+1)}`; the
  bound `|ϕ| ≤ 2 K₁ R^{−d}` needed by the Neumann estimate is derived from the gradient bound
  and the support (`abs_le_two_mul_of_gradient_le`, `abs_le_of_gradient_le_rpow`, filled gap);
* Step 2, almost every time slice of `u ∈ H¹_par(Q_R)` lies in `H¹(B_R)` (`ae_h1_slice`);
* Step 3, the Neumann step for one slice (`sq_setAverage_sub_integral_le_of_neumann`):
  `(⨍_{B_R} v − ∫ ϕ v)² = (∫ ∇ψ · ∇v)² ≤ ‖∇ψ‖² ‖∇v‖²`, with the bound of `‖∇ψ‖²` from
  `exists_ball_neumann_solution_inv_volume_sub`;
* Step 4, Fubini on `Q_R` (`integral_ball_prod_Ioc_eq`): `(u)_{Q_R}` is the time average of
  the spatial averages, and `∫ ‖∇u(t)‖² dt = ∫_{Q_R} |∇u|²`;
* Step 5 (filled gap: "combining this with (8.27)"), the time average of `|A(t) − (A)|²` is at
  most that of `|A(t) − c|²` for every constant `c` (`equation826_setAverage_sq_sub_le`); with
  `c = ∫ ϕ u(t₀)`, `|A(t) − c|² ≤ 2 |A(t) − ∫ ϕ u(t)|² + 2 |∫ ϕ u(t) − ∫ ϕ u(t₀)|²`, the
  first term by Step 3 and the second by (8.27) (`equation_8_27`), integrated in `t`
  (`equation826_variance_le`); then `equation_8_26`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Step 1: the function `ϕ` -/

/-- **Step 1** (AKM 19540, "select `ϕ ∈ C_c^∞(B_R)` with `∫_{B_R} ϕ = 1` and
`‖∇ϕ‖_{L^∞(B_R)} ⩽ C R^{−(d+1)}`"): `ϕ = ζ_{R/2}`, with `|∇ϕ| ≤ K₁ R^{−(d+1)}`, `K₁` depending
only on `d`. -/
theorem equation826_bump :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ R : ℝ, 0 < R →
      ContDiff ℝ (⊤ : ℕ∞) (scaledMollifier (R / 2) : Vec d → ℝ) ∧
      HasCompactSupport (scaledMollifier (R / 2) : Vec d → ℝ) ∧
      tsupport (scaledMollifier (R / 2) : Vec d → ℝ) ⊆ ball (0 : Vec d) R ∧
      (∀ x : Vec d, euclideanNorm (gradient (scaledMollifier (R / 2) : Vec d → ℝ) x) ≤
        K₁ * R ^ (-((d : ℝ) + 1))) ∧
      Integrable (scaledMollifier (R / 2) : Vec d → ℝ) (volume.restrict (ball (0 : Vec d) R)) ∧
      ∫ x in ball (0 : Vec d) R, scaledMollifier (R / 2) x = 1 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_coordinateDerivative_scaledMollifier_le (d := d)
  refine ⟨Real.sqrt d * C₁ * 2 ^ (d + 1), by positivity, fun R hR => ?_⟩
  have hR2 : 0 < R / 2 := by linarith
  have hsub : tsupport (scaledMollifier (R / 2) : Vec d → ℝ) ⊆ ball (0 : Vec d) R := by
    intro x hx
    have h := tsupport_scaledMollifier_subset hR2 hx
    change euclideanNorm (x - 0) < R
    rw [sub_zero]
    exact lt_of_le_of_lt h (by linarith)
  have hzero : ∀ x ∉ ball (0 : Vec d) R, scaledMollifier (R / 2) x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
  refine ⟨contDiff_scaledMollifier, hasCompactSupport_scaledMollifier hR2, hsub,
    fun x => ?_, (integrable_scaledMollifier hR2).integrableOn, ?_⟩
  · have hk : ∀ k : Fin d, gradient (scaledMollifier (R / 2)) x k ^ 2 ≤
        (C₁ * ((R / 2) ^ d)⁻¹ * (R / 2)⁻¹) ^ 2 := fun k => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h₁ (R / 2) hR2 k x) 2
    have hsq : euclideanSq (gradient (scaledMollifier (R / 2)) x) ≤
        d * (C₁ * ((R / 2) ^ d)⁻¹ * (R / 2)⁻¹) ^ 2 := by
      have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      simpa only [euclideanSq, dot, sq] using h
    have hpos : 0 ≤ C₁ * ((R / 2) ^ d)⁻¹ * (R / 2)⁻¹ := by positivity
    have hR1 : R ^ (-((d : ℝ) + 1)) = (R ^ (d + 1))⁻¹ := by
      rw [Real.rpow_neg hR.le, show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    calc euclideanNorm (gradient (scaledMollifier (R / 2)) x)
        ≤ Real.sqrt (d * (C₁ * ((R / 2) ^ d)⁻¹ * (R / 2)⁻¹) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt d * (C₁ * ((R / 2) ^ d)⁻¹ * (R / 2)⁻¹) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hpos]
      _ = Real.sqrt d * C₁ * 2 ^ (d + 1) * R ^ (-((d : ℝ) + 1)) := by
        rw [hR1, div_pow, pow_succ, pow_succ]
        field_simp
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact integral_scaledMollifier hR2

/-- **Step 1, the bound of `ϕ` itself** (filled gap, AKM 19540 and 19564-19570: the print states
only `‖∇ϕ‖_{L^∞} ⩽ C R^{−(d+1)}` and `ϕ ∈ C_c^∞(B_R)`, while the Neumann estimate
`‖∇ψ‖² ⩽ C R^{2−d}` uses `|ϕ| ⩽ C R^{−d}`). For `ϕ` differentiable, vanishing outside `B_R`, with
`|∇ϕ| ≤ M`: `|ϕ(x)| ≤ 2 R M`. The derivative of `s ↦ ϕ(x + s e₁)` is `∂₁ϕ`, of size at most
`|∇ϕ| ≤ M`, and `x + 2R e₁ ∉ B_R` for `x ∈ B_R`; the mean value inequality on `[0, 2R]`. -/
theorem abs_le_two_mul_of_gradient_le (hd : 0 < d) {R M : ℝ} (hR : 0 < R) {ϕ : Vec d → ℝ}
    (hϕ : Differentiable ℝ ϕ) (hϕR : tsupport ϕ ⊆ ball (0 : Vec d) R)
    (hM : ∀ x, euclideanNorm (gradient ϕ x) ≤ M) (x : Vec d) : |ϕ x| ≤ 2 * R * M := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM x)
  have hcoord : ∀ (v : Vec d) (k : Fin d), |v k| ≤ euclideanNorm v := fun v k => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v k).trans (mollifier_norm_le_euclideanNorm v)
  have hzero : ∀ y : Vec d, ¬ euclideanNorm y < R → ϕ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (by
      have h' := hϕR h
      change euclideanNorm (y - 0) < R at h'
      rwa [sub_zero] at h')
  by_cases hx : euclideanNorm x < R
  swap
  · rw [hzero x hx, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hR.le) hM0
  obtain ⟨k⟩ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ϕ (x + s • unitVector k))
      (gradient ϕ (x + s • unitVector k) k) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x + s • unitVector k) (unitVector k : Vec d) s := by
      simpa only [one_smul] using
        ((hasDerivAt_id' s).smul_const (unitVector k : Vec d)).const_add x
    exact (hϕ (x + s • unitVector k)).hasFDerivAt.comp_hasDerivAt s h1
  have hmv : ‖ϕ (x + (2 * R) • unitVector k) - ϕ (x + (0 : ℝ) • unitVector k)‖ ≤
      M * ‖2 * R - 0‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
      (f := fun s : ℝ => ϕ (x + s • unitVector k)) (fun s _ => (hg s).hasDerivWithinAt)
      (fun s _ => by
        rw [Real.norm_eq_abs]
        exact (hcoord _ k).trans (hM _)) (mem_univ 0) (mem_univ (2 * R))
  have hy : ϕ (x + (2 * R) • unitVector k) = 0 := by
    refine hzero _ fun h => ?_
    have h1 := hcoord (x + (2 * R) • unitVector k) k
    have h2 := hcoord x k
    have hek : (x + (2 * R) • unitVector k) k = x k + 2 * R := by
      simp [unitVector]
    rw [hek] at h1
    linarith [le_abs_self (x k + 2 * R), neg_abs_le (x k)]
  rw [hy, zero_smul, add_zero, zero_sub, norm_neg, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < 2 * R)] at hmv
  calc |ϕ x| ≤ M * (2 * R) := hmv
    _ = 2 * R * M := by ring

/-- **Step 1** (filled gap, as `abs_le_two_mul_of_gradient_le`): `|∇ϕ| ≤ K R^{−(d+1)}` and
`supp ϕ ⊆ B_R` give `|ϕ| ≤ 2 K R^{−d}`. -/
theorem abs_le_of_gradient_le_rpow (hd : 0 < d) {R K : ℝ} (hR : 0 < R) {ϕ : Vec d → ℝ}
    (hϕ : Differentiable ℝ ϕ) (hϕR : tsupport ϕ ⊆ ball (0 : Vec d) R)
    (hK : ∀ x, euclideanNorm (gradient ϕ x) ≤ K * R ^ (-((d : ℝ) + 1))) (x : Vec d) :
    |ϕ x| ≤ 2 * K / R ^ d := by
  have h := abs_le_two_mul_of_gradient_le hd hR hϕ hϕR hK x
  have hR1 : R ^ (-((d : ℝ) + 1)) = (R ^ d)⁻¹ * R⁻¹ := by
    rw [Real.rpow_neg hR.le, show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_succ, mul_inv]
  have e : 2 * R * (K * R ^ (-((d : ℝ) + 1))) = 2 * K / R ^ d * (R * R⁻¹) := by
    rw [hR1, div_eq_mul_inv]
    ring
  rw [e, mul_inv_cancel₀ hR.ne', mul_one] at h
  exact h

/-! ## Step 2: the time slices of `u` -/

private theorem measurableSet_ball_826 (R : ℝ) : MeasurableSet (ball (0 : Vec d) R) := by
  rcases le_or_gt R 0 with hR | hR
  · have : ball (0 : Vec d) R = ∅ := by
      ext x
      simp only [ball, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_trans hR (Real.sqrt_nonneg _)
    rw [this]
    exact MeasurableSet.empty
  · exact (isOpenBoundedConvexDomain_ball_neumann (0 : Vec d) hR).isOpen.measurableSet

/-- **Step 2** (AKM 19570, the slices `u(t, ·)`): almost every time slice of `u ∈ H¹_par(Q_R)`
lies in `H¹(B_R)`, with weak gradient the slice of `∇u`. -/
theorem ae_h1_slice {R : ℝ} (hR : 0 < R)
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0)) :
    ∀ᵐ t ∂(volume.restrict (Ioc (-(R ^ 2)) (0 : ℝ))),
      H1 (ball (0 : Vec d) R) (fun x => u.toFun (x, t)) (fun x => u.grad (x, t)) := by
  have hB := measurableSet_ball_826 (d := d) R
  have hfin : volume (ball (0 : Vec d) R) ≠ ⊤ := volume_ball_ne_top_neumann 0 hR
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr hfin
  have h1 := ae_slice_memLp_restrict hB u.memL2
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioc (-(R ^ 2)) (0 : ℝ))), ∀ i : Fin d,
      MemLp (fun x => u.grad (x, t) i) 2 (volume.restrict (ball (0 : Vec d) R)) :=
    ae_all_iff.mpr fun i => ae_slice_memLp_restrict hB (u.gradMemL2 i)
  filter_upwards [h1, h2, u.sliceWeakGradient] with t ht1 ht2 ht3
  have hg : MemLp (fun x => u.grad (x, t)) 2 (volume.restrict (ball (0 : Vec d) R)) :=
    memLp_pi_iff.mpr ht2
  refine ⟨ht1, hg, fun i => ⟨IntegrableOn.locallyIntegrableOn (ht1.integrable one_le_two),
    IntegrableOn.locallyIntegrableOn ((ht2 i).integrable one_le_two), fun φ hφ => ?_⟩⟩
  exact ht3 i φ hφ.1 hφ.2.1 hφ.2.2

/-! ## Step 3: the Neumann step for one slice -/

/-- Young's inequality for the scalar product: `2λ |F · w| ≤ λ² |F|² + |w|²` for `λ ≥ 0`. -/
private theorem abs_dot_le_young (F w : Vec d) {l : ℝ} (hl : 0 ≤ l) :
    2 * l * |dot F w| ≤ l ^ 2 * euclideanSq F + euclideanSq w := by
  have hk : ∀ k, 2 * l * |F k * w k| ≤ l ^ 2 * (F k * F k) + w k * w k := fun k => by
    have e2 : F k * F k = |F k| ^ 2 := by rw [sq_abs, sq]
    have e3 : w k * w k = |w k| ^ 2 := by rw [sq_abs, sq]
    rw [abs_mul, e2, e3]
    nlinarith [sq_nonneg (l * |F k| - |w k|)]
  have hsum := Finset.abs_sum_le_sum_abs (fun k => F k * w k) Finset.univ
  have hsum2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum2
  calc 2 * l * |dot F w| ≤ 2 * l * ∑ k, |F k * w k| :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg zero_le_two hl)
    _ ≤ _ := hsum2

/-- The Cauchy–Schwarz step of AKM 19574-19577, `|∫ ∇ψ · ∇v|² ⩽ ‖∇ψ‖² ‖∇v‖²`, in the form
`(∫ G · w)² ≤ N ∫ |w|²` when `∫ |G|² ≤ N`. -/
theorem sq_integral_dot_le {U : Set (Vec d)} {G w : Vec d → Vec d} {N : ℝ}
    (hG : MemLp G 2 (volume.restrict U)) (hw : MemLp w 2 (volume.restrict U))
    (hN : ∫ x in U, euclideanSq (G x) ≤ N) :
    (∫ x in U, dot (G x) (w x)) ^ 2 ≤ N * ∫ x in U, euclideanSq (w x) := by
  have hGG : Integrable (fun x => euclideanSq (G x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hG hG
  have hww : Integrable (fun x => euclideanSq (w x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hw hw
  have hGw : Integrable (fun x => dot (G x) (w x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hG hw
  have hP0 : 0 ≤ ∫ x in U, euclideanSq (G x) := integral_nonneg fun x => euclideanSq_nonneg _
  have hE0 : 0 ≤ ∫ x in U, euclideanSq (w x) := integral_nonneg fun x => euclideanSq_nonneg _
  have hN0 : 0 ≤ N := hP0.trans hN
  have hbound : ∀ l : ℝ, 0 < l → 2 * l * |∫ x in U, dot (G x) (w x)| ≤
      l ^ 2 * N + ∫ x in U, euclideanSq (w x) := by
    intro l hl
    have h1 : |∫ x in U, dot (G x) (w x)| ≤ ∫ x in U, |dot (G x) (w x)| :=
      abs_integral_le_integral_abs
    have h2 : ∫ x in U, 2 * l * |dot (G x) (w x)| ≤
        ∫ x in U, (l ^ 2 * euclideanSq (G x) + euclideanSq (w x)) :=
      integral_mono (hGw.abs.const_mul _) ((hGG.const_mul _).add hww)
        fun x => abs_dot_le_young (G x) (w x) hl.le
    rw [integral_const_mul, integral_add (hGG.const_mul _) hww, integral_const_mul] at h2
    have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hl.le)
    have h3 := mul_le_mul_of_nonneg_left hN (sq_nonneg l)
    linarith
  generalize ∫ x in U, dot (G x) (w x) = X at hbound ⊢
  generalize ∫ x in U, euclideanSq (w x) = E at hbound hE0 ⊢
  rcases eq_or_ne X 0 with hX0 | hX0
  · rw [hX0, sq, mul_zero]
    exact mul_nonneg hN0 hE0
  have hXa : 0 < |X| := abs_pos.mpr hX0
  rcases eq_or_lt_of_le hN0 with hN00 | hNpos
  · exfalso
    have h := hbound ((E + 1) / (2 * |X|)) (by positivity)
    rw [← hN00, mul_zero, zero_add] at h
    have e : 2 * ((E + 1) / (2 * |X|)) * |X| = (E + 1) / (2 * |X|) * (2 * |X|) := by ring
    rw [e, div_mul_cancel₀ _ (by positivity : (2 * |X| : ℝ) ≠ 0)] at h
    linarith
  · obtain ⟨l, hl, hlN⟩ : ∃ l : ℝ, 0 < l ∧ l * N = |X| :=
      ⟨|X| / N, by positivity, div_mul_cancel₀ _ hNpos.ne'⟩
    have h := hbound l hl
    have e : l ^ 2 * N = l * |X| := by
      rw [← hlN]
      ring
    have h' : l * |X| ≤ E := by linarith
    calc X ^ 2 = N * (l * |X|) := by
          rw [← sq_abs, sq, ← hlN]
          ring
      _ ≤ N * E := mul_le_mul_of_nonneg_left h' hN0

/-- **Step 3** (AKM 19570-19579): for a Neumann solution `ψ` (gradient `G`) of
`−Δψ = |B_R|⁻¹ − ϕ` and every `v ∈ H¹(B_R)` with gradient `w`,
`(⨍_{B_R} v − ∫_{B_R} ϕ v)² = (∫ ∇ψ · ∇v)² ≤ N ‖∇v‖²_{L²(B_R)}` when `‖∇ψ‖²_{L²(B_R)} ≤ N`. -/
theorem sq_setAverage_sub_integral_le_of_neumann {R : ℝ} (hR : 0 < R) {ϕ : Vec d → ℝ}
    {G : Vec d → Vec d} {N : ℝ} (hG : MemLp G 2 (volume.restrict (ball (0 : Vec d) R)))
    (hN : ∫ x in ball (0 : Vec d) R, euclideanSq (G x) ≤ N)
    (hweak : ∀ v w, H1 (ball (0 : Vec d) R) v w →
      Integrable (fun x => ((volume.real (ball (0 : Vec d) R))⁻¹ - ϕ x) * v x)
        (volume.restrict (ball (0 : Vec d) R)) ∧
      ∫ x in ball (0 : Vec d) R, dot (G x) (w x) =
        ∫ x in ball (0 : Vec d) R, ((volume.real (ball (0 : Vec d) R))⁻¹ - ϕ x) * v x)
    {v : Vec d → ℝ} {w : Vec d → Vec d} (hv : H1 (ball (0 : Vec d) R) v w) :
    Integrable (fun x => ϕ x * v x) (volume.restrict (ball (0 : Vec d) R)) ∧
      ((⨍ x in ball (0 : Vec d) R, v x) - ∫ x in ball (0 : Vec d) R, ϕ x * v x) ^ 2 ≤
        N * ∫ x in ball (0 : Vec d) R, euclideanSq (w x) := by
  have hfin : volume (ball (0 : Vec d) R) ≠ ⊤ := volume_ball_ne_top_neumann 0 hR
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr hfin
  obtain ⟨hint, heq⟩ := hweak v w hv
  have hvi : Integrable v (volume.restrict (ball (0 : Vec d) R)) := hv.1.integrable one_le_two
  have hϕv : Integrable (fun x => ϕ x * v x) (volume.restrict (ball (0 : Vec d) R)) := by
    have h := (hvi.const_mul (volume.real (ball (0 : Vec d) R))⁻¹).sub hint
    refine h.congr (Eventually.of_forall fun x => ?_)
    show (volume.real (ball (0 : Vec d) R))⁻¹ * v x -
      ((volume.real (ball (0 : Vec d) R))⁻¹ - ϕ x) * v x = ϕ x * v x
    ring
  refine ⟨hϕv, ?_⟩
  have hX : (⨍ x in ball (0 : Vec d) R, v x) - ∫ x in ball (0 : Vec d) R, ϕ x * v x =
      ∫ x in ball (0 : Vec d) R, dot (G x) (w x) := by
    rw [heq, setAverage_eq, smul_eq_mul, ← integral_const_mul, ← integral_sub
      (hvi.const_mul _) hϕv]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  rw [hX]
  exact sq_integral_dot_le hG hv.2.1 hN

/-! ## Step 4: Fubini on `Q_R` -/

/-- **Step 4** (Fubini on `Q_R = B_R × (−R², 0]`, AKM 19581-19586): for `f` integrable on `Q_R`,
the slice integrals `t ↦ ∫_{B_R} f(x, t) dx` are integrable on `(−R², 0]` and
`∫_{Q_R} f = ∫_{−R²}^0 ∫_{B_R} f(x, t) dx dt`. -/
theorem integral_ball_prod_Ioc_eq {R : ℝ} {f : Vec d × ℝ → ℝ}
    (hf : IntegrableOn f (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0)) :
    IntegrableOn (fun t => ∫ x in ball (0 : Vec d) R, f (x, t)) (Ioc (-(R ^ 2)) 0) ∧
      ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0, f z =
        ∫ t in Ioc (-(R ^ 2)) 0, ∫ x in ball (0 : Vec d) R, f (x, t) := by
  have hμ : volume.restrict (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ)) =
      (volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Ioc (-(R ^ 2)) (0 : ℝ))) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hf' : Integrable f ((volume.restrict (ball (0 : Vec d) R)).prod
      (volume.restrict (Ioc (-(R ^ 2)) (0 : ℝ)))) := by
    rw [← hμ]
    exact hf
  refine ⟨hf'.integral_prod_right, ?_⟩
  rw [hμ]
  exact integral_prod_symm f hf'

/-! ## Step 5: the variance and (8.26) -/

/-- The time average of `|A − (A)|²` is at most that of `|A − c|²`, for every constant `c`. -/
theorem equation826_setAverage_sq_sub_le {I : Set ℝ} (hI : volume I ≠ ⊤) {f : ℝ → ℝ}
    (hf : IntegrableOn f I) (c : ℝ) (hfc : IntegrableOn (fun t => (f t - c) ^ 2) I) :
    ⨍ t in I, (f t - ⨍ s in I, f s) ^ 2 ≤ ⨍ t in I, (f t - c) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hI
  obtain ⟨V, hV⟩ : ∃ V, volume.real I = V := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, ⨍ s in I, f s = M := ⟨_, rfl⟩
  have hfc1 : IntegrableOn (fun t => f t - c) I := hf.sub (integrable_const c)
  have hfc2 : IntegrableOn (fun t => (f t - c) ^ 2 + -2 * (M - c) * (f t - c)) I :=
    hfc.add (hfc1.const_mul _)
  have e : ∀ t, (f t - M) ^ 2 = (f t - c) ^ 2 + -2 * (M - c) * (f t - c) + (M - c) ^ 2 :=
    fun t => by ring
  have hint : ∫ t in I, (f t - M) ^ 2 =
      (∫ t in I, (f t - c) ^ 2) + -2 * (M - c) * (∫ t in I, (f t - c)) + V * (M - c) ^ 2 := by
    simp_rw [e]
    rw [integral_add hfc2 (integrable_const _), integral_add hfc (hfc1.const_mul _),
      integral_const_mul, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, hV]
  have hsub : ∫ t in I, (f t - c) = (∫ t in I, f t) - V * c := by
    rw [integral_sub hf (integrable_const c), integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul, hV]
  rw [hM, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hV, hint, hsub]
  have hV0 : 0 ≤ V := by
    rw [← hV]
    exact measureReal_nonneg
  rcases eq_or_lt_of_le hV0 with h0 | hpos
  · rw [← h0]
    simp
  · have hVM : ∫ t in I, f t = V * M := by
      rw [← hM, setAverage_eq, smul_eq_mul, hV, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    rw [hVM]
    have e2 : ∀ X : ℝ, V⁻¹ * (X + -2 * (M - c) * (V * M - V * c) + V * (M - c) ^ 2) =
        V⁻¹ * X - V⁻¹ * V * (M - c) ^ 2 := fun X => by ring
    rw [e2, inv_mul_cancel₀ hpos.ne', one_mul]
    linarith [sq_nonneg (M - c)]

/-- **Step 5** (filled gap, AKM 19581-19588, "Integration in `t` … Combining this with (8.27)"):
if `|A(t) − c|² ≤ 2 N E(t) + 2 B²` for almost every `t ∈ I` and `∫_I E = S`, then the time
average of `|A − (A)_I|²` is at most `|I|⁻¹ 2 N S + 2 B²`. -/
theorem equation826_variance_le {I : Set ℝ} (hI : volume I ≠ ⊤) (hI0 : 0 < volume.real I)
    {A E : ℝ → ℝ} (hA : IntegrableOn A I) (hE : IntegrableOn E I) {c N B S : ℝ}
    (hS : ∫ t in I, E t = S)
    (h : ∀ᵐ t ∂(volume.restrict I), (A t - c) ^ 2 ≤ 2 * (N * E t) + 2 * B ^ 2) :
    ⨍ t in I, (A t - ⨍ s in I, A s) ^ 2 ≤ (volume.real I)⁻¹ * (2 * (N * S)) + 2 * B ^ 2 := by
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hI
  have hNE : IntegrableOn (fun t => 2 * (N * E t)) I := (hE.const_mul N).const_mul 2
  have hg : IntegrableOn (fun t => 2 * (N * E t) + 2 * B ^ 2) I := hNE.add (integrable_const _)
  have hAm : AEStronglyMeasurable (fun t => (A t - c) ^ 2) (volume.restrict I) :=
    (hA.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2
  have hAc : IntegrableOn (fun t => (A t - c) ^ 2) I :=
    Integrable.mono' hg hAm (h.mono fun t ht => by
      show ‖(A t - c) ^ 2‖ ≤ 2 * (N * E t) + 2 * B ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact ht)
  refine (equation826_setAverage_sq_sub_le hI hA c hAc).trans ?_
  have h1 : ∫ t in I, (A t - c) ^ 2 ≤ ∫ t in I, (2 * (N * E t) + 2 * B ^ 2) :=
    integral_mono_ae hAc hg h
  rw [integral_add hNE (integrable_const _), integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, integral_const_mul, integral_const_mul, hS] at h1
  rw [setAverage_eq, smul_eq_mul]
  calc (volume.real I)⁻¹ * ∫ t in I, (A t - c) ^ 2
      ≤ (volume.real I)⁻¹ * (2 * (N * S) + volume.real I * (2 * B ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hI0.le)
    _ = (volume.real I)⁻¹ * (2 * (N * S)) + 2 * B ^ 2 := by
        rw [mul_add, ← mul_assoc (volume.real I)⁻¹ (volume.real I), inv_mul_cancel₀ hI0.ne',
          one_mul]

/-- `(a − c)² ≤ 2 (a − b)² + 2 (b − c)²`, in the form used for one time slice. -/
private theorem sq_sub_le_two_mul_add_826 {A b c X Y : ℝ} (h1 : (A - b) ^ 2 ≤ X)
    (h2 : (b - c) ^ 2 ≤ Y) : (A - c) ^ 2 ≤ 2 * X + 2 * Y := by
  nlinarith [sq_nonneg (A - b - (b - c))]

/-- **(8.26)**, AKM 19533-19588, with `C = 2 C_N |B_1| + 2 (C₂₇ K₁)²`, where `K₁` is the
gradient constant of `ϕ = ζ_{R/2}` (Step 1), `C_N` the constant of the Neumann estimate for
`|ϕ| ≤ 2 K₁ R^{−d}` and `C₂₇` that of (8.27). For almost every `t`, with `c = ∫ ϕ u(t₀)`,
`t₀ = −R²/2`: `|(u(t))_{B_R} − c|² ≤ 2 C_N R^{2−d} ‖∇u(t)‖²_{L²(B_R)}`
`+ 2 (R C₂₇ K₁ ‖∇u‖_{L̲²(Q_R)})²` (Steps 2, 3 and (8.27)); integration in `t` (Steps 4, 5). -/
theorem equation_8_26 : equation_8_26_statement := by
  intro d Λ hd hΛ
  obtain ⟨K₁, hK₁, hbump⟩ := equation826_bump (d := d)
  obtain ⟨CN, hCN, hneu⟩ := exists_ball_neumann_solution_inv_volume_sub (d := d)
    (mul_nonneg zero_le_two hK₁)
  obtain ⟨C27, -, h27⟩ := equation_8_27 d Λ hd hΛ
  have hω0 : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_pos 0 one_pos).ne' (volume_ball_ne_top' 0 1)
  refine ⟨2 * CN * volume.real (ball (0 : Vec d) 1) + 2 * (C27 * K₁) ^ 2,
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos two_pos hCN) hω0)
      (mul_nonneg zero_le_two (sq_nonneg _)), fun a R hR u hu => ?_⟩
  -- Step 1: `ϕ = ζ_{R/2}`, and `|ϕ| ≤ 2 K₁ R^{-d}` from the gradient bound
  obtain ⟨hϕs, hϕc, hϕR, hϕK, hϕi, hϕ1⟩ := hbump R hR
  generalize (scaledMollifier (R / 2) : Vec d → ℝ) = ϕ at hϕs hϕc hϕR hϕK hϕi hϕ1
  have hϕabs : ∀ x ∈ ball (0 : Vec d) R, |ϕ x| ≤ 2 * K₁ / R ^ d := fun x _ =>
    abs_le_of_gradient_le_rpow hd hR (hϕs.differentiable (by simp)) hϕR hϕK x
  have hϕC1 : ContDiff ℝ 1 ϕ := hϕs.of_le (by simp)
  -- the Neumann problem `−Δψ = |B_R|⁻¹ − ϕ`
  obtain ⟨ψ, G, hψ, hweak, -, hGle⟩ := hneu 0 R hR ϕ hϕi.aestronglyMeasurable hϕabs hϕ1
  have hweak' : ∀ v w, H1 (ball (0 : Vec d) R) v w →
      Integrable (fun x => ((volume.real (ball (0 : Vec d) R))⁻¹ - ϕ x) * v x)
        (volume.restrict (ball (0 : Vec d) R)) ∧
      ∫ x in ball (0 : Vec d) R, dot (G x) (w x) =
        ∫ x in ball (0 : Vec d) R, ((volume.real (ball (0 : Vec d) R))⁻¹ - ϕ x) * v x :=
    fun v w hv => ⟨(hweak v w hv).2.1, (hweak v w hv).2.2⟩
  have hR2 : 0 < R ^ 2 := by positivity
  have ht₀ : -(R ^ 2) / 2 ∈ Ioo (-(R ^ 2)) (0 : ℝ) := ⟨by linarith, by linarith⟩
  have hIoo : ∀ᵐ t ∂(volume.restrict (Ioc (-(R ^ 2)) (0 : ℝ))),
      t ∈ Ioo (-(R ^ 2)) (0 : ℝ) := by
    have h : (volume : Measure ℝ).restrict (Ioo (-(R ^ 2)) (0 : ℝ)) =
        volume.restrict (Ioc (-(R ^ 2)) (0 : ℝ)) := restrict_Ioo_eq_restrict_Ioc
    rw [← h]
    exact ae_restrict_mem measurableSet_Ioo
  -- Steps 2, 3 and (8.27): the bound for almost every time slice
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioc (-(R ^ 2)) (0 : ℝ))),
      ((⨍ x in ball (0 : Vec d) R, u.toFun (x, t)) -
          ∫ x in ball (0 : Vec d) R, ϕ x * u.toFun (x, -(R ^ 2) / 2)) ^ 2 ≤
        2 * (CN * R ^ 2 / R ^ d * ∫ x in ball (0 : Vec d) R, euclideanSq (u.grad (x, t))) +
          2 * (R * (C27 * K₁ * vectorRms volume (parabolicCylinder d R) u.grad)) ^ 2 := by
    filter_upwards [ae_h1_slice hR u, hIoo] with t ht1 ht2
    obtain ⟨-, h3⟩ := sq_setAverage_sub_integral_le_of_neumann hR hψ.2.1 hGle hweak' ht1
    have h4 := h27 a R K₁ hR hK₁ ϕ hϕC1 hϕc hϕR hϕK u hu t ht2 (-(R ^ 2) / 2) ht₀
    have h5 := mul_le_mul_of_nonneg_left h4 hR.le
    rw [← mul_assoc R (1 / R), mul_one_div_cancel hR.ne', one_mul] at h5
    refine sq_sub_le_two_mul_add_826 h3 ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h5 2
  -- Step 4: Fubini on `Q_R`
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ))) :=
    isFiniteMeasure_restrict.mpr (volume_ball_prod_Ioc_lt_top R _ _).ne
  have hu1 : IntegrableOn u.toFun (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) :=
    u.memL2.integrable (by norm_num)
  have hG2 : MemLp (fun z => euclideanNorm (u.grad z)) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0)) :=
    PDE.MeyersRH.memLp_vecEuclideanNorm_of_coord u.gradMemL2
  have hE2 : IntegrableOn (fun z => euclideanSq (u.grad z))
      (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) :=
    hG2.integrable_sq.congr (Eventually.of_forall fun z => Real.sq_sqrt (euclideanSq_nonneg _))
  obtain ⟨hAint0, hAeq⟩ := integral_ball_prod_Ioc_eq hu1
  obtain ⟨hEint, hEeq⟩ := integral_ball_prod_Ioc_eq hE2
  have hAint : IntegrableOn (fun t => ⨍ x in ball (0 : Vec d) R, u.toFun (x, t))
      (Ioc (-(R ^ 2)) 0) :=
    (hAint0.const_mul (volume.real (ball (0 : Vec d) R))⁻¹).congr
      (Eventually.of_forall fun t => by simp only [setAverage_eq, smul_eq_mul])
  -- the volumes
  have hVB0 : 0 < volume.real (ball (0 : Vec d) R) :=
    ENNReal.toReal_pos (volume_ball_pos 0 hR).ne' (volume_ball_ne_top' 0 R)
  have hT0 : 0 < volume.real (Ioc (-(R ^ 2)) (0 : ℝ)) := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hVQ : volume.real (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ)) =
      volume.real (ball (0 : Vec d) R) * volume.real (Ioc (-(R ^ 2)) (0 : ℝ)) := by
    show (volume (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ))).toReal =
      (volume (ball (0 : Vec d) R)).toReal * (volume (Ioc (-(R ^ 2)) (0 : ℝ))).toReal
    rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
  have hVQ0 : 0 < volume.real (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ)) := by
    rw [hVQ]
    exact mul_pos hVB0 hT0
  have hb : volume (ball (0 : Vec d) R) =
      ENNReal.ofReal (R ^ d) * volume (ball (0 : Vec d) 1) := by
    simpa using volume_ball_zero_mul (d := d) hR 1
  have hVB : volume.real (ball (0 : Vec d) R) = R ^ d * volume.real (ball (0 : Vec d) 1) := by
    rw [measureReal_def, measureReal_def, hb, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hPC : parabolicCylinder d R = ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ) := rfl
  -- `(u)_{Q_R}` is the time average of the spatial averages
  have hmean : ⨍ z in parabolicCylinder d R, u.toFun z =
      ⨍ t in Ioc (-(R ^ 2)) (0 : ℝ), ⨍ x in ball (0 : Vec d) R, u.toFun (x, t) := by
    simp only [setAverage_eq, smul_eq_mul]
    rw [integral_const_mul, hPC, hAeq, hVQ, mul_inv]
    ring
  -- `‖∇u‖²_{L̲²(Q_R)}` and `∫ ‖∇u(t)‖² dt`
  have hW : vectorRms volume (parabolicCylinder d R) u.grad ^ 2 =
      (volume.real (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ)))⁻¹ *
        ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0, euclideanSq (u.grad z) := by
    unfold vectorRms
    rw [hPC, setAverage_eq, smul_eq_mul, Real.sq_sqrt]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun z => euclideanSq_nonneg _)
  have hS : ∫ t in Ioc (-(R ^ 2)) (0 : ℝ),
      ∫ x in ball (0 : Vec d) R, euclideanSq (u.grad (x, t)) =
        volume.real (ball (0 : Vec d) R) * volume.real (Ioc (-(R ^ 2)) (0 : ℝ)) *
          vectorRms volume (parabolicCylinder d R) u.grad ^ 2 := by
    rw [← hEeq, hW, ← hVQ, ← mul_assoc, mul_inv_cancel₀ hVQ0.ne', one_mul]
  -- Step 5: integration in `t`
  rw [hmean]
  refine (equation826_variance_le measure_Ioc_lt_top.ne hT0 hAint hEint hS hpt).trans
    (le_of_eq ?_)
  rw [hVB]
  have hT' := hT0.ne'
  have hRd : R ^ d ≠ 0 := (pow_pos hR d).ne'
  generalize volume.real (Ioc (-(R ^ 2)) (0 : ℝ)) = T at hT' ⊢
  generalize vectorRms volume (parabolicCylinder d R) u.grad = W
  generalize volume.real (ball (0 : Vec d) 1) = ω
  calc T⁻¹ * (2 * (CN * R ^ 2 / R ^ d * (R ^ d * ω * T * W ^ 2))) +
        2 * (R * (C27 * K₁ * W)) ^ 2
      = 2 * CN * ω * R ^ 2 * W ^ 2 * (T⁻¹ * T) * (R ^ d / R ^ d) +
          2 * (C27 * K₁) ^ 2 * R ^ 2 * W ^ 2 := by ring
    _ = (2 * CN * ω + 2 * (C27 * K₁) ^ 2) * R ^ 2 * W ^ 2 := by
        rw [inv_mul_cancel₀ hT', div_self hRd]
        ring

end QSH
