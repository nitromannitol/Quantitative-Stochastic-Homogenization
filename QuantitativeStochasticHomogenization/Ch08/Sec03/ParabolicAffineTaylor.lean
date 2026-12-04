import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import PDEFoundation.Monotonicity.Core.TaylorPoly

/-!
# Affine Taylor approximation on parabolic cylinders

A spatial affine tangent at the top of a backward cylinder approximates a smooth scalar function
quadratically in the radius when its second spatial derivative and first time derivative are bounded.
-/

open Set

noncomputable section

namespace QSH

/-- A bound on the spatial Hessian and time derivative yields a quadratic approximation by the
spatial affine tangent at the top of a backward cylinder. -/
theorem abs_sub_spatial_taylor_le_on_parabolicCylinder {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ parabolicCylinder d r, ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (hxx : ∀ z ∈ parabolicCylinder d r,
      ‖iteratedFDeriv ℝ 2 (fun x => u (x, z.2)) z.1‖ ≤ M)
    (ht : ∀ z ∈ parabolicCylinder d r, |PDE.parTimeDeriv u z| ≤ M) :
    ∀ z ∈ parabolicCylinder d r,
      |u z - (u (0, 0) + fderiv ℝ (fun x => u (x, 0)) 0 z.1)| ≤
        (3 / 2 : ℝ) * M * r ^ 2 := by
  intro z hz
  obtain ⟨x, t⟩ := z
  have hx : x ∈ ball (0 : Vec d) r := hz.1
  have htime : t ∈ Ioc (-(r ^ 2)) 0 := hz.2
  have hq : ∀ y ∈ ball (0 : Vec d) r, (y, (0 : ℝ)) ∈ parabolicCylinder d r := by
    intro y hy
    exact ⟨hy, by constructor <;> nlinarith [sq_pos_of_pos hr]⟩
  have hopen : IsOpen (ball (0 : Vec d) r) := by
    unfold ball euclideanNorm euclideanSq dot
    exact isOpen_lt (by fun_prop) continuous_const
  have hstar : ∀ y ∈ ball (0 : Vec d) r, ∀ s ∈ Icc (0 : ℝ) 1,
      s • y ∈ ball (0 : Vec d) r := by
    intro y hy s hs
    change euclideanNorm (s • y - 0) < r
    rw [sub_zero, euclideanNorm_smul_abs, abs_of_nonneg hs.1]
    have hy' : euclideanNorm y < r := by simpa [ball] using hy
    have hn : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
    have hsbound := mul_le_mul_of_nonneg_right hs.2 hn
    nlinarith
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec d => u (y, 0)) (ball 0 r) := by
    intro y hy
    exact ((hu (y, 0) (hq y hy)).comp y (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  obtain ⟨ξ, hξ, hTaylor⟩ := PDE.taylor_line hopen hstar hfs hx 1
  have hξball : ξ • x ∈ ball (0 : Vec d) r := hstar x hx ξ (Ioo_subset_Icc_self hξ)
  have hnorm : ‖x‖ ≤ r := by
    have h := PDE.norm_le_vecEuclideanNorm x
    have he : PDE.vecEuclideanNorm x = euclideanNorm x := rfl
    rw [he] at h
    have hxnorm : euclideanNorm x < r := by simpa [ball] using hx
    exact h.trans hxnorm.le
  have hmult := (iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, 0)) (ξ • x)).le_opNorm
    (fun _ => x)
  have hrem : |iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, 0)) (ξ • x) (fun _ => x)| ≤
      M * r ^ 2 := by
    have hb := hxx (ξ • x, 0) (hq _ hξball)
    have hprod : (∏ _ : Fin 2, ‖x‖) = ‖x‖ ^ 2 := by simp
    rw [hprod, Real.norm_eq_abs] at hmult
    exact hmult.trans (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (sq_nonneg _) hM)
  have hspace : |u (x, 0) - (u (0, 0) + fderiv ℝ (fun y => u (y, 0)) 0 x)| ≤
      M * r ^ 2 / 2 := by
    have hT : u (x, 0) = u (0, 0) + fderiv ℝ (fun y => u (y, 0)) 0 x +
        iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, 0)) (ξ • x) (fun _ => x) / 2 := by
      simpa [Finset.sum_range_succ, iteratedFDeriv_zero_apply] using hTaylor
    rw [hT]
    have : (u (0, 0) + fderiv ℝ (fun y => u (y, 0)) 0 x +
        iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, 0)) (ξ • x) (fun _ => x) / 2) -
        (u (0, 0) + fderiv ℝ (fun y => u (y, 0)) 0 x) =
        iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, 0)) (ξ • x) (fun _ => x) / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hrem (by norm_num)
  have hqt : ∀ s ∈ Icc t 0, (x, s) ∈ parabolicCylinder d r := by
    intro s hs
    exact ⟨hx, by constructor <;> linarith [htime.1, hs.1, hs.2]⟩
  have htime' : |u (x, t) - u (x, 0)| ≤ M * r ^ 2 := by
    have hmvt : ‖u (x, 0) - u (x, t)‖ ≤ M * ‖(0 : ℝ) - t‖ := by
      apply (convex_Icc t 0).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => u (x, s)) (f' := fun s => PDE.parTimeDeriv u (x, s))
        (x := t) (y := 0) (C := M)
      · intro s hs
        have hd : HasFDerivAt u (fderiv ℝ u (x, s)) (x, s) :=
          (((hu (x, s) (hqt s hs)).of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        have hpath : HasDerivAt (fun a : ℝ => ((x, a) : Vec d × ℝ)) ((0 : Vec d), 1) s :=
          (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
        exact (hd.comp_hasDerivAt s hpath).hasDerivWithinAt
      · intro s hs
        simpa only [Real.norm_eq_abs] using ht (x, s) (hqt s hs)
      · exact ⟨le_rfl, htime.2⟩
      · exact ⟨htime.2, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_nonpos htime.2] at hmvt
    rw [abs_sub_comm]
    have htm : -t ≤ r ^ 2 := by linarith [htime.1]
    exact hmvt.trans (mul_le_mul_of_nonneg_left htm hM)
  calc |u (x, t) - (u (0, 0) + fderiv ℝ (fun y => u (y, 0)) 0 x)|
      ≤ |u (x, t) - u (x, 0)| +
          |u (x, 0) - (u (0, 0) + fderiv ℝ (fun y => u (y, 0)) 0 x)| := abs_sub_le _ _ _
    _ ≤ M * r ^ 2 + M * r ^ 2 / 2 := add_le_add htime' hspace
    _ = (3 / 2 : ℝ) * M * r ^ 2 := by ring

end QSH
