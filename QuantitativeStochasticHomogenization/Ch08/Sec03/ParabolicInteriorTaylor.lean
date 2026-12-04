import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import PDEFoundation.Monotonicity.Core.TaylorPoly

/-!
# Interior affine Taylor approximation on parabolic cylinders

A spatial affine tangent at an interior time approximates a smooth scalar function quadratically
in the radius when its second spatial derivative and first time derivative are bounded.
-/

open Set

noncomputable section

namespace QSH

/-- A bound on the spatial Hessian and time derivative yields a quadratic approximation by the
spatial affine tangent at the middle time of a backward cylinder. -/
theorem abs_sub_spatial_taylor_le_on_parabolicCylinder_interior {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (hxx : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0),
      ‖iteratedFDeriv ℝ 2 (fun x => u (x, z.2)) z.1‖ ≤ M)
    (ht : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), |PDE.parTimeDeriv u z| ≤ M) :
    ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0),
      |u z - (u (0, -(r ^ 2) / 2) + fderiv ℝ (fun x => u (x, -(r ^ 2) / 2)) 0 z.1)| ≤
        (3 / 2 : ℝ) * M * r ^ 2 := by
  intro z hz
  obtain ⟨x, t⟩ := z
  have hx : x ∈ ball (0 : Vec d) r := hz.1
  have htime : t ∈ Ioo (-(r ^ 2)) 0 := hz.2
  have hq : ∀ y ∈ ball (0 : Vec d) r, (y, -(r ^ 2) / 2) ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0) := by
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
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec d => u (y, -(r ^ 2) / 2)) (ball 0 r) := by
    intro y hy
    exact ((hu (y, -(r ^ 2) / 2) (hq y hy)).comp y (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  obtain ⟨ξ, hξ, hTaylor⟩ := PDE.taylor_line hopen hstar hfs hx 1
  have hξball : ξ • x ∈ ball (0 : Vec d) r := hstar x hx ξ (Ioo_subset_Icc_self hξ)
  have hnorm : ‖x‖ ≤ r := by
    have h := PDE.norm_le_vecEuclideanNorm x
    have he : PDE.vecEuclideanNorm x = euclideanNorm x := rfl
    rw [he] at h
    have hxnorm : euclideanNorm x < r := by simpa [ball] using hx
    exact h.trans hxnorm.le
  have hmult := (iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, -(r ^ 2) / 2)) (ξ • x)).le_opNorm
    (fun _ => x)
  have hrem : |iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, -(r ^ 2) / 2)) (ξ • x) (fun _ => x)| ≤
      M * r ^ 2 := by
    have hb := hxx (ξ • x, -(r ^ 2) / 2) (hq _ hξball)
    have hprod : (∏ _ : Fin 2, ‖x‖) = ‖x‖ ^ 2 := by simp
    rw [hprod, Real.norm_eq_abs] at hmult
    exact hmult.trans (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (sq_nonneg _) hM)
  have hspace : |u (x, -(r ^ 2) / 2) - (u (0, -(r ^ 2) / 2) + fderiv ℝ (fun y => u (y, -(r ^ 2) / 2)) 0 x)| ≤
      M * r ^ 2 / 2 := by
    have hT : u (x, -(r ^ 2) / 2) = u (0, -(r ^ 2) / 2) + fderiv ℝ (fun y => u (y, -(r ^ 2) / 2)) 0 x +
        iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, -(r ^ 2) / 2)) (ξ • x) (fun _ => x) / 2 := by
      simpa [Finset.sum_range_succ, iteratedFDeriv_zero_apply] using hTaylor
    rw [hT]
    have : (u (0, -(r ^ 2) / 2) + fderiv ℝ (fun y => u (y, -(r ^ 2) / 2)) 0 x +
        iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, -(r ^ 2) / 2)) (ξ • x) (fun _ => x) / 2) -
        (u (0, -(r ^ 2) / 2) + fderiv ℝ (fun y => u (y, -(r ^ 2) / 2)) 0 x) =
        iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, -(r ^ 2) / 2)) (ξ • x) (fun _ => x) / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hrem (by norm_num)
  have ha : -(r ^ 2) / 2 ∈ Ioo (-(r ^ 2)) 0 := by
    constructor <;> nlinarith [sq_pos_of_pos hr]
  have hqt : ∀ s ∈ uIcc t (-(r ^ 2) / 2),
      (x, s) ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0 := by
    intro s hs
    exact ⟨hx, (ordConnected_Ioo.uIcc_subset htime ha) hs⟩
  have htime' : |u (x, t) - u (x, -(r ^ 2) / 2)| ≤ M * r ^ 2 := by
    have hmvt : ‖u (x, -(r ^ 2) / 2) - u (x, t)‖ ≤
        M * ‖-(r ^ 2) / 2 - t‖ := by
      apply (convex_uIcc t (-(r ^ 2) / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => u (x, s)) (f' := fun s => PDE.parTimeDeriv u (x, s))
        (x := t) (y := -(r ^ 2) / 2) (C := M)
      · intro s hs
        have hd : HasFDerivAt u (fderiv ℝ u (x, s)) (x, s) :=
          (((hu (x, s) (hqt s hs)).of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        have hpath : HasDerivAt (fun a : ℝ => ((x, a) : Vec d × ℝ)) ((0 : Vec d), 1) s :=
          (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
        exact (hd.comp_hasDerivAt s hpath).hasDerivWithinAt
      · intro s hs
        simpa only [Real.norm_eq_abs] using ht (x, s) (hqt s hs)
      · exact left_mem_uIcc
      · exact right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rw [abs_sub_comm]
    have htm : |-(r ^ 2) / 2 - t| ≤ r ^ 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [htime.1, htime.2, sq_nonneg r]
    exact hmvt.trans (mul_le_mul_of_nonneg_left htm hM)
  calc |u (x, t) - (u (0, -(r ^ 2) / 2) + fderiv ℝ (fun y => u (y, -(r ^ 2) / 2)) 0 x)|
      ≤ |u (x, t) - u (x, -(r ^ 2) / 2)| +
          |u (x, -(r ^ 2) / 2) - (u (0, -(r ^ 2) / 2) + fderiv ℝ (fun y => u (y, -(r ^ 2) / 2)) 0 x)| := abs_sub_le _ _ _
    _ ≤ M * r ^ 2 + M * r ^ 2 / 2 := add_le_add htime' hspace
    _ = (3 / 2 : ℝ) * M * r ^ 2 := by ring

end QSH
