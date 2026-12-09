import QuantitativeStochasticHomogenization.Ch03.Sec02.TaylorHarmonic
import QuantitativeStochasticHomogenization.Ch08.Sec03.ParabolicAffineTaylor
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCutoffNeighborhood
import PDEFoundation.Analysis.IteratedCoordDeriv
import EllipticRegularity.Parabolic.ParabolicDef

/-!
# Lemma 8.11, task T5: the parabolic Taylor polynomial

Armstrong–Kuusi–Mourrat, Section 8.3, (8.33) for every `k` (Exercise 8.10, AKM 19722-19735), the
step at unit scale and for the identity coefficient: a smooth caloric function `v` near `Q_{1/2}`
is approximated on `Q_s`, `s ≤ 1/2`, by a caloric polynomial of parabolic degree at most `k`, up to
`C M s^{k+1}`, where `M` bounds the derivatives of `v` of order at most `k + 1`.

The polynomial is the parabolic Taylor polynomial
`P(x, t) = ∑_{2m ≤ k} (tᵐ/m!) π_{k-2m} g_m(x)`, where `g_m = ∂ₜᵐ v(·, 0)` and `π_j` is the spatial
Taylor polynomial of degree `j` at `0` (`PDE.taylorPoly`).

* **Spatial part.** The iterated derivatives of a smooth function are symmetric
  (`isSymm_iteratedFDeriv_of_contDiffOn`, from the symmetry of the iterated coordinate derivatives
  `PDE.iteratedCoordDeriv_comp_perm`), and `Δ π_{j+2} g = π_j Δg`
  (`laplacian_eval_taylorPoly_add_two`, the computation of `TaylorHarmonic` without the harmonic
  hypothesis).
-/

open Set Filter Topology

noncomputable section

namespace QSH

namespace CaloricTaylor

open TaylorHarmonic

variable {d : ℕ}

/-! ## The spatial part -/

/-- **The iterated derivatives of a smooth function are symmetric** (on an open set), from the
symmetry of the iterated coordinate derivatives. -/
theorem isSymm_iteratedFDeriv_of_contDiffOn {U : Set (Vec d)} (hU : IsOpen U) {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : Vec d} (hx : x ∈ U) (n : ℕ) :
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

theorem secondDeriv_eq_fderiv_fderiv_of_contDiffAt {g : Vec d → ℝ} {y : Vec d}
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g y) (i : Fin d) :
    PDE.euclideanCoordSecondDeriv i i g y =
      fderiv ℝ (fderiv ℝ g) y (PDE.basisVec i) (PDE.basisVec i) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  show fderiv ℝ (fun z => fderiv ℝ g z (PDE.basisVec i)) y (PDE.basisVec i) = _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- `∑ᵢ Dᵐ⁺² g(0) (x, …, x, eᵢ, eᵢ) = Dᵐ (Δg)(0) (x, …, x)` for `g` smooth near `0`. -/
theorem sum_iteratedFDeriv_snoc_snoc_eq {U : Set (Vec d)} (hU : IsOpen U) {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (h0 : (0 : Vec d) ∈ U) (m : ℕ) (x : Vec d) :
    ∑ i : Fin d, iteratedFDeriv ℝ (m + 2) g 0
      (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (PDE.basisVec i)) (PDE.basisVec i)) =
      iteratedFDeriv ℝ m (PDE.euclideanCoordLaplacian g) 0 (fun _ => x) := by
  obtain ⟨L, hL⟩ : ∃ L : (Vec d →L[ℝ] Vec d →L[ℝ] ℝ) →L[ℝ] ℝ,
      L = ∑ i : Fin d, (ContinuousLinearMap.apply ℝ ℝ (PDE.basisVec i)).comp
        (ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] ℝ) (PDE.basisVec i)) := ⟨_, rfl⟩
  have hLapp : ∀ T : Vec d →L[ℝ] Vec d →L[ℝ] ℝ,
      L T = ∑ i : Fin d, T (PDE.basisVec i) (PDE.basisVec i) := fun T => by
    rw [hL]; simp
  have hg0 : ContDiffAt ℝ (⊤ : ℕ∞) g 0 := hg.contDiffAt (hU.mem_nhds h0)
  have hf2 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ g)) 0 :=
    (hg0.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hstep : ∀ i : Fin d, iteratedFDeriv ℝ (m + 2) g 0
      (Fin.snoc (Fin.snoc (fun _ : Fin m => x) (PDE.basisVec i)) (PDE.basisVec i)) =
      iteratedFDeriv ℝ m (fderiv ℝ (fderiv ℝ g)) 0 (fun _ => x) (PDE.basisVec i)
        (PDE.basisVec i) := fun i => by
    rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last,
      iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have hcomp : iteratedFDeriv ℝ m (⇑L ∘ fderiv ℝ (fderiv ℝ g)) 0 =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ (fderiv ℝ g)) 0) :=
    L.iteratedFDeriv_comp_left hf2 (i := m) (by exact_mod_cast le_top)
  have hLf : (⇑L ∘ fderiv ℝ (fderiv ℝ g)) =ᶠ[𝓝 (0 : Vec d)] PDE.euclideanCoordLaplacian g := by
    filter_upwards [hU.mem_nhds h0] with y hy
    rw [Function.comp_apply, hLapp, PDE.euclideanCoordLaplacian]
    exact Finset.sum_congr rfl fun i _ =>
      (secondDeriv_eq_fderiv_fderiv_of_contDiffAt (hg.contDiffAt (hU.mem_nhds hy)) i).symm
  rw [(hLf.iteratedFDeriv ℝ m).eq_of_nhds] at hcomp
  have h := congrArg (fun T => T (fun _ : Fin m => x)) hcomp
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    hLapp] at h
  rw [Finset.sum_congr rfl fun i _ => hstep i, h]

theorem laplacian_diag_zero (B : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Vec d) ℝ)
    (x : Vec d) : PDE.euclideanCoordLaplacian (fun y : Vec d => B fun _ => y) x = 0 := by
  have e : (fun y : Vec d => B fun _ => y) = fun _ => B fun _ => 0 := by
    funext y; congr 1; exact Subsingleton.elim _ _
  rw [e, laplacian_const]

theorem laplacian_diag_one (B : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Vec d) ℝ)
    (hB : IsSymm B) (x : Vec d) :
    PDE.euclideanCoordLaplacian (fun y : Vec d => B fun _ => y) x = 0 := by
  have e : ∀ i : Fin d, PDE.euclideanCoordDeriv i (fun y : Vec d => B fun _ => y) =
      fun _ => B (Fin.snoc (fun _ : Fin 0 => (0 : Vec d)) (PDE.basisVec i)) := fun i => by
    funext y
    rw [PDE.euclideanCoordDeriv, fderiv_diag_apply _ hB]
    have hs : (fun _ : Fin 0 => y) = fun _ => (0 : Vec d) := Subsingleton.elim _ _
    rw [hs]
    simp only [CharP.cast_eq_zero, zero_add, one_mul]
  rw [PDE.euclideanCoordLaplacian]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [PDE.euclideanCoordSecondDeriv, e i]
  simp

/-- The Laplacian of the diagonal of `Dⁱ⁺² g(0)` is `(i + 2)(i + 1)` times the diagonal of
`Dⁱ (Δg)(0)`. -/
theorem laplacian_diag_iteratedFDeriv_add_two {U : Set (Vec d)} (hU : IsOpen U) {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (h0 : (0 : Vec d) ∈ U) (i : ℕ) (x : Vec d) :
    PDE.euclideanCoordLaplacian (fun y : Vec d => iteratedFDeriv ℝ (i + 2) g 0 fun _ => y) x =
      ((i : ℝ) + 2) * (((i : ℝ) + 1) *
        iteratedFDeriv ℝ i (PDE.euclideanCoordLaplacian g) 0 fun _ => x) := by
  rw [PDE.euclideanCoordLaplacian, Finset.sum_congr rfl fun a _ =>
      secondDeriv_diag _ (isSymm_iteratedFDeriv_of_contDiffOn hU hg h0 (i + 2)) x a,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_iteratedFDeriv_snoc_snoc_eq hU hg h0 i x]

/-- **`Δ π_{j+2} g = π_j Δg`**: the Laplacian of the Taylor polynomial of degree `j + 2` of a function
smooth near `0` is the Taylor polynomial of degree `j` of its Laplacian. -/
theorem laplacian_eval_taylorPoly_add_two {U : Set (Vec d)} (hU : IsOpen U) {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (h0 : (0 : Vec d) ∈ U) (j : ℕ) (x : Vec d) :
    PDE.euclideanCoordLaplacian (fun y => MvPolynomial.eval y (PDE.taylorPoly g (j + 2))) x =
      MvPolynomial.eval x (PDE.taylorPoly (PDE.euclideanCoordLaplacian g) j) := by
  have e : (fun y => MvPolynomial.eval y (PDE.taylorPoly g (j + 2))) =
      fun y => ∑ n ∈ Finset.range (j + 2 + 1),
        ((n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n g 0 (fun _ => y)) := by
    funext y; exact PDE.eval_taylorPoly g (j + 2) y
  rw [e, laplacian_sum_const_mul _ _ (fun n => contDiff_diag (iteratedFDeriv ℝ n g 0)) x,
    PDE.eval_taylorPoly, Finset.sum_range_succ', Finset.sum_range_succ',
    laplacian_diag_zero, laplacian_diag_one _ (isSymm_iteratedFDeriv_of_contDiffOn hU hg h0 1),
    mul_zero, mul_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [laplacian_diag_iteratedFDeriv_add_two hU hg h0 i x, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hi : (i.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end CaloricTaylor

end QSH
