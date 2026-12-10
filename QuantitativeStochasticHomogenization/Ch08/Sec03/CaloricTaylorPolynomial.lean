import QuantitativeStochasticHomogenization.Ch03.Sec02.TaylorHarmonic
import QuantitativeStochasticHomogenization.Ch08.Sec03.ParabolicAffineTaylor
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCutoffNeighborhood
import PDEFoundation.Analysis.IteratedCoordDeriv
import EllipticRegularity.Parabolic.ParabolicDef
import PDEFoundation.Monotonicity.Core.Homogeneous

/-!
# Lemma 8.11, task T5: the parabolic Taylor polynomial

Armstrong–Kuusi–Mourrat, Section 8.3, (8.33) for every `k` (Exercise 8.10, AKM 19722-19735), the
step at unit scale and for the identity coefficient: a smooth caloric function `v` near `Q_{1/2}`
is approximated on `Q_s`, `s ≤ 1/2`, by a caloric polynomial of parabolic degree at most `k`, up to
`(k + 2) M s^{k+1}`, where `M` bounds the parabolic derivatives `D_x^j ∂ₜ^m v`, `2m + j ≤ k + 2`
(`exists_caloricTaylorPolynomial`).

The polynomial is the parabolic Taylor polynomial
`P(x, t) = ∑_{2m ≤ k} (tᵐ/m!) π_{k-2m} g_m(x)`, where `g_m = ∂ₜᵐ v(·, 0)` and `π_j` is the spatial
Taylor polynomial of degree `j` at `0` (`PDE.taylorPoly`).

* **Spatial part.** The iterated derivatives of a smooth function are symmetric
  (`isSymm_iteratedFDeriv_of_contDiffOn`, from the symmetry of the iterated coordinate derivatives
  `PDE.iteratedCoordDeriv_comp_perm`), and `Δ π_{j+2} g = π_j Δg`
  (`laplacian_eval_taylorPoly_add_two`, the computation of `TaylorHarmonic` without the harmonic
  hypothesis).
* **Time derivatives.** `∂ₜ` commutes with the spatial Laplacian on an open set where the function
  is smooth (`parTimeDeriv_spaceLaplacian`, `spaceLaplacian_timeDerivIter`).
* **The polynomial.** `parabolicTaylorPoly v k` is `P`, with the variable `none` as time; its
  parabolic degree is at most `k` (`parabolicTaylorPoly_degree_le`).
* **The remainder.** Taylor's formula in time to order `⌊k/2⌋` with the Lagrange remainder, then in
  space to order `k - 2m` for each `g_m` (`abs_sub_parabolicTaylorPoly_le`).
* **Caloricity, by the blow-up of the hint of Exercise 8.10** (AKM 19733-19735: "Take p to be the
  kth (parabolic) order Taylor polynomial to w at (0, 0) and use a blow-up argument to show that p
  is a-caloric"). The derivatives of `P = P_k(v)` are the parabolic Taylor polynomials of the
  derivatives, `∂ₜP_k(v) = P_{k-2}(∂ₜv)` and `ΔP_k(v) = P_{k-2}(Δv)` (filled gap), so the remainder
  applied to `∂ₜv` and `Δv` and the equation `∂ₜv = Δv` give `|(∂ₜ - Δ)P| ≤ C s^{k-1}` on `Q_s`.
  `(∂ₜ - Δ)P` is a polynomial of parabolic degree at most `k - 2`; rescaled by
  `(x, t) ↦ (λx, λ²t)`, its homogeneous parts are `O(λ^{k-1})`, so they vanish as `λ → 0`
  (`polynomial_eq_zero_of_abs_eval_le`, `parabolicForm_eq_zero_of_nonpos`), and `P` is caloric
  (`parabolicTaylorPoly_caloric`). For `k ≤ 1`, `P` is affine in space and constant in time.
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

/-- **`Δ π_{j+2} g = π_j Δg`**: the Laplacian of the Taylor polynomial of degree `j + 2` of a
function smooth near `0` is the Taylor polynomial of degree `j` of its Laplacian. -/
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

theorem taylorPoly_congr {f g : Vec d → ℝ} (h : f =ᶠ[𝓝 0] g) (k : ℕ) :
    PDE.taylorPoly f k = PDE.taylorPoly g k := by
  unfold PDE.taylorPoly
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

/-! ## Time derivatives and the spatial Laplacian of space-time functions -/

/-- The spatial Laplacian `∑ᵢ ∂ᵢᵢ F(·, t)` of a space-time function. -/
def spaceLaplacian (F : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  ∑ i : Fin d, PDE.euclideanCoordSecondDeriv i i (fun y => F (y, z.2)) z.1

/-- The `m`-th time derivative `∂ₜᵐ F`. -/
def timeDerivIter (m : ℕ) (F : Vec d × ℝ → ℝ) : Vec d × ℝ → ℝ :=
  PDE.parTimeDeriv^[m] F

/-- The spatial basis vector `(eᵢ, 0)`. -/
abbrev spaceBasis (i : Fin d) : Vec d × ℝ := (PDE.basisVec i, 0)

variable {N : Set (Vec d × ℝ)}

theorem contDiffOn_parTimeDeriv (hN : IsOpen N) {F : Vec d × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) : ContDiffOn ℝ (⊤ : ℕ∞) (PDE.parTimeDeriv F) N := by
  have h := ((contDiffOn_infty_iff_fderiv_of_isOpen hN).mp hF).2
  show ContDiffOn ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ F z (0, 1)) N
  exact h.clm_apply contDiffOn_const

theorem contDiffOn_timeDerivIter (hN : IsOpen N) (m : ℕ) :
    ∀ {F : Vec d × ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F N →
      ContDiffOn ℝ (⊤ : ℕ∞) (timeDerivIter m F) N := by
  induction m with
  | zero => exact fun hF => hF
  | succ m ih => exact fun hF => ih (contDiffOn_parTimeDeriv hN hF)

theorem parTimeDeriv_eqOn (hN : IsOpen N) {F G : Vec d × ℝ → ℝ} (h : EqOn F G N) :
    EqOn (PDE.parTimeDeriv F) (PDE.parTimeDeriv G) N := by
  intro z hz
  have hl : F =ᶠ[𝓝 z] G := Filter.eventuallyEq_of_mem (hN.mem_nhds hz) h
  simp only [PDE.parTimeDeriv, hl.fderiv_eq]

theorem timeDerivIter_eqOn (hN : IsOpen N) (m : ℕ) :
    ∀ {F G : Vec d × ℝ → ℝ}, EqOn F G N → EqOn (timeDerivIter m F) (timeDerivIter m G) N := by
  induction m with
  | zero => exact fun h => h
  | succ m ih => exact fun h => ih (parTimeDeriv_eqOn hN h)

/-- The derivative of a slice `x ↦ F(x, t)`. -/
theorem fderiv_slice {F : Vec d × ℝ → ℝ} {y : Vec d} {t : ℝ} (hF : DifferentiableAt ℝ F (y, t)) :
    fderiv ℝ (fun x => F (x, t)) y =
      (fderiv ℝ F (y, t)).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ) := by
  have hj : HasFDerivAt (fun x : Vec d => (x, t)) (ContinuousLinearMap.inl ℝ (Vec d) ℝ) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  exact (hF.hasFDerivAt.comp y hj).fderiv

/-- `w ↦ H w a` has derivative `c ↦ H' c a`. -/
theorem fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → E →L[ℝ] ℝ} {z : E} (hH : DifferentiableAt ℝ H z) (a c : E) :
    fderiv ℝ (fun w => H w a) z c = fderiv ℝ H z c a := by
  rw [fderiv_clm_apply hH (differentiableAt_const a)]
  simp

/-- `w ↦ G w a b` has derivative `c ↦ G' c a b`. -/
theorem fderiv_apply_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E} (hG : DifferentiableAt ℝ G z) (a b c : E) :
    fderiv ℝ (fun w => G w a b) z c = fderiv ℝ G z c a b := by
  have h1 : DifferentiableAt ℝ (fun w => G w a) z := hG.clm_apply (differentiableAt_const a)
  rw [fderiv_clm_apply h1 (differentiableAt_const b)]
  have h2 : fderiv ℝ (fun w => G w a) z c = fderiv ℝ G z c a := by
    rw [fderiv_clm_apply hG (differentiableAt_const a)]
    simp
  simp [h2]

/-- The second spatial derivatives of a slice are second derivatives in the space-time sense. -/
theorem euclideanCoordSecondDeriv_slice (hN : IsOpen N) {F : Vec d × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) {z : Vec d × ℝ} (hz : z ∈ N) (i : Fin d) :
    PDE.euclideanCoordSecondDeriv i i (fun y => F (y, z.2)) z.1 =
      fderiv ℝ (fderiv ℝ F) z (spaceBasis i) (spaceBasis i) := by
  obtain ⟨x, t⟩ := z
  have hnear : ∀ᶠ y in 𝓝 x, (y, t) ∈ N :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hN.mem_nhds hz)
  have hD : PDE.euclideanCoordDeriv i (fun y => F (y, t)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ F (y, t) (spaceBasis i) := by
    filter_upwards [hnear] with y hy
    have hdiff : DifferentiableAt ℝ F (y, t) :=
      (hF.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
    simp only [PDE.euclideanCoordDeriv, fderiv_slice hdiff]
    rfl
  have hF1 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ F) (x, t) :=
    (hF.contDiffAt (hN.mem_nhds hz)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hG : DifferentiableAt ℝ (fun w => fderiv ℝ F w (spaceBasis i)) (x, t) :=
    (hF1.differentiableAt (by simp)).clm_apply (differentiableAt_const _)
  show fderiv ℝ (PDE.euclideanCoordDeriv i (fun y => F (y, t))) x (PDE.basisVec i) = _
  rw [hD.fderiv_eq, fderiv_slice hG]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply]
  exact fderiv_apply (hF1.differentiableAt (by simp)) _ _

theorem spaceLaplacian_eq (hN : IsOpen N) {F : Vec d × ℝ → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N)
    {z : Vec d × ℝ} (hz : z ∈ N) :
    spaceLaplacian F z = ∑ i, fderiv ℝ (fderiv ℝ F) z (spaceBasis i) (spaceBasis i) :=
  Finset.sum_congr rfl fun i _ => euclideanCoordSecondDeriv_slice hN hF hz i

/-- **`∂ₜ` commutes with the spatial Laplacian** for a smooth function on an open set. -/
theorem parTimeDeriv_spaceLaplacian (hN : IsOpen N) {F : Vec d × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) {z : Vec d × ℝ} (hz : z ∈ N) :
    PDE.parTimeDeriv (spaceLaplacian F) z = spaceLaplacian (PDE.parTimeDeriv F) z := by
  have hFz : ContDiffAt ℝ (⊤ : ℕ∞) F z := hF.contDiffAt (hN.mem_nhds hz)
  have hF1 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ F) z := hFz.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hF2 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ F)) z :=
    hF1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hd2 : ∀ w ∈ N, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) w := fun w hw =>
    (((hF.contDiffAt (hN.mem_nhds hw)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have hd1 : ∀ w ∈ N, DifferentiableAt ℝ (fderiv ℝ F) w := fun w hw =>
    ((hF.contDiffAt (hN.mem_nhds hw)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt
      (by simp)
  set e₀ : Vec d × ℝ := (0, 1)
  -- the third derivative is symmetric in its first two and in its last two arguments
  have hsym1 : ∀ a b, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z a b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z b a := fun a b =>
    hF1.isSymmSndFDerivAt (by simp) a b
  have hsym2 : ∀ a b c, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z c a b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z c b a := by
    intro a b c
    have hl : (fun w => fderiv ℝ (fderiv ℝ F) w a b) =ᶠ[𝓝 z]
        fun w => fderiv ℝ (fderiv ℝ F) w b a := by
      filter_upwards [hN.mem_nhds hz] with w hw
      exact (hF.contDiffAt (hN.mem_nhds hw)).isSymmSndFDerivAt (by simp) a b
    rw [← fderiv_apply_apply (hd2 z hz), ← fderiv_apply_apply (hd2 z hz), hl.fderiv_eq]
  -- the left side
  have hL : spaceLaplacian F =ᶠ[𝓝 z]
      fun w => ∑ i, fderiv ℝ (fderiv ℝ F) w (spaceBasis i) (spaceBasis i) := by
    filter_upwards [hN.mem_nhds hz] with w hw
    exact spaceLaplacian_eq hN hF hw
  have hlhs : PDE.parTimeDeriv (spaceLaplacian F) z =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z e₀ (spaceBasis i) (spaceBasis i) := by
    have hdi : ∀ i ∈ (Finset.univ : Finset (Fin d)), DifferentiableAt ℝ
        (fun w => fderiv ℝ (fderiv ℝ F) w (spaceBasis i) (spaceBasis i)) z := fun i _ =>
      ((hd2 z hz).clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
    show fderiv ℝ (spaceLaplacian F) z e₀ = _
    rw [hL.fderiv_eq, fderiv_fun_sum hdi, _root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => fderiv_apply_apply (hd2 z hz) _ _ _
  -- the right side
  have hT : ContDiffOn ℝ (⊤ : ℕ∞) (PDE.parTimeDeriv F) N := contDiffOn_parTimeDeriv hN hF
  have hrhs : spaceLaplacian (PDE.parTimeDeriv F) z =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (spaceBasis i) (spaceBasis i) e₀ := by
    rw [spaceLaplacian_eq hN hT hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hT1 : DifferentiableAt ℝ (fderiv ℝ (PDE.parTimeDeriv F)) z :=
      ((hT.contDiffAt (hN.mem_nhds hz)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt
        (by simp)
    have hl : (fun w => fderiv ℝ (PDE.parTimeDeriv F) w (spaceBasis i)) =ᶠ[𝓝 z]
        fun w => fderiv ℝ (fderiv ℝ F) w (spaceBasis i) e₀ := by
      filter_upwards [hN.mem_nhds hz] with w hw
      exact fderiv_apply (hd1 w hw) e₀ (spaceBasis i)
    rw [← fderiv_apply hT1, hl.fderiv_eq, fderiv_apply_apply (hd2 z hz)]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsym1 e₀ (spaceBasis i), hsym2]

/-- `Δ ∂ₜᵐ F = ∂ₜᵐ ΔF` on an open set where `F` is smooth. -/
theorem spaceLaplacian_timeDerivIter (hN : IsOpen N) (m : ℕ) :
    ∀ {F : Vec d × ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F N →
      EqOn (spaceLaplacian (timeDerivIter m F)) (timeDerivIter m (spaceLaplacian F)) N := by
  induction m with
  | zero => exact fun _ _ _ => rfl
  | succ m ih =>
    intro F hF z hz
    show spaceLaplacian (timeDerivIter m (PDE.parTimeDeriv F)) z =
      timeDerivIter m (PDE.parTimeDeriv (spaceLaplacian F)) z
    rw [ih (contDiffOn_parTimeDeriv hN hF) hz]
    exact timeDerivIter_eqOn hN m (fun w hw => (parTimeDeriv_spaceLaplacian hN hF hw).symm) hz

/-! ## The parabolic Taylor polynomial -/

/-- The `m`-th time derivative at time `0`, `g_m = ∂ₜᵐ v(·, 0)`. -/
def timeCoeff (v : Vec d × ℝ → ℝ) (m : ℕ) : Vec d → ℝ :=
  fun y => timeDerivIter m v (y, 0)

/-- The spatial Taylor polynomial `π_{k-2m} g_m` of degree `k - 2m` at `0`. -/
def spaceCoeffPoly (v : Vec d × ℝ → ℝ) (k m : ℕ) : MvPolynomial (Fin d) ℝ :=
  PDE.taylorPoly (timeCoeff v m) (k - 2 * m)

/-- **The parabolic Taylor polynomial** `P(x, t) = ∑_{2m ≤ k} (tᵐ/m!) π_{k-2m} g_m(x)`, the
variable `none` being time. -/
def parabolicTaylorPoly (v : Vec d × ℝ → ℝ) (k : ℕ) : MvPolynomial (Option (Fin d)) ℝ :=
  ∑ m ∈ Finset.range (k / 2 + 1), MvPolynomial.C ((m.factorial : ℝ)⁻¹) *
    MvPolynomial.X none ^ m * MvPolynomial.rename some (spaceCoeffPoly v k m)

theorem eval_parabolicTaylorPoly (v : Vec d × ℝ → ℝ) (k : ℕ) (x : Vec d) (t : ℝ) :
    MvPolynomial.eval (fun i => i.elim t x) (parabolicTaylorPoly v k) =
      ∑ m ∈ Finset.range (k / 2 + 1),
        (m.factorial : ℝ)⁻¹ * t ^ m * MvPolynomial.eval x (spaceCoeffPoly v k m) := by
  unfold parabolicTaylorPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    MvPolynomial.eval_rename]
  rfl

/-- The parabolic degree of `P` is at most `k`. -/
theorem parabolicTaylorPoly_degree_le (v : Vec d × ℝ → ℝ) (k : ℕ) :
    (MvPolynomial.bind₁ (fun i : Option (Fin d) => i.elim
      (MvPolynomial.X none ^ 2 : MvPolynomial (Option (Fin d)) ℝ)
      fun j => MvPolynomial.X (some j))
      (parabolicTaylorPoly v k)).totalDegree ≤ k := by
  unfold parabolicTaylorPoly
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  have hm' : 2 * m ≤ k := by have := Finset.mem_range.mp hm; omega
  rw [map_mul, map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
    MvPolynomial.bind₁_rename]
  have hr : MvPolynomial.bind₁ ((fun i : Option (Fin d) => i.elim
      (MvPolynomial.X none ^ 2 : MvPolynomial (Option (Fin d)) ℝ)
      fun j => MvPolynomial.X (some j)) ∘ some)
      (spaceCoeffPoly v k m) =
      MvPolynomial.rename some (spaceCoeffPoly v k m) := by
    have he : ((fun i : Option (Fin d) => i.elim
        (MvPolynomial.X none ^ 2 : MvPolynomial (Option (Fin d)) ℝ)
        fun j => MvPolynomial.X (some j)) ∘ some) = MvPolynomial.X ∘ some :=
      funext fun _ => rfl
    rw [he, ← MvPolynomial.bind₁_rename, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [hr]
  have h1 : (MvPolynomial.C ((m.factorial : ℝ)⁻¹) *
      ((MvPolynomial.X none ^ 2 : MvPolynomial (Option (Fin d)) ℝ)) ^ m).totalDegree ≤ 2 * m := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, ← pow_mul, MvPolynomial.totalDegree_X_pow]
  have h2 := (MvPolynomial.totalDegree_rename_le some (spaceCoeffPoly v k m)).trans
    (PDE.taylorPoly_totalDegree_le (timeCoeff v m) (k - 2 * m))
  have h3 := MvPolynomial.totalDegree_mul (MvPolynomial.C ((m.factorial : ℝ)⁻¹) *
      ((MvPolynomial.X none ^ 2 : MvPolynomial (Option (Fin d)) ℝ)) ^ m)
    (MvPolynomial.rename some (spaceCoeffPoly v k m))
  exact h3.trans (by omega)

/-! ## Helpers for the spatial Taylor polynomials -/

/-- The Laplacian of a Taylor polynomial of degree at most `1` vanishes. -/
theorem laplacian_eval_taylorPoly_of_le_one {U : Set (Vec d)} (hU : IsOpen U) {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (h0 : (0 : Vec d) ∈ U) {j : ℕ} (hj : j ≤ 1) (x : Vec d) :
    PDE.euclideanCoordLaplacian (fun y => MvPolynomial.eval y (PDE.taylorPoly g j)) x = 0 := by
  have e : (fun y => MvPolynomial.eval y (PDE.taylorPoly g j)) =
      fun y => ∑ n ∈ Finset.range (j + 1),
        ((n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n g 0 (fun _ => y)) := by
    funext y; exact PDE.eval_taylorPoly g j y
  rw [e, laplacian_sum_const_mul _ _ (fun n => contDiff_diag (iteratedFDeriv ℝ n g 0)) x]
  refine Finset.sum_eq_zero fun n hn => ?_
  have hn' : n = 0 ∨ n = 1 := by have := Finset.mem_range.mp hn; omega
  rcases hn' with rfl | rfl
  · rw [laplacian_diag_zero, mul_zero]
  · rw [laplacian_diag_one _ (isSymm_iteratedFDeriv_of_contDiffOn hU hg h0 1), mul_zero]

private theorem isOpen_centredBall (r : ℝ) : IsOpen (ball (0 : Vec d) r) := by
  unfold ball euclideanNorm euclideanSq dot
  exact isOpen_lt (by fun_prop) continuous_const

theorem timeCoeff_contDiffOn {v : Vec d × ℝ → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (caloricUnitCutoffNeighborhood d)) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (timeCoeff v m) (ball (0 : Vec d) (9 / 16)) :=
  (contDiffOn_timeDerivIter (isOpen_caloricUnitCutoffNeighborhood d) m hv).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn
    fun y hy => (⟨hy, by norm_num, by norm_num⟩ : (y, (0 : ℝ)) ∈ caloricUnitCutoffNeighborhood d)

theorem zero_mem_ball_nine_sixteenths : (0 : Vec d) ∈ ball (0 : Vec d) (9 / 16) := by
  show euclideanNorm ((0 : Vec d) - 0) < 9 / 16
  rw [sub_zero]
  unfold euclideanNorm euclideanSq dot
  simp

/-- **`Δ π_{k-2m} g_m = 0`** when `k ≤ 2m + 1`. -/
theorem laplacian_eval_spaceCoeffPoly_top {v : Vec d × ℝ → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (caloricUnitCutoffNeighborhood d)) {k m : ℕ}
    (hm : k ≤ 2 * m + 1) (x : Vec d) :
    PDE.euclideanCoordLaplacian (fun y => MvPolynomial.eval y (spaceCoeffPoly v k m)) x = 0 :=
  laplacian_eval_taylorPoly_of_le_one (isOpen_centredBall _) (timeCoeff_contDiffOn hv m)
    zero_mem_ball_nine_sixteenths (by omega) x

/-- The time derivative of a `C¹` space-time function is the derivative of its time slice. -/
theorem parTimeDeriv_eq_deriv_slice {F : Vec d × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (z : Vec d × ℝ) : PDE.parTimeDeriv F z = deriv (fun r : ℝ => F (z.1, r)) z.2 := by
  have hpath : HasDerivAt (fun r : ℝ => (z.1, r)) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact ((hF.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt z.2 hpath).deriv.symm

/-! ## The remainder -/

/-- The iterated derivatives of a time slice are the iterated time derivatives. -/
theorem iteratedDeriv_timeSlice (hN : IsOpen N) {F : Vec d × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) (x : Vec d) (j : ℕ) :
    ∀ τ, (x, τ) ∈ N → iteratedDeriv j (fun σ => F (x, σ)) τ = timeDerivIter j F (x, τ) := by
  induction j with
  | zero => intro τ _; rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    intro τ hτ
    have hI : IsOpen {σ : ℝ | (x, σ) ∈ N} := hN.preimage (continuous_const.prodMk continuous_id)
    have heq : iteratedDeriv j (fun σ => F (x, σ)) =ᶠ[𝓝 τ]
        fun σ => timeDerivIter j F (x, σ) := by
      filter_upwards [hI.mem_nhds hτ] with σ hσ using ih σ hσ
    have hd : DifferentiableAt ℝ (timeDerivIter j F) (x, τ) :=
      ((contDiffOn_timeDerivIter hN j hF).contDiffAt (hN.mem_nhds hτ)).differentiableAt
        (by simp)
    have hpath : HasDerivAt (fun σ : ℝ => (x, σ)) (0, 1) τ :=
      (hasDerivAt_const τ x).prodMk (hasDerivAt_id τ)
    rw [iteratedDeriv_succ, heq.deriv_eq]
    refine (hd.hasFDerivAt.comp_hasDerivAt τ hpath).deriv.trans ?_
    show PDE.parTimeDeriv (timeDerivIter j F) (x, τ) = PDE.parTimeDeriv^[j + 1] F (x, τ)
    rw [Function.iterate_succ_apply']
    rfl

/-- **Taylor's formula in time** with the Lagrange remainder, at a fixed point of space. -/
theorem abs_sub_timeTaylor_le (hN : IsOpen N) {F : Vec d × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) {x : Vec d} {t : ℝ} (ht : t ≤ 0)
    (hseg : ∀ σ ∈ Icc t 0, (x, σ) ∈ N) (n : ℕ) {M : ℝ}
    (hM : ∀ σ ∈ Icc t 0, |timeDerivIter (n + 1) F (x, σ)| ≤ M) :
    |F (x, t) - ∑ m ∈ Finset.range (n + 1),
        (m.factorial : ℝ)⁻¹ * t ^ m * timeDerivIter m F (x, 0)| ≤ M * |t| ^ (n + 1) := by
  rcases ht.lt_or_eq with ht | rfl
  swap
  · rw [Finset.sum_range_succ']
    simp [timeDerivIter]
  have hI : IsOpen {σ : ℝ | (x, σ) ∈ N} := hN.preimage (continuous_const.prodMk continuous_id)
  have hsub : uIcc (0 : ℝ) t ⊆ {σ : ℝ | (x, σ) ∈ N} := by
    intro σ hσ
    rw [uIcc_of_ge ht.le] at hσ
    exact hseg σ hσ
  have hfc : ContDiffOn ℝ (⊤ : ℕ∞) (fun σ => F (x, σ)) {σ : ℝ | (x, σ) ∈ N} :=
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hσ => hσ
  have hf' : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun σ => F (x, σ)) (uIcc 0 t) :=
    (hfc.of_le (by exact_mod_cast le_top)).mono hsub
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) (x₀ := 0) (x := t)
    (f := fun σ => F (x, σ)) ht.ne' hf'
  have hξ' : ξ ∈ Icc t 0 := by
    rw [uIoo_of_ge ht.le] at hξ
    exact ⟨hξ.1.le, hξ.2.le⟩
  have h0 : (x, (0 : ℝ)) ∈ N := hseg 0 ⟨ht.le, le_rfl⟩
  rw [taylor_within_apply] at h
  have hsum : ∀ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ * (t - 0) ^ j) •
      iteratedDerivWithin j (fun σ => F (x, σ)) (uIcc 0 t) 0 =
        (j.factorial : ℝ)⁻¹ * t ^ j * timeDerivIter j F (x, 0) := by
    intro j _
    have hc : ContDiffAt ℝ (j : WithTop ℕ∞) (fun σ => F (x, σ)) 0 :=
      (hfc.of_le (by exact_mod_cast le_top)).contDiffAt (hI.mem_nhds h0)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht.ne') hc (by simp),
      iteratedDeriv_timeSlice hN hF x j 0 h0, sub_zero, smul_eq_mul]
  rw [Finset.sum_congr rfl hsum, iteratedDeriv_timeSlice hN hF x (n + 1) ξ (hseg ξ hξ'),
    sub_zero] at h
  rw [h, abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))]
  calc |timeDerivIter (n + 1) F (x, ξ)| * |t| ^ (n + 1) / ((n + 1).factorial : ℝ)
      ≤ |timeDerivIter (n + 1) F (x, ξ)| * |t| ^ (n + 1) :=
        div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _))
    _ ≤ M * |t| ^ (n + 1) := mul_le_mul_of_nonneg_right (hM ξ hξ') (by positivity)

/-- **The remainder of the parabolic Taylor polynomial** on `Q_s`, `s ≤ 1/2`: Taylor's formula in
time to order `⌊k/2⌋`, then in space to order `k - 2m` for each `g_m`. -/
theorem abs_sub_parabolicTaylorPoly_le {k : ℕ} {M : ℝ} {v : Vec d × ℝ → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (caloricUnitCutoffNeighborhood d))
    (hM : ∀ m j : ℕ, 2 * m + j ≤ k + 2 → ∀ z ∈ caloricUnitCutoffNeighborhood d,
      ‖iteratedFDeriv ℝ j (fun y => timeDerivIter m v (y, z.2)) z.1‖ ≤ M)
    {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) {z : Vec d × ℝ} (hz : z ∈ parabolicCylinder d s) :
    |v z - MvPolynomial.eval (fun i => i.elim z.2 z.1) (parabolicTaylorPoly v k)| ≤
      ((k : ℝ) + 2) * M * s ^ (k + 1) := by
  obtain ⟨x, t⟩ := z
  have hx : euclideanNorm (x - 0) < s := hz.1
  have ht : t ∈ Ioc (-s ^ 2) 0 := hz.2
  have hNo := isOpen_caloricUnitCutoffNeighborhood d
  set n := k / 2 with hn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0 (by omega) (0, 0)
    ⟨zero_mem_ball_nine_sixteenths, by norm_num, by norm_num⟩)
  have hmemN : ∀ y : Vec d, euclideanNorm (y - 0) < s → ∀ σ ∈ Icc (-s ^ 2) 0,
      (y, σ) ∈ caloricUnitCutoffNeighborhood d := by
    intro y hy σ hσ
    refine mem_caloricUnitCutoffNeighborhood ?_ ⟨?_, hσ.2⟩
    · show euclideanNorm (y - 0) < 1 / 2
      linarith
    · nlinarith [hσ.1]
  -- Taylor's formula in time
  have hseg : ∀ σ ∈ Icc t 0, (x, σ) ∈ caloricUnitCutoffNeighborhood d := fun σ hσ =>
    hmemN x hx σ ⟨by linarith [ht.1, hσ.1], hσ.2⟩
  have htime := abs_sub_timeTaylor_le hNo hv ht.2 hseg n (M := M) fun σ hσ => by
    have h := hM (n + 1) 0 (by omega) (x, σ) (hseg σ hσ)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h
  -- Taylor's formula in space, for each `g_m`
  have hnorm : ‖x‖ ≤ s := (PDE.norm_le_vecEuclideanNorm x).trans (by
    have h : euclideanNorm (x - 0) < s := hx
    rw [sub_zero] at h
    exact h.le)
  have hstar : ∀ y ∈ ball (0 : Vec d) s, ∀ c ∈ Icc (0 : ℝ) 1, c • y ∈ ball (0 : Vec d) s := by
    intro y hy c hc
    change euclideanNorm (c • y - 0) < s
    have hy' : euclideanNorm (y - 0) < s := hy
    rw [sub_zero] at hy' ⊢
    rw [euclideanNorm_smul_abs, abs_of_nonneg hc.1]
    have hn0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
    nlinarith [hc.2]
  have hspace : ∀ m ∈ Finset.range (n + 1),
      |timeDerivIter m v (x, 0) - MvPolynomial.eval x (spaceCoeffPoly v k m)| ≤
        M * s ^ (k - 2 * m + 1) := by
    intro m hm
    have hm' : 2 * m ≤ k := by have := Finset.mem_range.mp hm; omega
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) (timeCoeff v m) (ball (0 : Vec d) s) :=
      (timeCoeff_contDiffOn hv m).mono fun y hy => by
        show euclideanNorm (y - 0) < 9 / 16
        have : euclideanNorm (y - 0) < s := hy
        linarith
    obtain ⟨ξ, hξ, hT⟩ := PDE.taylor_line (isOpen_centredBall s) hstar hg hx (k - 2 * m)
    have hξx : ξ • x ∈ ball (0 : Vec d) s := hstar x hx ξ (Ioo_subset_Icc_self hξ)
    have hbound : ‖iteratedFDeriv ℝ (k - 2 * m + 1) (timeCoeff v m) (ξ • x)‖ ≤ M :=
      hM m (k - 2 * m + 1) (by omega) (ξ • x, 0)
        (hmemN _ hξx 0 ⟨by nlinarith, le_rfl⟩)
    have hmult := (iteratedFDeriv ℝ (k - 2 * m + 1) (timeCoeff v m) (ξ • x)).le_opNorm
      (fun _ => x)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at hmult
    have hrem : |iteratedFDeriv ℝ (k - 2 * m + 1) (timeCoeff v m) (ξ • x) (fun _ => x)| ≤
        M * s ^ (k - 2 * m + 1) :=
      hmult.trans (mul_le_mul hbound (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
        (by positivity) hM0)
    have he : timeDerivIter m v (x, 0) - MvPolynomial.eval x (spaceCoeffPoly v k m) =
        iteratedFDeriv ℝ (k - 2 * m + 1) (timeCoeff v m) (ξ • x) (fun _ => x) /
          ((k - 2 * m + 1).factorial : ℝ) := by
      rw [show timeDerivIter m v (x, 0) = timeCoeff v m x from rfl, hT, spaceCoeffPoly,
        PDE.eval_taylorPoly]
      ring
    rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k - 2 * m + 1).factorial : ℝ))]
    exact (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans hrem
  -- the assembly
  simp only [eval_parabolicTaylorPoly]
  have hsplit : v (x, t) - ∑ m ∈ Finset.range (n + 1),
      (m.factorial : ℝ)⁻¹ * t ^ m * MvPolynomial.eval x (spaceCoeffPoly v k m) =
      (v (x, t) - ∑ m ∈ Finset.range (n + 1),
        (m.factorial : ℝ)⁻¹ * t ^ m * timeDerivIter m v (x, 0)) +
      ∑ m ∈ Finset.range (n + 1), (m.factorial : ℝ)⁻¹ * t ^ m *
        (timeDerivIter m v (x, 0) - MvPolynomial.eval x (spaceCoeffPoly v k m)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have hts : |t| ≤ s ^ 2 := by rw [abs_of_nonpos ht.2]; linarith [ht.1]
  have hs1 : s ≤ 1 := by linarith
  have hA : M * |t| ^ (n + 1) ≤ M * s ^ (k + 1) := by
    refine mul_le_mul_of_nonneg_left ?_ hM0
    calc |t| ^ (n + 1) ≤ (s ^ 2) ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hts _
      _ = s ^ (2 * (n + 1)) := by rw [← pow_mul]
      _ ≤ s ^ (k + 1) := pow_le_pow_of_le_one hs.le hs1 (by omega)
  have hB : ∀ m ∈ Finset.range (n + 1), |(m.factorial : ℝ)⁻¹ * t ^ m *
      (timeDerivIter m v (x, 0) - MvPolynomial.eval x (spaceCoeffPoly v k m))| ≤
        M * s ^ (k + 1) := by
    intro m hm
    have hm' : 2 * m ≤ k := by have := Finset.mem_range.mp hm; omega
    rw [abs_mul, abs_mul, abs_inv, Nat.abs_cast, abs_pow]
    have hf1 : (m.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos _))
    have htm : |t| ^ m ≤ s ^ (2 * m) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) hts _
    calc (m.factorial : ℝ)⁻¹ * |t| ^ m *
          |timeDerivIter m v (x, 0) - MvPolynomial.eval x (spaceCoeffPoly v k m)|
        ≤ 1 * s ^ (2 * m) * (M * s ^ (k - 2 * m + 1)) :=
          mul_le_mul (mul_le_mul hf1 htm (by positivity) zero_le_one) (hspace m hm)
            (abs_nonneg _) (by positivity)
      _ = M * s ^ (k + 1) := by
          rw [one_mul, mul_left_comm, ← pow_add, show 2 * m + (k - 2 * m + 1) = k + 1 by omega]
  have hC : |∑ m ∈ Finset.range (n + 1), (m.factorial : ℝ)⁻¹ * t ^ m *
      (timeDerivIter m v (x, 0) - MvPolynomial.eval x (spaceCoeffPoly v k m))| ≤
        ((n : ℝ) + 1) * (M * s ^ (k + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hB).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_rfl
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast Nat.div_le_self k 2
  have hP : 0 ≤ M * s ^ (k + 1) := by positivity
  have hnP := mul_le_mul_of_nonneg_right hnk hP
  have hsum := (abs_add_le _ _).trans (add_le_add (htime.trans hA) hC)
  nlinarith

/-! ## Caloricity of the parabolic Taylor polynomial, by blow-up -/

/-- The spatial Laplacian of a smooth function is smooth. -/
theorem contDiffOn_spaceLaplacian (hN : IsOpen N) {F : Vec d × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) : ContDiffOn ℝ (⊤ : ℕ∞) (spaceLaplacian F) N := by
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ F)) N :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hN).mp
      ((contDiffOn_infty_iff_fderiv_of_isOpen hN).mp hF).2).2
  have hS : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ∑ i : Fin d,
      fderiv ℝ (fderiv ℝ F) z (spaceBasis i) (spaceBasis i)) N :=
    ContDiffOn.sum fun i _ => (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact hS.congr fun z hz => spaceLaplacian_eq hN hF hz

private theorem norm_basisVec_le_one (i : Fin d) : ‖(PDE.basisVec i : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    rw [PDE.basisVec_apply]
    split_ifs <;> simp

/-- `‖Dʲ(Δg)(y)‖ ≤ d ‖Dʲ⁺² g(y)‖` for `g` smooth near `y`. -/
theorem norm_iteratedFDeriv_laplacian_le {U : Set (Vec d)} (hU : IsOpen U) {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {y : Vec d} (hy : y ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (PDE.euclideanCoordLaplacian g) y‖ ≤
      (d : ℝ) * ‖iteratedFDeriv ℝ (j + 2) g y‖ := by
  obtain ⟨L, hL⟩ : ∃ L : (Vec d →L[ℝ] Vec d →L[ℝ] ℝ) →L[ℝ] ℝ,
      L = ∑ i : Fin d, (ContinuousLinearMap.apply ℝ ℝ (PDE.basisVec i)).comp
        (ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] ℝ) (PDE.basisVec i)) := ⟨_, rfl⟩
  have hLapp : ∀ T : Vec d →L[ℝ] Vec d →L[ℝ] ℝ,
      L T = ∑ i : Fin d, T (PDE.basisVec i) (PDE.basisVec i) := fun T => by
    rw [hL]; simp
  have hgy : ContDiffAt ℝ (⊤ : ℕ∞) g y := hg.contDiffAt (hU.mem_nhds hy)
  have hf2 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ g)) y :=
    (hgy.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hcomp : iteratedFDeriv ℝ j (⇑L ∘ fderiv ℝ (fderiv ℝ g)) y =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ g)) y) :=
    L.iteratedFDeriv_comp_left hf2 (i := j) (by exact_mod_cast le_top)
  have hLf : (⇑L ∘ fderiv ℝ (fderiv ℝ g)) =ᶠ[𝓝 y] PDE.euclideanCoordLaplacian g := by
    filter_upwards [hU.mem_nhds hy] with w hw
    rw [Function.comp_apply, hLapp, PDE.euclideanCoordLaplacian]
    exact Finset.sum_congr rfl fun i _ =>
      (secondDeriv_eq_fderiv_fderiv_of_contDiffAt (hg.contDiffAt (hU.mem_nhds hw)) i).symm
  rw [← (hLf.iteratedFDeriv ℝ j).eq_of_nhds, hcomp]
  set A := iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ g)) y with hAdef
  have hAn : ‖A‖ = ‖iteratedFDeriv ℝ (j + 2) g y‖ := by
    rw [hAdef, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  rw [← hAn]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u => ?_
  rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hLapp]
  calc ‖∑ i : Fin d, A u (PDE.basisVec i) (PDE.basisVec i)‖
      ≤ ∑ i : Fin d, ‖A u (PDE.basisVec i) (PDE.basisVec i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖A u‖ := Finset.sum_le_sum fun i _ => by
        have hb := norm_basisVec_le_one (d := d) i
        calc ‖A u (PDE.basisVec i) (PDE.basisVec i)‖
            ≤ ‖A u (PDE.basisVec i)‖ * ‖(PDE.basisVec i : Vec d)‖ := (A u _).le_opNorm _
          _ ≤ ‖A u‖ * ‖(PDE.basisVec i : Vec d)‖ * ‖(PDE.basisVec i : Vec d)‖ :=
              mul_le_mul_of_nonneg_right ((A u).le_opNorm _) (norm_nonneg _)
          _ ≤ ‖A u‖ * 1 * 1 := by gcongr
          _ = ‖A u‖ := by ring
    _ = d * ‖A u‖ := by simp
    _ ≤ d * (‖A‖ * ∏ k, ‖u k‖) := mul_le_mul_of_nonneg_left (A.le_opNorm u) (Nat.cast_nonneg d)
    _ = d * ‖A‖ * ∏ k, ‖u k‖ := by ring

/-- The time derivative of `P_k(v)`, term by term. -/
theorem parTimeDeriv_eval_parabolicTaylorPoly_eq_sum (v : Vec d × ℝ → ℝ) (k : ℕ)
    (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun w => MvPolynomial.eval (fun i => i.elim w.2 w.1)
        (parabolicTaylorPoly v k)) z =
      ∑ m ∈ Finset.range (k / 2), (m.factorial : ℝ)⁻¹ * z.2 ^ m *
        MvPolynomial.eval z.1 (spaceCoeffPoly v k (m + 1)) := by
  have hF : (fun w : Vec d × ℝ => MvPolynomial.eval (fun i => i.elim w.2 w.1)
      (parabolicTaylorPoly v k)) =
      fun w => ∑ m ∈ Finset.range (k / 2 + 1), (m.factorial : ℝ)⁻¹ * w.2 ^ m *
        MvPolynomial.eval w.1 (spaceCoeffPoly v k m) :=
    funext fun w => eval_parabolicTaylorPoly v k w.1 w.2
  have hFc : ContDiff ℝ 1 (fun w : Vec d × ℝ => ∑ m ∈ Finset.range (k / 2 + 1),
      (m.factorial : ℝ)⁻¹ * w.2 ^ m * MvPolynomial.eval w.1 (spaceCoeffPoly v k m)) :=
    ContDiff.sum fun m _ => (contDiff_const.mul (contDiff_snd.pow m)).mul
      ((PDE.contDiff_eval_mvPolynomial _).comp contDiff_fst)
  have hd : HasDerivAt (fun r : ℝ => ∑ m ∈ Finset.range (k / 2 + 1),
      (m.factorial : ℝ)⁻¹ * r ^ m * MvPolynomial.eval z.1 (spaceCoeffPoly v k m))
      (∑ m ∈ Finset.range (k / 2 + 1), (m.factorial : ℝ)⁻¹ * ((m : ℝ) * z.2 ^ (m - 1)) *
        MvPolynomial.eval z.1 (spaceCoeffPoly v k m)) z.2 :=
    HasDerivAt.fun_sum fun m _ => ((hasDerivAt_pow m z.2).const_mul _).mul_const _
  rw [hF, parTimeDeriv_eq_deriv_slice hFc z]
  refine hd.deriv.trans ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **`∂ₜ P_{K+2}(v) = P_K(∂ₜ v)`**: the time derivative of the parabolic Taylor polynomial is the
parabolic Taylor polynomial of the time derivative. -/
theorem parTimeDeriv_eval_parabolicTaylorPoly (v : Vec d × ℝ → ℝ) (K : ℕ) (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun w => MvPolynomial.eval (fun i => i.elim w.2 w.1)
        (parabolicTaylorPoly v (K + 2))) z =
      MvPolynomial.eval (fun i => i.elim z.2 z.1)
        (parabolicTaylorPoly (PDE.parTimeDeriv v) K) := by
  rw [parTimeDeriv_eval_parabolicTaylorPoly_eq_sum, eval_parabolicTaylorPoly,
    show (K + 2) / 2 = K / 2 + 1 by omega]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 2
  unfold spaceCoeffPoly
  rw [show K + 2 - 2 * (m + 1) = K - 2 * m by omega]
  rfl

/-- **`Δ P_{K+2}(v) = P_K(Δv)`**: the spatial Laplacian of the parabolic Taylor polynomial is the
parabolic Taylor polynomial of the spatial Laplacian. -/
theorem laplacian_eval_parabolicTaylorPoly {v : Vec d × ℝ → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (caloricUnitCutoffNeighborhood d)) (K : ℕ) (z : Vec d × ℝ) :
    ∑ i, PDE.euclideanCoordSecondDeriv i i
        (fun y => MvPolynomial.eval (fun i => i.elim z.2 y) (parabolicTaylorPoly v (K + 2))) z.1 =
      MvPolynomial.eval (fun i => i.elim z.2 z.1)
        (parabolicTaylorPoly (spaceLaplacian v) K) := by
  have hG : (fun y => MvPolynomial.eval (fun i => i.elim z.2 y)
      (parabolicTaylorPoly v (K + 2))) =
      fun y => ∑ m ∈ Finset.range ((K + 2) / 2 + 1), ((m.factorial : ℝ)⁻¹ * z.2 ^ m) *
        MvPolynomial.eval y (spaceCoeffPoly v (K + 2) m) :=
    funext fun y => eval_parabolicTaylorPoly v (K + 2) y z.2
  change PDE.euclideanCoordLaplacian
    (fun y => MvPolynomial.eval (fun i => i.elim z.2 y) (parabolicTaylorPoly v (K + 2))) z.1 = _
  rw [hG, laplacian_sum_const_mul _ _ (fun m => PDE.contDiff_eval_mvPolynomial _) z.1,
    Finset.sum_range_succ, laplacian_eval_spaceCoeffPoly_top hv (by omega) z.1, mul_zero,
    add_zero, eval_parabolicTaylorPoly, show (K + 2) / 2 = K / 2 + 1 by omega]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : 2 * m ≤ K := by have := Finset.mem_range.mp hm; omega
  congr 1
  have hL : PDE.euclideanCoordLaplacian (timeCoeff v m) =ᶠ[𝓝 0]
      timeCoeff (spaceLaplacian v) m := by
    filter_upwards [(isOpen_centredBall (9 / 16 : ℝ)).mem_nhds zero_mem_ball_nine_sixteenths]
      with y hy
    have hyN : (y, (0 : ℝ)) ∈ caloricUnitCutoffNeighborhood d := ⟨hy, by norm_num, by norm_num⟩
    exact spaceLaplacian_timeDerivIter (isOpen_caloricUnitCutoffNeighborhood d) m hv hyN
  unfold spaceCoeffPoly
  rw [show K + 2 - 2 * m = K - 2 * m + 2 by omega, laplacian_eval_taylorPoly_add_two
    (isOpen_centredBall _) (timeCoeff_contDiffOn hv m) zero_mem_ball_nine_sixteenths,
    taylorPoly_congr hL]

private theorem eval_zero_eq_zero_of_abs_le {p : Polynomial ℝ} {n : ℕ} {ε₀ C : ℝ}
    (hε₀ : 0 < ε₀) (h : ∀ ε ∈ Ioc 0 ε₀, |p.eval ε| ≤ C * ε ^ (n + 1)) : p.eval 0 = 0 := by
  have h1 : Tendsto (fun ε => |p.eval ε|) (𝓝[>] 0) (𝓝 |p.eval 0|) :=
    ((continuous_abs.comp p.continuous).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ => C * ε ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_const.mul (continuous_pow (n + 1))).tendsto (0 : ℝ) (f := fun ε : ℝ =>
      C * ε ^ (n + 1))
    rw [zero_pow (Nat.succ_ne_zero n), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |p.eval ε| ≤ C * ε ^ (n + 1) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using h ε ⟨hε.1, hε.2.le⟩
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto h1 h2 hev) (abs_nonneg _))

/-- **Blow-up in one variable**: a polynomial of degree at most `J` that is `O(ε^{J+1})` as
`ε → 0⁺` is zero. -/
theorem polynomial_eq_zero_of_abs_eval_le : ∀ (J : ℕ) {p : Polynomial ℝ}, p.natDegree ≤ J →
    ∀ {ε₀ C : ℝ}, 0 < ε₀ → (∀ ε ∈ Ioc 0 ε₀, |p.eval ε| ≤ C * ε ^ (J + 1)) → p = 0
  | 0, p, hp, ε₀, C, hε₀, h => by
    have h0 : p.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact eval_zero_eq_zero_of_abs_le hε₀ h
    rw [Polynomial.eq_C_of_natDegree_le_zero hp, h0, map_zero]
  | J + 1, p, hp, ε₀, C, hε₀, h => by
    have h0 : p.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact eval_zero_eq_zero_of_abs_le hε₀ h
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
    by_cases hq : q = 0
    · rw [hq, mul_zero]
    have hdeg : q.natDegree ≤ J := by
      rw [Polynomial.natDegree_X_mul hq] at hp
      omega
    refine absurd (polynomial_eq_zero_of_abs_eval_le J hdeg hε₀ (C := C) fun ε hε => ?_) hq
    have h' := h ε hε
    rw [Polynomial.eval_mul, Polynomial.eval_X, abs_mul, abs_of_pos hε.1] at h'
    refine le_of_mul_le_mul_right ?_ hε.1
    calc |q.eval ε| * ε = ε * |q.eval ε| := mul_comm _ _
      _ ≤ C * ε ^ (J + 1 + 1) := h'
      _ = C * ε ^ (J + 1) * ε := by ring

/-- `Φ_A(x, t) = ∑_{2m + n ≤ K} tᵐ Aₘₙ(x, …, x)`, a polynomial of parabolic degree at most `K`
written by its parts `tᵐ Aₘₙ(x, …, x)` of parabolic degree `2m + n`. -/
def parabolicForm (A : (m n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec d) ℝ)
    (K : ℕ) (x : Vec d) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (K / 2 + 1), ∑ n ∈ Finset.range (K - 2 * m + 1), t ^ m * A m n fun _ => x

private theorem multilinear_diag_smul {n : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec d) ℝ) (c : ℝ) (x : Vec d) :
    (B fun _ => c • x) = c ^ n * B fun _ => x := by
  have h := B.map_smul_univ (fun _ => c) (fun _ => x)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

/-- **The blow-up**: if `Φ_A(λx, λ²t) = O(λ^{K+1})` as `λ → 0⁺`, then `Φ_A(x, t) = 0`, because
`Φ_A(λx, λ²t)` is a polynomial in `λ` of degree at most `K`. -/
theorem parabolicForm_eq_zero_of_nonpos
    {A : (m n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec d) ℝ} {K : ℕ}
    {x : Vec d} {t ε₀ C : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε ∈ Ioc 0 ε₀, |parabolicForm A K (ε • x) (ε ^ 2 * t)| ≤ C * ε ^ (K + 1)) :
    parabolicForm A K x t = 0 := by
  set p : Polynomial ℝ := ∑ m ∈ Finset.range (K / 2 + 1), ∑ n ∈ Finset.range (K - 2 * m + 1),
    Polynomial.C (t ^ m * A m n fun _ => x) * Polynomial.X ^ (2 * m + n) with hp
  have heval : ∀ ε : ℝ, p.eval ε = parabolicForm A K (ε • x) (ε ^ 2 * t) := by
    intro ε
    simp only [hp, parabolicForm, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, multilinear_diag_smul]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  have hdeg : p.natDegree ≤ K := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    have hm' := Finset.mem_range.mp hm
    have hn' := Finset.mem_range.mp hn
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have h0 := polynomial_eq_zero_of_abs_eval_le K hdeg hε₀ fun ε hε => by
    rw [heval]
    exact h ε hε
  have h1 := heval 1
  rw [h0, Polynomial.eval_zero, one_smul, one_pow, one_mul] at h1
  exact h1.symm

/-- A form `Φ_A` that vanishes for `t ≤ 0` vanishes everywhere (a polynomial in `t`). -/
theorem parabolicForm_eq_zero
    {A : (m n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec d) ℝ} {K : ℕ}
    (h : ∀ x t, t ≤ 0 → parabolicForm A K x t = 0) (x : Vec d) (t : ℝ) :
    parabolicForm A K x t = 0 := by
  set r : Polynomial ℝ := ∑ m ∈ Finset.range (K / 2 + 1),
    Polynomial.C (∑ n ∈ Finset.range (K - 2 * m + 1), A m n fun _ => x) * Polynomial.X ^ m
    with hr
  have heval : ∀ τ : ℝ, r.eval τ = parabolicForm A K x τ := by
    intro τ
    simp only [hr, parabolicForm, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  have hr0 : r = 0 := Polynomial.eq_zero_of_infinite_isRoot r
    ((Set.Iic_infinite (0 : ℝ)).mono fun τ hτ => by
      show r.IsRoot τ
      rw [Polynomial.IsRoot.def, heval]
      exact h x τ hτ)
  rw [← heval, hr0, Polynomial.eval_zero]

/-- The difference of two parabolic Taylor polynomials of order `K` is a form `Φ_A`. -/
theorem eval_sub_eval_parabolicTaylorPoly (F G : Vec d × ℝ → ℝ) (K : ℕ) (x : Vec d) (t : ℝ) :
    MvPolynomial.eval (fun i => i.elim t x) (parabolicTaylorPoly F K) -
        MvPolynomial.eval (fun i => i.elim t x) (parabolicTaylorPoly G K) =
      parabolicForm (fun m n => (((m.factorial : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹) •
        (iteratedFDeriv ℝ n (timeCoeff F m) 0 - iteratedFDeriv ℝ n (timeCoeff G m) 0))) K x t := by
  rw [eval_parabolicTaylorPoly, eval_parabolicTaylorPoly, ← Finset.sum_sub_distrib]
  unfold parabolicForm
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [spaceCoeffPoly, PDE.eval_taylorPoly]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [smul_apply, sub_apply, smul_eq_mul]
  ring

/-- **The parabolic Taylor polynomial of a caloric function is caloric**, by the blow-up of the
hint of Exercise 8.10 (AKM 19733-19735). For `k ≥ 2`, `q = (∂ₜ - Δ)P` is
`P_{k-2}(∂ₜv) - P_{k-2}(Δv)`, a polynomial of parabolic degree at most `k - 2`; the remainder
applied to `∂ₜv` and `Δv` with `∂ₜv = Δv` gives `|q| ≤ C s^{k-1}` on `Q_s`, so the rescaled
`q(λx, λ²t)` is `O(λ^{k-1})` and `q = 0`. For `k ≤ 1`, `P` is affine in space and constant in
time. -/
theorem parabolicTaylorPoly_caloric {k : ℕ} {M : ℝ} {v : Vec d × ℝ → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (caloricUnitCutoffNeighborhood d))
    (hcal : ∀ z ∈ caloricUnitCutoffNeighborhood d, PDE.parTimeDeriv v z = spaceLaplacian v z)
    (hM : ∀ m j : ℕ, 2 * m + j ≤ k + 2 → ∀ z ∈ caloricUnitCutoffNeighborhood d,
      ‖iteratedFDeriv ℝ j (fun y => timeDerivIter m v (y, z.2)) z.1‖ ≤ M)
    (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun w => MvPolynomial.eval (fun i => i.elim w.2 w.1)
        (parabolicTaylorPoly v k)) z =
      ∑ i, PDE.euclideanCoordSecondDeriv i i
        (fun y => MvPolynomial.eval (fun i => i.elim z.2 y) (parabolicTaylorPoly v k)) z.1 := by
  rcases lt_or_ge k 2 with hk | hk
  · -- `k ≤ 1`
    rw [parTimeDeriv_eval_parabolicTaylorPoly_eq_sum, show k / 2 = 0 by omega,
      Finset.sum_range_zero]
    have hG : (fun y => MvPolynomial.eval (fun i => i.elim z.2 y) (parabolicTaylorPoly v k)) =
        fun y => ∑ m ∈ Finset.range (k / 2 + 1), ((m.factorial : ℝ)⁻¹ * z.2 ^ m) *
          MvPolynomial.eval y (spaceCoeffPoly v k m) :=
      funext fun y => eval_parabolicTaylorPoly v k y z.2
    change _ = PDE.euclideanCoordLaplacian
      (fun y => MvPolynomial.eval (fun i => i.elim z.2 y) (parabolicTaylorPoly v k)) z.1
    rw [hG, laplacian_sum_const_mul _ _ (fun m => PDE.contDiff_eval_mvPolynomial _) z.1,
      show k / 2 = 0 by omega, Finset.sum_range_one,
      laplacian_eval_spaceCoeffPoly_top hv (by omega) z.1, mul_zero]
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 2 := ⟨k - 2, by omega⟩
  have hN := isOpen_caloricUnitCutoffNeighborhood d
  have hvt : ContDiffOn ℝ (⊤ : ℕ∞) (PDE.parTimeDeriv v) (caloricUnitCutoffNeighborhood d) :=
    contDiffOn_parTimeDeriv hN hv
  have hvl : ContDiffOn ℝ (⊤ : ℕ∞) (spaceLaplacian v) (caloricUnitCutoffNeighborhood d) :=
    contDiffOn_spaceLaplacian hN hv
  have hMt : ∀ m j : ℕ, 2 * m + j ≤ K + 2 → ∀ w ∈ caloricUnitCutoffNeighborhood d,
      ‖iteratedFDeriv ℝ j (fun y => timeDerivIter m (PDE.parTimeDeriv v) (y, w.2)) w.1‖ ≤ M :=
    fun m j hmj w hw => hM (m + 1) j (by omega) w hw
  have hMl : ∀ m j : ℕ, 2 * m + j ≤ K + 2 → ∀ w ∈ caloricUnitCutoffNeighborhood d,
      ‖iteratedFDeriv ℝ j (fun y => timeDerivIter m (spaceLaplacian v) (y, w.2)) w.1‖ ≤
        (d : ℝ) * M := fun m j hmj w hw => by
    have hU : IsOpen {y : Vec d | (y, w.2) ∈ caloricUnitCutoffNeighborhood d} :=
      hN.preimage (continuous_id.prodMk continuous_const)
    have hwU : w.1 ∈ {y : Vec d | (y, w.2) ∈ caloricUnitCutoffNeighborhood d} := hw
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => timeDerivIter m v (y, w.2))
        {y : Vec d | (y, w.2) ∈ caloricUnitCutoffNeighborhood d} :=
      (contDiffOn_timeDerivIter hN m hv).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ hy => hy
    have heq : (fun y => timeDerivIter m (spaceLaplacian v) (y, w.2)) =ᶠ[𝓝 w.1]
        PDE.euclideanCoordLaplacian (fun y => timeDerivIter m v (y, w.2)) := by
      filter_upwards [hU.mem_nhds hwU] with y hy
      exact (spaceLaplacian_timeDerivIter hN m hv hy).symm
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (norm_iteratedFDeriv_laplacian_le hU hg hwU j).trans
      (mul_le_mul_of_nonneg_left (hM m (j + 2) (by omega) w hw) (Nat.cast_nonneg d))
  set A : (m n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec d) ℝ :=
    fun m n => ((m.factorial : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹) •
      (iteratedFDeriv ℝ n (timeCoeff (PDE.parTimeDeriv v) m) 0 -
        iteratedFDeriv ℝ n (timeCoeff (spaceLaplacian v) m) 0) with hA
  -- `(∂ₜ - Δ)P = P_K(∂ₜv) - P_K(Δv)` is the form `Φ_A`
  have hq : ∀ w : Vec d × ℝ, PDE.parTimeDeriv (fun w' => MvPolynomial.eval
      (fun i => i.elim w'.2 w'.1) (parabolicTaylorPoly v (K + 2))) w -
      ∑ i, PDE.euclideanCoordSecondDeriv i i (fun y => MvPolynomial.eval
        (fun i => i.elim w.2 y) (parabolicTaylorPoly v (K + 2))) w.1 =
      parabolicForm A K w.1 w.2 := fun w => by
    rw [parTimeDeriv_eval_parabolicTaylorPoly, laplacian_eval_parabolicTaylorPoly hv]
    exact eval_sub_eval_parabolicTaylorPoly _ _ K w.1 w.2
  -- the bound on `Q_s`, from the remainder of `∂ₜv` and `Δv` and the equation
  set B : ℝ := ((K : ℝ) + 2) * M + ((K : ℝ) + 2) * ((d : ℝ) * M) with hB
  have hbound : ∀ s, 0 < s → s ≤ 1 / 2 → ∀ w ∈ parabolicCylinder d s,
      |parabolicForm A K w.1 w.2| ≤ B * s ^ (K + 1) := by
    intro s hs hs2 w hw
    have hwN : w ∈ caloricUnitCutoffNeighborhood d := by
      obtain ⟨x, t⟩ := w
      have hx : euclideanNorm (x - 0) < s := hw.1
      have ht : t ∈ Ioc (-s ^ 2) 0 := hw.2
      refine mem_caloricUnitCutoffNeighborhood ?_ ⟨?_, ht.2⟩
      · show euclideanNorm (x - 0) < 1 / 2
        linarith
      · nlinarith [ht.1]
    rw [← hq w, parTimeDeriv_eval_parabolicTaylorPoly, laplacian_eval_parabolicTaylorPoly hv]
    have h1 := abs_sub_parabolicTaylorPoly_le hvt hMt hs hs2 hw
    have h2 := abs_sub_parabolicTaylorPoly_le hvl hMl hs hs2 hw
    have hc := hcal w hwN
    set a := MvPolynomial.eval (fun i => i.elim w.2 w.1)
      (parabolicTaylorPoly (PDE.parTimeDeriv v) K)
    set b := MvPolynomial.eval (fun i => i.elim w.2 w.1) (parabolicTaylorPoly (spaceLaplacian v) K)
    calc |a - b| = |(PDE.parTimeDeriv v w - a) - (spaceLaplacian v w - b)| := by
          rw [hc, abs_sub_comm]
          ring_nf
      _ ≤ |PDE.parTimeDeriv v w - a| + |spaceLaplacian v w - b| := abs_sub _ _
      _ ≤ ((K : ℝ) + 2) * M * s ^ (K + 1) + ((K : ℝ) + 2) * ((d : ℝ) * M) * s ^ (K + 1) :=
          add_le_add h1 h2
      _ = B * s ^ (K + 1) := by rw [hB]; ring
  -- the blow-up at every point with `t ≤ 0`
  have hzero : ∀ x t, t ≤ 0 → parabolicForm A K x t = 0 := by
    intro x t ht
    set R : ℝ := euclideanNorm x + Real.sqrt (-t) + 1 with hR
    have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
    have hst := Real.sqrt_nonneg (-t)
    have hR0 : 0 < R := by linarith
    have hRx : euclideanNorm x < R := by linarith
    have hRt : -t < R ^ 2 := by
      have h2 := Real.sq_sqrt (show 0 ≤ -t by linarith)
      nlinarith
    refine parabolicForm_eq_zero_of_nonpos (ε₀ := 1 / (2 * R)) (C := B * R ^ (K + 1))
      (by positivity) fun ε hε => ?_
    have hε0 := hε.1
    have hs : 0 < ε * R := mul_pos hε0 hR0
    have hs2 : ε * R ≤ 1 / 2 := by
      have h := hε.2
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    have hmem : (ε • x, ε ^ 2 * t) ∈ parabolicCylinder d (ε * R) := by
      refine ⟨?_, ?_, ?_⟩
      · show euclideanNorm (ε • x - 0) < ε * R
        rw [sub_zero, euclideanNorm_smul_abs, abs_of_pos hε0]
        exact mul_lt_mul_of_pos_left hRx hε0
      · show -(ε * R) ^ 2 < ε ^ 2 * t
        nlinarith [mul_pos (pow_pos hε0 2) (show 0 < R ^ 2 + t by linarith)]
      · show ε ^ 2 * t ≤ 0
        nlinarith [sq_nonneg ε]
    calc |parabolicForm A K (ε • x) (ε ^ 2 * t)| ≤ B * (ε * R) ^ (K + 1) :=
          hbound (ε * R) hs hs2 (ε • x, ε ^ 2 * t) hmem
      _ = B * R ^ (K + 1) * ε ^ (K + 1) := by ring
  have h := hq z
  rw [parabolicForm_eq_zero hzero z.1 z.2] at h
  exact sub_eq_zero.mp h

/-- **Lemma 8.11, T5 (Exercise 8.10 at unit scale, for the identity coefficient).** A smooth
caloric function `v` near `Q_{1/2}` whose parabolic derivatives `D_x^j ∂ₜ^m v`, `2m + j ≤ k + 2`,
are bounded by `M` is approximated on `Q_s`, `s ≤ 1/2`, by the caloric polynomial
`parabolicTaylorPoly v k` of parabolic degree at most `k`, up to `(k + 2) M s^{k+1}`. -/
theorem exists_caloricTaylorPolynomial {k : ℕ} {M : ℝ} {v : Vec d × ℝ → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (caloricUnitCutoffNeighborhood d))
    (hcal : ∀ z ∈ caloricUnitCutoffNeighborhood d,
      PDE.parTimeDeriv v z = ∑ i, PDE.euclideanCoordSecondDeriv i i (fun y => v (y, z.2)) z.1)
    (hM : ∀ m j : ℕ, 2 * m + j ≤ k + 2 → ∀ z ∈ caloricUnitCutoffNeighborhood d,
      ‖iteratedFDeriv ℝ j (fun y => timeDerivIter m v (y, z.2)) z.1‖ ≤ M) :
    ∃ P : MvPolynomial (Option (Fin d)) ℝ,
      (MvPolynomial.bind₁ (fun i : Option (Fin d) => i.elim
          (MvPolynomial.X none ^ 2 : MvPolynomial (Option (Fin d)) ℝ)
          fun j => MvPolynomial.X (some j)) P).totalDegree ≤ k ∧
      (∀ z, PDE.parTimeDeriv (fun w => MvPolynomial.eval (fun i => i.elim w.2 w.1) P) z =
        ∑ i, PDE.euclideanCoordSecondDeriv i i
          (fun y => MvPolynomial.eval (fun i => i.elim z.2 y) P) z.1) ∧
      ∀ s, 0 < s → s ≤ 1 / 2 → ∀ z ∈ parabolicCylinder d s,
        |v z - MvPolynomial.eval (fun i => i.elim z.2 z.1) P| ≤ ((k : ℝ) + 2) * M * s ^ (k + 1) :=
  ⟨parabolicTaylorPoly v k, parabolicTaylorPoly_degree_le v k,
    parabolicTaylorPoly_caloric hv hcal hM,
    fun _ hs hs2 _ hz => abs_sub_parabolicTaylorPoly_le hv hM hs hs2 hz⟩

end CaloricTaylor

end QSH
