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
`C M s^{k+1}`, where `M` bounds the derivatives of `v` of order at most `k + 1`.

The polynomial is the parabolic Taylor polynomial
`P(x, t) = ∑_{2m ≤ k} (tᵐ/m!) π_{k-2m} g_m(x)`, where `g_m = ∂ₜᵐ v(·, 0)` and `π_j` is the spatial
Taylor polynomial of degree `j` at `0` (`PDE.taylorPoly`).

* **Spatial part.** The iterated derivatives of a smooth function are symmetric
  (`isSymm_iteratedFDeriv_of_contDiffOn`, from the symmetry of the iterated coordinate derivatives
  `PDE.iteratedCoordDeriv_comp_perm`), and `Δ π_{j+2} g = π_j Δg`
  (`laplacian_eval_taylorPoly_add_two`, the computation of `TaylorHarmonic` without the harmonic
  hypothesis).
* **Time derivatives.** `∂ₜ` commutes with the spatial Laplacian on an open set where the function
  is smooth (`parTimeDeriv_spaceLaplacian`), so for a caloric function `Δ ∂ₜᵐ v = ∂ₜᵐ⁺¹ v`
  (`spaceLaplacian_timeDerivIter_of_caloric`), that is `Δ g_m = g_{m+1}`.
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

/-- **For a caloric function, `Δ ∂ₜᵐ v = ∂ₜᵐ⁺¹ v`.** -/
theorem spaceLaplacian_timeDerivIter_of_caloric (hN : IsOpen N) {F : Vec d × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) (hcal : ∀ z ∈ N, PDE.parTimeDeriv F z = spaceLaplacian F z)
    (m : ℕ) : EqOn (spaceLaplacian (timeDerivIter m F)) (timeDerivIter (m + 1) F) N := by
  intro z hz
  rw [spaceLaplacian_timeDerivIter hN m hF hz]
  exact timeDerivIter_eqOn hN m (fun w hw => (hcal w hw).symm) hz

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

/-! ## Caloricity of the parabolic Taylor polynomial -/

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

/-- **`Δ π_{k-2m} g_m = π_{k-2m-2} g_{m+1}`** for a caloric function, when `2(m + 1) ≤ k`. -/
theorem laplacian_eval_spaceCoeffPoly {v : Vec d × ℝ → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (caloricUnitCutoffNeighborhood d))
    (hcal : ∀ z ∈ caloricUnitCutoffNeighborhood d, PDE.parTimeDeriv v z = spaceLaplacian v z)
    {k m : ℕ} (hm : 2 * (m + 1) ≤ k) (x : Vec d) :
    PDE.euclideanCoordLaplacian (fun y => MvPolynomial.eval y (spaceCoeffPoly v k m)) x =
      MvPolynomial.eval x (spaceCoeffPoly v k (m + 1)) := by
  have hk : k - 2 * m = k - 2 * (m + 1) + 2 := by omega
  have hL : PDE.euclideanCoordLaplacian (timeCoeff v m) =ᶠ[𝓝 0] timeCoeff v (m + 1) := by
    filter_upwards [(isOpen_centredBall (9 / 16 : ℝ)).mem_nhds zero_mem_ball_nine_sixteenths]
      with y hy
    have hyN : (y, (0 : ℝ)) ∈ caloricUnitCutoffNeighborhood d := ⟨hy, by norm_num, by norm_num⟩
    exact spaceLaplacian_timeDerivIter_of_caloric (isOpen_caloricUnitCutoffNeighborhood d) hv
      hcal m hyN
  unfold spaceCoeffPoly
  rw [hk, laplacian_eval_taylorPoly_add_two (isOpen_centredBall _) (timeCoeff_contDiffOn hv m)
    zero_mem_ball_nine_sixteenths, taylorPoly_congr hL]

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

/-- **The parabolic Taylor polynomial of a caloric function is caloric.** -/
theorem parabolicTaylorPoly_caloric {v : Vec d × ℝ → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (caloricUnitCutoffNeighborhood d))
    (hcal : ∀ z ∈ caloricUnitCutoffNeighborhood d, PDE.parTimeDeriv v z = spaceLaplacian v z)
    (k : ℕ) (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun w => MvPolynomial.eval (fun i => i.elim w.2 w.1)
        (parabolicTaylorPoly v k)) z =
      ∑ i, PDE.euclideanCoordSecondDeriv i i
        (fun y => MvPolynomial.eval (fun i => i.elim z.2 y) (parabolicTaylorPoly v k)) z.1 := by
  set n := k / 2 with hn
  set Q : ℕ → Vec d → ℝ := fun m y => MvPolynomial.eval y (spaceCoeffPoly v k m) with hQ
  have hF : (fun w : Vec d × ℝ => MvPolynomial.eval (fun i => i.elim w.2 w.1)
      (parabolicTaylorPoly v k)) =
      fun w => ∑ m ∈ Finset.range (n + 1), (m.factorial : ℝ)⁻¹ * w.2 ^ m * Q m w.1 :=
    funext fun w => eval_parabolicTaylorPoly v k w.1 w.2
  have hFc : ContDiff ℝ 1
      (fun w : Vec d × ℝ => ∑ m ∈ Finset.range (n + 1), (m.factorial : ℝ)⁻¹ * w.2 ^ m * Q m w.1) :=
    ContDiff.sum fun m _ => (contDiff_const.mul (contDiff_snd.pow m)).mul
      ((PDE.contDiff_eval_mvPolynomial _).comp contDiff_fst)
  have hG : (fun y => MvPolynomial.eval (fun i => i.elim z.2 y) (parabolicTaylorPoly v k)) =
      fun y => ∑ m ∈ Finset.range (n + 1), ((m.factorial : ℝ)⁻¹ * z.2 ^ m) * Q m y :=
    funext fun y => eval_parabolicTaylorPoly v k y z.2
  have hd : HasDerivAt (fun r : ℝ => ∑ m ∈ Finset.range (n + 1),
      (m.factorial : ℝ)⁻¹ * r ^ m * Q m z.1)
      (∑ m ∈ Finset.range (n + 1), (m.factorial : ℝ)⁻¹ * ((m : ℝ) * z.2 ^ (m - 1)) * Q m z.1)
      z.2 :=
    HasDerivAt.fun_sum fun m _ => ((hasDerivAt_pow m z.2).const_mul _).mul_const _
  change _ = PDE.euclideanCoordLaplacian
    (fun y => MvPolynomial.eval (fun i => i.elim z.2 y) (parabolicTaylorPoly v k)) z.1
  rw [hF, parTimeDeriv_eq_deriv_slice hFc z, hG,
    laplacian_sum_const_mul _ _ (fun m => PDE.contDiff_eval_mvPolynomial _) z.1]
  refine hd.deriv.trans ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ,
    laplacian_eval_spaceCoeffPoly_top hv (by omega) z.1]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : 2 * (m + 1) ≤ k := by have := Finset.mem_range.mp hm; omega
  rw [laplacian_eval_spaceCoeffPoly hv hcal hm' z.1, Nat.add_sub_cancel, Nat.factorial_succ]
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  rfl

end CaloricTaylor

end QSH
