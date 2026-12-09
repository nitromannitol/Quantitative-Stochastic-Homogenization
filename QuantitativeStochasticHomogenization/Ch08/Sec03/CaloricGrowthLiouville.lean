import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricGrowth
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing
import PDEFoundation.Monotonicity.Core.TaylorPoly

/-!
# (8.31): growth below `k + 1` implies a caloric polynomial

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, (8.31) and Exercise 8.10 (AKM.txt 19642–19650, 19722–19735): "Show that (8.31) is a
consequence of (8.30)". For a constant symmetric matrix `A` with `1 ≤ A ≤ Λ`, every element of the
growth space `A_k(Q_∞)` (`caloricGrowthSpace`) agrees almost everywhere on `Q_∞` with an
`A`-caloric polynomial of parabolic degree at most `k` (`exists_caloricPoly_ae_of_caloricGrowthSpace`).
With `caloricPolys_subset_caloricGrowthSpace` this is the equality (8.31).

The interior estimate (8.30) at every order, on every cylinder `Q_R`, is the input
`caloricInteriorDerivative_statement` (taken as a hypothesis; the book cites it from
[53, Sect. 2.3.3.c]). It is stated for the smooth representative `v` of a caloric `u` on the open
cylinder `B_{R/2} × (-(R/2)², 0)`, which solves the equation pointwise (the book takes caloric
functions to be classical solutions), with the derivatives `∇ᵏ∂ₜˡ v` written as iterated
derivatives in the directions `e_i = (eᵢ, 0)` and `e_t = (0, 1)` (`spaceTimeBasis`), of parabolic
weight `k + 2l` (`parabolicWeight`).

The argument from (8.30), the one the exercise asks for:

1. the representatives on `Q_{R/2}` agree with each other where they overlap (continuous functions
   equal almost everywhere on an open set);
2. a derivative of parabolic weight `w ≥ k + 1` at a point is bounded, by (8.30) on `Q_R` with
   `R → ∞`, by `C R^{-w} ‖u‖_{L̲¹(Q_R)} ≤ C R^{-(k+1)} ‖u‖_{L̲²(Q_R)} → 0`; so it vanishes;
3. Taylor's formula of order `k` along segments from `z₀ = (0, -1/8)`: the remainder is a
   derivative of order `k + 1`, of weight at least `k + 1`, and in the Taylor terms the
   coefficients of weight above `k` vanish; so the representative is the polynomial
   `parabolicTaylorPoly`, of parabolic degree at most `k`, the same for every `R ≥ 1`;
4. the polynomial is caloric at every point of `Q_∞` with `t < 0`, hence everywhere (its caloric
   residual is a polynomial vanishing on a half-space, `evalSpaceTime_eq_zero_of_neg`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Space-time directions and parabolic weights -/

/-- The space-time directions: `e_t = (0, 1)` for `none`, `eᵢ = (eᵢ, 0)` for `some i`. -/
def spaceTimeBasis : Option (Fin d) → Vec d × ℝ
  | none => ((0 : Vec d), 1)
  | some i => (PDE.basisVec i, 0)

/-- The space-time coordinates: `t` for `none`, `xᵢ` for `some i` (the variables of
`evalSpaceTime`). -/
def spaceTimeCoord (i : Option (Fin d)) (z : Vec d × ℝ) : ℝ :=
  i.elim z.2 z.1

/-- The parabolic weight `k + 2l` of a list of directions with `k` spatial and `l` time
directions. -/
def parabolicWeight {m : ℕ} (ι : Fin m → Option (Fin d)) : ℕ :=
  ∑ l, (ι l).elim 2 (fun _ => 1)

/-- The open cylinder `B_r × (-r², 0)`. -/
def openParabolicCylinder (d : ℕ) (r : ℝ) : Set (Vec d × ℝ) :=
  Metric.ball (0 : Vec d) r ×ˢ Ioo (-r ^ 2) 0

theorem le_parabolicWeight {m : ℕ} (ι : Fin m → Option (Fin d)) : m ≤ parabolicWeight ι := by
  unfold parabolicWeight
  calc m = ∑ _l : Fin m, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun l _ => by rcases ι l with _ | i <;> simp

theorem spaceTimeCoord_sub (i : Option (Fin d)) (z z' : Vec d × ℝ) :
    spaceTimeCoord i (z - z') = spaceTimeCoord i z - spaceTimeCoord i z' := by
  cases i <;> rfl

theorem sum_spaceTimeCoord_smul (z : Vec d × ℝ) :
    ∑ i, spaceTimeCoord i z • spaceTimeBasis i = z := by
  rw [Fintype.sum_option]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, spaceTimeCoord, spaceTimeBasis,
      Option.elim, smul_zero, zero_add]
    exact (PDE.vec_eq_sum_basisVec z.1).symm
  · simp [spaceTimeCoord, spaceTimeBasis, Prod.snd_sum]

/-- A continuous `m`-linear form on `ℝ^d × ℝ` at the diagonal `(h, …, h)`, expanded in the
space-time directions. -/
theorem continuousMultilinearMap_apply_diag_eq_sum {m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec d × ℝ) ℝ) (h : Vec d × ℝ) :
    L (fun _ => h) = ∑ ι : Fin m → Option (Fin d),
      L (fun l => spaceTimeBasis (ι l)) * ∏ l, spaceTimeCoord (ι l) h := by
  classical
  have hx : (fun _ : Fin m => h) = fun _ => ∑ a, spaceTimeCoord a h • spaceTimeBasis a := by
    funext _
    exact (sum_spaceTimeCoord_smul h).symm
  have hs := L.toMultilinearMap.map_sum
    (g := fun (_ : Fin m) (a : Option (Fin d)) => spaceTimeCoord a h • spaceTimeBasis a)
  simp only [ContinuousMultilinearMap.coe_coe] at hs
  rw [hx, hs]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have := L.toMultilinearMap.map_smul_univ (fun l => spaceTimeCoord (ι l) h)
    (fun l => spaceTimeBasis (ι l))
  simp only [ContinuousMultilinearMap.coe_coe] at this
  rw [this, smul_eq_mul, mul_comm]

/-! ### Taylor's formula along a segment -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of `s ↦ f(z₀ + s h)` are the iterated derivatives of `f` at the diagonal. -/
theorem iteratedDeriv_add_smul {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (z₀ h : E) (j : ℕ) :
    ∀ t : ℝ, z₀ + t • h ∈ U →
      iteratedDeriv j (fun s : ℝ => f (z₀ + s • h)) t =
        iteratedFDeriv ℝ j f (z₀ + t • h) (fun _ => h) := by
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t ht
    have hI : IsOpen {s : ℝ | z₀ + s • h ∈ U} :=
      hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have heq : iteratedDeriv j (fun s : ℝ => f (z₀ + s • h)) =ᶠ[𝓝 t]
        fun s => iteratedFDeriv ℝ j f (z₀ + s • h) (fun _ => h) := by
      filter_upwards [hI.mem_nhds ht] with s hs using ih s hs
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) f (z₀ + t • h) := hf.contDiffAt (hU.mem_nhds ht)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (z₀ + t • h) :=
      hcd.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)
    have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ
      (fun _ => h)).hasFDerivAt.comp (z₀ + t • h) hdiff.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => z₀ + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add z₀
    have h3 := h1.comp_hasDerivAt t h2
    have h4 : deriv (fun s : ℝ => iteratedFDeriv ℝ j f (z₀ + s • h) (fun _ => h)) t =
        fderiv ℝ (iteratedFDeriv ℝ j f) (z₀ + t • h) h (fun _ => h) := h3.deriv
    rw [h4]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (fun _ : Fin (j + 1) => h)).symm

/-- **Taylor's formula with Lagrange remainder** along the segment `s ↦ z₀ + s h`, `s ∈ [0, 1]`. -/
theorem taylor_add_smul {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {z₀ h : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • h ∈ U) (k : ℕ) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1,
      f (z₀ + h) = (∑ j ∈ Finset.range (k + 1),
          ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z₀ (fun _ => h))) +
        iteratedFDeriv ℝ (k + 1) f (z₀ + ξ • h) (fun _ => h) / ((k + 1).factorial : ℝ) := by
  have hI : IsOpen {s : ℝ | z₀ + s • h ∈ U} :=
    hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hsub : uIcc (0 : ℝ) 1 ⊆ {s : ℝ | z₀ + s • h ∈ U} := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact hseg s hs
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => f (z₀ + s • h)) {s : ℝ | z₀ + s • h ∈ U} :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (fun _ hs => hs)
  have hg' : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun s : ℝ => f (z₀ + s • h))
      (uIcc 0 1) :=
    (hg.of_le (by exact_mod_cast le_top)).mono hsub
  obtain ⟨ξ, hξ, hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := k) (x₀ := 0) (x := 1)
    (f := fun s : ℝ => f (z₀ + s • h)) zero_ne_one hg'
  have hξ' : ξ ∈ Ioo (0 : ℝ) 1 := by
    rwa [uIoo_of_le zero_le_one] at hξ
  have hξU : z₀ + ξ • h ∈ U := hseg ξ (Ioo_subset_Icc_self hξ')
  refine ⟨ξ, hξ', ?_⟩
  rw [taylor_within_apply] at hT
  have h0 : z₀ + (0 : ℝ) • h ∈ U := hseg 0 ⟨le_rfl, zero_le_one⟩
  have hsum : ∀ j ∈ Finset.range (k + 1),
      (((j.factorial : ℝ)⁻¹ * (1 - 0) ^ j) • iteratedDerivWithin j (fun s : ℝ => f (z₀ + s • h))
        (uIcc 0 1) 0) = (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z₀ (fun _ => h) := by
    intro j _
    have hc : ContDiffAt ℝ (j : WithTop ℕ∞) (fun s : ℝ => f (z₀ + s • h)) 0 :=
      (hg.of_le (by exact_mod_cast le_top)).contDiffAt (hI.mem_nhds h0)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one) hc (by simp),
      iteratedDeriv_add_smul hU hf z₀ h j 0 h0]
    simp
  rw [Finset.sum_congr rfl hsum] at hT
  simp only [sub_zero, one_pow, mul_one] at hT
  rw [iteratedDeriv_add_smul hU hf z₀ h (k + 1) ξ hξU] at hT
  linarith [hT, show f (z₀ + (1 : ℝ) • h) = f (z₀ + h) by simp]

end Taylor

/-! ### The parabolic Taylor polynomial -/

/-- The Taylor polynomial of order `k` of `f` at `z₀`, keeping the terms of parabolic weight at
most `k`: `∑_{j ≤ k} ∑_{ι, weight ι ≤ k} (j!)⁻¹ Dʲf(z₀)(e_ι) ∏ₗ (z_{ι l} - z₀_{ι l})`. -/
def parabolicTaylorPoly (f : Vec d × ℝ → ℝ) (z₀ : Vec d × ℝ) (k : ℕ) :
    MvPolynomial (Option (Fin d)) ℝ :=
  ∑ j ∈ Finset.range (k + 1), ∑ ι ∈ (Finset.univ : Finset (Fin j → Option (Fin d))).filter
      (fun ι => parabolicWeight ι ≤ k),
    MvPolynomial.C ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z₀ (fun l => spaceTimeBasis (ι l))) *
      ∏ l, (MvPolynomial.X (ι l) - MvPolynomial.C (spaceTimeCoord (ι l) z₀))

theorem evalSpaceTime_parabolicTaylorPoly (f : Vec d × ℝ → ℝ) (z₀ : Vec d × ℝ) (k : ℕ)
    (z : Vec d × ℝ) :
    evalSpaceTime (parabolicTaylorPoly f z₀ k) z =
      ∑ j ∈ Finset.range (k + 1), ∑ ι ∈ (Finset.univ : Finset (Fin j → Option (Fin d))).filter
          (fun ι => parabolicWeight ι ≤ k),
        (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z₀ (fun l => spaceTimeBasis (ι l)) *
          ∏ l, (spaceTimeCoord (ι l) z - spaceTimeCoord (ι l) z₀) := by
  simp only [evalSpaceTime, parabolicTaylorPoly, map_sum, map_mul, map_prod, map_sub,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  rfl

theorem parabolicDegree_parabolicTaylorPoly_le (f : Vec d × ℝ → ℝ) (z₀ : Vec d × ℝ) (k : ℕ) :
    parabolicDegree (parabolicTaylorPoly f z₀ k) ≤ k := by
  unfold parabolicDegree parabolicTaylorPoly
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun ι hι => ?_
  have hw := (Finset.mem_filter.1 hι).2
  rw [map_mul, MvPolynomial.bind₁_C_right, map_prod]
  have hl : ∀ i : Option (Fin d), ∀ a : ℝ,
      (MvPolynomial.bind₁ (parabolicSubstitution d) (MvPolynomial.X i - MvPolynomial.C a)).totalDegree
        ≤ i.elim 2 (fun _ => 1) := by
    intro i a
    rw [map_sub, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_C_right]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    cases i with
    | none => simp [parabolicSubstitution, MvPolynomial.totalDegree_X_pow]
    | some i => simp [parabolicSubstitution, MvPolynomial.totalDegree_X]
  calc _ ≤ (MvPolynomial.C ((j.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ j f z₀ (fun l => spaceTimeBasis (ι l)))).totalDegree +
        (∏ l, MvPolynomial.bind₁ (parabolicSubstitution d)
          (MvPolynomial.X (ι l) - MvPolynomial.C (spaceTimeCoord (ι l) z₀))).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ l, (MvPolynomial.bind₁ (parabolicSubstitution d)
          (MvPolynomial.X (ι l) - MvPolynomial.C (spaceTimeCoord (ι l) z₀))).totalDegree :=
        add_le_add (MvPolynomial.totalDegree_C _).le (MvPolynomial.totalDegree_finsetProd _ _)
    _ ≤ ∑ l, (ι l).elim 2 (fun _ => 1) := by
        rw [zero_add]
        exact Finset.sum_le_sum fun l _ => hl _ _
    _ ≤ k := hw

/-- **A smooth function whose derivatives of parabolic weight above `k` vanish is a polynomial of
parabolic degree at most `k`**: on a convex open set `U ∋ z₀`, `f` is its parabolic Taylor
polynomial at `z₀` (Taylor's formula of order `k`; the remainder has order `k + 1`, hence weight
at least `k + 1`). -/
theorem eq_evalSpaceTime_parabolicTaylorPoly {U : Set (Vec d × ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {f : Vec d × ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {z₀ : Vec d × ℝ}
    (hz₀ : z₀ ∈ U) {k : ℕ}
    (hzero : ∀ (m : ℕ) (ι : Fin m → Option (Fin d)), k + 1 ≤ parabolicWeight ι →
      ∀ z ∈ U, iteratedFDeriv ℝ m f z (fun l => spaceTimeBasis (ι l)) = 0) :
    ∀ z ∈ U, f z = evalSpaceTime (parabolicTaylorPoly f z₀ k) z := by
  intro z hz
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (z - z₀) ∈ U := fun t ht =>
    hUc.add_smul_sub_mem hz₀ hz ht
  obtain ⟨ξ, hξ, hT⟩ := taylor_add_smul hU hf hseg k
  have hξU := hseg ξ (Ioo_subset_Icc_self hξ)
  have hrem : iteratedFDeriv ℝ (k + 1) f (z₀ + ξ • (z - z₀)) (fun _ => z - z₀) = 0 := by
    rw [continuousMultilinearMap_apply_diag_eq_sum]
    exact Finset.sum_eq_zero fun ι _ => by
      rw [hzero (k + 1) ι (le_parabolicWeight ι) _ hξU, zero_mul]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z₀ (fun _ => z - z₀) =
        ∑ ι ∈ (Finset.univ : Finset (Fin j → Option (Fin d))).filter
          (fun ι => parabolicWeight ι ≤ k),
        (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z₀ (fun l => spaceTimeBasis (ι l)) *
          ∏ l, (spaceTimeCoord (ι l) z - spaceTimeCoord (ι l) z₀) := by
    intro j _
    rw [continuousMultilinearMap_apply_diag_eq_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ι _ => ?_
    split_ifs with hι
    · simp_rw [spaceTimeCoord_sub]
      ring
    · rw [hzero j ι (by omega) z₀ hz₀]
      ring
  have hz' : z₀ + (z - z₀) = z := by abel
  rw [hz'] at hT
  rw [hT, hrem, zero_div, add_zero, evalSpaceTime_parabolicTaylorPoly, Finset.sum_congr rfl hterm]

/-! ### Two facts used in the proof -/

/-- The caloric residual at `z` only depends on the function near `z`. -/
theorem caloricResidual_congr_of_eventuallyEq {A : Mat d} {f g : Vec d × ℝ → ℝ}
    {z : Vec d × ℝ} (h : f =ᶠ[𝓝 z] g) : caloricResidual A f z = caloricResidual A g z := by
  unfold caloricResidual
  have ht : PDE.parTimeDeriv f z = PDE.parTimeDeriv g z := by
    unfold PDE.parTimeDeriv
    rw [h.fderiv_eq]
  have hs : (fun y => f (y, z.2)) =ᶠ[𝓝 z.1] (fun y => g (y, z.2)) :=
    h.comp_tendsto ((by fun_prop : Continuous fun y : Vec d => (y, z.2)).tendsto z.1)
  have hsec : ∀ i j, PDE.euclideanCoordSecondDeriv i j (fun y => f (y, z.2)) z.1 =
      PDE.euclideanCoordSecondDeriv i j (fun y => g (y, z.2)) z.1 := by
    intro i j
    have h1 : PDE.euclideanCoordDeriv i (fun y => f (y, z.2)) =ᶠ[𝓝 z.1]
        PDE.euclideanCoordDeriv i (fun y => g (y, z.2)) := by
      filter_upwards [hs.eventuallyEq_nhds] with y hy
      show fderiv ℝ _ y (PDE.basisVec i) = fderiv ℝ _ y (PDE.basisVec i)
      rw [hy.fderiv_eq]
    show fderiv ℝ (PDE.euclideanCoordDeriv i (fun y => f (y, z.2))) z.1 (PDE.basisVec j) =
      fderiv ℝ (PDE.euclideanCoordDeriv i (fun y => g (y, z.2))) z.1 (PDE.basisVec j)
    rw [h1.fderiv_eq]
  rw [ht]
  simp only [hsec]

/-- A space-time polynomial vanishing at every point with `t < 0` vanishes everywhere: for fixed
`x`, `t ↦ P(t, x)` is a polynomial in one variable with infinitely many roots. -/
theorem evalSpaceTime_eq_zero_of_neg {Q : MvPolynomial (Option (Fin d)) ℝ}
    (h : ∀ z : Vec d × ℝ, z.2 < 0 → evalSpaceTime Q z = 0) (z : Vec d × ℝ) :
    evalSpaceTime Q z = 0 := by
  classical
  set g : Option (Fin d) → Polynomial ℝ :=
    fun i => i.elim Polynomial.X (fun j => Polynomial.C (z.1 j)) with hg
  have key : ∀ τ : ℝ, Polynomial.eval τ (MvPolynomial.eval₂ Polynomial.C g Q) =
      evalSpaceTime Q (z.1, τ) := by
    intro τ
    have h1 := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom τ) Polynomial.C g Q
    rw [Polynomial.coe_evalRingHom] at h1
    rw [h1]
    have h2 : (Polynomial.evalRingHom τ).comp Polynomial.C = RingHom.id ℝ := by
      ext a
      simp
    have h3 : (Polynomial.eval τ ∘ g) = fun i => i.elim τ z.1 := by
      funext i
      cases i <;> simp [hg]
    rw [h2, h3]
    rfl
  have hp : MvPolynomial.eval₂ Polynomial.C g Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Iio_infinite (0 : ℝ)).mono ?_)
    intro τ hτ
    show Polynomial.IsRoot _ τ
    rw [Polynomial.IsRoot.def, key]
    exact h (z.1, τ) hτ
  have := key z.2
  rw [hp, Polynomial.eval_zero] at this
  exact this.symm

/-- `‖u‖_{L̲¹(V)} ≤ ‖u‖_{L̲²(V)}` (Cauchy–Schwarz). The averages exist: `u ∈ L²(V)`, `|V| < ∞`. -/
theorem setAverage_abs_le_scalarRms {V : Set (Vec d × ℝ)} (hVt : volume V ≠ ⊤)
    {u : Vec d × ℝ → ℝ} (hu : MemLp u 2 (volume.restrict V)) :
    ⨍ z in V, |u z| ≤ scalarRms volume V u := by
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVt
  unfold scalarRms
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  set a := volume.real V with ha
  have ha0 : 0 ≤ a := measureReal_nonneg
  have h1 := abs_integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict V) hu.abs
    (memLp_const (1 : ℝ))
  simp only [Pi.abs_apply, mul_one, one_pow, sq_abs, setIntegral_const, smul_eq_mul] at h1
  rw [← ha] at h1
  set J := ∫ z in V, |u z| with hJ
  set I := ∫ z in V, u z ^ 2 with hI
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hJ2 : J ^ 2 ≤ I * a := by
    have h2 : J ≤ Real.sqrt I * Real.sqrt a := (le_abs_self _).trans h1
    calc J ^ 2 ≤ (Real.sqrt I * Real.sqrt a) ^ 2 := pow_le_pow_left₀ hJ0 h2 2
      _ = I * a := by rw [mul_pow, Real.sq_sqrt hI0, Real.sq_sqrt ha0]
  have hinv : a⁻¹ ^ 2 * a = a⁻¹ := by
    rcases eq_or_ne a 0 with h | h
    · simp [h]
    · field_simp
  have hx0 : 0 ≤ a⁻¹ * J := mul_nonneg (inv_nonneg.2 ha0) hJ0
  have hsq : (a⁻¹ * J) ^ 2 ≤ a⁻¹ * I := by
    calc (a⁻¹ * J) ^ 2 = a⁻¹ ^ 2 * J ^ 2 := by ring
      _ ≤ a⁻¹ ^ 2 * (I * a) := mul_le_mul_of_nonneg_left hJ2 (by positivity)
      _ = (a⁻¹ ^ 2 * a) * I := by ring
      _ = a⁻¹ * I := by rw [hinv]
  calc a⁻¹ * J = Real.sqrt ((a⁻¹ * J) ^ 2) := (Real.sqrt_sq hx0).symm
    _ ≤ Real.sqrt (a⁻¹ * I) := Real.sqrt_le_sqrt hsq

/-! ### (8.30) at every order, and (8.31) -/

/-- **The interior estimate (8.30) at every order**, for a constant symmetric matrix `A` with
`1 ≤ A ≤ Λ` (AKM.txt 19613–19620; the book cites [53, Sect. 2.3.3.c]): there are constants `C m`
such that for every `R > 0` and every `A`-caloric `u` on `Q_R`, the smooth representative `v` of
`u` on the open cylinder `B_{R/2} × (-(R/2)², 0)` solves the equation pointwise there and
`|∇ᵏ∂ₜˡ v| ≤ C R^{-(k+2l)} ‖u‖_{L̲¹(Q_R)}`: each derivative of order `m` in the directions
`e_i = (eᵢ, 0)`, `e_t = (0, 1)` is bounded by `C m R^{-w} ⨍_{Q_R} |u|`, `w` its parabolic weight.
The average exists: `u ∈ L²(Q_R)` (`IsCaloricCylinder`). -/
def caloricInteriorDerivative_statement (d : ℕ) : Prop :=
  ∀ (Λ : ℝ) (A : Mat d) (hA : A.transpose = A) (hA0 : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hA1 : ∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ),
  ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ R : ℝ, 0 < R → ∀ u : Vec d × ℝ → ℝ,
    IsCaloricCylinder (constantCoefficientField (Λ := Λ) A hA hA0 hA1) R u →
    ∃ v : Vec d × ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (openParabolicCylinder d (R / 2)) ∧
      (∀ᵐ z ∂(volume.restrict (openParabolicCylinder d (R / 2))), v z = u z) ∧
      (∀ z ∈ openParabolicCylinder d (R / 2), caloricResidual A v z = 0) ∧
      ∀ (m : ℕ) (ι : Fin m → Option (Fin d)), ∀ z ∈ openParabolicCylinder d (R / 2),
        |iteratedFDeriv ℝ m v z (fun l => spaceTimeBasis (ι l))| ≤
          C m / R ^ parabolicWeight ι * ⨍ y in parabolicCylinder d R, |u y|

/-- **(8.31), the inclusion `A_k(Q_∞) ⊆ Ā_k`** (Exercise 8.10, from (8.30)): for a constant
symmetric matrix `A` with `1 ≤ A ≤ Λ`, an `A`-caloric function on `Q_∞` with
`r^{-(k+1)} ‖u‖_{L̲²(Q_r)} → 0` agrees almost everywhere on `Q_∞` with an `A`-caloric polynomial of
parabolic degree at most `k`. The input (8.30) at every order is `h830`. -/
theorem exists_caloricPoly_ae_of_caloricGrowthSpace (h830 : caloricInteriorDerivative_statement d)
    {Λ : ℝ} (A : Mat d) (hA : A.transpose = A) (hA0 : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hA1 : ∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) (k : ℕ) {u : Vec d × ℝ → ℝ}
    (hu : u ∈ caloricGrowthSpace (constantCoefficientField (Λ := Λ) A hA hA0 hA1) k) :
    ∃ p ∈ caloricPolys A k, ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), u z = p z := by
  obtain ⟨hcal, hgrow⟩ := hu
  obtain ⟨C, hC, hrep⟩ := h830 Λ A hA hA0 hA1
  have hrep' : ∀ R : ℝ, 0 < R → ∃ v : Vec d × ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v (openParabolicCylinder d (R / 2)) ∧
      (∀ᵐ z ∂(volume.restrict (openParabolicCylinder d (R / 2))), v z = u z) ∧
      (∀ z ∈ openParabolicCylinder d (R / 2), caloricResidual A v z = 0) ∧
      ∀ (m : ℕ) (ι : Fin m → Option (Fin d)), ∀ z ∈ openParabolicCylinder d (R / 2),
        |iteratedFDeriv ℝ m v z (fun l => spaceTimeBasis (ι l))| ≤
          C m / R ^ parabolicWeight ι * ⨍ y in parabolicCylinder d R, |u y| :=
    fun R hR => hrep R hR u (hcal R hR)
  choose V hVs hVae hVres hVb using hrep'
  have hΩo : ∀ r : ℝ, IsOpen (openParabolicCylinder d r) := fun r =>
    Metric.isOpen_ball.prod isOpen_Ioo
  have hΩc : ∀ r : ℝ, Convex ℝ (openParabolicCylinder d r) := fun r =>
    (convex_ball 0 r).prod (convex_Ioo _ _)
  have hΩmono : ∀ {r r' : ℝ}, 0 ≤ r → r ≤ r' →
      openParabolicCylinder d r ⊆ openParabolicCylinder d r' := fun hr hrr' =>
    prod_mono (Metric.ball_subset_ball hrr')
      (Ioo_subset_Ioo_left (neg_le_neg (pow_le_pow_left₀ hr hrr' 2)))
  -- 1. the representatives agree where they overlap
  have hagree : ∀ (R R' : ℝ) (hR : 0 < R) (hR' : 0 < R'), R ≤ R' →
      EqOn (V R hR) (V R' hR') (openParabolicCylinder d (R / 2)) := by
    intro R R' hR hR' hRR'
    have hsub := hΩmono (by positivity) (by linarith : R / 2 ≤ R' / 2)
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d × ℝ))) ?_ (hΩo _)
      (hVs R hR).continuousOn ((hVs R' hR').continuousOn.mono hsub)
    have h1 := hVae R hR
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub (hVae R' hR')
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, hz2]
  have hL2 : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (parabolicCylinder d R)) := by
    intro R hR
    obtain ⟨w, -, hw⟩ := hcal R hR
    exact w.memL2.ae_eq hw
  have hfin : ∀ R : ℝ, 0 < R → volume (parabolicCylinder d R) ≠ ⊤ := fun R hR =>
    (ENNReal.toReal_pos_iff.mp (volume_real_parabolicCylinder_pos hR)).2.ne
  -- 2. the derivatives of parabolic weight above `k` vanish
  have hzero : ∀ (R : ℝ) (hR : 0 < R) (m : ℕ) (ι : Fin m → Option (Fin d)),
      k + 1 ≤ parabolicWeight ι → ∀ z ∈ openParabolicCylinder d (R / 2),
        iteratedFDeriv ℝ m (V R hR) z (fun l => spaceTimeBasis (ι l)) = 0 := by
    intro R hR m ι hι z hz
    have hlim : Tendsto (fun r : ℝ => C m * ((r ^ (k + 1))⁻¹ *
        scalarRms volume (parabolicCylinder d r) u)) atTop (𝓝 0) := by
      simpa using hgrow.const_mul (C m)
    have hb : |iteratedFDeriv ℝ m (V R hR) z (fun l => spaceTimeBasis (ι l))| ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop (max R 1)] with R' hR'
      have hRR' : R ≤ R' := le_trans (le_max_left _ _) hR'
      have h1R' : 1 ≤ R' := le_trans (le_max_right _ _) hR'
      have hR'0 : 0 < R' := lt_of_lt_of_le hR hRR'
      have hev : V R hR =ᶠ[𝓝 z] V R' hR'0 :=
        Filter.eventuallyEq_of_mem ((hΩo _).mem_nhds hz) (hagree R R' hR hR'0 hRR')
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      have hz' : z ∈ openParabolicCylinder d (R' / 2) :=
        hΩmono (by positivity) (by linarith) hz
      refine (hVb R' hR'0 m ι z hz').trans ?_
      have hJ := setAverage_abs_le_scalarRms (hfin R' hR'0) (hL2 R' hR'0)
      have hpow : (R' ^ parabolicWeight ι)⁻¹ ≤ (R' ^ (k + 1))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ h1R' hι)
      have hrms0 : 0 ≤ scalarRms volume (parabolicCylinder d R') u := Real.sqrt_nonneg _
      calc C m / R' ^ parabolicWeight ι * ⨍ y in parabolicCylinder d R', |u y|
          ≤ C m / R' ^ parabolicWeight ι * scalarRms volume (parabolicCylinder d R') u :=
            mul_le_mul_of_nonneg_left hJ (div_nonneg (hC m).le (by positivity))
        _ ≤ C m * ((R' ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d R') u) := by
            rw [div_eq_mul_inv, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hrms0) (hC m).le
    exact abs_nonpos_iff.1 hb
  -- 3. the representatives are one polynomial of parabolic degree at most `k`
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Vec d × ℝ, z₀ = ((0 : Vec d), -(1 / 8)) := ⟨_, rfl⟩
  have hz₀Ω : ∀ R : ℝ, 1 ≤ R → z₀ ∈ openParabolicCylinder d (R / 2) := fun R hR => by
    rw [hz₀]
    exact mk_mem_prod (Metric.mem_ball_self (by linarith)) ⟨by nlinarith, by norm_num⟩
  obtain ⟨P, hP⟩ : ∃ P, P = parabolicTaylorPoly (V 1 one_pos) z₀ k := ⟨_, rfl⟩
  have hPV : ∀ (R : ℝ) (hR : 0 < R), 1 ≤ R →
      ∀ z ∈ openParabolicCylinder d (R / 2), V R hR z = evalSpaceTime P z := by
    intro R hR h1 z hz
    have hev : V R hR =ᶠ[𝓝 z₀] V 1 one_pos := (Filter.eventuallyEq_of_mem
      ((hΩo _).mem_nhds (hz₀Ω 1 le_rfl)) (hagree 1 R one_pos hR h1)).symm
    have hit : ∀ n, iteratedFDeriv ℝ n (V R hR) z₀ = iteratedFDeriv ℝ n (V 1 one_pos) z₀ :=
      fun n => (hev.iteratedFDeriv ℝ n).eq_of_nhds
    have htay : parabolicTaylorPoly (V R hR) z₀ k = P := by
      rw [hP]
      unfold parabolicTaylorPoly
      simp only [hit]
    rw [← htay]
    exact eq_evalSpaceTime_parabolicTaylorPoly (hΩo _) (hΩc _) (hVs R hR) (hz₀Ω R h1)
      (hzero R hR) z hz
  refine ⟨evalSpaceTime P, ⟨⟨P, hP ▸ parabolicDegree_parabolicTaylorPoly_le _ _ _,
    fun z => rfl⟩, ?_⟩, ?_⟩
  · -- 4. the polynomial is caloric
    have hneg : ∀ z : Vec d × ℝ, z.2 < 0 → caloricResidual A (evalSpaceTime P) z = 0 := by
      intro z hz
      obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2 * (‖z.1‖ + |z.2| + 1) := ⟨_, rfl⟩
      have hb : R / 2 = ‖z.1‖ + |z.2| + 1 := by rw [hRdef]; ring
      have hR1 : 1 ≤ R := by
        rw [hRdef]
        linarith [norm_nonneg z.1, abs_nonneg z.2]
      have hR : 0 < R := by linarith
      have hzΩ : z ∈ openParabolicCylinder d (R / 2) := by
        refine ⟨mem_ball_zero_iff.2 ?_, ?_, hz⟩
        · rw [hb]
          linarith [abs_nonneg z.2]
        · rw [hb]
          nlinarith [norm_nonneg z.1, abs_nonneg z.2, neg_abs_le z.2]
      have hev : evalSpaceTime P =ᶠ[𝓝 z] V R hR := Filter.eventuallyEq_of_mem
        ((hΩo _).mem_nhds hzΩ) fun y hy => (hPV R hR hR1 y hy).symm
      rw [caloricResidual_congr_of_eventuallyEq hev]
      exact hVres R hR z hzΩ
    obtain ⟨Q, hQdef⟩ : ∃ Q : MvPolynomial (Option (Fin d)) ℝ,
        Q = MvPolynomial.pderiv none P - ∑ i, ∑ j, MvPolynomial.C (A i j) *
          MvPolynomial.pderiv (some j) (MvPolynomial.pderiv (some i) P) := ⟨_, rfl⟩
    have hQ : ∀ z, caloricResidual A (evalSpaceTime P) z = evalSpaceTime Q z := by
      intro z
      unfold caloricResidual
      simp_rw [parTimeDeriv_evalSpaceTime, euclideanCoordSecondDeriv_evalSpaceTime]
      simp [hQdef, evalSpaceTime]
    intro z
    rw [hQ]
    exact evalSpaceTime_eq_zero_of_neg (fun y hy => by rw [← hQ]; exact hneg y hy) z
  · -- almost everywhere on `Q_∞`
    have hnull : volume ((univ : Set (Vec d)) ×ˢ ({0} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hcov : infiniteParabolicCylinder d ⊆
        (⋃ n : ℕ, openParabolicCylinder d ((n : ℝ) + 1)) ∪ (univ ×ˢ {0}) := by
      rintro ⟨x, t⟩ ⟨-, ht⟩
      rcases (show t ≤ 0 from ht).lt_or_eq with h | h
      · left
        obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ + |t|)
        have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
        refine mem_iUnion.2 ⟨n, mem_ball_zero_iff.2 ?_, ?_, h⟩
        · linarith [abs_nonneg t]
        · nlinarith [norm_nonneg x, abs_nonneg t, neg_abs_le t]
      · right
        exact ⟨mem_univ _, h⟩
    refine ae_restrict_of_ae_restrict_of_subset hcov ?_
    rw [ae_restrict_union_iff, ae_restrict_iUnion_iff]
    refine ⟨fun n => ?_, ?_⟩
    · have hR : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have hR1 : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
        have := n.cast_nonneg (α := ℝ)
        linarith
      have he : 2 * ((n : ℝ) + 1) / 2 = (n : ℝ) + 1 := by ring
      have h1 := hVae _ hR
      rw [he] at h1
      filter_upwards [h1, ae_restrict_mem (hΩo _).measurableSet] with z hz hzm
      rw [← hz]
      exact hPV _ hR hR1 z (by rw [he]; exact hzm)
    · rw [Measure.restrict_eq_zero.2 hnull]
      simp

end QSH
