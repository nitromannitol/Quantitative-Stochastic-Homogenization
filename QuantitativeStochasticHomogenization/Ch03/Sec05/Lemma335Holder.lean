import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335Taylor

/-!
# Taylor remainders with a Hölder seminorm (step 35.1 of Lemma 3.35)

The proof of Lemma 3.35 (AKM 7849-7853) uses `‖q − g‖_{L^∞(B_s ∩ ∂H_e)} ⩽ C s^{k+γ}[∇^k g]` for
the degree-`k` Taylor polynomial of `g` at `0`, and the extension `Ext(g)` (AKM 7856-7860) needs
the same for the first derivatives. For `g` of class `C^k` (`k ≥ 1`) and a point `p` whose segment
`[0, p]` lies in a set `S` where `|∇^k g(x) − ∇^k g(y)| ≤ H |x − y|^γ` (Frobenius norm of the
coordinate derivatives, as in `iteratedHolderSeminorm`):

* `|g(p) − T(p)| ≤ H |p|^{k+γ}/k!` (`abs_sub_taylorPoly_le`),
* `|D(g − T)(p) w| ≤ H |p|^{k−1+γ} |w|/(k−1)!` (`abs_fderiv_sub_taylorPoly_le`),

with `T = PDE.taylorPoly g k`, by Taylor's formula with Lagrange remainder along the ray
`s ↦ s p` (`taylor_ray_of_contDiff`). The derivative of `T` uses the symmetry of the iterated
derivatives of a `C^n` function (`isSymm_iteratedFDeriv_of_contDiff`, from the symmetry of second
derivatives and the generation of the permutations by adjacent transpositions).
-/

open Set Filter Topology MvPolynomial

noncomputable section

namespace QSH

variable {d : ℕ}

open TaylorHarmonic

/-! ## Symmetry of the iterated derivatives of a `C^n` function -/

/-- The iterated derivatives of order `j ≤ n` of a `C^n` function are symmetric. -/
theorem isSymm_iteratedFDeriv_of_contDiff {n : ℕ} {f : Vec d → ℝ} (hf : ContDiff ℝ n f) :
    ∀ j ≤ n, ∀ x, IsSymm (iteratedFDeriv ℝ j f x) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj x
  match j, ih, hj with
  | 0, _, _ =>
    intro σ m
    congr 1
    funext i
    exact i.elim0
  | 1, _, _ =>
    intro σ m
    congr 1
    funext i
    exact congrArg m (Subsingleton.elim _ _)
  | j + 2, ih, hj =>
    set B := iteratedFDeriv ℝ (j + 2) f x with hB
    have hd1 : Differentiable ℝ (iteratedFDeriv ℝ (j + 1) f) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast (by omega : j + 1 < n))
    have htail : ∀ (a : Vec d) (ws : Fin (j + 1) → Vec d) (τ : Equiv.Perm (Fin (j + 1))),
        B (Fin.cons a (ws ∘ τ)) = B (Fin.cons a ws) := by
      intro a ws τ
      have e1 : ∀ m : Fin (j + 1) → Vec d, B (Fin.cons a m) =
          fderiv ℝ (fun y => iteratedFDeriv ℝ (j + 1) f y m) x a := by
        intro m
        rw [hB, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons,
          fderiv_continuousMultilinear_apply_const_apply (hd1 x)]
      have e2 : (fun y => iteratedFDeriv ℝ (j + 1) f y (ws ∘ τ)) =
          fun y => iteratedFDeriv ℝ (j + 1) f y ws :=
        funext fun y => ih (j + 1) (by omega) (by omega) y τ ws
      rw [e1, e1, e2]
    have hG : ContDiff ℝ 2 (iteratedFDeriv ℝ j f) :=
      hf.iteratedFDeriv_right (by exact_mod_cast (by omega : 2 + j ≤ n))
    have hsym2 : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ j f) x :=
      hG.contDiffAt.isSymmSndFDerivAt (by simp)
    have hfirst : ∀ (a b : Vec d) (ws : Fin j → Vec d),
        B (Fin.cons a (Fin.cons b ws)) = B (Fin.cons b (Fin.cons a ws)) := by
      have hF : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ j f)) x :=
        (hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
      have e1 : ∀ (a b : Vec d) (ws : Fin j → Vec d), B (Fin.cons a (Fin.cons b ws)) =
          fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ j f)) x a b ws := by
        intro a b ws
        have e0 : (fun y => iteratedFDeriv ℝ (j + 1) f y (Fin.cons b ws)) =
            fun y => fderiv ℝ (iteratedFDeriv ℝ j f) y b ws := funext fun y => by
          rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
        have hb : DifferentiableAt ℝ (fun y => fderiv ℝ (iteratedFDeriv ℝ j f) y b) x :=
          hF.clm_apply (differentiableAt_const b)
        rw [hB, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons,
          (fderiv_continuousMultilinear_apply_const_apply (hd1 x) (Fin.cons b ws) a).symm, e0,
          fderiv_continuousMultilinear_apply_const_apply hb,
          fderiv_clm_apply hF (differentiableAt_const _)]
        simp
      intro a b ws
      rw [e1, e1, hsym2 a b]
    have key : ∀ τ ∈ Submonoid.closure
        (Set.range fun i : Fin (j + 1) => Equiv.swap i.castSucc i.succ),
        ∀ m : Fin (j + 2) → Vec d, B (m ∘ τ) = B m := by
      intro τ hτ
      induction hτ using Submonoid.closure_induction with
      | mem τ hτ =>
        obtain ⟨i, rfl⟩ := hτ
        intro m
        induction i using Fin.cases with
        | zero =>
          have h1 : m = (Fin.cons (m 0) (Fin.cons (m 1) fun l : Fin j => m l.succ.succ) :
              Fin (j + 2) → Vec d) := by
            funext l
            refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) l <;> simp
          have h2 : m ∘ Equiv.swap (Fin.castSucc 0) (Fin.succ 0) =
              (Fin.cons (m 1) (Fin.cons (m 0) fun l : Fin j => m l.succ.succ) :
                Fin (j + 2) → Vec d) := by
            funext l
            refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) l
            · simp
            · simp
            · simp only [Function.comp_apply, Fin.cons_succ]
              rw [Equiv.swap_apply_of_ne_of_ne]
              · exact (Fin.succ_ne_zero _)
              · exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
          show B (m ∘ Equiv.swap (Fin.castSucc 0) (Fin.succ 0)) = B m
          rw [h2, hfirst]
          exact congrArg B h1.symm
        | succ i =>
          have h2 : m ∘ Equiv.swap (Fin.castSucc i.succ) i.succ.succ =
              (Fin.cons (m 0) ((fun l : Fin (j + 1) => m l.succ) ∘
                Equiv.swap i.castSucc i.succ) : Fin (j + 2) → Vec d) := by
            funext l
            rw [← Fin.succ_castSucc]
            refine Fin.cases ?_ (fun l => ?_) l
            · simp only [Function.comp_apply, Fin.cons_zero]
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
                (Fin.succ_ne_zero _).symm]
            · simp only [Function.comp_apply, Fin.cons_succ]
              rw [(Fin.succ_injective _).swap_apply]
          have h1 : m = (Fin.cons (m 0) fun l : Fin (j + 1) => m l.succ :
              Fin (j + 2) → Vec d) := by
            funext l
            refine Fin.cases ?_ (fun l => ?_) l <;> simp
          show B (m ∘ Equiv.swap (Fin.castSucc i.succ) i.succ.succ) = B m
          rw [h2, htail]
          exact congrArg B h1.symm
      | one => intro m; rfl
      | mul σ τ _ _ hσ hτ =>
        intro m
        rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ, hσ]
    intro σ m
    refine key σ ?_ m
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ

/-! ## The Frobenius bound for multilinear forms -/

/-- `|B(m₁, …, mₙ)| ≤ (∑_ι B(e_ι)²)^{1/2} ∏ |m_l|`. -/
theorem HalfSpace335.abs_apply_le_frob {n : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec d) ℝ)
    (m : Fin n → Vec d) :
    |B m| ≤ Real.sqrt (∑ ι : Fin n → Fin d, (B fun l => Pi.single (ι l) 1) ^ 2) *
      ∏ l, euclideanNorm (m l) := by
  have hexp : B m = ∑ ι : Fin n → Fin d, (B fun l => Pi.single (ι l) 1) * ∏ l, m l (ι l) := by
    have hm : m = fun l => ∑ a, m l a • (Pi.single a 1 : Vec d) :=
      funext fun l => PDE.vec_eq_sum_basisVec (m l)
    conv_lhs => rw [hm]
    rw [B.map_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [B.map_smul_univ, smul_eq_mul, mul_comm]
  have hprod : ∑ ι : Fin n → Fin d, (∏ l, m l (ι l)) ^ 2 = ∏ l, euclideanSq (m l) := by
    have h := Finset.prod_univ_sum (t := fun (_ : Fin n) => (Finset.univ : Finset (Fin d)))
      (fun (l : Fin n) (i : Fin d) => m l i * m l i)
    simp only [Fintype.piFinset_univ] at h
    rw [show (∏ l, euclideanSq (m l)) = ∏ l, ∑ i, m l i * m l i from rfl, h]
    exact Finset.sum_congr rfl fun ι _ => by rw [sq, ← Finset.prod_mul_distrib]
  have hsq : ∀ l, 0 ≤ euclideanSq (m l) := fun l => by
    rw [euclideanSq, dot]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [hexp]
  refine (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans_eq ?_
  have e : ∏ l, euclideanSq (m l) = (∏ l, euclideanNorm (m l)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun l _ => by rw [euclideanNorm, Real.sq_sqrt (hsq l)]
  rw [Real.sqrt_mul (Finset.sum_nonneg fun ι _ => sq_nonneg _), hprod, e,
    Real.sqrt_sq (Finset.prod_nonneg fun l _ => by unfold euclideanNorm; exact Real.sqrt_nonneg _)]

open HalfSpace335

/-! ## Taylor's formula along a ray for `C^{m+1}` functions -/

theorem iteratedDeriv_ray_of_contDiff {f : Vec d → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    (x : Vec d) : ∀ j ≤ n, ∀ t : ℝ,
      iteratedDeriv j (fun s : ℝ => f (s • x)) t = iteratedFDeriv ℝ j f (t • x) (fun _ => x) := by
  intro j
  induction j with
  | zero => intro _ t; simp
  | succ j ih =>
    intro hj t
    have heq : iteratedDeriv j (fun s : ℝ => f (s • x)) =
        fun s => iteratedFDeriv ℝ j f (s • x) (fun _ => x) := funext (ih (by omega))
    rw [iteratedDeriv_succ, heq]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (t • x) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast (by omega : j < n)) _
    have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Vec d) ℝ
      (fun _ => x)).hasFDerivAt.comp (t • x) hdiff.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h3 := h1.comp_hasDerivAt t h2
    have h4 : deriv (fun s : ℝ => iteratedFDeriv ℝ j f (s • x) (fun _ => x)) t =
        fderiv ℝ (iteratedFDeriv ℝ j f) (t • x) x (fun _ => x) := h3.deriv
    rw [h4]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (fun _ : Fin (j + 1) => x)).symm

/-- Taylor's formula with Lagrange remainder along the ray `s ↦ s x`, for a `C^{m+1}` function. -/
theorem taylor_ray_of_contDiff {f : Vec d → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1) f)
    (x : Vec d) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1, f x = (∑ j ∈ Finset.range (m + 1),
        ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f 0 (fun _ => x))) +
      iteratedFDeriv ℝ (m + 1) f (ξ • x) (fun _ => x) / ((m + 1).factorial : ℝ) := by
  have hf' : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f := by exact_mod_cast hf
  have hg : ContDiff ℝ (m + 1) (fun s : ℝ => f (s • x)) :=
    hf.comp (contDiff_id.smul contDiff_const)
  have hg' : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun s : ℝ => f (s • x)) (uIcc 0 1) := by
    exact_mod_cast hg.contDiffOn
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := m) (x₀ := 0) (x := 1)
    (f := fun s : ℝ => f (s • x)) zero_ne_one hg'
  have hξ' : ξ ∈ Ioo (0 : ℝ) 1 := by rwa [uIoo_of_le zero_le_one] at hξ
  refine ⟨ξ, hξ', ?_⟩
  rw [taylor_within_apply] at h
  have hsum : ∀ j ∈ Finset.range (m + 1),
      (((j.factorial : ℝ)⁻¹ * (1 - 0) ^ j) • iteratedDerivWithin j (fun s : ℝ => f (s • x))
        (uIcc 0 1) 0) = (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f 0 (fun _ => x) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc : ContDiffAt ℝ (j : WithTop ℕ∞) (fun s : ℝ => f (s • x)) 0 :=
      (hg.of_le (by exact_mod_cast (by omega : j ≤ m + 1))).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one) hc (by simp),
      iteratedDeriv_ray_of_contDiff hf' x j (by omega) 0]
    simp
  rw [Finset.sum_congr rfl hsum] at h
  simp only [sub_zero, one_pow, mul_one] at h
  rw [iteratedDeriv_ray_of_contDiff hf' x (m + 1) le_rfl ξ] at h
  linarith [h, show f ((1 : ℝ) • x) = f x by simp]

/-! ## The remainder estimates -/

private theorem euclideanNorm_smul_h (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  have h : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [euclideanNorm, euclideanNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- The Frobenius norm of the difference of the `k`-th derivatives at `ξ p` and `0`, for
`ξ ∈ [0, 1]` and `[0, p] ⊆ S`, is at most `H |p|^γ`. -/
private theorem frob_sub_le_of_ray {g : Vec d → ℝ} {k : ℕ} {S : Set (Vec d)} {γ H : ℝ}
    (hγ : 0 ≤ γ) (hH0 : 0 ≤ H)
    (hH : ∀ x ∈ S, ∀ y ∈ S, Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ)
    {p : Vec d} (hp : ∀ t ∈ Icc (0 : ℝ) 1, t • p ∈ S) {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (∑ ι : Fin k → Fin d, ((iteratedFDeriv ℝ k g (ξ • p) - iteratedFDeriv ℝ k g 0)
      (fun l => Pi.single (ι l) 1)) ^ 2) ≤ H * euclideanNorm p ^ γ := by
  have h0 : (0 : Vec d) ∈ S := by simpa using hp 0 ⟨le_rfl, zero_le_one⟩
  have h := hH _ (hp ξ hξ) _ h0
  simp only [sub_apply]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hH0)
  rw [sub_zero, euclideanNorm_smul_h, abs_of_nonneg hξ.1]
  have hn : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _
  exact Real.rpow_le_rpow (mul_nonneg hξ.1 hn) (mul_le_of_le_one_left hn hξ.2) hγ

/-- **Step 35.1, values**: `|g(p) − T(p)| ≤ H |p|^{k+γ}/k!` for the degree-`k` Taylor polynomial
`T` of `g` at `0`, when `[0, p] ⊆ S` and `[∇^k g]_{C^{0,γ}(S)} ≤ H`. -/
theorem abs_sub_taylorPoly_le {g : Vec d → ℝ} {k : ℕ} (hk : 1 ≤ k) (hg : ContDiff ℝ k g)
    {S : Set (Vec d)} {γ H : ℝ} (hγ : 0 ≤ γ) (hH0 : 0 ≤ H)
    (hH : ∀ x ∈ S, ∀ y ∈ S, Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ)
    {p : Vec d} (hp : ∀ t ∈ Icc (0 : ℝ) 1, t • p ∈ S) :
    |g p - eval p (PDE.taylorPoly g k)| ≤
      H * euclideanNorm p ^ ((k : ℝ) + γ) / (k.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ξ, hξ, h⟩ := taylor_ray_of_contDiff (m := m) (by exact_mod_cast hg) p
  have hfr := frob_sub_le_of_ray hγ hH0 hH hp (Ioo_subset_Icc_self hξ)
  rw [PDE.eval_taylorPoly, Finset.sum_range_succ]
  have e : g p - ((∑ j ∈ Finset.range (m + 1), ((j.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ j g 0 fun _ => p)) + ((m + 1).factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ (m + 1) g 0 fun _ => p) =
      (iteratedFDeriv ℝ (m + 1) g (ξ • p) - iteratedFDeriv ℝ (m + 1) g 0) (fun _ => p) /
        ((m + 1).factorial : ℝ) := by
    rw [h, sub_apply]; ring
  have hfac : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hn : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _
  rw [e, abs_div, abs_of_pos hfac]
  refine div_le_div_of_nonneg_right ?_ hfac.le
  refine (abs_apply_le_frob _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc _ ≤ H * euclideanNorm p ^ γ * euclideanNorm p ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hfr (pow_nonneg hn _)
    _ = H * euclideanNorm p ^ (((m + 1 : ℕ) : ℝ) + γ) := by
        rw [Real.rpow_add' hn (by positivity), Real.rpow_natCast]; ring

/-- The derivative of the Taylor polynomial: `D T(p) w = ∑_{i ≤ m} Dⁱ⁺¹ g(0)(p, …, p, w)/i!`. -/
private theorem fderiv_eval_taylorPoly {g : Vec d → ℝ} {m : ℕ}
    (hg : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g) (p w : Vec d) :
    fderiv ℝ (fun y => eval y (PDE.taylorPoly g (m + 1))) p w =
      ∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ (i + 1) g 0 (Fin.snoc (fun _ : Fin i => p) w) := by
  have hsym := isSymm_iteratedFDeriv_of_contDiff hg
  have hT : (fun y => eval y (PDE.taylorPoly g (m + 1))) = fun y =>
      (∑ i ∈ Finset.range (m + 1), ((i + 1).factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ (i + 1) g 0 (fun _ => y)) + g 0 := by
    funext y
    rw [PDE.eval_taylorPoly, Finset.sum_range_succ']
    simp
  have hd : ∀ i ∈ Finset.range (m + 1), DifferentiableAt ℝ
      (fun y => ((i + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (i + 1) g 0 (fun _ => y)) p :=
    fun i hi => ((hasFDerivAt_diag _ (hsym (i + 1) (by
      have := Finset.mem_range.1 hi; omega) 0) p).differentiableAt).const_mul _
  rw [hT, fderiv_add_const, fderiv_fun_sum hd, sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + 1 ≤ m + 1 := by have := Finset.mem_range.1 hi; omega
  rw [fderiv_const_mul ((hasFDerivAt_diag _ (hsym (i + 1) hi' 0) p).differentiableAt),
    smul_apply, smul_eq_mul, fderiv_diag_apply _ (hsym (i + 1) hi' 0),
    Nat.factorial_succ]
  push_cast
  have : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  field_simp

/-- `Dⁱ(D g · w)(y)(p, …, p) = Dⁱ⁺¹ g(y)(p, …, p, w)` for `g` of class `C^{n}`, `i < n`. -/
private theorem iteratedFDeriv_fderiv_apply {g : Vec d → ℝ} {n : ℕ}
    (hg : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g) (w : Vec d) {i : ℕ} (hi : i ≤ n)
    (y : Vec d) (ps : Fin i → Vec d) :
    iteratedFDeriv ℝ i (fun z => fderiv ℝ g z w) y ps =
      iteratedFDeriv ℝ (i + 1) g y (Fin.snoc ps w) := by
  have hg1 : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ g) :=
    hg.fderiv_right (by exact_mod_cast le_rfl)
  have e : (fun z => fderiv ℝ g z w) = (ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ g := rfl
  rw [e, (ContinuousLinearMap.apply ℝ ℝ w).iteratedFDeriv_comp_left hg1.contDiffAt
    (by exact_mod_cast hi), iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  rfl

/-- **Step 35.1, first derivatives**: `|D(g − T)(p) w| ≤ H |p|^{k−1+γ} |w|/(k−1)!`. -/
theorem abs_fderiv_sub_taylorPoly_le {g : Vec d → ℝ} {k : ℕ} (hk : 1 ≤ k) (hg : ContDiff ℝ k g)
    {S : Set (Vec d)} {γ H : ℝ} (hγ : 0 < γ) (hH0 : 0 ≤ H)
    (hH : ∀ x ∈ S, ∀ y ∈ S, Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ)
    {p : Vec d} (hp : ∀ t ∈ Icc (0 : ℝ) 1, t • p ∈ S) (w : Vec d) :
    |fderiv ℝ (fun x => g x - eval x (PDE.taylorPoly g k)) p w| ≤
      H * euclideanNorm p ^ ((k : ℝ) - 1 + γ) * euclideanNorm w /
        ((k - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hn : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _
  have hw : 0 ≤ euclideanNorm w := Real.sqrt_nonneg _
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hTd : DifferentiableAt ℝ (fun y => eval y (PDE.taylorPoly g (m + 1))) p :=
    (hasFDerivAt_eval_mvPolynomial _ p).differentiableAt
  -- the identity with a Lagrange point `ξ`
  obtain ⟨ξ, hξ, hid⟩ : ∃ ξ ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (fun x => g x - eval x (PDE.taylorPoly g (m + 1))) p w =
        (iteratedFDeriv ℝ (m + 1) g (ξ • p) - iteratedFDeriv ℝ (m + 1) g 0)
          (Fin.snoc (fun _ : Fin m => p) w) / (m.factorial : ℝ) := by
    rw [fderiv_fun_sub (hgd p) hTd, sub_apply, fderiv_eval_taylorPoly hg p w]
    rcases m with _ | m
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp [iteratedFDeriv_one_apply, Fin.snoc]
    · have hψ : ContDiff ℝ (m + 1) (fun z => fderiv ℝ g z w) := by
        have hg1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ g) :=
          hg.fderiv_right (by exact_mod_cast le_rfl)
        exact_mod_cast (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp hg1
      obtain ⟨ξ, hξ, h⟩ := taylor_ray_of_contDiff hψ p
      refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
      rw [h, Finset.sum_range_succ (n := m + 1)]
      rw [Finset.sum_congr rfl fun i hi => by
        rw [iteratedFDeriv_fderiv_apply hg w (by have := Finset.mem_range.1 hi; omega)],
        iteratedFDeriv_fderiv_apply hg w le_rfl, sub_apply]
      ring_nf
  have hfr := frob_sub_le_of_ray hγ.le hH0 hH hp hξ
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [hid, abs_div, abs_of_pos hfac, show m + 1 - 1 = m by omega]
  refine div_le_div_of_nonneg_right ?_ hfac.le
  refine (abs_apply_le_frob _ _).trans ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  calc _ ≤ H * euclideanNorm p ^ γ * (euclideanNorm p ^ m * euclideanNorm w) :=
        mul_le_mul_of_nonneg_right hfr (by positivity)
    _ = H * euclideanNorm p ^ (((m + 1 : ℕ) : ℝ) - 1 + γ) * euclideanNorm w := by
        rw [show (((m + 1 : ℕ) : ℝ) - 1 + γ) = (m : ℝ) + γ by push_cast; ring,
          Real.rpow_add' hn (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) hγ).ne',
          Real.rpow_natCast]
        ring

end QSH
