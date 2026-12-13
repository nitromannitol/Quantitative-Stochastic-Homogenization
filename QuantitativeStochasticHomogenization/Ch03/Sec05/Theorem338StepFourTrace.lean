import QuantitativeStochasticHomogenization.Ch03.Sec05.GrowthIterationHalfBall
import QuantitativeStochasticHomogenization.Ch03.Sec05.GrowthIterationHalfSpaceStep3

/-!
# Theorem 3.38, Step 4 of (3.47) on `H_e`: the trace of the limit polynomial (plan row H11a3)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (AKM 7962-7963: it "follows closely that of
Theorem 3.8"), Step 4 of the proof of (3.47) (AKM 6460-6517) on the half balls
`E_r = B_r ∩ H_e`: with `q ∈ Ā_k` homogeneous of degree `k` the limit of Steps 1–3
(`HalfSpace347.exists_homogeneous_growth`) and `φ_q ∈ A_k(H_e)` with trace `q` from `(ii)_k`,
`u − φ_q ∈ A_{k−1}(H_e)` needs the trace `Q − q` of `u − φ_q` to have degree at most `k − 1`.

Filled gap (G9, trace of the Step 4 polynomial): on H_e, Step 4 of (3.47) (AKM 6157-6517, via
'follows closely Theorem 3.8', 7962) needs the degree-k part of u's trace to equal q on dH_e,
which Steps 1-3 (an L2 infimum over A_{k+1}, (3.146)) do not give; it is proved from the
approximants w_r of (3.145) and Lemma 3.35 with the trace of its polynomial (printed proof,
7848-7880).

The proof (ruling 'qa-358l Step 4', checker steps 1-5):
1. `w_r` (`HalfSpace350.exists_approx`, equation on `E_{r/2}`, trace `Q`) satisfies
   `‖w_r − q‖_{L̲²(E_{r/2})} ⩽ C r^{k−δ'}`, `δ' = min(α(d − s), δ)` (`exists_approx_close`).
2. Lemma 3.35 on `E_{r/2}` for `w_r − q` (data the polynomial `Q − q`, Hölder seminorm `0`),
   `lemma335_real_trace`, gives `p_r ∈ Ā_k` with trace `Q − q` (step 3 of the checker).
3. `‖p_r‖_{L̲²(E_{r/4})} ⩽ C r^{k−δ'}`, and the degree-`k` part of `p_r` has
   `‖π_k p_r‖_{L̲²(E_1)} ⩽ C r^{−δ'}`: the coefficient bound is the proved half-ball (3.27)
   (`scalarRms_homogeneousComponents_halfBall`, from the dilates `t_j E_r ⊆ E_r`), followed by
   the homogeneity of `π_k p_r` (`exists_trace_poly`).
4. Condition 2: restriction to the linear hyperplane `∂H_e` commutes with `π_k`
   (`eval_homogeneousComponent_eq_of_eqOn_hyperplane`), so `π_k p_r = π_k(Q − q)` on `∂H_e` for
   every `r`.
5. Condition 1 of the ruling, used only here: this fixed polynomial vanishes on `∂H_e` by finite
   dimension (`h = 0`), in the form "the polynomials of degree at most `k` vanishing on `∂H_e`
   form a finite-dimensional, hence closed, subspace of `L²(E_1)` (equivalence of norms), and a
   polynomial vanishing a.e. on `E_1` is zero (G10)" (`eval_eq_zero_of_tendsto`).
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace358

open HalfSpace335 HalfSpace338 HalfSpace346 HalfSpace347 HalfSpace350

variable {n : ℕ}

private theorem dot_smul_eq_zero {e x : Vec (n + 1)} (hx : dot x e = 0) (σ : ℝ) :
    dot (σ • x) e = 0 := by
  show ∑ i, (σ • x) i * e i = 0
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [show ∑ i, x i * e i = 0 from hx, mul_zero]

/-- **Condition 2 of the ruling 'qa-358l Step 4'**: `(π_k P)|_{∂H_e} = π_k(P|_{∂H_e})`, i.e. two
polynomials agreeing on the linear hyperplane `∂H_e` have homogeneous components agreeing there
(`∂H_e` passes through `0`, so it contains the dilates `t x`, and `π_k P(x)` is a combination of
the `P(t_j x)`, `exists_vandermonde_combination`). -/
theorem eval_homogeneousComponent_eq_of_eqOn_hyperplane {e : Vec (n + 1)}
    {P Q : MvPolynomial (Fin (n + 1)) ℝ} (h : ∀ x, dot x e = 0 → eval x P = eval x Q) (k : ℕ)
    {x : Vec (n + 1)} (hx : dot x e = 0) :
    eval x (homogeneousComponent k P) = eval x (homogeneousComponent k Q) := by
  obtain ⟨t, L, -, -, hcomb⟩ := exists_vandermonde_combination (d := n + 1)
    (max k (P - Q).totalDegree)
  have hR := hcomb (P - Q) (le_max_right _ _) ⟨k, Nat.lt_succ_of_le (le_max_left _ _)⟩ x
  have h0 : ∀ j, eval (t j • x) (P - Q) = 0 := fun j => by
    rw [map_sub, h _ (dot_smul_eq_zero hx _), sub_self]
  simp only [h0, mul_zero, Finset.sum_const_zero, map_sub] at hR
  exact sub_eq_zero.1 hR

/-- The polynomials of degree at most `k` vanishing on `∂H_e`, as functions. -/
private def flatVanishing (e : Vec (n + 1)) (k : ℕ) : Submodule ℝ (Vec (n + 1) → ℝ) :=
  (restrictTotalDegree (Fin (n + 1)) ℝ k).map (evalLinearMap (d := n + 1)) ⊓
  { carrier := {f | ∀ x, dot x e = 0 → f x = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun hf hg x hx => by simp [hf x hx, hg x hx]
    smul_mem' := fun c f hf x hx => by simp [hf x hx] }

private theorem finiteDimensional_flatVanishing (e : Vec (n + 1)) (k : ℕ) :
    FiniteDimensional ℝ (flatVanishing e k) := by
  set W : ℕ → Submodule ℝ (Vec (n + 1) → ℝ) := fun i =>
    (homogeneousSubmodule (Fin (n + 1)) ℝ i).map (evalLinearMap (d := n + 1)) with hW
  have hWfg : ∀ i ∈ Finset.range (k + 1), (W i).FG := fun i _ => by
    simp only [hW]
    rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X]
    exact ((Submodule.fg_span (Set.finite_range _)).pow i).map _
  have hfg := Submodule.fg_finset_sup (Finset.range (k + 1)) W hWfg
  have hle : flatVanishing e k ≤ (Finset.range (k + 1)).sup W := by
    rintro f ⟨⟨P, hP, rfl⟩, -⟩
    have hP' : P.totalDegree ≤ k := (mem_restrictTotalDegree _ _ _).1 hP
    have e1 : evalLinearMap (d := n + 1) P = ∑ i ∈ Finset.range (k + 1),
        evalLinearMap (d := n + 1) (homogeneousComponent i P) := by
      funext x
      rw [Finset.sum_apply]
      exact eval_eq_sum_homogeneousComponent hP' x
    rw [e1]
    exact Submodule.sum_mem _ fun i hi =>
      (Finset.le_sup (f := W) hi) ⟨_, homogeneousComponent_mem i P, rfl⟩
  have := (Submodule.fg_iff_finiteDimensional _).1 hfg
  exact Submodule.finiteDimensional_of_le hle

/-- The finite-dimensional limit (a copy of the private `HalfSpace338` lemma of the same name):
if elements `p_j` of a finite-dimensional space `V` of functions in `L²(U)` converge to `u` in
`L̲²(U)`, then `u` agrees on `U` with an element of `V` (the image of `V` in `L²(U)` is closed). -/
private theorem exists_mem_ae_eq_of_tendsto {d : ℕ} {V : Submodule ℝ (Vec d → ℝ)}
    [FiniteDimensional ℝ V] {U : Set (Vec d)} (hU0 : 0 < volume.real U)
    (hV : ∀ p ∈ V, MemLp p 2 (volume.restrict U)) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) {p : ℕ → Vec d → ℝ} (hp : ∀ j, p j ∈ V)
    (hlim : Tendsto (fun j => scalarRms volume U (fun x => u x - p j x)) atTop (𝓝 0)) :
    ∃ q ∈ V, u =ᵐ[volume.restrict U] q := by
  let T : V →ₗ[ℝ] Lp ℝ 2 (volume.restrict U) :=
    { toFun := fun v => (hV v v.2).toLp v
      map_add' := fun v w => MemLp.toLp_add _ _
      map_smul' := fun c v => MemLp.toLp_const_smul _ _ }
  have hclosed : IsClosed (LinearMap.range T : Set (Lp ℝ 2 (volume.restrict U))) :=
    Submodule.closed_of_finiteDimensional _
  have hmem : hu.toLp u ∈ LinearMap.range T := by
    have ht : Tendsto (fun j => (hV _ (hp j)).toLp (p j)) atTop (𝓝 (hu.toLp u)) := by
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' p (fun j => hV _ (hp j)) u hu).2 ?_
      have e : ∀ j, eLpNorm (p j - u) 2 (volume.restrict U) = ENNReal.ofReal
          (Real.sqrt (volume.real U) * scalarRms volume U (fun x => u x - p j x)) := by
        intro j
        rw [eLpNorm_eq_ofReal_sqrt_mul_scalarRms hU0 ((hV _ (hp j)).sub hu)]
        rw [show scalarRms volume U (p j - u) = scalarRms volume U (fun x => u x - p j x) by
          unfold scalarRms; congr 2; funext x; simp only [Pi.sub_apply]; ring]
      simp_rw [e]
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using hlim.const_mul (Real.sqrt (volume.real U))
    exact hclosed.mem_of_tendsto ht (Eventually.of_forall fun j => ⟨⟨p j, hp j⟩, rfl⟩)
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, v.2, ((MemLp.toLp_eq_toLp_iff (hV v v.2) hu).1 hv).symm⟩

/-- **Finite dimension (`h = 0`)**: if polynomials `H_j` of degree at most `k` all agree with `H`
on `∂H_e` and `‖H_j‖_{L̲²(E_1)} → 0`, then `H = 0` on `∂H_e`: the `H_j − H` lie in the
finite-dimensional space of polynomials of degree at most `k` vanishing on `∂H_e`, which is
closed in `L²(E_1)` (`exists_mem_ae_eq_of_tendsto`), and their limit `−H` agrees a.e. on `E_1`
with an element of it, hence everywhere (G10, `mvPolynomial_eq_zero_of_ae_restrict`). -/
theorem eval_eq_zero_of_tendsto {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ}
    {H : MvPolynomial (Fin (n + 1)) ℝ} (hH : H.totalDegree ≤ k)
    {Hs : ℕ → MvPolynomial (Fin (n + 1)) ℝ} (hHs : ∀ j, (Hs j).totalDegree ≤ k)
    (htr : ∀ j x, dot x e = 0 → eval x (Hs j) = eval x H)
    (hlim : Tendsto (fun j => scalarRms volume (ball 0 1 ∩ halfSpace e)
      (fun x => eval x (Hs j))) atTop (𝓝 0))
    {x : Vec (n + 1)} (hx : dot x e = 0) : eval x H = 0 := by
  have := finiteDimensional_flatVanishing e k
  set E1 := ball (0 : Vec (n + 1)) 1 ∩ halfSpace e with hE1
  have hE1o : IsOpen E1 := (isOpen_ball 0 1).inter (halfSpace_isOpen e)
  have hmem : ∀ j, (fun y => eval y (Hs j) - eval y H) ∈ flatVanishing e k := fun j => by
    refine ⟨⟨Hs j - H, (mem_restrictTotalDegree _ _ _).2 ((totalDegree_sub _ _).trans
      (max_le (hHs j) hH)), ?_⟩, fun y hy => by simp only [htr j y hy, sub_self]⟩
    funext y
    simp [evalLinearMap]
  have hV : ∀ f ∈ flatVanishing e k, MemLp f 2 (volume.restrict E1) := by
    rintro f ⟨⟨P, -, rfl⟩, -⟩
    exact (memLp_eval_halfBall P e 1).1
  have hlim' : Tendsto (fun j => scalarRms volume E1
      (fun y => -eval y H - (eval y (Hs j) - eval y H))) atTop (𝓝 0) := by
    refine hlim.congr fun j => ?_
    have e1 : (fun y => -eval y H - (eval y (Hs j) - eval y H)) =
        fun y => (-1 : ℝ) * eval y (Hs j) := funext fun y => by ring
    rw [e1, scalarRms_const_mul, abs_neg, abs_one, one_mul]
  obtain ⟨f, ⟨⟨R, -, rfl⟩, hRv⟩, hae⟩ := exists_mem_ae_eq_of_tendsto
    (measureReal_halfBall_dir_pos he one_pos) hV
    ((memLp_eval_halfBall H e 1).1.neg) hmem hlim'
  have h0 : H + R = 0 := mvPolynomial_eq_zero_of_ae_restrict hE1o
    ⟨_, smul_mem_ball_halfSpace he one_pos⟩ (by
      filter_upwards [hae] with y hy
      have hy' : -eval y H = eval y R := hy
      rw [map_add]; linarith)
  have hR0 : eval x R = 0 := hRv x hx
  have := congrArg (eval x) h0
  rw [map_add, hR0, map_zero, add_zero] at this
  exact this

private theorem eval_taylorPoly_zero (x : Vec (n + 1)) (k : ℕ) :
    eval x (PDE.taylorPoly (fun _ : Vec (n + 1) => (0 : ℝ)) k) = 0 := by
  rw [PDE.eval_taylorPoly]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp

/-- **Checker steps 2–4**: for `w` `ā`-harmonic in `E_{r/2}` with trace `Q` (`deg Q ⩽ k`) and
`q = Pq ∈ Ā_k`, Lemma 3.35 with the trace of its polynomial (`lemma335_real_trace`, data the
polynomial `Q − q`, Hölder seminorm `0`; in the library's mixed form the call is `g = 0`,
`P₀ = q − Q`) applied to `w − q` on `E_{r/2}` gives `p ∈ Ā_k`,
`p = Pp`, with trace `Q − q` on `∂H_e` and
`‖π_k p‖_{L̲²(E_1)} ⩽ K r^{−k} ‖w − q‖_{L̲²(E_{r/2})}`:
`‖p‖_{L̲²(E_{r/4})} ⩽ C ‖w − q‖_{L̲²(E_{r/2})}`,
(3.27) on `E_{r/4}` and the homogeneity of `π_k p`. -/
theorem exists_trace_poly (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ r : ℝ, 0 < r →
      ∀ Q Pq : MvPolynomial (Fin (n + 1)) ℝ, Q.totalDegree ≤ k → Pq.totalDegree ≤ k →
      (fun x => eval x Pq) ∈ harmonicPolys A k →
      ∀ (w : Vec (n + 1) → ℝ) (W : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 (r / 2) ∩ halfSpace e) w W →
        HasWeakDivergence (ball 0 (r / 2) ∩ halfSpace e) (fun x => A.mulVec (W x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e) (fun x => w x - eval x Q)
          (fun x => W x - gradient (fun y => eval y Q) x) →
        ∃ Pp : MvPolynomial (Fin (n + 1)) ℝ, Pp.totalDegree ≤ k ∧
          (∀ x, dot x e = 0 → eval x Pp = eval x (Q - Pq)) ∧
          scalarRms volume (ball 0 1 ∩ halfSpace e)
              (fun x => eval x (homogeneousComponent k Pp)) ≤
            K * r⁻¹ ^ k *
              scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => w x - eval x Pq) := by
  obtain ⟨C35, hC35, h35⟩ := lemma335_real_trace hd hΛ 1 k le_rfl
  obtain ⟨C27, hC27, h27⟩ := scalarRms_homogeneousComponents_halfBall (n := n) k
  set D : ℝ := ((n + 1 : ℕ) : ℝ) / 2 with hD
  refine ⟨4 ^ k * C27 * (2 ^ D + C35), by positivity, ?_⟩
  intro A hA e he r hr Q Pq hQ hPq hqh w W hw hwdiv hwvan
  have hr2 : 0 < r / 2 := half_pos hr
  have hr4 : 0 < r / 4 := by positivity
  have hE2o : IsOpen (ball (0 : Vec (n + 1)) (r / 2) ∩ halfSpace e) :=
    (isOpen_ball 0 _).inter (halfSpace_isOpen e)
  have hE2b : Bornology.IsBounded (ball (0 : Vec (n + 1)) (r / 2) ∩ halfSpace e) :=
    (isBounded_ball 0 _).subset inter_subset_left
  have hE42 : (ball (0 : Vec (n + 1)) (r / 4) ∩ halfSpace e) ⊆
      (ball (0 : Vec (n + 1)) (r / 2) ∩ halfSpace e) := fun x hx =>
    ⟨lt_of_lt_of_le hx.1 (by linarith : r / 4 ≤ r / 2), hx.2⟩
  -- the data of Lemma 3.35: `w − q` with data `0 − (Pq − Q)`
  have hf1 : H1 (ball (0 : Vec (n + 1)) (r / 2) ∩ halfSpace e) (fun x => w x - eval x Pq)
      (fun x => W x - gradient (fun y => eval y Pq) x) :=
    hw.sub (h1_eval_poly hE2o hE2b Pq)
  have hfdiv : HasWeakDivergence (ball (0 : Vec (n + 1)) (r / 2) ∩ halfSpace e)
      (fun x => A.mulVec (W x - gradient (fun y => eval y Pq) x)) (fun _ => 0) := by
    have h := HasWeakDivergence.sub hwdiv (hasWeakDivergence_eval_of_harmonicPolys hqh hr2 e)
    have e1 : (fun x => A.mulVec (W x) - A.mulVec (gradient (fun y => eval y Pq) x)) =
        fun x => A.mulVec (W x - gradient (fun y => eval y Pq) x) :=
      funext fun x => (Matrix.mulVec_sub A _ _).symm
    have e2 : (fun _ : Vec (n + 1) => (0 : ℝ) - 0) = fun _ => 0 := funext fun _ => sub_zero 0
    rw [e1, e2] at h
    exact h
  have hfvan : VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e)
      (fun x => (w x - eval x Pq) - (0 - eval x (Pq - Q)))
      (fun x => (W x - gradient (fun y => eval y Pq) x) -
        gradient (fun y => 0 - eval y (Pq - Q)) x) := by
    have e1 : (fun x => (w x - eval x Pq) - (0 - eval x (Pq - Q))) =
        fun x => w x - eval x Q := funext fun x => by simp only [map_sub]; ring
    have e3 : (fun y => 0 - eval y (Pq - Q)) = fun y => eval y (Q - Pq) :=
      funext fun y => by simp only [map_sub]; ring
    have e2 : (fun x => (W x - gradient (fun y => eval y Pq) x) -
        gradient (fun y => eval y (Q - Pq)) x) =
        fun x => W x - gradient (fun y => eval y Q) x := by
      funext x i
      simp only [Pi.sub_apply, gradient]
      rw [coordinateDerivative_eval_mvPolynomial, coordinateDerivative_eval_mvPolynomial,
        coordinateDerivative_eval_mvPolynomial]
      simp only [map_sub]
      ring
    rw [e1, e3, e2]
    exact hwvan
  have hT0 : (PDE.taylorPoly (fun _ : Vec (n + 1) => (0 : ℝ)) 1).totalDegree ≤ k :=
    (totalDegree_taylorPoly_zero 1).trans (Nat.zero_le k)
  obtain ⟨p, hp, hptr, hps⟩ := h35 A hA e he 1 one_pos (r / 2) hr2 (fun _ => 0) contDiff_const
    hT0 0 le_rfl (fun x _ y _ => by rw [iteratedFDeriv_const_of_ne one_ne_zero]; simp) (Pq - Q)
    ((totalDegree_sub _ _).trans (max_le hPq hQ)) _ _ hf1 hfdiv hfvan
  obtain ⟨⟨Pp, hPp, hPpe⟩, -⟩ := hp
  refine ⟨Pp, hPp, fun x hx => ?_, ?_⟩
  · rw [← hPpe, hptr x hx, eval_taylorPoly_zero, map_sub, map_sub]; ring
  -- the bounds
  set f : Vec (n + 1) → ℝ := fun x => w x - eval x Pq with hf
  set ρ := scalarRms volume (ball (0 : Vec (n + 1)) (r / 2) ∩ halfSpace e) f with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hf2 : MemLp f 2 (volume.restrict (ball (0 : Vec (n + 1)) (r / 2) ∩ halfSpace e)) := hf1.1
  have hm42 := Measure.restrict_mono hE42 (le_refl (volume : Measure (Vec (n + 1))))
  have hf4 : MemLp f 2 (volume.restrict (ball (0 : Vec (n + 1)) (r / 4) ∩ halfSpace e)) :=
    hf2.mono_measure hm42
  have hp4 : MemLp p 2 (volume.restrict (ball (0 : Vec (n + 1)) (r / 4) ∩ halfSpace e)) := by
    have h := (memLp_eval_halfBall Pp e (r / 4)).1
    rwa [show (fun x => eval x Pp) = p from funext fun x => (hPpe x).symm] at h
  have hfp : scalarRms volume (ball (0 : Vec (n + 1)) (r / 4) ∩ halfSpace e) (fun x => f x - p x) ≤
      C35 * ρ := by
    have h := hps (r / 4) hr4 (by linarith)
    rw [mul_zero, add_zero, show r / 4 / (r / 2) = 1 / 2 by field_simp; norm_num] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hρ0)
    exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ (by norm_num) (by norm_num))
  have hf42 : scalarRms volume (ball (0 : Vec (n + 1)) (r / 4) ∩ halfSpace e) f ≤ 2 ^ D * ρ := by
    have h := scalarRms_halfBall_dir_le he hr4 (by linarith : r / 4 ≤ r / 2) hf2.integrable_sq
    rwa [show r / 2 / (r / 4) = 2 by field_simp; norm_num] at h
  have hp4b : scalarRms volume (ball (0 : Vec (n + 1)) (r / 4) ∩ halfSpace e) p ≤
      (2 ^ D + C35) * ρ := by
    have h := scalarRms_sub_le hf4 (hf4.sub hp4)
    have e1 : (fun x => f x - (f - p) x) = p := funext fun x => by simp only [Pi.sub_apply]; ring
    have e2 : (f - p) = fun x => f x - p x := rfl
    rw [e1, e2] at h
    linarith
  have hH4 : scalarRms volume (ball (0 : Vec (n + 1)) (r / 4) ∩ halfSpace e)
      (fun x => eval x (homogeneousComponent k Pp)) ≤
      C27 * ((2 ^ D + C35) * ρ) := by
    have h := (h27 e he Pp hPp (r / 4) hr4).2
    rw [show (fun x => eval x Pp) = p from funext fun x => (hPpe x).symm] at h
    refine (Finset.single_le_sum (f := fun m => scalarRms volume
      (ball (0 : Vec (n + 1)) (r / 4) ∩ halfSpace e)
      (fun x => eval x (homogeneousComponent m Pp))) (fun m _ => Real.sqrt_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_self k))).trans (h.trans ?_)
    exact mul_le_mul_of_nonneg_left hp4b hC27
  have hscale := scalarRms_halfBall_homogeneousComponent he k Pp hr4 1
  rw [mul_one] at hscale
  set X1 := scalarRms volume (ball 0 1 ∩ halfSpace e)
    (fun x => eval x (homogeneousComponent k Pp)) with hX1
  have hfac : (4 : ℝ) ^ k * r⁻¹ ^ k * (r / 4) ^ k = 1 := by
    rw [← mul_pow, ← mul_pow, show (4 : ℝ) * r⁻¹ * (r / 4) = 1 by field_simp, one_pow]
  calc X1 = 4 ^ k * r⁻¹ ^ k * ((r / 4) ^ k * X1) := by
        rw [show 4 ^ k * r⁻¹ ^ k * ((r / 4) ^ k * X1) = (4 ^ k * r⁻¹ ^ k * (r / 4) ^ k) * X1 by
          ring, hfac, one_mul]
    _ ≤ 4 ^ k * r⁻¹ ^ k * (C27 * ((2 ^ D + C35) * ρ)) :=
        mul_le_mul_of_nonneg_left (hscale.symm.trans_le hH4) (by positivity)
    _ = 4 ^ k * C27 * (2 ^ D + C35) * r⁻¹ ^ k * ρ := by ring

/-- **Checker step 1**: the approximants `w_t` of (3.145) (`HalfSpace350.exists_approx`, equation
with `ā` on `E_{t/2}`, trace `Q`) satisfy `‖w_t − q‖_{L̲²(E_{t/2})} ⩽ L t^k (t^{−α(d−s)} + t^{−δ})`
whenever `‖u − q‖_{L̲²(E_t)} ⩽ M t^{k−δ}`, `t ⩾ max(X, 1)`: the bound of (3.145), the growth
`‖u − Q(0)‖_{L̲²(E_t)} ⩽ M t^{k−δ} + C t^k` and `‖∇Q‖_{L^∞(B_t)} ⩽ K_Q t^{k−1}`. -/
theorem exists_approx_close {Λ : ℝ} {P : Measure (CoefficientField (n + 1) Λ)}
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {α s C X : ℝ} {a : CoefficientField (n + 1) Λ}
    (ha : HalfSpaceApprox P e α s C X a) {k : ℕ} (hk : 1 ≤ k)
    {u : Vec (n + 1) → ℝ} {Q : MvPolynomial (Fin (n + 1)) ℝ} (hQ : Q.totalDegree ≤ k)
    (hu : ∀ R : ℝ, 0 < R → ∃ G : Vec (n + 1) → Vec (n + 1),
      H1 (ball 0 R ∩ halfSpace e) u G ∧
      HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x)) (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - eval x Q)
        (fun x => G x - gradient (fun y => eval y Q) x))
    {Pq : MvPolynomial (Fin (n + 1)) ℝ} (hPq : Pq.totalDegree ≤ k) {δ M : ℝ} (hδ : 0 < δ)
    (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, X ≤ t → 1 ≤ t →
      scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - eval x Pq) ≤
        M * t ^ ((k : ℝ) - δ) →
      ∃ (w : Vec (n + 1) → ℝ) (W : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 (t / 2) ∩ halfSpace e) w W ∧
        HasWeakDivergence (ball 0 (t / 2) ∩ halfSpace e)
          (fun x => (homogenizedMatrix P).mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (t / 2)) (halfSpace e) (fun x => w x - eval x Q)
          (fun x => W x - gradient (fun y => eval y Q) x) ∧
        scalarRms volume (ball 0 (t / 2) ∩ halfSpace e) (fun x => w x - eval x Pq) ≤
          L * t ^ k * (t ^ (-(α * (((n + 1 : ℕ) : ℝ) - s))) + t ^ (-δ)) := by
  obtain ⟨Cg, hCg, hgrow⟩ := scalarRms_poly_growth_halfBall (n := n) k
  set D : ℝ := ((n + 1 : ℕ) : ℝ) / 2 with hD
  set Q0 : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.C (eval 0 Q) - Pq with hQ0
  have hQ0d : Q0.totalDegree ≤ k :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_C _).trans_le (Nat.zero_le k)) hPq)
  set N := scalarRms volume (ball 0 1 ∩ halfSpace e) (fun x => eval x Q0) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  set KQ := ∑ i, ∑ σ ∈ (pderiv i Q).support, |(pderiv i Q).coeff σ| with hKQ
  have hKQ0 : 0 ≤ KQ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set β := α * (((n + 1 : ℕ) : ℝ) - s) with hβ
  refine ⟨C' * (M + Cg * N + KQ) + 2 ^ D * M, by positivity, fun t hXt ht1 hut => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  obtain ⟨G, hG1, hGdiv, hGvan⟩ := hu t ht0
  have hQc : ContDiff ℝ 1 (fun x : Vec (n + 1) => eval x Q) :=
    (PDE.contDiff_eval_mvPolynomial Q).of_le (by exact_mod_cast le_top)
  obtain ⟨w, W, hw1, hw2, hw3, hw4⟩ :=
    HalfSpace350.exists_approx (Nat.succ_pos n) he ha hXt ht0 hQc hG1 hGdiv hGvan
  refine ⟨w, W, hw1, hw2, hw3, ?_⟩
  -- the bound on `‖u − w‖`
  have htk : t ^ ((k : ℝ) - δ) = t ^ k * t ^ (-δ) := by
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_natCast]
  have htδ : t ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
  have hmemu : MemLp (fun x => u x - eval x Pq) 2 (volume.restrict (ball 0 t ∩ halfSpace e)) :=
    hG1.1.sub (memLp_eval_halfBall Pq e t).1
  have hy : scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - eval 0 Q) ≤
      t ^ k * (M + Cg * N) := by
    have h := scalarRms_sub_le hmemu (memLp_eval_halfBall Q0 e t).1
    have e1 : (fun x => (u x - eval x Pq) - eval x Q0) = fun x => u x - eval 0 Q := by
      funext x
      simp only [hQ0, map_sub, eval_C]
      ring
    rw [e1] at h
    have hg := hgrow e he Q0 hQ0d t 1 one_pos ht1
    rw [mul_one] at hg
    have h2 : M * t ^ ((k : ℝ) - δ) ≤ M * t ^ k := by
      rw [htk]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) htδ) hM
    nlinarith
  have hT := tangentialGradientSup_poly_le he hQ ht1
  have htT : t * (KQ * t ^ (k - 1)) = t ^ k * KQ := by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk, mul_comm]
  have huw : scalarRms volume (ball 0 (t / 2) ∩ halfSpace e) (fun x => u x - w x) ≤
      C' * t ^ (-β) * (t ^ k * (M + Cg * N + KQ)) := by
    have h := hw4.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left C 0) (Real.rpow_nonneg ht0.le _)))
      (add_le_add (ENNReal.ofReal_le_ofReal hy) (mul_le_mul' le_rfl hT)))
    rw [← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), htT] at h
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans_eq ?_)
    congr 1
    ring
  -- the bound on `‖u − q‖` on `E_{t/2}`
  have huq : scalarRms volume (ball 0 (t / 2) ∩ halfSpace e) (fun x => u x - eval x Pq) ≤
      2 ^ D * (M * (t ^ k * t ^ (-δ))) := by
    have h := scalarRms_halfBall_dir_le he (half_pos ht0) (by linarith : t / 2 ≤ t)
      hmemu.integrable_sq
    rw [show t / (t / 2) = 2 by field_simp] at h
    rw [← htk]
    exact h.trans (mul_le_mul_of_nonneg_left hut (by positivity))
  have hsub2 : ball (0 : Vec (n + 1)) (t / 2) ∩ halfSpace e ⊆ ball 0 t ∩ halfSpace e :=
    fun x hx => ⟨lt_of_lt_of_le hx.1 (by linarith : t / 2 ≤ t), hx.2⟩
  have hm2 : MemLp (fun x => u x - eval x Pq) 2
      (volume.restrict (ball 0 (t / 2) ∩ halfSpace e)) :=
    hmemu.mono_measure (Measure.restrict_mono hsub2 le_rfl)
  have hmw : MemLp (fun x => u x - w x) 2 (volume.restrict (ball 0 (t / 2) ∩ halfSpace e)) :=
    (hG1.1.mono_measure (Measure.restrict_mono hsub2 le_rfl)).sub hw1.1
  have h := scalarRms_sub_le hm2 hmw
  rw [show (fun x => (u x - eval x Pq) - (u x - w x)) = fun x => w x - eval x Pq from
    funext fun x => by ring] at h
  have hβ0 : 0 ≤ t ^ (-β) := Real.rpow_nonneg ht0.le _
  have hδ0 : 0 ≤ t ^ (-δ) := Real.rpow_nonneg ht0.le _
  have htk0 : 0 ≤ t ^ k := by positivity
  refine h.trans ?_
  have hA : C' * t ^ (-β) * (t ^ k * (M + Cg * N + KQ)) ≤
      (C' * (M + Cg * N + KQ) + 2 ^ D * M) * t ^ k * t ^ (-β) := by
    have : 0 ≤ 2 ^ D * M * t ^ k * t ^ (-β) := by positivity
    nlinarith
  have hB : 2 ^ D * (M * (t ^ k * t ^ (-δ))) ≤
      (C' * (M + Cg * N + KQ) + 2 ^ D * M) * t ^ k * t ^ (-δ) := by
    have : 0 ≤ C' * (M + Cg * N + KQ) * t ^ k * t ^ (-δ) := by positivity
    nlinarith
  calc _ ≤ C' * t ^ (-β) * (t ^ k * (M + Cg * N + KQ)) + 2 ^ D * (M * (t ^ k * t ^ (-δ))) := by
        linarith
    _ ≤ (C' * (M + Cg * N + KQ) + 2 ^ D * M) * t ^ k * t ^ (-β) +
        (C' * (M + Cg * N + KQ) + 2 ^ D * M) * t ^ k * t ^ (-δ) := add_le_add hA hB
    _ = _ := by ring

/-- **The trace of the Step 4 polynomial** (filled gap G9, module docstring; checker steps 1-5):
for `u ∈ A_k(H_e)` with trace `Q` (`deg Q ⩽ k`) and `q ∈ Ā_k` homogeneous of degree `k` with
`‖u − q‖_{L̲²(E_{r_j})} ⩽ M r_j^{k−δ}` along `r_j = r₁/θ^j` (the output of
`HalfSpace347.exists_homogeneous_growth`), the degree-`k` part of `Q` equals `q` on `∂H_e`:
`π_k p_j = π_k(Q − q)` on `∂H_e` (`exists_trace_poly`, Condition 2) and `‖π_k p_j‖_{L̲²(E_1)} → 0`
(`exists_approx_close`), so `π_k(Q − q) = 0` on `∂H_e` (`eval_eq_zero_of_tendsto`). -/
theorem eval_homogeneousComponent_trace_eq (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField (n + 1) Λ)}
    (hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ)
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {α s C X : ℝ}
    (hβ : 0 < α * (((n + 1 : ℕ) : ℝ) - s)) {a : CoefficientField (n + 1) Λ}
    (ha : HalfSpaceApprox P e α s C X a) {k : ℕ} (hk : 1 ≤ k)
    {u : Vec (n + 1) → ℝ} {Q : MvPolynomial (Fin (n + 1)) ℝ} (hQ : Q.totalDegree ≤ k)
    (hu : ∀ R : ℝ, 0 < R → ∃ G : Vec (n + 1) → Vec (n + 1),
      H1 (ball 0 R ∩ halfSpace e) u G ∧
      HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x)) (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - eval x Q)
        (fun x => G x - gradient (fun y => eval y Q) x))
    {Pq : MvPolynomial (Fin (n + 1)) ℝ} (hPq : Pq ∈ homogeneousSubmodule (Fin (n + 1)) ℝ k)
    (hqh : (fun x => eval x Pq) ∈ harmonicPolys (homogenizedMatrix P) k)
    {θ r₁ M δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₁ : 0 < r₁) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hgrowth : ∀ j : ℕ, scalarRms volume (ball 0 (r₁ / θ ^ j) ∩ halfSpace e)
      (fun x => u x - eval x Pq) ≤ M * (r₁ / θ ^ j) ^ ((k : ℝ) - δ))
    {x : Vec (n + 1)} (hx : dot x e = 0) :
    eval x (homogeneousComponent k Q) = eval x Pq := by
  have hPqd : Pq.totalDegree ≤ k := (mem_homogeneousSubmodule _ _).1 hPq |>.totalDegree_le
  obtain ⟨L, hL, hclose⟩ := exists_approx_close he ha hk hQ hu hPqd hδ hM
  obtain ⟨K, hK, htrace⟩ := exists_trace_poly hd hΛ k
  set β := α * (((n + 1 : ℕ) : ℝ) - s) with hβdef
  -- the radii `t_j = r₁/θ^j → ∞`
  have hθi : 1 < θ⁻¹ := one_lt_inv₀ hθ0 |>.2 hθ1
  have htend : Tendsto (fun j : ℕ => r₁ / θ ^ j) atTop atTop := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt hθi).const_mul_atTop hr₁
    refine h.congr fun j => ?_
    rw [inv_pow, div_eq_mul_inv]
  obtain ⟨j₀, hj₀⟩ := (tendsto_atTop.1 htend (max X 1)).exists_forall_of_atTop
  set t : ℕ → ℝ := fun j => r₁ / θ ^ (j + j₀) with ht
  have htX : ∀ j, X ≤ t j := fun j => (le_max_left _ _).trans (hj₀ _ (Nat.le_add_left _ _))
  have ht1 : ∀ j, 1 ≤ t j := fun j => (le_max_right _ _).trans (hj₀ _ (Nat.le_add_left _ _))
  have ht0 : ∀ j, 0 < t j := fun j => lt_of_lt_of_le one_pos (ht1 j)
  have hp : ∀ j, ∃ Pp : MvPolynomial (Fin (n + 1)) ℝ, Pp.totalDegree ≤ k ∧
      (∀ x, dot x e = 0 → eval x Pp = eval x (Q - Pq)) ∧
      scalarRms volume (ball 0 1 ∩ halfSpace e)
          (fun x => eval x (homogeneousComponent k Pp)) ≤
        K * L * (t j ^ (-β) + t j ^ (-δ)) := fun j => by
    obtain ⟨w, W, hw1, hw2, hw3, hw4⟩ := hclose (t j) (htX j) (ht1 j) (hgrowth (j + j₀))
    obtain ⟨Pp, hPp, hPptr, hPpb⟩ := htrace _ hA e he (t j) (ht0 j) Q Pq hQ hPqd hqh w W
      hw1 hw2 hw3
    refine ⟨Pp, hPp, hPptr, hPpb.trans ?_⟩
    have hk0 : 0 ≤ K * (t j)⁻¹ ^ k := by have := ht0 j; positivity
    refine (mul_le_mul_of_nonneg_left hw4 hk0).trans_eq ?_
    have : (t j)⁻¹ ^ k * t j ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ (ht0 j).ne', one_pow]
    calc K * (t j)⁻¹ ^ k * (L * t j ^ k * (t j ^ (-β) + t j ^ (-δ))) =
        K * L * ((t j)⁻¹ ^ k * t j ^ k) * (t j ^ (-β) + t j ^ (-δ)) := by ring
      _ = _ := by rw [this, mul_one]
  choose Pp hPp hPptr hPpb using hp
  -- the limit
  have htt : Tendsto t atTop atTop := htend.comp (tendsto_add_atTop_nat j₀)
  have hlim0 : Tendsto (fun j => K * L * (t j ^ (-β) + t j ^ (-δ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hβ).comp htt).add ((tendsto_rpow_neg_atTop hδ).comp htt)
    simpa using h.const_mul (K * L)
  have hlim : Tendsto (fun j => scalarRms volume (ball 0 1 ∩ halfSpace e)
      (fun x => eval x (homogeneousComponent k (Pp j)))) atTop (𝓝 0) :=
    squeeze_zero (fun j => Real.sqrt_nonneg _) hPpb hlim0
  have h0 := eval_eq_zero_of_tendsto he (H := homogeneousComponent k (Q - Pq))
    (homogeneousComponent_isHomogeneous k _).totalDegree_le
    (fun j => (homogeneousComponent_isHomogeneous k _).totalDegree_le)
    (fun j y hy => eval_homogeneousComponent_eq_of_eqOn_hyperplane (hPptr j) k hy) hlim hx
  simp only [map_sub, homogeneousComponent_of_mem hPq, ↓reduceIte, sub_eq_zero] at h0
  exact h0

end HalfSpace358

end QSH
