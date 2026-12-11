import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Base

/-!
# Theorem 3.26 at `U = H_e` with constant data, and (i)₀ of Theorem 3.38

Armstrong–Kuusi–Mourrat, Section 3.5. Filled gap (G8): the print's base case uses Theorem 3.3
(AKM 6016-6026); its half-space analogue, Theorem 3.26 at U = H_e (AKM 7362-7395, 7783), is not
in the library (the approved statement has U bounded, E-3.26-bounded, whose counterexample needs a
non-flat boundary at large scales); it is proved here for H_e with constant data by the printed
proof of Theorem 3.26 (Lemma 3.31 at H_e and the Lemma 3.32 iteration with the flat decay of
Lemma 3.30).

The flat decay (3.141) is taken in the form allowed by the ruling (condition 2): Lemma 3.35 at
`m = 1` plus the trace bound of erratum E-3.35-q, in the printed class `L_g = {c + q·x}`
(`g = c`, `∇_T g(0) = 0`).

* `exists_flat_improvement`: (3.141) for an `ā`-harmonic `w` with `w = 0` on `B_r ∩ ∂H_e`: for
  every `q` there is `q'` with `‖w − q'·x‖_{L̲²(E_s)} ⩽ C (s/r)² ‖w − q·x‖_{L̲²(E_r)}` and
  `r|q' − q| ⩽ C ‖w − q·x‖_{L̲²(E_r)}`. Lemma 3.35 (`lemma335_real`, `k = m = 1`) for
  `w − q·x` with data `−q·x` gives `p = p(0) + b·x ∈ Ā_1`; `traceBound` for `q·x + p` bounds
  `|p(0)|` by `‖w − q·x − p‖_{L̲²(E_s)}`; `q' = q + b`; the slope by `slope_le_scalarRms`.
* `theorem_3_26_halfSpace`: (3.114) at `U = H_e`, `g = c`: for `r ∈ [X, R]`,
  `r⁻¹ ‖u − c‖_{L̲²(E_r)} ⩽ C R⁻¹ ‖u − c‖_{L̲²(E_R)}`, `C(s, d, Λ)`, `X = max(X_{3.31}, H)` as in
  `statementIIIPrime_zero`. The proof of Lemma 3.32 (AKM 7712-7781): (3.140) from Lemma 3.31
  (`exists_approx`), (3.141) from `exists_flat_improvement`, `θ` with `Cθ = ½` (here
  `θ = (16 C 2^{d/2})⁻¹`), the recursion for `E₁`, the summation of the slopes and the
  reabsorption of `M = max E₀` (`discrete_flatness_iteration`, the iteration of Lemma 3.4 to which
  the print refers). No chart and no `R₀`: `|E_r| = ½|B_r|`.
* `halfSpaceGrowthSpace_zero`, `statementI_zero`: (i)₀ as printed (AKM 6019-6024): for
  `u ∈ A_0(H_e)` with trace `c` and `r ⩾ X`,
  `r⁻¹ ‖u − c‖_{L̲²(E_r)} ⩽ C limsup_R R⁻¹ ‖u − c‖_{L̲²(E_R)} = 0`, so `A_0(H_e)` is the constants,
  and (3.148) holds with `p = c`.
-/

open MeasureTheory Filter Set MvPolynomial
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

namespace HalfSpace338

open HalfSpace335

variable {n : ℕ}

private theorem gradient_dot_eq {d : ℕ} (q y : Vec d) : gradient (fun x => dot q x) y = q := by
  classical
  let ℓ : Vec d →L[ℝ] ℝ := ∑ i, q i • ContinuousLinearMap.proj i
  have hℓ : (fun x => dot q x) = fun x => ℓ x := funext fun x => by simp [ℓ, dot]
  have h2 : HasFDerivAt (fun x => dot q x) ℓ y := by rw [hℓ]; exact ℓ.hasFDerivAt
  funext i
  show fderiv ℝ (fun x => dot q x) y (unitVector i) = q i
  rw [h2.fderiv]
  simp [ℓ, unitVector, Pi.single_apply]

/-- An element of `Ā_1` is `p(0) + b·x`, `p = eval P` with `deg P ⩽ 1`. -/
private theorem exists_poly_affine {d : ℕ} {A : Mat d} {p : Vec d → ℝ}
    (hp : p ∈ harmonicPolys A 1) :
    ∃ (P : MvPolynomial (Fin d) ℝ) (b : Vec d), P.totalDegree ≤ 1 ∧ (∀ x, p x = eval x P) ∧
      ∀ x, p x = p 0 + dot b x := by
  obtain ⟨⟨P, hdeg, hPe⟩, -⟩ := hp
  obtain ⟨v, hv⟩ := exists_dot_eq_homogeneousComponent_one P
  have hP : ∑ i ∈ Finset.range 2, homogeneousComponent i P = P := by
    conv_rhs => rw [← sum_homogeneousComponent P]
    symm
    refine Finset.sum_subset (fun i hi => ?_) (fun i hi2 hi => ?_)
    · rw [Finset.mem_range] at hi ⊢
      omega
    · rw [Finset.mem_range] at hi hi2
      exact homogeneousComponent_eq_zero i P (by omega)
  have hsum : ∀ y, p y = P.coeff 0 + dot v y := by
    intro y
    rw [hPe, ← hv y, ← eval_C (σ := Fin d) (f := y) (P.coeff 0), ← homogeneousComponent_zero,
      ← map_add]
    conv_lhs => rw [← hP]
    simp [Finset.sum_range_succ]
  refine ⟨P, v, hdeg, hPe, fun y => ?_⟩
  rw [hsum y, hsum 0]
  simp [dot]

/-- The interior ball of `E_ρ` used by `slope_le_scalarRms` (`L = 0`). -/
private theorem halfSpace_cork {e : Vec (n + 1)} (he : euclideanNorm e = 1) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ball ((ρ / 2) • e) (ρ / (2 * (0 + 2))) ⊆ ball (0 : Vec (n + 1)) ρ ∩ halfSpace e := by
  intro x hx
  have hx' : euclideanNorm (x - (ρ / 2) • e) < ρ / 4 := by
    have h : euclideanNorm (x - (ρ / 2) • e) < ρ / (2 * (0 + 2)) := hx
    rwa [show ρ / (2 * (0 + 2)) = ρ / 4 by ring] at h
  have hne : euclideanNorm ((ρ / 2) • e) = ρ / 2 := by
    rw [euclideanNorm_smul_abs, he, mul_one, abs_of_pos (by positivity)]
  refine ⟨?_, ?_⟩
  · show euclideanNorm (x - 0) < ρ
    rw [sub_zero]
    have := euclideanNorm_add_le_add (x - (ρ / 2) • e) ((ρ / 2) • e)
    rw [sub_add_cancel] at this
    linarith
  · show 0 < dot x e
    have hcs := abs_dot_le_euclideanNorm_mul_euclideanNorm (x - (ρ / 2) • e) e
    rw [he, mul_one] at hcs
    have e1 : dot x e = dot (x - (ρ / 2) • e) e + ρ / 2 * dot e e := by
      simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
      ring
    rw [dot_self_eq_one he] at e1
    linarith [(abs_le.1 hcs).1]

private instance isFiniteMeasure_halfBall (e : Vec (n + 1)) (t : ℝ) :
    IsFiniteMeasure (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)) :=
  isFiniteMeasure_restrict.2 ((isBounded_ball 0 t).subset inter_subset_left).measure_lt_top.ne

private theorem volume_halfBall_ne_top (e : Vec (n + 1)) (t : ℝ) :
    volume (ball (0 : Vec (n + 1)) t ∩ halfSpace e) ≠ ⊤ :=
  ((isBounded_ball 0 t).subset inter_subset_left).measure_lt_top.ne

private theorem volume_halfBall_ne_zero {e : Vec (n + 1)} (he : euclideanNorm e = 1) {t : ℝ}
    (ht : 0 < t) : volume (ball (0 : Vec (n + 1)) t ∩ halfSpace e) ≠ 0 := fun h0 => by
  have := measureReal_halfBall_dir_pos he ht
  rw [measureReal_def, h0, ENNReal.toReal_zero] at this
  exact lt_irrefl 0 this

private theorem memLp_dot_halfBall (e : Vec (n + 1)) (t : ℝ) (v : Vec (n + 1)) :
    MemLp (fun x => dot v x) 2 (volume.restrict (ball 0 t ∩ halfSpace e)) :=
  (memLp_dot_ball v t).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)

/-- **(3.141) on `H_e` with constant data** (filled gap G8, module docstring): an `ā`-harmonic
`w ∈ H¹(E_r)` with `w = 0` on `B_r ∩ ∂H_e` and any `q` give `q'` with
`‖w − q'·x‖_{L̲²(E_s)} ⩽ C (s/r)² ‖w − q·x‖_{L̲²(E_r)}` (`s ∈ (0, r]`) and
`r|q' − q| ⩽ C ‖w − q·x‖_{L̲²(E_r)}`, `C = C(d, Λ)`: Lemma 3.35 at `m = 1` and `traceBound`. -/
theorem exists_flat_improvement (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ r : ℝ, 0 < r →
      ∀ (w : Vec (n + 1) → ℝ) (W : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 r ∩ halfSpace e) w W →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (W x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) w W →
        ∀ q : Vec (n + 1), ∃ q' : Vec (n + 1),
          (∀ s : ℝ, 0 < s → s ≤ r →
            scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => w x - dot q' x) ≤
              C₁ * (s / r) ^ 2 *
                scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - dot q x)) ∧
          r * euclideanNorm (q' - q) ≤
            C₁ * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - dot q x) := by
  obtain ⟨K, hK, hreal⟩ := lemma335_real hd hΛ 1 1 le_rfl
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hT := traceBoundConst_nonneg (n := n) (k := 1) hΛ0
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (8 * (0 + 2)) * Real.sqrt ((1 / (8 * (0 + 2))) ^ (n + 1)) :=
    ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hK1 : 0 ≤ (1 + K) / κ := by positivity
  refine ⟨(1 + traceBoundConst n 1 Λ) * K + (1 + K) / κ, by nlinarith, ?_⟩
  intro A hA e he r hr w W hw hdiv hvan q
  have hsub : ∀ {t : ℝ}, t ≤ r → ball (0 : Vec (n + 1)) t ∩ halfSpace e ⊆ ball 0 r ∩ halfSpace e :=
    fun h x hx => ⟨lt_of_lt_of_le hx.1 h, hx.2⟩
  -- Lemma 3.35 at `m = 1` for `w − q·x`, data `−q·x`
  set Q₀ : MvPolynomial (Fin (n + 1)) ℝ := ∑ i, C (q i) * X i with hQ₀
  have hQ₀e : ∀ x, eval x Q₀ = dot q x := fun x => eval_sum_C_mul_X q x
  have hv : H1 (ball 0 r ∩ halfSpace e) (fun x => w x - dot q x) (fun x => W x - q) :=
    ⟨hw.1.sub (memLp_dot_halfBall e r q), hw.2.1.sub (memLp_const q),
      hasWeakGradient_sub hw.2.2 (hasWeakGradient_mono (subset_univ _) (hasWeakGradient_dot q))⟩
  have hvdiv : HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (W x - q))
      (fun _ => 0) := by
    have h := hdiv.sub ((hasWeakDivergence_const_field (A.mulVec q)).mono' (subset_univ _))
    simpa [Matrix.mulVec_sub] using h
  have hvan' : VanishesOnFrontierWithin (ball 0 r) (halfSpace e)
      (fun x => w x - dot q x - (0 - eval x Q₀))
      (fun x => W x - q - gradient (fun y => (0 : ℝ) - eval y Q₀) x) := by
    have e1 : (fun x => w x - dot q x - (0 - eval x Q₀)) = w := funext fun x => by
      rw [hQ₀e]; ring
    have e2 : (fun y => (0 : ℝ) - eval y Q₀) = fun y => dot (-q) y := funext fun y => by
      rw [hQ₀e]; simp [dot, Finset.sum_neg_distrib]
    have e3 : (fun x => W x - q - gradient (fun y => (0 : ℝ) - eval y Q₀) x) = W :=
      funext fun x => by rw [e2, gradient_dot_eq]; abel
    rw [e1, e3]; exact hvan
  obtain ⟨p, hp, hps⟩ := hreal A hA e he 1 one_pos r hr (fun _ => 0) contDiff_const
    ((totalDegree_taylorPoly_zero 1).trans (Nat.zero_le 1)) 0 le_rfl (fun x _ y _ => by
      rw [iteratedFDeriv_const_of_ne one_ne_zero]; simp) Q₀ (totalDegree_sum_C_mul_X_le q)
    (fun x => w x - dot q x) (fun x => W x - q) hv hvdiv hvan'
  have hps' : ∀ s : ℝ, 0 < s → s ≤ r →
      scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => w x - dot q x - p x) ≤
        K * (s / r) ^ 2 * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - dot q x) :=
    fun s hs hsr => by simpa only [mul_zero, add_zero] using hps s hs hsr
  obtain ⟨P, b, hPdeg, hPe, hpb⟩ := exists_poly_affine hp
  have hpL2 : ∀ t : ℝ, MemLp p 2 (volume.restrict (ball 0 t ∩ halfSpace e)) := fun t => by
    convert (memLp_const (p 0)).add (memLp_dot_halfBall e t b) using 1
    funext x
    exact hpb x
  have hY0 := scalarRms_nonneg (ball (0 : Vec (n + 1)) r ∩ halfSpace e) (fun x => w x - dot q x)
  refine ⟨q + b, fun s hs hsr => ?_, ?_⟩
  · -- the trace bound at the radius `s` for `q·x + p`
    have hbsub : ball (0 : Vec (n + 1)) s ⊆ ball 0 r := fun x hx => lt_of_lt_of_le hx hsr
    have hws := hw.mono (hsub hsr)
    have hSb : HomogenizedMatrixBounds (symmetricPart A) Λ := fun ξ => by
      rw [dot_symmetricPart_mulVec]; exact hA ξ
    have hdivS := (hasWeakDivergence_mulVec_iff_symmetricPart hws.2.2 A).1 (hdiv.mono' (hsub hsr))
    have hpP : (fun x => eval x P) ∈ harmonicPolys A 1 := by
      rw [show (fun x => eval x P) = p from funext fun x => (hPe x).symm]; exact hp
    have hPA : polyDivGrad A P = 0 := LinearMap.mem_ker.1
      (Submodule.mem_inf.1 ((mem_harmonicPolys_iff A hPdeg).1 hpP)).2
    have hQA : polyDivGrad A Q₀ = 0 := by
      have h : (fun x => eval x Q₀) ∈ harmonicPolys A 1 := by
        rw [show (fun x => eval x Q₀) = fun x => dot q x from funext hQ₀e]
        exact dot_mem_harmonicPolys A q
      exact LinearMap.mem_ker.1
        (Submodule.mem_inf.1 ((mem_harmonicPolys_iff A (totalDegree_sum_C_mul_X_le q)).1 h)).2
    obtain ⟨Qt, hQt⟩ : ∃ Qt : MvPolynomial (Fin (n + 1)) ℝ, Qt = -(Q₀ + P) := ⟨_, rfl⟩
    have hQtdeg : Qt.totalDegree ≤ 1 := by
      rw [hQt, totalDegree_neg]
      exact (totalDegree_add _ _).trans (max_le (totalDegree_sum_C_mul_X_le q) hPdeg)
    have hQtS : polyDivGrad (symmetricPart A) Qt = 0 := by
      rw [symmetricPart, polyDivGrad_symmPart, hQt, map_neg, map_add, hQA, hPA]; simp
    obtain ⟨τ, hτdeg, hτ⟩ := exists_chartTrace he Qt
    have hL := traceBound (k := 1) hΛ (symmetricPart_transpose A) hSb he hs
      (hτdeg.trans hQtdeg) hQtS (fun y => (hτ y).symm) hws.1 hws.2.1
      (HasWeakGradient.mono hbsub hvan) hdivS
    have e1 : (fun x => eval x Qt + w x) = fun x => w x - dot q x - p x := funext fun x => by
      rw [hQt, map_neg, map_add, hQ₀e, ← hPe]; ring
    rw [e1] at hL
    have h0 : |p 0| ≤ polyWeightedL1 s τ := by
      have h := abs_eval_le_polyWeightedL1 (r := s) (x := (0 : Fin n → ℝ))
        (fun i => by simpa using hs.le) τ
      rw [hτ, Prod.mk_zero_zero, map_zero, hQt, map_neg, map_add, hQ₀e, ← hPe, abs_neg] at h
      simpa [dot] using h
    -- `w − (q + b)·x = (w − q·x − p) + p(0)`
    have e2 : (fun x => w x - dot (q + b) x) = fun x => (w x - dot q x - p x) + p 0 :=
      funext fun x => by
        rw [hpb x]; simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
    have hm := (hws.1.sub (memLp_dot_halfBall e s q)).sub (hpL2 s)
    have hadd := scalarRms_add_le (f := fun x => w x - dot q x - p x) (g := fun _ => p 0) hm
      (memLp_const (p 0))
    rw [scalarRms_const_of (volume_halfBall_ne_zero he hs) (volume_halfBall_ne_top e s), ← e2]
      at hadd
    have hX0 := scalarRms_nonneg (ball (0 : Vec (n + 1)) s ∩ halfSpace e)
      (fun x => w x - dot q x - p x)
    have hstep := hps' s hs hsr
    have hS0 : 0 ≤ (1 + K) / κ * ((s / r) ^ 2 *
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - dot q x)) :=
      mul_nonneg hK1 (mul_nonneg (sq_nonneg _) hY0)
    calc _ ≤ (1 + traceBoundConst n 1 Λ) *
          scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => w x - dot q x - p x) := by
          nlinarith
      _ ≤ (1 + traceBoundConst n 1 Λ) * (K * (s / r) ^ 2 *
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - dot q x)) :=
          mul_le_mul_of_nonneg_left hstep (by linarith)
      _ ≤ _ := by nlinarith
  · -- the slope
    have hpE : (fun x => p 0 + dot b x) = p := funext fun x => (hpb x).symm
    have hsl := Lemma332.slope_le_scalarRms (U := halfSpace e) (δ := r) (ν := e)
      (le_refl (0 : ℝ)) (fun ρ hρ _ => halfSpace_cork he hρ) hr le_rfl b (p 0)
    rw [hpE, ← hκ] at hsl
    have h1 := scalarRms_sub_le (f := fun x => w x - dot q x)
      (g := fun x => w x - dot q x - p x) hv.1 (hv.1.sub (hpL2 r))
    rw [show (fun x => w x - dot q x - (w x - dot q x - p x)) = p from
      funext fun x => by ring] at h1
    have h2 := hps' r hr le_rfl
    rw [div_self hr.ne', one_pow, mul_one] at h2
    rw [add_sub_cancel_left]
    have hb : κ * (r * euclideanNorm b) ≤
        (1 + K) * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - dot q x) := by
      have : κ * r * euclideanNorm b = κ * (r * euclideanNorm b) := by ring
      linarith
    have hb' : r * euclideanNorm b ≤
        (1 + K) / κ * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - dot q x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]; linarith
    have : 0 ≤ (1 + traceBoundConst n 1 Λ) * K *
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - dot q x) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hY0
    nlinarith

/-- **One step of the proof of Lemma 3.32 on `H_e`**: (3.140) (the error
`a = ‖u − w‖_{L̲²(E_{ρ/2})}`) and (3.141) for `w − c` (`exists_flat_improvement` at the
radius `ρ/2`, from `q` to `q'`) give
`‖u − c − q'·x‖_{L̲²(E_{θρ})} ⩽ 4Cθ² 2^{d/2} ‖u − c − q·x‖_{L̲²(E_ρ)} + ((2θ)^{−d/2} + 4Cθ²) a`
and `|q' − q| ⩽ (2C/ρ) (a + 2^{d/2} ‖u − c − q·x‖_{L̲²(E_ρ)})` (the triangle inequality). -/
private theorem flat_step {e : Vec (n + 1)} (he : euclideanNorm e = 1) {C₁ θ ρ R c : ℝ}
    (hC₁ : 0 ≤ C₁) (hθ0 : 0 < θ) (hρ0 : 0 < ρ) (hθρ : θ * ρ ≤ ρ / 2) (hρR : ρ ≤ R)
    {u w : Vec (n + 1) → ℝ} (hu : MemLp u 2 (volume.restrict (ball 0 R ∩ halfSpace e)))
    (hw : MemLp w 2 (volume.restrict (ball 0 (ρ / 2) ∩ halfSpace e))) {q q' : Vec (n + 1)}
    (h1 : scalarRms volume (ball 0 (θ * ρ) ∩ halfSpace e) (fun x => w x - c - dot q' x) ≤
      C₁ * (θ * ρ / (ρ / 2)) ^ 2 *
        scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => w x - c - dot q x))
    (h2 : ρ / 2 * euclideanNorm (q' - q) ≤
      C₁ * scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => w x - c - dot q x)) :
    scalarRms volume (ball 0 (θ * ρ) ∩ halfSpace e) (fun x => u x - c - dot q' x) ≤
        4 * C₁ * θ ^ 2 * 2 ^ (((n + 1 : ℕ) : ℝ) / 2) *
            scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c - dot q x) +
          ((1 / (2 * θ)) ^ (((n + 1 : ℕ) : ℝ) / 2) + 4 * C₁ * θ ^ 2) *
            scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => u x - w x) ∧
      euclideanNorm (q' - q) ≤ 2 * C₁ / ρ *
        (scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => u x - w x) +
          2 ^ (((n + 1 : ℕ) : ℝ) / 2) *
            scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c - dot q x)) := by
  have hρ2 : 0 < ρ / 2 := by positivity
  have hθρ0 : 0 < θ * ρ := mul_pos hθ0 hρ0
  have hsub : ∀ {t T : ℝ}, t ≤ T →
      ball (0 : Vec (n + 1)) t ∩ halfSpace e ⊆ ball 0 T ∩ halfSpace e :=
    fun h x hx => ⟨lt_of_lt_of_le hx.1 h, hx.2⟩
  have hmem : ∀ {t T : ℝ} {f : Vec (n + 1) → ℝ}, t ≤ T →
      MemLp f 2 (volume.restrict (ball 0 T ∩ halfSpace e)) →
      MemLp f 2 (volume.restrict (ball 0 t ∩ halfSpace e)) :=
    fun h hf => hf.mono_measure (Measure.restrict_mono (hsub h) le_rfl)
  have hu2 : MemLp u 2 (volume.restrict (ball 0 (ρ / 2) ∩ halfSpace e)) :=
    hmem (by linarith) hu
  have huw := hu2.sub hw
  have hucq : MemLp (fun x => u x - c - dot q x) 2 (volume.restrict (ball 0 ρ ∩ halfSpace e)) :=
    ((hmem hρR hu).sub (memLp_const c)).sub (memLp_dot_halfBall e ρ q)
  -- `‖w − c − q·x‖_{L̲²(E_{ρ/2})} ⩽ a + 2^{d/2} ‖u − c − q·x‖_{L̲²(E_ρ)}`
  have hV : scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => w x - c - dot q x) ≤
      scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => u x - w x) +
        2 ^ (((n + 1 : ℕ) : ℝ) / 2) *
          scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c - dot q x) := by
    have h := scalarRms_sub_le (f := fun x => u x - c - dot q x) (g := fun x => u x - w x)
      (hmem (by linarith) hucq) huw
    rw [show (fun x => u x - c - dot q x - (u x - w x)) = fun x => w x - c - dot q x from
      funext fun x => by ring] at h
    have h3 := scalarRms_halfBall_dir_le he hρ2 (by linarith) hucq.integrable_sq
    rw [show ρ / (ρ / 2) = 2 by field_simp] at h3
    linarith
  have hV0 := scalarRms_nonneg (ball (0 : Vec (n + 1)) (ρ / 2) ∩ halfSpace e)
    (fun x => w x - c - dot q x)
  have hc4 : 0 ≤ 4 * C₁ * θ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hadd := scalarRms_add_le (f := fun x => u x - w x) (g := fun x => w x - c - dot q' x)
      (hmem hθρ huw) (hmem hθρ ((hw.sub (memLp_const c)).sub (memLp_dot_halfBall e _ q')))
    rw [show (fun x => u x - w x + (w x - c - dot q' x)) = fun x => u x - c - dot q' x from
      funext fun x => by ring] at hadd
    have h4 := scalarRms_halfBall_dir_le (f := fun x => u x - w x) he hθρ0 hθρ
      huw.integrable_sq
    rw [show ρ / 2 / (θ * ρ) = 1 / (2 * θ) by field_simp] at h4
    rw [show θ * ρ / (ρ / 2) = 2 * θ by field_simp] at h1
    have h5 : C₁ * (2 * θ) ^ 2 *
        scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => w x - c - dot q x) ≤
        4 * C₁ * θ ^ 2 * (scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => u x - w x) +
          2 ^ (((n + 1 : ℕ) : ℝ) / 2) *
            scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c - dot q x)) := by
      rw [show C₁ * (2 * θ) ^ 2 = 4 * C₁ * θ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hV hc4
    nlinarith
  · have h6 : ρ / 2 * euclideanNorm (q' - q) ≤ C₁ *
        (scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => u x - w x) +
          2 ^ (((n + 1 : ℕ) : ℝ) / 2) *
            scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c - dot q x)) :=
      h2.trans (mul_le_mul_of_nonneg_left hV hC₁)
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
    nlinarith

/-- **The iteration of the proof of Lemma 3.32** ("the rest of the proof is very similar to
Lemma 3.4", AKM 7752-7781), along the radii `θ^j R`: from the steps (3.140)-(3.141) at every
`ρ ∈ [X, R]` (the flatness `fl ρ q = ‖u − c − q·x‖_{L̲²(E_ρ)}` contracts with the factor
`4Cθ²2^{d/2}`, `Cθ ⩽ ½`, up to the error `b K ρ^{−κ} osc ρ`, and the slopes move by
`(2C/ρ)(K ρ^{−κ} osc ρ + 2^{d/2} fl ρ q)`), the recursion for `E₁ = fl/r`, the summation of the
slopes and the reabsorption of `M = max E₀` (`discrete_flatness_iteration`, with the sum of the
errors small: `hsmall`) give `r⁻¹ osc r ⩽ C R⁻¹ osc R` for `r ∈ [X, R]`. -/
private theorem flat_iteration {C₁ θ b β γ s₂ K κ X R D : ℝ} {osc : ℝ → ℝ}
    {fl : ℝ → Vec (n + 1) → ℝ} (hC₁ : 0 ≤ C₁) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcontr : 4 * C₁ * θ * s₂ ≤ 1 / 2) (hs₂1 : 1 ≤ s₂) (hb0 : 0 < b) (hβdef : β = b / θ)
    (hγdef : γ = 2 * C₁ * s₂) (hκ : 0 < κ) (hK : 0 ≤ K) (hX : 0 < X) (hXR : X ≤ R)
    (hD : 0 ≤ D) (hsmall : (2 * β + γ + 2 * γ * β) * (K * X ^ (-κ) / (θ ^ (-κ) - 1)) ≤ 1 / 2)
    (hosc0 : ∀ t, 0 ≤ osc t) (hfl0 : ∀ t q, 0 ≤ fl t q) (hflR : fl R 0 = osc R)
    (hDQ : ∀ t q, 0 < t → t ≤ R → osc t ≤ fl t q + euclideanNorm q * t)
    (hcomp : ∀ t ρ, 0 < t → t ≤ ρ → ρ ≤ R → osc t ≤ (ρ / t) ^ D * osc ρ)
    (hstep : ∀ ρ, X ≤ ρ → ρ ≤ R → ∀ q : Vec (n + 1), ∃ q' : Vec (n + 1),
      fl (θ * ρ) q' ≤ 4 * C₁ * θ ^ 2 * s₂ * fl ρ q + b * (K * ρ ^ (-κ) * osc ρ) ∧
      euclideanNorm (q' - q) ≤ 2 * C₁ / ρ * (K * ρ ^ (-κ) * osc ρ + s₂ * fl ρ q))
    {r : ℝ} (hXr : X ≤ r) (hrR : r ≤ R) :
    1 / r * osc r ≤ (1 / θ) ^ D * (1 / θ) * (2 * (2 + 2 * γ)) * (1 / R * osc R) := by
  have hR : 0 < R := lt_of_lt_of_le hX hXR
  have hβ0 : 0 < β := by rw [hβdef]; exact div_pos hb0 hθ0
  have hγ0 : 0 ≤ γ := by rw [hγdef]; exact mul_nonneg (mul_nonneg zero_le_two hC₁) (by linarith)
  obtain ⟨rr, hrr⟩ : ∃ rr : ℕ → ℝ, ∀ j, rr j = θ ^ j * R := ⟨_, fun j => rfl⟩
  have hrr0 : ∀ j, 0 < rr j := fun j => by rw [hrr]; positivity
  have hrr_succ : ∀ j, rr (j + 1) = θ * rr j := fun j => by rw [hrr, hrr, pow_succ]; ring
  have hrr_le : ∀ j, rr j ≤ R := fun j => by
    have : θ ^ j ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    rw [hrr]; nlinarith
  have hrr_anti : ∀ i j, i ≤ j → rr j ≤ rr i := fun i j hij => by
    rw [hrr, hrr]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0.le hθ1.le hij) hR.le
  have hex : ∀ t : ℝ, 0 < t → ∃ m, rr (m + 1) < t := by
    intro t ht
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos ht hR) hθ1
    refine ⟨m, lt_of_le_of_lt (hrr_anti m (m + 1) (Nat.le_succ m)) ?_⟩
    rw [hrr]
    rwa [lt_div_iff₀ hR] at hm
  classical
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, rr (J + 1) < X ∧ ∀ j ≤ J, X ≤ rr j := by
    refine ⟨Nat.find (hex X hX), Nat.find_spec (hex X hX), fun j hj => ?_⟩
    rcases j with _ | i
    · rw [hrr, pow_zero, one_mul]; exact hXR
    · exact not_lt.1 (Nat.find_min (hex X hX) (show i < Nat.find (hex X hX) by omega))
  have hstep' : ∀ (j : ℕ) (q : Vec (n + 1)), ∃ q' : Vec (n + 1), X ≤ rr j →
      fl (rr (j + 1)) q' ≤ 4 * C₁ * θ ^ 2 * s₂ * fl (rr j) q +
        b * (K * rr j ^ (-κ) * osc (rr j)) ∧
      euclideanNorm (q' - q) ≤ 2 * C₁ / rr j * (K * rr j ^ (-κ) * osc (rr j) +
        s₂ * fl (rr j) q) := by
    intro j q
    by_cases hj : X ≤ rr j
    · obtain ⟨q', h1, h2⟩ := hstep (rr j) hj (hrr_le j) q
      exact ⟨q', fun _ => ⟨by rw [hrr_succ]; exact h1, h2⟩⟩
    · exact ⟨q, fun h => absurd h hj⟩
  choose step hstep' using hstep'
  obtain ⟨seq, hseq0, hseqs⟩ : ∃ seq : ℕ → Vec (n + 1),
      seq 0 = 0 ∧ ∀ j, seq (j + 1) = step j (seq j) :=
    ⟨fun j => Nat.rec (0 : Vec (n + 1)) (fun j q => step j q) j, rfl, fun j => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ j, F j = fl (rr j) (seq j) := ⟨_, fun j => rfl⟩
  have hF0 : ∀ j, 0 ≤ F j := fun j => by rw [hF]; exact hfl0 _ _
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ j, G j = F j / rr j := ⟨_, fun j => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℝ, ∀ j, Q j = euclideanNorm (seq j) := ⟨_, fun j => rfl⟩
  obtain ⟨Dj, hDj⟩ : ∃ Dj : ℕ → ℝ, ∀ j, Dj j = osc (rr j) / rr j := ⟨_, fun j => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ∀ j, ε j = K * rr j ^ (-κ) := ⟨_, fun j => rfl⟩
  have hG0 : ∀ j, 0 ≤ G j := fun j => by rw [hG]; exact div_nonneg (hF0 j) (hrr0 j).le
  have hD0 : ∀ j, 0 ≤ Dj j := fun j => by rw [hDj]; exact div_nonneg (hosc0 _) (hrr0 j).le
  have hε0 : ∀ j, 0 ≤ ε j := fun j => by
    rw [hε]; exact mul_nonneg hK (Real.rpow_nonneg (hrr0 j).le _)
  -- the recursion for `E₁`
  have hrecG : ∀ j < J, G (j + 1) ≤ G j / 2 + β * ε j * Dj j := by
    intro j hj
    have h := (hstep' j (seq j) (hJ2 j hj.le)).1
    rw [← hseqs, ← hF, ← hF] at h
    have hr0 := hrr0 j
    have hθr : 0 < θ * rr j := mul_pos hθ0 hr0
    rw [hG, hG, hε, hDj, hβdef, hrr_succ]
    have e : (4 * C₁ * θ ^ 2 * s₂ * F j + b * (K * rr j ^ (-κ) * osc (rr j))) / (θ * rr j) =
        (4 * C₁ * θ * s₂) * (F j / rr j) + b / θ * (K * rr j ^ (-κ)) * (osc (rr j) / rr j) := by
      field_simp
    have hFr := div_nonneg (hF0 j) hr0.le
    calc F (j + 1) / (θ * rr j)
        ≤ (4 * C₁ * θ ^ 2 * s₂ * F j + b * (K * rr j ^ (-κ) * osc (rr j))) / (θ * rr j) :=
          div_le_div_of_nonneg_right h hθr.le
      _ = _ := e
      _ ≤ F j / rr j / 2 + b / θ * (K * rr j ^ (-κ)) * (osc (rr j) / rr j) := by nlinarith
  -- the slopes
  have hrecQ : ∀ j < J, Q (j + 1) ≤ Q j + γ * (ε j * Dj j + G j) := by
    intro j hj
    have h := (hstep' j (seq j) (hJ2 j hj.le)).2
    rw [← hseqs, ← hF] at h
    have hr0 := hrr0 j
    have htri : Q (j + 1) ≤ Q j + euclideanNorm (seq (j + 1) - seq j) := by
      rw [hQ, hQ]
      have := euclideanNorm_add_le_add (seq j) (seq (j + 1) - seq j)
      rwa [add_sub_cancel] at this
    have heq : 2 * C₁ / rr j * (K * rr j ^ (-κ) * osc (rr j) + s₂ * F j) =
        2 * C₁ * (ε j * Dj j + s₂ * G j) := by
      rw [hε, hDj, hG]; field_simp
    have hle : 2 * C₁ * (ε j * Dj j + s₂ * G j) ≤ γ * (ε j * Dj j + G j) := by
      rw [hγdef]
      have h1 := mul_nonneg (sub_nonneg.2 hs₂1) (mul_nonneg hC₁ (mul_nonneg (hε0 j) (hD0 j)))
      have h2 : 2 * C₁ * s₂ * (ε j * Dj j + G j) - 2 * C₁ * (ε j * Dj j + s₂ * G j) =
          2 * ((s₂ - 1) * (C₁ * (ε j * Dj j))) := by ring
      linarith
    linarith
  have hDQ' : ∀ j ≤ J, Dj j ≤ G j + Q j := by
    intro j _
    have hr0 := hrr0 j
    have h := hDQ (rr j) (seq j) hr0 (hrr_le j)
    rw [← hF, ← hQ] at h
    rw [hDj, hG, div_add' _ _ _ hr0.ne', div_le_div_iff_of_pos_right hr0]
    exact h
  have hQ0 : Q 0 = 0 := by
    rw [hQ, hseq0]; simp [euclideanNorm, euclideanSq, dot]
  have hE : ∑ j ∈ Finset.range J, ε j ≤ K * X ^ (-κ) / (θ ^ (-κ) - 1) := by
    have hJ' : X ≤ θ ^ J * R := by rw [← hrr]; exact hJ2 J le_rfl
    have h := sum_rpow_neg_le hθ0 hθ1 hκ hR hX hJ'
    have e : ∑ j ∈ Finset.range J, ε j = K * ∑ j ∈ Finset.range J, (θ ^ j * R) ^ (-κ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hε, hrr]
    rw [e, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h hK
  -- summation and reabsorption
  have hit := discrete_flatness_iteration hβ0.le hγ0 hG0 hD0 hε0 hrecG hrecQ hDQ' hQ0 hE hsmall
  have hG00 : G 0 = 1 / R * osc R := by
    rw [hG, hF, hseq0, hrr, pow_zero, one_mul, hflR]; ring
  -- locate `r` between two consecutive radii
  have hr0 : 0 < r := lt_of_lt_of_le hX hXr
  obtain ⟨j₀, hj₀1, hj₀2⟩ : ∃ j₀ : ℕ, rr (j₀ + 1) < r ∧ r ≤ rr j₀ := by
    refine ⟨Nat.find (hex r hr0), Nat.find_spec (hex r hr0), ?_⟩
    rcases hj : Nat.find (hex r hr0) with _ | i
    · rw [hrr, pow_zero, one_mul]; exact hrR
    · have := Nat.find_min (hex r hr0) (show i < Nat.find (hex r hr0) by omega)
      exact not_lt.1 this
  have hj₀J : j₀ ≤ J := by
    by_contra hcon
    have h1 := hrr_anti (J + 1) j₀ (by omega)
    linarith
  have hratio : rr j₀ / r ≤ 1 / θ := by
    rw [hrr_succ] at hj₀1
    rw [div_le_div_iff₀ hr0 hθ0]; linarith
  have hratio0 : 0 ≤ rr j₀ / r := div_nonneg (hrr0 j₀).le hr0.le
  have hcmp := hcomp r (rr j₀) hr0 hj₀2 (hrr_le j₀)
  have hDj₀ : osc (rr j₀) / rr j₀ ≤ 2 * (2 + 2 * γ) * (1 / R * osc R) := by
    have := hit j₀ hj₀J; rw [hDj, hG00] at this; exact this
  have hθi : 0 ≤ 1 / θ := div_nonneg zero_le_one hθ0.le
  have hfac : (rr j₀ / r) ^ D * (rr j₀ / r) ≤ (1 / θ) ^ D * (1 / θ) :=
    mul_le_mul (Real.rpow_le_rpow hratio0 hratio hD) hratio hratio0 (Real.rpow_nonneg hθi _)
  have hDn : 0 ≤ osc (rr j₀) / rr j₀ := div_nonneg (hosc0 _) (hrr0 j₀).le
  have hrj := hrr0 j₀
  have e1 : 1 / r * ((rr j₀ / r) ^ D * osc (rr j₀)) =
      (rr j₀ / r) ^ D * (rr j₀ / r) * (osc (rr j₀) / rr j₀) := by
    field_simp
  calc 1 / r * osc r ≤ 1 / r * ((rr j₀ / r) ^ D * osc (rr j₀)) :=
        mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = (rr j₀ / r) ^ D * (rr j₀ / r) * (osc (rr j₀) / rr j₀) := e1
    _ ≤ (1 / θ) ^ D * (1 / θ) * (2 * (2 + 2 * γ) * (1 / R * osc R)) :=
        mul_le_mul hfac hDj₀ hDn (mul_nonneg (Real.rpow_nonneg hθi _) hθi)
    _ = _ := by ring

/-- **Theorem 3.26 at `U = H_e` with constant data** (filled gap G8, module docstring), (3.114)
with `g = c`, `ε = 1`: for `d ⩾ 2`, `Λ > 1`, `s ∈ (0, d)` there are `C(s, d, Λ)` and `C_X`, and for
every unit `e` and law `P` a random scale `X ⩽ O_s(C_X)`, `X = max(X_{3.31}, H)`, with: for a.e.
`a`, every `R ⩾ X`, every `a`-harmonic `u ∈ H¹(E_R)` with `u = c` on `B_R ∩ ∂H_e` and every
`r ∈ [X, R]`, `r⁻¹ ‖u − c‖_{L̲²(E_r)} ⩽ C R⁻¹ ‖u − c‖_{L̲²(E_R)}`. Proof of Theorem 3.26 from
Lemmas 3.31 and 3.32 (AKM 7783): `exists_approx` ((3.140)), `exists_flat_improvement` ((3.141)),
`flat_step`, `flat_iteration`; `H` makes the sum of the errors `C r^{−α(d−s)}` small. -/
theorem theorem_3_26_halfSpace {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧ ∀ e : Vec d, euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ R : ℝ, X a ≤ R → ∀ (c : ℝ) (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 R ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - c) G →
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          1 / r * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - c) ≤
            C / R * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - c) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hd0 : 0 < n + 1 := by omega
  obtain ⟨α, hα, h31⟩ := lemma_3_31_half_space (n + 1) Λ hd hΛ
  obtain ⟨C31, hC31, h31s⟩ := h31 s hs hsd
  obtain ⟨C₁, hC₁, himp⟩ := exists_flat_improvement hd hΛ.le
  have hC₁0 : 0 ≤ C₁ := by linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = α * (((n + 1 : ℕ) : ℝ) - s) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact mul_pos hα (by linarith)
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ((n + 1 : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDdef]; positivity
  obtain ⟨s₂, hs₂def⟩ : ∃ s₂ : ℝ, s₂ = 2 ^ D := ⟨_, rfl⟩
  have hs₂1 : 1 ≤ s₂ := by rw [hs₂def]; exact Real.one_le_rpow one_le_two hD
  have hCs : 1 ≤ C₁ * s₂ := by nlinarith
  -- `θ` with `Cθ = ½` (AKM 7744)
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 1 / (16 * (C₁ * s₂)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; exact div_pos one_pos (by linarith)
  have hcontr : 4 * C₁ * θ * s₂ ≤ 1 / 2 := by
    have : 4 * C₁ * θ * s₂ = 1 / 4 := by rw [hθdef]; field_simp; ring
    linarith
  have hθ4 : θ ≤ 1 / 4 := by
    rw [hθdef, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hθ1 : θ < 1 := by linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (1 / (2 * θ)) ^ D + 4 * C₁ * θ ^ 2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hbdef]
    have := Real.rpow_pos_of_pos (div_pos one_pos (mul_pos two_pos hθ0)) D
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC₁0) (sq_nonneg θ)
    linarith
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = b / θ := ⟨_, rfl⟩
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = 2 * C₁ * s₂ := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγdef]; linarith
  obtain ⟨H, hH1, hH⟩ := exists_scale_rpow_le
    ((2 * β + γ + 2 * γ * β) * C31 / (θ ^ (-κ) - 1)) (by norm_num : (0 : ℝ) < 1 / 2) hκ
  have hθi : 0 ≤ 1 / θ := div_nonneg zero_le_one hθ0.le
  refine ⟨(1 / θ) ^ D * (1 / θ) * (2 * (2 + 2 * γ)), (2 : ℝ) ^ s⁻¹ * max C31 (H / Real.log 2 ^ s⁻¹),
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hθi _) hθi) (by linarith), by positivity,
    fun e he P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X, hXos, hX1, hae⟩ := h31s e he P hP
  have hHos : OsBound P (fun _ => H) s (H / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (by linarith) (Eventually.of_forall fun _ => le_rfl)
  refine ⟨fun a => max (X a) H, osBound_max hXos hHos, fun a => le_max_of_le_right hH1, ?_⟩
  filter_upwards [hae] with a ha
  intro R hR c u G hu hdiv hvan r hr hrR
  have hX0 : 0 < max (X a) H := lt_of_lt_of_le one_pos (le_max_of_le_right hH1)
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  have hsub : ∀ {t T : ℝ}, t ≤ T →
      ball (0 : Vec (n + 1)) t ∩ halfSpace e ⊆ ball 0 T ∩ halfSpace e :=
    fun h x hx => ⟨lt_of_lt_of_le hx.1 h, hx.2⟩
  have hvL2 : ∀ t : ℝ, t ≤ R →
      MemLp (fun x => u x - c) 2 (volume.restrict (ball 0 t ∩ halfSpace e)) := fun t ht => by
    exact (hu.1.mono_measure (Measure.restrict_mono (hsub ht) le_rfl)).sub (memLp_const c)
  have hsmall : (2 * β + γ + 2 * γ * β) * (C31 * max (X a) H ^ (-κ) / (θ ^ (-κ) - 1)) ≤ 1 / 2 := by
    have h := hH (max (X a) H) (le_max_right _ _)
    convert h using 1; ring
  have hflR : scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - c - dot 0 x) =
      scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - c) := by
    congr 1; funext x; simp [dot]
  have hDQ : ∀ (t : ℝ) (q : Vec (n + 1)), 0 < t → t ≤ R →
      scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - c) ≤
        scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - c - dot q x) +
          euclideanNorm q * t := by
    intro t q ht htR
    have h := scalarRms_add_le (f := fun x => u x - c - dot q x) (g := fun x => dot q x)
      ((hvL2 t htR).sub (memLp_dot_halfBall e t q)) (memLp_dot_halfBall e t q)
    rw [show (fun x => u x - c - dot q x + dot q x) = fun x => u x - c from
      funext fun x => by ring] at h
    have hb : scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => dot q x) ≤
        euclideanNorm q * t :=
      Lemma332.scalarRms_le_of_forall_abs_le (volume_halfBall_ne_top e t)
        (mul_nonneg (zero_le_euclideanNorm q) ht.le) fun x hx => by
          have h1 : euclideanNorm (x - 0) < t := hx.1
          rw [sub_zero] at h1
          exact (abs_dot_le_euclideanNorm_mul_euclideanNorm q x).trans
            (mul_le_mul_of_nonneg_left h1.le (zero_le_euclideanNorm q))
    linarith
  have hcomp : ∀ t ρ, 0 < t → t ≤ ρ → ρ ≤ R →
      scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - c) ≤
        (ρ / t) ^ D * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c) :=
    fun t ρ ht htρ hρR => by
      rw [hDdef]; exact scalarRms_halfBall_dir_le he ht htρ (hvL2 ρ hρR).integrable_sq
  have hstep : ∀ ρ, max (X a) H ≤ ρ → ρ ≤ R → ∀ q : Vec (n + 1), ∃ q' : Vec (n + 1),
      scalarRms volume (ball 0 (θ * ρ) ∩ halfSpace e) (fun x => u x - c - dot q' x) ≤
          4 * C₁ * θ ^ 2 * s₂ *
            scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c - dot q x) +
        b * (C31 * ρ ^ (-κ) * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c)) ∧
      euclideanNorm (q' - q) ≤ 2 * C₁ / ρ *
        (C31 * ρ ^ (-κ) * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c) +
          s₂ * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c - dot q x)) := by
    intro ρ hρ hρR q
    have hρ1 : 1 ≤ ρ := (le_max_of_le_right hH1).trans hρ
    have hρ0 : 0 < ρ := by linarith
    have hbρ : ball (0 : Vec (n + 1)) ρ ⊆ ball 0 R := fun x hx => lt_of_lt_of_le hx hρR
    have hvanρ : VanishesOnFrontierWithin (ball 0 ρ) (halfSpace e)
        (fun x => u x - (fun _ => c) x) (fun x => G x - gradient (fun _ => c) x) := by
      simp only [gradient_const_eq_zero, sub_zero]
      exact HasWeakGradient.mono hbρ hvan
    -- (3.140): Lemma 3.31 at `H_e` at the radius `ρ`, data `c`
    obtain ⟨w, W, hw1, hw2, hw3, hw4⟩ := HalfSpace350.exists_approx hd0 he ha
      ((le_max_left _ _).trans hρ) hρ0 (contDiff_const (c := c)) (hu.mono (hsub hρR))
      (hdiv.mono' (hsub hρR)) hvanρ
    simp only [gradient_const_eq_zero, sub_zero] at hw3
    rw [← hκdef] at hw4
    have hC0 : 0 ≤ C31 * ρ ^ (-κ) := mul_nonneg hC31.le (Real.rpow_nonneg hρ0.le _)
    rw [tangentialGradientSup_const, mul_zero, add_zero, ← ENNReal.ofReal_mul hC0,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (scalarRms_nonneg _ _))] at hw4
    -- (3.141) for `w − c` at the radius `ρ/2`
    have hρ2 : 0 < ρ / 2 := by positivity
    have hw1' : H1 (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => w x - c) W :=
      ⟨hw1.1.sub (memLp_const c), hw1.2.1, hasWeakGradient_sub_const hw1.2.2 c⟩
    obtain ⟨q', hq1, hq2⟩ := himp (homogenizedMatrix P) hbd e he (ρ / 2) hρ2
      (fun x => w x - c) W hw1' hw2 hw3 q
    have hθρ : θ * ρ ≤ ρ / 2 := by nlinarith
    obtain ⟨hA1, hA2⟩ := flat_step he hC₁0 hθ0 hρ0 hθρ hρR hu.1 hw1.1
      (hq1 (θ * ρ) (by positivity) hθρ) hq2
    rw [← hDdef, ← hs₂def, ← hbdef] at hA1
    rw [← hDdef, ← hs₂def] at hA2
    have ha0 : scalarRms volume (ball 0 (ρ / 2) ∩ halfSpace e) (fun x => u x - w x) ≤
        C31 * ρ ^ (-κ) * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => u x - c) := hw4
    refine ⟨q', hA1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha0 hb0.le)),
      hA2.trans (mul_le_mul_of_nonneg_left (add_le_add ha0 le_rfl)
        (div_nonneg (by linarith) hρ0.le))⟩
  have key := flat_iteration
    (osc := fun t => scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - c))
    (fl := fun t q => scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - c - dot q x))
    hC₁0 hθ0 hθ1 hcontr hs₂1 hb0 hβdef hγdef hκ hC31.le hX0 hR hD hsmall
    (fun _ => scalarRms_nonneg _ _) (fun _ _ => scalarRms_nonneg _ _) hflR hDQ hcomp hstep hr hrR
  refine key.trans_eq ?_
  ring

/-- **(i)₀ on half balls: `A_0(H_e)` is the constants** (filled gap G8, AKM 6019-6024): for a.e.
`a`, every `u ∈ A_0(H_e)` with trace `c` has `‖u − c‖_{L̲²(E_R)} = 0` for every `R`, since for
`r ⩾ X`, `r⁻¹ ‖u − c‖_{L̲²(E_r)} ⩽ C limsup_R R⁻¹ ‖u − c‖_{L̲²(E_R)} = 0`
(`theorem_3_26_halfSpace`; the growth of `u` is `o(R)`). -/
theorem halfSpaceGrowthSpace_zero {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ}
    (hs : 0 < s) (hsd : s < d) :
    ∃ CX : ℝ, 0 < CX ∧ ∀ e : Vec d, euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ u ∈ halfSpaceGrowthSpace a e 0, ∃ c : ℝ, ∀ R : ℝ, 0 < R →
        scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - c) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, CX, hC, hCX, h326⟩ := theorem_3_26_halfSpace hd hΛ hs hsd
  refine ⟨CX, hCX, fun e he P hP => ?_⟩
  obtain ⟨X, hXos, hX1, hae⟩ := h326 e he P hP
  refine ⟨X, hXos, hX1, ?_⟩
  filter_upwards [hae] with a ha
  intro u ⟨⟨Pu, hPu, hPR⟩, hgrow⟩
  have hPC : Pu = MvPolynomial.C (Pu.coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hPu)
  have hPc : ∀ y, eval y Pu = Pu.coeff 0 := fun y => by nth_rewrite 1 [hPC]; exact eval_C _
  refine ⟨Pu.coeff 0, ?_⟩
  set c := Pu.coeff 0 with hcdef
  have hmain : ∀ t, X a ≤ t →
      scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - c) = 0 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ((hX1 a).trans ht)
    have hbound : ∀ R : ℝ, t ≤ R →
        1 / t * scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => u x - c) ≤
          C * ((R ^ (0 + 1))⁻¹ * scalarRms volume (ball 0 R ∩ halfSpace e) u) +
            C * |c| * R⁻¹ := by
      intro R hR
      have hR0 : 0 < R := lt_of_lt_of_le ht0 hR
      obtain ⟨G, hG1, hGdiv, hGvan⟩ := hPR R hR0
      simp only [hPc, gradient_const_eq_zero, sub_zero] at hGvan
      have h1 := ha R (ht.trans hR) c u G hG1 hGdiv hGvan t ht hR
      have h2 := scalarRms_sub_le (f := u) (g := fun _ => c) hG1.1 (memLp_const c)
      rw [scalarRms_const_of (volume_halfBall_ne_zero he hR0) (volume_halfBall_ne_top e R)] at h2
      calc _ ≤ C / R * scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - c) := h1
        _ ≤ C / R * (scalarRms volume (ball 0 R ∩ halfSpace e) u + |c|) :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg hC hR0.le)
        _ = _ := by rw [zero_add, pow_one]; ring
    have hlim : Tendsto (fun R : ℝ => C * ((R ^ (0 + 1))⁻¹ *
        scalarRms volume (ball 0 R ∩ halfSpace e) u) + C * |c| * R⁻¹) atTop (𝓝 0) := by
      have h1 := hgrow.const_mul C
      have h2 := tendsto_inv_atTop_zero.const_mul (C * |c|)
      simpa using h1.add h2
    have h0 := ge_of_tendsto hlim (eventually_ge_atTop t |>.mono hbound)
    rw [one_div, inv_mul_le_iff₀ ht0, mul_zero] at h0
    exact le_antisymm h0 (scalarRms_nonneg _ _)
  intro R hR
  have hT := hmain (max R (X a)) (le_max_right _ _)
  obtain ⟨G, hG1, -, -⟩ := hPR (max R (X a)) (lt_of_lt_of_le hR (le_max_left _ _))
  have hle := scalarRms_halfBall_dir_le (f := fun x => u x - c) he hR (le_max_left R (X a))
    (hG1.1.sub (memLp_const c)).integrable_sq
  rw [hT, mul_zero] at hle
  exact le_antisymm hle (scalarRms_nonneg _ _)

/-- A constant belongs to `Ā_k(H_e)`. -/
theorem const_mem_halfSpaceHarmonicSpace (A : Mat (n + 1)) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) (k : ℕ) (c : ℝ) :
    (fun _ => c) ∈ halfSpaceHarmonicSpace A e k := by
  refine ⟨⟨MvPolynomial.C c, by rw [totalDegree_C]; exact Nat.zero_le k, fun R _ => ?_⟩, ?_⟩
  · refine ⟨fun _ => 0, ⟨memLp_const c, MemLp.zero,
      hasWeakGradient_mono (subset_univ _) (hasWeakGradient_const c)⟩, ?_, ?_⟩
    · simpa only [Matrix.mulVec_zero] using
        (hasWeakDivergence_const_field (0 : Vec (n + 1))).mono' (subset_univ _)
    · simp only [eval_C, sub_self, gradient_const_eq_zero]
      simpa [VanishesOnFrontierWithin, Set.indicator] using
        hasWeakGradient_mono (subset_univ (ball (0 : Vec (n + 1)) R))
          (hasWeakGradient_const (0 : ℝ))
  · have h : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * |c|) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (n := k + 1)
        (by omega))).mul_const |c|
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [scalarRms_const_of (volume_halfBall_ne_zero he hr) (volume_halfBall_ne_top e r)]

/-- **(i)₀ on half balls in the form (3.148)** (filled gap G8): for a.e. `a`, every
`u ∈ A_0(H_e)` has `p = c ∈ Ā_0(H_e)` (its trace) with `‖u − p‖_{L̲²(E_R)} = 0`, hence
`‖u − p‖_{L̲²(E_R)} ⩽ C R^{−δ} ‖p‖_{L̲²(E_R)}` for every `δ`, `C ⩾ 0` and `R ⩾ X`. -/
theorem statementI_zero {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ CX : ℝ, 0 < CX ∧ ∀ e : Vec d, euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ u ∈ halfSpaceGrowthSpace a e 0, ∃ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e 0,
        ∀ δ C : ℝ, 0 ≤ C → ∀ R : ℝ, X a ≤ R →
          scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
            C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨CX, hCX, h0⟩ := halfSpaceGrowthSpace_zero hd hΛ hs hsd
  refine ⟨CX, hCX, fun e he P hP => ?_⟩
  obtain ⟨X, hXos, hX1, hae⟩ := h0 e he P hP
  refine ⟨X, hXos, hX1, ?_⟩
  filter_upwards [hae] with a ha
  intro u hu
  obtain ⟨c, hc⟩ := ha u hu
  refine ⟨fun _ => c, const_mem_halfSpaceHarmonicSpace _ he 0 c, fun δ C hC R hR => ?_⟩
  rw [hc R (lt_of_lt_of_le one_pos ((hX1 a).trans hR))]
  have hR0 : 0 < R := lt_of_lt_of_le one_pos ((hX1 a).trans hR)
  exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hR0.le _)) (scalarRms_nonneg _ _)

end HalfSpace338

end QSH
