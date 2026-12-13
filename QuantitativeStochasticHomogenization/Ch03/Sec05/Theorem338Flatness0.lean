import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Base
import QuantitativeStochasticHomogenization.Ch03.Sec05.GrowthIterationHalfBall
import QuantitativeStochasticHomogenization.Ch03.Sec03.GrowthIterationHigher

/-!
# (3.146)⁰: the flatness over the zero-trace polynomials `Ā_k⁰` (plan row H11.5)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (Exercise 3.39, AKM 7962-7966), ruling qa-358r G9d
(lc-chk2, `coord-check-qa-358r`; CONFIRMED by lc-coord2): for zero boundary data the iteration of
the proof of (3.48) on `H_e` runs with the flatness of (3.146) taken over
`Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}`, on both sides.

* `zeroTraceHarmonicPolys A e k`: `Ā_k⁰` as a linear subspace of `Ā_k`
  (`zeroTraceHarmonicPolys_le`), finite-dimensional (`finiteDimensional_zeroTraceHarmonicPolys`);
  the infimum `zeroTraceFlatness` over it is attained (`exists_eq_zeroTraceFlatness`), so the
  near-minimizer selection of the iteration stays in `Ā_k⁰`.
* `lemma_3_37_zeroTrace`: (3.146)⁰, by Lemma 3.37's printed proof (AKM 7902-7916) with `p ∈ Ā_k⁰`,
  through `lemma335_real_trace` at `g = 0` (the frozen `lemma_3_35` is unchanged).
* `H50_zeroTrace_halfSpace`: (3.146)⁰ above the random scale of Lemma 3.31 at `H_e`, in the shape of
  `equation_3_50` / `HalfSpace347.H50_halfSpace`.

Filled gap (G9d; lc-chk2 qa-358r: ACCEPT): Theorem 3.38 is left as Exercise 3.39 ('follows closely
that of Theorem 3.8', AKM 7962-7966); on H_e the iteration of the proof of (3.48) (AKM 6545-6583) is
run with the flatness of (3.146) taken over the zero-trace polynomials
Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}, for zero boundary data. The printed proof of Lemma 3.35
(AKM 7848-7880) gives a zero-trace approximant when g = 0 (q = 0, and the Taylor polynomial of v_r
vanishes on ∂H_e), and (ii)_k preserves the trace, so every correction has zero trace. With the
infimum over all of Ā_k, the corrections carry nonzero polynomial traces whose data terms in
(3.146) do not decay at the rate θ^{(k+1−δ/2)(n−j)} for k ⩾ 1.
-/

open MeasureTheory Filter Set MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpaceFlat0

variable {d : ℕ}

/-! ## `Ā_k⁰` -/

/-- `Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}`, the `A`-harmonic polynomials of degree at most `k`
vanishing on `∂H_e = {x · e = 0}`, as a linear subspace of functions. -/
def zeroTraceHarmonicPolys (A : Mat d) (e : Vec d) (k : ℕ) : Submodule ℝ (Vec d → ℝ) where
  carrier := {p | p ∈ harmonicPolys A k ∧ ∀ x, dot x e = 0 → p x = 0}
  zero_mem' := ⟨zero_mem_harmonicPolys A k, fun _ _ => rfl⟩
  add_mem' := fun hp hq => ⟨add_mem_harmonicPolys hp.1 hq.1, fun x hx => by
    show _ + _ = (0 : ℝ)
    rw [hp.2 x hx, hq.2 x hx, add_zero]⟩
  smul_mem' := fun c _ hp => ⟨const_mul_mem_harmonicPolys hp.1 c, fun x hx => by
    show c * _ = (0 : ℝ)
    rw [hp.2 x hx, mul_zero]⟩

theorem mem_zeroTraceHarmonicPolys {A : Mat d} {e : Vec d} {k : ℕ} {p : Vec d → ℝ} :
    p ∈ zeroTraceHarmonicPolys A e k ↔ p ∈ harmonicPolys A k ∧ ∀ x, dot x e = 0 → p x = 0 :=
  Iff.rfl

/-- `Ā_k⁰` is a subspace of `Ā_k`. -/
theorem zeroTraceHarmonicPolys_le (A : Mat d) (e : Vec d) (k : ℕ) :
    zeroTraceHarmonicPolys A e k ≤ harmonicPolysSubmodule A k :=
  fun _ hp => hp.1

/-- `Ā_k⁰` is finite-dimensional. -/
theorem finiteDimensional_zeroTraceHarmonicPolys (A : Mat d) (e : Vec d) (k : ℕ) :
    FiniteDimensional ℝ (zeroTraceHarmonicPolys A e k) :=
  haveI := finiteDimensional_harmonicPolysSubmodule A k
  Submodule.finiteDimensional_of_le (zeroTraceHarmonicPolys_le A e k)

/-- The flatness over `Ā_k⁰` on `E_r = B_r ∩ H_e`:
`inf_{p ∈ Ā_k⁰} ‖u − p‖_{L̲²(E_r)}`. -/
def zeroTraceFlatness (A : Mat d) (e : Vec d) (k : ℕ) (u : Vec d → ℝ) (r : ℝ) : ℝ :=
  ⨅ p : zeroTraceHarmonicPolys A e k,
    scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)

theorem zeroTraceFlatness_nonneg (A : Mat d) (e : Vec d) (k : ℕ) (u : Vec d → ℝ) (r : ℝ) :
    0 ≤ zeroTraceFlatness A e k u r :=
  Real.iInf_nonneg fun _ => scalarRms_nonneg _ _

theorem zeroTraceFlatness_le {A : Mat d} {e : Vec d} {k : ℕ} (u : Vec d → ℝ) (r : ℝ)
    {p : Vec d → ℝ} (hp : p ∈ zeroTraceHarmonicPolys A e k) :
    zeroTraceFlatness A e k u r ≤
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - p x) :=
  ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact scalarRms_nonneg _ _⟩
    (⟨p, hp⟩ : zeroTraceHarmonicPolys A e k)

/-- **The minimizer over `Ā_k⁰`**: the infimum `zeroTraceFlatness` is attained (orthogonal
projection in `L²(E_r)` onto the finite-dimensional `Ā_k⁰`), so the near-minimizer selection of
the iteration can be taken in `Ā_k⁰` (ruling qa-358r G9d, condition 2). -/
theorem exists_eq_zeroTraceFlatness (A : Mat d) (e : Vec d) (k : ℕ) {u : Vec d → ℝ} {r : ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) r ∩ halfSpace e))) :
    ∃ p ∈ zeroTraceHarmonicPolys A e k,
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - p x) =
        zeroTraceFlatness A e k u r := by
  classical
  set V := zeroTraceHarmonicPolys A e k
  have := finiteDimensional_zeroTraceHarmonicPolys A e k
  set μ := volume.restrict (ball (0 : Vec d) r ∩ halfSpace e) with hμ
  have hmemV : ∀ f : V, MemLp (f : Vec d → ℝ) 2 μ := fun f => by
    obtain ⟨⟨⟨P, -, hPe⟩, -⟩, -⟩ := f.2
    rw [funext hPe]; exact (HalfSpace346.memLp_eval_halfBall P e r).1
  let T : V →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f => (hmemV f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl) }
  have hTf : ∀ f, T f = (hmemV f).toLp _ := fun f => rfl
  set K := LinearMap.range T
  have hK : IsComplete (K : Set (Lp ℝ 2 μ)) := Submodule.complete_of_finiteDimensional K
  obtain ⟨v, hvK, hv⟩ := K.exists_norm_eq_iInf_of_complete_subspace hK (hu.toLp u)
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hvK
  refine ⟨f, f.2, le_antisymm ?_ (zeroTraceFlatness_le u r f.2)⟩
  have hN : ∀ g : V, scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => u x - (g : Vec d → ℝ) x) =
      Real.sqrt (volume.real (ball (0 : Vec d) r ∩ halfSpace e))⁻¹ * ‖hu.toLp u - T g‖ :=
    fun g => by
      have h := scalarRms_eq_mul_norm_toLp (U := ball (0 : Vec d) r ∩ halfSpace e)
        (g := fun x => u x - (g : Vec d → ℝ) x) (hu.sub (hmemV g))
      rw [h, hTf, ← MemLp.toLp_sub]
      rfl
  have : Nonempty V := ⟨0⟩
  refine le_ciInf fun p => ?_
  rw [hN f, hN p]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [hv]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    (⟨T p, LinearMap.mem_range_self T _⟩ : (K : Set (Lp ℝ 2 μ)))

/-! ## (3.146)⁰: Lemma 3.37 with the flatness over `Ā_k⁰` -/

variable {n : ℕ}

private theorem eval_taylorPoly_zero (k : ℕ) (x : Vec (n + 1)) :
    eval x (PDE.taylorPoly (fun _ : Vec (n + 1) => (0 : ℝ)) k) = 0 := by
  rw [PDE.eval_taylorPoly]
  exact Finset.sum_eq_zero fun j _ => by simp

/-- **One step of Lemma 3.37 on `Ā_m⁰`** (AKM 7906-7910 at `g = 0`): Lemma 3.35 at radius `ρ`
(`lemma335_real_trace` at `g = 0`, `k = 1`, `γ = 1`, Hölder bound `0`, data `0 − P`) applied to
`w − P`, `P ∈ Ā_m⁰`, for an `ā`-harmonic `w` vanishing on `B_ρ ∩ ∂H_e`. The approximant `p` has the
trace `T_1 0 − P = 0` on `∂H_e`, so `p ∈ Ā_m⁰`; the data term is `0`. -/
private theorem halfBall_step_zeroTrace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ ρ : ℝ, 0 < ρ →
      ∀ (w : Vec (n + 1) → ℝ) (W : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 ρ ∩ halfSpace e) w W →
        HasWeakDivergence (ball 0 ρ ∩ halfSpace e) (fun x => A.mulVec (W x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 ρ) (halfSpace e) w W →
      ∀ P ∈ zeroTraceHarmonicPolys A e m, ∃ p ∈ zeroTraceHarmonicPolys A e m,
        ∀ s : ℝ, 0 < s → s ≤ ρ →
          scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => w x - P x - p x) ≤
            C * (s / ρ) ^ (m + 1) *
              scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => w x - P x) := by
  obtain ⟨C, hC, h35⟩ := lemma335_real_trace hd hΛ 1 m le_rfl
  refine ⟨C, hC, ?_⟩
  intro A hA e he ρ hρ w W hw hdiv hvan P hP
  obtain ⟨Q, hQdeg, hPQ⟩ := hP.1.1
  have hPf : P = fun x => eval x Q := funext hPQ
  have hP0 := hP.2
  have hPh := hP.1
  subst hPf
  set E := ball (0 : Vec (n + 1)) ρ ∩ halfSpace e with hEdef
  have hEo : IsOpen E := (isOpen_ball 0 ρ).inter (halfSpace_isOpen e)
  have hEb : Bornology.IsBounded E := (isBounded_ball 0 ρ).subset inter_subset_left
  have hQ1 := HalfSpace335.h1_eval_poly hEo hEb Q
  have hdivQ : HasWeakDivergence E
      (fun x => A.mulVec (W x - gradient (fun y => eval y Q) x)) (fun _ => 0) := by
    have h := HasWeakDivergence.sub hdiv (hasWeakDivergence_eval_of_harmonicPolys hPh hρ e)
    have e1 : (fun x => A.mulVec (W x) - A.mulVec (gradient (fun y => eval y Q) x)) =
        fun x => A.mulVec (W x - gradient (fun y => eval y Q) x) :=
      funext fun x => (Matrix.mulVec_sub A _ _).symm
    have e2 : (fun _ : Vec (n + 1) => (0 : ℝ) - 0) = fun _ => 0 := funext fun _ => sub_zero 0
    rw [e1, e2] at h
    exact h
  have hQd : Differentiable ℝ (fun x : Vec (n + 1) => eval x Q) :=
    (PDE.contDiff_eval_mvPolynomial Q (n := 1)).differentiable one_ne_zero
  have hvanQ : VanishesOnFrontierWithin (ball 0 ρ) (halfSpace e)
      (fun x => (w x - eval x Q) - ((fun _ => (0 : ℝ)) x - eval x Q))
      (fun x => (W x - gradient (fun y => eval y Q) x) -
        gradient (fun y => (fun _ => (0 : ℝ)) y - eval y Q) x) := by
    have e1 : (fun x => (w x - eval x Q) - ((fun _ => (0 : ℝ)) x - eval x Q)) = w :=
      funext fun x => by ring
    have e2 : (fun x => (W x - gradient (fun y => eval y Q) x) -
        gradient (fun y => (fun _ => (0 : ℝ)) y - eval y Q) x) = W :=
      funext fun x => by
        rw [HalfSpace335.gradient_sub_of_differentiable (differentiable_const 0) hQd x,
          HalfSpace338.gradient_const_eq_zero]
        abel
    rw [e1, e2]; exact hvan
  obtain ⟨p, hp, hptr, hps⟩ := h35 A hA e he 1 one_pos ρ hρ (fun _ => 0) contDiff_const
    ((HalfSpace338.totalDegree_taylorPoly_zero 1).trans (Nat.zero_le m)) 0 le_rfl
    (fun x _ y _ => by rw [iteratedFDeriv_const_of_ne one_ne_zero]; simp) Q hQdeg _ _
    (hw.sub hQ1) hdivQ hvanQ
  refine ⟨p, ⟨hp, fun x hx => ?_⟩, fun s hs hsρ => ?_⟩
  · rw [hptr x hx, eval_taylorPoly_zero, show eval x Q = 0 from hP0 x hx, sub_zero]
  · simpa only [mul_zero, add_zero] using hps s hs hsρ

/-- **(3.146)⁰, real form** for `α > 0`: with the bound (3.145)⁰ as `‖u − w_r‖_{L̲²(E_{r/2})} ⩽ Q`
for an `ā`-harmonic `w_r` vanishing on `B_{r/2} ∩ ∂H_e`,
`inf_{Ā_m⁰} ‖u − p‖_{L̲²(E_{θr})} ⩽ ¼ θ^{m+1−α/2} inf_{Ā_m⁰} ‖u − p‖_{L̲²(E_r)} + C Q`.
Lemma 3.37's printed proof (AKM 7902-7916) with `p ∈ Ā_m⁰`: the step `halfBall_step_zeroTrace` at
radius `r/2` and `t = θr`, `θ = (4M)^{−2/α}` (`exists_theta_l337`), and the triangle inequality. -/
theorem lemma337_zeroTrace_real (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (m : ℕ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 < C ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ r : ℝ, 0 < r →
      ∀ u : Vec (n + 1) → ℝ, MemLp u 2 (volume.restrict (ball 0 r ∩ halfSpace e)) →
      ∀ (w : Vec (n + 1) → ℝ) (W : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 (r / 2) ∩ halfSpace e) w W →
        HasWeakDivergence (ball 0 (r / 2) ∩ halfSpace e) (fun x => A.mulVec (W x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e) w W →
      ∀ Q : ℝ, scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => u x - w x) ≤ Q →
        zeroTraceFlatness A e m u (θ * r) ≤
          1 / 4 * θ ^ ((m : ℝ) + 1 - α / 2) * zeroTraceFlatness A e m u r + C * Q := by
  obtain ⟨C35, hC35, h35⟩ := halfBall_step_zeroTrace hd hΛ m
  set D : ℝ := 2 ^ (n + 1) with hDdef
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  set M := C35 * 2 ^ (m + 1) * D with hMdef
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC35 (one_le_pow₀ (by norm_num))) hD
  obtain ⟨θ, hθ0, hθ12, hθα⟩ := exists_theta_l337 hα hα1 hM
  set L : ℝ := (1 / (2 * θ)) ^ (((n + 1 : ℕ) : ℝ) / 2) with hLdef
  have hL0 : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  set C := L + C35 * (2 * θ) ^ (m + 1) with hCdef
  have hC0 : 0 < C := by positivity
  have hθpow : 1 / 4 * θ ^ ((m : ℝ) + 1 - α / 2) = M * θ ^ (m + 1) := by
    rw [Real.rpow_sub hθ0, hθα, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    field_simp
  refine ⟨θ, C, hθ0, hθ12, hC0, ?_⟩
  intro A hA e he r hr u hu w W hw hdiv hvan Q hQ
  have hr2 : 0 < r / 2 := half_pos hr
  have hθr : 0 < θ * r := mul_pos hθ0 hr
  have hθr2 : θ * r ≤ r / 2 := by nlinarith
  set E := ball (0 : Vec (n + 1)) r ∩ halfSpace e with hEdef
  set E2 := ball (0 : Vec (n + 1)) (r / 2) ∩ halfSpace e with hE2def
  set Eθ := ball (0 : Vec (n + 1)) (θ * r) ∩ halfSpace e with hEθdef
  have hE2E : E2 ⊆ E := fun x hx => ⟨lt_of_lt_of_le hx.1 (half_le_self hr.le), hx.2⟩
  have hEθE2 : Eθ ⊆ E2 := fun x hx => ⟨lt_of_lt_of_le hx.1 hθr2, hx.2⟩
  have hm2 := Measure.restrict_mono hE2E (le_refl (volume : Measure (Vec (n + 1))))
  have hmθ := Measure.restrict_mono hEθE2 (le_refl (volume : Measure (Vec (n + 1))))
  have hQ0 : 0 ≤ Q := (scalarRms_nonneg _ _).trans hQ
  have huw2 : MemLp (fun x => u x - w x) 2 (volume.restrict E2) := (hu.mono_measure hm2).sub hw.1
  have hpoly : ∀ (q : Vec (n + 1) → ℝ), q ∈ harmonicPolys A m → ∀ t : ℝ,
      MemLp q 2 (volume.restrict (ball 0 t ∩ halfSpace e)) := fun q hq t => by
    obtain ⟨P, -, hPe⟩ := hq.1
    rw [funext hPe]; exact (HalfSpace346.memLp_eval_halfBall P e t).1
  -- the bound for each `p ∈ Ā_m⁰`
  have key : ∀ p : zeroTraceHarmonicPolys A e m,
      zeroTraceFlatness A e m u (θ * r) ≤
        M * θ ^ (m + 1) * scalarRms volume E (fun x => u x - (p : Vec (n + 1) → ℝ) x) +
          C * Q := by
    intro p
    obtain ⟨p₂, hp₂, hps⟩ := h35 A hA e he (r / 2) hr2 w W hw hdiv hvan p p.2
    have hq : (fun x => (p : Vec (n + 1) → ℝ) x + p₂ x) ∈ zeroTraceHarmonicPolys A e m :=
      add_mem p.2 hp₂
    have hpE2 := hpoly p p.2.1 (r / 2)
    have hwPp : MemLp (fun x => w x - (p : Vec (n + 1) → ℝ) x - p₂ x) 2 (volume.restrict E2) :=
      (hw.1.sub hpE2).sub (hpoly p₂ hp₂.1 (r / 2))
    -- `‖u − (p + p₂)‖_{E_{θr}} ⩽ ‖u − w‖_{E_{θr}} + ‖w − p − p₂‖_{E_{θr}}`
    have h1 : scalarRms volume Eθ (fun x => u x - ((p : Vec (n + 1) → ℝ) x + p₂ x)) ≤
        scalarRms volume Eθ (fun x => u x - w x) +
          scalarRms volume Eθ (fun x => w x - (p : Vec (n + 1) → ℝ) x - p₂ x) := by
      have h := scalarRms_add_le (huw2.mono_measure hmθ) (hwPp.mono_measure hmθ)
      have e1 : (fun x => (u x - w x) + (w x - (p : Vec (n + 1) → ℝ) x - p₂ x)) =
          fun x => u x - ((p : Vec (n + 1) → ℝ) x + p₂ x) := funext fun x => by ring
      rwa [e1] at h
    have h2 : scalarRms volume Eθ (fun x => u x - w x) ≤ L * Q := by
      refine (scalarRms_halfBall_dir_le he hθr hθr2 huw2.integrable_sq).trans ?_
      rw [show r / 2 / (θ * r) = 1 / (2 * θ) by field_simp]
      exact mul_le_mul_of_nonneg_left hQ hL0.le
    have h3 := hps (θ * r) hθr hθr2
    rw [show θ * r / (r / 2) = 2 * θ by field_simp] at h3
    -- `‖w − p‖_{E_{r/2}} ⩽ 2^{d/2}‖u − p‖_{E_r} + Q`
    have h4 : scalarRms volume E2 (fun x => w x - (p : Vec (n + 1) → ℝ) x) ≤
        D * scalarRms volume E (fun x => u x - (p : Vec (n + 1) → ℝ) x) + Q := by
      have huP : MemLp (fun x => u x - (p : Vec (n + 1) → ℝ) x) 2 (volume.restrict E) :=
        hu.sub (hpoly p p.2.1 r)
      have h := scalarRms_sub_le (huP.mono_measure hm2) huw2
      have e1 : (fun x => (u x - (p : Vec (n + 1) → ℝ) x) - (u x - w x)) =
          fun x => w x - (p : Vec (n + 1) → ℝ) x := funext fun x => by ring
      rw [e1] at h
      refine h.trans (add_le_add ?_ hQ)
      refine (scalarRms_halfBall_dir_le he hr2 (half_le_self hr.le) huP.integrable_sq).trans ?_
      rw [show r / (r / 2) = 2 by field_simp]
      refine mul_le_mul_of_nonneg_right ?_ (scalarRms_nonneg _ _)
      calc (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ 2 ^ (((n + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.cast_nonneg
              (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))])
        _ = D := Real.rpow_natCast 2 (n + 1)
    have hR0 := scalarRms_nonneg E (fun x => u x - (p : Vec (n + 1) → ℝ) x)
    set R := scalarRms volume E (fun x => u x - (p : Vec (n + 1) → ℝ) x)
    have hc : C35 * (2 * θ) ^ (m + 1) * D = M * θ ^ (m + 1) := by
      rw [hMdef, mul_pow]; ring
    calc zeroTraceFlatness A e m u (θ * r)
        ≤ scalarRms volume Eθ (fun x => u x - ((p : Vec (n + 1) → ℝ) x + p₂ x)) :=
          zeroTraceFlatness_le u (θ * r) hq
      _ ≤ L * Q + C35 * (2 * θ) ^ (m + 1) * (D * R + Q) :=
          h1.trans (add_le_add h2 (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))))
      _ = M * θ ^ (m + 1) * R + (L + C35 * (2 * θ) ^ (m + 1)) * Q := by rw [← hc]; ring
  -- the infimum over `p`
  have ha : 0 < M * θ ^ (m + 1) := by positivity
  rw [hθpow]
  have hne : Nonempty (zeroTraceHarmonicPolys A e m) := ⟨0⟩
  set I := zeroTraceFlatness A e m u (θ * r)
  have hinf : (I - C * Q) / (M * θ ^ (m + 1)) ≤ zeroTraceFlatness A e m u r := by
    unfold zeroTraceFlatness
    exact le_ciInf fun p => by rw [div_le_iff₀ ha]; linarith [key p]
  rw [div_le_iff₀ ha] at hinf
  linarith

/-- **(3.146)⁰**: Lemma 3.37 (AKM 7884-7916) for zero boundary data with the flatness over the
zero-trace polynomials `Ā_m⁰` on BOTH sides (ruling qa-358r G9d, condition 1). For `α ∈ [0, 1]`
there are `θ(α, m, d, Λ) ∈ (0, ½)` and `C(α, m, d, Λ)` such that, for `K ⩾ 1`, `r > 0`,
`u ∈ L²(E_r)` and an `ā`-harmonic `w_r ∈ H¹(E_{r/2})` with `w_r = 0` on `B_{r/2} ∩ ∂H_e` and
(3.145) at `g = 0`, `‖u − w_r‖_{L̲²(E_{r/2})} ⩽ K r^{−α} ‖u‖_{L̲²(E_r)}`,
`inf_{p ∈ Ā_m⁰} ‖u − p‖_{L̲²(E_{θr})} ⩽ ¼ θ^{m+1−α/2} inf_{p ∈ Ā_m⁰} ‖u − p‖_{L̲²(E_r)}
 + C K r^{−α} ‖u‖_{L̲²(E_r)}`.
This is the per-radius form of Lemma 3.37's statement (no `X`, `R`: (3.145)⁰ is assumed at the
one radius `r`; equivalent, with weaker hypotheses, to the form over `r ∈ [X, R]` of `lemma_3_37`).
Proof: Lemma 3.37's printed proof with `p ∈ Ā_m⁰`, Lemma 3.35 in the form `lemma335_real_trace`
(Lemma 3.35 with its trace clause) at `g = 0` (its approximant has zero trace; the frozen
`lemma_3_35` is unchanged)
(`lemma337_zeroTrace_real`); for `α = 0` (print slip of `θ`, as in `lemma337_of_le`) `p = 0`,
`θ = ¼`, `C = 4^{d/2}`.

Filled gap (G9d; lc-chk2 qa-358r: ACCEPT): Theorem 3.38 is left as Exercise 3.39 ('follows closely
that of Theorem 3.8', AKM 7962-7966); on H_e the iteration of the proof of (3.48) (AKM 6545-6583) is
run with the flatness of (3.146) taken over the zero-trace polynomials
Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}, for zero boundary data. The printed proof of Lemma 3.35
(AKM 7848-7880) gives a zero-trace approximant when g = 0 (q = 0, and the Taylor polynomial of v_r
vanishes on ∂H_e), and (ii)_k preserves the trace, so every correction has zero trace. With the
infimum over all of Ā_k, the corrections carry nonzero polynomial traces whose data terms in
(3.146) do not decay at the rate θ^{(k+1−δ/2)(n−j)} for k ⩾ 1. -/
theorem lemma_3_37_zeroTrace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (m : ℕ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 ≤ C ∧ ∀ K : ℝ, 1 ≤ K →
      ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ r : ℝ, 0 < r →
      ∀ u : Vec (n + 1) → ℝ, MemLp u 2 (volume.restrict (ball 0 r ∩ halfSpace e)) →
      ∀ (w : Vec (n + 1) → ℝ) (W : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 (r / 2) ∩ halfSpace e) w W →
        HasWeakDivergence (ball 0 (r / 2) ∩ halfSpace e) (fun x => A.mulVec (W x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e) w W →
        scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => u x - w x) ≤
          K * r ^ (-α) * scalarRms volume (ball 0 r ∩ halfSpace e) u →
        zeroTraceFlatness A e m u (θ * r) ≤
          1 / 4 * θ ^ ((m : ℝ) + 1 - α / 2) * zeroTraceFlatness A e m u r +
            C * K * r ^ (-α) * scalarRms volume (ball 0 r ∩ halfSpace e) u := by
  rcases hα0.eq_or_lt with hα | hα
  · -- `α = 0`: `p = 0`, `θ = ¼`
    subst hα
    refine ⟨1 / 4, (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2), by norm_num, by norm_num, by positivity,
      ?_⟩
    intro K hK A _ e he r hr u hu _ _ _ _ _ _
    have h1 : zeroTraceFlatness A e m u (1 / 4 * r) ≤
        scalarRms volume (ball 0 (1 / 4 * r) ∩ halfSpace e) u := by
      have h := zeroTraceFlatness_le (A := A) (e := e) (k := m) u (1 / 4 * r)
        (Submodule.zero_mem _)
      simpa only [Pi.zero_apply, sub_zero] using h
    have h2 := scalarRms_halfBall_dir_le he (by positivity : 0 < 1 / 4 * r)
      (by linarith : 1 / 4 * r ≤ r) hu.integrable_sq
    rw [show r / (1 / 4 * r) = 4 by field_simp] at h2
    have hS := scalarRms_nonneg (ball (0 : Vec (n + 1)) r ∩ halfSpace e) u
    have hF := zeroTraceFlatness_nonneg A e m u r
    have hc : 0 ≤ (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by positivity
    rw [neg_zero, Real.rpow_zero, mul_one]
    have h3 : (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) *
        scalarRms volume (ball 0 r ∩ halfSpace e) u ≤
        (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * K * scalarRms volume (ball 0 r ∩ halfSpace e) u := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hS hK) hc
    have h4 : 0 ≤ 1 / 4 * (1 / 4 : ℝ) ^ ((m : ℝ) + 1 - 0 / 2) * zeroTraceFlatness A e m u r :=
      mul_nonneg (by positivity) hF
    linarith
  · obtain ⟨θ, C, hθ0, hθ12, hC0, hreal⟩ := lemma337_zeroTrace_real hd hΛ hα hα1 m
    refine ⟨θ, C, hθ0, hθ12, hC0.le, ?_⟩
    intro K _ A hA e he r hr u hu w W hw hdiv hvan hb
    exact (hreal A hA e he r hr u hu w W hw hdiv hvan _ hb).trans_eq (by ring)

/-- **(3.146)⁰ above the random scale of Lemma 3.31 at `H_e`** (the shape of `equation_3_50` and
`HalfSpace347.H50_halfSpace`, for the iteration of H12a/H12b): for `d ⩾ 2`, `Λ > 1`, `s ∈ (0, d)`
and every `δ ∈ (0, δ₀]`, `δ₀ = min(α(d − s), 1)` (`α` of Lemma 3.31), there are
`θ(δ, m, d, Λ) ∈ (0, ½)`, `C(s, δ, m, d, Λ)` and, for every unit `e`, a random scale `X ⩽ O_s(C)`
such that for a.e. `a`, every `m`, every `r ⩾ X` and every `a`-harmonic `u ∈ H¹(E_r)` with `u = 0`
on `B_r ∩ ∂H_e`,
`inf_{Ā_m⁰} ‖u − p‖_{L̲²(E_{θr})} ⩽ ¼ θ^{m+1−δ/2} inf_{Ā_m⁰} ‖u − p‖_{L̲²(E_r)}
 + C r^{−δ} ‖u‖_{L̲²(E_r)}`.
Proof as `HalfSpace350.equation_3_50_halfSpace`: Lemma 3.31 at `H_e` at the radius `r` with the
data `0` (`exists_approx`; filled gaps G1, G2) gives (3.145) at `g = 0` with
`K = max(C_{3.31}, 1)`, and (3.146)⁰ (`lemma_3_37_zeroTrace`, `α = δ`) concludes.

Filled gap (G9d; lc-chk2 qa-358r: ACCEPT): Theorem 3.38 is left as Exercise 3.39 ('follows closely
that of Theorem 3.8', AKM 7962-7966); on H_e the iteration of the proof of (3.48) (AKM 6545-6583) is
run with the flatness of (3.146) taken over the zero-trace polynomials
Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}, for zero boundary data. The printed proof of Lemma 3.35
(AKM 7848-7880) gives a zero-trace approximant when g = 0 (q = 0, and the Taylor polynomial of v_r
vanishes on ∂H_e), and (ii)_k preserves the trace, so every correction has zero trace. With the
infimum over all of Ā_k, the corrections carry nonzero polynomial traces whose data terms in
(3.146) do not decay at the rate θ^{(k+1−δ/2)(n−j)} for k ⩾ 1. -/
theorem H50_zeroTrace_halfSpace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < (n + 1 : ℕ)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (θ C : ℕ → ℝ) (CX : ℝ), 0 < CX ∧ (∀ m, 0 < θ m ∧ θ m < 1 / 2 ∧ 0 ≤ C m) ∧
    ∀ e : Vec (n + 1), euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField (n + 1) Λ), LawHypotheses P →
    ∃ X : CoefficientField (n + 1) Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ (m : ℕ) (r : ℝ), X a ≤ r →
      ∀ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 r ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => (a x).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) u G →
        zeroTraceFlatness (homogenizedMatrix P) e m u (θ m * r) ≤
          1 / 4 * θ m ^ ((m : ℝ) + 1 - δ / 2) *
              zeroTraceFlatness (homogenizedMatrix P) e m u r +
            C m * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) u := by
  have hd0 : 0 < n + 1 := by omega
  obtain ⟨α, hα, h31⟩ := lemma_3_31_half_space (n + 1) Λ hd hΛ
  obtain ⟨C31, hC31, h31s⟩ := h31 s hs hsd
  have hds : 0 < ((n + 1 : ℕ) : ℝ) - s := by linarith
  refine ⟨min (α * (((n + 1 : ℕ) : ℝ) - s)) 1, lt_min (mul_pos hα hds) one_pos,
    min_le_right _ _, fun δ hδ0 hδδ₀ => ?_⟩
  have hδα : δ ≤ α * (((n + 1 : ℕ) : ℝ) - s) := hδδ₀.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδδ₀.trans (min_le_right _ _)
  choose θ C37 hθ0 hθ1 hC37 h37 using fun m : ℕ =>
    lemma_3_37_zeroTrace hd hΛ.le hδ0.le hδ1 m
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max C31 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact le_max_right _ _
  refine ⟨θ, fun m => C37 m * K, C31, hC31,
    fun m => ⟨hθ0 m, hθ1 m, mul_nonneg (hC37 m) (by linarith)⟩, fun e he P hP => ?_⟩
  obtain ⟨X, hXos, hX1, hae⟩ := h31s e he P hP
  refine ⟨X, hXos, hX1, ?_⟩
  filter_upwards [hae] with a ha
  intro m r hXr u G hH1 hdiv hvan
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  have hr1 : 1 ≤ r := (hX1 a).trans hXr
  have hr0 : 0 < r := by linarith
  have hvan0 : VanishesOnFrontierWithin (ball 0 r) (halfSpace e)
      (fun x => u x - (fun _ => (0 : ℝ)) x) (fun x => G x - gradient (fun _ => (0 : ℝ)) x) := by
    simp only [HalfSpace338.gradient_const_eq_zero, sub_zero]
    exact hvan
  -- Lemma 3.31 at `H_e` at the radius `r`, data `0`
  obtain ⟨w, W, hw1, hw2, hw3, hw4⟩ := HalfSpace350.exists_approx hd0 he ha hXr hr0
    (contDiff_const (c := (0 : ℝ))) hH1 hdiv hvan0
  simp only [HalfSpace338.gradient_const_eq_zero, sub_zero] at hw3
  have hw4' : ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ halfSpace e)
        (fun x => u x - w x)) ≤
      ENNReal.ofReal (C31 * r ^ (-(α * (((n + 1 : ℕ) : ℝ) - s)))) *
        (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) u) + ENNReal.ofReal r * 0) := by
    simpa only [sub_zero, HalfSpace338.tangentialGradientSup_const] using hw4
  have hC0 : 0 ≤ C31 * r ^ (-(α * (((n + 1 : ℕ) : ℝ) - s))) :=
    mul_nonneg hC31.le (Real.rpow_nonneg hr0.le _)
  rw [mul_zero, add_zero, ← ENNReal.ofReal_mul hC0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (scalarRms_nonneg _ _))] at hw4'
  have hb : scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => u x - w x) ≤
      K * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) u := by
    rw [hK]
    exact hw4'.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg hδα)) (Real.rpow_nonneg hr0.le _)
      (by positivity)) (scalarRms_nonneg _ _))
  exact (h37 m K hK1 (homogenizedMatrix P) hbd e he r hr0 u hH1.1 w W hw1 hw2 hw3 hb).trans_eq
    (by ring)

end HalfSpaceFlat0

end QSH
