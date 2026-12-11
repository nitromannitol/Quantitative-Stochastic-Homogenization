import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma36

/-!
# Lemma 3.37

`lemma_3_37`: the approved `Lemma337Statement`, by the printed proof (AKM lines 7902-7916):
Lemma 3.35 at radius `r/2` applied to `w_r − p`, `p ∈ Ā_k` (data `g − p`), at `t = θr`, and the
triangle inequality with (3.145). Print slips (CORRESPONDENCE): the display uses `B_t` for `E_t` and
`E_{r/2}` on the right; `θ = (C 2^{k+3+d/2})^{−2/α}` (the `2^{k+1}` of the radius `r/2` sits in the
generic `C`); for `α = 0` the printed `θ` is undefined and (3.146) holds with `p = g(0)` for every
`θ` and `C ⩾ θ^{−d/2}`; `E_r ∩ ∂H_e` in (3.145) is read `B_r ∩ ∂H_e`.
-/

open Set Filter Topology MvPolynomial MeasureTheory

noncomputable section

namespace QSH

open HalfSpace335

theorem iteratedHolderSeminorm_mono {d k : ℕ} {γ : ℝ} {S' S : Set (Vec d)} (h : S' ⊆ S)
    (g : Vec d → ℝ) : iteratedHolderSeminorm k γ S' g ≤ iteratedHolderSeminorm k γ S g := by
  unfold iteratedHolderSeminorm
  exact iSup₂_mono' fun x hx => ⟨x, h hx, iSup₂_mono' fun y hy => ⟨y, h hy, le_rfl⟩⟩

variable {n : ℕ}

private theorem gradient_sub_l337 {f g : Vec (n + 1) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : Vec (n + 1)) :
    gradient (fun y => f y - g y) x = gradient f x - gradient g x := by
  funext i
  simp only [gradient, coordinateDerivative, Pi.sub_apply]
  rw [fderiv_fun_sub (hf x) (hg x)]
  rfl

theorem bddBelow_scalarRms_harmonicPolys (A : Mat (n + 1)) (m : ℕ) (U : Set (Vec (n + 1)))
    (u : Vec (n + 1) → ℝ) :
    BddBelow (range fun p : harmonicPolys A m =>
      scalarRms volume U (fun x => u x - (p : Vec (n + 1) → ℝ) x)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact scalarRms_nonneg _ _⟩

/-- **One step of Lemma 3.37 for `w_r − p`**: Lemma 3.35 at radius `ρ` applied to `w − P` with
data `g − P`, `P ∈ Ā_m` (AKM 7906-7910). -/
theorem halfBall_step_sub_poly (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k m : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → ∀ ρ : ℝ, 0 < ρ →
      ∀ g : Vec (n + 1) → ℝ, ContDiff ℝ k g → (PDE.taylorPoly g k).totalDegree ≤ m →
      iteratedHolderSeminorm k γ (ball 0 ρ ∩ frontier (halfSpace e)) g ≠ ⊤ →
      ∀ (w : Vec (n + 1) → ℝ) (W : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 ρ ∩ halfSpace e) w W →
        HasWeakDivergence (ball 0 ρ ∩ halfSpace e) (fun x => A.mulVec (W x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 ρ) (halfSpace e) (fun x => w x - g x)
          (fun x => W x - gradient g x) →
      ∀ P : MvPolynomial (Fin (n + 1)) ℝ, P.totalDegree ≤ m →
        (fun x => eval x P) ∈ harmonicPolys A m →
        ∃ p ∈ harmonicPolys A m, ∀ s : ℝ, 0 < s → s ≤ ρ →
          scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => w x - eval x P - p x) ≤
            C * (s / ρ) ^ (m + 1) *
                scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => w x - eval x P) +
              C * (ρ / s) ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ ((k : ℝ) + γ) *
                (iteratedHolderSeminorm k γ (ball 0 ρ ∩ frontier (halfSpace e)) g).toReal := by
  obtain ⟨C, hC, h35⟩ := lemma335_real hd hΛ k m hk
  refine ⟨C, hC, ?_⟩
  intro A hA e he γ hγ ρ hρ g hg hTm hfin w W hw hdiv hvan P hPdeg hPharm
  set E := ball (0 : Vec (n + 1)) ρ ∩ halfSpace e with hEdef
  have hEo : IsOpen E := (isOpen_ball 0 ρ).inter (halfSpace_isOpen e)
  have hEb : Bornology.IsBounded E := (isBounded_ball 0 ρ).subset inter_subset_left
  have hP1 := h1_eval_poly hEo hEb P
  have hdivP : HasWeakDivergence E
      (fun x => A.mulVec (W x - gradient (fun y => eval y P) x)) (fun _ => 0) := by
    have h := HasWeakDivergence.sub hdiv (hasWeakDivergence_eval_of_harmonicPolys hPharm hρ e)
    have e1 : (fun x => A.mulVec (W x) - A.mulVec (gradient (fun y => eval y P) x)) =
        fun x => A.mulVec (W x - gradient (fun y => eval y P) x) :=
      funext fun x => (Matrix.mulVec_sub A _ _).symm
    have e2 : (fun _ : Vec (n + 1) => (0 : ℝ) - 0) = fun _ => 0 := funext fun _ => sub_zero 0
    rw [e1, e2] at h
    exact h
  have hPd : Differentiable ℝ (fun x : Vec (n + 1) => eval x P) :=
    (PDE.contDiff_eval_mvPolynomial P (n := 1)).differentiable one_ne_zero
  have hgd : Differentiable ℝ g := (hg.of_le (by exact_mod_cast hk)).differentiable one_ne_zero
  have hvanP : VanishesOnFrontierWithin (ball 0 ρ) (halfSpace e)
      (fun x => (w x - eval x P) - (g x - eval x P))
      (fun x => (W x - gradient (fun y => eval y P) x) -
        gradient (fun y => g y - eval y P) x) := by
    have e1 : (fun x => (w x - eval x P) - (g x - eval x P)) = fun x => w x - g x :=
      funext fun x => by ring
    have e2 : (fun x => (W x - gradient (fun y => eval y P) x) -
        gradient (fun y => g y - eval y P) x) = fun x => W x - gradient g x :=
      funext fun x => by rw [gradient_sub_l337 hgd hPd x]; abel
    rw [e1, e2]; exact hvan
  obtain ⟨p, hp, hps⟩ := h35 A hA e he γ hγ ρ hρ g hg hTm _ ENNReal.toReal_nonneg
    (frob_sub_le_of_iteratedHolderSeminorm hfin) P hPdeg _ _ (hw.sub hP1) hdivP hvanP
  exact ⟨p, hp, hps⟩

/-- `θ = (4M)^{−2/α}` satisfies `θ^{α/2} = (4M)⁻¹` and `θ < 1/2`. -/
theorem exists_theta_l337 {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {M : ℝ} (hM : 1 ≤ M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ θ ^ (α / 2) = (4 * M)⁻¹ := by
  have h4M : 0 < 4 * M := by linarith
  refine ⟨(4 * M) ^ (-2 / α), Real.rpow_pos_of_pos h4M _, ?_, ?_⟩
  · by_contra hθ
    push Not at hθ
    have h1 : (1 / 2 : ℝ) ^ (α / 2) ≤ ((4 * M) ^ (-2 / α)) ^ (α / 2) :=
      Real.rpow_le_rpow (by norm_num) hθ (by positivity)
    have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (α / 2) := by
      conv_lhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    rw [← Real.rpow_mul h4M.le, show -2 / α * (α / 2) = -1 by field_simp, Real.rpow_neg_one] at h1
    have h3 : (4 * M)⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  · rw [← Real.rpow_mul h4M.le, show -2 / α * (α / 2) = -1 by field_simp, Real.rpow_neg_one]

/-- **Lemma 3.37, real form** for `α > 0` and approximation by `Ā_m`, `m ⩾ k` (Lemma 3.37 is
`m = k`), with the bound (3.145) as `‖u − w_r‖_{L̲²(E_{r/2})} ⩽ Q`. The printed proof: Lemma 3.35 at
radius `r/2` applied to `w_r − p` (`halfBall_step_sub_poly`) at `t = θr`, `θ = (4M)^{−2/α}`, and the
triangle inequality (AKM 7902-7916). -/
theorem lemma337_real (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (k m : ℕ) (hk : 1 ≤ k) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 < C ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → ∀ r : ℝ, 0 < r →
      ∀ g : Vec (n + 1) → ℝ, ContDiff ℝ k g → (PDE.taylorPoly g k).totalDegree ≤ m →
      iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g ≠ ⊤ →
      ∀ u : Vec (n + 1) → ℝ, MemLp u 2 (volume.restrict (ball 0 r ∩ halfSpace e)) →
      ∀ (w : Vec (n + 1) → ℝ) (W : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 (r / 2) ∩ halfSpace e) w W →
        HasWeakDivergence (ball 0 (r / 2) ∩ halfSpace e) (fun x => A.mulVec (W x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e) (fun x => w x - g x)
          (fun x => W x - gradient g x) →
      ∀ Q : ℝ, scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => u x - w x) ≤ Q →
        ⨅ p : harmonicPolys A m, scalarRms volume (ball 0 (θ * r) ∩ halfSpace e)
            (fun x => u x - (p : Vec (n + 1) → ℝ) x) ≤
          1 / 4 * θ ^ ((m : ℝ) + 1 - α / 2) * (⨅ p : harmonicPolys A m,
            scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - (p : Vec (n + 1) → ℝ) x)) +
          C * r ^ ((k : ℝ) + γ) *
            (iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g).toReal +
          C * Q := by
  obtain ⟨C35, hC35, h35⟩ := halfBall_step_sub_poly hd hΛ k m hk
  set D : ℝ := 2 ^ (n + 1) with hDdef
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  set M := C35 * 2 ^ (m + 1) * D with hMdef
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC35 (one_le_pow₀ (by norm_num))) hD
  obtain ⟨θ, hθ0, hθ12, hθα⟩ := exists_theta_l337 hα hα1 hM
  set L : ℝ := (1 / (2 * θ)) ^ (((n + 1 : ℕ) : ℝ) / 2) with hLdef
  have hL0 : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  set C := L + C35 * (2 * θ) ^ (m + 1) + C35 * L with hCdef
  have hC0 : 0 < C := by positivity
  -- `¼ θ^{m+1−α/2} = M θ^{m+1}`
  have hθpow : 1 / 4 * θ ^ ((m : ℝ) + 1 - α / 2) = M * θ ^ (m + 1) := by
    rw [Real.rpow_sub hθ0, hθα, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    field_simp
  refine ⟨θ, C, hθ0, hθ12, hC0, ?_⟩
  intro A hA e he γ hγ r hr g hg hTm hfin u hu w W hw hdiv hvan Q hQ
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
  have hEb : Bornology.IsBounded E := (isBounded_ball 0 r).subset inter_subset_left
  have hEo : IsOpen E := (isOpen_ball 0 r).inter (halfSpace_isOpen e)
  have hS : ball (0 : Vec (n + 1)) (r / 2) ∩ frontier (halfSpace e) ⊆
      ball 0 r ∩ frontier (halfSpace e) :=
    fun x hx => ⟨lt_of_lt_of_le hx.1 (half_le_self hr.le), hx.2⟩
  have hmono := iteratedHolderSeminorm_mono (k := k) (γ := γ) hS g
  have hfin2 := ne_top_of_le_ne_top hfin hmono
  set H := (iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g).toReal
  set H2 := (iteratedHolderSeminorm k γ (ball 0 (r / 2) ∩ frontier (halfSpace e)) g).toReal
  have hH2 : H2 ≤ H := ENNReal.toReal_mono hfin hmono
  have hH20 : 0 ≤ H2 := ENNReal.toReal_nonneg
  have hQ0 : 0 ≤ Q := (scalarRms_nonneg _ _).trans hQ
  have huw2 : MemLp (fun x => u x - w x) 2 (volume.restrict E2) := (hu.mono_measure hm2).sub hw.1
  -- the bound for each `p ∈ Ā_m`
  have key : ∀ p : harmonicPolys A m,
      ⨅ p' : harmonicPolys A m, scalarRms volume Eθ
          (fun x => u x - (p' : Vec (n + 1) → ℝ) x) ≤
        M * θ ^ (m + 1) * scalarRms volume E (fun x => u x - (p : Vec (n + 1) → ℝ) x) +
          (C * r ^ ((k : ℝ) + γ) * H + C * Q) := by
    intro p
    obtain ⟨⟨P, hPdeg, hpP⟩, -⟩ := p.2
    have hpf : (p : Vec (n + 1) → ℝ) = fun x => eval x P := funext hpP
    have hPharm : (fun x => eval x P) ∈ harmonicPolys A m := hpf ▸ p.2
    obtain ⟨p₂, hp₂, hps⟩ := h35 A hA e he γ hγ (r / 2) hr2 g hg hTm hfin2 w W hw hdiv hvan P
      hPdeg
      hPharm
    obtain ⟨P₂, -, hP₂⟩ := hp₂.1
    have hq : (fun x => eval x P + p₂ x) ∈ harmonicPolys A m := add_mem_harmonicPolys hPharm hp₂
    have hP2 := (h1_eval_poly ((isOpen_ball 0 _).inter (halfSpace_isOpen e))
      ((isBounded_ball 0 (r / 2)).subset inter_subset_left) P).1
    have hP22 := (h1_eval_poly ((isOpen_ball 0 _).inter (halfSpace_isOpen e))
      ((isBounded_ball 0 (r / 2)).subset inter_subset_left) P₂).1
    have hp₂f : p₂ = fun x => eval x P₂ := funext hP₂
    have hwPp : MemLp (fun x => w x - eval x P - p₂ x) 2 (volume.restrict E2) := by
      rw [hp₂f]; exact (hw.1.sub hP2).sub hP22
    have hPE := (h1_eval_poly hEo hEb P).1
    -- `‖u − (P + p₂)‖_{E_{θr}} ⩽ ‖u − w‖_{E_{θr}} + ‖w − P − p₂‖_{E_{θr}}`
    have h1 : scalarRms volume Eθ (fun x => u x - (eval x P + p₂ x)) ≤
        scalarRms volume Eθ (fun x => u x - w x) +
          scalarRms volume Eθ (fun x => w x - eval x P - p₂ x) := by
      have h := scalarRms_add_le (huw2.mono_measure hmθ) (hwPp.mono_measure hmθ)
      have e1 : (fun x => (u x - w x) + (w x - eval x P - p₂ x)) =
          fun x => u x - (eval x P + p₂ x) := funext fun x => by ring
      rwa [e1] at h
    have h2 : scalarRms volume Eθ (fun x => u x - w x) ≤ L * Q := by
      refine (scalarRms_halfBall_dir_le he hθr hθr2 huw2.integrable_sq).trans ?_
      rw [show r / 2 / (θ * r) = 1 / (2 * θ) by field_simp]
      exact mul_le_mul_of_nonneg_left hQ hL0.le
    have h3 := hps (θ * r) hθr hθr2
    rw [show θ * r / (r / 2) = 2 * θ by field_simp, show r / 2 / (θ * r) = 1 / (2 * θ) by
      field_simp] at h3
    -- `‖w − P‖_{E_{r/2}} ⩽ 2^{d/2}‖u − p‖_{E_r} + Q`
    have h4 : scalarRms volume E2 (fun x => w x - eval x P) ≤
        D * scalarRms volume E (fun x => u x - (p : Vec (n + 1) → ℝ) x) + Q := by
      have huP : MemLp (fun x => u x - eval x P) 2 (volume.restrict E) := hu.sub hPE
      have h := scalarRms_sub_le (huP.mono_measure hm2) huw2
      have e1 : (fun x => (u x - eval x P) - (u x - w x)) = fun x => w x - eval x P :=
        funext fun x => by ring
      rw [e1] at h
      refine h.trans (add_le_add ?_ hQ)
      refine (scalarRms_halfBall_dir_le he hr2 (half_le_self hr.le) huP.integrable_sq).trans ?_
      rw [hpf, show r / (r / 2) = 2 by field_simp]
      refine mul_le_mul_of_nonneg_right ?_ (scalarRms_nonneg _ _)
      calc (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ 2 ^ (((n + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.cast_nonneg
              (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))])
        _ = D := Real.rpow_natCast 2 (n + 1)
    have hrk : (r / 2) ^ ((k : ℝ) + γ) ≤ r ^ ((k : ℝ) + γ) :=
      Real.rpow_le_rpow hr2.le (half_le_self hr.le) (by positivity)
    have hR0 := scalarRms_nonneg E (fun x => u x - (p : Vec (n + 1) → ℝ) x)
    set R := scalarRms volume E (fun x => u x - (p : Vec (n + 1) → ℝ) x)
    have hc : C35 * (2 * θ) ^ (m + 1) * D = M * θ ^ (m + 1) := by
      rw [hMdef, mul_pow]; ring
    calc ⨅ p' : harmonicPolys A m, scalarRms volume Eθ
            (fun x => u x - (p' : Vec (n + 1) → ℝ) x)
        ≤ scalarRms volume Eθ (fun x => u x - (eval x P + p₂ x)) :=
          ciInf_le (bddBelow_scalarRms_harmonicPolys A m Eθ u) ⟨_, hq⟩
      _ ≤ L * Q + (C35 * (2 * θ) ^ (m + 1) * (D * R + Q) +
            C35 * L * (r / 2) ^ ((k : ℝ) + γ) * H2) :=
          h1.trans (add_le_add h2 (h3.trans (add_le_add (mul_le_mul_of_nonneg_left h4
            (by positivity)) le_rfl)))
      _ ≤ L * Q + (C35 * (2 * θ) ^ (m + 1) * (D * R + Q) +
            C35 * L * r ^ ((k : ℝ) + γ) * H) := by
          gcongr
      _ = M * θ ^ (m + 1) * R + ((C35 * L) * r ^ ((k : ℝ) + γ) * H +
            (L + C35 * (2 * θ) ^ (m + 1)) * Q) := by rw [← hc]; ring
      _ ≤ M * θ ^ (m + 1) * R + (C * r ^ ((k : ℝ) + γ) * H + C * Q) := by
          gcongr
          · rw [hCdef]; linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C35)
              (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * θ) (m + 1))]
          · rw [hCdef]; linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C35) hL0.le]
  -- the infimum over `p`
  have ha : 0 < M * θ ^ (m + 1) := by positivity
  rw [hθpow]
  have hne : Nonempty (harmonicPolys A m) := ⟨⟨_, zero_mem_harmonicPolys A m⟩⟩
  set I := ⨅ p' : harmonicPolys A m, scalarRms volume Eθ (fun x => u x - (p' : Vec (n + 1) → ℝ) x)
  set B := C * r ^ ((k : ℝ) + γ) * H + C * Q with hBdef
  have hinf : (I - B) / (M * θ ^ (m + 1)) ≤ ⨅ p : harmonicPolys A m,
      scalarRms volume E (fun x => u x - (p : Vec (n + 1) → ℝ) x) :=
    le_ciInf fun p => by
      rw [div_le_iff₀ ha]; linarith [key p]
  rw [div_le_iff₀ ha] at hinf
  linarith [hBdef]

variable {d : ℕ}

/-- Lemma 3.37 with approximation by `Ā_m`, `m ⩾ k`, in the form of (3.146). For `α = 0` the
printed `θ` is undefined (print slip); (3.146) then holds with `p = g(0)`, `θ = 1/4` and
`C = 4^{d/2}` (ruling Q3c). -/
theorem lemma337_of_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 ≤ C ∧
    ∀ K X : ℝ, 1 ≤ K → 1 ≤ X → ∀ A : Mat d, HomogenizedMatrixBounds A Λ →
    ∀ e : Vec d, euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
    ∀ R : ℝ, 2 * X ≤ R → ∀ g : Vec d → ℝ, ContDiff ℝ k g →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ halfSpace e)) →
    (∀ r : ℝ, X ≤ r → r ≤ R → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ halfSpace e) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ halfSpace e) (fun x => A.mulVec (W x))
          (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e) (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => u x - w x)) ≤
          ENNReal.ofReal (K * r ^ (-α)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - g 0)) +
              ENNReal.ofReal r *
                tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g)) →
    ∀ r : ℝ, X ≤ r → r ≤ R →
      ENNReal.ofReal (⨅ p : harmonicPolys A m,
          scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)) ≤
        ENNReal.ofReal (1 / 4 * θ ^ ((m : ℝ) + 1 - α / 2) * ⨅ p : harmonicPolys A m,
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)) +
        ENNReal.ofReal (C * r ^ ((k : ℝ) + γ)) *
          iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g +
        ENNReal.ofReal (C * K * r ^ (-α)) *
          (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - g 0)) +
            ENNReal.ofReal r * tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rcases hα0.eq_or_lt with hα | hα
  · -- `α = 0`
    subst hα
    refine ⟨1 / 4, (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2), by norm_num, by norm_num, by positivity, ?_⟩
    intro K X hK hX A hA e he γ hγ _ R hR g hg u hu _ r hXr hrR
    have hr : 0 < r := by linarith
    have hEt : volume (ball (0 : Vec (n + 1)) r ∩ halfSpace e) ≠ ⊤ :=
      ((isBounded_ball 0 r).subset inter_subset_left).measure_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) :=
      isFiniteMeasure_restrict.2 hEt
    have hEr : MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) :=
      hu.mono_measure (Measure.restrict_mono (show ball (0 : Vec (n + 1)) r ∩ halfSpace e ⊆
        ball 0 R ∩ halfSpace e from fun x hx => ⟨lt_of_lt_of_le hx.1 hrR, hx.2⟩) le_rfl)
    have hug : MemLp (fun x => u x - g 0) 2
        (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) := hEr.sub (memLp_const (g 0))
    set x := scalarRms volume (ball (0 : Vec (n + 1)) r ∩ halfSpace e) (fun x => u x - g 0)
    have hx0 : 0 ≤ x := scalarRms_nonneg _ _
    have h1 : ⨅ p : harmonicPolys A m, scalarRms volume (ball 0 (1 / 4 * r) ∩ halfSpace e)
        (fun x => u x - (p : Vec (n + 1) → ℝ) x) ≤
        scalarRms volume (ball 0 (1 / 4 * r) ∩ halfSpace e) (fun x => u x - g 0) :=
      ciInf_le (bddBelow_scalarRms_harmonicPolys A m _ u) ⟨_, const_mem_harmonicPolys A m (g 0)⟩
    have h2 := scalarRms_halfBall_dir_le he (by positivity : 0 < 1 / 4 * r)
      (by linarith : 1 / 4 * r ≤ r) hug.integrable_sq
    rw [show r / (1 / 4 * r) = 4 by field_simp] at h2
    set c := (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)
    have hc : 0 ≤ c := by positivity
    have h3 : ENNReal.ofReal (c * x) ≤ ENNReal.ofReal (c * K * r ^ (-(0 : ℝ))) *
        (ENNReal.ofReal x + ENNReal.ofReal r *
          tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g) := by
      rw [neg_zero, Real.rpow_zero, mul_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left le_self_add bot_le)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc c * x = c * x * 1 := by ring
        _ ≤ c * x * K := mul_le_mul_of_nonneg_left hK (mul_nonneg hc hx0)
        _ = c * K * x := by ring
    exact (ENNReal.ofReal_le_ofReal (h1.trans h2)).trans (h3.trans le_add_self)
  · obtain ⟨θ, C, hθ0, hθ12, hC0, hreal⟩ := lemma337_real hd hΛ hα hα1 k m hk
    refine ⟨θ, C, hθ0, hθ12, hC0.le, ?_⟩
    intro K X hK hX A hA e he γ hγ _ R hR g hg u hu hw r hXr hrR
    have hr : 0 < r := by linarith
    have hCK : 0 < C * K * r ^ (-α) :=
      mul_pos (mul_pos hC0 (by linarith)) (Real.rpow_pos_of_pos hr _)
    have hCr : 0 < C * r ^ ((k : ℝ) + γ) := mul_pos hC0 (Real.rpow_pos_of_pos hr _)
    by_cases hJ : iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g = ⊤
    · rw [hJ, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCr).ne', add_top, top_add]
      exact le_top
    by_cases hT : tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g = ⊤
    · rw [hT, ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne', add_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hCK).ne', add_top]
      exact le_top
    obtain ⟨w, W, hw1, hdiv, hvan, hbound⟩ := hw r hXr hrR
    have hEr : MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) :=
      hu.mono_measure (Measure.restrict_mono (show ball (0 : Vec (n + 1)) r ∩ halfSpace e ⊆
        ball 0 R ∩ halfSpace e from fun x hx => ⟨lt_of_lt_of_le hx.1 hrR, hx.2⟩) le_rfl)
    set x := scalarRms volume (ball (0 : Vec (n + 1)) r ∩ halfSpace e) (fun x => u x - g 0)
    have hx0 : 0 ≤ x := scalarRms_nonneg _ _
    set T := (tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g).toReal
    have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
    have hKr : 0 ≤ K * r ^ (-α) := mul_nonneg (by linarith) (Real.rpow_nonneg hr.le _)
    have hQ0 : 0 ≤ K * r ^ (-α) * (x + r * T) := mul_nonneg hKr (by positivity)
    have hb : scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => u x - w x) ≤
        K * r ^ (-α) * (x + r * T) := by
      rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul hr.le,
        ← ENNReal.ofReal_add hx0 (by positivity), ← ENNReal.ofReal_mul hKr] at hbound
      exact (ENNReal.ofReal_le_ofReal_iff hQ0).1 hbound
    have h := hreal A hA e he γ hγ r hr g hg ((PDE.taylorPoly_totalDegree_le g k).trans hkm) hJ u
      hEr w W hw1 hdiv hvan _ hb
    have hinf0 : 0 ≤ ⨅ p : harmonicPolys A m, scalarRms volume (ball 0 r ∩ halfSpace e)
        (fun x => u x - (p : Vec (n + 1) → ℝ) x) :=
      Real.iInf_nonneg fun p => scalarRms_nonneg _ _
    have hH0 : 0 ≤ (iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g).toReal :=
      ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hJ, ← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul hCr.le,
      ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add hx0 (by positivity),
      ← ENNReal.ofReal_mul hCK.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h.trans (le_of_eq (by ring)))

/-- **Lemma 3.37** (3.145)-(3.146), AKM 7884-7916, by the printed proof: Lemma 3.35 at radius
`r/2` applied to `w_r − p`, the triangle inequality with (3.145) (`lemma337_real`); the print slips
of the display and the case `α = 0` as in the module docstring (CORRESPONDENCE). -/
theorem lemma_3_37 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 ≤ C ∧
    ∀ K X : ℝ, 1 ≤ K → 1 ≤ X → ∀ A : Mat d, HomogenizedMatrixBounds A Λ →
    ∀ e : Vec d, euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
    ∀ R : ℝ, 2 * X ≤ R → ∀ g : Vec d → ℝ, ContDiff ℝ k g →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ halfSpace e)) →
    (∀ r : ℝ, X ≤ r → r ≤ R → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ halfSpace e) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ halfSpace e) (fun x => A.mulVec (W x))
          (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e) (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => u x - w x)) ≤
          ENNReal.ofReal (K * r ^ (-α)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - g 0)) +
              ENNReal.ofReal r *
                tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g)) →
    ∀ r : ℝ, X ≤ r → r ≤ R →
      ENNReal.ofReal (⨅ p : harmonicPolys A k,
          scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)) ≤
        ENNReal.ofReal (1 / 4 * θ ^ ((k : ℝ) + 1 - α / 2) * ⨅ p : harmonicPolys A k,
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)) +
        ENNReal.ofReal (C * r ^ ((k : ℝ) + γ)) *
          iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g +
        ENNReal.ofReal (C * K * r ^ (-α)) *
          (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - g 0)) +
            ENNReal.ofReal r * tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g) :=
  lemma337_of_le hd hΛ α hα0 hα1 k k hk le_rfl

theorem lemma337Statement_holds (d : ℕ) : Lemma337Statement d :=
  fun hd _ hΛ α hα0 hα1 k hk => lemma_3_37 hd hΛ α hα0 hα1 k hk

/-- Filled gap (Exercise 3.39, Q6): Lemma 3.35/3.37 with Ā_{k+1} and C^{k,γ} data; printed proof
verbatim, degree-(k+1) Taylor polynomial of v_r. (Lemma 3.37 form: `lemma337_of_le` at
`m = k + 1`, with the decay `θ^{k+2−α/2}` and the data `r^{k+γ}[∇^k g]_{C^{0,γ}}`.) -/
private theorem lemma_3_37_mixed (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 ≤ C ∧
    ∀ K X : ℝ, 1 ≤ K → 1 ≤ X → ∀ A : Mat d, HomogenizedMatrixBounds A Λ →
    ∀ e : Vec d, euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
    ∀ R : ℝ, 2 * X ≤ R → ∀ g : Vec d → ℝ, ContDiff ℝ k g →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ halfSpace e)) →
    (∀ r : ℝ, X ≤ r → r ≤ R → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ halfSpace e) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ halfSpace e) (fun x => A.mulVec (W x))
          (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e) (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => u x - w x)) ≤
          ENNReal.ofReal (K * r ^ (-α)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - g 0)) +
              ENNReal.ofReal r *
                tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g)) →
    ∀ r : ℝ, X ≤ r → r ≤ R →
      ENNReal.ofReal (⨅ p : harmonicPolys A (k + 1),
          scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)) ≤
        ENNReal.ofReal (1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - α / 2) * ⨅ p : harmonicPolys A (k + 1),
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)) +
        ENNReal.ofReal (C * r ^ ((k : ℝ) + γ)) *
          iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g +
        ENNReal.ofReal (C * K * r ^ (-α)) *
          (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - g 0)) +
            ENNReal.ofReal r * tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g) :=
  lemma337_of_le hd hΛ α hα0 hα1 k (k + 1) hk (Nat.le_succ k)

/-! ## `k = 0` with constant data (plan gap G8) -/

theorem totalDegree_taylorPoly_const (c : ℝ) (k : ℕ) :
    (PDE.taylorPoly (fun _ : Vec (n + 1) => c) k).totalDegree ≤ 0 := by
  have h : PDE.taylorPoly (fun _ : Vec (n + 1) => c) k = MvPolynomial.C c := by
    refine MvPolynomial.funext fun x => ?_
    rw [PDE.eval_taylorPoly, eval_C, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [iteratedFDeriv_const_of_ne hj]
      simp
    · intro h
      simp at h
  rw [h, totalDegree_C]

theorem iteratedHolderSeminorm_const {k : ℕ} (hk : k ≠ 0) (γ : ℝ) (S : Set (Vec (n + 1)))
    (c : ℝ) : iteratedHolderSeminorm k γ S (fun _ => c) = 0 := by
  simp [iteratedHolderSeminorm, iteratedFDeriv_const_of_ne hk]

/-- Filled gap (plan G8, AKM 927: the book's `ℕ` starts at `1`): Lemma 3.35 at `k = 0` with
constant data `g = c`, by the printed proof (Lemma 3.30 and the Taylor polynomial of `v_r`; the
extension vanishes) through `lemma335_real` at `k = 1`, `m = 0`; the data term is zero. -/
private theorem lemma_3_35_zero (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ r : ℝ, 0 < r → ∀ c : ℝ,
      ∀ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 r ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - c)
          (fun x => G x - gradient (fun _ => c) x) →
        ∃ p ∈ harmonicPolys A 0, ∀ s : ℝ, 0 < s → s ≤ r →
          scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - p x) ≤
            C * (s / r) * scalarRms volume (ball 0 r ∩ halfSpace e) u := by
  obtain ⟨C, hC, hreal⟩ := lemma335_real hd hΛ 1 0 le_rfl
  refine ⟨C, by linarith, ?_⟩
  intro A hA e he r hr c u G hu hdiv hvan
  have hvan0 : VanishesOnFrontierWithin (ball 0 r) (halfSpace e)
      (fun x => u x - ((fun _ => c) x - eval x (0 : MvPolynomial (Fin (n + 1)) ℝ)))
      (fun x => G x - gradient (fun y => (fun _ => c) y -
        eval y (0 : MvPolynomial (Fin (n + 1)) ℝ)) x) := by
    simp only [map_zero, sub_zero]; exact hvan
  obtain ⟨p, hp, hps⟩ := hreal A hA e he 1 one_pos r hr (fun _ => c) contDiff_const
    (totalDegree_taylorPoly_const c 1) 0 le_rfl (fun x _ y _ => by
      rw [iteratedFDeriv_const_of_ne one_ne_zero]; simp) 0 (by simp) u G hu hdiv hvan0
  refine ⟨p, hp, fun s hs hsr => (hps s hs hsr).trans (le_of_eq ?_)⟩
  ring

/-- Filled gap (plan G8, AKM 927): Lemma 3.37 at `k = 0` with constant data `g = c` and `α > 0`,
with (3.145) as `‖u − w_r‖_{L̲²(E_{r/2})} ⩽ Q`, by the printed proof through `lemma337_real` at
`k = 1`, `m = 0`; the data terms vanish (`[∇g] = 0`, `∇_{e⊥} g = 0`). -/
private theorem lemma_3_37_zero (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 < C ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ r : ℝ, 0 < r → ∀ c : ℝ,
      ∀ u : Vec (n + 1) → ℝ, MemLp u 2 (volume.restrict (ball 0 r ∩ halfSpace e)) →
      ∀ (w : Vec (n + 1) → ℝ) (W : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 (r / 2) ∩ halfSpace e) w W →
        HasWeakDivergence (ball 0 (r / 2) ∩ halfSpace e) (fun x => A.mulVec (W x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e) (fun x => w x - c)
          (fun x => W x - gradient (fun _ => c) x) →
      ∀ Q : ℝ, scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => u x - w x) ≤ Q →
        ⨅ p : harmonicPolys A 0, scalarRms volume (ball 0 (θ * r) ∩ halfSpace e)
            (fun x => u x - (p : Vec (n + 1) → ℝ) x) ≤
          1 / 4 * θ ^ (1 - α / 2) * (⨅ p : harmonicPolys A 0,
            scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - (p : Vec (n + 1) → ℝ) x)) +
          C * Q := by
  obtain ⟨θ, C, hθ0, hθ12, hC0, hreal⟩ := lemma337_real hd hΛ hα hα1 1 0 le_rfl
  refine ⟨θ, C, hθ0, hθ12, hC0, ?_⟩
  intro A hA e he r hr c u hu w W hw hdiv hvan Q hQ
  have hsem := iteratedHolderSeminorm_const one_ne_zero 1
    (ball (0 : Vec (n + 1)) r ∩ frontier (halfSpace e)) c
  have h := hreal A hA e he 1 one_pos r hr (fun _ => c) contDiff_const
    (totalDegree_taylorPoly_const c 1) (by rw [hsem]; exact ENNReal.zero_ne_top) u hu w W hw hdiv
    hvan Q hQ
  rw [hsem, ENNReal.toReal_zero, mul_zero, add_zero] at h
  simpa using h

end QSH
