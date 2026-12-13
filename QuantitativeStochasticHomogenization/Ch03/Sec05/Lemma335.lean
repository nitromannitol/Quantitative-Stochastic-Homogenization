import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335Pieces
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Statements

/-!
# Lemma 3.35

`lemma_3_35`: the approved `Lemma335Statement`, by the printed proof (AKM lines 7849-7876) with
the erratum E-3.35-q: the polynomial `q ∈ Ā_k` matching the Taylor polynomial of `g` on `∂H_e`
cannot be subtracted "without loss of generality", since `‖q‖_{L̲²(E_r)}` is not controlled by
the right side; it is bounded by duality (`traceBound`) by `‖u‖_{L̲²(E_r)}` plus the error of the
replacement.
-/

open Set Filter Topology MvPolynomial MeasureTheory

noncomputable section

namespace QSH

open HalfSpace335

variable {n : ℕ}

private theorem comparisonConst_nonneg' {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 ≤ comparisonConst (n + 1) Λ := by
  unfold comparisonConst
  have := testPoincareConstant_nonneg (d := n + 1)
  have : 0 ≤ Λ := by linarith
  positivity

theorem traceBoundConst_nonneg {k : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 ≤ traceBoundConst n k Λ := by
  unfold traceBoundConst
  have h1 := gramConst_nonneg (n := n) (k := k)
  have h2 : 0 ≤ ∑ ι : GramIndex n k, testHessBound ι :=
    Finset.sum_nonneg fun ι _ => testHessBound_nonneg ι
  positivity

/-- The constant `(1 + C_trace) C_D` bounding `q` on `B_r`. -/
private def replacementConst (n k : ℕ) (Λ : ℝ) : ℝ :=
  (1 + flatTraceConst (n + 1) k Λ) * traceBoundConst n k Λ

theorem replacementConst_nonneg {k : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 ≤ replacementConst n k Λ :=
  mul_nonneg (by linarith [flatTraceConst_nonneg (d := n + 1) (k := k) hΛ])
    (traceBoundConst_nonneg hΛ)

/-- **Steps 35.1-35.5 of Lemma 3.35 with the erratum E-3.35-q**, for boundary data `g − P₀` with
`P₀` a polynomial of degree at most `m ⩾ k` (`P₀ = 0`, `m = k` in Lemma 3.35; `m = k + 1` in the
mixed-degree form of Exercise 3.39). For `q ∈ Ā_m` with `q = T_k g − P₀` on `∂H_e` and the
replacement `w` of `u − q` with data `E = (g − T_k g) ∘ π_e`
(`exists_comparison`): `w` vanishes on `B_r ∩ ∂H_e`,
`‖u − q − w‖_{L̲²(E_r)} ⩽ √(5C) r^{k+γ} [∇^k g]`, and (ROUTE DEVIATION, erratum E-3.35-q, fill
(b)) `sup_{B_r} |q| ⩽ C (‖u‖_{L̲²(E_r)} + ‖u − q − w‖_{L̲²(E_r)})` by `traceBound`. -/
private theorem exists_replacement {Λ : ℝ} (hΛ : 1 ≤ Λ) {k m : ℕ} (hk : 1 ≤ k)
    {P₀ : MvPolynomial (Fin (n + 1)) ℝ} (hP₀ : P₀.totalDegree ≤ m) {A : Mat (n + 1)}
    (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)} (he : euclideanNorm e = 1) {γ : ℝ}
    (hγ : 0 < γ) {r : ℝ} (hr : 0 < r) {g : Vec (n + 1) → ℝ} (hg : ContDiff ℝ k g)
    (hTm : (PDE.taylorPoly g k).totalDegree ≤ m) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ x ∈ ball 0 r ∩ frontier (halfSpace e), ∀ y ∈ ball 0 r ∩ frontier (halfSpace e),
      Real.sqrt (∑ ι : Fin k → Fin (n + 1),
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ)
    {u : Vec (n + 1) → ℝ} {G : Vec (n + 1) → Vec (n + 1)}
    (hu : H1 (ball 0 r ∩ halfSpace e) u G)
    (hdiv : HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (G x)) (fun _ => 0))
    (hvan : VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - (g x - eval x P₀))
      (fun x => G x - gradient (fun y => g y - eval y P₀) x)) :
    ∃ (q : MvPolynomial (Fin (n + 1)) ℝ) (w : Vec (n + 1) → ℝ) (Gw : Vec (n + 1) → Vec (n + 1)),
      (fun x => eval x q) ∈ harmonicPolys A m ∧
      (∀ x, dot x e = 0 → eval x q = eval x (PDE.taylorPoly g k) - eval x P₀) ∧
      H1 (ball 0 r ∩ halfSpace e) w Gw ∧
      HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (Gw x)) (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 r) (halfSpace e) w Gw ∧
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - eval x q - w x) ≤
        Real.sqrt (5 * comparisonConst (n + 1) Λ) * (H * r ^ ((k : ℝ) + γ)) ∧
      ∀ x, euclideanNorm x ≤ r → |eval x q| ≤ replacementConst n m Λ *
        (scalarRms volume (ball 0 r ∩ halfSpace e) u +
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - eval x q - w x)) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  set E := ball (0 : Vec (n + 1)) r ∩ halfSpace e with hEdef
  have hEo : IsOpen E := (isOpen_ball 0 r).inter (halfSpace_isOpen e)
  have hEb : Bornology.IsBounded E := (isBounded_ball 0 r).subset inter_subset_left
  have hEt : volume E ≠ ⊤ := hEb.measure_lt_top.ne
  have hEn : ∀ x ∈ E, euclideanNorm x < r := fun x hx => by
    have h : euclideanNorm (x - 0) < r := hx.1
    rwa [sub_zero] at h
  have hEc : E ⊆ cube 0 (2 * r) := fun x hx i => by
    rw [Pi.zero_apply, sub_zero, show 2 * r / 2 = r by ring]
    exact lt_of_le_of_lt (abs_apply_le_euclideanNorm x i) (hEn x hx)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast hk)
  -- the Taylor polynomial and the polynomial `q ∈ Ā_k`
  set T := PDE.taylorPoly g k with hTdef
  set T' := T - P₀ with hT'def
  obtain ⟨τ, hτdeg, hτ⟩ := exists_chartTrace he T'
  have hτk : τ.totalDegree ≤ m := hτdeg.trans ((totalDegree_sub _ _).trans
    (max_le hTm hP₀))
  obtain ⟨q, hqdeg, hqharm, hqτ, hqb⟩ := exists_harmonicPolys_trace hA he m hr.le τ hτk
  have hTq : ∀ x, dot x e = 0 → eval x T' = eval x q := fun x hx => by
    obtain ⟨y, rfl⟩ := exists_halfSpaceChart_eq he hx
    rw [hqτ, hτ]
  -- the extension `E = (g − T) ∘ π_e` and the replacement
  have hT1 : ContDiff ℝ 1 (fun x : Vec (n + 1) => eval x T) :=
    (PDE.contDiff_eval_mvPolynomial T).of_le (by exact_mod_cast le_top)
  have hX1 : ContDiff ℝ 1 (fun x => g (halfSpaceProj e x) - eval (halfSpaceProj e x) T) :=
    (hg1.comp (halfSpaceProj e).contDiff).sub (hT1.comp (halfSpaceProj e).contDiff)
  set M₀ := H * r ^ ((k : ℝ) + γ) / (k.factorial : ℝ) with hM₀
  set M₁ := H * r ^ ((k : ℝ) - 1 + γ) / ((k - 1).factorial : ℝ) with hM₁
  have hX0 : ∀ x ∈ E, |g (halfSpaceProj e x) - eval (halfSpaceProj e x) T| ≤ M₀ := fun x hx =>
    abs_ext_le hk hg he hγ.le hH0 hH (hEn x hx)
  have hXg : ∀ x ∈ E, euclideanNorm (gradient (fun y => g (halfSpaceProj e y) -
      eval (halfSpaceProj e y) T) x) ≤ M₁ := fun x hx =>
    euclideanNorm_gradient_ext_le hk hg he hγ hH0 hH (hEn x hx)
  have hXH1 := Lemma332.h1_of_contDiff hEo hEb hX1 hXg
  have hq1 := h1_eval_poly hEo hEb q
  have hqdiv := hasWeakDivergence_eval_of_harmonicPolys hqharm hr e
  have hũdiv : HasWeakDivergence E
      (fun x => A.mulVec (G x - gradient (fun y => eval y q) x)) (fun _ => 0) := by
    have h := HasWeakDivergence.sub hdiv hqdiv
    have e1 : (fun x => A.mulVec (G x) - A.mulVec (gradient (fun y => eval y q) x)) =
        fun x => A.mulVec (G x - gradient (fun y => eval y q) x) :=
      funext fun x => (Matrix.mulVec_sub A _ _).symm
    have e2 : (fun _ : Vec (n + 1) => (0 : ℝ) - 0) = fun _ => 0 := funext fun _ => sub_zero 0
    rw [e1, e2] at h
    exact h
  obtain ⟨w, Gw, hw1, hwdiv, hw0, hwint⟩ := exists_comparison hEo hEb (by positivity : 0 < 2 * r)
    hEc hΛ hA (hu.sub hq1) hũdiv hXH1 hX0 hXg
  have hP₀1 : ContDiff ℝ 1 (fun x : Vec (n + 1) => eval x P₀) :=
    (PDE.contDiff_eval_mvPolynomial P₀).of_le (by exact_mod_cast le_top)
  have hpt : ∀ z, (g z - eval z P₀) - eval z T' = g z - eval z T := fun z => by
    rw [hT'def, map_sub]; ring
  have hfun : (fun y => (g (halfSpaceProj e y) - eval (halfSpaceProj e y) P₀) -
      eval (halfSpaceProj e y) T') = fun y => g (halfSpaceProj e y) - eval (halfSpaceProj e y) T :=
    funext fun y => hpt _
  have hw0' : H01 E (fun x => w x - (u x - eval x q) +
      ((g (halfSpaceProj e x) - eval (halfSpaceProj e x) P₀) - eval (halfSpaceProj e x) T'))
      (fun x => Gw x - (G x - gradient (fun y => eval y q) x) +
        gradient (fun y => (g (halfSpaceProj e y) - eval (halfSpaceProj e y) P₀) -
          eval (halfSpaceProj e y) T') x) := by
    rw [hfun]; simp only [hpt]; exact hw0
  have hvanw := vanishesOnFrontierWithin_replacement (by omega) he (hg1.sub hP₀1) hTq hvan hw0'
  -- the error of the replacement
  set δ := scalarRms volume E (fun x => u x - eval x q - w x) with hδdef
  have hCc := comparisonConst_nonneg' (n := n) hΛ
  have hY0 : 0 ≤ H * r ^ ((k : ℝ) + γ) := mul_nonneg hH0 (Real.rpow_nonneg hr.le _)
  have hfk : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfk1 : (1 : ℝ) ≤ ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hM₀le : M₀ ≤ H * r ^ ((k : ℝ) + γ) := div_le_self hY0 hfk
  have hM₀0 : 0 ≤ M₀ := div_nonneg hY0 (by positivity)
  have hpow : r * r ^ ((k : ℝ) - 1 + γ) = r ^ ((k : ℝ) + γ) := by
    conv_rhs => rw [show (k : ℝ) + γ = 1 + ((k : ℝ) - 1 + γ) by ring, Real.rpow_add hr,
      Real.rpow_one]
  have hM₁le : r * M₁ ≤ H * r ^ ((k : ℝ) + γ) := by
    rw [hM₁, mul_div_assoc', ← mul_assoc, mul_comm r H, mul_assoc, hpow]
    exact div_le_self hY0 hfk1
  have hM₁0 : 0 ≤ r * M₁ := mul_nonneg hr.le (div_nonneg (mul_nonneg hH0
    (Real.rpow_nonneg hr.le _)) (by positivity))
  have hsum : M₀ ^ 2 + (2 * r) ^ 2 * M₁ ^ 2 ≤ 5 * (H * r ^ ((k : ℝ) + γ)) ^ 2 := by
    have h1 : M₀ ^ 2 ≤ (H * r ^ ((k : ℝ) + γ)) ^ 2 := pow_le_pow_left₀ hM₀0 hM₀le 2
    have h2 : (r * M₁) ^ 2 ≤ (H * r ^ ((k : ℝ) + γ)) ^ 2 := pow_le_pow_left₀ hM₁0 hM₁le 2
    nlinarith
  have hE0 : 0 < volume.real E := measureReal_halfBall_dir_pos he hr
  have hδ : δ ≤ Real.sqrt (5 * comparisonConst (n + 1) Λ) * (H * r ^ ((k : ℝ) + γ)) := by
    rw [← Real.sqrt_sq hY0, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [setAverage_eq, smul_eq_mul, Measure.real]
    rw [← Measure.real, inv_mul_le_iff₀ hE0]
    refine hwint.trans ?_
    rw [mul_comm (volume.real E)]
    refine mul_le_mul_of_nonneg_right ?_ hE0.le
    calc comparisonConst (n + 1) Λ * (M₀ ^ 2 + (2 * r) ^ 2 * M₁ ^ 2)
        ≤ comparisonConst (n + 1) Λ * (5 * (H * r ^ ((k : ℝ) + γ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hCc
      _ = _ := by ring
  -- the trace bound
  have hSs := symmetricPart_transpose A
  have hSb : HomogenizedMatrixBounds (symmetricPart A) Λ := fun ξ => by
    rw [dot_symmetricPart_mulVec]; exact hA ξ
  have hqA : polyDivGrad A q = 0 :=
    LinearMap.mem_ker.1 (Submodule.mem_inf.1 ((mem_harmonicPolys_iff A hqdeg).1 hqharm)).2
  have hqS : polyDivGrad (symmetricPart A) q = 0 := by
    rw [symmetricPart, polyDivGrad_symmPart]; exact hqA
  have hwS := (hasWeakDivergence_mulVec_iff_symmetricPart hw1.2.2 A).1 hwdiv
  have hL := traceBound hΛ hSs hSb he hr hτk hqS hqτ hw1.1 hw1.2.1 hvanw hwS
  have hδ2 : MemLp (fun x => u x - eval x q - w x) 2 (volume.restrict E) :=
    (hu.1.sub hq1.1).sub hw1.1
  have hqw : scalarRms volume E (fun x => eval x q + w x) ≤ scalarRms volume E u + δ :=
    by
      have h := scalarRms_sub_le hu.1 hδ2
      have e : (fun x => u x - (u x - eval x q - w x)) = fun x => eval x q + w x :=
        funext fun x => by ring
      rwa [e] at h
  refine ⟨q, w, Gw, hqharm, fun x hx => by rw [← hTq x hx, hT'def, map_sub], hw1, hwdiv, hvanw,
    hδ, fun x hx => ?_⟩
  refine (hqb x hx).trans ?_
  have hF := flatTraceConst_nonneg (d := n + 1) (k := m) hΛ0
  rw [replacementConst, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left hqw
    (traceBoundConst_nonneg hΛ0))) (by linarith)

/-- **Lemma 3.35, real form, with the trace of its polynomial** (finite Hölder seminorm `H`), for
data `g − P₀` (`deg P₀ ⩽ m`) and approximation by `Ā_m`, `m ⩾ k` (Lemma 3.35 is `m = k`,
`P₀ = 0`). Step 35.6 (`exists_halfBallTaylorPoly` at degree `m`) applied to the replacement `w`,
`p = q + P`, and the triangle inequality (AKM lines 7872-7876),
for `s ⩽ r/2` with the Taylor remainder of `w` and for `s > r/2` with `sup_{B_r} |P|`.
The polynomial `p` has the trace `T_k g − P₀` on `∂H_e` (printed proof, 7848-7880): `q` agrees with
`T_k g − P₀` there by construction and `P`, the Taylor polynomial at `0` of `w = 0` on
`B_r ∩ ∂H_e`, vanishes there. Used for the trace of the Step 4 polynomial on `H_e` (filled gap
G9, `HalfSpace358`). -/
theorem lemma335_real_trace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k m : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → ∀ r : ℝ, 0 < r →
      ∀ g : Vec (n + 1) → ℝ, ContDiff ℝ k g → (PDE.taylorPoly g k).totalDegree ≤ m →
      ∀ H : ℝ, 0 ≤ H →
      (∀ x ∈ ball 0 r ∩ frontier (halfSpace e), ∀ y ∈ ball 0 r ∩ frontier (halfSpace e),
        Real.sqrt (∑ ι : Fin k → Fin (n + 1),
          (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
            iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
          H * euclideanNorm (x - y) ^ γ) →
      ∀ P₀ : MvPolynomial (Fin (n + 1)) ℝ, P₀.totalDegree ≤ m →
      ∀ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 r ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - (g x - eval x P₀))
          (fun x => G x - gradient (fun y => g y - eval y P₀) x) →
        ∃ p ∈ harmonicPolys A m,
          (∀ x, dot x e = 0 → p x = eval x (PDE.taylorPoly g k) - eval x P₀) ∧
          ∀ s : ℝ, 0 < s → s ≤ r →
          scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - p x) ≤
            C * (s / r) ^ (m + 1) * scalarRms volume (ball 0 r ∩ halfSpace e) u +
              C * (r / s) ^ (((n + 1 : ℕ) : ℝ) / 2) * r ^ ((k : ℝ) + γ) * H := by
  obtain ⟨C₁, hC₁, hT⟩ := exists_halfBallTaylorPoly hd hΛ m
  have hΛ0 : 0 ≤ Λ := by linarith
  set K₀ := replacementConst n m Λ with hK₀def
  have hK₀ : 0 ≤ K₀ := replacementConst_nonneg hΛ0
  set K₁ := 1 + K₀ with hK₁def
  have hK₁ : 0 ≤ K₁ := by linarith
  set σ := Real.sqrt (5 * comparisonConst (n + 1) Λ) with hσdef
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  set B : ℝ := 2 ^ (n + 1) * 2 ^ (m + 1) with hBdef
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num))
  set u0 := 1 + (1 + C₁) * K₁ with hu0def
  have hu01 : 1 ≤ u0 := by have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + C₁) hK₁; linarith
  set C := B * u0 * (1 + σ) with hCdef
  have hCu : u0 * (1 + σ) ≤ C := by
    rw [hCdef, mul_assoc]; exact le_mul_of_one_le_left (by positivity) hB1
  have hu0C : u0 ≤ C := (le_mul_of_one_le_right (by linarith) (by linarith)).trans hCu
  have hc1 : C₁ * K₁ ≤ C := by
    have := mul_nonneg hC₁ hK₁; linarith
  have hc2 : (1 + C₁ * K₁) * σ ≤ C := by
    have h1 : (1 + C₁ * K₁) * σ ≤ u0 * σ := mul_le_mul_of_nonneg_right (by linarith) hσ
    have h2 : u0 * σ ≤ u0 * (1 + σ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hc3 : u0 * σ ≤ C :=
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith : (0 : ℝ) ≤ u0)).trans hCu
  have hc4 : (1 + C₁) * K₁ * B ≤ C := by
    have h1 : (1 + C₁) * K₁ * B ≤ u0 * B := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : u0 * B ≤ C := by
      rw [hCdef, mul_comm B u0]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  refine ⟨C, by linarith, ?_⟩
  intro A hA e he γ hγ r hr g hg hTm H hH0 hH P₀ hP₀ u G hu hdiv hvan
  obtain ⟨q, w, Gw, hqharm, hqtr, hw1, hwdiv, hvanw, hδ, hqb⟩ :=
    exists_replacement hΛ hk hP₀ hA he hγ hr hg hTm hH0 hH hu hdiv hvan
  obtain ⟨P, hPdeg, hPh, hPv, hPb, hPs⟩ := hT A hA e he r hr w Gw hw1.1
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i).comp_memLp'
      hw1.2.1) hw1.2.2 hwdiv hvanw
  refine ⟨fun x => eval x q + eval x P,
    add_mem_harmonicPolys hqharm ((mem_harmonicPolys_iff A hPdeg).2 hPh),
    fun x hx => by simp only [hPv x hx, add_zero]; exact hqtr x hx, fun s hs hsr => ?_⟩
  set E := ball (0 : Vec (n + 1)) r ∩ halfSpace e with hEdef
  have hEo : IsOpen E := (isOpen_ball 0 r).inter (halfSpace_isOpen e)
  have hEb : Bornology.IsBounded E := (isBounded_ball 0 r).subset inter_subset_left
  have hEt : volume E ≠ ⊤ := hEb.measure_lt_top.ne
  have hEn : ∀ x ∈ E, euclideanNorm x ≤ r := fun x hx => by
    have h : euclideanNorm (x - 0) < r := hx.1
    rw [sub_zero] at h; exact h.le
  set ρ := scalarRms volume E u with hρdef
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set δ := scalarRms volume E (fun x => u x - eval x q - w x) with hδdef
  set ρw := scalarRms volume E w with hρwdef
  have hρw0 : 0 ≤ ρw := Real.sqrt_nonneg _
  set Y := H * r ^ ((k : ℝ) + γ) with hYdef
  have hY0 : 0 ≤ Y := mul_nonneg hH0 (Real.rpow_nonneg hr.le _)
  have hq2 := (h1_eval_poly hEo hEb q).1
  have hP2 := (h1_eval_poly hEo hEb P).1
  have hũw : MemLp (fun x => u x - eval x q - w x) 2 (volume.restrict E) := (hu.1.sub hq2).sub hw1.1
  have hwP : MemLp (fun x => w x - eval x P) 2 (volume.restrict E) := hw1.1.sub hP2
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  -- `‖w‖ ⩽ K₁ (‖u‖ + δ)`
  have hρw : ρw ≤ K₁ * (ρ + σ * Y) := by
    have hqw : scalarRms volume E (fun x => eval x q + w x) ≤ ρ + δ := by
      have h := scalarRms_sub_le hu.1 hũw
      have e : (fun x => u x - (u x - eval x q - w x)) = fun x => eval x q + w x :=
        funext fun x => by ring
      rwa [e] at h
    have hqr : scalarRms volume E (fun x => eval x q) ≤ K₀ * (ρ + δ) :=
      Lemma332.scalarRms_le_of_forall_abs_le hEt (mul_nonneg hK₀ (by linarith))
        fun x hx => hqb x (hEn x hx)
    have hw : ρw ≤ scalarRms volume E (fun x => eval x q + w x) +
        scalarRms volume E (fun x => eval x q) := by
      have hqw2 : MemLp (fun x => eval x q + w x) 2 (volume.restrict E) := hq2.add hw1.1
      have h := scalarRms_sub_le hqw2 hq2
      have e : (fun x => (eval x q + w x) - eval x q) = w := funext fun x => by ring
      rw [e] at h; exact h
    have h3 : K₁ * (ρ + δ) ≤ K₁ * (ρ + σ * Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hK₁
    nlinarith
  have hsplit : ∀ x, u x - (eval x q + eval x P) = (u x - eval x q - w x) + (w x - eval x P) :=
    fun x => by ring
  have hupE : MemLp (fun x => u x - (eval x q + eval x P)) 2 (volume.restrict E) :=
    hu.1.sub (hq2.add hP2)
  set a := (s / r) ^ (m + 1) with hadef
  set b := (r / s) ^ (((n + 1 : ℕ) : ℝ) / 2) with hbdef
  have ha0 : 0 ≤ a := by positivity
  have hb1 : 1 ≤ b := Real.one_le_rpow ((one_le_div hs).2 hsr) (by positivity)
  have hb0 : 0 ≤ b := by linarith
  have haρ : 0 ≤ a * ρ := mul_nonneg ha0 hρ0
  have hbY : 0 ≤ b * Y := mul_nonneg hb0 hY0
  have hgoal : C * a * ρ + C * b * r ^ ((k : ℝ) + γ) * H = C * (a * ρ) + C * (b * Y) := by
    rw [hYdef]; ring
  show scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - (eval x q + eval x P)) ≤
    C * a * ρ + C * b * r ^ ((k : ℝ) + γ) * H
  rw [hgoal]
  rcases le_or_gt s (r / 2) with hs2 | hs2
  · -- `s ⩽ r/2`: the Taylor remainder of `w`
    have hsub : ball (0 : Vec (n + 1)) s ∩ halfSpace e ⊆ E :=
      fun x hx => ⟨lt_of_lt_of_le hx.1 hsr, hx.2⟩
    have hmono := Measure.restrict_mono hsub (le_refl (volume : Measure (Vec (n + 1))))
    have h0 : scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - (eval x q + eval x P)) ≤
        scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - eval x q - w x) +
          scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => w x - eval x P) := by
      have h := scalarRms_add_le (hũw.mono_measure hmono) (hwP.mono_measure hmono)
      have e : (fun x => (u x - eval x q - w x) + (w x - eval x P)) =
          fun x => u x - (eval x q + eval x P) := funext fun x => (hsplit x).symm
      rwa [e] at h
    have h1 := scalarRms_halfBall_dir_le he hs hsr hũw.integrable_sq
    have h2 := hPs s hs hs2
    have ha1 : a ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hr).2 hsr)
    have hC₁K₁ : 0 ≤ C₁ * K₁ := mul_nonneg hC₁ hK₁
    calc _ ≤ b * δ + C₁ * a * ρw := h0.trans (add_le_add h1 h2)
      _ ≤ b * (σ * Y) + C₁ * a * (K₁ * (ρ + σ * Y)) :=
          add_le_add (mul_le_mul_of_nonneg_left hδ hb0)
            (mul_le_mul_of_nonneg_left hρw (mul_nonneg hC₁ ha0))
      _ = (C₁ * K₁) * (a * ρ) + σ * Y * (b + C₁ * K₁ * a) := by ring
      _ ≤ (C₁ * K₁) * (a * ρ) + σ * Y * (b + C₁ * K₁ * b) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (ha1.trans hb1) hC₁K₁)) (mul_nonneg hσ hY0))
      _ = (C₁ * K₁) * (a * ρ) + ((1 + C₁ * K₁) * σ) * (b * Y) := by ring
      _ ≤ C * (a * ρ) + C * (b * Y) :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 haρ) (mul_le_mul_of_nonneg_right hc2 hbY)
  · -- `s > r/2`: the bound on `P` in `B_r`
    have h0 := scalarRms_halfBall_dir_le he hs hsr hupE.integrable_sq
    have h1 : scalarRms volume E (fun x => u x - (eval x q + eval x P)) ≤
        δ + scalarRms volume E (fun x => w x - eval x P) := by
      have h := scalarRms_add_le hũw hwP
      have e : (fun x => (u x - eval x q - w x) + (w x - eval x P)) =
          fun x => u x - (eval x q + eval x P) := funext fun x => (hsplit x).symm
      rwa [e] at h
    have h2 : scalarRms volume E (fun x => w x - eval x P) ≤ ρw + C₁ * ρw := by
      refine (scalarRms_sub_le hw1.1 hP2).trans (add_le_add le_rfl ?_)
      exact Lemma332.scalarRms_le_of_forall_abs_le hEt (mul_nonneg hC₁ hρw0)
        fun x hx => hPb x (hEn x hx)
    have hbB : b ≤ 2 ^ (n + 1) := by
      have hrs : r / s ≤ 2 := by rw [div_le_iff₀ hs]; linarith
      calc b ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hrs (by positivity)
        _ ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.cast_nonneg
              (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))])
        _ = 2 ^ (n + 1) := Real.rpow_natCast 2 (n + 1)
    have ha2 : 1 ≤ 2 ^ (m + 1) * a := by
      have h12 : (1 / 2 : ℝ) ≤ s / r := by rw [le_div_iff₀ hr]; linarith
      have := pow_le_pow_left₀ (by norm_num) h12 (m + 1)
      calc (1 : ℝ) = 2 ^ (m + 1) * (1 / 2) ^ (m + 1) := by rw [← mul_pow]; norm_num
        _ ≤ 2 ^ (m + 1) * a := mul_le_mul_of_nonneg_left this (by positivity)
    have hbρ : b * ρ ≤ B * (a * ρ) := by
      calc b * ρ ≤ 2 ^ (n + 1) * ρ := mul_le_mul_of_nonneg_right hbB hρ0
        _ ≤ 2 ^ (n + 1) * ((2 ^ (m + 1) * a) * ρ) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hρ0 ha2) (by positivity)
        _ = B * (a * ρ) := by rw [hBdef]; ring
    have hinner : δ + (ρw + C₁ * ρw) ≤ σ * Y + (1 + C₁) * (K₁ * (ρ + σ * Y)) := by
      have h3 := mul_le_mul_of_nonneg_left hρw (by linarith : (0 : ℝ) ≤ 1 + C₁)
      linarith
    calc _ ≤ b * (δ + (ρw + C₁ * ρw)) :=
          h0.trans (mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) hb0)
      _ ≤ b * (σ * Y + (1 + C₁) * (K₁ * (ρ + σ * Y))) := mul_le_mul_of_nonneg_left hinner hb0
      _ = (u0 * σ) * (b * Y) + ((1 + C₁) * K₁) * (b * ρ) := by simp only [hu0def]; ring
      _ ≤ C * (b * Y) + ((1 + C₁) * K₁) * (B * (a * ρ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hc3 hbY)
            (mul_le_mul_of_nonneg_left hbρ (mul_nonneg (by linarith) hK₁))
      _ = C * (b * Y) + ((1 + C₁) * K₁ * B) * (a * ρ) := by ring
      _ ≤ C * (b * Y) + C * (a * ρ) := add_le_add le_rfl (mul_le_mul_of_nonneg_right hc4 haρ)
      _ = C * (a * ρ) + C * (b * Y) := by ring

/-- **Lemma 3.35, real form** (finite Hölder seminorm `H`), for data `g − P₀` (`deg P₀ ⩽ m`) and
approximation by `Ā_m`, `m ⩾ k` (Lemma 3.35 is `m = k`, `P₀ = 0`): `lemma335_real_trace`
without the trace of `p`. -/
theorem lemma335_real (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k m : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → ∀ r : ℝ, 0 < r →
      ∀ g : Vec (n + 1) → ℝ, ContDiff ℝ k g → (PDE.taylorPoly g k).totalDegree ≤ m →
      ∀ H : ℝ, 0 ≤ H →
      (∀ x ∈ ball 0 r ∩ frontier (halfSpace e), ∀ y ∈ ball 0 r ∩ frontier (halfSpace e),
        Real.sqrt (∑ ι : Fin k → Fin (n + 1),
          (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
            iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
          H * euclideanNorm (x - y) ^ γ) →
      ∀ P₀ : MvPolynomial (Fin (n + 1)) ℝ, P₀.totalDegree ≤ m →
      ∀ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 r ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - (g x - eval x P₀))
          (fun x => G x - gradient (fun y => g y - eval y P₀) x) →
        ∃ p ∈ harmonicPolys A m, ∀ s : ℝ, 0 < s → s ≤ r →
          scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - p x) ≤
            C * (s / r) ^ (m + 1) * scalarRms volume (ball 0 r ∩ halfSpace e) u +
              C * (r / s) ^ (((n + 1 : ℕ) : ℝ) / 2) * r ^ ((k : ℝ) + γ) * H := by
  obtain ⟨C, hC, h⟩ := lemma335_real_trace hd hΛ k m hk
  refine ⟨C, hC, fun A hA e he γ hγ r hr g hg hTm H hH0 hH P₀ hP₀ u G hu hdiv hvan => ?_⟩
  obtain ⟨p, hp, -, hps⟩ := h A hA e he γ hγ r hr g hg hTm H hH0 hH P₀ hP₀ u G hu hdiv hvan
  exact ⟨p, hp, hps⟩

variable {d : ℕ}

/-- Lemma 3.35 with approximation by `Ā_m`, `m ⩾ k`, in the form of (3.144). -/
theorem lemma335_of_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, HomogenizedMatrixBounds A Λ →
      ∀ e : Vec d, euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ r : ℝ, 0 < r →
      ∀ g : Vec d → ℝ, ContDiff ℝ k g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 r ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∃ p ∈ harmonicPolys A m, ∀ s : ℝ, 0 < s → s ≤ r →
          ENNReal.ofReal (scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - p x)) ≤
            ENNReal.ofReal (C * (s / r) ^ (m + 1) *
                scalarRms volume (ball 0 r ∩ halfSpace e) u) +
              ENNReal.ofReal (C * (r / s) ^ ((d : ℝ) / 2) * r ^ ((k : ℝ) + γ)) *
                iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, hC1, hreal⟩ := lemma335_real hd hΛ k m hk
  refine ⟨C, by linarith, ?_⟩
  intro A hA e he γ hγ _ r hr g hg u G hu hdiv hvan
  have hvan0 : VanishesOnFrontierWithin (ball 0 r) (halfSpace e)
      (fun x => u x - (g x - eval x (0 : MvPolynomial (Fin (n + 1)) ℝ)))
      (fun x => G x - gradient (fun y => g y - eval y (0 : MvPolynomial (Fin (n + 1)) ℝ)) x) := by
    simp only [map_zero, sub_zero]; exact hvan
  by_cases hfin : iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g = ⊤
  · refine ⟨fun _ => 0, zero_mem_harmonicPolys A m, fun s hs _ => ?_⟩
    have hpos : 0 < C * (r / s) ^ (((n + 1 : ℕ) : ℝ) / 2) * r ^ ((k : ℝ) + γ) :=
      mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (div_pos hr hs) _))
        (Real.rpow_pos_of_pos hr _)
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne', add_top]
    exact le_top
  · obtain ⟨p, hp, hps⟩ := hreal A hA e he γ hγ r hr g hg
      ((PDE.taylorPoly_totalDegree_le g k).trans hkm) _ ENNReal.toReal_nonneg
      (frob_sub_le_of_iteratedHolderSeminorm hfin) 0 (by simp) u G hu hdiv hvan0
    refine ⟨p, hp, fun s hs hsr => ?_⟩
    have hb0 : 0 ≤ C * (r / s) ^ (((n + 1 : ℕ) : ℝ) / 2) * r ^ ((k : ℝ) + γ) :=
      mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (div_pos hr hs).le _))
        (Real.rpow_nonneg hr.le _)
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hb0]
    exact (ENNReal.ofReal_le_ofReal (hps s hs hsr)).trans ENNReal.ofReal_add_le

/-- **Lemma 3.35** (3.144), AKM 7839-7876. ROUTE DEVIATION (erratum E-3.35-q): the printed proof
takes `q ∈ Ā_k` agreeing with the Taylor polynomial of `g` on `∂H_e` and assumes `q = 0` "without
loss of generality"; the reduction needs `‖q‖_{L̲²(E_r)}` to be controlled by the right side of
(3.144), which is not shown. Fill (b) of the ruling: `q` is kept, `p = q + P` with `P` the Taylor
polynomial of the replacement `v_r` of `u − q`, and `sup_{B_r} |q|` is bounded by
`‖u‖_{L̲²(E_r)} + ‖u − q − v_r‖_{L̲²(E_r)}` by duality with Green's identity on `H_e`
(`traceBound`, `exists_replacement`). The other steps are the printed ones (`lemma335_real`). -/
theorem lemma_3_35 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, HomogenizedMatrixBounds A Λ →
      ∀ e : Vec d, euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ r : ℝ, 0 < r →
      ∀ g : Vec d → ℝ, ContDiff ℝ k g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 r ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∃ p ∈ harmonicPolys A k, ∀ s : ℝ, 0 < s → s ≤ r →
          ENNReal.ofReal (scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - p x)) ≤
            ENNReal.ofReal (C * (s / r) ^ (k + 1) *
                scalarRms volume (ball 0 r ∩ halfSpace e) u) +
              ENNReal.ofReal (C * (r / s) ^ ((d : ℝ) / 2) * r ^ ((k : ℝ) + γ)) *
                iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g :=
  lemma335_of_le hd hΛ k k hk le_rfl

theorem lemma335Statement_holds (d : ℕ) : Lemma335Statement d :=
  fun hd _ hΛ k hk => lemma_3_35 hd hΛ k hk

/-- Filled gap (Exercise 3.39, Q6): Lemma 3.35/3.37 with Ā_{k+1} and C^{k,γ} data; printed proof
verbatim, degree-(k+1) Taylor polynomial of v_r. (Lemma 3.35 form: `lemma335_of_le` at
`m = k + 1`; `q ∈ Ā_{k+1}` matches `T_k g` on `∂H_e`, `P` is the degree-`(k+1)` Taylor polynomial of
`v_r` at `0`.) Unlike the sketch of the Q6 ruling (`q ∈ Ā_k` with trace `T_k g`), `q` is built by
`exists_harmonicPolys_trace` at degree `k + 1` with the same trace `T_k g`; either gives
`p = q + P ∈ Ā_{k+1}`, and `traceBound` is used at degree `k + 1` with its own constant. -/
private theorem lemma_3_35_mixed (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, HomogenizedMatrixBounds A Λ →
      ∀ e : Vec d, euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ r : ℝ, 0 < r →
      ∀ g : Vec d → ℝ, ContDiff ℝ k g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 r ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∃ p ∈ harmonicPolys A (k + 1), ∀ s : ℝ, 0 < s → s ≤ r →
          ENNReal.ofReal (scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - p x)) ≤
            ENNReal.ofReal (C * (s / r) ^ (k + 2) *
                scalarRms volume (ball 0 r ∩ halfSpace e) u) +
              ENNReal.ofReal (C * (r / s) ^ ((d : ℝ) / 2) * r ^ ((k : ℝ) + γ)) *
                iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g :=
  lemma335_of_le hd hΛ k (k + 1) hk (Nat.le_succ k)

end QSH
