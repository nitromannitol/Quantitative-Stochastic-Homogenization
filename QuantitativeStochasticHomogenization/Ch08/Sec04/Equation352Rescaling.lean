import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812Equation352
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricScaleReduction

/-!
# Theorem 8.12: the rescaling of (3.52), and the Cauchy–Dirichlet problem with a field

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, Step 1 of the proof of (3.46) with cylinders
(AKM.txt 6054-6064, 19812-19815): "by Theorem 2.18, after appropriate rescaling (`x → x/ε`) ...
Theorem 2.18 applied to `ũ_m := u_m(r_m ·)` for `ε := r_m^{−1}` yields the bound (3.52)".

* `caloric_352_scale_reduction`: the deterministic rescaling `caloric_352_scale_reduction_statement`
  (filled gap, "appropriate rescaling"). For `q ∈ Ā_k` and `R ≥ 1` the data is
  `f(y, τ) = q(2R y, (2R)² τ)` on `B_{1/2} × (-1/4, 0)`:
  - `f` is the dilate `-g`, `g(y, τ) = -q(2R y, (2R)² τ) ∈ Ā_k` (`dilate_mem_caloricPolys`), and
    `w - g` with `w = 0` is a weak solution of `∂ₜf = ∇·(A∇f)` (row T3,
    `isParabolicWeakSolution_subCaloricPolyParH1`);
  - its `W̲^{1,3}_par` norm: the parabolic (3.7) (`caloricPoly_pointwise_bound` at the scale `1`)
    bounds `f` and `∇f` on `Q_{1/2}` by `C ‖g‖_{L̲²(Q_1)} = C ‖q‖_{L̲²(Q_{2R})}`, and
    `‖q‖_{L̲²(Q_{2R})} ≤ 2^k C ‖q‖_{L̲²(Q_R)}` by (3.27) and the homogeneity of the parts of `q`
    (`caloricPoly_scalarRms_two_mul_le`); the flux `A∇f` by `|Aξ| ≤ Λ|ξ|`;
  - a solution `uε` with the field `a(2R ·)` is extended to the top time
    (`exists_parH1Function_Ioc`) and dilated back by `(x, t) ↦ (x/(2R), t/(2R)²)` (`dilateParH1`)
    to a solution on `Q_R` with the field `a`; the normalized `L²` distance is invariant
    (`scalarRms_comp_cylMap`).
* `cauchy_dirichlet_existence_field_of_zero_source`: `cauchy_dirichlet_existence_field_statement`
  from the problem with zero data and a source in divergence form for the field `a(R ·)`
  (`cauchy_dirichlet_zero_source_field_statement`, a hypothesis here, proved by
  `cauchy_dirichlet_zero_source_field` in `CauchyDirichletFieldSource.lean`): for data `f` with `∂ₜf = ∇·G`,
  `u = f + w` with `w` the solution with source `a(R ·)∇f - G`.
* `parabolicEquation352_of_theorem_8_3`: (3.52) above a random scale from Theorem 8.3 and that
  hypothesis.
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

open PDE.Parabolic.Rescale

variable {d : ℕ}

/-! ## Two tools -/

/-- The normalized `L^p` norm on `V` of a function bounded by `M` on `V` is at most `M`. -/
theorem spaceTimeMeanLpNorm_le_of_abs_le {V : Set (Vec d × ℝ)} (hVm : MeasurableSet V)
    (hV0 : volume V ≠ 0) (hVt : volume V ≠ ⊤) (p : ℝ≥0∞) {g : Vec d × ℝ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict V)) (h : ∀ z ∈ V, |g z| ≤ M) :
    spaceTimeMeanLpNorm V p g ≤ ENNReal.ofReal M := by
  unfold spaceTimeMeanLpNorm
  have hae : ∀ᵐ z ∂((volume V)⁻¹ • (volume : Measure (Vec d × ℝ)).restrict V), ‖g z‖ ≤ M := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem hVm] with z hz
    rw [Real.norm_eq_abs]
    exact h z hz
  refine (eLpNorm_le_of_ae_bound (hg.smul_measure _) hae).trans (le_of_eq ?_)
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hV0 hVt, ENNReal.one_rpow, one_mul]

/-- **Doubling on `Ā_k`** (from (3.27) with cylinders, AKM 5612-5616): for `p ∈ Ā_k`,
`‖p‖_{L̲²(Q_{2r})} ≤ ∑_{m ≤ k} 2^m ‖p_m‖_{L̲²(Q_r)} ≤ 2^k C ‖p‖_{L̲²(Q_r)}`, `p_m` the part of
parabolic weight `m` (homogeneous of degree `m` under `(x, t) ↦ (λx, λ²t)`). -/
theorem caloricPoly_scalarRms_two_mul_le (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ p ∈ caloricPolys A k, ∀ r : ℝ, 0 < r →
        scalarRms volume (parabolicCylinder d (2 * r)) p ≤
          C * scalarRms volume (parabolicCylinder d r) p := by
  obtain ⟨C, hC, h27⟩ := caloric_equation_3_27 d hΛ k
  refine ⟨2 ^ k * C, by positivity, fun A hAs hb p hp r hr => ?_⟩
  have hp' := hp
  obtain ⟨⟨P, hPdeg, hPe⟩, -⟩ := hp
  have hpP : p = evalSpaceTime P := funext hPe
  subst hpP
  have hr2 : 0 < 2 * r := by linarith
  obtain ⟨h1, -⟩ := h27 A hAs hb P hPdeg hp' (2 * r) hr2
  obtain ⟨-, h2⟩ := h27 A hAs hb P hPdeg hp' r hr
  have hpart : ∀ m ∈ Finset.range (k + 1),
      scalarRms volume (parabolicCylinder d (2 * r)) (parabolicPart P m) ≤
        2 ^ k * scalarRms volume (parabolicCylinder d r) (parabolicPart P m) := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [scalarRms_parabolicCylinder_homogeneous (parabolicPart_dilate P m) hr2,
      scalarRms_parabolicCylinder_homogeneous (parabolicPart_dilate P m) hr, mul_pow, mul_assoc]
    have h0 : 0 ≤ r ^ m * scalarRms volume (parabolicCylinder d 1) (parabolicPart P m) :=
      mul_nonneg (pow_nonneg hr.le m) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hmk) h0
  calc scalarRms volume (parabolicCylinder d (2 * r)) (evalSpaceTime P)
      ≤ ∑ m ∈ Finset.range (k + 1),
          scalarRms volume (parabolicCylinder d (2 * r)) (parabolicPart P m) := h1
    _ ≤ ∑ m ∈ Finset.range (k + 1),
          2 ^ k * scalarRms volume (parabolicCylinder d r) (parabolicPart P m) :=
        Finset.sum_le_sum hpart
    _ = 2 ^ k * ∑ m ∈ Finset.range (k + 1),
          scalarRms volume (parabolicCylinder d r) (parabolicPart P m) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 ^ k * (C * scalarRms volume (parabolicCylinder d r) (evalSpaceTime P)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 ^ k * C * scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) := by ring

/-! ## The rescaling -/

/-- **The deterministic part of (3.52)** (`caloric_352_scale_reduction_statement`; AKM.txt
6054-6064 with cylinders, filled gap "after appropriate rescaling"); see the module docstring.
The constant is `K_k = (C₀ + d C₁ + Λ d C₁) · C_k`, `C₀, C₁` those of the parabolic (3.7) and
`C_k` that of `caloricPoly_scalarRms_two_mul_le`. The hypothesis `2 ≤ d` of the statement is not
used. -/
theorem caloric_352_scale_reduction : caloric_352_scale_reduction_statement := by
  rintro d Λ - hΛ
  have hΛ1 : 1 ≤ Λ := hΛ.le
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨Cp, hCp, hpt⟩ := caloricPoly_pointwise_bound d hΛ1
  choose CD hCD hdoub using fun k => caloricPoly_scalarRms_two_mul_le d hΛ1 k
  have hCp0 := hCp 0
  have hCp1 := hCp 1
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Cp 0 + d * Cp 1 + Λ * (d * Cp 1) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨fun k => B * CD k, fun k => mul_nonneg hB0 (hCD k), ?_⟩
  intro k A hAs hb q hq R hR
  have hR0 : 0 < R := by linarith
  have h2R : 0 < 2 * R := by linarith
  -- the dilate `g = -q(2R ·, (2R)² ·) ∈ Ā_k` and its polynomial
  have hg : (fun z : Vec d × ℝ => -q ((2 * R) • z.1, (2 * R) ^ 2 * z.2)) ∈ caloricPolys A k :=
    neg_mem_caloricPolys (dilate_mem_caloricPolys hq (2 * R))
  obtain ⟨⟨Pg, -, hPge⟩, -⟩ := hg
  have hPge' : ∀ z, evalSpaceTime Pg z = -q ((2 * R) • z.1, (2 * R) ^ 2 * z.2) :=
    fun z => (hPge z).symm
  have hgP : (fun z : Vec d × ℝ => -q ((2 * R) • z.1, (2 * R) ^ 2 * z.2)) = evalSpaceTime Pg :=
    funext fun z => (hPge' z).symm
  have hgmem : evalSpaceTime Pg ∈ caloricPolys A k := by
    rw [← hgP]
    exact neg_mem_caloricPolys (dilate_mem_caloricPolys hq (2 * R))
  -- `‖g‖_{L̲²(Q_1)} = ‖q‖_{L̲²(Q_{2R})} ≤ C_k ‖q‖_{L̲²(Q_R)}`
  have hN : scalarRms volume (parabolicCylinder d 1) (evalSpaceTime Pg) =
      scalarRms volume (parabolicCylinder d (2 * R)) q := by
    have h1 := scalarRms_const_mul_gen (μ := volume) (parabolicCylinder d 1)
      (fun y : Vec d × ℝ => q ((2 * R) • y.1, (2 * R) ^ 2 * y.2)) (-1)
    rw [scalarRms_comp_parabolicRescale h2R one_pos, mul_one, abs_neg, abs_one, one_mul] at h1
    rw [← hgP, ← h1]
    congr 1
    funext z
    show -q _ = -1 * q _
    ring
  have hD := hdoub k A hAs hb q hq R hR0
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = scalarRms volume (parabolicCylinder d R) q := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  obtain ⟨Bρ, hBρ⟩ : ∃ x : ℝ, x = CD k * ρ := ⟨_, rfl⟩
  have hBρ0 : 0 ≤ Bρ := by rw [hBρ]; exact mul_nonneg (hCD k) hρ0
  have hNB : scalarRms volume (parabolicCylinder d 1) (evalSpaceTime Pg) ≤ Bρ := by
    rw [hN, hBρ, hρ]; exact hD
  -- the parabolic (3.7) at the scale `1`
  have hpt0 : ∀ z ∈ parabolicCylinder d (1 / 2), |evalSpaceTime Pg z| ≤ Cp 0 * Bρ := by
    intro z hz
    have h := hpt A hAs hb k _ hgmem 1 one_pos 0 Fin.elim0 z hz
    rw [iteratedFDeriv_zero_apply, one_pow, div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hNB hCp0.le)
  have hpt1 : ∀ z ∈ parabolicCylinder d (1 / 2), ∀ i : Fin d,
      |evalSpaceTime (MvPolynomial.pderiv (some i) Pg) z| ≤ Cp 1 * Bρ := by
    intro z hz i
    have h := hpt A hAs hb k _ hgmem 1 one_pos 1 (fun _ => some i) z hz
    have e : pderivTuple (fun _ : Fin 1 => (some i : Option (Fin d))) Pg =
        MvPolynomial.pderiv (some i) Pg := rfl
    rw [iteratedFDeriv_evalSpaceTime_basis, e, one_pow, div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hNB hCp1.le)
  -- the sets
  have hUo : IsOpen (ball (0 : Vec d) (1 / 2)) := by
    rw [ball_eq_euclideanBall 0 (by norm_num)]; exact PDE.isOpen_euclideanBall 0 _
  have hUm : MeasurableSet (ball (0 : Vec d) (1 / 2)) := hUo.measurableSet
  set S := ball (0 : Vec d) (1 / 2) ×ˢ Ioo (-(1 / 4) : ℝ) 0 with hS
  have hSm : MeasurableSet S := hUm.prod measurableSet_Ioo
  have hSc12 : ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4) : ℝ) 0 = parabolicCylinder d (1 / 2) := by
    unfold parabolicCylinder; norm_num
  have hS0 : volume S ≠ 0 := by
    rw [hS, volume_prod_Ioo_eq_Ioc, hSc12]
    exact volume_parabolicCylinder_ne_zero (by norm_num)
  have hSt : volume S ≠ ⊤ := by
    rw [hS, volume_prod_Ioo_eq_Ioc, hSc12]
    exact volume_parabolicCylinder_ne_top _
  have hSQ : S ⊆ parabolicCylinder d (1 / 2) := by
    rw [hS, ← hSc12]
    exact prod_mono subset_rfl Ioo_subset_Ioc_self
  -- the data `f = w - g`, `w = 0`, a weak solution of `∂ₜf = ∇·(A∇f)`
  set w0 := subCaloricPolyParH1 (zeroParH1 (ball (0 : Vec d) (1 / 2)) (Ioc (-(1 / 4)) 0)) Pg
  have hw0 : PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) (1 / 2))
      (Ioc (-(1 / 4)) 0) w0 :=
    isParabolicWeakSolution_subCaloricPolyParH1 _ hgmem.2 (isParabolicWeakSolution_zeroParH1 A _ _)
  have hw0F : IsParabolicFluxSolution (ball (0 : Vec d) (1 / 2)) (Ioc (-(1 / 4)) 0) w0
      (fun z => A.mulVec (w0.grad z)) := by
    intro φ
    obtain ⟨h1, h2⟩ := hw0 φ
    exact ⟨h1, h2⟩
  set f : PDE.ParH1Function (ball (0 : Vec d) (1 / 2)) (Ioo (-(1 / 4)) 0) :=
    PDE.Parabolic.NashLower.restrictParH1 subset_rfl Ioo_subset_Ioc_self w0
  have hfF : IsParabolicFluxSolution (ball (0 : Vec d) (1 / 2)) (Ioo (-(1 / 4)) 0) f
      (fun z => A.mulVec (f.grad z)) :=
    isParabolicFluxSolution_restrict subset_rfl Ioo_subset_Ioc_self hw0F
  have hf_fun : ∀ z, f.toFun z = -evalSpaceTime Pg z := fun z => by
    show (0 : ℝ) - evalSpaceTime Pg z = _
    ring
  have hf_grad : ∀ z (i : Fin d),
      f.grad z i = -evalSpaceTime (MvPolynomial.pderiv (some i) Pg) z := fun z i => by
    show ((0 : Vec d) - fun j => evalSpaceTime (MvPolynomial.pderiv (some j) Pg) z) i = _
    simp
  have hfq : ∀ z, f.toFun z = q (cylMap 0 (2 * R) 0 z) := fun z => by
    rw [hf_fun, hPge', cylMap_apply, zero_add, zero_add, neg_neg]
  -- pointwise bounds on `S`
  have hb0 : ∀ z ∈ S, |f.toFun z| ≤ Cp 0 * Bρ := fun z hz => by
    rw [hf_fun, abs_neg]; exact hpt0 z (hSQ hz)
  have hb1 : ∀ z ∈ S, ∀ i, |f.grad z i| ≤ Cp 1 * Bρ := fun z hz i => by
    rw [hf_grad, abs_neg]; exact hpt1 z (hSQ hz) i
  have hCB : 0 ≤ Cp 1 * Bρ := mul_nonneg hCp1.le hBρ0
  have hb2 : ∀ z ∈ S, euclideanNorm (f.grad z) ≤ d * (Cp 1 * Bρ) := fun z hz =>
    euclideanNorm_le_natCast_mul_of_abs_le hCB (hb1 z hz)
  have hAdot : ∀ ξ : Vec d, 0 ≤ dot ξ (A.mulVec ξ) := fun ξ => by
    refine le_trans ?_ (hb ξ).1
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hb3 : ∀ z ∈ S, euclideanNorm (A.mulVec (f.grad z)) ≤ Λ * (d * (Cp 1 * Bρ)) :=
    fun z hz =>
      (TwoScale.euclideanNorm_mulVec_le_of_dot_le hAs hAdot hΛ0 (fun ξ => (hb ξ).2) _).trans
        (mul_le_mul_of_nonneg_left (hb2 z hz) hΛ0)
  have hnn : ∀ v : Vec d, |euclideanNorm v| = euclideanNorm v := fun v =>
    abs_of_nonneg (Real.sqrt_nonneg _)
  set p := ENNReal.ofReal 3
  have hm0 : AEStronglyMeasurable f.toFun (volume.restrict S) := f.memL2.aestronglyMeasurable
  have hm1 : ∀ i, AEStronglyMeasurable (fun z => f.grad z i) (volume.restrict S) := fun i =>
    (f.gradMemL2 i).aestronglyMeasurable
  have hflux : ∀ i, MemLp (fun z => A.mulVec (f.grad z) i) 2 (volume.restrict S) := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (f.gradMemL2 j).const_mul (A i j)
  have hfle : spaceTimeMeanLpNorm S p f.toFun ≤ ENNReal.ofReal (Cp 0 * Bρ) :=
    spaceTimeMeanLpNorm_le_of_abs_le hSm hS0 hSt p hm0 hb0
  have hgle : spaceTimeMeanLpNorm S p (fun z => euclideanNorm (f.grad z)) ≤
      ENNReal.ofReal (d * (Cp 1 * Bρ)) :=
    spaceTimeMeanLpNorm_le_of_abs_le hSm hS0 hSt p
      (aestronglyMeasurable_euclideanNorm_of_coord_prod hm1) fun z hz => by
        rw [hnn]; exact hb2 z hz
  have hGle : spaceTimeMeanLpNorm S p (fun z => euclideanNorm (A.mulVec (f.grad z))) ≤
      ENNReal.ofReal (Λ * (d * (Cp 1 * Bρ))) :=
    spaceTimeMeanLpNorm_le_of_abs_le hSm hS0 hSt p
      (aestronglyMeasurable_euclideanNorm_of_coord_prod fun i => (hflux i).aestronglyMeasurable)
      fun z hz => by rw [hnn]; exact hb3 z hz
  have hmem : ∀ {g : Vec d × ℝ → ℝ} {M : ℝ}, AEStronglyMeasurable g (volume.restrict S) →
      (∀ z ∈ S, |g z| ≤ M) → MemLp g p (volume.restrict S) := fun {g M} hg h =>
    memLp_of_spaceTimeMeanLpNorm_ne_top hS0 hSt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (spaceTimeMeanLpNorm_le_of_abs_le hSm hS0 hSt p hg h))
  refine ⟨f, ⟨hmem hm0 hb0, fun i => hmem (hm1 i) fun z hz => hb1 z hz i,
    fun i => hmem (hflux i).aestronglyMeasurable
      fun z hz => (abs_coord_le_euclideanNorm _ i).trans (hb3 z hz), hfF⟩, ?_, ?_⟩
  · -- the norm of the data
    unfold parabolicSobolevNorm
    calc _ ≤ ENNReal.ofReal (Cp 0 * Bρ) + ENNReal.ofReal (d * (Cp 1 * Bρ)) +
          ENNReal.ofReal (Λ * (d * (Cp 1 * Bρ))) := add_le_add (add_le_add hfle hgle) hGle
      _ = ENNReal.ofReal (B * CD k * ρ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), hB, hBρ]
          congr 1
          ring
      _ = _ := by rw [hρ]
  · -- back to `Q_R`
    intro a uε huε
    have e : ∀ z : Vec d × ℝ, ((dilateCoefficientField 0 h2R a) z.1).mulVec (uε.grad z) +
        (fun _ => (0 : Vec d)) z = (a ((2 * R) • z.1)).mulVec (uε.grad z) := fun z => by
      show (a.field (0 + (2 * R) • z.1)).mulVec (uε.grad z) + 0 =
        (a.field ((2 * R) • z.1)).mulVec (uε.grad z)
      rw [zero_add, add_zero]
    have hG2 : ∀ i, MemLp (fun z => (a ((2 * R) • z.1)).mulVec (uε.grad z) i) 2
        (volume.restrict (ball (0 : Vec d) (1 / 2) ×ˢ Ioo (-(1 / 4)) 0)) := fun i =>
      (memLp_congr_ae (Eventually.of_forall fun z => congrFun (e z) i)).1
        (memLp_parabolicFlux hΛ1 (dilateCoefficientField 0 h2R a) uε (F := fun _ => 0)
          (fun _ => by simp) i)
    obtain ⟨uε', h1, h2⟩ := exists_parH1Function_Ioc hUo (by norm_num) uε hG2 huε
    have huε' : IsParabolicFluxSolution (ball 0 (1 / 2)) (Ioc (-(1 / 4)) 0) uε'
        (fun z => (a ((2 * R) • z.1)).mulVec (uε'.grad z)) := by
      rw [h2]
      exact isParabolicFluxSolution_Ioc_of_Ioo hUm h1 huε
    have hr : 0 < (2 * R)⁻¹ := inv_pos.2 h2R
    have hV : (2 * R)⁻¹⁻¹ • ball (0 : Vec d) (1 / 2) = ball 0 R := by
      rw [inv_smul_ball_zero hr, div_inv_eq_mul]
      congr 1
      ring
    have e0 : (2 * R)⁻¹ * R = 1 / 2 := by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hR0.ne', mul_one, one_div]
    have hI : Ioc ((2 * R)⁻¹ ^ 2 * -R ^ 2) ((2 * R)⁻¹ ^ 2 * 0) ⊆ Ioc (-(1 / 4) : ℝ) 0 := by
      have e1 : (2 * R)⁻¹ ^ 2 * -R ^ 2 = -(1 / 4) := by
        rw [mul_neg, ← mul_pow, e0]
        norm_num
      intro t ht
      rw [e1, mul_zero] at ht
      exact ht
    have hdil := isParabolicFluxSolution_dilateParH1 hr hV hUm measurableSet_Ioc hI huε'
    set w := dilateParH1 hr hV hI uε' with hw
    have hz1 : ∀ z : Vec d × ℝ, (2 * R) • (cylMap 0 (2 * R)⁻¹ 0 z).1 = z.1 := fun z => by
      simp only [cylMap_apply, zero_add]
      rw [smul_smul, mul_inv_cancel₀ h2R.ne', one_smul]
    have hwS : IsParabolicSolution a (ball 0 R) (Ioc (-R ^ 2) 0) w (fun _ => 0) := by
      have key : (fun z => (a z.1).mulVec (w.grad z) + (fun _ => (0 : Vec d)) z) =
          fun z => (2 * R)⁻¹ • (a ((2 * R) • (cylMap 0 (2 * R)⁻¹ 0 z).1)).mulVec
            (uε'.grad (cylMap 0 (2 * R)⁻¹ 0 z)) := by
        funext z
        simp only [hw, dilateParH1_grad, Matrix.mulVec_smul, hz1, add_zero]
      show IsParabolicFluxSolution (ball 0 R) (Ioc (-R ^ 2) 0) w
        (fun z => (a z.1).mulVec (w.grad z) + (fun _ => (0 : Vec d)) z)
      rw [key]
      exact hdil
    refine ⟨w.toFun, ⟨w, hwS, Eventually.of_forall fun _ => rfl⟩, le_of_eq ?_⟩
    have hQ : cylMap 0 (2 * R) 0 '' (ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4) : ℝ) 0) =
        parabolicCylinder d R := by
      rw [cylMap_image_ball_prod_Ioc h2R]
      have e3 : 2 * R * (1 / 2) = R := by ring
      have e4 : (2 * R) ^ 2 * -(1 / 4) = -R ^ 2 := by ring
      rw [e3, e4, mul_zero]
      rfl
    have hcomp : ∀ z : Vec d × ℝ, cylMap 0 (2 * R)⁻¹ 0 (cylMap 0 (2 * R) 0 z) = z := fun z => by
      refine Prod.ext ?_ ?_
      · simp only [cylMap_apply, zero_add]
        rw [smul_smul, inv_mul_cancel₀ h2R.ne', one_smul]
      · simp only [cylMap_apply, zero_add]
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h2R.ne', one_pow, one_mul]
    rw [hS, scalarRms_prod_Ioo, ← hQ, ← scalarRms_comp_cylMap h2R]
    refine scalarRms_congr_ae_prod ((ae_restrict_prod_Ioc_ne hUm (-(1 / 4)) 0).mono
      fun z hz => ?_)
    show w.toFun (cylMap 0 (2 * R) 0 z) - q (cylMap 0 (2 * R) 0 z) = uε.toFun z - f.toFun z
    rw [hfq z, ← h1 z hz]
    show uε'.toFun (cylMap 0 (2 * R)⁻¹ 0 (cylMap 0 (2 * R) 0 z)) - _ = _
    rw [hcomp z]

/-! ## The Cauchy–Dirichlet problem with a coefficient field -/

/-- **The Cauchy–Dirichlet problem with zero data and a source, for the field `a(R ·)`** (missing
tool, not printed; the field counterpart of the zero-data problem `CauchyDirichletZeroSource` of
plan row T7): for a bounded open `U`, `t₀ < t₁`, a coefficient field `a`, `R > 0` and
`F ∈ L²(I × U)^d`, there is `w ∈ H¹_par,⊔(I × U)` with `∂ₜw = ∇·(a(R·)∇w + F)` in `I × U`. It is
Lions' theorem with the source `∇·F` on the tests of `U` (the source generalization of the
Cauchy–Dirichlet problem on `U` of Appendix E), with zero initial value. Approved as a named open
input (statement check lc-chk: MATCH, 10 Dec 2026); proved by `cauchy_dirichlet_zero_source_field`
(`Ch08/Sec04/CauchyDirichletFieldSource.lean`). -/
def cauchy_dirichlet_zero_source_field_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 1 ≤ Λ →
  ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U →
  ∀ t₀ t₁ : ℝ, t₀ < t₁ →
  ∀ (a : CoefficientField d Λ) (R : ℝ), 0 < R →
  ∀ F : Vec d × ℝ → Vec d,
    (∀ i : Fin d, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    ∃ w : PDE.ParH1Function U (Ioo t₀ t₁),
      IsParabolicDirichletZero U t₀ t₁ w.toFun w.grad ∧
      IsParabolicFluxSolution U (Ioo t₀ t₁) w
        (fun z => (a (R • z.1)).mulVec (w.grad z) + F z)

/-- The integrand of the flux equation of `f + w` with flux `M∇(f + w)` is the sum of those of `f`
(flux `G`) and of `w` (flux `M∇w + M∇f - G`). -/
theorem fluxIntegrand_add_field (M : Mat d) (u w φt : ℝ) (Du Dw G Dφ : Vec d) :
    -((u + w) * φt) + dot (M.mulVec (Du + Dw)) Dφ =
      (-(u * φt) + dot G Dφ) + (-(w * φt) + dot (M.mulVec Dw + (M.mulVec Du - G)) Dφ) := by
  simp only [dot, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **Existence for the Cauchy–Dirichlet problem with a coefficient field**
(`cauchy_dirichlet_existence_field_statement`) from the problem with zero data and a source: for
data `f` with `∂ₜf = ∇·G`, `u = f + w` with `w ∈ H¹_par,⊔` solving
`∂ₜw = ∇·(a(R·)∇w + a(R·)∇f - G)`. Filled gap: the print takes "the solution of the Dirichlet
problem" as given (AKM.txt 6058-6062). -/
theorem cauchy_dirichlet_existence_field_of_zero_source
    (h : cauchy_dirichlet_zero_source_field_statement) :
    cauchy_dirichlet_existence_field_statement := by
  intro d Λ hΛ U hU hUb t₀ t₁ ht a R hR f G hfG
  obtain ⟨-, -, hG, hfflux⟩ := hfG
  have e : ∀ z : Vec d × ℝ, ((dilateCoefficientField 0 hR a) z.1).mulVec (f.grad z) +
      (fun _ => (0 : Vec d)) z = (a (R • z.1)).mulVec (f.grad z) := fun z => by
    show (a.field (0 + R • z.1)).mulVec (f.grad z) + 0 = (a.field (R • z.1)).mulVec (f.grad z)
    rw [zero_add, add_zero]
  have hM : ∀ i, MemLp (fun z => (a (R • z.1)).mulVec (f.grad z) i) 2
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := fun i =>
    (memLp_congr_ae (Eventually.of_forall fun z => congrFun (e z) i)).1
      (memLp_parabolicFlux hΛ (dilateCoefficientField 0 hR a) f (F := fun _ => 0)
        (fun _ => by simp) i)
  obtain ⟨w, hw0, hwflux⟩ := h d Λ hΛ U hU hUb t₀ t₁ ht a R hR
    (fun z => (a (R • z.1)).mulVec (f.grad z) - G z) (fun i => (hM i).sub (hG i))
  refine ⟨parH1Add hU.measurableSet f w, ?_, ?_⟩
  · have e1 : (fun z => (parH1Add hU.measurableSet f w).toFun z - f.toFun z) = w.toFun :=
      funext fun z => by
        show f.toFun z + w.toFun z - f.toFun z = w.toFun z
        ring
    have e2 : (fun z => (parH1Add hU.measurableSet f w).grad z - f.grad z) = w.grad :=
      funext fun z => by
        show f.grad z + w.grad z - f.grad z = w.grad z
        abel
    rw [e1, e2]
    exact hw0
  · intro φ
    obtain ⟨hIf, hef⟩ := hfflux φ
    obtain ⟨hIw, hew⟩ := hwflux φ
    set u := parH1Add hU.measurableSet f w
    have heq : (fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a (R • z.1)).mulVec (u.grad z)) (PDE.parSpaceGrad φ.toFun z)) =
        fun z => (-(f.toFun z * PDE.parTimeDeriv φ.toFun z) +
            dot (G z) (PDE.parSpaceGrad φ.toFun z)) +
          (-(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
            dot ((a (R • z.1)).mulVec (w.grad z) + ((a (R • z.1)).mulVec (f.grad z) - G z))
              (PDE.parSpaceGrad φ.toFun z)) :=
      funext fun z => fluxIntegrand_add_field (a (R • z.1)) (f.toFun z) (w.toFun z) _
        (f.grad z) (w.grad z) (G z) _
    rw [heq]
    refine ⟨hIf.add hIw, ?_⟩
    rw [integral_add hIf hIw, hef, hew, add_zero]

/-- **The parabolic (3.52) above a random scale** (AKM.txt 6054-6064 with cylinders), from
Theorem 8.3 and the Cauchy–Dirichlet problem with zero data and a source for the field `a(R ·)`:
`parabolicEquation352_of_scale_reduction` with the rescaling `caloric_352_scale_reduction` and
`cauchy_dirichlet_existence_field_of_zero_source`. -/
theorem parabolicEquation352_of_theorem_8_3 (h83 : theorem_8_3_random_statement)
    (hZ : cauchy_dirichlet_zero_source_field_statement) {Λ s : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hs : 0 < s) (hsd : s < d) : ParabolicEquation352 d Λ s :=
  parabolicEquation352_of_scale_reduction h83 (cauchy_dirichlet_existence_field_of_zero_source hZ)
    caloric_352_scale_reduction hd hΛ hs hsd

end QSH
