import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricApproximation

/-!
# Theorem 8.12: the parabolic (3.52) above a random scale

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, whose proof is that of Theorem 3.8 with balls
replaced by parabolic cylinders (AKM.txt 19812-19815). In Step 1 of the proof of (3.46),
AKM.txt 6054-6064:

"by Theorem 2.18, after appropriate rescaling (`x → x/ε`), we find, for each `m ∈ ℕ`, a solution
`u_m ∈ A(B_{r_m})` such that `‖u_m − q‖_{L̲²(B_{r_m})} ⩽ C r_m^{−δ} ‖q‖_{L̲²(B_{r_m})}` (3.52).
Indeed, we may take `u_m` to be the solution of the Dirichlet problem `−∇·(a(x)∇u_m) = 0` in
`B_{r_m}`, `u_m = q` on `∂B_{r_m}`. Theorem 2.18 applied to `ũ_m := u_m(r_m ·)` for `ε := r_m^{−1}`
yields the bound (3.52)."

With cylinders, Theorem 2.18 is Theorem 8.3 (`theorem_8_3_random_statement`) and the Dirichlet
problem is the Cauchy–Dirichlet problem on `Q_R`, carried to `B_{1/2} × (-1/4, 0)` by the dilation
`(x, t) ↦ (x/(2R), t/(2R)²)` (`ε = (2R)⁻¹`; Theorem 8.3 needs `U ⊆ □₀` and `ε ≤ 1/2`). The
homogenized solution with data `q` is `q` itself (`q ∈ Ā_k` is `ā`-caloric), so Theorem 8.3 with
data `f = q((2R)·, (2R)²·)` bounds the distance from the heterogeneous solution with data `f`
to `f`.

The proof is split as in `CaloricApproximation.lean`:

* `caloric_352_scale_reduction_statement`: the deterministic part at a fixed `q` (the rescaled
  data `f` in `W^{1,3}_par` with `‖f‖_{W̲^{1,3}_par} ≤ K_k ‖q‖_{L̲²(Q_R)}`, and the dilation back to
  `A(Q_R)`); not proved in this file;
* `cauchy_dirichlet_existence_field_statement`: existence for the Cauchy–Dirichlet problem with the
  field `a((2R)·)` (the print takes the solution of the Dirichlet problem as given; the library's
  `cauchy_dirichlet_existence_statement` is for constant matrices only). Missing tool, a hypothesis;
* `parabolicEquation352_of_scale_reduction`: the random step, Theorem 8.3 with `σ = (s + d)/2`, the
  random scale `X_σ^{1/s} ∨ 2` and the exponent `γ = (β ∧ 1)(d - s)/2`, as in
  `section_8_3_caloric_approximation_of_scale_reduction`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Existence for the Cauchy–Dirichlet problem with a coefficient field** (missing tool, not
printed: the print takes "the solution of the Dirichlet problem" as given, AKM.txt 6058-6062). For
a bounded open `U`, `t₀ < t₁`, a coefficient field `a`, `R > 0` and data `f ∈ W^{1,2}_par(I × U)`
with `∂ₜf = ∇·G`, there is `u ∈ H¹_par(I × U)` with `u - f ∈ H¹_par,⊔(I × U)` solving
`∂ₜu - ∇·(a(R·)∇u) = 0` in `I × U` (Lions' theorem for `z = u - f`). The constant-matrix case is
`cauchy_dirichlet_existence_statement`. -/
def cauchy_dirichlet_existence_field_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 1 ≤ Λ →
  ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U →
  ∀ t₀ t₁ : ℝ, t₀ < t₁ →
  ∀ (a : CoefficientField d Λ) (R : ℝ), 0 < R →
  ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) 2 f G →
    ∃ u : PDE.ParH1Function U (Ioo t₀ t₁),
      IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
        (fun z => u.grad z - f.grad z) ∧
      IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => (a (R • z.1)).mulVec (u.grad z))

/-- **The deterministic part of (3.52) at a fixed `q`** (the rescaling of AKM.txt 6054-6064 with
cylinders): there are constants `K_k(d, Λ)` such that, for every symmetric `A` with `1 ≤ A ≤ Λ`,
every `q ∈ Ā_k` (`A`-caloric of degree at most `k`) and `R ≥ 1`, the rescaled data
`f(y, τ) = q(2R y, (2R)² τ)` on `B_{1/2} × (-1/4, 0)` is in `W^{1,3}_par` with `∂ₜf = ∇·(A∇f)` and
`‖f‖_{W̲^{1,3}_par} ≤ K_k ‖q‖_{L̲²(Q_R)}`, and every weak solution `uε` of
`∂ₜuε - ∇·(a(2R·)∇uε) = 0` on `B_{1/2} × (-1/4, 0)` is carried back to some `u ∈ A(Q_R)` with
`‖u - q‖_{L̲²(Q_R)} ≤ ‖uε - f‖_{L̲²(B_{1/2} × (-1/4, 0))}`. -/
def caloric_352_scale_reduction_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ →
  ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧ ∀ (k : ℕ) (A : Mat d), A.transpose = A →
    HomogenizedMatrixBounds A Λ → ∀ q ∈ caloricPolys A k, ∀ R : ℝ, 1 ≤ R →
      ∃ f : PDE.ParH1Function (ball (0 : Vec d) (1 / 2)) (Ioo (-(1 / 4)) 0),
        IsParabolicW1pData (ball 0 (1 / 2)) (Ioo (-(1 / 4)) 0) (ENNReal.ofReal 3) f
          (fun z => A.mulVec (f.grad z)) ∧
        parabolicSobolevNorm (ball 0 (1 / 2) ×ˢ Ioo (-(1 / 4)) 0) (ENNReal.ofReal 3)
            f.toFun f.grad (fun z => A.mulVec (f.grad z)) ≤
          ENNReal.ofReal (K k * scalarRms volume (parabolicCylinder d R) q) ∧
        ∀ (a : CoefficientField d Λ)
          (uε : PDE.ParH1Function (ball (0 : Vec d) (1 / 2)) (Ioo (-(1 / 4)) 0)),
          IsParabolicFluxSolution (ball 0 (1 / 2)) (Ioo (-(1 / 4)) 0) uε
            (fun z => (a ((2 * R) • z.1)).mulVec (uε.grad z)) →
          ∃ u, IsCaloricCylinder a R u ∧
            scalarRms volume (parabolicCylinder d R) (fun z => u z - q z) ≤
              scalarRms volume (ball 0 (1 / 2) ×ˢ Ioo (-(1 / 4)) 0)
                (fun z => uε.toFun z - f.toFun z)

/-- **The parabolic (3.52) above a random scale** (AKM.txt 6054-6064 with cylinders), from
Theorem 8.3, existence for the Cauchy–Dirichlet problem with a coefficient field, and the
deterministic rescaling `caloric_352_scale_reduction_statement`.

Theorem 8.3 is used with `δ = 1` (data in `W^{1,3}_par`), `U = B_{1/2}`, `I = (-1/4, 0)`,
`σ = (s + d)/2` and `ε = (2R)⁻¹`; the heterogeneous solution `uε` has data `f` and the homogenized
solution is `f` itself. Filled gap (as in `section_8_3_caloric_approximation_of_scale_reduction`):
the random scale is `X_σ^{1/s} ∨ 2` and the rate `ε^{β(d-σ)} + X_σ ε^σ ≤ 2 R^{-γ}` with
`γ = (β ∧ 1)(d - s)/2`. -/
theorem parabolicEquation352_of_scale_reduction (h83 : theorem_8_3_random_statement)
    (hCDa : cauchy_dirichlet_existence_field_statement)
    (hS : caloric_352_scale_reduction_statement) {Λ s : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hs : 0 < s) (hsd : s < d) : ParabolicEquation352 d Λ s := by
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨K, hK0, hSa⟩ := hS d Λ hd hΛ
  have hUo : IsOpen (ball (0 : Vec d) (1 / 2)) := by
    rw [ball_eq_euclideanBall 0 (by norm_num)]; exact PDE.isOpen_euclideanBall 0 _
  have hUb : Bornology.IsBounded (ball (0 : Vec d) (1 / 2)) :=
    isBounded_ball_of_pos 0 (by norm_num)
  obtain ⟨β, hβ, h83a⟩ := h83 d Λ hd hΛ 1 one_pos (ball 0 (1 / 2))
    (isLipschitzDomain_ball 0 (by norm_num)) ball_half_subset_triadicCube_zero
  have hds : 0 < (d : ℝ) - s := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := h83a ((s + d) / 2) (by linarith) (by linarith) (-(1 / 4)) 0
    (by norm_num) (by norm_num) le_rfl
  obtain ⟨CX, hCX⟩ : ∃ CX : ℝ,
      CX = (2 : ℝ) ^ s⁻¹ * max (C₁ ^ (1 / s)) (2 / Real.log 2 ^ s⁻¹) := ⟨_, rfl⟩
  have hCX0 : 0 ≤ CX := by
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [hCX]; positivity
  refine ⟨min β 1 / 2 * ((d : ℝ) - s), by positivity, fun k => 2 * C₁ * K k, CX + 1,
    by linarith, fun k => by have := hK0 k; positivity, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hsym := homogenizedMatrix_transpose hP hΛ0
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  obtain ⟨X₁, hX₁, hX₁0, hae⟩ := h1 P hP
  refine ⟨fun a => max (X₁ a ^ (1 / s)) 2, ?_, fun a => by
    have := le_max_right (X₁ a ^ (1 / s)) 2; linarith, ?_⟩
  · have h1' := hX₁.rpow hX₁0 (one_div_pos.2 hs)
    rw [one_div_one_div] at h1'
    have h2 := osBound_of_le_const (P := P) (X := fun _ => (2 : ℝ)) measurable_const hs two_pos
      (Eventually.of_forall fun _ => le_rfl)
    refine (osBound_max h1' h2).mono_scale ?_
    rw [← hCX]
    linarith
  filter_upwards [hae] with a ha
  intro k R hR q hq
  have hR2 : 2 ≤ R := (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hXR : X₁ a ≤ R ^ s := by
    have h := (le_max_left _ _).trans hR
    have e : X₁ a = (X₁ a ^ (1 / s)) ^ s := by
      rw [← Real.rpow_mul (hX₁0 a), one_div_mul_cancel hs.ne', Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (hX₁0 a) _) h hs.le
  obtain ⟨f, hdata, hnorm, hback⟩ := hSa k (homogenizedMatrix P) hsym hbd q hq R hR1
  rw [show (3 : ℝ) = 2 + 1 by norm_num] at hdata hnorm
  have hfin : IsFiniteMeasure ((volume : Measure (Vec d × ℝ)).restrict
      (ball 0 (1 / 2) ×ˢ Ioo (-(1 / 4)) 0)) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_ball_ne_top' 0 _) (by simp)
  -- the heterogeneous solution with data `f`
  have hdata2 : IsParabolicW1pData (ball 0 (1 / 2)) (Ioo (-(1 / 4)) 0) 2 f
      (fun z => (homogenizedMatrix P).mulVec (f.grad z)) := by
    have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + 1) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    obtain ⟨hf1, hf2, hf3, hf4⟩ := hdata
    exact ⟨hf1.mono_exponent h2, fun i => (hf2 i).mono_exponent h2,
      fun i => (hf3 i).mono_exponent h2, hf4⟩
  have h2R : 0 < 2 * R := by linarith
  obtain ⟨uε, huεD, huεF⟩ := hCDa d Λ hΛ.le (ball 0 (1 / 2)) hUo hUb (-(1 / 4)) 0 (by norm_num)
    a (2 * R) h2R f _ hdata2
  obtain ⟨u, hu, hule⟩ := hback a uε huεF
  refine ⟨u, hu, ?_⟩
  -- Theorem 8.3 with `ε = (2R)⁻¹`, `uε` and the homogenized solution `f`
  have hε : 0 < (2 * R)⁻¹ := inv_pos.2 h2R
  have hε2 : (2 * R)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ h2R (by norm_num), one_div, inv_inv]; linarith
  have hfl : IsParabolicFluxSolution (ball 0 (1 / 2)) (Ioo (-(1 / 4)) 0) uε
      (fun z => (a ((2 * R)⁻¹⁻¹ • z.1)).mulVec (uε.grad z)) := by
    rw [inv_inv]; exact huεF
  have hD0 : IsParabolicDirichletZero (ball (0 : Vec d) (1 / 2)) (-(1 / 4)) 0
      (fun z => f.toFun z - f.toFun z) (fun z => f.grad z - f.grad z) := by
    simp only [sub_self]
    exact isParabolicDirichletZero_zero _ _ _
  have hb := ha (2 * R)⁻¹ hε hε2 f _ hdata uε f huεD hfl hD0 hdata.2.2.2
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = scalarRms volume (parabolicCylinder d R) q := ⟨_, rfl⟩
  rw [← hρ] at hnorm ⊢
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = scalarRms volume (ball 0 (1 / 2) ×ˢ Ioo (-(1 / 4)) 0)
      (fun z => uε.toFun z - f.toFun z) := ⟨_, rfl⟩
  rw [← he] at hule hb
  -- the rate
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = R ^ (-(min β 1 / 2 * ((d : ℝ) - s))) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Real.rpow_nonneg hR0.le _
  have hinv : ∀ x : ℝ, 0 ≤ x → (2 * R)⁻¹ ^ x ≤ R⁻¹ ^ x := fun x hx =>
    Real.rpow_le_rpow hε.le (inv_anti₀ hR0 (by linarith)) hx
  have hb1 : (2 * R)⁻¹ ^ (β * ((d : ℝ) - (s + d) / 2)) ≤ E := by
    refine (hinv _ (mul_nonneg hβ.le (by linarith))).trans ?_
    rw [hE]
    refine inv_rpow_le_rpow_neg hR1 ?_
    have : min β 1 * ((d : ℝ) - s) ≤ β * ((d : ℝ) - s) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hds.le
    linarith
  have hb2 : X₁ a * (2 * R)⁻¹ ^ ((s + d) / 2) ≤ E := by
    refine (mul_le_mul_of_nonneg_left (hinv _ (by linarith)) (hX₁0 a)).trans ?_
    rw [hE]
    calc X₁ a * R⁻¹ ^ ((s + d) / 2) ≤ R ^ s * R ^ (-((s + d) / 2)) :=
          mul_le_mul hXR (inv_rpow_le_rpow_neg hR1 le_rfl)
            (Real.rpow_nonneg (inv_nonneg.2 hR0.le) _) (Real.rpow_nonneg hR0.le _)
      _ = R ^ (-(((d : ℝ) - s) / 2)) := by
          rw [← Real.rpow_add hR0]; congr 1; ring
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
          have : min β 1 * ((d : ℝ) - s) ≤ 1 * ((d : ℝ) - s) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hds.le
          linarith
  -- the first summand of (8.13)
  have hfirst : ENNReal.ofReal e ≤ ENNReal.ofReal (C₁ * (K k * ρ) * (2 * E)) := by
    refine (le_self_add.trans (le_self_add.trans hb)).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hC₁.le (mul_nonneg (hK0 k) hρ0)),
      ENNReal.ofReal_mul hC₁.le]
    exact mul_le_mul' (mul_le_mul' le_rfl hnorm) (ENNReal.ofReal_le_ofReal (by linarith))
  have he0 : e ≤ C₁ * (K k * ρ) * (2 * E) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC₁.le (mul_nonneg (hK0 k) hρ0))
      (mul_nonneg zero_le_two hE0))).1 hfirst
  rw [← hE]
  calc _ ≤ e := hule
    _ ≤ C₁ * (K k * ρ) * (2 * E) := he0
    _ = 2 * C₁ * K k * E * ρ := by ring

end QSH
