import QuantitativeStochasticHomogenization.Ch03.Sec01.Proposition32
import QuantitativeStochasticHomogenization.Ch11.Sec04.DirichletNegativeNorm
import QuantitativeStochasticHomogenization.Ch11.Sec05.DirichletExistence
import QuantitativeStochasticHomogenization.Ch11.Sec05.EffectiveLagrangianStructure
import QuantitativeStochasticHomogenization.Ch11.Sec05.Rescaling

/-!
# Harmonic approximation from Theorem 11.10, deterministic part

Armstrong–Kuusi–Mourrat, Chapter 11, Proposition 11.14 (harmonic approximation for the
nonlinear equation).  If the conclusion of Theorem 11.10 holds on `B_{1/2}` for a fixed `L`, then
every solution `u` of `-∇·D_pL(∇u, ·) = 0` in `B_R`, `R ≥ 2`, whose gradient has bounded
`L̲^{2+δ}(B_{R/2})` norm is approximated on `B_{R/2}` by a solution of the homogenized equation.

The proof rescales by `ε = R⁻¹`: the function `y ↦ R⁻¹ u(R y)` is in `W^{1,2+δ}(B_{1/2})`
(`memLp_two_add_inv_of_h1_ball`), the homogenized Dirichlet problem on `B_{1/2}` with these
boundary values is solved by `Lagrangian.exists_dirichlet_solution` for the Lagrangian of
`exists_lagrangian_effFlux`, the `L²` norm of the difference is bounded by the `Ĥ⁻¹` norm of the
gradients (`exists_scalarRms_le_vectorHat_of_H01`), and the solution is scaled back.
-/

open MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma preimage_smul_ball_zero {c : ℝ} (hc : 0 < c) (r : ℝ) :
    {y : Vec d | c • y ∈ ball (0 : Vec d) r} = ball 0 (r / c) := by
  ext y
  rw [Set.mem_ofPred_eq, mem_ball_zero_iff', mem_ball_zero_iff', euclideanNorm_smul,
    abs_of_pos hc, lt_div_iff₀ hc, mul_comm]

private lemma ball_zero_subset_triadicCube [NeZero d] :
    ball (0 : Vec d) (1 / 2) ⊆ triadicCube d 0 := fun x hx => by
  have h := mem_ball_zero_iff'.1 hx
  refine Set.mem_pi.2 fun i _ => ?_
  have hi := (abs_coord_le_euclideanNorm x i).trans_lt h
  rw [abs_lt] at hi
  simp only [pow_zero, Set.mem_Ioo]
  constructor <;> linarith [hi.1, hi.2]

/-- The rescaled data `y ↦ R⁻¹ u(R y)`, `y ↦ g(R y)` on `B_{1/2}` lie in `W^{1,2+δ}(B_{1/2})` with
the same bound on the gradient. -/
private lemma isW1p_rescale (hd : 2 ≤ d) {δ M₁ R : ℝ} (hδd : δ ≤ 1 / d) (hR : 0 < R)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hS1 : H1 (ball 0 (R / 2)) u g)
    (hM : PDE.eLpMeanNormOn (ball 0 (R / 2)) (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (g x)) ≤ ENNReal.ofReal M₁) :
    IsW1p (ball 0 (1 / 2)) (ENNReal.ofReal (2 + δ)) (fun y => R⁻¹ * u (R • y))
        (fun y => g (R • y)) ∧
      PDE.eLpMeanNormOn (ball 0 (1 / 2)) (ENNReal.ofReal (2 + δ))
        (fun x => euclideanNorm (g (R • x))) ≤ ENNReal.ofReal M₁ := by
  have hpre : {y : Vec d | R • y ∈ ball (0 : Vec d) (R / 2)} = ball 0 (1 / 2) := by
    rw [preimage_smul_ball_zero hR]; congr 1; field_simp
  have hRU : R • ball (0 : Vec d) (1 / 2) = ball 0 (R / 2) := by
    rw [smul_ball_zero hR]; congr 1; ring
  have hS0 : volume (ball (0 : Vec d) (R / 2)) ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hSt : volume (ball (0 : Vec d) (R / 2)) ≠ ⊤ := volume_ball_ne_top' 0 _
  have hgn : MemLp (fun x => euclideanNorm (g x)) (ENNReal.ofReal (2 + δ))
      (volume.restrict (ball 0 (R / 2))) :=
    memLp_of_eLpMeanNormOn_ne_top hS0 hSt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM)
  have hgp : ∀ i, MemLp (fun x => g x i) (ENNReal.ofReal (2 + δ))
      (volume.restrict (ball 0 (R / 2))) := fun i =>
    hgn.of_le (hS1.2.1.eval i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ euclideanNorm (g x) from Real.sqrt_nonneg _)]
        exact abs_coord_le_euclideanNorm _ i)
  have hup : MemLp u (ENNReal.ofReal (2 + δ)) (volume.restrict (ball 0 (R / 2))) :=
    (memLp_two_add_inv_of_h1_ball hd (by positivity : (0 : ℝ) < R / 2) hS1.1
      (fun i => hS1.2.1.eval i) hS1.2.2).mono_exponent
      (ENNReal.ofReal_le_ofReal (by linarith))
  have h1 := (MemLp.comp_smul_preimage hR hup).const_mul R⁻¹
  have h2 := fun i => MemLp.comp_smul_preimage hR (hgp i)
  have h3 := (hS1.comp_smul_left hR).2.2
  rw [hpre] at h1 h3
  refine ⟨⟨h1, memLp_pi_iff.2 fun i => by simpa only [hpre] using h2 i, h3⟩, ?_⟩
  have hmeas : AEStronglyMeasurable (fun x => euclideanNorm (g x))
      (PDE.normalizedVolumeOn (R • ball (0 : Vec d) (1 / 2))) := by
    rw [hRU]
    exact aestronglyMeasurable_euclideanNorm_normalizedVolumeOn le_rfl
      (fun i => hS1.2.1.eval i)
  change PDE.eLpMeanNormOn (ball 0 (1 / 2)) (ENNReal.ofReal (2 + δ))
    (fun x => (fun x => euclideanNorm (g x)) (R • x)) ≤ _
  rw [eLpMeanNormOn_comp_smul hR _ _ hmeas, hRU]
  exact hM

/-- The solution `u` of the homogenized Dirichlet problem on `B_{1/2}` rescaled back to
`B_{R/2}`. -/
private lemma rescale_back {R : ℝ} (hR : 0 < R) {ub : Vec d → ℝ} {gb : Vec d → Vec d}
    (hub : H1 (ball 0 (1 / 2)) ub gb) :
    H1 (ball 0 (R / 2)) (fun x => R * ub (R⁻¹ • x)) (fun x => gb (R⁻¹ • x)) := by
  have hpre : {x : Vec d | R⁻¹ • x ∈ ball (0 : Vec d) (1 / 2)} = ball 0 (R / 2) := by
    rw [preimage_smul_ball_zero (inv_pos.2 hR)]; congr 1; field_simp
  have h := hub.comp_smul_left (inv_pos.2 hR)
  rwa [hpre, inv_inv] at h

/-- The solution `ub` of the homogenized equation on `B_{1/2}` rescaled back to `B_{R/2}`. -/
private lemma rescale_back_div {R : ℝ} (hR : 0 < R) {F : Vec d → Vec d}
    (h : HasWeakDivergence (ball 0 (1 / 2)) F (fun _ => 0)) :
    HasWeakDivergence (ball 0 (R / 2)) (fun x => F (R⁻¹ • x)) (fun _ => 0) := by
  have hpre : {x : Vec d | R⁻¹ • x ∈ ball (0 : Vec d) (1 / 2)} = ball 0 (R / 2) := by
    rw [preimage_smul_ball_zero (inv_pos.2 hR)]; congr 1; field_simp
  have h' := h.comp_smul_left (inv_pos.2 hR)
  rwa [hpre] at h'

/-- The rescaled solution on `B_{1/2}`. -/
private lemma rescale_solution {Λ K : ℝ} {R : ℝ} (hR : 0 < R) (L : Lagrangian d Λ K)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hug : H1 (ball 0 R) u g)
    (hsol : L.IsSolution (ball 0 R) u g) :
    H1 (ball 0 (1 / 2)) (fun y => R⁻¹ * u (R • y)) (fun y => g (R • y)) ∧
      HasWeakDivergence (ball 0 (1 / 2)) (fun y => L.flux (g (R • y)) (R⁻¹⁻¹ • y))
        (fun _ => 0) := by
  have hpre : {y : Vec d | R • y ∈ ball (0 : Vec d) (R / 2)} = ball 0 (1 / 2) := by
    rw [preimage_smul_ball_zero hR]; congr 1; field_simp
  have hSR : ball (0 : Vec d) (R / 2) ⊆ ball 0 R := fun x hx => by
    have h : euclideanNorm x < R / 2 := mem_ball_zero_iff'.1 hx
    exact mem_ball_zero_iff'.2 (by linarith)
  have h1 := (hug.mono hSR).comp_smul_left hR
  have h2 := (TwoScale.hasWeakDivergence_mono hSR hsol.2).comp_smul_left hR
  rw [hpre] at h1 h2
  exact ⟨h1, by simpa only [inv_inv] using h2⟩

/-- The homogenized Dirichlet problem on `B_{1/2}` has a solution with prescribed boundary values:
the flux `effFlux P` is the flux of a Lagrangian (`exists_lagrangian_effFlux`). -/
private lemma exists_effective_dirichlet [NeZero d] {Λ K : ℝ} (hK : 1 ≤ K)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) {f : Vec d → ℝ}
    {F : Vec d → Vec d} (hf : H1 (ball 0 (1 / 2)) f F) :
    ∃ (ub : Vec d → ℝ) (gb : Vec d → Vec d),
      H01 (ball 0 (1 / 2)) (fun x => ub x - f x) (fun x => gb x - F x) ∧
        HasWeakDivergence (ball 0 (1 / 2)) (fun x => effFlux P (gb x)) (fun _ => 0) := by
  obtain ⟨L', hL'⟩ := exists_lagrangian_effFlux hK hP
  obtain ⟨ub, gb, hH0, hsol⟩ := L'.exists_dirichlet_solution
    (isBounded_ball (0 : Vec d) (1 / 2)) hf
  refine ⟨ub, gb, hH0, ?_⟩
  have h := hsol.2
  simp only [hL'] at h
  exact h

/-- **Harmonic approximation from Theorem 11.10, deterministic part**: if the estimate of
Theorem 11.10 holds on `B_{1/2}` for a fixed `L` with constants `C, α, s, X` and data bound `M₁`,
then every solution `u` of `-∇·D_pL(∇u, ·) = 0` in `B_R`, `R ≥ 2`, whose gradient has
`L̲^{2+δ}(B_{R/2})` norm at most `M₁` is approximated on `B_{R/2}` by a solution of the
homogenized equation, with `R⁻¹ ‖u - ū‖_{L̲²(B_{R/2})} ≤ C₀ (C (K + M₁) R^{-α(d-s)} + X R^{-s})`. -/
theorem exists_nonlinear_harmonicApprox_of_bound (hd : 2 ≤ d) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {Λ K : ℝ}, 1 ≤ K → ∀ (P : Measure (Lagrangian d Λ K)),
      LagrangianLawHypotheses P → ∀ (L : Lagrangian d Λ K) {δ M₁ C α s X : ℝ},
      0 < δ → δ ≤ 1 / d → 0 ≤ M₁ → 0 ≤ C → 0 ≤ X →
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∀ (f : Vec d → ℝ) (F : Vec d → Vec d),
          IsW1p (ball 0 (1 / 2)) (ENNReal.ofReal (2 + δ)) f F →
        PDE.eLpMeanNormOn (ball 0 (1 / 2)) (ENNReal.ofReal (2 + δ))
            (fun x => euclideanNorm (F x)) ≤ ENNReal.ofReal M₁ →
        ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
        H01 (ball 0 (1 / 2)) (fun x => uε x - f x) (fun x => gε x - F x) →
        HasWeakDivergence (ball 0 (1 / 2)) (fun x => L.flux (gε x) (ε⁻¹ • x)) (fun _ => 0) →
        H01 (ball 0 (1 / 2)) (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence (ball 0 (1 / 2)) (fun x => effFlux P (g x)) (fun _ => 0) →
        vectorHatNegativeSobolevNorm (ball 0 (1 / 2)) (fun x => gε x - g x) +
            vectorHatNegativeSobolevNorm (ball 0 (1 / 2))
              (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) ≤
          ENNReal.ofReal (C * (K + M₁) * ε ^ (α * ((d : ℝ) - s)) + X * ε ^ s)) →
      ∀ R : ℝ, 2 ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball 0 R) u g → L.IsSolution (ball 0 R) u g →
        PDE.eLpMeanNormOn (ball 0 (R / 2)) (ENNReal.ofReal (2 + δ))
            (fun x => euclideanNorm (g x)) ≤ ENNReal.ofReal M₁ →
        ∃ (ubar : Vec d → ℝ) (gbar : Vec d → Vec d), H1 (ball 0 (R / 2)) ubar gbar ∧
          HasWeakDivergence (ball 0 (R / 2)) (fun x => effFlux P (gbar x)) (fun _ => 0) ∧
          1 / R * scalarRms volume (ball 0 (R / 2)) (fun x => u x - ubar x) ≤
            C₀ * (C * (K + M₁) * R⁻¹ ^ (α * ((d : ℝ) - s)) + X * R⁻¹ ^ s) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_scalarRms_le_vectorHat_of_H01 (d := d)
    (isOpen_ball (0 : Vec d) (1 / 2)) ball_zero_subset_triadicCube
    (volume_ball_ne_zero' 0 (by norm_num))
  refine ⟨C₀, hC₀, fun {Λ K} hK P hP L {δ M₁ C α s X} hδ hδd hM₁ hC hX h11 R hR u g hug hsol hM =>
    ?_⟩
  have hR0 : 0 < R := by linarith
  have hRU : R⁻¹ • ball (0 : Vec d) (R / 2) = ball 0 (1 / 2) := by
    rw [smul_ball_zero (inv_pos.2 hR0)]; congr 1; field_simp
  have hSR : ball (0 : Vec d) (R / 2) ⊆ ball 0 R := fun x hx => by
    have h : euclideanNorm x < R / 2 := mem_ball_zero_iff'.1 hx
    exact mem_ball_zero_iff'.2 (by linarith)
  obtain ⟨hH1, hdivε⟩ := rescale_solution hR0 L hug hsol
  obtain ⟨hW, hFn⟩ := isW1p_rescale hd hδd hR0 (hug.mono hSR) hM
  obtain ⟨ub, gb, hH0, hdivub⟩ := exists_effective_dirichlet hK hP hH1
  have hHf := (H01_zero (ball (0 : Vec d) (1 / 2))).congr (u := fun _ => 0)
    (u' := fun x => R⁻¹ * u (R • x) - R⁻¹ * u (R • x))
    (g' := fun x => g (R • x) - g (R • x)) (fun x => (sub_self _).symm)
    (fun x => (sub_self _).symm)
  have hb := h11 R⁻¹ (inv_pos.2 hR0) (inv_le_comm₀ hR0 (by norm_num) |>.2 (by linarith))
    _ _ hW hFn _ _ _ _ hHf hdivε hH0 hdivub
  have hdiff : H01 (ball 0 (1 / 2)) (fun x => R⁻¹ * u (R • x) - ub x)
      (fun x => g (R • x) - gb x) :=
    ((H01_zero (ball (0 : Vec d) (1 / 2))).sub hH0).congr (fun x => by ring)
      (fun x => by simp)
  have hB0 : 0 ≤ C * (K + M₁) * R⁻¹ ^ (α * ((d : ℝ) - s)) + X * R⁻¹ ^ s :=
    add_nonneg (mul_nonneg (mul_nonneg hC (by linarith)) (Real.rpow_nonneg (inv_nonneg.2 hR0.le) _))
      (mul_nonneg hX (Real.rpow_nonneg (inv_nonneg.2 hR0.le) _))
  have hrms : scalarRms volume (ball 0 (1 / 2)) (fun x => R⁻¹ * u (R • x) - ub x) ≤
      C₀ * (C * (K + M₁) * R⁻¹ ^ (α * ((d : ℝ) - s)) + X * R⁻¹ ^ s) := by
    have h1 := hC₀b _ _ hdiff
    have h2 := h1.trans (mul_le_mul_right (le_self_add.trans hb) _)
    rw [← ENNReal.ofReal_mul hC₀, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀ hB0)] at h2
    exact h2
  have hubH1 : H1 (ball 0 (1 / 2)) ub gb := by
    simpa only [sub_add_cancel] using hH0.h1.add hH1
  refine ⟨fun x => R * ub (R⁻¹ • x), fun x => gb (R⁻¹ • x), rescale_back hR0 hubH1,
    rescale_back_div hR0 hdivub, ?_⟩
  have hsc : scalarRms volume (ball 0 (R / 2)) (fun x => u x - R * ub (R⁻¹ • x)) =
      R * scalarRms volume (ball 0 (1 / 2)) (fun x => R⁻¹ * u (R • x) - ub x) := by
    have e : (fun x => u x - R * ub (R⁻¹ • x)) =
        fun x => R * ((fun y => R⁻¹ * u (R • y) - ub y) (R⁻¹ • x)) := by
      funext x
      simp only [smul_inv_smul₀ hR0.ne']
      field_simp
    have hs := TwoScale.scalarRms_comp_smul (inv_pos.2 hR0) (ball (0 : Vec d) (R / 2))
      (fun y => R⁻¹ * u (R • y) - ub y)
    rw [hRU] at hs
    rw [e, TwoScale.scalarRms_const_mul, abs_of_pos hR0, hs]
  rw [hsc, ← mul_assoc, one_div, inv_mul_cancel₀ hR0.ne', one_mul]
  exact hrms

end QSH
