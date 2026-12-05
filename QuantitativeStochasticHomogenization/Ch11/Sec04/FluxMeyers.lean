import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceEquation

/-!
# The global Meyers estimate for the heterogeneous problem

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, estimate (11.79).

Let `u` solve `-∇·D_p L(∇u, ·/ε) = 0` in a bounded Lipschitz domain `U`, with weak gradient `g`
and `u - f ∈ H¹₀(U)`. The flux `D_p L(·, x)` is strongly monotone (11.6) and Lipschitz (11.7),
so `b(x) = D_p L(g(x), ε⁻¹x) - D_p L(0, ε⁻¹x)` satisfies `b·g ≥ |g|²` and `|b| ≤ Λ₀|g|`, and the
linearization `a = linearizationFieldOf` has `a g = 2 b`. Since `2 D_p L(g, ε⁻¹x)` equals
`a g + 2 D_p L(0, ε⁻¹x)`, the function `u` solves a linear equation with measurable uniformly
elliptic coefficients and the divergence-form datum `2 D_p L(0, ε⁻¹·)`, which is bounded by `2K`
by (11.8). Theorem C.7 (for `δ > 0`) and the energy estimate (C.17) (for `δ = 0`) give the bound.

* `exists_meyers_flux`: the estimate (11.79).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem eLpMeanNormOn_le_ofReal_of_ae_bound {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {p : ℝ≥0∞} {f : Vec d → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U))
    (h : ∀ᵐ x ∂(volume.restrict U), ‖f x‖ ≤ M) :
    PDE.eLpMeanNormOn U p f ≤ ENNReal.ofReal M := by
  have hae : ∀ᵐ x ∂((volume U)⁻¹ • volume.restrict U), ‖f x‖ ≤ M :=
    Measure.ae_smul_measure h _
  have h1 : ((volume U)⁻¹ • volume.restrict U) Set.univ = 1 := by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hU0 hUt]
  have := eLpNorm_le_of_ae_bound (p := p) (hf.smul_measure _) hae
  rw [h1, ENNReal.one_rpow, one_mul] at this
  exact this

private theorem add_mul_le_mul_add {A B C : ℝ} (hA : A ≤ C) (hB : B ≤ C) (X k : ℝ≥0∞) :
    ENNReal.ofReal A * X + ENNReal.ofReal B * k ≤ ENNReal.ofReal C * (k + X) := by
  calc ENNReal.ofReal A * X + ENNReal.ofReal B * k
      ≤ ENNReal.ofReal C * X + ENNReal.ofReal C * k :=
        add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hA) le_rfl)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl)
    _ = ENNReal.ofReal C * (k + X) := by rw [← mul_add, add_comm]

private theorem meyers_const_le {A K C : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ C) (hA2 : A * 2 ≤ C)
    (X : ℝ≥0∞) :
    ENNReal.ofReal A * (X + ENNReal.ofReal (2 * K)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal K + X) := by
  have h3 : ENNReal.ofReal (2 * K) = ENNReal.ofReal 2 * ENNReal.ofReal K :=
    ENNReal.ofReal_mul (by norm_num)
  have h2 : ENNReal.ofReal (A * 2) = ENNReal.ofReal A * ENNReal.ofReal 2 :=
    ENNReal.ofReal_mul hA
  have := add_mul_le_mul_add hA1 hA2 X (ENNReal.ofReal K)
  rw [h2] at this
  calc ENNReal.ofReal A * (X + ENNReal.ofReal (2 * K))
      = ENNReal.ofReal A * X + ENNReal.ofReal A * ENNReal.ofReal 2 * ENNReal.ofReal K := by
        rw [h3]; ring
    _ ≤ _ := this

private theorem energy_const_le {C₂ Λ₁ K C : ℝ} (hC₂ : 0 ≤ C₂) (hΛ₁ : 0 ≤ Λ₁)
    (hC : C₂ * Λ₁ + 1 ≤ C) (hC' : C₂ * 2 ≤ C) (X : ℝ≥0∞) :
    ENNReal.ofReal C₂ * (ENNReal.ofReal Λ₁ * X + ENNReal.ofReal (2 * K)) + X ≤
      ENNReal.ofReal C * (ENNReal.ofReal K + X) := by
  have h1 : ENNReal.ofReal (C₂ * Λ₁ + 1) = ENNReal.ofReal C₂ * ENNReal.ofReal Λ₁ + 1 := by
    rw [ENNReal.ofReal_add (mul_nonneg hC₂ hΛ₁) zero_le_one, ENNReal.ofReal_mul hC₂,
      ENNReal.ofReal_one]
  have h2 : ENNReal.ofReal (C₂ * 2) = ENNReal.ofReal C₂ * ENNReal.ofReal 2 :=
    ENNReal.ofReal_mul hC₂
  have h3 : ENNReal.ofReal (2 * K) = ENNReal.ofReal 2 * ENNReal.ofReal K :=
    ENNReal.ofReal_mul (by norm_num)
  have := add_mul_le_mul_add hC hC' X (ENNReal.ofReal K)
  rw [h1, h2] at this
  calc ENNReal.ofReal C₂ * (ENNReal.ofReal Λ₁ * X + ENNReal.ofReal (2 * K)) + X
      = (ENNReal.ofReal C₂ * ENNReal.ofReal Λ₁ + 1) * X +
          ENNReal.ofReal C₂ * ENNReal.ofReal 2 * ENNReal.ofReal K := by
        rw [h3]; ring
    _ ≤ _ := this

/-- **The global Meyers estimate (11.79) for the heterogeneous problem**: a solution of
`-∇·D_p L(∇u, ·/ε) = 0` in `U` with `u - f ∈ H¹₀(U)` satisfies
`‖∇u‖_{L̲^{2+δ}(U)} ≤ C (K + ‖∇f‖_{L̲^{2+δ}(U)})`. -/
theorem exists_meyers_flux (hd : 2 ≤ d) {Λ : ℝ} :
    ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
      ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ L : Lagrangian d Λ K, ∀ ε : ℝ, 0 < ε →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ (f : Vec d → ℝ) (F : Vec d → Vec d),
      IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H01 U (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence U (fun x => L.flux (g x) (ε⁻¹ • x)) (fun _ => 0) →
        PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (g x)) ≤
          ENNReal.ofReal C * (ENNReal.ofReal K +
            PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))) := by
  intro U hU hUb
  have hUo : IsOpen U := hU.1
  have hU0 : volume U ≠ 0 := (hU.1.measure_pos volume hU.2.1.nonempty).ne'
  obtain ⟨R, hR, hUR⟩ := exists_subset_ball_zero hUb
  set Λ₀ : ℝ := max Λ 1 with hΛ₀def
  have hΛ₀ : 1 ≤ Λ₀ := le_max_right _ _
  set Λ₁ : ℝ := (2 * Λ₀ + 1) ^ 2 with hΛ₁def
  have hΛ₁ : 1 ≤ Λ₁ := by nlinarith
  have hΛ₁0 : 0 ≤ Λ₁ := by linarith
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hC7⟩ :=
    theorem_C_7_isW1p_of_isLipschitzDomain hd hΛ₁ hU hR hUR
  obtain ⟨C₂, hC₂, hE⟩ := lemma_C_8_energy hΛ₁ hUo hUb hU0
  set C : ℝ := C₁ * 2 + C₂ * (Λ₁ + 2) + 1 with hCdef
  have hCpos : 0 < C := by positivity
  refine ⟨δ₁, C, hδ₁, hCpos, ?_⟩
  intro K hK L ε hε δ hδ0 hδle f F hF u g hu hdiv
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hK0 : 0 ≤ K := by linarith
  have hεi : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
  -- the datum `2 D_p L(0, ε⁻¹ ·)`
  set F₀ : Vec d → Vec d := fun x => (2 : ℝ) • L.flux 0 (ε⁻¹ • x) with hF₀def
  have hsc : Measurable (fun x : Vec d => ε⁻¹ • x) := measurable_const_smul ε⁻¹
  have hfl : ∀ G : Vec d → Vec d, Measurable G →
      Measurable (fun x => L.flux (G x) (ε⁻¹ • x)) := fun G hG =>
    L.measurable_flux.comp (hG.prodMk hsc)
  have hF₀m : Measurable F₀ := (hfl (fun _ => 0) measurable_const).const_smul (2 : ℝ)
  have hF₀b : ∀ᵐ x ∂(volume.restrict U), ‖euclideanNorm (F₀ x)‖ ≤ 2 * K := by
    refine ae_restrict_of_ae ?_
    have h1 := (Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) hεi).ae
      L.ae_euclideanNorm_flux_le
    filter_upwards [h1] with x hx
    have h0 := hx 0
    rw [norm_euclideanNorm, hF₀def, euclideanNorm_smul]
    have : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    rw [this, mul_zero, add_zero] at h0
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hF₀L : ∀ (q : ℝ≥0∞) (i : Fin d), MemLp (fun x => F₀ x i) q (volume.restrict U) :=
    fun q i => MemLp.of_bound
      ((measurable_pi_apply i).comp hF₀m).aestronglyMeasurable (2 * K)
      (hF₀b.mono fun x hx => by
        rw [Real.norm_eq_abs]
        exact (abs_coord_le_euclideanNorm _ i).trans (by rwa [norm_euclideanNorm] at hx))
  have hF₀N : ∀ q : ℝ≥0∞,
      PDE.eLpMeanNormOn U q (fun x => euclideanNorm (F₀ x)) ≤ ENNReal.ofReal (2 * K) :=
    fun q => eLpMeanNormOn_le_ofReal_of_ae_bound hU0 hUt
      (memLp_euclideanNorm_of_coord (fun i => hF₀L 2 i)).aestronglyMeasurable hF₀b
  -- the linearized equation
  have hgm : AEStronglyMeasurable g (volume.restrict U) := by
    have h := hu.2.1.aestronglyMeasurable.add hF.2.1.aestronglyMeasurable
    have e : ((fun x => g x - F x) + F) = g := by
      funext x
      simp
    rwa [e] at h
  set g' : Vec d → Vec d := hgm.mk g with hg'def
  have hGm : Measurable g' := hgm.stronglyMeasurable_mk.measurable
  set b : Vec d → Vec d := fun x => L.flux (g' x) (ε⁻¹ • x) - L.flux 0 (ε⁻¹ • x) with hbdef
  have hb : Measurable b := (hfl g' hGm).sub (hfl (fun _ => 0) measurable_const)
  have hb1 : ∀ x, euclideanSq (g' x) ≤ dot (b x) (g' x) := fun x => by
    have h := L.euclideanSq_le_dot_flux_sub (g' x) 0 (ε⁻¹ • x)
    simpa using h
  have hb2 : ∀ x, euclideanNorm (b x) ≤ Λ₀ * euclideanNorm (g' x) := fun x => by
    have h := L.euclideanNorm_flux_sub_le (g' x) 0 (ε⁻¹ • x)
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  set a : CoefficientField d Λ₁ := linearizationFieldOf hΛ₀ hGm hb hb1 hb2 with hadef
  have hamul : ∀ x, (a x).mulVec (g' x) = (2 : ℝ) • b x :=
    linearizationFieldOf_mulVec hΛ₀ hGm hb hb1 hb2
  have hdivA : HasWeakDivergence U (fun x => (a x).mulVec (g x) + F₀ x) (fun _ => 0) := by
    have hdiv2 := hasWeakDivergence_const_smul hdiv 2
    simp only [mul_zero] at hdiv2
    refine hdiv2.congr_ae_restrict hUo ?_
    filter_upwards [hgm.ae_eq_mk] with x hx
    show (2 : ℝ) • L.flux (g x) (ε⁻¹ • x) = (a x).mulVec (g x) + (2 : ℝ) • L.flux 0 (ε⁻¹ • x)
    rw [hx, hamul x]
    simp only [hbdef, smul_sub, sub_add_cancel]
    rfl
  rcases hδ0.eq_or_lt with hδ | hδ
  · -- the energy estimate
    subst hδ
    have h2 : ENNReal.ofReal (2 + 0 : ℝ) = 2 := by simp
    have h2' : ENNReal.ofReal (2 : ℝ) = 2 := by simp
    rw [h2] at hF ⊢
    have hFm : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U) := fun i => hF.2.1.eval i
    have hAF : ∀ i, MemLp (fun x => (a x).mulVec (F x) i) 2 (volume.restrict U) :=
      memLp_coefficient_mulVec_apply_of_coord hΛ₁0 a hFm
    have hAF₀ : ∀ i, MemLp (fun x => (a x).mulVec (F x) i + F₀ x i) 2 (volume.restrict U) :=
      fun i => (hAF i).add (hF₀L 2 i)
    have hdivE : HasWeakDivergence U
        (fun x => (a x).mulVec ((fun x => g x - F x) x) +
          ((a x).mulVec (F x) + F₀ x))
        (fun x => -(fun _ => (0 : ℝ)) x) := by
      have e : (fun x => (a x).mulVec ((fun x => g x - F x) x) +
          ((a x).mulVec (F x) + F₀ x)) = fun x => (a x).mulVec (g x) + F₀ x := by
        funext x
        simp only [Matrix.mulVec_sub]
        abel
      rw [e]
      simpa using hdivA
    have hmain := hE a (fun x => u x - f x) (fun x => g x - F x) (fun _ => 0)
      (fun x => (a x).mulVec (F x) + F₀ x) hu (MemLp.zero : MemLp (0 : Vec d → ℝ) 2 _)
      hAF₀ hdivE
    have hint : ∀ i, IntegrableOn (fun x => (a x).mulVec (F x) i) U volume := fun i =>
      (hAF i).integrable one_le_two
    have hint₀ : ∀ i, IntegrableOn (fun x => F₀ x i) U volume := fun i =>
      (hF₀L 2 i).integrable one_le_two
    have hsplit := negativeSobolevOneNorm_add_le (s := 2) (U := U) (f := fun _ => 0)
      (F := fun x => (a x).mulVec (F x)) (G := F₀) integrableOn_zero hint hint₀
    have hneg1 := negativeSobolevOneNorm_zero_le hU0 (s := 2) one_lt_two
      (H := fun x => (a x).mulVec (F x)) (by rw [h2']; exact hAF)
    have hneg2 := negativeSobolevOneNorm_zero_le hU0 (s := 2) one_lt_two
      (H := F₀) (by rw [h2']; exact fun i => hF₀L 2 i)
    rw [h2'] at hneg1 hneg2
    have hnAF : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm ((a x).mulVec (F x))) ≤
        ENNReal.ofReal Λ₁ * PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x)) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (Eventually.of_forall fun x => ?_) _
      · exact (memLp_euclideanNorm_of_coord hAF).aestronglyMeasurable.smul_measure _
      · rw [norm_euclideanNorm, norm_euclideanNorm]
        exact euclideanNorm_coefficient_mulVec_le a hΛ₁0 x (F x)
    have hgF : ∀ i, MemLp (fun x => g x i - F x i) 2 (volume.restrict U) :=
      fun i => MemLp.eval hu.2.1 i
    have hgm2 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => by
      have e : (fun x => g x i) = (fun x => g x i - F x i) + fun x => F x i := by
        funext x
        simp
      rw [e]
      exact (hgF i).add (hFm i)
    have htri : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x)) ≤
        PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x - F x)) +
          PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x)) := by
      refine (eLpNorm_mono_real (g := (fun x => euclideanNorm (g x - F x)) +
        fun x => euclideanNorm (F x)) ?_ fun x => ?_).trans (eLpNorm_add_le one_le_two)
      · exact (memLp_euclideanNorm_of_coord hgm2).aestronglyMeasurable.smul_measure _
      · rw [norm_euclideanNorm]
        have := euclideanNorm_sub_le_add (g x) (F x) 0
        simp only [sub_zero] at this
        exact this
    have hrms : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x - F x)) =
        ENNReal.ofReal (vectorRms volume U (fun x => g x - F x)) :=
      eLpMeanNormOn_two_euclideanNorm_eq hU0 (G := fun x => g x - F x) hgF
    set X := PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x)) with hX
    have hnF₀ := hF₀N 2
    calc PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x))
        ≤ ENNReal.ofReal (vectorRms volume U (fun x => g x - F x)) + X := by
          rw [← hrms]; exact htri
      _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal Λ₁ * X + ENNReal.ofReal (2 * K)) + X := by
          gcongr
          exact hmain.trans (mul_le_mul' le_rfl
            (hsplit.trans (add_le_add (hneg1.trans hnAF) (hneg2.trans hnF₀))))
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal K + X) :=
          energy_const_le hC₂.le hΛ₁0 (by rw [hCdef]; linarith [hC₁])
            (by rw [hCdef]; nlinarith [hC₁, hC₂.le, hΛ₁]) X
  · -- the Meyers estimate of Theorem C.7
    have hp : (2 : ℝ) < 2 + δ := by linarith
    have hnF₀ : negativeSobolevOneNorm (2 + δ) U (fun _ => 0) F₀ ≤ ENNReal.ofReal (2 * K) :=
      (negativeSobolevOneNorm_zero_le hU0 (by linarith) (fun i => hF₀L _ i)).trans (hF₀N _)
    have hdivA' : HasWeakDivergence U (fun x => (a x).mulVec (g x) + F₀ x)
        (fun x => -(fun _ => (0 : ℝ)) x) := by simpa using hdivA
    have hmain := hC7 (2 + δ) hp a u f g F (fun _ => 0) F₀ hF hu
      (MemLp.zero : MemLp (0 : Vec d → ℝ) 2 _) (fun i => hF₀L 2 i)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnF₀) hdivA'
    rw [min_eq_right (by linarith)] at hmain
    refine hmain.2.trans ?_
    calc ENNReal.ofReal C₁ * (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ))
            (fun x => euclideanNorm (F x)) +
          negativeSobolevOneNorm (2 + δ) U (fun _ => 0) F₀)
        ≤ ENNReal.ofReal C₁ * (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ))
            (fun x => euclideanNorm (F x)) + ENNReal.ofReal (2 * K)) := by gcongr
      _ ≤ _ := meyers_const_le hC₁ (by rw [hCdef]; nlinarith [hC₂.le, hΛ₁])
          (by rw [hCdef]; nlinarith [hC₂.le, hΛ₁]) _

end QSH
