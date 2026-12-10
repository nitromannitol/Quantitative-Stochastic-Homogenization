import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedFrame
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3Event
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep45
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep2Os
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallMeanSquareComparison

/-!
# Lemma 4.21, the quantitative (4.88): Steps 2-5 at `v = ℓ_{e_j} + φ_{e_j}`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.21, (4.88) (AKM 10106-10108): "It is not hard to show, by (3.101) and (4.87), that
`r ⩾ C ∨ Y_γs ⟹ {w_1, ..., w_d}` is linearly independent."

Filled gap (qa-249h3): quantitative (4.88), the frame constant `√m/(2d)` on `{r ⩾ r₀ ∨ Y_γs}`, by
(4.87), minimality, corrector sublinearity (Theorem 3.8 (i)₁, library
`exists_ae_sublinearCorrectorFamily` at `γs`), Step 3 and Step 4 at `v = ℓ_{e_j} + φ_{e_j}`.

Contents (deterministic, for one corrector family `F` above its scale `R₀`):
* `SublinearCorrectorFamily.integral_sq_sub_average_le`: for `S ≤ t`,
  `∫_{B_t} (φ_{e_j} − ⨍_{B_S} φ_{e_j})² ≤ 4 (t/S)^d |B_t| (C₁ t^{1−μ})²` (the oscillation bound of
  the family on `B_t` and the change of the mean from `B_t` to `B_S`);
* `SublinearCorrectorFamily.objective_le` (step 2 of the route): `I[φ_{e_j} − c_j] ≤ C (κ_S S)²`
  with `κ_S = C₁ S^{−μ}` and `c_j = ⨍_{B_S} φ_{e_j}`, by the layer-cake chain of Step 3
  (`objective_le_of_estimate_4_100`, Jensen in `y` and the shells `B_{tS}`).
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The corrector of a family about its mean on `B_S`, on the larger ball `B_t`**: for
`R₀ ≤ S ≤ t`, `∫_{B_t} (φ_{e_j} − ⨍_{B_S} φ_{e_j})² ≤ 4 (t/S)^d |B_t| (C₁ t^{1−μ})²`. -/
theorem SublinearCorrectorFamily.integral_sq_sub_average_le {Λ : ℝ} {a : CoefficientField d Λ}
    {D : Mat d} {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) {S t : ℝ} (hS : 0 < S)
    (hR : R₀ ≤ S) (hSt : S ≤ t) (j : Fin d) :
    ∫ x in ball 0 t, (F.φ j x - ⨍ y in ball 0 S, F.φ j y) ^ 2 ≤
      4 * (t / S) ^ d * volume.real (ball (0 : Vec d) t) * (C₁ * t ^ (1 - μ)) ^ 2 := by
  have ht : 0 < t := hS.trans_le hSt
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) t)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 t)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) S)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 S)
  set A : ℝ := ⨍ y in ball 0 t, F.φ j y with hA
  set c : ℝ := ⨍ y in ball 0 S, F.φ j y with hc
  set M : ℝ := C₁ * t ^ (1 - μ) with hM
  set Vt : ℝ := volume.real (ball (0 : Vec d) t) with hVtdef
  set VS : ℝ := volume.real (ball (0 : Vec d) S) with hVSdef
  have hVt : 0 < Vt := volume_real_ball_pos 0 ht
  have hVS : 0 < VS := volume_real_ball_pos 0 hS
  have hsub : ball (0 : Vec d) S ⊆ ball 0 t := ball_zero_subset_ball_zero hSt
  have hφt := (F.memLp j t ht).1
  have hφS := (F.memLp j S hS).1
  have hgt : MemLp (fun x => F.φ j x - A) 2 (volume.restrict (ball 0 t)) :=
    hφt.sub (memLp_const A)
  have hosc : scalarRms volume (ball 0 t) (fun x => F.φ j x - A) ≤ M := by
    have hs : 0 ≤ ∑ i, ∑ k, scalarRms volume (ball 0 t)
        (fun x => F.σ j x i k - ⨍ y in ball 0 t, F.σ j y i k) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
    have h := F.oscillation j t (hR.trans hSt)
    rw [hA]
    linarith
  have h1 : ∫ x in ball 0 t, (F.φ j x - A) ^ 2 ≤ Vt * M ^ 2 :=
    integral_sq_le_of_scalarRms_le hVt hosc
  have h2 : ∫ x in ball 0 S, (F.φ j x - A) ^ 2 ≤ ∫ x in ball 0 t, (F.φ j x - A) ^ 2 :=
    setIntegral_mono_set hgt.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)
      hsub.eventuallyLE
  -- the change of the mean from `B_t` to `B_S`
  have h3 : (c - A) ^ 2 ≤ VS⁻¹ * ∫ x in ball 0 S, (F.φ j x - A) ^ 2 := by
    have hgS : MemLp (fun x => F.φ j x - A) 2 (volume.restrict (ball 0 S)) :=
      hφS.sub (memLp_const A)
    have hm : (volume.restrict (ball (0 : Vec d) S)).real Set.univ ≠ 0 := by
      rw [measureReal_restrict_apply_univ]
      exact hVS.ne'
    have h := sq_average_le_average_sq (volume.restrict (ball (0 : Vec d) S)) hm hgS
    have e1 : (⨍ x in ball (0 : Vec d) S, (F.φ j x - A)) = c - A := by
      rw [hc, setAverage_eq, setAverage_eq, integral_sub (hφS.integrable one_le_two)
        (integrable_const A), setIntegral_const]
      simp only [smul_eq_mul]
      rw [← hVSdef]
      field_simp
    have e2 : (⨍ x in ball (0 : Vec d) S, (F.φ j x - A) ^ 2) =
        VS⁻¹ * ∫ x in ball 0 S, (F.φ j x - A) ^ 2 := by
      rw [setAverage_eq, smul_eq_mul]
    rw [e1, e2] at h
    exact h
  have hpt : ∀ x, (F.φ j x - c) ^ 2 ≤ 2 * (F.φ j x - A) ^ 2 + 2 * (c - A) ^ 2 := fun x => by
    nlinarith [sq_nonneg (F.φ j x - A + (c - A))]
  have hint1 : Integrable (fun x => (F.φ j x - c) ^ 2) (volume.restrict (ball 0 t)) :=
    (hφt.sub (memLp_const c)).integrable_sq
  have h4 : ∫ x in ball 0 t, (F.φ j x - c) ^ 2 ≤
      2 * (∫ x in ball 0 t, (F.φ j x - A) ^ 2) + 2 * (c - A) ^ 2 * Vt := by
    calc ∫ x in ball 0 t, (F.φ j x - c) ^ 2
        ≤ ∫ x in ball 0 t, (2 * (F.φ j x - A) ^ 2 + 2 * (c - A) ^ 2) :=
          integral_mono hint1 ((hgt.integrable_sq.const_mul 2).add (integrable_const _)) hpt
      _ = 2 * (∫ x in ball 0 t, (F.φ j x - A) ^ 2) + 2 * (c - A) ^ 2 * Vt := by
          have hadd := integral_add (μ := volume.restrict (ball (0 : Vec d) t))
            (hgt.integrable_sq.const_mul 2) (integrable_const (2 * (c - A) ^ 2))
          have hmul : ∫ x in ball 0 t, 2 * (F.φ j x - A) ^ 2 =
              2 * ∫ x in ball 0 t, (F.φ j x - A) ^ 2 := integral_const_mul _ _
          have hcst : ∫ _ in ball (0 : Vec d) t, 2 * (c - A) ^ 2 = Vt * (2 * (c - A) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul]
          rw [hadd, hmul, hcst]
          ring
  have hratio : Vt = (t / S) ^ d * VS := by
    have h := volume_real_ball_mul (d := d) (div_pos ht hS) S
    rwa [div_mul_cancel₀ t hS.ne'] at h
  have hr1 : 1 ≤ (t / S) ^ d := one_le_pow₀ ((one_le_div hS).2 hSt)
  have h5 : (c - A) ^ 2 ≤ (t / S) ^ d * M ^ 2 := by
    calc (c - A) ^ 2 ≤ VS⁻¹ * (Vt * M ^ 2) :=
          h3.trans (mul_le_mul_of_nonneg_left (h2.trans h1) (inv_nonneg.2 hVS.le))
      _ = (t / S) ^ d * M ^ 2 := by
          rw [hratio]
          field_simp
  have h7 := mul_le_mul_of_nonneg_right hr1 (mul_nonneg hVt.le (sq_nonneg M))
  calc ∫ x in ball 0 t, (F.φ j x - c) ^ 2
      ≤ 2 * (∫ x in ball 0 t, (F.φ j x - A) ^ 2) + 2 * (c - A) ^ 2 * Vt := h4
    _ ≤ 2 * (Vt * M ^ 2) + 2 * ((t / S) ^ d * M ^ 2 * Vt) := by
        have h6 := mul_le_mul_of_nonneg_right h5 hVt.le
        linarith [h1, h6]
    _ ≤ 4 * (t / S) ^ d * Vt * M ^ 2 := by
        ring_nf at h7 ⊢
        linarith

/-- **Step 2 of the route of the quantitative (4.88)**: above the scale of the family
(`R₀ ≤ S ≤ T`), for `d ≤ 2m` and `μ ≥ 0`, the objective of the corrector about its mean on `B_S`
is `I[φ_{e_j} − ⨍_{B_S} φ_{e_j}] ≤ C (C₁ S^{−μ} S)²`, `C(d, m, σ, θ)`: the layer-cake chain of
Step 3 (`objective_le_of_estimate_4_100`, Jensen in `y` and the shells `B_{tS}`) with the shell
bound `integral_sq_sub_average_le`. -/
theorem SublinearCorrectorFamily.objective_le {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {m : ℕ} (hm : d ≤ 2 * m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : ℝ} {a : CoefficientField d Λ} {D : Mat d} {μ C₁ R₀ : ℝ}
      (F : SublinearCorrectorFamily a D μ C₁ R₀), 0 ≤ μ → ∀ {S T : ℝ}, 0 < S → R₀ ≤ S →
      S ≤ T → ∀ j : Fin d,
      localizationObjective 0 T S σ θ (fun x => F.φ j x - ⨍ y in ball 0 S, F.φ j y) ≤
        C * (C₁ * S ^ (-μ) * S) ^ 2 := by
  obtain ⟨C, hC, h⟩ := objective_le_of_estimate_4_100 (d := d) hσ hθ hθ1 m
  set B1 : ℝ := volume.real (ball (0 : Vec d) 1) with hB1
  have hB10 : 0 < B1 := volume_real_ball_pos 0 one_pos
  refine ⟨C * (4 * B1), by positivity, fun {Λ a D μ C₁ R₀} F hμ {S T} hS hR hST j => ?_⟩
  have hT : 0 < T := hS.trans_le hST
  set c : ℝ := ⨍ y in ball 0 S, F.φ j y with hc
  set f : Vec d → ℝ := fun x => F.φ j x - c with hf
  set K : ℝ := 2 * Real.sqrt B1 * C₁ * S ^ (-μ) * (T / S) ^ m with hK
  have hfm : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball (0 : Vec d) R)) := fun R hR => by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
    exact (F.memLp j R hR).1.sub (memLp_const c)
  have hfae : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_forall_ball fun R hR => (hfm R hR).aestronglyMeasurable
  have hshell : ∀ t, S ≤ t → t ≤ T → ∫⁻ x in ball 0 t, ENNReal.ofReal (f x ^ 2) ≤
      ENNReal.ofReal (t ^ d * (K * (t / T) ^ (m + 1) * T) ^ 2) := by
    intro t hSt _
    have ht : 0 < t := hS.trans_le hSt
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) t)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 t)
    rw [← ofReal_integral_eq_lintegral_ofReal (hfm t ht).integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsh := F.integral_sq_sub_average_le hS hR hSt j
    have hvol : volume.real (ball (0 : Vec d) t) = t ^ d * B1 := by
      have h := volume_real_ball_mul (d := d) ht 1
      rwa [mul_one] at h
    have hKt : K * (t / T) ^ (m + 1) * T = 2 * Real.sqrt B1 * C₁ * S ^ (-μ) * (t / S) ^ m * t := by
      rw [hK, div_pow, div_pow, div_pow]
      field_simp
      ring
    have hts : 1 ≤ t / S := (one_le_div hS).2 hSt
    have hpow : (t / S) ^ d ≤ ((t / S) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm m 2]
      exact pow_le_pow_right₀ hts hm
    have hneg : t ^ (-μ) ≤ S ^ (-μ) := by
      rw [Real.rpow_neg ht.le, Real.rpow_neg hS.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hS μ) (Real.rpow_le_rpow hS.le hSt hμ)
    have hrp0 : 0 ≤ t ^ (1 - μ) := Real.rpow_nonneg ht.le _
    have hrp : t ^ (1 - μ) ≤ t * S ^ (-μ) := by
      rw [show 1 - μ = 1 + -μ by ring, Real.rpow_add ht, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hneg ht.le
    have hA0 : 0 ≤ 4 * B1 * C₁ ^ 2 * t ^ d := by positivity
    have hP0 : 0 ≤ (t / S) ^ d := by positivity
    calc ∫ x in ball 0 t, f x ^ 2
        ≤ 4 * (t / S) ^ d * volume.real (ball (0 : Vec d) t) * (C₁ * t ^ (1 - μ)) ^ 2 := hsh
      _ = 4 * B1 * C₁ ^ 2 * t ^ d * ((t / S) ^ d * (t ^ (1 - μ)) ^ 2) := by
          rw [hvol]
          ring
      _ ≤ 4 * B1 * C₁ ^ 2 * t ^ d * (((t / S) ^ m) ^ 2 * (t * S ^ (-μ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hA0
          exact mul_le_mul hpow (pow_le_pow_left₀ hrp0 hrp 2) (by positivity) (by positivity)
      _ = t ^ d * (K * (t / T) ^ (m + 1) * T) ^ 2 := by
          have e : Real.sqrt B1 ^ 2 = B1 := Real.sq_sqrt hB10.le
          have e2 : (2 * Real.sqrt B1 * C₁ * S ^ (-μ) * (t / S) ^ m * t) ^ 2 =
              4 * Real.sqrt B1 ^ 2 * C₁ ^ 2 * (S ^ (-μ)) ^ 2 * ((t / S) ^ m) ^ 2 * t ^ 2 := by
            ring
          rw [hKt, e2, e]
          ring
  have hobj := h 0 S T K hS hST f hfae hshell
  have hfi : IntegrableOn f (ball 0 T) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) T)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 T)
    exact (hfm T hT).integrable one_le_two
  rw [← ofReal_localizationObjective_eq hS hθ hfi] at hobj
  have hW : K ^ 2 * (S / T) ^ (2 * m) * S ^ 2 = 4 * B1 * (C₁ * S ^ (-μ) * S) ^ 2 := by
    have e1 : ((T / S) ^ m) ^ 2 * (S / T) ^ (2 * m) = 1 := by
      rw [← pow_mul, mul_comm m 2, ← mul_pow, div_mul_div_comm, mul_comm T S,
        div_self (mul_pos hS hT).ne', one_pow]
    have e : Real.sqrt B1 ^ 2 = B1 := Real.sq_sqrt hB10.le
    calc K ^ 2 * (S / T) ^ (2 * m) * S ^ 2
        = 4 * Real.sqrt B1 ^ 2 * (C₁ * S ^ (-μ) * S) ^ 2 *
            (((T / S) ^ m) ^ 2 * (S / T) ^ (2 * m)) := by
          rw [hK]
          ring
      _ = 4 * B1 * (C₁ * S ^ (-μ) * S) ^ 2 := by
          rw [e1, e]
          ring
  rw [hW] at hobj
  have hnn : 0 ≤ C * (4 * B1 * (C₁ * S ^ (-μ) * S) ^ 2) := by positivity
  have := (ENNReal.ofReal_le_ofReal_iff hnn).1 hobj
  linarith

/-- **Minimality at `v = ℓ_{e_j} + φ_{e_j}`** (route step 1, (4.87) and the minimality of `w_j`,
then the triangle inequality for `I^{1/2}`): if `‖e_j + ∇φ_{e_j}‖_{L̲²(B_T)} ≤ C₀`
(`vectorRms_column_le`), the coordinate minimizer `w_j` satisfies
`I[w_j − (v_j − c)]^{1/2} ≤ 2 I[φ_{e_j} − c]^{1/2}`, `v_j = ℓ_{e_j} + φ_{e_j}` (`harmonicA1`). -/
theorem SublinearCorrectorFamily.sqrt_objective_minimizer_le {Λ : ℝ} {a : CoefficientField d Λ}
    {D : Mat d} {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ)
    {T S σ θ C₀ : ℝ} {j : Fin d} {w : LocalHarmonic a 0 T}
    (hw : IsCoordinateMinimizer S σ θ C₀ j w) (hS : 0 < S) (hθ : 0 < θ) (hT : 0 < T) (c : ℝ)
    (hadm : vectorRms volume (ball 0 T) (fun x => unitVector j + F.gφ j x) ≤ C₀) :
    Real.sqrt (localizationObjective 0 T S σ θ
        (fun x => w.potential x - ((F.harmonicA1 hμ j).potential x - c))) ≤
      2 * Real.sqrt (localizationObjective 0 T S σ θ (fun x => F.φ j x - c)) := by
  have hmin := hw.le_of_harmonicA1 (F.harmonicA1 hμ j) hT c hadm
  have e1 : (fun x => (F.harmonicA1 hμ j).potential x - c - (x - 0) j) =
      fun x => F.φ j x - c := by
    funext x
    simp only [SublinearCorrectorFamily.harmonicA1_potential, sub_zero, dot_unitVector_left]
    ring
  rw [e1] at hmin
  have e2 : (fun x => w.potential x - ((F.harmonicA1 hμ j).potential x - c)) =
      fun x => (w.potential x - (x - 0) j) - (F.φ j x - c) := by
    funext x
    simp only [SublinearCorrectorFamily.harmonicA1_potential, sub_zero, dot_unitVector_left]
    ring
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) T)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 T)
  have hf : IntegrableOn (fun x => w.potential x - (x - 0) j) (ball 0 T) := by
    have h := (w.square_integrable.sub (memLp_coordinate_ball T j)).integrable one_le_two
    exact h.congr (Eventually.of_forall fun x => by simp)
  have hg : IntegrableOn (fun x => F.φ j x - c) (ball 0 T) :=
    ((F.memLp j T hT).1.sub (memLp_const c)).integrable one_le_two
  rw [e2]
  refine (sqrt_localizationObjective_sub_le hS hθ hf hg).trans ?_
  have h := Real.sqrt_le_sqrt hmin
  linarith

end QSH
