import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedFrame
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3Event
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep45
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep2Os
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallMeanSquareComparison
import QuantitativeStochasticHomogenization.Ch03.Sec03.GrowthIteration
import QuantitativeStochasticHomogenization.Ch03.Sec03.HomogeneousParts
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedA1Bridge
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Iteration
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroWeakGradientConstant
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec01.GaussianAverageBasis
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Gradient
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorBounds
import QuantitativeStochasticHomogenization.Ch04.Sec06.MeyersGaussianInputs
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep2Os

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
open scoped ENNReal Topology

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

/-- **The absorption of Step 3** (the real algebra closing `estimate_4_99_absorbed`): from (4.99)
in real form `|B₁| Z² ≤ C(1 + C₂₀)(B + J₀ + K₁(1 + C_I)² G² (S/T)^{2m} e)`, the growth
`G ≤ 3 C_P (T/S)^m F`, the triangle inequality `F ≤ a' + Z`, (4.100) at `t = S`
(`|B₁| a'² ≤ J₀`) and the smallness `C(1 + C₂₀)(18 C_P² K₁)(1 + C_I)² e ≤ |B₁|/2`:
`Z² ≤ (2C(1 + C₂₀) + 1)/|B₁| · (B + J₀)`. -/
theorem absorb_4_99 {C C20 K₁ CI CP B J0 B1 S T Z G F a' e : ℝ} {m : ℕ} (hS : 0 < S) (hT : 0 < T)
    (hB10 : 0 < B1) (hC : 0 ≤ C) (hC20 : 0 ≤ C20) (hK₁ : 0 ≤ K₁) (hCI : 0 ≤ CI) (hB : 0 ≤ B)
    (hJ0nn : 0 ≤ J0) (he0 : 0 ≤ e) (hG0 : 0 ≤ G) (hF0 : 0 ≤ F)
    (hG2 : G ≤ 3 * CP * (T / S) ^ m * F) (hF2 : F ≤ a' + Z) (ha'2 : B1 * a' ^ 2 ≤ J0)
    (h1 : B1 * Z ^ 2 ≤ C * (1 + C20) * (B + J0 + K₁ * (1 + CI) ^ 2 * G ^ 2 *
      (S / T) ^ (2 * m) * e))
    (hexp : C * (1 + C20) * (18 * CP ^ 2 * K₁) * (1 + CI) ^ 2 * e ≤ B1 / 2) :
    Z ^ 2 ≤ (2 * C * (1 + C20) + 1) / B1 * (B + J0) := by
  have hGsq : G ^ 2 * (S / T) ^ (2 * m) ≤ 9 * CP ^ 2 * F ^ 2 := by
    have hsq : G ^ 2 ≤ (3 * CP * (T / S) ^ m * F) ^ 2 := pow_le_pow_left₀ hG0 hG2 2
    have e1 : ((T / S) ^ m) ^ 2 * (S / T) ^ (2 * m) = 1 := by
      rw [← pow_mul, mul_comm m 2, ← mul_pow, div_mul_div_comm, mul_comm T S,
        div_self (mul_pos hS hT).ne', one_pow]
    calc G ^ 2 * (S / T) ^ (2 * m) ≤ (3 * CP * (T / S) ^ m * F) ^ 2 * (S / T) ^ (2 * m) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 9 * CP ^ 2 * F ^ 2 * (((T / S) ^ m) ^ 2 * (S / T) ^ (2 * m)) := by ring
      _ = 9 * CP ^ 2 * F ^ 2 := by rw [e1, mul_one]
  have hFsq : F ^ 2 ≤ 2 * a' ^ 2 + 2 * Z ^ 2 := by
    have := pow_le_pow_left₀ hF0 hF2 2
    linarith [sq_nonneg (a' - Z)]
  set Q : ℝ := C * (1 + C20) * K₁ * (1 + CI) ^ 2 * e with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hexp' : Q * (18 * CP ^ 2) ≤ B1 / 2 := by
    have : C * (1 + C20) * (18 * CP ^ 2 * K₁) * (1 + CI) ^ 2 * e = Q * (18 * CP ^ 2) := by
      rw [hQ]
      ring
    rw [← this]
    exact hexp
  have hlast : C * (1 + C20) * (K₁ * (1 + CI) ^ 2 * G ^ 2 * (S / T) ^ (2 * m) * e) ≤
      B1 / 2 * (a' ^ 2 + Z ^ 2) := by
    calc C * (1 + C20) * (K₁ * (1 + CI) ^ 2 * G ^ 2 * (S / T) ^ (2 * m) * e)
        = Q * (G ^ 2 * (S / T) ^ (2 * m)) := by rw [hQ]; ring
      _ ≤ Q * (9 * CP ^ 2 * (2 * a' ^ 2 + 2 * Z ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (hGsq.trans ?_) hQ0
          exact mul_le_mul_of_nonneg_left hFsq (by positivity)
      _ = Q * (18 * CP ^ 2) * (a' ^ 2 + Z ^ 2) := by ring
      _ ≤ B1 / 2 * (a' ^ 2 + Z ^ 2) := mul_le_mul_of_nonneg_right hexp' (by positivity)
  have hmain : B1 * Z ^ 2 ≤ (2 * C * (1 + C20) + 1) * (B + J0) := by
    have hCB : 0 ≤ C * (1 + C20) * (B + J0) := by positivity
    have e1 : C * (1 + C20) * (B + J0 + K₁ * (1 + CI) ^ 2 * G ^ 2 * (S / T) ^ (2 * m) * e) =
        C * (1 + C20) * (B + J0) +
          C * (1 + C20) * (K₁ * (1 + CI) ^ 2 * G ^ 2 * (S / T) ^ (2 * m) * e) := by ring
    rw [e1] at h1
    linarith [h1, hlast, ha'2]
  rw [div_mul_eq_mul_div, le_div_iff₀ hB10]
  linarith

/-- **(4.99) on the event of Step 3, with the remainder absorbed** (item C of the quantitative
(4.88)): the hypotheses of `estimate_4_99_on_event`, plus the smallness
`C (1 + C₂₀) K₁ (1 + C_I)² e^{−(T/S)²/(2c)} ≤ |B₁|/2` of the factor of the last term (it holds for
`T/S = r^ε` large). The last term
`K₁ (1 + C_I)² ‖ũ − (v − c)‖²_{L̲²(B_T)} (S/T)^{2m} e^{−(T/S)²/(2c)}` of (4.99) is bounded through
`ũ − (v − c) ∈ A_m`:
* Theorem 3.8 (i)_m on the event (`statementI`, `C_I R^{−δ} ≤ ½`) and the growth of polynomials of
  degree `≤ m` (`scalarRms_poly_growth`):
  `‖ũ − (v − c)‖_{L̲²(B_T)} ≤ 3 C_P (T/S)^m ‖ũ − (v − c)‖_{L̲²(B_S)}`;
* (4.100) at `t = S`: `‖ũ − w‖_{L̲²(B_S)} ≤ |B₁|^{−1/2} K₀ C_III C_w (S/T)^m S`;
and is absorbed into the left side. The conclusion is
`‖w − (v − c)‖²_{L̲²(B_S)} ≤ (2C(1 + C₂₀) + 1)/|B₁| · (B + (K₀ C_III C_w)² (S/T)^{2m} S²)`. -/
theorem estimate_4_99_absorbed {Λ : ℝ} (hd : 2 ≤ d) {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C c K₁ K₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ K₁ ∧ 0 < K₀ ∧
    ∀ (a : CoefficientField d Λ) (A : Mat d) (CI δ CIII C20 σ₀ X S T Cw B c₀ : ℝ),
      Step3Event a m A CI δ CIII C20 σ₀ θ X → 0 ≤ CI → 0 < δ → 0 ≤ CIII → 0 ≤ C20 →
      σ ≤ σ₀ → 0 < S → X ≤ S → S ≤ T → 0 ≤ B →
      C * (1 + C20) * K₁ * (1 + CI) ^ 2 * Real.exp (-(T / S) ^ 2 / (2 * c)) ≤
        volume.real (ball (0 : Vec d) 1) / 2 →
      ∀ (w : LocalHarmonic a 0 T) (v : HarmonicA1 a), IsLocalizationAdmissible Cw w →
      (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2)
            ((ball 0 T).indicator fun x => w.potential x - (v.potential x - c₀)) y ^ 2) ≤
        ENNReal.ofReal B →
      scalarRms volume (ball 0 S) (fun x => w.potential x - (v.potential x - c₀)) ^ 2 ≤
        (2 * C * (1 + C20) + 1) / volume.real (ball (0 : Vec d) 1) *
          (B + (K₀ * CIII * Cw) ^ 2 * (S / T) ^ (2 * m) * S ^ 2) := by
  obtain ⟨K₀, hK₀, h100⟩ := estimate_4_100 (d := d) hd
  obtain ⟨C, c, K₁, hC, hc, hK₁, h99⟩ := estimate_4_99_of_statementI (d := d) hσ hθ hθ1 m
  obtain ⟨CP, hCP, hpoly⟩ := scalarRms_poly_growth (d := d) m
  set B1 : ℝ := volume.real (ball (0 : Vec d) 1) with hB1
  have hB10 : 0 < B1 := volume_real_ball_pos 0 one_pos
  refine ⟨C, c, 18 * CP ^ 2 * K₁, K₀, hC, hc, by positivity, hK₀, fun a A CI δ CIII C20 σ₀ X S T
    Cw B c₀ hE hCI hδ hCIII hC20 hσσ₀ hS hXS hST hB hexp w v hw h94 => ?_⟩
  have hT : 0 < T := lt_of_lt_of_le hS hST
  have hXT : X ≤ T := hXS.trans hST
  obtain ⟨u, hu, hu100⟩ := h100 a m CIII X S T Cw hCIII hS hXS hST hE.statementIII w hw
  set v' : Vec d → ℝ := fun x => v.potential x - c₀ with hv'
  set w' : Vec d → ℝ := (ball 0 T).indicator w.potential with hw'
  have hvA : v' ∈ solutionGrowthSpace a m :=
    sub_mem_solutionGrowthSpace (solutionGrowthSpace_mono hm v.potential_mem_solutionGrowthSpace)
      (solutionGrowthSpace_mono (Nat.zero_le m) (const_mem_solutionGrowthSpace a c₀))
  have hf : (fun x => u x - v' x) ∈ solutionGrowthSpace a m := sub_mem_solutionGrowthSpace hu hvA
  have hball : ∀ {g : Vec d → ℝ}, g ∈ solutionGrowthSpace a m → ∀ R : ℝ,
      MemLp g 2 (volume.restrict (ball 0 R)) :=
    fun hg R => memLp_ball_of_mem_solutionGrowthSpace hg 0 R
  have hmeas : ∀ {g : Vec d → ℝ}, g ∈ solutionGrowthSpace a m → AEStronglyMeasurable g volume :=
    fun hg => aestronglyMeasurable_of_forall_ball fun R _ => (hball hg R).aestronglyMeasurable
  have hin : ∀ t, t ≤ T → ∀ x ∈ ball (0 : Vec d) t, w' x = w.potential x := fun t ht x hx => by
    have hxT : x ∈ ball (0 : Vec d) T := lt_of_lt_of_le hx ht
    rw [hw', indicator_of_mem hxT]
  have hwm : MemLp w' 2 (volume.restrict (ball (0 : Vec d) T)) :=
    w.square_integrable.ae_eq ((ae_restrict_iff' (measurableSet_ball' 0 T)).2
      (Eventually.of_forall fun x hx => (hin T le_rfl x hx).symm))
  have hwA : AEStronglyMeasurable w' volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_ball' 0 T)).2
      w.square_integrable.aestronglyMeasurable
  have hfinT : ∀ {g : Vec d → ℝ}, MemLp g 2 (volume.restrict (ball (0 : Vec d) T)) →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (g x ^ 2) < ⊤ := fun hg => by
    rw [lintegral_ball_sq_eq_scalarRms hg]
    exact ENNReal.ofReal_lt_top
  have h100w : ∀ t, S ≤ t → t ≤ T → ∫⁻ x in ball 0 t, ENNReal.ofReal ((w' x - u x) ^ 2) ≤
      ENNReal.ofReal (t ^ d * (K₀ * CIII * Cw * (t / T) ^ (m + 1) * T) ^ 2) := by
    intro t hSt htT
    rw [setLIntegral_congr_fun (measurableSet_ball' 0 t) fun x hx => by rw [hin t htT x hx]]
    exact hu100 t hSt htT
  have hind : (ball 0 T).indicator (fun x => w' x - v' x) =
      (ball 0 T).indicator (fun x => w.potential x - (v.potential x - c₀)) := by
    funext x
    by_cases hx : x ∈ ball (0 : Vec d) T
    · rw [indicator_of_mem hx, indicator_of_mem hx, hin T le_rfl x hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have h94' : (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
      ENNReal.ofReal (heatSmooth ((σ * S) ^ 2)
        ((ball 0 T).indicator fun x => w' x - v' x) y ^ 2) ≤ ENNReal.ofReal B := by
    rw [hind]
    exact h94
  obtain ⟨hfin, h473⟩ := hE.lemma420 _ hf S hXS
  obtain ⟨p, hp, hpb⟩ := hE.statementI _ hf
  have h := h99 S T (K₀ * CIII * Cw) B C20 hS hST hB hC20 w' u v' hwA (hmeas hu) (hmeas hvA)
    (hfinT hwm) (hfinT (hball hu T)) (hfinT (hball hvA T)) h100w h94' hfin (h473 σ hσ hσσ₀)
    A CI δ X p hCI hδ hE.one_le hXT (hE.small T hXT) (fun R _ => hball hf R) hp hpb
  have hL : ∫⁻ x in ball 0 S, ENNReal.ofReal ((w.potential x - (v.potential x - c₀)) ^ 2) ≤ _ :=
    Eq.trans_le (setLIntegral_congr_fun (measurableSet_ball' 0 S) fun x hx => by
      rw [hin S hST x hx]) h
  -- the real form
  have hSsub : volume.restrict (ball (0 : Vec d) S) ≤ volume.restrict (ball 0 T) :=
    Measure.restrict_mono (ball_zero_subset_ball_zero hST) le_rfl
  have hwS : MemLp w.potential 2 (volume.restrict (ball (0 : Vec d) S)) :=
    w.square_integrable.mono_measure hSsub
  have hwvS : MemLp (fun x => w.potential x - (v.potential x - c₀)) 2
      (volume.restrict (ball (0 : Vec d) S)) := hwS.sub (hball hvA S)
  have huwS : MemLp (fun x => u x - w.potential x) 2 (volume.restrict (ball (0 : Vec d) S)) :=
    (hball hu S).sub hwS
  have hvolS : volume.real (ball (0 : Vec d) S) = S ^ d * B1 := by
    have h := volume_real_ball_mul (d := d) hS 1
    rwa [mul_one] at h
  set Z : ℝ := scalarRms volume (ball 0 S) (fun x => w.potential x - (v.potential x - c₀))
    with hZ
  set G : ℝ := scalarRms volume (ball 0 T) (fun x => u x - v' x) with hG
  set F : ℝ := scalarRms volume (ball 0 S) (fun x => u x - v' x) with hF
  set a' : ℝ := scalarRms volume (ball 0 S) (fun x => u x - w.potential x) with ha'
  set J0 : ℝ := (K₀ * CIII * Cw) ^ 2 * (S / T) ^ (2 * m) * S ^ 2 with hJ0
  set e : ℝ := Real.exp (-(T / S) ^ 2 / (2 * c)) with he
  have hSd : 0 < S ^ d := pow_pos hS d
  have hZ0 : 0 ≤ Z := scalarRms_nonneg _ _
  have hG0 : 0 ≤ G := scalarRms_nonneg _ _
  have hF0 : 0 ≤ F := scalarRms_nonneg _ _
  have ha'0 : 0 ≤ a' := scalarRms_nonneg _ _
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  -- (1) (4.99) in real form
  have h1 : B1 * Z ^ 2 ≤ C * (1 + C20) * (B + J0 + K₁ * (1 + CI) ^ 2 * G ^ 2 *
      (S / T) ^ (2 * m) * e) := by
    rw [lintegral_ball_sq_eq_scalarRms hwvS, hvolS] at hL
    have hR0 : 0 ≤ C * (1 + C20) * S ^ d * (B + J0 + K₁ * (1 + CI) ^ 2 * G ^ 2 *
        (S / T) ^ (2 * m) * e) := by positivity
    have hL' := (ENNReal.ofReal_le_ofReal_iff hR0).1 hL
    refine le_of_mul_le_mul_left ?_ hSd
    calc S ^ d * (B1 * Z ^ 2) = S ^ d * B1 * Z ^ 2 := by ring
      _ ≤ C * (1 + C20) * S ^ d * (B + J0 + K₁ * (1 + CI) ^ 2 * G ^ 2 *
          (S / T) ^ (2 * m) * e) := hL'
      _ = S ^ d * (C * (1 + C20) * (B + J0 + K₁ * (1 + CI) ^ 2 * G ^ 2 *
          (S / T) ^ (2 * m) * e)) := by ring
  -- (2) `‖ũ − v'‖_{L̲²(B_T)} ≤ 3 C_P (T/S)^m ‖ũ − v'‖_{L̲²(B_S)}`
  have hpm : ∀ R : ℝ, MemLp p 2 (volume.restrict (ball (0 : Vec d) R)) := fun R =>
    memLp_ball_of_mem_harmonicPolys hp 0 R
  have hpT := hpb T hXT
  have hpS := hpb S hXS
  have hsT := hE.small T hXT
  have hsS := hE.small S hXS
  set PT : ℝ := scalarRms volume (ball 0 T) p with hPT
  set PS : ℝ := scalarRms volume (ball 0 S) p with hPS
  have hPT0 : 0 ≤ PT := scalarRms_nonneg _ _
  have hPS0 : 0 ≤ PS := scalarRms_nonneg _ _
  have hGle : G ≤ PT + CI * T ^ (-δ) * PT := by
    have e1 : (fun x => u x - v' x) = fun x => (u x - v' x - p x) + p x := by
      funext x
      ring
    have hfp : MemLp (fun x => u x - v' x - p x) 2 (volume.restrict (ball (0 : Vec d) T)) :=
      (hball hf T).sub (hpm T)
    have h := scalarRms_add_le hfp (hpm T)
    rw [← e1] at h
    linarith
  have hPSle : PS ≤ F + CI * S ^ (-δ) * PS := by
    have e1 : p = fun x => (u x - v' x) - (u x - v' x - p x) := by
      funext x
      ring
    have hfp : MemLp (fun x => u x - v' x - p x) 2 (volume.restrict (ball (0 : Vec d) S)) :=
      (hball hf S).sub (hpm S)
    have h := scalarRms_sub_le (hball hf S) hfp
    rw [← e1] at h
    linarith
  have hgrowth : PT ≤ CP * (T / S) ^ m * PS := by
    obtain ⟨⟨P, hPdeg, hPe⟩, -⟩ := hp
    have hpe : p = fun x => MvPolynomial.eval x P := funext hPe
    rw [hPT, hPS, hpe]
    exact hpoly P hPdeg S T hS hST
  have hPS2 : PS ≤ 2 * F := by
    have := mul_le_mul_of_nonneg_right hsS hPS0
    linarith
  have hG2 : G ≤ 3 * CP * (T / S) ^ m * F := by
    have h3 := mul_le_mul_of_nonneg_right hsT hPT0
    have hTS : 0 ≤ CP * (T / S) ^ m := by positivity
    have h4 := mul_le_mul_of_nonneg_left hPS2 hTS
    linarith
  -- (3) `‖ũ − v'‖_{L̲²(B_S)} ≤ ‖ũ − w‖_{L̲²(B_S)} + ‖w − v'‖_{L̲²(B_S)}`
  have hF2 : F ≤ a' + Z := by
    have e1 : (fun x => u x - v' x) =
        fun x => (u x - w.potential x) + (w.potential x - (v.potential x - c₀)) := by
      funext x
      simp only [hv']
      ring
    have h := scalarRms_add_le huwS hwvS
    rw [← e1] at h
    exact h
  -- (4) (4.100) at `t = S`: `|B₁| ‖ũ − w‖²_{L̲²(B_S)} ≤ J0`
  have ha'2 : B1 * a' ^ 2 ≤ J0 := by
    have h := hu100 S le_rfl hST
    have e1 : (fun x => ENNReal.ofReal ((w.potential x - u x) ^ 2)) =
        fun x => ENNReal.ofReal ((u x - w.potential x) ^ 2) := by
      funext x
      ring_nf
    rw [e1, lintegral_ball_sq_eq_scalarRms huwS, hvolS] at h
    have e2 : (S / T) ^ (m + 1) * T = (S / T) ^ m * S := by
      rw [pow_succ, mul_assoc, div_mul_cancel₀ S hT.ne']
    have hK : (K₀ * CIII * Cw * (S / T) ^ (m + 1) * T) ^ 2 = J0 := by
      calc (K₀ * CIII * Cw * (S / T) ^ (m + 1) * T) ^ 2
          = (K₀ * CIII * Cw * ((S / T) ^ (m + 1) * T)) ^ 2 := by ring
        _ = (K₀ * CIII * Cw * ((S / T) ^ m * S)) ^ 2 := by rw [e2]
        _ = J0 := by rw [hJ0, mul_comm 2 m, pow_mul]; ring
    rw [hK] at h
    have hJ0nn : 0 ≤ S ^ d * J0 := by positivity
    have h' := (ENNReal.ofReal_le_ofReal_iff hJ0nn).1 h
    refine le_of_mul_le_mul_left ?_ hSd
    calc S ^ d * (B1 * a' ^ 2) = S ^ d * B1 * a' ^ 2 := by ring
      _ ≤ S ^ d * J0 := h'
  -- (5) absorption
  have hJ0nn : 0 ≤ J0 := by positivity
  exact absorb_4_99 hS hT hB10 hC.le hC20 hK₁ hCI hB hJ0nn he0 hG0 hF0 hG2 hF2 ha'2 h1 hexp

/-- **Step 3 at `v = ℓ_{e_j} + φ_{e_j}`** (item C of the quantitative (4.88)): on the event of
Step 3 above `X ≤ S`, above the scale `R₀ ≤ S` of the corrector family, for the coordinate
minimizer `w_j` with `C₀ ≥ ‖e_j + ∇φ_{e_j}‖_{L̲²(B_T)}` ((4.87), `vectorRms_column_le`) and `T/S`
large (the smallness of `estimate_4_99_absorbed`):
`‖w_j − (v_j − c_j)‖²_{L̲²(B_S)} ≤ L (4 C₂ (C₁ S^{−μ} S)² + (K₀ C_III C₀)² (S/T)^{2m} S²)`,
`c_j = ⨍_{B_S} φ_{e_j}`, `L = (2C(1 + C₂₀) + 1)/|B₁|`. -/
theorem SublinearCorrectorFamily.step3_bound {Λ : ℝ} (hd : 2 ≤ d) {σ θ : ℝ} (hσ : 0 < σ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hdm : d ≤ 2 * m) :
    ∃ C₂ C c K₁ K₀ : ℝ, 0 < C₂ ∧ 0 < C ∧ 0 < c ∧ 0 ≤ K₁ ∧ 0 < K₀ ∧
    ∀ (a : CoefficientField d Λ) {D : Mat d} {μ C₁ R₀ : ℝ}
      (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ), 0 ≤ C₁ →
      ∀ (A : Mat d) (CI δ CIII C20 σ₀ X S T C₀ : ℝ) (j : Fin d) (w : LocalHarmonic a 0 T),
      Step3Event a m A CI δ CIII C20 σ₀ θ X → 0 ≤ CI → 0 < δ → 0 ≤ CIII → 0 ≤ C20 →
      σ ≤ σ₀ → 0 < S → X ≤ S → R₀ ≤ S → S ≤ T →
      C * (1 + C20) * K₁ * (1 + CI) ^ 2 * Real.exp (-(T / S) ^ 2 / (2 * c)) ≤
        volume.real (ball (0 : Vec d) 1) / 2 →
      IsCoordinateMinimizer S σ θ C₀ j w →
      vectorRms volume (ball 0 T) (fun x => unitVector j + F.gφ j x) ≤ C₀ →
      scalarRms volume (ball 0 S) (fun x => w.potential x -
          ((F.harmonicA1 hμ j).potential x - ⨍ y in ball 0 S, F.φ j y)) ^ 2 ≤
        (2 * C * (1 + C20) + 1) / volume.real (ball (0 : Vec d) 1) *
          (4 * C₂ * (C₁ * S ^ (-μ) * S) ^ 2 +
            (K₀ * CIII * C₀) ^ 2 * (S / T) ^ (2 * m) * S ^ 2) := by
  obtain ⟨C₂, hC₂, hobj⟩ := SublinearCorrectorFamily.objective_le (d := d) hσ hθ hθ1 hdm
  obtain ⟨C, c, K₁, K₀, hC, hc, hK₁, hK₀, h99⟩ := estimate_4_99_absorbed (Λ := Λ) hd hσ hθ hθ1 hm
  refine ⟨C₂, C, c, K₁, K₀, hC₂, hC, hc, hK₁, hK₀, fun a D μ C₁ R₀ F hμ hC₁ A CI δ CIII C20 σ₀
    X S T C₀ j w hE hCI hδ hCIII hC20 hσσ₀ hS hXS hRS hST hexp hw hadm => ?_⟩
  have hT : 0 < T := hS.trans_le hST
  set c₀ : ℝ := ⨍ y in ball 0 S, F.φ j y with hc₀
  set B' : ℝ := 2 * Real.sqrt C₂ * (C₁ * S ^ (-μ) * S) with hB'
  have hκ0 : 0 ≤ C₁ * S ^ (-μ) * S := by
    have := Real.rpow_nonneg hS.le (-μ)
    positivity
  have h1 := F.sqrt_objective_minimizer_le hμ hw hS hθ hT c₀ hadm
  have h2 := hobj F hμ.le hS hRS hST j
  have h3 : Real.sqrt (localizationObjective 0 T S σ θ
      (fun x => w.potential x - ((F.harmonicA1 hμ j).potential x - c₀))) ≤ B' := by
    refine h1.trans ?_
    have h4 : Real.sqrt (localizationObjective 0 T S σ θ (fun x => F.φ j x - c₀)) ≤
        Real.sqrt C₂ * (C₁ * S ^ (-μ) * S) := by
      rw [← Real.sqrt_sq hκ0, ← Real.sqrt_mul hC₂.le]
      exact Real.sqrt_le_sqrt h2
    rw [hB']
    linarith
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) T)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 T)
  have hint : IntegrableOn (fun x => w.potential x - ((F.harmonicA1 hμ j).potential x - c₀))
      (ball 0 T) :=
    (w.square_integrable.sub (((F.harmonicA1 hμ j).local_energy T hT).1.sub
      (memLp_const c₀))).integrable one_le_two
  have h94 := (localizationObjective_le_sq_of_sqrt_le hS hθ hint h3).2
  have hB2 : B' ^ 2 = 4 * C₂ * (C₁ * S ^ (-μ) * S) ^ 2 := by
    rw [hB', mul_pow, mul_pow, Real.sq_sqrt hC₂.le]
    ring
  rw [hB2] at h94
  exact h99 a A CI δ CIII C20 σ₀ X S T C₀ _ c₀ hE hCI hδ hCIII hC20 hσσ₀ hS hXS hST
    (by positivity) hexp w (F.harmonicA1 hμ j) hw.1 h94

/-- **Decay of an element of `A₁` to a constant on smaller balls**, from Theorem 3.8 (i)₁ above
`X` (an affine `p ∈ Ā₁` with `‖f − p‖_{L̲²(B_R)} ≤ C_I R^{−δ} ‖p‖_{L̲²(B_R)}`, `C_I R^{−δ} ≤ ½`):
there is a constant `c'` (the value `p(0)`) with, for every `ρ ≥ X`,
`‖f − c'‖_{L̲²(B_ρ)} ≤ (C_I ρ^{−δ} (1 + ρ/S) + ρ/S) · 2 C_h ‖f‖_{L̲²(B_S)}`, `C_h(d)` the constant
of (3.27) for degree `≤ 1` (the linear part of `p` scales like `ρ`, its constant part not at
all). -/
theorem decay_of_statementI_one :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ {A : Mat d} {CI δ X S : ℝ} {f p : Vec d → ℝ}, 0 < X → X ≤ S → 0 ≤ CI →
      (∀ R : ℝ, MemLp f 2 (volume.restrict (ball (0 : Vec d) R))) → p ∈ harmonicPolys A 1 →
      (∀ R : ℝ, X ≤ R → CI * R ^ (-δ) ≤ 1 / 2) →
      (∀ R : ℝ, X ≤ R → scalarRms volume (ball 0 R) (fun x => f x - p x) ≤
        CI * R ^ (-δ) * scalarRms volume (ball 0 R) p) →
      ∃ c' : ℝ, ∀ ρ : ℝ, X ≤ ρ → scalarRms volume (ball 0 ρ) (fun x => f x - c') ≤
        (CI * ρ ^ (-δ) * (1 + ρ / S) + ρ / S) * (2 * Ch * scalarRms volume (ball 0 S) f) := by
  obtain ⟨Ch, hCh, hcomp⟩ := scalarRms_homogeneousComponents_zero (d := d) 1
  refine ⟨Ch, hCh, fun {A CI δ X S f p} hX hXS hCI hf hp hsmall hI => ?_⟩
  have hS : 0 < S := hX.trans_le hXS
  have hpm : ∀ R : ℝ, MemLp p 2 (volume.restrict (ball (0 : Vec d) R)) := fun R =>
    memLp_ball_of_mem_harmonicPolys hp 0 R
  obtain ⟨⟨P, hdeg, hPe⟩, -⟩ := hp
  have hP : ∑ i ∈ Finset.range 2, MvPolynomial.homogeneousComponent i P = P := by
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    symm
    refine Finset.sum_subset (fun i hi => ?_) (fun i hi2 hi => ?_)
    · rw [Finset.mem_range] at hi ⊢
      omega
    · rw [Finset.mem_range] at hi hi2
      exact MvPolynomial.homogeneousComponent_eq_zero i P (by omega)
  set q0 : Vec d → ℝ := fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent 0 P)
    with hq0
  set q1 : Vec d → ℝ := fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent 1 P)
    with hq1
  have hsplit : ∀ x, p x = q0 x + q1 x := by
    intro x
    rw [hPe, hq0, hq1]
    conv_lhs => rw [← hP]
    simp [Finset.sum_range_succ]
  have hq0c : ∀ x, q0 x = P.coeff 0 := by
    intro x
    rw [hq0]
    simp [MvPolynomial.homogeneousComponent_zero]
  have hr0 : ∀ ρ : ℝ, 0 < ρ → scalarRms volume (ball 0 ρ) q0 =
      scalarRms volume (ball 0 S) q0 := fun ρ hρ => by
    rw [hq0, scalarRms_ball_homogeneousComponent 0 P hρ, scalarRms_ball_homogeneousComponent 0 P hS,
      pow_zero, pow_zero]
  have hr1 : ∀ ρ : ℝ, 0 < ρ → scalarRms volume (ball 0 ρ) q1 =
      ρ / S * scalarRms volume (ball 0 S) q1 := fun ρ hρ => by
    rw [hq1, scalarRms_ball_homogeneousComponent 1 P hρ, scalarRms_ball_homogeneousComponent 1 P hS,
      pow_one, pow_one]
    field_simp
  set s0 : ℝ := scalarRms volume (ball 0 S) q0 with hs0
  set s1 : ℝ := scalarRms volume (ball 0 S) q1 with hs1
  have hs00 : 0 ≤ s0 := scalarRms_nonneg _ _
  have hs10 : 0 ≤ s1 := scalarRms_nonneg _ _
  have hs : s0 + s1 ≤ Ch * scalarRms volume (ball 0 S) p := by
    have h := (hcomp P hdeg S hS).2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have hpe : p = fun x => MvPolynomial.eval x P := funext hPe
    rw [hpe]
    exact h
  have hpS : scalarRms volume (ball 0 S) p ≤ 2 * scalarRms volume (ball 0 S) f := by
    have e1 : p = fun x => f x - (f x - p x) := funext fun x => by ring
    have hfp : MemLp (fun x => f x - p x) 2 (volume.restrict (ball (0 : Vec d) S)) :=
      (hf S).sub (hpm S)
    have h := scalarRms_sub_le (hf S) hfp
    rw [← e1] at h
    have h2 := hI S hXS
    have h3 := mul_le_mul_of_nonneg_right (hsmall S hXS) (scalarRms_nonneg (ball (0 : Vec d) S) p)
    linarith
  refine ⟨P.coeff 0, fun ρ hρX => ?_⟩
  have hρ : 0 < ρ := hX.trans_le hρX
  have hq0m : MemLp q0 2 (volume.restrict (ball (0 : Vec d) ρ)) :=
    memLp_eval_ball (MvPolynomial.homogeneousComponent 0 P) ρ
  have hq1m : MemLp q1 2 (volume.restrict (ball (0 : Vec d) ρ)) :=
    memLp_eval_ball (MvPolynomial.homogeneousComponent 1 P) ρ
  have hfc : scalarRms volume (ball 0 ρ) (fun x => f x - P.coeff 0) ≤
      scalarRms volume (ball 0 ρ) (fun x => f x - p x) + ρ / S * s1 := by
    have e1 : (fun x => f x - P.coeff 0) = fun x => (f x - p x) + q1 x := by
      funext x
      rw [hsplit x, hq0c x]
      ring
    have hfp : MemLp (fun x => f x - p x) 2 (volume.restrict (ball (0 : Vec d) ρ)) :=
      (hf ρ).sub (hpm ρ)
    rw [e1, ← hr1 ρ hρ]
    exact scalarRms_add_le hfp hq1m
  have hpρ : scalarRms volume (ball 0 ρ) p ≤ s0 + ρ / S * s1 := by
    have e1 : p = fun x => q0 x + q1 x := funext hsplit
    rw [e1]
    refine (scalarRms_add_le hq0m hq1m).trans ?_
    rw [hr0 ρ hρ, hr1 ρ hρ]
  have hk0 : 0 ≤ CI * ρ ^ (-δ) := mul_nonneg hCI (Real.rpow_nonneg hρ.le _)
  have hρS : 0 ≤ ρ / S := div_nonneg hρ.le hS.le
  have hpρ0 : 0 ≤ scalarRms volume (ball 0 ρ) p := scalarRms_nonneg _ _
  have hfS0 : 0 ≤ scalarRms volume (ball (0 : Vec d) S) f := scalarRms_nonneg _ _
  have hpS0 : 0 ≤ scalarRms volume (ball (0 : Vec d) S) p := scalarRms_nonneg _ _
  have hA : 0 ≤ CI * ρ ^ (-δ) * (1 + ρ / S) + ρ / S := by positivity
  calc scalarRms volume (ball 0 ρ) (fun x => f x - P.coeff 0)
      ≤ CI * ρ ^ (-δ) * scalarRms volume (ball 0 ρ) p + ρ / S * s1 := by
        have := hI ρ hρX
        linarith
    _ ≤ CI * ρ ^ (-δ) * (s0 + ρ / S * s1) + ρ / S * s1 := by
        have := mul_le_mul_of_nonneg_left hpρ hk0
        linarith
    _ ≤ (CI * ρ ^ (-δ) * (1 + ρ / S) + ρ / S) * (s0 + s1) := by
        have h1 := mul_nonneg hk0 hs10
        have h2 := mul_nonneg (mul_nonneg hk0 hρS) hs00
        have h3 := mul_nonneg hρS hs00
        nlinarith
    _ ≤ (CI * ρ ^ (-δ) * (1 + ρ / S) + ρ / S) * (Ch * scalarRms volume (ball 0 S) p) :=
        mul_le_mul_of_nonneg_left hs hA
    _ ≤ (CI * ρ ^ (-δ) * (1 + ρ / S) + ρ / S) * (2 * Ch * scalarRms volume (ball 0 S) f) := by
        refine mul_le_mul_of_nonneg_left ?_ hA
        have := mul_le_mul_of_nonneg_left hpS hCh
        linarith

/-- `w ∈ A(B_T)` solves the equation in `B_T`. -/
theorem LocalHarmonic.isSolutionBall {Λ : ℝ} {a : CoefficientField d Λ} {T : ℝ}
    (w : LocalHarmonic a 0 T) : IsSolutionBall a T w.potential :=
  ⟨w.square_integrable, w.grad, w.memLp_grad, w.weak_gradient, w.harmonic⟩

/-- **Step 4, (4.101), with the approximation exposed**: as `estimate_4_101_det` (with
Theorem 3.8 (iii)₁ in the form of `Step3Event.statementIII` at `m = 1`), for `w ∈ A(B_T)` and
`v ∈ A₁`, there is `φ ∈ A₁` with
* `‖w − v − φ‖_{L̲²(B_ρ)} ≤ C₀ (ρ/S)² ‖w − v‖_{L̲²(B_S)}` for `ρ ∈ [X, S]` ((iii)₁ at `R = S`);
* `ρ⁻¹ ‖∇w − ∇u‖_{L̲²(B_ρ)} ≤ C S⁻² ‖w − v‖_{L̲²(B_S)}` for `ρ ∈ [r, S/2]`, `u = v + φ ∈ A₁`
  (`HarmonicA1.ofMem`), by the Caccioppoli inequality. -/
theorem estimate_4_101_exposed {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {C₀ X : ℝ}
    (hiii : ∀ R : ℝ, X ≤ R → ∀ u, IsSolutionBall a R u →
      ∃ φ ∈ solutionGrowthSpace a 1, ∀ ρ : ℝ, X ≤ ρ → ρ ≤ R →
        scalarRms volume (ball 0 ρ) (fun y => u y - φ y) ≤
          C₀ * (ρ / R) ^ (1 + 1) * scalarRms volume (ball 0 R) u)
    {r S T : ℝ} (hr : 0 < r) (hXr : X ≤ r) (hrS : 2 * r ≤ S) (hST : S ≤ T)
    (w : LocalHarmonic a 0 T) {v : Vec d → ℝ} (hv : v ∈ solutionGrowthSpace a 1) :
    ∃ (φ : Vec d → ℝ) (hφ : φ ∈ solutionGrowthSpace a 1),
      (∀ ρ : ℝ, X ≤ ρ → ρ ≤ S →
        scalarRms volume (ball 0 ρ) (fun y => (w.potential y - v y) - φ y) ≤
          C₀ * (ρ / S) ^ (1 + 1) * scalarRms volume (ball 0 S) (fun x => w.potential x - v x)) ∧
      ∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
        ρ⁻¹ * vectorRms volume (ball 0 ρ)
            (fun x => w.grad x - (HarmonicA1.ofMem (add_mem_solutionGrowthSpace hv hφ)).grad x) ≤
          constant4101 d Λ C₀ * (S ^ 2)⁻¹ *
            scalarRms volume (ball 0 S) (fun x => w.potential x - v x) := by
  have hS : 0 < S := by linarith
  have hT : 0 < T := hS.trans_le hST
  have hvT : IsSolutionBall a T v := isSolutionBall_of_mem_solutionGrowthSpace hv hT
  have hwv : IsSolutionBall a T (fun x => w.potential x - v x) := w.isSolutionBall.sub hvT
  obtain ⟨φ, hφ, hφest⟩ := hiii S (by linarith) _ (hwv.mono hST)
  refine ⟨φ, hφ, fun ρ hXρ hρS => hφest ρ hXρ hρS, ?_⟩
  set u := HarmonicA1.ofMem (add_mem_solutionGrowthSpace hv hφ) with hu
  have hsol : IsSolutionBall a T (fun x => (w.potential x - v x) - φ x) :=
    hwv.sub (isSolutionBall_of_mem_solutionGrowthSpace hφ hT)
  obtain ⟨hL2, g, hg, hgrad, hdiv⟩ := hsol
  -- `g = ∇w − ∇u` almost everywhere on `B_T`
  have hwg : HasWeakGradient (ball 0 T) (fun x => v x + φ x) (fun x => w.grad x - g x) := by
    have h := hasWeakGradient_sub w.weak_gradient hgrad
    have e : (fun x => w.potential x - ((w.potential x - v x) - φ x)) = fun x => v x + φ x := by
      funext x
      ring
    rwa [e] at h
  have hae : u.grad =ᵐ[volume.restrict (ball 0 T)] fun x => w.grad x - g x :=
    HarmonicA1.ofMem_grad_ae _ hT hwg
  have hcongr : ∀ ρ : ℝ, ρ ≤ T → vectorRms volume (ball 0 ρ) g =
      vectorRms volume (ball 0 ρ) (fun x => w.grad x - u.grad x) := by
    intro ρ hρT
    unfold vectorRms
    congr 1
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine integral_congr_ae ?_
    have h := ae_restrict_of_ae_restrict_of_subset (ball_zero_subset_ball_zero hρT) hae
    filter_upwards [h] with x hx
    rw [hx, sub_sub_cancel]
  intro ρ hrρ h2ρ
  have hρ : 0 < ρ := hr.trans_le hrρ
  have h2ρT : 2 * ρ ≤ T := h2ρ.trans hST
  rw [← hcongr ρ (by linarith)]
  have hsub := ball_zero_subset_ball_zero (d := d) h2ρT
  have hle : volume.restrict (ball (0 : Vec d) (2 * ρ)) ≤ volume.restrict (ball 0 T) :=
    Measure.restrict_mono hsub le_rfl
  have hcacc := caccioppoli_ball hΛ a (z := 0) hρ (by linarith : ρ < 2 * ρ)
    (hL2.mono_measure hle) (fun i => (hg i).mono_measure hle) (hgrad.mono hsub)
    (hdiv.mono' hsub) 0
  simp only [sub_zero, show 2 * ρ - ρ = ρ by ring] at hcacc
  have hiii2 := hφest (2 * ρ) (by linarith) h2ρ
  set Z := scalarRms volume (ball (0 : Vec d) S) (fun x => w.potential x - v x) with hZ
  set Q := scalarRms volume (ball (0 : Vec d) (2 * ρ))
    (fun y => (w.potential y - v y) - φ y) with hQ
  set A := vectorRms volume (ball (0 : Vec d) ρ) g with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hvρ : 0 < volume.real (ball (0 : Vec d) ρ) := volume_real_ball_pos 0 hρ
  have hv2 : volume.real (ball (0 : Vec d) (2 * ρ)) = 2 ^ d * volume.real (ball (0 : Vec d) ρ) :=
    volume_real_ball_mul two_pos ρ
  have hA2 : A ^ 2 ≤ 4 * Λ * (32 / ρ) ^ 2 * 2 ^ d * Q ^ 2 := by
    rw [hA, hQ, Lemma415Energy.vectorRms_sq_eq, Lemma415Energy.scalarRms_sq_eq, hv2]
    have h1 : (volume.real (ball (0 : Vec d) ρ))⁻¹ * ∫ x in ball 0 ρ, euclideanSq (g x) ≤
        (volume.real (ball (0 : Vec d) ρ))⁻¹ *
          (4 * Λ * (32 / ρ) ^ 2 * ∫ x in ball 0 (2 * ρ), (w.potential x - v x - φ x) ^ 2) :=
      mul_le_mul_of_nonneg_left hcacc (inv_nonneg.2 hvρ.le)
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hB0 : 0 ≤ 2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * Q := by positivity
  have hAB : A ≤ 2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * Q := by
    refine (pow_le_pow_iff_left₀ hA0 hB0 two_ne_zero).1 (hA2.trans (le_of_eq ?_))
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by positivity)]
    ring
  have hQZ : Q ≤ C₀ * (2 * ρ / S) ^ (1 + 1) * Z := hiii2
  calc ρ⁻¹ * A ≤ ρ⁻¹ * (2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * Q) :=
        mul_le_mul_of_nonneg_left hAB (inv_nonneg.2 hρ.le)
    _ ≤ ρ⁻¹ * (2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) *
          (C₀ * (2 * ρ / S) ^ (1 + 1) * Z)) := by gcongr
    _ = constant4101 d Λ C₀ * (S ^ 2)⁻¹ * Z := by
        unfold constant4101
        simp only [Nat.reduceAdd]
        field_simp
        ring

/-- **Step 5, (4.102), for one column in `GradL2`**: if `ρ⁻¹ ‖∇w − ∇u‖_{L̲²(B_ρ)} ≤ K` for
`ρ ∈ [r, S/2]` ((4.101)) and `‖∇w − ∇u‖_{L̲²(B_T)} ≤ M`, then
`‖√Φ_r ∇w − √Φ_r ∇u‖ ≤ (c_d |B₁| (G₁ (rK)² + G₂ e^{−S/(2r)} (T/r)^d M²))^{1/2}`,
`c_d = 2 (4π)^{−d/2}` (`estimate_4_102_det` and `norm_heatTuple_sub_le`). -/
theorem norm_heatTuple_sub_of_4101 :
    ∃ G₁ G₂ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧ ∀ {Λ : ℝ} {a : CoefficientField d Λ} {r S T K M : ℝ}
      (hr : 0 < r), 2 * r ≤ S → S ≤ T → 0 ≤ K → 0 ≤ M →
      ∀ (w : LocalHarmonic a 0 T) (u : HarmonicA1 a),
      (∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
        ρ⁻¹ * vectorRms volume (ball 0 ρ) (fun x => w.grad x - u.grad x) ≤ K) →
      vectorRms volume (ball 0 T) (fun x => w.grad x - u.grad x) ≤ M →
      ‖heatTuple hr.ne' w.toPair.2 - heatTuple hr.ne' (u.ballGrad 0 T)‖ ≤
        Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (volume.real (ball (0 : Vec d) 1) *
          (G₁ * (r * K) ^ 2 + G₂ * Real.exp (-(S / (2 * r))) * (T / r) ^ d * M ^ 2))) := by
  obtain ⟨G₁, G₂, hG1, hG2, h102⟩ := estimate_4_102_det (d := d)
  refine ⟨G₁, G₂, hG1, hG2, fun {Λ a r S T K M} hr h2rS hST hK hM w u h4101 hMb => ?_⟩
  have hS : 0 < S := by linarith
  have hT : 0 < T := hS.trans_le hST
  set f : Vec d → Vec d := fun x => w.grad x - u.grad x with hf
  have hfm : ∀ k, MemLp (fun x => f x k) 2 (volume.restrict (ball (0 : Vec d) T)) := fun k =>
    (w.memLp_grad k).sub (u.memLp_grad_ball (z := 0) (T := T) k)
  have hsqint : Integrable (fun x => euclideanSq (f x)) (volume.restrict (ball (0 : Vec d) T)) := by
    have h := integrable_finsetSum Finset.univ fun k _ => (hfm k).integrable_sq
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [euclideanSq, dot, sq]
  set F : Vec d → ℝ≥0∞ := (ball 0 T).indicator (fun x => ENNReal.ofReal (euclideanSq (f x)))
    with hF
  have hFm : AEMeasurable F volume :=
    (aemeasurable_indicator_iff (measurableSet_ball' 0 T)).2 hsqint.aemeasurable.ennreal_ofReal
  -- `∫⁻_{B_ρ} F = |B_ρ| ‖f‖²_{L̲²(B_ρ)}` for `ρ ≤ T`
  have hlin : ∀ ρ : ℝ, 0 < ρ → ρ ≤ T → ∫⁻ x in ball 0 ρ, F x ≤
      volume (ball (0 : Vec d) ρ) *
        ENNReal.ofReal (vectorRms volume (ball 0 ρ) f ^ 2) := by
    intro ρ hρ hρT
    have hsub := ball_zero_subset_ball_zero (d := d) hρT
    have hint : Integrable (fun x => euclideanSq (f x)) (volume.restrict (ball (0 : Vec d) ρ)) :=
      hsqint.mono_measure (Measure.restrict_mono hsub le_rfl)
    have e1 : ∫⁻ x in ball 0 ρ, F x = ∫⁻ x in ball 0 ρ, ENNReal.ofReal (euclideanSq (f x)) :=
      setLIntegral_congr_fun (measurableSet_ball' 0 ρ) fun x hx => by
        rw [hF, Set.indicator_of_mem (hsub hx)]
    have hvρ : 0 < volume.real (ball (0 : Vec d) ρ) := volume_real_ball_pos 0 hρ
    rw [e1, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => euclideanSq_nonneg _),
      ← ENNReal.ofReal_toReal (volume_ball_ne_top' (0 : Vec d) ρ), ← measureReal_def,
      ← ENNReal.ofReal_mul hvρ.le, Lemma415Energy.vectorRms_sq_eq]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  have hA : ∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
      ∫⁻ x in ball 0 ρ, F x ≤ volume (ball (0 : Vec d) ρ) * ENNReal.ofReal ((ρ * K) ^ 2) := by
    intro ρ hrρ h2ρ
    have hρ : 0 < ρ := hr.trans_le hrρ
    refine (hlin ρ hρ (by linarith)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le)
    have h := h4101 ρ hrρ h2ρ
    have hv0 : 0 ≤ vectorRms volume (ball 0 ρ) f := Real.sqrt_nonneg _
    have hle : vectorRms volume (ball 0 ρ) f ≤ ρ * K := by
      rw [inv_mul_le_iff₀ hρ] at h
      exact h
    exact pow_le_pow_left₀ hv0 hle 2
  have hB : ∫⁻ x in ball 0 T, F x ≤ volume (ball (0 : Vec d) T) * ENNReal.ofReal (M ^ 2) := by
    refine (hlin T hT le_rfl).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hMb 2
  have h := h102 hr h2rS hST hFm hA hB
  have hind : (ball (0 : Vec d) T).indicator F = F := by
    rw [hF, Set.indicator_indicator, Set.inter_self]
  rw [hind] at h
  set X : ℝ := G₁ * (r * K) ^ 2 + G₂ * Real.exp (-(S / (2 * r))) * (T / r) ^ d * M ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hB1 : 0 < volume.real (ball (0 : Vec d) 1) := volume_real_ball_pos 0 one_pos
  have hc0 : 0 ≤ 2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  refine norm_heatTuple_sub_le hr.ne' w u (by positivity) (h.trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_toReal (volume_ball_ne_top' (0 : Vec d) 1), ← measureReal_def,
    ← ENNReal.ofReal_mul hB1.le, ← ENNReal.ofReal_mul hc0]

/-- The triangle inequality for `‖·‖_{L̲²(U)}` on differences. -/
theorem vectorRms_sub_le_421 {U : Set (Vec d)} (h0 : volume U ≠ 0) (ht : volume U ≠ ⊤)
    {F G : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U))
    (hG : MemLp G 2 (volume.restrict U)) :
    vectorRms volume U (fun y => F y - G y) ≤ vectorRms volume U F + vectorRms volume U G := by
  have h := Lemma415Iteration.vectorRms_add_le h0 ht hF hG.neg
  have e1 : (fun y => F y + (-G) y) = fun y => F y - G y := funext fun y => by
    rw [Pi.neg_apply, ← sub_eq_add_neg]
  have e2 : vectorRms volume U (-G) = vectorRms volume U G := by
    unfold vectorRms
    congr 2
    funext y
    simp only [Pi.neg_apply, euclideanSq, dot, neg_mul_neg]
  rw [e1, e2] at h
  exact h

/-- **Caccioppoli for an element of `A₁` in rms form**:
`‖∇u‖_{L̲²(B_T)} ≤ 64 Λ^{1/2} 2^{d/2} T⁻¹ ‖u − k‖_{L̲²(B_{2T})}`. -/
theorem HarmonicA1.vectorRms_grad_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {a : CoefficientField d Λ}
    (u : HarmonicA1 a) {T : ℝ} (hT : 0 < T) (k : ℝ) :
    vectorRms volume (ball 0 T) u.grad ≤ 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) *
      (scalarRms volume (ball 0 (2 * T)) (fun x => u.potential x - k) / T) := by
  have h2T : 0 < 2 * T := by linarith
  have hcac := caccioppoli_ball hΛ a (z := 0) hT (by linarith : T < 2 * T)
    (u.local_energy (2 * T) h2T).1 (fun i => u.memLp_grad_ball (z := 0) (T := 2 * T) i)
    (hasWeakGradient_mono (Set.subset_univ _) u.weak_gradient)
    (u.harmonic.mono' (Set.subset_univ _)) k
  rw [show 2 * T - T = T by ring] at hcac
  set M : ℝ := scalarRms volume (ball 0 (2 * T)) (fun x => u.potential x - k) with hM
  have hM0 : 0 ≤ M := scalarRms_nonneg _ _
  have hint := integral_sq_le_of_scalarRms_le (volume_real_ball_pos 0 h2T) (le_refl M)
  have hvol : volume.real (ball (0 : Vec d) (2 * T)) = 2 ^ d * volume.real (ball (0 : Vec d) T) :=
    volume_real_ball_mul two_pos T
  have hvT : 0 < volume.real (ball (0 : Vec d) T) := volume_real_ball_pos 0 hT
  have hav : ⨍ x in ball 0 T, euclideanSq (u.grad x) ≤
      (64 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (M / T)) ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
    calc (volume.real (ball (0 : Vec d) T))⁻¹ * ∫ x in ball 0 T, euclideanSq (u.grad x)
        ≤ (volume.real (ball (0 : Vec d) T))⁻¹ *
          (4 * Λ * (32 / T) ^ 2 * (volume.real (ball (0 : Vec d) (2 * T)) * M ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcac.trans (mul_le_mul_of_nonneg_left hint (by positivity)))
            (inv_nonneg.2 hvT.le)
      _ = 4 * Λ * 32 ^ 2 * 2 ^ d * (M / T) ^ 2 := by
          rw [hvol]
          field_simp
      _ = (64 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (M / T)) ^ 2 := by
          rw [show (64 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (M / T)) ^ 2 =
              64 ^ 2 * Real.sqrt Λ ^ 2 * Real.sqrt (2 ^ d) ^ 2 * (M / T) ^ 2 by ring,
            Real.sq_sqrt (show (0 : ℝ) ≤ Λ by linarith),
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 ^ d by positivity)]
          ring
  unfold vectorRms
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (M / T))]
  exact Real.sqrt_le_sqrt hav

/-- **The frame bound of `A₁` columns sublinear at the scale `r`** (`heatGram_lower_bound` and
`frame_of_heatGram`): if `‖u_i − x_i − c_i‖_{L̲²(B_r)} ≤ εr` with `d ε² ≤ 4^{−d}/16` and `r ≤ T`,
then `(√m/d) ∑ |ξ_i| ≤ ‖∑ ξ_i √Φ_r ∇u_i‖`, `m = heatGramConstant d`. -/
theorem frame_of_sublinear_columns {Λ : ℝ} {a : CoefficientField d Λ} (hd : 0 < d) {r T ε : ℝ}
    (hr : 0 < r) (hrT : r ≤ T) (U : Fin d → HarmonicA1 a) (c : Fin d → ℝ)
    (hsub : ∀ i, scalarRms volume (ball 0 r) (fun x => (U i).potential x - (x - 0) i - c i) ≤
      ε * r)
    (hε : (d : ℝ) * ε ^ 2 ≤ (1 / 4 : ℝ) ^ d / 16) (ξ : Vec d) :
    Real.sqrt (heatGramConstant d) / d * ∑ i, |ξ i| ≤
      ‖∑ i, ξ i • heatTuple hr.ne' ((U i).ballGrad 0 T)‖ := by
  have hsub' : ∀ i, ∫ x in ball (0 : Vec d) r, ((U i).potential x - (x - 0) i - c i) ^ 2 ≤
      ε ^ 2 * r ^ 2 * volume.real (ball (0 : Vec d) r) := fun i => by
    have h := integral_sq_le_of_scalarRms_le (volume_real_ball_pos 0 hr) (hsub i)
    calc _ ≤ volume.real (ball (0 : Vec d) r) * (ε * r) ^ 2 := h
      _ = ε ^ 2 * r ^ 2 * volume.real (ball (0 : Vec d) r) := by ring
  have hgram := heatGram_lower_bound (z := 0) hr hrT (fun i => (U i).potential)
    (fun i => (U i).grad) (fun i => ((U i).local_energy r hr).1)
    (fun i k => (U i).memLp_grad_ball k)
    (fun i => hasWeakGradient_mono (Set.subset_univ _) (U i).weak_gradient) c hsub' hε
  exact frame_of_heatGram hr.ne' hd (fun i => (U i).grad) (fun i k => (U i).memLp_grad_ball k)
    (heatGramConstant_pos d).le hgram ξ

/-! ## `A₁` through the corrector family: slopes -/

/-- Two weak potentials on `ℝ^d` with almost everywhere equal gradients differ by an almost
everywhere constant. -/
theorem exists_ae_const_of_grad_ae_421 (hd : 0 < d) {f₁ f₂ : Vec d → ℝ} {g₁ g₂ : Vec d → Vec d}
    (h₁ : HasWeakGradient Set.univ f₁ g₁) (h₂ : HasWeakGradient Set.univ f₂ g₂)
    (hg : g₁ =ᵐ[volume] g₂) :
    ∃ c : ℝ, (fun x => f₁ x - f₂ x) =ᵐ[volume] fun _ => c := by
  have hweak := hasWeakGradient_sub h₁ h₂
  have hweak0 := hasWeakGradient_congr_ae isOpen_univ hweak (ae_eq_refl _)
    (f' := fun x => f₁ x - f₂ x) (G' := fun _ => (0 : Vec d))
    (by
      rw [Measure.restrict_univ]
      filter_upwards [hg] with x hx
      simp [hx])
  have hloc : LocallyIntegrable (fun x => f₁ x - f₂ x) volume :=
    locallyIntegrableOn_univ.mp (hweak ⟨0, hd⟩).1
  exact ae_eq_const_of_zero_weak_gradient hloc
    (fun l ψ hψ => by
      have h := (hweak0 l).2.2 ψ hψ
      simpa only [Measure.restrict_univ, Pi.zero_apply, zero_mul,
        integral_zero, neg_zero] using h)

/-- The rms of a coordinate on a ball is at most the radius. -/
theorem scalarRms_coordinate_le_421 {ρ : ℝ} (hρ : 0 < ρ) (i : Fin d) :
    scalarRms volume (ball (0 : Vec d) ρ) (fun x => (x - 0) i) ≤ ρ := by
  have hv := volume_real_ball_pos (0 : Vec d) hρ
  refine scalarRms_le_of_integral_sq_le hv hρ.le ?_
  have hcont : Continuous fun x : Vec d => ((x - 0) i) ^ 2 :=
    ((continuous_apply i).comp (continuous_id.sub continuous_const)).pow 2
  calc ∫ x in ball (0 : Vec d) ρ, ((x - 0) i) ^ 2 ≤ ∫ _x in ball (0 : Vec d) ρ, ρ ^ 2 := by
        refine setIntegral_mono_on (integrableOn_ball_of_continuous hcont hρ)
          (integrableOn_const (volume_ball_ne_top' 0 ρ)) (measurableSet_ball' 0 ρ) fun x hx => ?_
        have h1 := abs_coord_le_euclideanNorm (x - 0) i
        have h2 : euclideanNorm (x - 0) < ρ := hx
        have h3 : |(x - 0) i| ≤ ρ := h1.trans h2.le
        nlinarith [abs_nonneg ((x - 0) i), sq_abs ((x - 0) i)]
    _ = ρ ^ 2 * volume.real (ball (0 : Vec d) ρ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **A combination of the corrected coordinates on `B_ρ`**: if `f = k + ∑ b_i (x_i + φ_i)` a.e.,
then `‖f − (k + ∑ b_i ⨍_{B_ρ} φ_i)‖_{L̲²(B_ρ)} ≤ (∑ |b_i|)(ρ + C₁ ρ^{1−μ})` for `ρ ≥ R₀`. -/
theorem SublinearCorrectorFamily.scalarRms_combination_le {Λ : ℝ} {a : CoefficientField d Λ}
    {D : Mat d} {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ) {ρ : ℝ}
    (hρ : 0 < ρ) (hRρ : R₀ ≤ ρ) {f : Vec d → ℝ} (b : Vec d) (k : ℝ)
    (hf : ∀ᵐ x ∂volume, f x = k + ∑ i, b i * (F.harmonicA1 hμ i).potential x) :
    scalarRms volume (ball 0 ρ) (fun x => f x - (k + ∑ i, b i * ⨍ y in ball 0 ρ, F.φ i y)) ≤
      (∑ i, |b i|) * (ρ + C₁ * ρ ^ (1 - μ)) := by
  set A : Fin d → ℝ := fun i => ⨍ y in ball 0 ρ, F.φ i y with hA
  have hφm : ∀ i, MemLp (fun x => F.φ i x - A i) 2 (volume.restrict (ball (0 : Vec d) ρ)) :=
    fun i => (F.memLp i ρ hρ).1.sub (memLp_const _)
  have hxm : ∀ i : Fin d, MemLp (fun x : Vec d => (x - 0) i) 2
      (volume.restrict (ball (0 : Vec d) ρ)) := fun i => memLp_coordinate_sub 0 ρ i
  have heq : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) ρ)),
      f x - (k + ∑ i, b i * A i) =
        (∑ i, b i * (x - 0) i) + ∑ i, b i * (F.φ i x - A i) := by
    filter_upwards [ae_restrict_of_ae hf] with x hx
    rw [hx]
    simp only [SublinearCorrectorFamily.harmonicA1_potential, dot_unitVector_left, sub_zero,
      mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [scalarRms_congr_ae heq]
  have hs1 : MemLp (fun x => ∑ i, b i * (x - 0) i) 2 (volume.restrict (ball (0 : Vec d) ρ)) :=
    memLp_finsetSum _ fun i _ => (hxm i).const_mul (b i)
  have hs2 : MemLp (fun x => ∑ i, b i * (F.φ i x - A i)) 2
      (volume.restrict (ball (0 : Vec d) ρ)) :=
    memLp_finsetSum _ fun i _ => (hφm i).const_mul (b i)
  refine (scalarRms_add_le hs1 hs2).trans ?_
  have h1 : scalarRms volume (ball 0 ρ) (fun x => ∑ i, b i * (x - 0) i) ≤ (∑ i, |b i|) * ρ := by
    refine (scalarRms_finset_sum_le Finset.univ hxm b).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (scalarRms_coordinate_le_421 hρ i) (abs_nonneg _)
  have h2 : scalarRms volume (ball 0 ρ) (fun x => ∑ i, b i * (F.φ i x - A i)) ≤
      (∑ i, |b i|) * (C₁ * ρ ^ (1 - μ)) := by
    refine (scalarRms_finset_sum_le Finset.univ hφm b).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hs : 0 ≤ ∑ j, ∑ l, scalarRms volume (ball 0 ρ)
        (fun x => F.σ i x j l - ⨍ y in ball 0 ρ, F.σ i y j l) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => Real.sqrt_nonneg _
    have h := F.oscillation i ρ hRρ
    linarith
  rw [mul_add]
  linarith

/-- **The slope of a combination of the corrected coordinates** (the slope bound of route step 4
of qa-249h3): if `f = k + ∑ b_i (x_i + φ_i)` a.e. and `d 2^{d+1} C₁ S^{−μ} ≤ 1/2` at a scale
`S ≥ R₀`, then `(∑ |b_i|) S ≤ d 2^{d+2} ‖f‖_{L̲²(B_S)}`. -/
theorem SublinearCorrectorFamily.slope_le {Λ : ℝ} {a : CoefficientField d Λ} {D : Mat d}
    {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ) {S : ℝ} (hS : 0 < S)
    (hRS : R₀ ≤ S) (hsmall : (d : ℝ) * 2 ^ (d + 1) * (C₁ * S ^ (-μ)) ≤ 1 / 2) {f : Vec d → ℝ}
    (hfm : MemLp f 2 (volume.restrict (ball (0 : Vec d) S))) (b : Vec d) (k : ℝ)
    (hf : ∀ᵐ x ∂volume, f x = k + ∑ i, b i * (F.harmonicA1 hμ i).potential x) :
    (∑ i, |b i|) * S ≤ d * 2 ^ (d + 2) * scalarRms volume (ball 0 S) f := by
  set A : Fin d → ℝ := fun i => ⨍ y in ball 0 S, F.φ i y with hA
  set c : ℝ := -(k + ∑ i, b i * A i) with hc
  set B : ℝ := ∑ i, |b i| with hB
  set R : ℝ := scalarRms volume (ball 0 S) f with hR
  have hφm : ∀ i, MemLp (fun x => F.φ i x - A i) 2 (volume.restrict (ball (0 : Vec d) S)) :=
    fun i => (F.memLp i S hS).1.sub (memLp_const _)
  have heq : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) S)),
      dot b (x - 0) - c = f x - ∑ i, b i * (F.φ i x - A i) := by
    filter_upwards [ae_restrict_of_ae hf] with x hx
    rw [hx]
    simp only [SublinearCorrectorFamily.harmonicA1_potential, dot_unitVector_left]
    simp only [dot, sub_zero, hc, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hsum : MemLp (fun x => ∑ i, b i * (F.φ i x - A i)) 2
      (volume.restrict (ball (0 : Vec d) S)) :=
    memLp_finsetSum _ fun i _ => (hφm i).const_mul (b i)
  have hup : scalarRms volume (ball 0 S) (fun x => dot b (x - 0) - c) ≤
      R + B * (C₁ * S ^ (1 - μ)) := by
    rw [scalarRms_congr_ae heq]
    refine (scalarRms_sub_le hfm hsum).trans (add_le_add le_rfl ?_)
    refine (scalarRms_finset_sum_le Finset.univ hφm b).trans ?_
    rw [hB, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hs : 0 ≤ ∑ j, ∑ l, scalarRms volume (ball 0 S)
        (fun x => F.σ i x j l - ⨍ y in ball 0 S, F.σ i y j l) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => Real.sqrt_nonneg _
    have h := F.oscillation i S hRS
    linarith
  -- the oscillation of the linear part
  have hb0 : 0 ≤ euclideanNorm b := euclideanNorm_nonneg b
  have hlow : euclideanNorm b * S * (1 / 2) ^ d / 2 ≤
      scalarRms volume (ball 0 S) (fun x => dot b (x - 0) - c) := by
    have hI := integral_dot_sub_sq_ge (0 : Vec d) hS b c
    have hv := volume_real_ball_pos (0 : Vec d) hS
    have h2 := Lemma415Energy.scalarRms_sq_eq (ball (0 : Vec d) S) (fun x => dot b (x - 0) - c)
    have he : euclideanNorm b ^ 2 = euclideanSq b := by
      unfold euclideanNorm
      exact Real.sq_sqrt (euclideanSq_nonneg b)
    have h4 : (1 / 4 : ℝ) ^ d = ((1 / 2 : ℝ) ^ d) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hsq : (euclideanNorm b * S * (1 / 2) ^ d / 2) ^ 2 ≤
        scalarRms volume (ball 0 S) (fun x => dot b (x - 0) - c) ^ 2 := by
      rw [h2]
      calc (euclideanNorm b * S * (1 / 2) ^ d / 2) ^ 2
          = (volume.real (ball (0 : Vec d) S))⁻¹ * (euclideanSq b * S ^ 2 / 4 *
              ((1 / 4 : ℝ) ^ d * volume.real (ball (0 : Vec d) S))) := by
            rw [h4, ← he]
            field_simp
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hv.le)
    have hl0 : 0 ≤ euclideanNorm b * S * (1 / 2) ^ d / 2 := by
      have := mul_nonneg hb0 hS.le
      positivity
    exact (pow_le_pow_iff_left₀ hl0 (scalarRms_nonneg _ _) two_ne_zero).1 hsq
  have hB1 : B ≤ d * euclideanNorm b := sum_abs_le_mul_euclideanNorm b
  have hS1 : S ^ (1 - μ) = S * S ^ (-μ) := by
    rw [show 1 - μ = 1 + -μ by ring, Real.rpow_add hS, Real.rpow_one]
  rw [hS1] at hup
  have hd2 : (0 : ℝ) ≤ d * 2 ^ (d + 1) := by positivity
  have hBS : 0 ≤ B * S := mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) hS.le
  have k0 : B * S ≤ d * euclideanNorm b * S := mul_le_mul_of_nonneg_right hB1 hS.le
  have k1 := mul_le_mul_of_nonneg_left (hlow.trans hup) hd2
  have k2 := mul_le_mul_of_nonneg_left hsmall hBS
  have h22 : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  have e2 : (d : ℝ) * 2 ^ (d + 1) * (euclideanNorm b * S * (1 / 2) ^ d / 2) =
      d * euclideanNorm b * S := by
    linear_combination (↑d * euclideanNorm b * S) * h22
  have e1 : (d : ℝ) * 2 ^ (d + 1) * (R + B * (C₁ * (S * S ^ (-μ)))) =
      d * 2 ^ (d + 1) * R + B * S * (d * 2 ^ (d + 1) * (C₁ * S ^ (-μ))) := by ring
  have e3 : (d : ℝ) * 2 ^ (d + 2) = 2 * (d * 2 ^ (d + 1)) := by ring
  rw [e3]
  linarith

/-- **`A₁` through the corrector family**: on the event of the description of `A₁`
(`J1Structure`), every `u ∈ A₁` is `k + ∑ b_i (x_i + φ_i)` almost everywhere. The slopes of the
`x_i + φ_i` are independent by `slope_le`, so they span the slopes of `A₁`. -/
theorem SublinearCorrectorFamily.exists_ae_eq_slope {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {H : HomogenizationData P} {a : CoefficientField d Λ} (hJ : J1Structure H a) {D : Mat d}
    {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ) (hd : 0 < d)
    (u : HarmonicA1 a) :
    ∃ (b : Vec d) (k : ℝ), ∀ᵐ x ∂volume,
      u.potential x = k + ∑ i, b i * (F.harmonicA1 hμ i).potential x := by
  set v := F.harmonicA1 hμ with hv
  choose ξ hξ using fun i => hJ.liouville (v i)
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i,
      (v i).grad x = correctedAffineGrad H a (ξ i) x := ae_all_iff.2 hξ
  have hcomb : ∀ c : Vec d, ∀ᵐ x ∂(volume : Measure (Vec d)),
      ∑ i, c i • (v i).grad x = correctedAffineGrad H a (∑ i, c i • ξ i) x := fun c => by
    filter_upwards [hall] with x hx
    rw [correctedAffineGrad_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]
  have hwg : ∀ c : Vec d, HasWeakGradient Set.univ (fun x => ∑ i, c i * (v i).potential x)
      (fun x => ∑ i, c i • (v i).grad x) := fun c =>
    hasWeakGradient_finset_sum_const_mul Finset.univ c fun i _ => (v i).weak_gradient
  -- a scale for the slope bound
  obtain ⟨H₀, -, hH₀⟩ := exists_scale_rpow_le ((d : ℝ) * 2 ^ (d + 1) * C₁)
    (by norm_num : (0 : ℝ) < 1 / 2) hμ
  set S : ℝ := max H₀ (max R₀ 1) with hSdef
  have hS : 0 < S := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hRS : R₀ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hsmall : (d : ℝ) * 2 ^ (d + 1) * (C₁ * S ^ (-μ)) ≤ 1 / 2 := by
    have h := hH₀ S (le_max_left _ _)
    calc (d : ℝ) * 2 ^ (d + 1) * (C₁ * S ^ (-μ)) = (d * 2 ^ (d + 1) * C₁) * S ^ (-μ) := by ring
      _ ≤ 1 / 2 := h
  let L : Vec d →ₗ[ℝ] Vec d :=
    { toFun := fun c => ∑ i, c i • ξ i
      map_add' := fun c c' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun c hc => ?_
    have hc' : ∑ i, c i • ξ i = 0 := hc
    obtain ⟨k, hk⟩ := exists_ae_const_of_grad_ae_421 hd (hwg c) (zeroHarmonicA1' a).weak_gradient
      (by
        filter_upwards [hcomb c] with x hx
        rw [hx, hc', correctedAffineGrad_zero]
        rfl)
    have hf : ∀ᵐ x ∂volume, (fun _ : Vec d => (0 : ℝ)) x = -k + ∑ i, c i * (v i).potential x := by
      filter_upwards [hk] with x hx
      have hx' : ∑ i, c i * (v i).potential x - 0 = k := hx
      show (0 : ℝ) = -k + ∑ i, c i * (v i).potential x
      linarith
    have hsl := F.slope_le hμ hS hRS hsmall (memLp_const 0) c (-k) hf
    have h0 : scalarRms volume (ball 0 S) (fun _ : Vec d => (0 : ℝ)) = 0 := by
      unfold scalarRms
      simp
    rw [h0, mul_zero] at hsl
    have hs0 : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg (c i)
    have h2 : ∑ i, |c i| = 0 := le_antisymm (by nlinarith) hs0
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (c i))).1 h2 j
      (Finset.mem_univ j)
    simpa using this
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨η, hη⟩ := hJ.liouville u
  obtain ⟨b, hb⟩ := hsurj η
  have hb' : ∑ i, b i • ξ i = η := hb
  obtain ⟨k, hk⟩ := exists_ae_const_of_grad_ae_421 hd u.weak_gradient (hwg b) (by
    filter_upwards [hη, hcomb b] with x h1 h2
    show u.grad x = ∑ i, b i • (v i).grad x
    rw [h1, h2, hb'])
  refine ⟨b, k, ?_⟩
  filter_upwards [hk] with x hx
  have hx' : u.potential x - ∑ i, b i * (v i).potential x = k := hx
  linarith

/-- **Steps 4-5 at `v = ℓ_{e_j} + φ_{e_j}` for one column** (item D of the quantitative (4.88),
route step 4 of qa-249h3): on the event of Step 3 at `m = 1` above `X ≤ r` (Theorem 3.8 (iii)₁)
and of the description of `A₁`, above the scale `R₀ ≤ r` of the corrector family with
`d 2^{d+1} C₁ S^{−μ} ≤ 1/2`, for `w_j ∈ A(B_T)` with `‖∇w_j‖_{L̲²(B_T)} ≤ C₀` and (4.87) for
`v_j`, Step 4 at `v_j − c_j` (`c_j = ⨍_{B_S} φ_{e_j}`) gives `u'_j = v_j − c_j + φ'_j ∈ A₁`. With
`Z = ‖w_j − (v_j − c_j)‖_{L̲²(B_S)}`, `‖φ'_j‖_{L̲²(B_S)} ≤ (C_III + 1) Z`, so the slope of
`φ'_j = k + ∑ b_i (x_i + φ_i)` is `∑ |b_i| ≤ Q = d 2^{d+2} (C_III + 1) Z / S` (`slope_le`), and:
* sublinearity at the scale `r`: `‖u'_j − x_j − c''‖_{L̲²(B_r)} ≤ Q (r + C₁ r^{1−μ}) + C₁ r^{1−μ}`;
* (4.102) for the column: `‖√Φ_r ∇w_j − √Φ_r ∇u'_j‖ ≤ (c_d |B₁| (G₁ (rK)² + G₂ e^{−S/(2r)}
  (T/r)^d M²))^{1/2}` with `K = C S⁻² Z` and
  `M = 2C₀ + 64 Λ^{1/2} 2^{d/2} Q (2T + C₁ (2T)^{1−μ}) / T`. -/
theorem SublinearCorrectorFamily.column_bounds {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ G₁ G₂ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
    ∀ {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P) (a : CoefficientField d Λ),
      J1Structure H a → ∀ {D : Mat d} {μ C₁ R₀ : ℝ}
      (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ) (A : Mat d)
      (CI δ CIII C20 σ₀ θ X r S T C₀ : ℝ) (j : Fin d) (w : LocalHarmonic a 0 T) (hr : 0 < r),
      Step3Event a 1 A CI δ CIII C20 σ₀ θ X → 0 ≤ CIII → X ≤ r → R₀ ≤ r →
      2 * r ≤ S → S ≤ T → 0 ≤ C₀ → 0 ≤ C₁ →
      (d : ℝ) * 2 ^ (d + 1) * (C₁ * S ^ (-μ)) ≤ 1 / 2 →
      vectorRms volume (ball 0 T) w.grad ≤ C₀ →
      vectorRms volume (ball 0 T) (fun x => unitVector j + F.gφ j x) ≤ C₀ →
      ∃ (u : HarmonicA1 a) (c'' : ℝ),
        scalarRms volume (ball 0 r) (fun x => u.potential x - (x - 0) j - c'') ≤
          d * 2 ^ (d + 2) * ((CIII + 1) * scalarRms volume (ball 0 S) (fun x => w.potential x -
                ((F.harmonicA1 hμ j).potential x - ⨍ y in ball 0 S, F.φ j y))) / S *
              (r + C₁ * r ^ (1 - μ)) +
            C₁ * r ^ (1 - μ) ∧
        ‖heatTuple hr.ne' w.toPair.2 - heatTuple hr.ne' (u.ballGrad 0 T)‖ ≤
          Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (volume.real (ball (0 : Vec d) 1) *
            (G₁ * (r * (constant4101 d Λ CIII * (S ^ 2)⁻¹ * scalarRms volume (ball 0 S)
                (fun x => w.potential x -
                  ((F.harmonicA1 hμ j).potential x - ⨍ y in ball 0 S, F.φ j y)))) ^ 2 +
              G₂ * Real.exp (-(S / (2 * r))) * (T / r) ^ d *
                (2 * C₀ + 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) *
                  (d * 2 ^ (d + 2) * ((CIII + 1) * scalarRms volume (ball 0 S)
                    (fun x => w.potential x -
                ((F.harmonicA1 hμ j).potential x - ⨍ y in ball 0 S, F.φ j y))) / S *
                    (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T)) ^ 2))) := by
  obtain ⟨G₁, G₂, hG1, hG2, h45⟩ := norm_heatTuple_sub_of_4101 (d := d)
  refine ⟨G₁, G₂, hG1, hG2, fun H a hJ D μ C₁ R₀ F hμ A CI δ CIII C20 σ₀ θ X r S T C₀ j w hr
    hE hCIII hXr hRr h2rS hST hC₀ hC₁ hsmall hw hadm => ?_⟩
  have hS : 0 < S := by linarith
  have hT : 0 < T := hS.trans_le hST
  have hXS : X ≤ S := by linarith
  have hRS : R₀ ≤ S := by linarith
  set v := F.harmonicA1 hμ j with hv
  set c : ℝ := ⨍ y in ball 0 S, F.φ j y with hc
  have hv' : (fun x => v.potential x - c) ∈ solutionGrowthSpace a 1 :=
    sub_mem_solutionGrowthSpace v.potential_mem_solutionGrowthSpace
      (solutionGrowthSpace_mono (Nat.zero_le 1) (const_mem_solutionGrowthSpace a c))
  obtain ⟨φ', hφ', hi, hii⟩ := estimate_4_101_exposed hΛ a hE.statementIII hr hXr h2rS hST w hv'
  set u := HarmonicA1.ofMem (add_mem_solutionGrowthSpace hv' hφ') with hu
  set Z : ℝ := scalarRms volume (ball 0 S) (fun x => w.potential x - (v.potential x - c)) with hZ
  have hZ0 : 0 ≤ Z := scalarRms_nonneg _ _
  have hSsub : volume.restrict (ball (0 : Vec d) S) ≤ volume.restrict (ball 0 T) :=
    Measure.restrict_mono (ball_zero_subset_ball_zero hST) le_rfl
  have hwS : MemLp (fun x => w.potential x - (v.potential x - c)) 2
      (volume.restrict (ball (0 : Vec d) S)) :=
    (w.square_integrable.mono_measure hSsub).sub (memLp_ball_of_mem_solutionGrowthSpace hv' 0 S)
  have hφm : ∀ R : ℝ, MemLp φ' 2 (volume.restrict (ball (0 : Vec d) R)) := fun R =>
    memLp_ball_of_mem_solutionGrowthSpace hφ' 0 R
  have hφS : scalarRms volume (ball 0 S) φ' ≤ (CIII + 1) * Z := by
    have h1 := hi S hXS le_rfl
    rw [div_self hS.ne', one_pow, mul_one] at h1
    have hd' : MemLp (fun x => (w.potential x - (v.potential x - c)) - φ' x) 2
        (volume.restrict (ball (0 : Vec d) S)) := hwS.sub (hφm S)
    have e1 : φ' = fun x => (w.potential x - (v.potential x - c)) -
        ((w.potential x - (v.potential x - c)) - φ' x) := funext fun x => by ring
    have h2 := scalarRms_sub_le hwS hd'
    rw [← e1] at h2
    linarith
  -- the slope of `φ'` (route step 4)
  set ψ := HarmonicA1.ofMem hφ' with hψ
  have hψp : ψ.potential = φ' := rfl
  obtain ⟨b, k, hbk⟩ := F.exists_ae_eq_slope hJ hμ hd ψ
  rw [hψp] at hbk
  set Q : ℝ := d * 2 ^ (d + 2) * ((CIII + 1) * Z) / S with hQ
  have hslope := F.slope_le hμ hS hRS hsmall (hφm S) b k hbk
  have hBQ : ∑ i, |b i| ≤ Q := by
    rw [hQ, le_div_iff₀ hS]
    have := mul_le_mul_of_nonneg_left hφS (by positivity : (0 : ℝ) ≤ d * 2 ^ (d + 2))
    linarith
  have hdec' : ∀ ρ : ℝ, 0 < ρ → R₀ ≤ ρ → scalarRms volume (ball 0 ρ)
      (fun x => φ' x - (k + ∑ i, b i * ⨍ y in ball 0 ρ, F.φ i y)) ≤
        Q * (ρ + C₁ * ρ ^ (1 - μ)) := fun ρ hρ hRρ => by
    refine (F.scalarRms_combination_le hμ hρ hRρ b k hbk).trans ?_
    have h0 : 0 ≤ ρ + C₁ * ρ ^ (1 - μ) := by
      have := Real.rpow_nonneg hρ.le (1 - μ)
      positivity
    exact mul_le_mul_of_nonneg_right hBQ h0
  refine ⟨u, (k + ∑ i, b i * ⨍ y in ball 0 r, F.φ i y) + ((⨍ y in ball 0 r, F.φ j y) - c), ?_, ?_⟩
  · -- sublinearity at the scale `r`
    have e1 : (fun x => u.potential x - (x - 0) j - ((k + ∑ i, b i * ⨍ y in ball 0 r, F.φ i y) +
        ((⨍ y in ball 0 r, F.φ j y) - c))) =
        fun x => (φ' x - (k + ∑ i, b i * ⨍ y in ball 0 r, F.φ i y)) +
          (F.φ j x - ⨍ y in ball 0 r, F.φ j y) := by
      funext x
      simp only [hu, HarmonicA1.ofMem_potential, hv, SublinearCorrectorFamily.harmonicA1_potential,
        sub_zero, dot_unitVector_left]
      ring
    rw [e1]
    have hm1 : MemLp (fun x => φ' x - (k + ∑ i, b i * ⨍ y in ball 0 r, F.φ i y)) 2
        (volume.restrict (ball (0 : Vec d) r)) := (hφm r).sub (memLp_const _)
    have hm2 : MemLp (fun x => F.φ j x - ⨍ y in ball 0 r, F.φ j y) 2
        (volume.restrict (ball (0 : Vec d) r)) := (F.memLp j r hr).1.sub (memLp_const _)
    refine (scalarRms_add_le hm1 hm2).trans (add_le_add (hdec' r hr hRr) ?_)
    have hs : 0 ≤ ∑ i, ∑ k, scalarRms volume (ball 0 r)
        (fun x => F.σ j x i k - ⨍ y in ball 0 r, F.σ j y i k) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
    have h := F.oscillation j r hRr
    linarith
  · -- the column bound, (4.102)
    have hQ0 : 0 ≤ Q := by positivity
    have hD0 : 0 ≤ Q * (2 * T + C₁ * (2 * T) ^ (1 - μ)) := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * T) (1 - μ)
      positivity
    refine h45 hr h2rS hST (by unfold constant4101; positivity) (by positivity) w u
      (fun ρ hrρ h2ρ => hii ρ hrρ h2ρ) ?_
    -- the energy bound on `B_T`
    have hgrad : HasWeakGradient (ball 0 T) (fun x => (v.potential x - c) + φ' x)
        (fun x => v.grad x + ψ.grad x) :=
      hasWeakGradient_add
        (hasWeakGradient_sub_const _ (hasWeakGradient_mono (Set.subset_univ _) v.weak_gradient) c)
        (hasWeakGradient_mono (Set.subset_univ _) ψ.weak_gradient)
    have hae : u.grad =ᵐ[volume.restrict (ball 0 T)] fun x => v.grad x + ψ.grad x :=
      HarmonicA1.ofMem_grad_ae _ hT hgrad
    have hB0 : volume (ball (0 : Vec d) T) ≠ 0 := volume_ball_ne_zero' 0 hT
    have hBt : volume (ball (0 : Vec d) T) ≠ ⊤ := volume_ball_ne_top' 0 T
    have hwg : MemLp w.grad 2 (volume.restrict (ball (0 : Vec d) T)) :=
      MemLp.of_eval fun i => w.memLp_grad i
    have hcongr : vectorRms volume (ball 0 T) (fun x => w.grad x - u.grad x) =
        vectorRms volume (ball 0 T) (fun x => w.grad x - (v.grad x + ψ.grad x)) := by
      unfold vectorRms
      congr 1
      rw [setAverage_eq, setAverage_eq]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [hcongr]
    have hvψ : MemLp (fun x => v.grad x + ψ.grad x) 2 (volume.restrict (ball (0 : Vec d) T)) :=
      (Lemma415Energy.memLp_grad_ball' v 0 T).add (Lemma415Energy.memLp_grad_ball' ψ 0 T)
    have h1 := vectorRms_sub_le_421 hB0 hBt hwg hvψ
    have h2 := Lemma415Iteration.vectorRms_add_le hB0 hBt (Lemma415Energy.memLp_grad_ball' v 0 T)
      (Lemma415Energy.memLp_grad_ball' ψ 0 T)
    have h3 := ψ.vectorRms_grad_le hΛ hT (k + ∑ i, b i * ⨍ y in ball 0 (2 * T), F.φ i y)
    rw [hψp] at h3
    have h4 := hdec' (2 * T) (by linarith) (by linarith)
    have hvg : vectorRms volume (ball 0 T) v.grad ≤ C₀ := hadm
    have h5 : 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) *
        (scalarRms volume (ball 0 (2 * T))
          (fun x => φ' x - (k + ∑ i, b i * ⨍ y in ball 0 (2 * T), F.φ i y)) / T) ≤
        64 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (Q * (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hT.le) (by positivity)
    linarith

/-- **Step 6 with the frame of the corrected columns** (route step 5 of qa-249h3): if the columns
`G'_i = √Φ_r ∇u'_i` have the frame bound `μ₀`, `‖√Φ_r ∇w_i − G'_i‖ ≤ κ ≤ μ₀/4`, and the printed
columns `G_i = √Φ_r ∇u_i` satisfy (4.102) in the form `‖√Φ_r ∇w_i − G_i‖ ≤ ρ`, then the left
side of (4.91) is at most `8ρ/μ₀`: for `ρ ≤ μ₀/4` the frame of `G` is `≥ μ₀/2`
(`frame_of_perturb`), otherwise the cap `2 ≤ 8ρ/μ₀` applies. -/
theorem localizationDistance491_le_of_corrected_frame {Λ : ℝ}
    {P : Measure (CoefficientField d Λ)} {H : HomogenizationData P} {a : CoefficientField d Λ}
    (hJ : J1Structure H a) {r T S σ θ C₀ : ℝ} (hr : r ≠ 0) (W : LocalizedBasis a 0 T S σ θ C₀)
    (u u' : Fin d → HarmonicA1 a) {μ₀ κ ρ : ℝ} (hμ₀ : 0 < μ₀) (hκ : κ ≤ μ₀ / 4) (hρ0 : 0 ≤ ρ)
    (hlow : ∀ c : Vec d, μ₀ * ∑ i, |c i| ≤ ‖∑ i, c i • heatTuple hr ((u' i).ballGrad 0 T)‖)
    (hκi : ∀ i, ‖heatTuple hr (W.coordinate i).toPair.2 - heatTuple hr ((u' i).ballGrad 0 T)‖ ≤ κ)
    (hρi : ∀ i, ‖heatTuple hr (W.coordinate i).toPair.2 - heatTuple hr ((u i).ballGrad 0 T)‖ ≤ ρ) :
    localizationDistance491 W r ≤ ENNReal.ofReal (8 * ρ / μ₀) := by
  by_cases hρ : ρ ≤ μ₀ / 4
  · have hclose : ∀ i, ‖heatTuple hr ((u i).ballGrad 0 T) - heatTuple hr ((u' i).ballGrad 0 T)‖ ≤
        ρ + κ := fun i => by
      have h := norm_add_le
        (heatTuple hr ((u i).ballGrad 0 T) - heatTuple hr (W.coordinate i).toPair.2)
        (heatTuple hr (W.coordinate i).toPair.2 - heatTuple hr ((u' i).ballGrad 0 T))
      rw [sub_add_sub_cancel] at h
      have e := norm_sub_rev (heatTuple hr ((u i).ballGrad 0 T))
        (heatTuple hr (W.coordinate i).toPair.2)
      linarith [hρi i, hκi i]
    have hlowG : ∀ c : Vec d, μ₀ / 2 * ∑ i, |c i| ≤
        ‖∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)‖ := fun c => by
      have h := frame_of_perturb _ _ hlow hclose c
      have hs : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have : μ₀ / 2 * ∑ i, |c i| ≤ (μ₀ - (ρ + κ)) * ∑ i, |c i| :=
        mul_le_mul_of_nonneg_right (by linarith) hs
      linarith
    have hμ2 : 0 < μ₀ / 2 := by linarith
    obtain ⟨hspan, hmem⟩ := matchedColumns_of_frame hJ hr u hμ2 hlowG
    have h := localizationDistance491_le_of_matched' hr W
      (fun i => heatTuple hr ((u i).ballGrad 0 T)) hμ2 hρ0 hspan hmem hρi hlowG
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp
    ring
  · refine (localizationDistance491_le_two W r).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hμ₀]
    linarith

/-- **The left side of (4.91) on the good event, given (4.102) for the printed columns**
(route steps 4-5 of qa-249h3, deterministic): on the events of Step 3 at `m = 1` above `X ≤ r`
and of the description of `A₁`, above the scale `R₀ ≤ r` of the corrector family with
`d 2^{d+1} C₁ S^{−μ} ≤ 1/2` and (4.87) for the `v_j`, if
`Z_j = ‖w_j − (v_j − c_j)‖_{L̲²(B_S)} ≤ Z_b` for the coordinates `w_j` of `V_r^δ`, the
sublinearity bound of `column_bounds` at `Z_b` is `≤ ε₀ r` (`d ε₀² ≤ 4^{−d}/16`) and its column
bound at `Z_b` is `≤ μ₀/4` (`μ₀ = √m/d`, `m = heatGramConstant d`), and the printed columns
satisfy `‖√Φ_r ∇w_i − √Φ_r ∇u_i‖ ≤ ρ`, then the left side of (4.91) is at most `8ρ/μ₀`. -/
theorem localizationDistance491_le_on_event {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ G₁ G₂ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
    ∀ {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P) (a : CoefficientField d Λ),
      J1Structure H a → ∀ {D : Mat d} {μ C₁ R₀ : ℝ}
      (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ) (A : Mat d)
      (CI δ CIII C20 σ₀ θ X r S T C₀ Zb ε₀ ρ σ' θ' : ℝ) (hr : 0 < r)
      (W : LocalizedBasis a 0 T S σ' θ' C₀) (u : Fin d → HarmonicA1 a),
      Step3Event a 1 A CI δ CIII C20 σ₀ θ X → 0 ≤ CIII → X ≤ r → R₀ ≤ r →
      2 * r ≤ S → S ≤ T → 0 ≤ C₀ → 0 ≤ C₁ →
      (d : ℝ) * 2 ^ (d + 1) * (C₁ * S ^ (-μ)) ≤ 1 / 2 →
      (∀ j, vectorRms volume (ball 0 T) (fun x => unitVector j + F.gφ j x) ≤ C₀) →
      (∀ j, scalarRms volume (ball 0 S) (fun x => (W.coordinate j).potential x -
            ((F.harmonicA1 hμ j).potential x - ⨍ y in ball 0 S, F.φ j y)) ≤ Zb) →
      (d : ℝ) * ε₀ ^ 2 ≤ (1 / 4 : ℝ) ^ d / 16 →
      d * 2 ^ (d + 2) * ((CIII + 1) * Zb) / S * (r + C₁ * r ^ (1 - μ)) + C₁ * r ^ (1 - μ) ≤
        ε₀ * r →
      Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (volume.real (ball (0 : Vec d) 1) *
            (G₁ * (r * (constant4101 d Λ CIII * (S ^ 2)⁻¹ * Zb)) ^ 2 +
              G₂ * Real.exp (-(S / (2 * r))) * (T / r) ^ d *
                (2 * C₀ + 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) *
                  (d * 2 ^ (d + 2) * ((CIII + 1) * Zb) / S *
                    (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T)) ^ 2))) ≤
        Real.sqrt (heatGramConstant d) / d / 4 →
      0 ≤ ρ →
      (∀ i, ‖heatTuple hr.ne' (W.coordinate i).toPair.2 - heatTuple hr.ne' ((u i).ballGrad 0 T)‖ ≤
        ρ) →
      localizationDistance491 W r ≤
        ENNReal.ofReal (8 * ρ / (Real.sqrt (heatGramConstant d) / d)) := by
  obtain ⟨G₁, G₂, hG1, hG2, hcol⟩ := SublinearCorrectorFamily.column_bounds hΛ hd
  refine ⟨G₁, G₂, hG1, hG2, fun H a hJ D μ C₁ R₀ F hμ A CI δ CIII C20 σ₀ θ X r S T C₀ Zb ε₀ ρ σ' θ'
    hr W u hE hCIII hXr hRr h2rS hST hC₀ hC₁ hsmall hcolj hZ hε hsubb hκb hρ0 hρi => ?_⟩
  have hS : 0 < S := by linarith
  have hrT : r ≤ T := by linarith
  have hw : ∀ j, vectorRms volume (ball 0 T) (W.coordinate j).grad ≤ C₀ := fun j =>
    (W.selected j).1.1
  choose u' c'' hsub' hκ' using fun j => hcol H a hJ F hμ A CI δ CIII C20 σ₀ θ X r S T C₀ j
    (W.coordinate j) hr hE hCIII hXr hRr h2rS hST hC₀ hC₁ hsmall (hw j) (hcolj j)
  have hr1 : 0 ≤ r ^ (1 - μ) := Real.rpow_nonneg hr.le _
  have h2T1 : 0 ≤ (2 * T) ^ (1 - μ) := Real.rpow_nonneg (by linarith) _
  have hsub : ∀ j, scalarRms volume (ball 0 r)
      (fun x => (u' j).potential x - (x - 0) j - c'' j) ≤ ε₀ * r := fun j => by
    refine (hsub' j).trans (le_trans ?_ hsubb)
    have hZj := hZ j
    have hZ0 : 0 ≤ scalarRms volume (ball 0 S) (fun x => (W.coordinate j).potential x -
            ((F.harmonicA1 hμ j).potential x - ⨍ y in ball 0 S, F.φ j y)) := scalarRms_nonneg _ _
    gcongr
  have hframe := frame_of_sublinear_columns hd hr hrT u' c'' hsub hε
  have hκ : ∀ j, ‖heatTuple hr.ne' (W.coordinate j).toPair.2 -
      heatTuple hr.ne' ((u' j).ballGrad 0 T)‖ ≤ Real.sqrt (heatGramConstant d) / d / 4 :=
      fun j => by
    refine (hκ' j).trans (le_trans ?_ hκb)
    have hZj := hZ j
    have hZ0 : 0 ≤ scalarRms volume (ball 0 S) (fun x => (W.coordinate j).potential x -
            ((F.harmonicA1 hμ j).potential x - ⨍ y in ball 0 S, F.φ j y)) := scalarRms_nonneg _ _
    have hc : 0 ≤ constant4101 d Λ CIII := constant4101_nonneg hCIII
    have hT : 0 < T := by linarith
    have hM : 0 ≤ 2 * T + C₁ * (2 * T) ^ (1 - μ) := by positivity
    refine Real.sqrt_le_sqrt ?_
    gcongr
  have hμ₀ : 0 < Real.sqrt (heatGramConstant d) / d :=
    div_pos (Real.sqrt_pos.2 (heatGramConstant_pos d)) (Nat.cast_pos.2 hd)
  exact localizationDistance491_le_of_corrected_frame hJ hr.ne' W u u' hμ₀ (le_of_eq (by ring))
    hρ0 hframe hκ hρi

/-! ## The deterministic scale `r₀` -/

/-- `r / r^{1+δ−ε} → 0` for `ε < δ`. -/
theorem tendsto_div_intermediate_421 {δ ε : ℝ} (hεδ : ε < δ) :
    Tendsto (fun r : ℝ => r / r ^ (1 + δ - ε)) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.2 hεδ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  calc r ^ (-(δ - ε)) = r ^ ((1 : ℝ) - (1 + δ - ε)) := by congr 1; ring
    _ = r ^ (1 : ℝ) / r ^ (1 + δ - ε) := Real.rpow_sub hr _ _
    _ = r / r ^ (1 + δ - ε) := by rw [Real.rpow_one]

/-- **The smallness conditions of the frame bound hold above a deterministic scale** (condition 2
of the ruling qa-249h3: `r₀(γ, δ, s, α, d, Λ)`): with `S = r^{1+δ−ε}`, `T = r^{1+δ}`,
`0 < ε < δ`, `μ > 0`, `m ≥ 1` and `ζ(r) = (K (S^{−2μ} + r^{−2εm}))^{1/2}` (so that
`Z_b = S ζ`), eventually in `r`: `2r ≤ S`, `A₁ S^{−μ} ≤ 1/2`, the tail of Step 3
`A₂ e^{−(T/S)²/A₃} ≤ B`, the sublinearity bound `A₄ ζ (1 + C₁ r^{−μ}) + C₁ r^{−μ} ≤ ε₀` and the
column bound
`(A₅ (G₁ (A₆ (r/S) ζ)² + G₂ e^{−S/(2r)} (T/r)^d (A₇ + A₈ ζ (2 + 2C₁ (2T)^{−μ}))²))^{1/2} ≤ κ₀`. -/
theorem eventually_smallness_421 {δ ε μ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hμ : 0 < μ) {m : ℕ}
    (hm : 1 ≤ m) (K A₁ A₂ A₃ B A₄ C₁ A₅ G₁ A₆ G₂ A₇ A₈ ε₀ κ₀ : ℝ) (hA₃ : 0 < A₃) (hB : 0 < B)
    (hε₀ : 0 < ε₀) (hκ₀ : 0 < κ₀) :
    ∀ᶠ r : ℝ in atTop, 2 * r ≤ r ^ (1 + δ - ε) ∧ A₁ * (r ^ (1 + δ - ε)) ^ (-μ) ≤ 1 / 2 ∧
      A₂ * Real.exp (-(r ^ (1 + δ) / r ^ (1 + δ - ε)) ^ 2 / A₃) ≤ B ∧
      A₄ * Real.sqrt (K * (((r ^ (1 + δ - ε)) ^ (-μ)) ^ 2 + (r ^ (-ε)) ^ (2 * m))) *
          (1 + C₁ * r ^ (-μ)) + C₁ * r ^ (-μ) ≤ ε₀ ∧
      Real.sqrt (A₅ * (G₁ * (A₆ * (r / r ^ (1 + δ - ε)) *
          Real.sqrt (K * (((r ^ (1 + δ - ε)) ^ (-μ)) ^ 2 + (r ^ (-ε)) ^ (2 * m)))) ^ 2 +
        G₂ * (Real.exp (-(r ^ (1 + δ - ε) / (2 * r))) * (r ^ (1 + δ) / r) ^ d) *
          (A₇ + A₈ * Real.sqrt (K * (((r ^ (1 + δ - ε)) ^ (-μ)) ^ 2 + (r ^ (-ε)) ^ (2 * m))) *
            (2 + 2 * C₁ * (2 * r ^ (1 + δ)) ^ (-μ))) ^ 2)) ≤ κ₀ := by
  have hδ : 0 < δ := hε.trans hεδ
  have ha : 0 < 1 + δ - ε := by linarith
  have hb : 0 < 1 + δ := by linarith
  have hS : Tendsto (fun r : ℝ => r ^ (1 + δ - ε)) atTop atTop := tendsto_rpow_atTop ha
  have f1 : Tendsto (fun r : ℝ => (r ^ (1 + δ - ε)) ^ (-μ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hμ).comp hS
  have f2 : Tendsto (fun r : ℝ => r ^ (-ε)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hε
  have fμ : Tendsto (fun r : ℝ => r ^ (-μ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hμ
  have f2T : Tendsto (fun r : ℝ => (2 * r ^ (1 + δ)) ^ (-μ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hμ).comp ((tendsto_rpow_atTop hb).const_mul_atTop two_pos)
  have hζ :
      Tendsto (fun r : ℝ => Real.sqrt (K * (((r ^ (1 + δ - ε)) ^ (-μ)) ^ 2 +
        (r ^ (-ε)) ^ (2 * m)))) atTop (𝓝 0) := by
    have h := (((f1.pow 2).add (f2.pow (2 * m))).const_mul K).sqrt
    have e : Real.sqrt (K * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ (2 * m))) = 0 := by
      rw [zero_pow two_ne_zero, zero_pow (by omega), add_zero, mul_zero, Real.sqrt_zero]
    rwa [e] at h
  have fdiv := tendsto_div_intermediate_421 hεδ
  have ftail : Tendsto (fun r : ℝ => Real.exp (-(r ^ (1 + δ - ε) / (2 * r))) *
      (r ^ (1 + δ) / r) ^ d) atTop (𝓝 0) := by
    obtain ⟨C, -, h⟩ := tail_4_102 (d := d) (γ := 1) hεδ
    have hp : Tendsto (fun r : ℝ => C * r ^ (-2 * (1 : ℝ))) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul C
      rw [mul_zero] at h0
      refine h0.congr' (Eventually.of_forall fun r => ?_)
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have := Real.rpow_nonneg hr.le (1 + δ)
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      exact h r hr
  have hTS : Tendsto (fun r : ℝ => r ^ (1 + δ) / r ^ (1 + δ - ε)) atTop atTop := by
    refine (tendsto_rpow_atTop hε).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← Real.rpow_sub hr]
    congr 1
    ring
  -- the five conditions
  have c1 : ∀ᶠ r : ℝ in atTop, 2 * r ≤ r ^ (1 + δ - ε) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_rpow_atTop (sub_pos.2 hεδ)).eventually_ge_atTop 2] with r hr h2
    rw [show 1 + δ - ε = 1 + (δ - ε) by ring, Real.rpow_add hr, Real.rpow_one]
    nlinarith
  have c2 : ∀ᶠ r : ℝ in atTop, A₁ * (r ^ (1 + δ - ε)) ^ (-μ) ≤ 1 / 2 := by
    have h := f1.const_mul A₁
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun r hr => hr.le
  have c3 : ∀ᶠ r : ℝ in atTop, A₂ * Real.exp (-(r ^ (1 + δ) / r ^ (1 + δ - ε)) ^ 2 / A₃) ≤ B := by
    have h1 : Tendsto (fun r : ℝ => -(r ^ (1 + δ) / r ^ (1 + δ - ε)) ^ 2 / A₃) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).comp hTS)).atBot_div_const hA₃
    have h := (Real.tendsto_exp_atBot.comp h1).const_mul A₂
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds hB)).mono fun r hr => hr.le
  have c4 : ∀ᶠ r : ℝ in atTop,
      A₄ * Real.sqrt (K * (((r ^ (1 + δ - ε)) ^ (-μ)) ^ 2 + (r ^ (-ε)) ^ (2 * m))) *
      (1 + C₁ * r ^ (-μ)) + C₁ * r ^ (-μ) ≤ ε₀ := by
    have h := ((hζ.const_mul A₄).mul ((fμ.const_mul C₁).const_add 1)).add (fμ.const_mul C₁)
    have e : A₄ * 0 * (1 + C₁ * 0) + C₁ * 0 = (0 : ℝ) := by ring
    rw [e] at h
    exact (h.eventually (gt_mem_nhds hε₀)).mono fun r hr => hr.le
  have c5 : ∀ᶠ r : ℝ in atTop,
      Real.sqrt (A₅ * (G₁ * (A₆ * (r / r ^ (1 + δ - ε)) *
          Real.sqrt (K * (((r ^ (1 + δ - ε)) ^ (-μ)) ^ 2 + (r ^ (-ε)) ^ (2 * m)))) ^ 2 +
        G₂ * (Real.exp (-(r ^ (1 + δ - ε) / (2 * r))) * (r ^ (1 + δ) / r) ^ d) *
          (A₇ + A₈ * Real.sqrt (K * (((r ^ (1 + δ - ε)) ^ (-μ)) ^ 2 + (r ^ (-ε)) ^ (2 * m))) *
            (2 + 2 * C₁ * (2 * r ^ (1 + δ)) ^ (-μ))) ^ 2)) ≤ κ₀ := by
    have h := ((((((fdiv.const_mul A₆).mul hζ).pow 2).const_mul G₁).add ((ftail.const_mul G₂).mul
      ((((hζ.const_mul A₈).mul ((f2T.const_mul (2 * C₁)).const_add 2)).const_add A₇).pow 2))
        ).const_mul A₅).sqrt
    have e : Real.sqrt (A₅ * (G₁ * (A₆ * 0 * 0) ^ 2 +
        G₂ * 0 * (A₇ + A₈ * 0 * (2 + 2 * C₁ * 0)) ^ 2)) = 0 := by
      simp
    rw [e] at h
    exact (h.eventually (gt_mem_nhds hκ₀)).mono fun r hr => hr.le
  filter_upwards [c1, c2, c3, c4, c5] with r h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **The frame bound of Lemma 4.21 above a deterministic scale** (quantitative (4.88) with
Step 6): for all large `r`, with `S = r^{1+δ−ε}`, `T = r^{1+δ}`, on the events of Step 3 at `m`
above `X_m ≤ S` and at `1` above `X₁ ≤ r`, of the description of `A₁`, and of the corrector family
above `R₀ ≤ r`, with (4.87) for the `v_j`, the left side of (4.91) for a localized basis `W` is at
most `8ρ/(√m/d)` whenever the printed columns satisfy `‖√Φ_r ∇w_i − √Φ_r ∇u_i‖ ≤ ρ`. -/
theorem localizationDistance491_le_eventually {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {σ θ : ℝ}
    (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hdm : d ≤ 2 * m) {δ ε μ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hμ : 0 < μ)
    (C₁ C₀ CIm δm CIIIm C20m σ₀m CI1 δ1 CIII1 C201 σ₀1 θ1 : ℝ) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (hCIm : 0 ≤ CIm) (hδm : 0 < δm) (hCIIIm : 0 ≤ CIIIm) (hC20m : 0 ≤ C20m) (hσm : σ ≤ σ₀m)
    (hCIII1 : 0 ≤ CIII1) :
    ∀ᶠ r : ℝ in atTop, ∀ (hr : 0 < r) {P : Measure (CoefficientField d Λ)}
      (H : HomogenizationData P) (a : CoefficientField d Λ), J1Structure H a →
      ∀ {D : Mat d} {R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (Am A1 : Mat d)
      (Xm X1 ρ : ℝ) (W : LocalizedBasis a 0 (r ^ (1 + δ)) (r ^ (1 + δ - ε)) σ θ C₀)
      (u : Fin d → HarmonicA1 a),
      Step3Event a m Am CIm δm CIIIm C20m σ₀m θ Xm → Xm ≤ r ^ (1 + δ - ε) →
      Step3Event a 1 A1 CI1 δ1 CIII1 C201 σ₀1 θ1 X1 → X1 ≤ r → R₀ ≤ r →
      (∀ j, vectorRms volume (ball 0 (r ^ (1 + δ))) (fun x => unitVector j + F.gφ j x) ≤ C₀) →
      0 ≤ ρ →
      (∀ i, ‖heatTuple hr.ne' (W.coordinate i).toPair.2 - heatTuple hr.ne' ((u i).ballGrad 0 _)‖ ≤
        ρ) →
      localizationDistance491 W r ≤
        ENNReal.ofReal (8 * ρ / (Real.sqrt (heatGramConstant d) / d)) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C₂, C, c, K₁, K₀, hC₂, hC, hc, hK₁, hK₀, h3⟩ :=
    SublinearCorrectorFamily.step3_bound (Λ := Λ) hd hσ hθ hθ1 hm hdm
  obtain ⟨G₁, G₂, hG1, hG2, hev⟩ := localizationDistance491_le_on_event hΛ hd0
  set V1 : ℝ := volume.real (ball (0 : Vec d) 1) with hV1
  have hV1p : 0 < V1 := volume_real_ball_pos 0 one_pos
  set Kc : ℝ := (2 * C * (1 + C20m) + 1) / V1 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set K : ℝ := Kc * max (4 * C₂ * C₁ ^ 2) ((K₀ * CIIIm * C₀) ^ 2) with hK
  have hK0 : 0 ≤ K := mul_nonneg hKc0 (le_max_of_le_left (by positivity))
  set μ₀ : ℝ := Real.sqrt (heatGramConstant d) / d with hμ₀
  have hμ₀p : 0 < μ₀ := div_pos (Real.sqrt_pos.2 (heatGramConstant_pos d)) (Nat.cast_pos.2 hd0)
  set x4 : ℝ := (1 / 4 : ℝ) ^ d with hx4
  have hx40 : 0 < x4 := by positivity
  have hx41 : x4 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  set ε₀ : ℝ := x4 / (4 * d) with hε₀
  have hε₀p : 0 < ε₀ := by positivity
  have hε₀d : (d : ℝ) * ε₀ ^ 2 ≤ (1 / 4 : ℝ) ^ d / 16 := by
    rw [hε₀, ← hx4, show (d : ℝ) * (x4 / (4 * d)) ^ 2 = x4 * x4 / (16 * d) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have : x4 * x4 ≤ x4 * d := mul_le_mul_of_nonneg_left (hx41.trans hd1) hx40.le
    nlinarith
  set A₄ : ℝ := d * 2 ^ (d + 2) * (CIII1 + 1) with hA₄
  set A₅ : ℝ := 2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * V1 with hA₅
  set A₈ : ℝ := 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (d * 2 ^ (d + 2) * (CIII1 + 1)) with hA₈
  have hsm := eventually_smallness_421 (d := d) hε hεδ hμ hm K (d * 2 ^ (d + 1) * C₁)
    (C * (1 + C20m) * K₁ * (1 + CIm) ^ 2) (2 * c) (V1 / 2) A₄ C₁ A₅ G₁ (constant4101 d Λ CIII1) G₂
    (2 * C₀) A₈ ε₀ (μ₀ / 4) (by positivity) (by positivity) hε₀p (by positivity)
  filter_upwards [hsm, eventually_ge_atTop (1 : ℝ)] with r ⟨h1, h2, h3', h4, h5⟩ hr1 hr0
    P H a hJ D R₀ F Am A1 Xm X1 ρ W u hEm hXm hE1 hX1 hR₀ hcol hρ0 hρi
  set ζ : ℝ := Real.sqrt (K * (((r ^ (1 + δ - ε)) ^ (-μ)) ^ 2 + (r ^ (-ε)) ^ (2 * m))) with hζ
  have hSp : 0 < (r ^ (1 + δ - ε)) := Real.rpow_pos_of_pos hr0 _
  have hST : (r ^ (1 + δ - ε)) ≤ (r ^ (1 + δ)) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hTp : 0 < (r ^ (1 + δ)) := hSp.trans_le hST
  have hζ0 : 0 ≤ ζ := Real.sqrt_nonneg _
  have hrS : r ≤ (r ^ (1 + δ - ε)) := by linarith
  -- (4.99) at `Z_b = (r ^ (1 + δ - ε)) ζ`
  have hZ : ∀ j, scalarRms volume (ball 0 (r ^ (1 + δ - ε)))
      (fun x => (W.coordinate j).potential x -
        ((F.harmonicA1 hμ j).potential x - ⨍ y in ball 0 (r ^ (1 + δ - ε)), F.φ j y)) ≤
      (r ^ (1 + δ - ε)) * ζ := fun j => by
    have h := h3 a F hμ hC₁ Am CIm δm CIIIm C20m σ₀m Xm (r ^ (1 + δ - ε)) (r ^ (1 + δ)) C₀ j
      (W.coordinate j) hEm hCIm hδm
      hCIIIm hC20m hσm hSp hXm (hR₀.trans hrS) hST h3'
      (W.selected j).1 (hcol j)
    have hST' : (r ^ (1 + δ - ε)) / (r ^ (1 + δ)) = r ^ (-ε) := by
      rw [← Real.rpow_sub hr0]
      congr 1
      ring
    have hle : (2 * C * (1 + C20m) + 1) / V1 *
        (4 * C₂ * (C₁ * (r ^ (1 + δ - ε)) ^ (-μ) * (r ^ (1 + δ - ε))) ^ 2 +
          (K₀ * CIIIm * C₀) ^ 2 * ((r ^ (1 + δ - ε)) / (r ^ (1 + δ))) ^ (2 * m) *
            (r ^ (1 + δ - ε)) ^ 2) ≤
        ((r ^ (1 + δ - ε)) * ζ) ^ 2 := by
      rw [show ((r ^ (1 + δ - ε)) * ζ) ^ 2 = (r ^ (1 + δ - ε)) ^ 2 * ζ ^ 2 by ring, hζ,
        Real.sq_sqrt (mul_nonneg hK0 (add_nonneg (sq_nonneg _)
        (pow_nonneg (Real.rpow_nonneg hr0.le _) _))), hST']
      have hm1 := le_max_left (4 * C₂ * C₁ ^ 2) ((K₀ * CIIIm * C₀) ^ 2)
      have hm2 := le_max_right (4 * C₂ * C₁ ^ 2) ((K₀ * CIIIm * C₀) ^ 2)
      have hp1 : 0 ≤ ((r ^ (1 + δ - ε)) ^ (-μ)) ^ 2 := sq_nonneg _
      have hp2 : 0 ≤ (r ^ (-ε)) ^ (2 * m) := pow_nonneg (Real.rpow_nonneg hr0.le _) _
      have e : (2 * C * (1 + C20m) + 1) / V1 *
          (4 * C₂ * (C₁ * (r ^ (1 + δ - ε)) ^ (-μ) * (r ^ (1 + δ - ε))) ^ 2 +
            (K₀ * CIIIm * C₀) ^ 2 * (r ^ (-ε)) ^ (2 * m) * (r ^ (1 + δ - ε)) ^ 2) =
          (r ^ (1 + δ - ε)) ^ 2 * (Kc * (4 * C₂ * C₁ ^ 2 * ((r ^ (1 + δ - ε)) ^ (-μ)) ^ 2 +
            (K₀ * CIIIm * C₀) ^ 2 * (r ^ (-ε)) ^ (2 * m))) := by
        rw [hKc]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [hK, mul_assoc Kc (max (4 * C₂ * C₁ ^ 2) ((K₀ * CIIIm * C₀) ^ 2))]
      refine mul_le_mul_of_nonneg_left ?_ hKc0
      refine le_trans (le_of_eq (by ring)) (le_trans (add_le_add
        (mul_le_mul_of_nonneg_right hm1 hp1) (mul_le_mul_of_nonneg_right hm2 hp2))
        (le_of_eq (by ring)))
    have hZ0 : 0 ≤ scalarRms volume (ball (0 : Vec d) (r ^ (1 + δ - ε)))
      (fun x => (W.coordinate j).potential x -
        ((F.harmonicA1 hμ j).potential x - ⨍ y in ball 0 (r ^ (1 + δ - ε)), F.φ j y)) :=
      scalarRms_nonneg _ _
    exact (pow_le_pow_iff_left₀ hZ0 (by positivity) two_ne_zero).1 (h.trans hle)
  have hrμ : r ^ (1 - μ) = r * r ^ (-μ) := by
    rw [show 1 - μ = 1 + -μ by ring, Real.rpow_add hr0, Real.rpow_one]
  have h2Tμ : (2 * (r ^ (1 + δ))) ^ (1 - μ) = 2 * (r ^ (1 + δ)) * (2 * (r ^ (1 + δ))) ^ (-μ) := by
    rw [show 1 - μ = 1 + -μ by ring, Real.rpow_add (by positivity), Real.rpow_one]
  refine hev H a hJ F hμ A1 CI1 δ1 CIII1 C201 σ₀1 θ1 X1 r (r ^ (1 + δ - ε)) (r ^ (1 + δ)) C₀
    ((r ^ (1 + δ - ε)) * ζ) ε₀ ρ σ θ hr0 W u hE1 hCIII1
    hX1 hR₀ h1 hST hC₀ hC₁ (by linarith [h2]) hcol hZ hε₀d ?_ ?_ hρ0 hρi
  · -- sublinearity
    have e : (d : ℝ) * 2 ^ (d + 2) * ((CIII1 + 1) * ((r ^ (1 + δ - ε)) * ζ)) / (r ^ (1 + δ - ε)) *
          (r + C₁ * r ^ (1 - μ)) +
        C₁ * r ^ (1 - μ) = r * (A₄ * ζ * (1 + C₁ * r ^ (-μ)) + C₁ * r ^ (-μ)) := by
      rw [hrμ, hA₄]
      field_simp
    rw [e, mul_comm ε₀]
    exact mul_le_mul_of_nonneg_left h4 hr0.le
  · -- the column bound
    refine le_trans (le_of_eq ?_) h5
    congr 1
    rw [h2Tμ, hA₅, hA₈]
    field_simp

/-- **(4.101)-(4.102) for one printed column** (Steps 4-5, with the energy bound of `u_j` from
the slope of the Step-4 correction): for any `v ∈ A₁` with `‖∇v‖_{L̲²(B_T)} ≤ C₀'` and constant
`c`, on the event of Step 3 at `m = 1` above `X ≤ r` and of the description of `A₁`, above the
scale `R₀ ≤ r` of the corrector family with `d 2^{d+1} C₁ S^{−μ} ≤ 1/2`, and for `w ∈ A(B_T)` with
`‖∇w‖_{L̲²(B_T)} ≤ C₀`, Step 4 at `v − c` gives `u ∈ A₁` with, for
`Z = ‖w − (v − c)‖_{L̲²(B_S)}` and `Q = d 2^{d+2} (C_III + 1) Z / S`,
`‖√Φ_r ∇w − √Φ_r ∇u‖ ≤ (c_d |B₁| (G₁ (rK)² + G₂ e^{−S/(2r)} (T/r)^d M²))^{1/2}`, `K = C S⁻² Z`,
`M = C₀ + C₀' + 64 Λ^{1/2} 2^{d/2} Q (2T + C₁ (2T)^{1−μ}) / T`.

Filled gap: the print's `‖∇u_j‖_{L̲²(B_T)} ⩽ C` (Step 5, AKM 10424-10428) is bounded through the
slope of the Step-4 correction (`exists_ae_eq_slope`, `slope_le`); the bound is random through `Z`
and enters `ρ`. -/
theorem HarmonicA1.column_bound {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ G₁ G₂ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
    ∀ {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P) (a : CoefficientField d Λ),
      J1Structure H a → ∀ {D : Mat d} {μ C₁ R₀ : ℝ},
      SublinearCorrectorFamily a D μ C₁ R₀ → 0 < μ → ∀ (A : Mat d)
      (CI δ CIII C20 σ₀ θ X r S T C₀ C₀' c : ℝ) (v : HarmonicA1 a) (w : LocalHarmonic a 0 T)
      (hr : 0 < r),
      Step3Event a 1 A CI δ CIII C20 σ₀ θ X → 0 ≤ CIII → X ≤ r → R₀ ≤ r →
      2 * r ≤ S → S ≤ T → 0 ≤ C₀ → 0 ≤ C₀' → 0 ≤ C₁ →
      (d : ℝ) * 2 ^ (d + 1) * (C₁ * S ^ (-μ)) ≤ 1 / 2 →
      vectorRms volume (ball 0 T) w.grad ≤ C₀ →
      vectorRms volume (ball 0 T) v.grad ≤ C₀' →
      ∃ u : HarmonicA1 a,
        ‖heatTuple hr.ne' w.toPair.2 - heatTuple hr.ne' (u.ballGrad 0 T)‖ ≤
          Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (volume.real (ball (0 : Vec d) 1) *
            (G₁ * (r * (constant4101 d Λ CIII * (S ^ 2)⁻¹ *
                scalarRms volume (ball 0 S) (fun x => w.potential x - (v.potential x - c)))) ^ 2 +
              G₂ * Real.exp (-(S / (2 * r))) * (T / r) ^ d *
                (C₀ + C₀' + 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) *
                  (d * 2 ^ (d + 2) * ((CIII + 1) *
                    scalarRms volume (ball 0 S) (fun x => w.potential x - (v.potential x - c))) /
                      S *
                    (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T)) ^ 2))) := by
  obtain ⟨G₁, G₂, hG1, hG2, h45⟩ := norm_heatTuple_sub_of_4101 (d := d)
  refine ⟨G₁, G₂, hG1, hG2, fun H a hJ D μ C₁ R₀ F hμ A CI δ CIII C20 σ₀ θ X r S T C₀ C₀' c v w
    hr hE hCIII hXr hRr h2rS hST hC₀ hC₀' hC₁ hsmall hw hvT => ?_⟩
  have hS : 0 < S := by linarith
  have hT : 0 < T := hS.trans_le hST
  have hXS : X ≤ S := by linarith
  have hRS : R₀ ≤ S := by linarith
  have hv' : (fun x => v.potential x - c) ∈ solutionGrowthSpace a 1 :=
    sub_mem_solutionGrowthSpace v.potential_mem_solutionGrowthSpace
      (solutionGrowthSpace_mono (Nat.zero_le 1) (const_mem_solutionGrowthSpace a c))
  obtain ⟨φ', hφ', hi, hii⟩ := estimate_4_101_exposed hΛ a hE.statementIII hr hXr h2rS hST w hv'
  set u := HarmonicA1.ofMem (add_mem_solutionGrowthSpace hv' hφ') with hu
  set Z : ℝ := scalarRms volume (ball 0 S) (fun x => w.potential x - (v.potential x - c)) with hZ
  have hZ0 : 0 ≤ Z := scalarRms_nonneg _ _
  have hSsub : volume.restrict (ball (0 : Vec d) S) ≤ volume.restrict (ball 0 T) :=
    Measure.restrict_mono (ball_zero_subset_ball_zero hST) le_rfl
  have hwS : MemLp (fun x => w.potential x - (v.potential x - c)) 2
      (volume.restrict (ball (0 : Vec d) S)) :=
    (w.square_integrable.mono_measure hSsub).sub (memLp_ball_of_mem_solutionGrowthSpace hv' 0 S)
  have hφm : ∀ R : ℝ, MemLp φ' 2 (volume.restrict (ball (0 : Vec d) R)) := fun R =>
    memLp_ball_of_mem_solutionGrowthSpace hφ' 0 R
  have hφS : scalarRms volume (ball 0 S) φ' ≤ (CIII + 1) * Z := by
    have h1 := hi S hXS le_rfl
    rw [div_self hS.ne', one_pow, mul_one] at h1
    have hd' : MemLp (fun x => (w.potential x - (v.potential x - c)) - φ' x) 2
        (volume.restrict (ball (0 : Vec d) S)) := hwS.sub (hφm S)
    have e1 : φ' = fun x => (w.potential x - (v.potential x - c)) -
        ((w.potential x - (v.potential x - c)) - φ' x) := funext fun x => by ring
    have h2 := scalarRms_sub_le hwS hd'
    rw [← e1] at h2
    linarith
  set ψ := HarmonicA1.ofMem hφ' with hψ
  have hψp : ψ.potential = φ' := rfl
  obtain ⟨b, k, hbk⟩ := F.exists_ae_eq_slope hJ hμ hd ψ
  rw [hψp] at hbk
  set Q : ℝ := d * 2 ^ (d + 2) * ((CIII + 1) * Z) / S with hQ
  have hslope := F.slope_le hμ hS hRS hsmall (hφm S) b k hbk
  have hBQ : ∑ i, |b i| ≤ Q := by
    rw [hQ, le_div_iff₀ hS]
    have := mul_le_mul_of_nonneg_left hφS (by positivity : (0 : ℝ) ≤ d * 2 ^ (d + 2))
    linarith
  have hQ0 : 0 ≤ Q := by positivity
  have h2T1 : 0 ≤ (2 * T) ^ (1 - μ) := Real.rpow_nonneg (by linarith) _
  have hD0 : 0 ≤ Q * (2 * T + C₁ * (2 * T) ^ (1 - μ)) := by positivity
  refine ⟨u, h45 hr h2rS hST (by unfold constant4101; positivity) (by positivity) w u
    (fun ρ hrρ h2ρ => hii ρ hrρ h2ρ) ?_⟩
  have hgrad : HasWeakGradient (ball 0 T) (fun x => (v.potential x - c) + φ' x)
      (fun x => v.grad x + ψ.grad x) :=
    hasWeakGradient_add
      (hasWeakGradient_sub_const _ (hasWeakGradient_mono (Set.subset_univ _) v.weak_gradient) c)
      (hasWeakGradient_mono (Set.subset_univ _) ψ.weak_gradient)
  have hae : u.grad =ᵐ[volume.restrict (ball 0 T)] fun x => v.grad x + ψ.grad x :=
    HarmonicA1.ofMem_grad_ae _ hT hgrad
  have hB0 : volume (ball (0 : Vec d) T) ≠ 0 := volume_ball_ne_zero' 0 hT
  have hBt : volume (ball (0 : Vec d) T) ≠ ⊤ := volume_ball_ne_top' 0 T
  have hwg : MemLp w.grad 2 (volume.restrict (ball (0 : Vec d) T)) :=
    MemLp.of_eval fun i => w.memLp_grad i
  have hcongr : vectorRms volume (ball 0 T) (fun x => w.grad x - u.grad x) =
      vectorRms volume (ball 0 T) (fun x => w.grad x - (v.grad x + ψ.grad x)) := by
    unfold vectorRms
    congr 1
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  rw [hcongr]
  have hvψ : MemLp (fun x => v.grad x + ψ.grad x) 2 (volume.restrict (ball (0 : Vec d) T)) :=
    (Lemma415Energy.memLp_grad_ball' v 0 T).add (Lemma415Energy.memLp_grad_ball' ψ 0 T)
  have h1 := vectorRms_sub_le_421 hB0 hBt hwg hvψ
  have h2 := Lemma415Iteration.vectorRms_add_le hB0 hBt (Lemma415Energy.memLp_grad_ball' v 0 T)
    (Lemma415Energy.memLp_grad_ball' ψ 0 T)
  have h3 := ψ.vectorRms_grad_le hΛ hT (k + ∑ i, b i * ⨍ y in ball 0 (2 * T), F.φ i y)
  rw [hψp] at h3
  have h4 : scalarRms volume (ball 0 (2 * T))
      (fun x => φ' x - (k + ∑ i, b i * ⨍ y in ball 0 (2 * T), F.φ i y)) ≤
        Q * (2 * T + C₁ * (2 * T) ^ (1 - μ)) := by
    refine (F.scalarRms_combination_le hμ (by linarith) (by linarith) b k hbk).trans ?_
    exact mul_le_mul_of_nonneg_right hBQ (by positivity)
  have h5 : 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) *
      (scalarRms volume (ball 0 (2 * T))
        (fun x => φ' x - (k + ∑ i, b i * ⨍ y in ball 0 (2 * T), F.φ i y)) / T) ≤
      64 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (Q * (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hT.le) (by positivity)
  linarith

/-! ## The normalization (4.96) -/

/-- The Gaussian pairing of `u − x_j` is integrable for `u ∈ A₁`. -/
theorem HarmonicA1.integrable_heatKernel_mul_sub_coordinate {Λ : ℝ} {a : CoefficientField d Λ}
    (u : HarmonicA1 a) (j : Fin d) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    Integrable
      (fun y => euclideanHeatKernel t (y - x) * (u.potential y - dot (unitVector j) y)) := by
  -- the potential
  obtain ⟨R₀, hR₀, hball⟩ := u.exists_integral_ball_sq_potential_le
  have hu := integrable_heatKernel_mul_abs_of_sq ht u.aestronglyMeasurable_potential
    (integrable_heatKernel_mul_sq_of_growth 4 u.aestronglyMeasurable_potential
      measureReal_nonneg hR₀ hball ht x)
  -- the coordinate
  have hcm : Continuous fun y : Vec d => dot (unitVector j) y := by
    unfold dot
    fun_prop
  have hcball : ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun y : Vec d => dot (unitVector j) y ^ 2)
      (ball 0 R) ∧ ∫ y in ball 0 R, dot (unitVector j) y ^ 2 ≤
        volume.real (ball (0 : Vec d) 1) * R ^ (d + 2) := fun R hR => by
    have hR0 : 0 < R := by linarith
    refine ⟨integrableOn_ball_of_continuous (hcm.pow 2) hR0, ?_⟩
    have h := scalarRms_coordinate_le_421 hR0 j
    have hI := integral_sq_le_of_scalarRms_le (volume_real_ball_pos (0 : Vec d) hR0) h
    have e1 : (fun y : Vec d => dot (unitVector j) y ^ 2) = fun y => ((y - 0) j) ^ 2 := by
      funext y
      rw [dot_unitVector_left, sub_zero]
    rw [e1]
    refine hI.trans (le_of_eq ?_)
    rw [show R = R * 1 by ring, volume_real_ball_mul hR0, mul_one]
    ring
  have hx := integrable_heatKernel_mul_abs_of_sq ht hcm.aestronglyMeasurable
    (integrable_heatKernel_mul_sq_of_growth 2 hcm.aestronglyMeasurable measureReal_nonneg
      one_pos hcball ht x)
  have hsym : ∀ y, euclideanHeatKernel t (x - y) = euclideanHeatKernel (d := d) t (y - x) :=
    fun y => by rw [show x - y = -(y - x) by abel, euclideanHeatKernel_neg]
  refine (hu.add hx).mono' (((continuous_euclideanHeatKernel t).comp
    (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
    (u.aestronglyMeasurable_potential.sub hcm.aestronglyMeasurable))
    (Eventually.of_forall fun y => ?_)
  have hK0 := euclideanHeatKernel_nonneg (d := d) ht.le (y - x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
  show _ ≤ euclideanHeatKernel t (x - y) * |u.potential y| +
    euclideanHeatKernel t (x - y) * |dot (unitVector j) y|
  rw [hsym, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) hK0

/-- **The normalization constant of (4.96) exists**: for `u ∈ A₁`, `t > 0`, `R > 0` there is `c`
with `⨍_{B_R} Φ_t ∗ (u − x_j + c) = 0`. -/
theorem HarmonicA1.exists_normalization {Λ : ℝ} {a : CoefficientField d Λ} (u : HarmonicA1 a)
    (j : Fin d) {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    ∃ c : ℝ, ⨍ x in ball 0 R,
      heatSmooth t (fun x => u.potential x - dot (unitVector j) x + c) x = 0 := by
  set f : Vec d → ℝ := fun y => u.potential y - dot (unitVector j) y with hf
  have hadd : ∀ c : ℝ, (fun x => heatSmooth t (fun x => u.potential x - dot (unitVector j) x + c) x)
      = fun x => heatSmooth t f x + c := fun c => by
    funext x
    rw [heatSmooth_eq_integral_kernel_sub, heatSmooth_eq_integral_kernel_sub]
    have e : (fun y => euclideanHeatKernel t (y - x) * (u.potential y - dot (unitVector j) y + c)) =
        fun y => euclideanHeatKernel t (y - x) * f y + c * euclideanHeatKernel t (y - x) := by
      funext y
      rw [hf]
      ring
    rw [e, integral_add (u.integrable_heatKernel_mul_sub_coordinate j ht x)
      ((integrable_euclideanHeatKernel_sub_right ht x).const_mul c), integral_const_mul,
      integral_euclideanHeatKernel_sub' ht x, mul_one]
  have hv := volume_real_ball_pos (0 : Vec d) hR
  by_cases hI : IntegrableOn (heatSmooth t f) (ball 0 R)
  · refine ⟨-⨍ x in ball 0 R, heatSmooth t f x, ?_⟩
    rw [hadd]
    rw [setAverage_eq, smul_eq_mul, integral_add hI (integrableOn_const (volume_ball_ne_top' 0 R)),
      setIntegral_const, smul_eq_mul, setAverage_eq, smul_eq_mul]
    field_simp
    ring
  · refine ⟨0, ?_⟩
    rw [hadd]
    simp only [add_zero]
    rw [setAverage_eq, smul_eq_mul, integral_undef hI, mul_zero]

/-! ## One printed column on the good event -/

/-- **Steps 3-5 for one printed column on the good event**: if the objective of (4.94) at
`w_j − (v_j + c)` is at most `B₀` (Step 2), then (4.99) with the absorption of Step 3 (at the
exponent `m`) bounds `Z = ‖w_j − (v_j + c)‖_{L̲²(B_S)}` by
`Z_b = ((2C(1 + C₂₀) + 1)|B₁|⁻¹ (B₀² + (K₀ C_III C₀)² (S/T)^{2m} S²))^{1/2}`, and Steps 4-5
(`HarmonicA1.column_bound`) give `u_j ∈ A₁` with `‖√Φ_r ∇w_j − √Φ_r ∇u_j‖` bounded by the
right side of (4.102) at `Z_b`. -/
theorem printed_column_on_event {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {σ θ : ℝ} (hσ : 0 < σ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C cₑ K₁ K₀ G₁ G₂ : ℝ, 0 < C ∧ 0 < cₑ ∧ 0 ≤ K₁ ∧ 0 < K₀ ∧ 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
    ∀ {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P) (a : CoefficientField d Λ),
      J1Structure H a → ∀ {D : Mat d} {μ C₁ R₀ : ℝ},
      SublinearCorrectorFamily a D μ C₁ R₀ → 0 < μ →
      ∀ (Am : Mat d) (CIm δm CIIIm C20m σ₀m Xm : ℝ) (A1 : Mat d) (CI δ CIII C20 σ₀ θ1 X : ℝ)
      (r S T C₀ C₀' c B₀ : ℝ) (j : Fin d) (v : HarmonicA1 a) (w : LocalHarmonic a 0 T)
      (hr : 0 < r),
      Step3Event a m Am CIm δm CIIIm C20m σ₀m θ Xm → 0 ≤ CIm → 0 < δm → 0 ≤ CIIIm →
      0 ≤ C20m → σ ≤ σ₀m → Xm ≤ S →
      C * (1 + C20m) * K₁ * (1 + CIm) ^ 2 * Real.exp (-(T / S) ^ 2 / (2 * cₑ)) ≤
        volume.real (ball (0 : Vec d) 1) / 2 →
      Step3Event a 1 A1 CI δ CIII C20 σ₀ θ1 X → 0 ≤ CIII → X ≤ r → R₀ ≤ r →
      2 * r ≤ S → S ≤ T → 0 ≤ C₀ → 0 ≤ C₀' → 0 ≤ C₁ →
      (d : ℝ) * 2 ^ (d + 1) * (C₁ * S ^ (-μ)) ≤ 1 / 2 → 0 ≤ B₀ →
      IsCoordinateMinimizer S σ θ C₀ j w →
      vectorRms volume (ball 0 T) v.grad ≤ C₀' →
      Real.sqrt (localizationObjective 0 T S σ θ
        (fun x => w.potential x - (v.potential x + c))) ≤ B₀ →
      ∃ u : HarmonicA1 a,
        ‖heatTuple hr.ne' w.toPair.2 - heatTuple hr.ne' (u.ballGrad 0 T)‖ ≤
          Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (volume.real (ball (0 : Vec d) 1) *
            (G₁ * (r * (constant4101 d Λ CIII * (S ^ 2)⁻¹ *
                Real.sqrt ((2 * C * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1) *
                  (B₀ ^ 2 + (K₀ * CIIIm * C₀) ^ 2 * (S / T) ^ (2 * m) * S ^ 2)))) ^ 2 +
              G₂ * Real.exp (-(S / (2 * r))) * (T / r) ^ d *
                (C₀ + C₀' + 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) *
                  (d * 2 ^ (d + 2) * ((CIII + 1) *
                    Real.sqrt ((2 * C * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1) *
                  (B₀ ^ 2 + (K₀ * CIIIm * C₀) ^ 2 * (S / T) ^ (2 * m) * S ^ 2))) / S *
                    (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T)) ^ 2))) := by
  obtain ⟨C, c', K₁, K₀, hC, hc, hK₁, hK₀, h499⟩ := estimate_4_99_absorbed (Λ := Λ) hd hσ hθ hθ1 hm
  obtain ⟨G₁, G₂, hG1, hG2, hcol⟩ := HarmonicA1.column_bound (d := d) hΛ (by omega)
  refine ⟨C, c', K₁, K₀, G₁, G₂, hC, hc, hK₁, hK₀, hG1, hG2, fun H a hJ D μ C₁ R₀ F hμ Am CIm δm
    CIIIm C20m σ₀m Xm A1 CI δ CIII C20 σ₀ θ1 X r S T C₀ C₀' c B₀ j v w hr hEm hCIm hδm hCIIIm hC20m
    hσm hXmS hexp hE hCIII hXr hRr h2rS hST hC₀ hC₀' hC₁ hsmall hB₀ hmin hvT hobj => ?_⟩
  have hS : 0 < S := by linarith
  have hT : 0 < T := hS.trans_le hST
  have e1 : (fun x => w.potential x - (v.potential x - -c)) =
      fun x => w.potential x - (v.potential x + c) := funext fun x => by ring
  -- integrability on `B_T`
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) T)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 T)
  have hint : IntegrableOn (fun x => w.potential x - (v.potential x + c)) (ball 0 T) :=
    (w.square_integrable.sub ((memLp_ball_of_mem_solutionGrowthSpace
      v.potential_mem_solutionGrowthSpace 0 T).add (memLp_const c))).integrable one_le_two
  obtain ⟨-, hav⟩ := localizationObjective_le_sq_of_sqrt_le hS hθ hint hobj
  rw [← e1] at hav
  have hZ2 := h499 a Am CIm δm CIIIm C20m σ₀m Xm S T C₀ (B₀ ^ 2) (-c) hEm hCIm hδm hCIIIm hC20m
    hσm hS hXmS hST (sq_nonneg _) hexp w v hmin.1 hav
  have hZ := Real.le_sqrt_of_sq_le hZ2
  obtain ⟨u, hu⟩ := hcol H a hJ F hμ A1 CI δ CIII C20 σ₀ θ1 X r S T C₀ C₀' (-c) v w hr hE hCIII
    hXr hRr h2rS hST hC₀ hC₀' hC₁ hsmall hmin.1 hvT
  refine ⟨u, hu.trans ?_⟩
  have hK0 : 0 ≤ constant4101 d Λ CIII := by unfold constant4101; positivity
  have hZ0 : 0 ≤ scalarRms volume (ball 0 S) (fun x => w.potential x - (v.potential x - -c)) :=
    scalarRms_nonneg _ _
  have h2T1 : 0 ≤ (2 * T) ^ (1 - μ) := Real.rpow_nonneg (by linarith) _
  generalize constant4101 d Λ CIII = K at hK0 ⊢
  generalize scalarRms volume (ball 0 S) (fun x => w.potential x - (v.potential x - -c)) = Z
    at hZ hZ0 ⊢
  gcongr

/-! ## The printed `ρ` -/

/-- `√(x² + y²) ≤ x + y` for `x, y ≥ 0`. -/
theorem sqrt_sq_add_sq_le_421 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg hx hy]

/-- The square root of the two terms of (4.102): `(c₁ |B₁| (G₁ X² + G₂ e τ M²))^{1/2} ≤
(c₁|B₁|G₁)^{1/2} X + (c₁|B₁|G₂C_t)^{1/2} g M` when `e τ ≤ C_t g²`. -/
theorem sqrt_two_terms_le_421 {c₁ vol G₁ G₂ Ct g X M e τ : ℝ} (hc₁ : 0 ≤ c₁) (hvol : 0 ≤ vol)
    (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hCt : 0 ≤ Ct) (hg : 0 ≤ g) (hX : 0 ≤ X) (hM : 0 ≤ M)
    (heτ : e * τ ≤ Ct * g ^ 2) :
    Real.sqrt (c₁ * (vol * (G₁ * X ^ 2 + G₂ * e * τ * M ^ 2))) ≤
      Real.sqrt (c₁ * vol * G₁) * X + Real.sqrt (c₁ * vol * G₂ * Ct) * g * M := by
  have h1 : 0 ≤ c₁ * vol * G₁ := mul_nonneg (mul_nonneg hc₁ hvol) hG₁
  have h2 : 0 ≤ c₁ * vol * G₂ := mul_nonneg (mul_nonneg hc₁ hvol) hG₂
  have h3 : 0 ≤ c₁ * vol * G₂ * Ct := mul_nonneg h2 hCt
  have ha := Real.sqrt_nonneg (c₁ * vol * G₁)
  have hb := Real.sqrt_nonneg (c₁ * vol * G₂ * Ct)
  rw [Real.sqrt_le_left (add_nonneg (mul_nonneg ha hX) (mul_nonneg (mul_nonneg hb hg) hM))]
  have hcross : 0 ≤ Real.sqrt (c₁ * vol * G₁) * X * (Real.sqrt (c₁ * vol * G₂ * Ct) * g * M) :=
    mul_nonneg (mul_nonneg ha hX) (mul_nonneg (mul_nonneg hb hg) hM)
  have hle : c₁ * vol * G₂ * (e * τ) * M ^ 2 ≤ c₁ * vol * G₂ * (Ct * g ^ 2) * M ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heτ h2) (sq_nonneg M)
  have e1 : (Real.sqrt (c₁ * vol * G₁) * X + Real.sqrt (c₁ * vol * G₂ * Ct) * g * M) ^ 2 =
      c₁ * vol * G₁ * X ^ 2 + c₁ * vol * G₂ * (Ct * g ^ 2) * M ^ 2 +
        2 * (Real.sqrt (c₁ * vol * G₁) * X * (Real.sqrt (c₁ * vol * G₂ * Ct) * g * M)) := by
    have := Real.sq_sqrt h1
    have := Real.sq_sqrt h3
    linear_combination X ^ 2 * Real.sq_sqrt h1 + g ^ 2 * M ^ 2 * Real.sq_sqrt h3
  have e2 : c₁ * (vol * (G₁ * X ^ 2 + G₂ * e * τ * M ^ 2)) =
      c₁ * vol * G₁ * X ^ 2 + c₁ * vol * G₂ * (e * τ) * M ^ 2 := by ring
  rw [e1, e2]
  linarith

/-- The final combination of the printed `ρ`:
`A₁ g (W + 1) + A₂ g (C₀ + C₀' + A₃ (W + 1)) ≤ (C + 1)(A₁ + A₂(C₀ + C₀' + A₃)) g (W/C + 1)`. -/
theorem rho_combination_le_421 {A₁ A₂ A₃ C₀ C₀' C g W : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hA₃ : 0 ≤ A₃) (hC₀ : 0 ≤ C₀) (hC₀' : 0 ≤ C₀') (hC : 0 < C) (hg : 0 ≤ g) (hW : 0 ≤ W) :
    A₁ * (g * (W + 1)) + A₂ * g * (C₀ + C₀' + A₃ * (W + 1)) ≤
      (C + 1) * (A₁ + A₂ * (C₀ + C₀' + A₃)) * g * (W / C + 1) := by
  have hCC : 1 ≤ (C + 1) / C := by rw [le_div_iff₀ hC]; linarith
  have hXc0 : 0 ≤ (A₁ + A₂ * (C₀ + C₀' + A₃)) * g := by positivity
  have k1 : (A₁ + A₂ * (C₀ + C₀' + A₃)) * g * W ≤
      (A₁ + A₂ * (C₀ + C₀' + A₃)) * g * W * ((C + 1) / C) :=
    le_mul_of_one_le_right (mul_nonneg hXc0 hW) hCC
  have k2 : (A₁ + A₂ * (C₀ + C₀' + A₃)) * g ≤ (A₁ + A₂ * (C₀ + C₀' + A₃)) * g * (C + 1) :=
    le_mul_of_one_le_right hXc0 (by linarith)
  have k3 : 0 ≤ A₂ * g * (C₀ + C₀') * W := by positivity
  have e : (C + 1) * (A₁ + A₂ * (C₀ + C₀' + A₃)) * g * (W / C + 1) =
      (A₁ + A₂ * (C₀ + C₀' + A₃)) * g * W * ((C + 1) / C) +
        (A₁ + A₂ * (C₀ + C₀' + A₃)) * g * (C + 1) := by ring
  rw [e]
  linarith

/-- **The right side of (4.102) at `Z_b` is `≤ K r^{−γ} (Z₊/(C S^{1−α}) + 1)`** (Step 5, the
printed `ρ`): with `g = r^{−γ}`, `p = S^{−α}`, `(r/S) p ≤ g` ((4.102)'s scale), the tail
`e^{−S/(2r)} (T/r)^d ≤ C_t g²`, the deterministic parts `t` (the tail of (4.97)) and `E` (the last
term of (4.99)) with `(r/S²)(t + E) ≤ g` and `(t + E)/S ≤ 1`, and `Z_b ≤ K_c^{1/2} (B₀ + E)`,
`B₀ ≤ Z₊ + t`. -/
theorem column_rhs_le_421 {c₁ vol G₁ G₂ K₄ Kc Ct CIII C₁ C₀ C₀' k₆ L C : ℝ} {r S T μ α : ℝ}
    {g p t E B₀ Zb Z : ℝ} (hc₁ : 0 ≤ c₁) (hvol : 0 ≤ vol) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hK₄ : 0 ≤ K₄) (hCt : 0 ≤ Ct) (hCIII : 0 ≤ CIII) (hC₁ : 0 ≤ C₁)
    (hC₀ : 0 ≤ C₀) (hC₀' : 0 ≤ C₀') (hk₆ : 0 ≤ k₆) (hL : 0 ≤ L) (hC : 0 < C)
    (hr : 0 < r) (hrS : r ≤ S) (hT1 : 1 ≤ 2 * T) (hST : S ≤ T) (hμ : 0 < μ)
    (hg : 0 ≤ g) (hp : 0 < p) (hp1 : p ≤ 1) (hSa : S ^ (1 - α) = S * p) (ha : r / S * p ≤ g)
    (hb : Real.exp (-(S / (2 * r))) * (T / r) ^ d ≤ Ct * g ^ 2)
    (hc : r / S ^ 2 * (t + E) ≤ g) (hc' : (t + E) / S ≤ 1)
    (hBZ : B₀ ≤ max Z 0 + t) (hZb0 : 0 ≤ Zb)
    (hZb : Zb ≤ Real.sqrt Kc * (B₀ + E)) :
    Real.sqrt (c₁ * (vol * (G₁ * (r * (K₄ * (S ^ 2)⁻¹ * Zb)) ^ 2 +
      G₂ * Real.exp (-(S / (2 * r))) * (T / r) ^ d *
        (C₀ + C₀' + k₆ * (L * ((CIII + 1) * Zb) / S *
          (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T)) ^ 2))) ≤
      (C + 1) * (Real.sqrt (c₁ * vol * G₁) * K₄ * Real.sqrt Kc +
        Real.sqrt (c₁ * vol * G₂ * Ct) *
          (C₀ + C₀' + k₆ * L * (CIII + 1) * Real.sqrt Kc * (2 + 2 * C₁))) *
        g * (max Z 0 / (C * S ^ (1 - α)) + 1) := by
  have hS : 0 < S := hr.trans_le hrS
  have hT : 0 < T := hS.trans_le hST
  have hZp0 : 0 ≤ max Z 0 := le_max_right _ _
  obtain ⟨W, hW⟩ : ∃ W, W = max Z 0 / (S * p) := ⟨_, rfl⟩
  have hSp : 0 < S * p := mul_pos hS hp
  have hW0 : 0 ≤ W := hW ▸ div_nonneg hZp0 hSp.le
  have hZpW : max Z 0 = S * p * W := by rw [hW, mul_div_cancel₀ _ hSp.ne']
  have hWC : max Z 0 / (C * S ^ (1 - α)) = W / C := by
    rw [hSa, hW, div_div, mul_comm C]
  rw [hWC]
  have hZbY : Zb ≤ Real.sqrt Kc * (max Z 0 + t + E) := hZb.trans
    (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
  -- `(r/S²) Y ≤ g (W + 1)` and `Y/S ≤ W + 1`
  have hrY : r / S ^ 2 * (max Z 0 + t + E) ≤ g * (W + 1) := by
    have e : r / S ^ 2 * (max Z 0 + t + E) = r / S * p * W + r / S ^ 2 * (t + E) := by
      rw [hZpW]; field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right ha hW0
    linarith
  have hYS : (max Z 0 + t + E) / S ≤ W + 1 := by
    have e : (max Z 0 + t + E) / S = p * W + (t + E) / S := by rw [hZpW]; field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hp1 hW0
    linarith
  -- `(2T + C₁ (2T)^{1-μ})/T ≤ 2 + 2 C₁`
  have h2T0 : 0 ≤ (2 * T) ^ (1 - μ) := Real.rpow_nonneg (by linarith) _
  have hQ : (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T ≤ 2 + 2 * C₁ := by
    have h1 : (2 * T) ^ (1 - μ) ≤ 2 * T := by
      calc (2 * T) ^ (1 - μ) ≤ (2 * T) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        _ = 2 * T := Real.rpow_one _
    rw [div_le_iff₀ hT]
    have := mul_le_mul_of_nonneg_left h1 hC₁
    linarith
  have hQ0 : 0 ≤ (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T := by positivity
  -- the two pieces
  have hX1le : r * (K₄ * (S ^ 2)⁻¹ * Zb) ≤ K₄ * Real.sqrt Kc * (g * (W + 1)) := by
    have e : r * (K₄ * (S ^ 2)⁻¹ * Zb) = K₄ * (r / S ^ 2 * Zb) := by ring
    have h1 : r / S ^ 2 * Zb ≤ Real.sqrt Kc * (r / S ^ 2 * (max Z 0 + t + E)) := by
      have := mul_le_mul_of_nonneg_left hZbY (by positivity : (0 : ℝ) ≤ r / S ^ 2)
      linarith [show r / S ^ 2 * (Real.sqrt Kc * (max Z 0 + t + E)) =
        Real.sqrt Kc * (r / S ^ 2 * (max Z 0 + t + E)) by ring]
    have h2 := mul_le_mul_of_nonneg_left hrY (Real.sqrt_nonneg Kc)
    rw [e, mul_assoc K₄]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hK₄
  have hX10 : 0 ≤ r * (K₄ * (S ^ 2)⁻¹ * Zb) := by positivity
  have hMle : C₀ + C₀' + k₆ * (L * ((CIII + 1) * Zb) / S * (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T)
      ≤ C₀ + C₀' + k₆ * L * (CIII + 1) * Real.sqrt Kc * (2 + 2 * C₁) * (W + 1) := by
    have hZbS : Zb / S ≤ Real.sqrt Kc * (W + 1) := by
      rw [div_le_iff₀ hS]
      have e : Real.sqrt Kc * (max Z 0 + t + E) =
          Real.sqrt Kc * ((max Z 0 + t + E) / S) * S := by field_simp
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYS (Real.sqrt_nonneg Kc))
        hS.le
      linarith
    have e : k₆ * (L * ((CIII + 1) * Zb) / S * (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T) =
        k₆ * L * (CIII + 1) * (Zb / S * ((2 * T + C₁ * (2 * T) ^ (1 - μ)) / T)) := by ring
    have h1 := mul_le_mul hZbS hQ hQ0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ k₆ * L * (CIII + 1))
    have e3 : k₆ * L * (CIII + 1) * (Real.sqrt Kc * (W + 1) * (2 + 2 * C₁)) =
        k₆ * L * (CIII + 1) * Real.sqrt Kc * (2 + 2 * C₁) * (W + 1) := by ring
    rw [e]
    linarith
  have hM0 : 0 ≤ C₀ + C₀' + k₆ * (L * ((CIII + 1) * Zb) / S *
      (2 * T + C₁ * (2 * T) ^ (1 - μ)) / T) := by positivity
  have hsq := sqrt_two_terms_le_421 hc₁ hvol hG₁ hG₂ hCt hg hX10 hM0
    (show Real.exp (-(S / (2 * r))) * (T / r) ^ d ≤ Ct * g ^ 2 from hb)
  refine hsq.trans ?_
  have hA₁ : Real.sqrt (c₁ * vol * G₁) * (r * (K₄ * (S ^ 2)⁻¹ * Zb)) ≤
      Real.sqrt (c₁ * vol * G₁) * K₄ * Real.sqrt Kc * (g * (W + 1)) := by
    have := mul_le_mul_of_nonneg_left hX1le (Real.sqrt_nonneg (c₁ * vol * G₁))
    linarith [show Real.sqrt (c₁ * vol * G₁) * (K₄ * Real.sqrt Kc * (g * (W + 1))) =
      Real.sqrt (c₁ * vol * G₁) * K₄ * Real.sqrt Kc * (g * (W + 1)) by ring]
  have hA₂ := mul_le_mul_of_nonneg_left hMle
    (mul_nonneg (Real.sqrt_nonneg (c₁ * vol * G₂ * Ct)) hg)
  refine (add_le_add hA₁ hA₂).trans ?_
  exact rho_combination_le_421 (by positivity) (Real.sqrt_nonneg _) (by positivity) hC₀ hC₀' hC
    hg hW0

end QSH
