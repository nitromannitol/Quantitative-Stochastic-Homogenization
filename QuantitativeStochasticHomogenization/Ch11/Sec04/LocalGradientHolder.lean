import QuantitativeStochasticHomogenization.Ch11.Sec04.BallHolder
import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceEquation
import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceBound
import QuantitativeStochasticHomogenization.Ch11.Sec04.HolderLimit
import QuantitativeStochasticHomogenization.Ch11.Sec04.BallTranslation
import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceQuotient
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates

/-!
# The local Hölder estimate for the gradient of an `L̄`-minimizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, Lemma 11.12, proof of (11.75).

Let `u ∈ H¹(B_{4ρ}(x₀))` be a weak solution of `-∇ · D L̄(∇u) = 0` with weak gradient `g`.  For a
coordinate direction `e_k` and `0 < t ≤ ρ`, the difference quotient
`(u (· + t e_k) - u) / t - q_k` solves a uniformly elliptic linear equation in `B_{2ρ}(x₀)`
and its `L̲²(B_{2ρ}(x₀))` norm is bounded by a dimensional constant times
`‖g - q‖_{L̲²(B_{4ρ}(x₀))}`.
The De Giorgi–Nash–Moser estimate bounds it in `C^{0,β}(B_ρ(x₀))`, uniformly in `t`; letting
`t → 0`, the bounds pass to the weak limit `g_k - q_k`.

## Main result

* `QSH.exists_ball_gradient_holder`: the gradient `g` has a representative `G` on `B_ρ(x₀)` with
  `|G - q| ≤ C ‖g - q‖_{L̲²(B_{4ρ}(x₀))}` and Hölder seminorm at most
  `C ρ^{-β} ‖g - q‖_{L̲²(B_{4ρ}(x₀))}`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The estimate of `exists_ball_holder` for the exponent `β` and the constant `C`. -/
private def BallHolderEstimate (d : ℕ) (Λ β C : ℝ) : Prop :=
  ∀ (a : CoefficientField d Λ) (x₀ : Vec d) (r : ℝ), 0 < r →
    ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball x₀ r) u g →
      HasWeakDivergence (ball x₀ r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      ∃ v : Vec d → ℝ, (∀ᵐ x ∂volume, x ∈ ball x₀ (r / 2) → v x = u x) ∧
        (∀ x ∈ ball x₀ (r / 2), |v x| ≤ C * scalarRms volume (ball x₀ r) u) ∧
        ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
          |v x - v y| ≤ C * (euclideanNorm (x - y) / r) ^ β * scalarRms volume (ball x₀ r) u

private theorem ball_subset_of_le_radius {x₀ : Vec d} {r s : ℝ} (h : r ≤ s) :
    ball x₀ r ⊆ ball x₀ s := fun _ hx => lt_of_lt_of_le hx h

private theorem add_mem_ball_four {x₀ x w : Vec d} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∈ ball x₀ (2 * ρ)) (hw : euclideanNorm w ≤ ρ) : x + w ∈ ball x₀ (4 * ρ) := by
  have h : euclideanNorm (x + w - x₀) ≤ euclideanNorm (x - x₀) + euclideanNorm w := by
    have := euclideanNorm_add_le (x - x₀) w
    rwa [sub_add_eq_add_sub] at this
  have hx' : euclideanNorm (x - x₀) < 2 * ρ := hx
  show euclideanNorm (x + w - x₀) < 4 * ρ
  linarith

private theorem add_single_mem_ball {x₀ x : Vec d} {ρ t : ℝ} (k : Fin d) (ht : 0 < t)
    (htρ : t ≤ ρ) (hx : x ∈ ball x₀ (2 * ρ)) :
    x + t • (Pi.single k 1 : Vec d) ∈ ball x₀ (4 * ρ) :=
  add_mem_ball_four (ht.trans_le htρ) hx
    (by rw [euclideanNorm_smul_single, abs_of_pos ht]; exact htρ)

private theorem add_smul_single_mem_ball {x₀ x : Vec d} {ρ t : ℝ} (k : Fin d) (ht : 0 < t)
    (htρ : t ≤ ρ) (hx : x ∈ ball x₀ (2 * ρ)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    x + s • (t • (Pi.single k 1 : Vec d)) ∈ ball x₀ (4 * ρ) :=
  add_mem_ball_four (ht.trans_le htρ) hx (by
    rw [smul_smul, euclideanNorm_smul_single, abs_of_nonneg (mul_nonneg hs.1 ht.le)]
    exact (mul_le_of_le_one_left ht.le hs.2).trans htρ)

/-- The difference quotient `(u (· + t e_k) - u) / t - q_k` lies in `H¹(B_{2ρ}(x₀))`. -/
private theorem h1_differenceQuotient {x₀ : Vec d} {ρ t : ℝ} (k : Fin d) (ht : 0 < t)
    (htρ : t ≤ ρ) {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 (ball x₀ (4 * ρ)) u g)
    (q : Vec d) :
    H1 (ball x₀ (2 * ρ)) (fun x => (u (x + t • (Pi.single k 1 : Vec d)) - u x) / t - q k)
      (fun x => t⁻¹ • (g (x + t • (Pi.single k 1 : Vec d)) - g x)) := by
  have hρ : 0 < ρ := ht.trans_le htρ
  have h1 := h1_comp_add_of_subset (isOpen_ball x₀ _) (isOpen_ball x₀ _)
    (fun x hx => add_single_mem_ball k ht htρ hx) hu
  have h2 := H1.mono (ball_subset_of_le_radius (by linarith : 2 * ρ ≤ 4 * ρ)) hu
  have h3 := ((h1.sub h2).const_mul t⁻¹).sub_const (volume_ball_ne_top' x₀ _) (q k)
  have e : (fun x => (u (x + t • (Pi.single k 1 : Vec d)) - u x) / t - q k) =
      fun x => t⁻¹ * (u (x + t • (Pi.single k 1 : Vec d)) - u x) - q k := by
    funext x
    rw [div_eq_inv_mul]
  rw [e]
  exact h3

/-- The linear equation satisfied by the difference quotient. -/
private theorem exists_field_differenceQuotient (hd : 2 ≤ d) {Λ K : ℝ} (hK : 1 ≤ K)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) {x₀ : Vec d} {ρ t : ℝ}
    (k : Fin d) (ht : 0 < t) (htρ : t ≤ ρ) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : H1 (ball x₀ (4 * ρ)) u g)
    (hdiv : HasWeakDivergence (ball x₀ (4 * ρ)) (fun x => effFlux P (g x)) (fun _ => 0)) :
    ∃ a : CoefficientField d ((2 * max (Λ ^ 2) 1 + 1) ^ 2),
      HasWeakDivergence (ball x₀ (2 * ρ))
        (fun x => (a x).mulVec (t⁻¹ • (g (x + t • (Pi.single k 1 : Vec d)) - g x)))
        (fun _ => 0) := by
  have : NeZero d := ⟨by omega⟩
  have hρ : 0 < ρ := ht.trans_le htρ
  obtain ⟨a, ha⟩ := exists_coefficientField_weakDivergence_sub_comp_add hK hP
    (isOpen_ball x₀ _) (isOpen_ball x₀ _)
    (ball_subset_of_le_radius (by linarith : 2 * ρ ≤ 4 * ρ)) (t • (Pi.single k 1 : Vec d))
    (fun x hx => add_single_mem_ball k ht htρ hx) hu.2.1.aestronglyMeasurable hdiv
  refine ⟨a, ?_⟩
  have h := hasWeakDivergence_const_smul ha t⁻¹
  simpa [Matrix.mulVec_smul] using h

private theorem euclideanSq_smul_single (k : Fin d) (t : ℝ) :
    euclideanSq (t • (Pi.single k 1 : Vec d)) = t ^ 2 := by
  simp [euclideanSq, dot, Pi.single_apply, sq]

/-- The normalized `L²` norm of the difference quotient on `B_{2ρ}(x₀)` is at most `2^{d/2}`
times the normalized `L²` norm of `g - q` on `B_{4ρ}(x₀)`. -/
private theorem scalarRms_differenceQuotient_le {x₀ : Vec d} {ρ t : ℝ} (k : Fin d) (ht : 0 < t)
    (htρ : t ≤ ρ) {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 (ball x₀ (4 * ρ)) u g)
    (q : Vec d) :
    scalarRms volume (ball x₀ (2 * ρ))
        (fun x => (u (x + t • (Pi.single k 1 : Vec d)) - u x) / t - q k) ≤
      Real.sqrt (2 ^ d) * vectorRms volume (ball x₀ (4 * ρ)) (fun x => g x - q) := by
  have hρ : 0 < ρ := ht.trans_le htρ
  obtain ⟨-, hle⟩ := integral_sq_sub_comp_add_le (isOpen_ball x₀ _) (volume_ball_lt_top x₀ _)
    (t • (Pi.single k 1 : Vec d)) (fun x hx s hs => add_smul_single_mem_ball k ht htρ hx hs) hu q
  rw [euclideanSq_smul_single] at hle
  have hA : 0 ≤ ∫ x in ball x₀ (4 * ρ), euclideanSq (g x - q) :=
    setIntegral_nonneg (measurableSet_ball _ _) fun x _ => euclideanSq_nonneg _
  have hsq : ∫ x in ball x₀ (2 * ρ),
      ((u (x + t • (Pi.single k 1 : Vec d)) - u x) / t - q k) ^ 2 ≤
        ∫ x in ball x₀ (4 * ρ), euclideanSq (g x - q) := by
    have e1 : (fun x => ((u (x + t • (Pi.single k 1 : Vec d)) - u x) / t - q k) ^ 2) =
        fun x => (u (x + t • (Pi.single k 1 : Vec d)) - u x -
          dot (t • (Pi.single k 1 : Vec d)) q) ^ 2 / t ^ 2 := by
      funext x
      rw [dot_smul_single]
      field_simp
    rw [e1, integral_div, div_le_iff₀ (by positivity)]
    linarith
  have hvol : (volume (ball x₀ (4 * ρ))).toReal = 2 ^ d * (volume (ball x₀ (2 * ρ))).toReal := by
    have h := volume_ball_mul x₀ (c := 2) (r := 2 * ρ) two_pos (by positivity)
    rw [show 2 * (2 * ρ) = 4 * ρ by ring] at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hVpos : 0 < (volume (ball x₀ (2 * ρ))).toReal :=
    ENNReal.toReal_pos (volume_ball_pos x₀ (by positivity)).ne' (volume_ball_ne_top' _ _)
  rw [scalarRms, vectorRms, setAverage_eq, setAverage_eq, measureReal_def, measureReal_def,
    smul_eq_mul, smul_eq_mul, ← Real.sqrt_mul (by positivity), hvol]
  refine Real.sqrt_le_sqrt ?_
  calc ((volume (ball x₀ (2 * ρ))).toReal)⁻¹ * ∫ x in ball x₀ (2 * ρ),
        ((u (x + t • (Pi.single k 1 : Vec d)) - u x) / t - q k) ^ 2
      ≤ ((volume (ball x₀ (2 * ρ))).toReal)⁻¹ *
        ∫ x in ball x₀ (4 * ρ), euclideanSq (g x - q) :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hVpos.le)
    _ = 2 ^ d * ((2 ^ d * (volume (ball x₀ (2 * ρ))).toReal)⁻¹ *
        ∫ x in ball x₀ (4 * ρ), euclideanSq (g x - q)) := by
        field_simp

/-- Representatives of the difference quotient on `B_ρ(x₀)`, with bounds uniform in `t`. -/
private theorem exists_rep_differenceQuotient (hd : 2 ≤ d) {Λ K : ℝ} (hK : 1 ≤ K)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) {β C₁ : ℝ} (hβ : 0 < β)
    (hC₁ : 0 ≤ C₁) (hhol : BallHolderEstimate d ((2 * max (Λ ^ 2) 1 + 1) ^ 2) β C₁)
    {x₀ : Vec d} {ρ t : ℝ} (k : Fin d) (ht : 0 < t) (htρ : t ≤ ρ) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : H1 (ball x₀ (4 * ρ)) u g)
    (hdiv : HasWeakDivergence (ball x₀ (4 * ρ)) (fun x => effFlux P (g x)) (fun _ => 0))
    (q : Vec d) :
    ∃ v : Vec d → ℝ,
      (∀ᵐ x ∂volume, x ∈ ball x₀ ρ →
        v x = (u (x + t • (Pi.single k 1 : Vec d)) - u x) / t - q k) ∧
      (∀ x ∈ ball x₀ ρ,
        |v x| ≤ C₁ * (Real.sqrt (2 ^ d) * vectorRms volume (ball x₀ (4 * ρ)) (fun x => g x - q))) ∧
      ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ, |v x - v y| ≤
        C₁ * ρ ^ (-β) *
          (Real.sqrt (2 ^ d) * vectorRms volume (ball x₀ (4 * ρ)) (fun x => g x - q)) *
          euclideanNorm (x - y) ^ β := by
  have hρ : 0 < ρ := ht.trans_le htρ
  obtain ⟨a, ha⟩ := exists_field_differenceQuotient hd hK hP k ht htρ hu hdiv
  obtain ⟨v, hv1, hv2, hv3⟩ := hhol a x₀ (2 * ρ) (by positivity) _ _
    (h1_differenceQuotient k ht htρ hu q) ha
  rw [show 2 * ρ / 2 = ρ by ring] at hv1 hv2 hv3
  have hS := scalarRms_differenceQuotient_le k ht htρ hu q
  have hS0 : 0 ≤ scalarRms volume (ball x₀ (2 * ρ))
      (fun x => (u (x + t • (Pi.single k 1 : Vec d)) - u x) / t - q k) := Real.sqrt_nonneg _
  refine ⟨v, hv1, fun x hx => (hv2 x hx).trans (mul_le_mul_of_nonneg_left hS hC₁),
    fun x hx y hy => (hv3 x hx y hy).trans ?_⟩
  have hr : (euclideanNorm (x - y) / (2 * ρ)) ^ β ≤ ρ ^ (-β) * euclideanNorm (x - y) ^ β := by
    rw [Real.div_rpow (euclideanNorm_nonneg _) (by positivity), Real.rpow_neg hρ.le,
      ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
      (Real.rpow_pos_of_pos hρ _) (Real.rpow_le_rpow hρ.le (by linarith) hβ.le)
  calc C₁ * (euclideanNorm (x - y) / (2 * ρ)) ^ β * scalarRms volume (ball x₀ (2 * ρ))
        (fun x => (u (x + t • (Pi.single k 1 : Vec d)) - u x) / t - q k)
      ≤ C₁ * (ρ ^ (-β) * euclideanNorm (x - y) ^ β) *
        (Real.sqrt (2 ^ d) * vectorRms volume (ball x₀ (4 * ρ)) (fun x => g x - q)) := by
        gcongr
        exact mul_nonneg hC₁ (mul_nonneg (Real.rpow_nonneg hρ.le _)
          (Real.rpow_nonneg (euclideanNorm_nonneg _) _))
    _ = _ := by ring

/-- The weak limit of the difference quotients: a representative of `g_k - q_k` on `B_ρ(x₀)`
with the bounds of the difference quotients. -/
private theorem exists_holder_coordinate (hd : 2 ≤ d) {Λ K : ℝ} (hK : 1 ≤ K)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) {β C₁ : ℝ} (hβ : 0 < β)
    (hC₁ : 0 ≤ C₁) (hhol : BallHolderEstimate d ((2 * max (Λ ^ 2) 1 + 1) ^ 2) β C₁)
    {x₀ : Vec d} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin d) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : H1 (ball x₀ (4 * ρ)) u g)
    (hdiv : HasWeakDivergence (ball x₀ (4 * ρ)) (fun x => effFlux P (g x)) (fun _ => 0))
    (q : Vec d) :
    ∃ v : Vec d → ℝ, (∀ᵐ x ∂volume, x ∈ ball x₀ ρ → v x = g x k - q k) ∧
      (∀ x ∈ ball x₀ ρ,
        |v x| ≤ C₁ * (Real.sqrt (2 ^ d) * vectorRms volume (ball x₀ (4 * ρ)) (fun x => g x - q))) ∧
      ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ, |v x - v y| ≤
        C₁ * ρ ^ (-β) *
          (Real.sqrt (2 ^ d) * vectorRms volume (ball x₀ (4 * ρ)) (fun x => g x - q)) *
          euclideanNorm (x - y) ^ β := by
  set τ : ℕ → ℝ := fun n => ρ * (1 / ((n : ℝ) + 1)) with hτ
  have hτpos : ∀ n, 0 < τ n := fun n => by positivity
  have hτle : ∀ n, τ n ≤ ρ := fun n => by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (mul_le_mul_of_nonneg_left h hρ.le).trans_eq (mul_one ρ)
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ
    rwa [mul_zero] at h
  have hsub : ball x₀ ρ ⊆ ball x₀ (4 * ρ) :=
    ball_subset_of_le_radius (by linarith : ρ ≤ 4 * ρ)
  have hVU : ∀ n, ∀ x ∈ ball x₀ ρ, x + τ n • (Pi.single k 1 : Vec d) ∈ ball x₀ (4 * ρ) :=
    fun n x hx => add_single_mem_ball k (hτpos n) (hτle n)
      (ball_subset_of_le_radius (by linarith : ρ ≤ 2 * ρ) hx)
  have hfin : ∀ r : ℝ, IsFiniteMeasure (volume.restrict (ball x₀ r)) := fun r =>
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' x₀ r)
  have hu1 : IntegrableOn u (ball x₀ (4 * ρ)) :=
    haveI := hfin (4 * ρ)
    hu.1.integrable one_le_two
  have hgk : IntegrableOn (fun x => g x k) (ball x₀ (4 * ρ)) :=
    haveI := hfin (4 * ρ)
    (hu.2.1.eval k).integrable one_le_two
  have hconst : ∀ c : ℝ, IntegrableOn (fun _ : Vec d => c) (ball x₀ ρ) := fun c =>
    haveI := hfin ρ
    integrable_const c
  have hDQ : ∀ n, IntegrableOn (fun x => (u (x + τ n • (Pi.single k 1 : Vec d)) - u x) / τ n)
      (ball x₀ ρ) := fun n =>
    integrableOn_differenceQuotient hsub k (τ n) (hVU n) hu1
  have hpair : ∀ {f : Vec d → ℝ}, IntegrableOn f (ball x₀ ρ) → ∀ {φ : Vec d → ℝ},
      IsSpatialTest (ball x₀ ρ) φ → IntegrableOn (fun x => f x * φ x) (ball x₀ ρ) := by
    intro f hf φ hφ
    obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
    exact hf.mul_bdd hφ.1.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hF : IntegrableOn (fun x => g x k - q k) (ball x₀ ρ) :=
    (hgk.mono_set hsub).sub (hconst _)
  have hlim : ∀ φ : Vec d → ℝ, IsSpatialTest (ball x₀ ρ) φ →
      Tendsto (fun n => ∫ x in ball x₀ ρ,
        ((u (x + τ n • (Pi.single k 1 : Vec d)) - u x) / τ n - q k) * φ x) atTop
        (𝓝 (∫ x in ball x₀ ρ, (g x k - q k) * φ x)) := by
    intro φ hφ
    have hφi : IntegrableOn φ (ball x₀ ρ) :=
      (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).integrableOn
    have h1 := tendsto_setIntegral_differenceQuotient_mul (isOpen_ball x₀ _) (isOpen_ball x₀ ρ)
      hsub k (fun n => (hτpos n).ne') hτ0 hVU hu1 hu.2.2 hφ
    have key : ∀ {f : Vec d → ℝ}, IntegrableOn f (ball x₀ ρ) →
        ∫ x in ball x₀ ρ, (f x - q k) * φ x =
          (∫ x in ball x₀ ρ, f x * φ x) - q k * ∫ x in ball x₀ ρ, φ x := by
      intro f hf
      rw [← integral_const_mul, ← integral_sub (hpair hf hφ) (hφi.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring
    have h2 := h1.sub (tendsto_const_nhds (x := q k * ∫ x in ball x₀ ρ, φ x))
    rw [← key (hgk.mono_set hsub)] at h2
    simpa only [key (hDQ _)] using h2
  have hreg := fun n => exists_rep_differenceQuotient hd hK hP hβ hC₁ hhol k (hτpos n) (hτle n)
    hu hdiv q
  exact exists_holder_of_tendsto_integral hβ hF
    (fun n => (hDQ n).sub (hconst _)) hlim hreg

/-- **Local Hölder estimate for the gradient of an `L̄`-minimizer** (proof of (11.75)). -/
theorem exists_ball_gradient_holder (hd : 2 ≤ d) (Λ : ℝ) :
    ∃ β C : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (x₀ : Vec d) (ρ : ℝ), 0 < ρ → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball x₀ (4 * ρ)) u g →
        HasWeakDivergence (ball x₀ (4 * ρ)) (fun x => effFlux P (g x)) (fun _ => 0) →
        ∀ q : Vec d, ∃ G : Vec d → Vec d, (∀ᵐ y ∂volume, y ∈ ball x₀ ρ → G y = g y) ∧
          (∀ y ∈ ball x₀ ρ,
            euclideanNorm (G y - q) ≤ C * vectorRms volume (ball x₀ (4 * ρ)) (fun x => g x - q)) ∧
          ∀ y ∈ ball x₀ ρ, ∀ z ∈ ball x₀ ρ, euclideanNorm (G y - G z) ≤
            C * ρ ^ (-β) * vectorRms volume (ball x₀ (4 * ρ)) (fun x => g x - q) *
              euclideanNorm (y - z) ^ β := by
  have hΛ' : 1 ≤ (2 * max (Λ ^ 2) 1 + 1) ^ 2 := by
    have : 1 ≤ max (Λ ^ 2) 1 := le_max_right _ _
    nlinarith
  obtain ⟨β, C₁, hβ, hβ1, hC₁, hhol⟩ := exists_ball_holder hd hΛ'
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨β, Real.sqrt d * (C₁ * Real.sqrt (2 ^ d)), hβ, hβ1,
    mul_pos (Real.sqrt_pos.2 hd0) (mul_pos hC₁ (Real.sqrt_pos.2 (by positivity))), ?_⟩
  intro K hK P hP x₀ ρ hρ u g hu hdiv q
  choose v hv1 hv2 hv3 using fun k =>
    exists_holder_coordinate hd hK hP hβ hC₁.le hhol hρ k hu hdiv q
  refine ⟨fun y k => v k y + q k, ?_, fun y hy => ?_, fun y hy z hz => ?_⟩
  · filter_upwards [ae_all_iff.2 hv1] with y hy hyB
    funext k
    simp [hy k hyB]
  · have h := euclideanNorm_le_sqrt_mul_of_abs_le
      (v := (fun k => v k y + q k) - q) (fun k => by simpa using hv2 k y hy)
    calc _ ≤ _ := h
      _ = _ := by ring
  · have h := euclideanNorm_le_sqrt_mul_of_abs_le
      (v := (fun k => v k y + q k) - fun k => v k z + q k) (fun k => by
        simpa using hv3 k y hy z hz)
    calc _ ≤ _ := h
      _ = _ := by ring

end QSH
