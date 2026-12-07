import QuantitativeStochasticHomogenization.AppD.HeatEnergyIdentity
import QuantitativeStochasticHomogenization.Ch04.Sec04.MultiscalePoincareWeight

/-!
# Lemma 4.19: the weighted energy identity for smooth compactly supported data

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4 (localization estimates), proof of Lemma 4.19 (multiscale Poincaré inequality, heat
kernel version). The proof starts from the computation
`∂ₜ ∫ Ψ_R w(t)² = -2 ∫ ∇(Ψ_R w(t)) · ∇w(t) = -2 ∫ Ψ_R |∇w(t)|² - 2 ∫ w(t) ∇Ψ_R · ∇w(t)`
for the heat extension `w(t) = Φ(t) ∗ ψ`, with the weight `Ψ_R` of (4.71). Here the integration by
parts is done against the smooth weight `Ψ̃_R = smoothExpMask d R`, comparable to `Ψ_R` and with
`|∇Ψ̃_R| ≤ Ψ̃_R / R` (`MultiscalePoincareWeight.lean`), and `ψ` is smooth with compact support.

Proved here, with `w(t) = heatSmooth t ψ`, `∂ⱼ w(t) = heatSmooth t (∂ⱼ ψ)` and
`Δw(t) = heatSmooth t (Δψ)`:
* `Ψ̃_R` is integrable and bounded by `R^{-d}` (`integrable_smoothExpMask`, `smoothExpMask_le`);
* the weighted integration by parts at `t > 0`:
  `∫ Ψ̃_R w Δw = -∫ Ψ̃_R |∇w|² - ∫ w ∇Ψ̃_R · ∇w`
  (`integral_smoothExpMask_mul_heatSmooth_mul_coordLaplacian`), with the integrability of each term;
* the weighted energy identity for `0 < a ≤ b`:
  `∫ Ψ̃_R w(b)² - ∫ Ψ̃_R w(a)² = -2 ∫_a^b (∫ Ψ̃_R |∇w|² + ∫ w ∇Ψ̃_R · ∇w) dt`
  (`integral_smoothExpMask_mul_heatSmooth_sq_sub_eq`);
* the limit `a → 0⁺`, `∫ Ψ̃_R w(a)² → ∫ Ψ̃_R ψ²`
  (`tendsto_integral_smoothExpMask_mul_heatSmooth_sq`),
  and the identity from time `0`:
  `∫ Ψ̃_R ψ² = ∫ Ψ̃_R w(b)² + 2 ∫_0^b (∫ Ψ̃_R |∇w|² + ∫ w ∇Ψ̃_R · ∇w) dt` for `b > 0`
  (`integral_smoothExpMask_mul_sq_eq`), the time integrand being integrable on `(0, b]`
  (`integrableOn_weightedHeatEnergy_add_cross`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The smooth weight is integrable and bounded -/

/-- The sup norm is bounded by the Euclidean norm. -/
theorem norm_le_euclideanNorm_weight (x : Vec d) : ‖x‖ ≤ euclideanNorm x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- `(1 + u)^{n+1} ≤ (n+1)^{n+1} e^u` for `u ≥ 0`. -/
theorem one_add_pow_le_mul_exp (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1) * Real.exp u := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 + u ≤ ((n : ℝ) + 1) * (1 + u / ((n : ℝ) + 1)) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hn.ne']
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have h2 : 1 + u / ((n : ℝ) + 1) ≤ Real.exp (u / ((n : ℝ) + 1)) := by
    linarith [Real.add_one_le_exp (u / ((n : ℝ) + 1))]
  have h3 : 0 ≤ 1 + u / ((n : ℝ) + 1) := by positivity
  calc (1 + u) ^ (n + 1) ≤ (((n : ℝ) + 1) * (1 + u / ((n : ℝ) + 1))) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = ((n : ℝ) + 1) ^ (n + 1) * (1 + u / ((n : ℝ) + 1)) ^ (n + 1) := mul_pow _ _ _
    _ ≤ ((n : ℝ) + 1) ^ (n + 1) * Real.exp (u / ((n : ℝ) + 1)) ^ (n + 1) := by
        gcongr
    _ = ((n : ℝ) + 1) ^ (n + 1) * Real.exp u := by
        rw [← Real.exp_nat_mul]
        congr 2
        push_cast
        field_simp

/-- `Ψ̃_R ≤ R^{-d}`. -/
theorem smoothExpMask_le {R : ℝ} (hR : 0 < R) (x : Vec d) :
    smoothExpMask d R x ≤ R ^ (-(d : ℝ)) := by
  unfold smoothExpMask
  refine mul_le_of_le_one_right (Real.rpow_nonneg hR.le _) (Real.exp_le_one_iff.mpr ?_)
  rw [neg_div]
  exact neg_nonpos.mpr (div_nonneg (Real.sqrt_nonneg _) hR.le)

/-- The smooth weight `Ψ̃_R` is integrable. -/
theorem integrable_smoothExpMask {R : ℝ} (hR : 0 < R) : Integrable (smoothExpMask d R) := by
  have hJ : Integrable (fun x : Vec d => (1 + ‖x‖) ^ (-((d : ℝ) + 1))) :=
    integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)
  have hJ' : Integrable (fun x : Vec d => (1 + ‖R⁻¹ • x‖) ^ (-((d : ℝ) + 1))) :=
    hJ.comp_smul (inv_ne_zero hR.ne')
  refine (hJ'.const_mul (R ^ (-(d : ℝ)) * ((d : ℝ) + 1) ^ (d + 1))).mono'
    (continuous_smoothExpMask R).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (smoothExpMask_pos hR x)]
  refine (smoothExpMask_le_expMask hR x).trans ?_
  have hnorm : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div]
  rw [hnorm]
  set u := ‖x‖ / R with hu_def
  have hu : 0 ≤ u := by positivity
  have hpow := one_add_pow_le_mul_exp d hu
  have hrpow : (1 + u) ^ (-((d : ℝ) + 1)) = ((1 + u) ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity),
      show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hrpow]
  have he : Real.exp (-(euclideanNorm x) / R) ≤ Real.exp (-u) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, hu_def]
    exact neg_le_neg (div_le_div_of_nonneg_right (norm_le_euclideanNorm_weight x) hR.le)
  have he2 : Real.exp (-u) ≤ ((d : ℝ) + 1) ^ (d + 1) * ((1 + u) ^ (d + 1))⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (Real.exp_pos u)]
    linarith
  unfold expMask
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans he2) (Real.rpow_nonneg hR.le _)

/-- `|∂ⱼ Ψ̃_R| ≤ Ψ̃_R / R`. -/
theorem abs_coordinateDerivative_smoothExpMask_le {R : ℝ} (hR : 0 < R) (j : Fin d) (x : Vec d) :
    |coordinateDerivative j (smoothExpMask d R) x| ≤ smoothExpMask d R x / R := by
  refine abs_le_of_sq_le_sq ?_ (div_pos (smoothExpMask_pos hR x) hR).le
  refine le_trans ?_ (sum_sq_coordinateDerivative_smoothExpMask_le hR x)
  exact Finset.single_le_sum (f := fun i => coordinateDerivative i (smoothExpMask d R) x ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)

/-- The partial derivatives of `Ψ̃_R` are continuous. -/
theorem continuous_coordinateDerivative_smoothExpMask {R : ℝ} (hR : 0 < R) (j : Fin d) :
    Continuous (coordinateDerivative j (smoothExpMask d R)) :=
  (contDiff_coordinateDerivative (contDiff_smoothExpMask hR) j).continuous

/-- `∂ⱼ Ψ̃_R` is integrable. -/
theorem integrable_coordinateDerivative_smoothExpMask {R : ℝ} (hR : 0 < R) (j : Fin d) :
    Integrable (coordinateDerivative j (smoothExpMask d R)) := by
  refine ((integrable_smoothExpMask hR).div_const R).mono'
    (continuous_coordinateDerivative_smoothExpMask hR j).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_coordinateDerivative_smoothExpMask_le hR j x

/-- An integrable function times a bounded continuous function is integrable. -/
theorem integrable_mul_of_bounded {f g : Vec d → ℝ} (hf : Integrable f) (hg : Continuous g)
    (hb : ∃ M, ∀ x, |g x| ≤ M) : Integrable (fun x => f x * g x) := by
  obtain ⟨M, hM⟩ := hb
  exact hf.mul_bdd hg.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs (g x)).trans_le (hM x))

/-- The product of two bounded functions is bounded. -/
theorem exists_abs_mul_le_of_bounded {f g : Vec d → ℝ} (hf : ∃ M, ∀ x, |f x| ≤ M)
    (hg : ∃ N, ∀ x, |g x| ≤ N) :
    ∃ K, ∀ x, |f x * g x| ≤ K := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M * N, fun x => by
    rw [abs_mul]
    exact mul_le_mul (hM x) (hN x) (abs_nonneg _) ((abs_nonneg _).trans (hM x))⟩

/-- A finite sum of bounded functions is bounded. -/
theorem exists_abs_sum_le_of_bounded {ι : Type*} [Fintype ι] {f : ι → Vec d → ℝ}
    (hf : ∀ i, ∃ M, ∀ x, |f i x| ≤ M) :
    ∃ K, ∀ x, |∑ i, f i x| ≤ K := by
  choose M hM using hf
  exact ⟨∑ i, M i, fun x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hM i x)⟩

/-- A smooth compactly supported function is bounded. -/
theorem exists_abs_le_of_isSmoothCompact {f : Vec d → ℝ} (hf : IsSmoothCompact f) :
    ∃ M, ∀ y, |f y| ≤ M := by
  obtain ⟨M, hM⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2
  exact ⟨M, fun y => by simpa [Real.norm_eq_abs] using hM y⟩

/-- The heat flow of a smooth compactly supported function is continuous at `t > 0`. -/
theorem continuous_heatSmooth_of_isSmoothCompact {t : ℝ} (ht : 0 < t) {f : Vec d → ℝ}
    (hf : IsSmoothCompact f) : Continuous (heatSmooth t f) :=
  (differentiable_kconv (integrable_euclideanHeatKernel ht).locallyIntegrable hf).continuous

/-- The heat flow of a smooth compactly supported function is bounded, uniformly in `t > 0`. -/
theorem exists_abs_heatSmooth_le {f : Vec d → ℝ} (hf : IsSmoothCompact f) :
    ∃ M, 0 ≤ M ∧ ∀ t, 0 < t → ∀ x, |heatSmooth t f x| ≤ M := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_isSmoothCompact hf
  exact ⟨M, (abs_nonneg _).trans (hM 0), fun t ht => abs_heatSmooth_le_of_abs_le ht hM⟩

/-! ## The weighted energy and the cross term -/

/-- The weighted energy `∫ Ψ̃_R |∇w(t)|²` of the heat flow `w(t) = Φ(t) ∗ ψ`, written with
`∂ⱼ w(t) = Φ(t) ∗ ∂ⱼψ` (proof of Lemma 4.19, Section 4.4). -/
def weightedHeatEnergy (R t : ℝ) (ψ : Vec d → ℝ) : ℝ :=
  ∫ x, smoothExpMask d R x * ∑ j, heatSmooth t (coordinateDerivative j ψ) x ^ 2

/-- The cross term `∫ w(t) ∇Ψ̃_R · ∇w(t)` of the weighted energy identity (proof of Lemma 4.19,
Section 4.4). -/
def weightedHeatCross (R t : ℝ) (ψ : Vec d → ℝ) : ℝ :=
  ∫ x, heatSmooth t ψ x *
    ∑ j, coordinateDerivative j (smoothExpMask d R) x * heatSmooth t (coordinateDerivative j ψ) x

section TestFunction

variable {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)

include hψ hcψ

/-- Integrability of `Ψ̃_R w(t)²`, `t > 0`. -/
theorem integrable_smoothExpMask_mul_heatSmooth_sq {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    Integrable (fun x => smoothExpMask d R x * heatSmooth t ψ x ^ 2) := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  obtain ⟨M, -, hM⟩ := exists_abs_heatSmooth_le hs
  refine integrable_mul_of_bounded (integrable_smoothExpMask hR)
    ((continuous_heatSmooth_of_isSmoothCompact ht hs).pow 2) ?_
  simp_rw [sq]
  exact exists_abs_mul_le_of_bounded ⟨M, hM t ht⟩ ⟨M, hM t ht⟩

/-- Integrability of `Ψ̃_R ψ²`. -/
theorem integrable_smoothExpMask_mul_sq {R : ℝ} (hR : 0 < R) :
    Integrable (fun x => smoothExpMask d R x * ψ x ^ 2) := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  obtain ⟨M, hM⟩ := exists_abs_le_of_isSmoothCompact hs
  refine integrable_mul_of_bounded (integrable_smoothExpMask hR) (hψ.continuous.pow 2) ?_
  simp_rw [sq]
  exact exists_abs_mul_le_of_bounded ⟨M, hM⟩ ⟨M, hM⟩

/-- Integrability of `Ψ̃_R w(t) Δw(t)`, `t > 0`. -/
theorem integrable_smoothExpMask_mul_heatSmooth_mul_coordLaplacian {R t : ℝ} (hR : 0 < R)
    (ht : 0 < t) :
    Integrable (fun x => smoothExpMask d R x *
      (heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x)) := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  have hΔ : IsSmoothCompact (coordLaplacian ψ) :=
    ⟨contDiff_coordLaplacian hψ, hasCompactSupport_coordLaplacian hcψ⟩
  obtain ⟨M, -, hM⟩ := exists_abs_heatSmooth_le hs
  obtain ⟨N, -, hN⟩ := exists_abs_heatSmooth_le hΔ
  exact integrable_mul_of_bounded (integrable_smoothExpMask hR)
    ((continuous_heatSmooth_of_isSmoothCompact ht hs).mul
      (continuous_heatSmooth_of_isSmoothCompact ht hΔ))
    (exists_abs_mul_le_of_bounded ⟨M, hM t ht⟩ ⟨N, hN t ht⟩)

/-- Integrability of the integrand `Ψ̃_R |∇w(t)|²` of the weighted energy, `t > 0`. -/
theorem integrable_smoothExpMask_mul_sum_heatSmooth_sq {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    Integrable (fun x => smoothExpMask d R x *
      ∑ j, heatSmooth t (coordinateDerivative j ψ) x ^ 2) := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  refine integrable_mul_of_bounded (integrable_smoothExpMask hR)
    (continuous_finsetSum _ fun j _ =>
      (continuous_heatSmooth_of_isSmoothCompact ht (hs.coordinateDerivative j)).pow 2)
    (exists_abs_sum_le_of_bounded fun j => ?_)
  obtain ⟨M, -, hM⟩ := exists_abs_heatSmooth_le (hs.coordinateDerivative j)
  simp_rw [sq]
  exact exists_abs_mul_le_of_bounded ⟨M, hM t ht⟩ ⟨M, hM t ht⟩

/-- Integrability of the integrand `w(t) ∇Ψ̃_R · ∇w(t)` of the cross term, `t > 0`. -/
theorem integrable_heatSmooth_mul_sum_coordinateDerivative_smoothExpMask {R t : ℝ} (hR : 0 < R)
    (ht : 0 < t) :
    Integrable (fun x => heatSmooth t ψ x * ∑ j, coordinateDerivative j (smoothExpMask d R) x *
      heatSmooth t (coordinateDerivative j ψ) x) := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  obtain ⟨M, -, hM⟩ := exists_abs_heatSmooth_le hs
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun j _ => ?_
  obtain ⟨N, -, hN⟩ := exists_abs_heatSmooth_le (hs.coordinateDerivative j)
  have h := integrable_mul_of_bounded (integrable_coordinateDerivative_smoothExpMask hR j)
    ((continuous_heatSmooth_of_isSmoothCompact ht hs).mul
      (continuous_heatSmooth_of_isSmoothCompact ht (hs.coordinateDerivative j)))
    (exists_abs_mul_le_of_bounded ⟨M, hM t ht⟩ ⟨N, hN t ht⟩)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]
  ring

/-- **Weighted integration by parts** (proof of Lemma 4.19, Section 4.4):
`∫ Ψ̃_R w Δw = -∫ Ψ̃_R |∇w|² - ∫ w ∇Ψ̃_R · ∇w` for `w = Φ(t) ∗ ψ`, `t > 0`. -/
theorem integral_smoothExpMask_mul_heatSmooth_mul_coordLaplacian {R t : ℝ} (hR : 0 < R)
    (ht : 0 < t) :
    ∫ x, smoothExpMask d R x * (heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x) =
      -weightedHeatEnergy R t ψ - weightedHeatCross R t ψ := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  have hloc : LocallyIntegrable (euclideanHeatKernel (d := d) t) volume :=
    (integrable_euclideanHeatKernel ht).locallyIntegrable
  have hΨ := contDiff_smoothExpMask (d := d) hR
  have hΨi := integrable_smoothExpMask (d := d) hR
  have hD1 : ∀ j, IsSmoothCompact (coordinateDerivative j ψ) := hs.coordinateDerivative
  have hD2 : ∀ j, IsSmoothCompact (coordinateDerivative j (coordinateDerivative j ψ)) :=
    fun j => (hD1 j).coordinateDerivative j
  have hcont : ∀ f : Vec d → ℝ, IsSmoothCompact f → Continuous (heatSmooth t f) :=
    fun f hf => continuous_heatSmooth_of_isSmoothCompact ht hf
  have hbdd : ∀ f : Vec d → ℝ, IsSmoothCompact f → ∃ M, ∀ x, |heatSmooth t f x| ≤ M :=
    fun f hf => by
      obtain ⟨M, -, hM⟩ := exists_abs_heatSmooth_le hf
      exact ⟨M, hM t ht⟩
  have hsum : ∀ x, heatSmooth t (coordLaplacian ψ) x =
      ∑ j, heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x := fun x =>
    heatSmooth_finsetSum Finset.univ (fun j _ => ⟨(hD2 j).1.continuous, (hD2 j).2⟩) x
  -- the integration by parts in the direction `eⱼ`
  have hj : ∀ j, ∫ x, smoothExpMask d R x * (heatSmooth t ψ x *
        heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x) =
      -(∫ x, smoothExpMask d R x * heatSmooth t (coordinateDerivative j ψ) x ^ 2) -
        ∫ x, heatSmooth t ψ x * (coordinateDerivative j (smoothExpMask d R) x *
          heatSmooth t (coordinateDerivative j ψ) x) := by
    intro j
    have hfd : ∀ x, fderiv ℝ (fun y => smoothExpMask d R y * heatSmooth t ψ y) x (unitVector j) =
        smoothExpMask d R x * heatSmooth t (coordinateDerivative j ψ) x +
          heatSmooth t ψ x * coordinateDerivative j (smoothExpMask d R) x := by
      intro x
      have hΨd : DifferentiableAt ℝ (smoothExpMask d R) x :=
        (hΨ.differentiable (by simp)).differentiableAt
      have hwd : DifferentiableAt ℝ (heatSmooth t ψ) x := differentiable_kconv hloc hs x
      have hprod : HasFDerivAt (fun y => smoothExpMask d R y * heatSmooth t ψ y)
          (smoothExpMask d R x • fderiv ℝ (heatSmooth t ψ) x +
            heatSmooth t ψ x • fderiv ℝ (smoothExpMask d R) x) x :=
        hΨd.hasFDerivAt.mul hwd.hasFDerivAt
      rw [hprod.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have h1 : fderiv ℝ (heatSmooth t ψ) x (unitVector j) =
          heatSmooth t (coordinateDerivative j ψ) x :=
        congrFun (coordinateDerivative_heatSmooth ht hψ hcψ j) x
      have h2 : fderiv ℝ (smoothExpMask d R) x (unitVector j) =
          coordinateDerivative j (smoothExpMask d R) x := rfl
      rw [h1, h2]
    have hgd : ∀ x, fderiv ℝ (heatSmooth t (coordinateDerivative j ψ)) x (unitVector j) =
        heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x := fun x =>
      congrFun (coordinateDerivative_heatSmooth ht (hD1 j).1 (hD1 j).2 j) x
    have I1 : Integrable (fun x =>
        smoothExpMask d R x * heatSmooth t (coordinateDerivative j ψ) x ^ 2) := by
      refine integrable_mul_of_bounded hΨi ((hcont _ (hD1 j)).pow 2) ?_
      simp_rw [sq]
      exact exists_abs_mul_le_of_bounded (hbdd _ (hD1 j)) (hbdd _ (hD1 j))
    have I2 : Integrable (fun x => heatSmooth t ψ x *
        (coordinateDerivative j (smoothExpMask d R) x *
        heatSmooth t (coordinateDerivative j ψ) x)) := by
      have h := integrable_mul_of_bounded (integrable_coordinateDerivative_smoothExpMask hR j)
        ((hcont _ hs).mul (hcont _ (hD1 j)))
        (exists_abs_mul_le_of_bounded (hbdd _ hs) (hbdd _ (hD1 j)))
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]
      ring
    have I3 : Integrable (fun x => smoothExpMask d R x * (heatSmooth t ψ x *
        heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x)) :=
      integrable_mul_of_bounded hΨi ((hcont _ hs).mul (hcont _ (hD2 j)))
        (exists_abs_mul_le_of_bounded (hbdd _ hs) (hbdd _ (hD2 j)))
    have I4 : Integrable (fun x => smoothExpMask d R x * (heatSmooth t ψ x *
        heatSmooth t (coordinateDerivative j ψ) x)) :=
      integrable_mul_of_bounded hΨi ((hcont _ hs).mul (hcont _ (hD1 j)))
        (exists_abs_mul_le_of_bounded (hbdd _ hs) (hbdd _ (hD1 j)))
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => smoothExpMask d R y * heatSmooth t ψ y)
      (g := heatSmooth t (coordinateDerivative j ψ)) (v := unitVector j)
      (by
        simp only [hfd]
        refine (I1.add I2).congr (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply]
        ring)
      (by
        simp only [hgd]
        refine I3.congr (Eventually.of_forall fun x => ?_)
        simp only
        ring)
      (by
        refine I4.congr (Eventually.of_forall fun x => ?_)
        simp only
        ring)
      (fun x _ => (((hΨ.differentiable (by simp)) x).mul (differentiable_kconv hloc hs x)))
      (fun x _ => differentiable_kconv hloc (hD1 j) x)
    simp only [hfd, hgd] at hibp
    have hl : (fun x => smoothExpMask d R x * (heatSmooth t ψ x *
        heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x)) =
        fun x => smoothExpMask d R x * heatSmooth t ψ x *
          heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x := by
      funext x
      ring
    have hr : (fun x => (smoothExpMask d R x * heatSmooth t (coordinateDerivative j ψ) x +
          heatSmooth t ψ x * coordinateDerivative j (smoothExpMask d R) x) *
          heatSmooth t (coordinateDerivative j ψ) x) =
        fun x => smoothExpMask d R x * heatSmooth t (coordinateDerivative j ψ) x ^ 2 +
          heatSmooth t ψ x * (coordinateDerivative j (smoothExpMask d R) x *
            heatSmooth t (coordinateDerivative j ψ) x) := by
      funext x
      ring
    rw [hl, hibp, hr, integral_add I1 I2]
    ring
  -- summing over the directions
  have hI3 : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (fun x => smoothExpMask d R x *
      (heatSmooth t ψ x * heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x)) :=
    fun j _ => integrable_mul_of_bounded hΨi ((hcont _ hs).mul (hcont _ (hD2 j)))
      (exists_abs_mul_le_of_bounded (hbdd _ hs) (hbdd _ (hD2 j)))
  have hE : weightedHeatEnergy R t ψ =
      ∑ j, ∫ x, smoothExpMask d R x * heatSmooth t (coordinateDerivative j ψ) x ^ 2 := by
    unfold weightedHeatEnergy
    simp_rw [Finset.mul_sum]
    refine integral_finsetSum _ fun j _ => ?_
    refine integrable_mul_of_bounded hΨi ((hcont _ (hD1 j)).pow 2) ?_
    simp_rw [sq]
    exact exists_abs_mul_le_of_bounded (hbdd _ (hD1 j)) (hbdd _ (hD1 j))
  have hC : weightedHeatCross R t ψ =
      ∑ j, ∫ x, heatSmooth t ψ x * (coordinateDerivative j (smoothExpMask d R) x *
          heatSmooth t (coordinateDerivative j ψ) x) := by
    unfold weightedHeatCross
    simp_rw [Finset.mul_sum]
    refine integral_finsetSum _ fun j _ => ?_
    have h := integrable_mul_of_bounded (integrable_coordinateDerivative_smoothExpMask hR j)
      ((hcont _ hs).mul (hcont _ (hD1 j)))
      (exists_abs_mul_le_of_bounded (hbdd _ hs) (hbdd _ (hD1 j)))
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  simp_rw [hsum, Finset.mul_sum]
  rw [integral_finsetSum _ hI3, hE, hC]
  simp_rw [hj]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- The integrand `Ψ̃_R · 2 w Δw` of the weighted energy identity is integrable on
`(a, b] × ℝ^d`, `0 ≤ a`. -/
theorem integrable_smoothExpMask_mul_heatSmooth_mul_coordLaplacian_prod {R a b : ℝ} (hR : 0 < R)
    (ha : 0 ≤ a) :
    Integrable (Function.uncurry fun (t : ℝ) (x : Vec d) =>
      smoothExpMask d R x * (2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x))
      ((volume.restrict (Ioc a b)).prod volume) := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  have hΔ : IsSmoothCompact (coordLaplacian ψ) :=
    ⟨contDiff_coordLaplacian hψ, hasCompactSupport_coordLaplacian hcψ⟩
  obtain ⟨M, hM0, hM⟩ := exists_abs_heatSmooth_le hs
  obtain ⟨N, hN0, hN⟩ := exists_abs_heatSmooth_le hΔ
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hdom : Integrable (fun p : ℝ × Vec d => (2 * M * N) * smoothExpMask d R p.2)
      ((volume.restrict (Ioc a b)).prod volume) :=
    (integrable_const _).mul_prod (integrable_smoothExpMask hR)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (x : Vec d) =>
      smoothExpMask d R x * (2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x))
      ((volume.restrict (Ioc a b)).prod volume) := by
    have h0 : StronglyMeasurable (fun p : ℝ × Vec d => smoothExpMask d R p.2) :=
      ((continuous_smoothExpMask R).comp continuous_snd).stronglyMeasurable
    have h1 := (stronglyMeasurable_heatSmooth_uncurry hψ.continuous.measurable).comp_measurable
      measurable_swap
    have h2 := (stronglyMeasurable_heatSmooth_uncurry hΔ.1.continuous.measurable).comp_measurable
      measurable_swap
    exact (h0.mul ((h1.const_mul 2).mul h2)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  have hprod : (volume.restrict (Ioc a b)).prod (volume : Measure (Vec d)) =
      ((volume : Measure ℝ).prod (volume : Measure (Vec d))).restrict (Ioc a b ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  have ht0 : 0 < p.1 := ha.trans_lt hp.1.1
  have h1 := hM p.1 ht0 p.2
  have h2 := hN p.1 ht0 p.2
  have hΨ0 := (smoothExpMask_pos hR p.2).le
  simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_two, abs_of_nonneg hΨ0]
  calc smoothExpMask d R p.2 * (2 * |heatSmooth p.1 ψ p.2| *
        |heatSmooth p.1 (coordLaplacian ψ) p.2|)
      ≤ smoothExpMask d R p.2 * (2 * M * N) := by gcongr
    _ = _ := by ring

/-- The weighted energy plus the cross term is integrable on `(a, b]`, `0 ≤ a`. -/
theorem integrableOn_weightedHeatEnergy_add_cross {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    IntegrableOn (fun t => weightedHeatEnergy R t ψ + weightedHeatCross R t ψ) (Ioc a b) := by
  have h := ((integrable_smoothExpMask_mul_heatSmooth_mul_coordLaplacian_prod hψ hcψ
    (b := b) hR ha).integral_prod_left).const_mul (-1 / 2)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Function.uncurry_apply_pair]
  have heq : ∀ x, smoothExpMask d R x * (2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x)
      = 2 * (smoothExpMask d R x * (heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x)) :=
    fun x => by ring
  simp_rw [heq]
  rw [integral_const_mul,
    integral_smoothExpMask_mul_heatSmooth_mul_coordLaplacian hψ hcψ hR (ha.trans_lt ht.1)]
  ring

/-- Fubini's theorem for the weighted energy identity: for `0 ≤ a ≤ b`,
`∫ Ψ̃_R ∫_a^b 2 w Δw dt = -2 ∫_a^b (∫ Ψ̃_R |∇w|² + ∫ w ∇Ψ̃_R · ∇w) dt`. -/
theorem integral_smoothExpMask_mul_integral_eq {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ∫ x, smoothExpMask d R x *
        ∫ t in a..b, 2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x =
      -2 * ∫ t in a..b, (weightedHeatEnergy R t ψ + weightedHeatCross R t ψ) := by
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
  rw [← integral_integral_swap
    (integrable_smoothExpMask_mul_heatSmooth_mul_coordLaplacian_prod hψ hcψ hR ha)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have heq : ∀ x, smoothExpMask d R x * (2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x)
      = 2 * (smoothExpMask d R x * (heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x)) :=
    fun x => by ring
  simp_rw [heq]
  rw [integral_const_mul,
    integral_smoothExpMask_mul_heatSmooth_mul_coordLaplacian hψ hcψ hR (ha.trans_lt ht.1)]
  ring

/-- **The weighted energy identity** (proof of Lemma 4.19, Section 4.4): for `0 < a ≤ b`,
`∫ Ψ̃_R w(b)² - ∫ Ψ̃_R w(a)² = -2 ∫_a^b (∫ Ψ̃_R |∇w(t)|² + ∫ w(t) ∇Ψ̃_R · ∇w(t)) dt`. -/
theorem integral_smoothExpMask_mul_heatSmooth_sq_sub_eq {R a b : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hab : a ≤ b) :
    (∫ x, smoothExpMask d R x * heatSmooth b ψ x ^ 2) -
        ∫ x, smoothExpMask d R x * heatSmooth a ψ x ^ 2 =
      -2 * ∫ t in a..b, (weightedHeatEnergy R t ψ + weightedHeatCross R t ψ) := by
  rw [← integral_sub (integrable_smoothExpMask_mul_heatSmooth_sq hψ hcψ hR (ha.trans_le hab))
    (integrable_smoothExpMask_mul_heatSmooth_sq hψ hcψ hR ha),
    ← integral_smoothExpMask_mul_integral_eq hψ hcψ hR ha.le hab]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← mul_sub, heatSmooth_sq_sub_eq_integral hψ hcψ ha hab]

/-- **The heat equation integrated in time from `0`** at a point: for `b > 0`,
`w(b)² - ψ² = ∫_0^b 2 w Δw`, from `w(a) → ψ` as `a → 0⁺` (`tendsto_heatSmooth_zero`). -/
theorem heatSmooth_sq_sub_sq_eq_integral {b : ℝ} (hb : 0 < b) (x : Vec d) :
    heatSmooth b ψ x ^ 2 - ψ x ^ 2 =
      ∫ t in (0 : ℝ)..b, 2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  have hΔ : IsSmoothCompact (coordLaplacian ψ) :=
    ⟨contDiff_coordLaplacian hψ, hasCompactSupport_coordLaplacian hcψ⟩
  obtain ⟨M, hM0, hM⟩ := exists_abs_heatSmooth_le hs
  obtain ⟨N, hN0, hN⟩ := exists_abs_heatSmooth_le hΔ
  set g : ℝ → ℝ := fun t => 2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x with hg
  have hgc : ContinuousOn g (Ioi 0) := fun t ht =>
    (((hasDerivAt_heatSmooth ht hψ hcψ x).continuousAt.const_mul 2).mul
      (hasDerivAt_heatSmooth ht hΔ.1 hΔ.2 x).continuousAt).continuousWithinAt
  have hgi : IntegrableOn g (uIcc 0 b) := by
    rw [uIcc_of_le hb.le, integrableOn_Icc_iff_integrableOn_Ioc]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) b)) := by
      rw [isFiniteMeasure_restrict, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    refine (integrable_const (2 * M * N)).mono'
      ((hgc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hg, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      have h1 := hM t ht.1 x
      have h2 := hN t ht.1 x
      gcongr
  have hF := (intervalIntegral.continuousOn_primitive_interval_left hgi).continuousWithinAt
    (left_mem_uIcc (a := (0 : ℝ)) (b := b))
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[uIcc 0 b] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hb, uIcc_of_le hb.le]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hlim1 : Tendsto (fun a => ∫ t in a..b, g t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..b, g t)) :=
    hF.tendsto.mono_left hle
  have hlim2 : Tendsto (fun a => ∫ t in a..b, g t) (𝓝[>] 0)
      (𝓝 (heatSmooth b ψ x ^ 2 - ψ x ^ 2)) := by
    have h := ((tendsto_heatSmooth_zero hψ.continuous hcψ x).pow 2).const_sub
      (heatSmooth b ψ x ^ 2)
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with a ha
    exact heatSmooth_sq_sub_eq_integral hψ hcψ ha.1 ha.2.le x
  exact tendsto_nhds_unique hlim2 hlim1

/-- **The limit `a → 0⁺`** (proof of Lemma 4.19, Section 4.4): `∫ Ψ̃_R w(a)² → ∫ Ψ̃_R ψ²`, by
dominated convergence with the domination `Ψ̃_R w(a)² ≤ (sup |ψ|)² Ψ̃_R`. -/
theorem tendsto_integral_smoothExpMask_mul_heatSmooth_sq {R : ℝ} (hR : 0 < R) :
    Tendsto (fun a => ∫ x, smoothExpMask d R x * heatSmooth a ψ x ^ 2) (𝓝[>] 0)
      (𝓝 (∫ x, smoothExpMask d R x * ψ x ^ 2)) := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  obtain ⟨M, hM0, hM⟩ := exists_abs_heatSmooth_le hs
  refine tendsto_integral_filter_of_dominated_convergence (fun x => M ^ 2 * smoothExpMask d R x)
    ?_ ?_ ((integrable_smoothExpMask hR).const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (integrable_smoothExpMask_mul_heatSmooth_sq hψ hcψ hR ha).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    refine Eventually.of_forall fun x => ?_
    have hΨ0 := (smoothExpMask_pos hR x).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hΨ0, abs_pow, mul_comm (M ^ 2)]
    gcongr
    exact hM a ha x
  · refine Eventually.of_forall fun x => ?_
    exact ((tendsto_heatSmooth_zero hψ.continuous hcψ x).pow 2).const_mul _

/-- **The weighted energy identity from time `0`** (proof of Lemma 4.19, Section 4.4): for `b > 0`,
`∫ Ψ̃_R ψ² = ∫ Ψ̃_R w(b)² + 2 ∫_0^b (∫ Ψ̃_R |∇w(t)|² + ∫ w(t) ∇Ψ̃_R · ∇w(t)) dt`, the time
integrand being integrable on `(0, b]` (`integrableOn_weightedHeatEnergy_add_cross`). -/
theorem integral_smoothExpMask_mul_sq_eq {R b : ℝ} (hR : 0 < R) (hb : 0 < b) :
    ∫ x, smoothExpMask d R x * ψ x ^ 2 =
      (∫ x, smoothExpMask d R x * heatSmooth b ψ x ^ 2) +
        2 * ∫ t in (0 : ℝ)..b, (weightedHeatEnergy R t ψ + weightedHeatCross R t ψ) := by
  have h : (∫ x, smoothExpMask d R x * heatSmooth b ψ x ^ 2) -
        ∫ x, smoothExpMask d R x * ψ x ^ 2 =
      -2 * ∫ t in (0 : ℝ)..b, (weightedHeatEnergy R t ψ + weightedHeatCross R t ψ) := by
    rw [← integral_sub (integrable_smoothExpMask_mul_heatSmooth_sq hψ hcψ hR hb)
      (integrable_smoothExpMask_mul_sq hψ hcψ hR),
      ← integral_smoothExpMask_mul_integral_eq hψ hcψ hR le_rfl hb.le]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← mul_sub, heatSmooth_sq_sub_sq_eq_integral hψ hcψ hb x]
  linarith

end TestFunction

end QSH
