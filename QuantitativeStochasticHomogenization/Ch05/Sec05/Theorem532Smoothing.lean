import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Ball
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Duality
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Annulus
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatDualityEndpoint
import QuantitativeStochasticHomogenization.AppD.FractionalHardy

/-!
# Theorem 5.32, the heat-smoothing estimate

Armstrong–Kuusi–Mourrat, proof of Theorem 5.32 (p. 238): the embedding
`H^{-m}_loc → H^{-γ}_loc` (`γ > m`) is compact.

Filled gap: the print uses the compactness of H^{−γ′}_loc → H^{−γ}_loc (p. 238) without
proof or citation; standard argument, reconstructed (T32-c with T32-d): heat smoothing with a
cutoff and (B.4) duality; at the fractional order, the heat rate from the ℝ^d Gagliardo seminorm,
the zero extension from B_R at order s = (γ − m)/4 < 1/4 (the library fractional Hardy inequality
on B₁, `fractionalSeminorm_rpow_le_of_test_of_lt_one`, moved to B_R by the B.4 scaling laws), and
the lowering [f]_{s,B_R} ⩽ C(R, s, θ)[f]_{θ,B_R}; no deviation row.

Its first half (plan §8 (5), pieces draft `heatSmoothing_pairing_statement`): for a cutoff `χ`
(`= 1` on `B_{R+1/2}`, supported in `B_{R+1}`) and a test field `G` of `B_R`, `G' = χ (Φ_ρ ∗ G)`
is a test field and `|⟨u, G - G'⟩| ≤ C ρ^κ ‖u‖_{H^{-m}(B_{R+1})} ‖G‖_{H^γ(B_R)}`
(`heatSmoothing_pairing`).

* The reduction (`exists_heatSmoothing_pairing_le`): `G - G' = χ (G - Φ_ρ ∗ G)` componentwise,
  duality for (B.4) at the integer order `m`, and the Leibniz rule for the cutoff
  (`exists_wkpNorm_cutoff_mul_le`) leave `‖∂_l (G_i - Φ_ρ ∗ G_i)‖_{L²(ℝ^d)}`, `|l| ≤ m`.
* `γ ≥ m + 1` (`heatSmoothing_pairing_of_succ_le`, `κ = 1`): derivatives commute with the heat
  smoothing and `‖f - Φ_ρ ∗ f‖_{L²} ≤ C ρ ‖∇f‖_{L²}` (Jensen, the translation estimate, the second
  moment of the heat kernel); `‖G_i‖_{W^{m+1,2}(ℝ^d)} = ‖G_i‖_{W^{m+1,2}(B_R)} ≤ ‖G_i‖_{H^γ(B_R)}`.
* `m < γ < m + 1` (`heatSmoothing_pairing_of_lt_succ`, `κ = s = (γ - m)/4`): orders `< m` as
  above with `ρ ≤ ρ^s`; at order `m`, `‖f - Φ_ρ ∗ f‖_{L²} ≤ C ρ^s [f]_{W^{s,2}(ℝ^d)}` (Jensen and
  `|y|^{d+2s} Φ(t, y) ≤ C t^s`), the zero extension `[f]_{W^{s,2}(ℝ^d)} ≲ ‖f‖_{L²(B_R)} +
  [f]_{W^{s,2}(B_R)}` for `2s < 1` (`fractionalSeminorm_rpow_le_of_test_of_lt_one` on `B₁`, moved
  to `B_R` by dilation), and `[f]_{W^{s,2}(B_R)} ≲ [f]_{W^{γ-m,2}(B_R)}`.

The definition `vecSobolevTestNormOn` and the statement `heatSmoothing_pairing_statement` repeat
the pieces draft verbatim.
-/

open MeasureTheory Filter
open scoped ENNReal Distributions ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## From the pieces draft (verbatim) -/

/-- The norm of `H^γ(U; ℝ^d)` of a test vector field: the sum over the components of
Definition B.4's test norm `sobolevTestNormOn γ 2' U` (`2' = (2 : ℝ≥0∞).conjExponent`), the norm
dual to the maximum over the components in `negSobolevBallNorm`. -/
def vecSobolevTestNormOn (γ : ℝ) (U : Set (Vec d)) (G : Vec d → Vec d) : ℝ≥0∞ :=
  ∑ i : Fin d, sobolevTestNormOn γ (2 : ℝ≥0∞).conjExponent U (fun x => G x i)

/-- **Heat smoothing** (plan §8 (5), (D.2)/(D.5) at `p = 2`): for a cutoff `χ` (`= 1` on
`B_{R+1/2}`, supported in `B_{R+1}`) and a test field `G` of `B_R`, the field
`G' = χ (Φ_ρ ∗ G)` is a test field and `|⟨u, G - G'⟩| ≤ C ρ^κ ‖u‖_{H^{-m}(B_{R+1})} ‖G‖_{H^γ(B_R)}`,
`ρ ∈ (0, 1]`, for some `κ > 0` (`Φ_ρ = heatKernel · ρ`, the mask (4.1)). -/
def heatSmoothing_pairing_statement (d : ℕ) : Prop :=
  ∀ (m : ℕ) (γ R : ℝ), (m : ℝ) < γ → 0 < R →
  ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    tsupport χ ⊆ QSH.ball (0 : Vec d) (R + 1) →
    (∀ x ∈ QSH.ball (0 : Vec d) (R + 1 / 2), χ x = 1) →
  ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ∀ G : TestVecField d, tsupport (G : Vec d → Vec d) ⊆ QSH.ball (0 : Vec d) R →
    ∃ G' : TestVecField d, (∀ y, G' y = χ y • ∫ z, heatKernel z ρ y • G z) ∧
      ∀ u : TestVecField d →ₗ[ℝ] ℝ,
        ENNReal.ofReal |u G - u G'| ≤
          ENNReal.ofReal (C * ρ ^ κ) * negSobolevBallNorm m (R + 1) u *
            vecSobolevTestNormOn γ (QSH.ball (0 : Vec d) R) (G : Vec d → Vec d)

/-! ## The heat smoothing rate in `L²` -/

/-- The second moment of the heat kernel, pointwise: `|y|² Φ(t, y) ≤ 8 · 2^{d/2} t Φ(2t, y)`. -/
theorem euclideanSq_mul_euclideanHeatKernel_le {t : ℝ} (ht : 0 < t) (y : Vec d) :
    euclideanSq y * euclideanHeatKernel t y ≤
      8 * 2 ^ ((d : ℝ) / 2) * t * euclideanHeatKernel (2 * t) y := by
  have h2 : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) =
      2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) := by
    have e : (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) =
        2 ^ (-(d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
      rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring]
      exact Real.mul_rpow (by norm_num) (by positivity)
    rw [e, ← mul_assoc, ← Real.rpow_add (by norm_num),
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  set s := euclideanSq y / (8 * t) with hs
  have hs0 : 0 ≤ s := div_nonneg (euclideanSq_nonneg y) (by positivity)
  have he : Real.exp (-(euclideanSq y) / (4 * t)) = Real.exp (-s) * Real.exp (-s) := by
    rw [← Real.exp_add, hs]
    congr 1
    field_simp
    ring
  have he2 : Real.exp (-(euclideanSq y) / (4 * (2 * t))) = Real.exp (-s) := by
    rw [hs]
    congr 1
    field_simp
    ring
  have hsy : euclideanSq y = 8 * t * s := by
    rw [hs]
    field_simp
  have hexp : s * Real.exp (-s) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos s), one_mul]
    linarith [Real.add_one_le_exp s]
  unfold euclideanHeatKernel
  rw [h2, he, he2, hsy]
  have hA : 0 ≤ 8 * t * (2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
      Real.exp (-s)) := by positivity
  calc 8 * t * s * (2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        (Real.exp (-s) * Real.exp (-s)))
      = 8 * t * (2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
          Real.exp (-s)) * (s * Real.exp (-s)) := by ring
    _ ≤ 8 * t * (2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
          Real.exp (-s)) * 1 := mul_le_mul_of_nonneg_left hexp hA
    _ = _ := by ring

/-- Jensen in `L²(Φ(t))`: `∫ (f - Φ(t) ∗ f)² ≤ ∫∫ (f(x) - f(x - y))² Φ(t, y) dy dx`. -/
theorem lintegral_sq_sub_heatSmooth_le_lintegral {f : Vec d → ℝ} (hfcont : Continuous f)
    (hfc : HasCompactSupport f) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal ((f x - heatSmooth t f x) ^ 2) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f (x - y)) ^ 2 * euclideanHeatKernel t y) := by
  set Φ := euclideanHeatKernel (d := d) t with hΦ
  have hK : Integrable Φ := integrable_euclideanHeatKernel ht
  have hK0 : ∀ y, 0 ≤ Φ y := euclideanHeatKernel_nonneg ht.le
  have hKc : Continuous Φ := (contDiff_euclideanHeatKernel t).continuous
  obtain ⟨M, hM⟩ := hfcont.bounded_above_of_compact_support hfc
  have hdom : ∀ {g : Vec d → ℝ} {B : ℝ}, Continuous g → (∀ y, |g y| ≤ B) →
      Integrable fun y => g y * Φ y := by
    intro g B hg hB
    refine (hK.const_mul B).mono' (hg.mul hKc).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 y)]
    exact mul_le_mul_of_nonneg_right (hB y) (hK0 y)
  have hgm : ∀ x, Continuous fun y => f x - f (x - y) := fun x => by fun_prop
  have hgb : ∀ x y, |f x - f (x - y)| ≤ 2 * M := by
    intro x y
    have h1 := hM x
    have h2 := hM (x - y)
    rw [Real.norm_eq_abs] at h1 h2
    linarith [abs_sub (f x) (f (x - y))]
  refine lintegral_mono fun x => ?_
  have h2 : Integrable fun y => (f x - f (x - y)) ^ 2 * Φ y :=
    hdom ((hgm x).pow 2) (B := (2 * M) ^ 2) fun y => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb x y) 2
  have hi2 : Integrable fun y => Φ y * f (x - y) := by
    have h := hdom (g := fun y => f (x - y)) (B := M) (by fun_prop) fun y => by
      have := hM (x - y)
      rwa [Real.norm_eq_abs] at this
    simpa only [mul_comm] using h
  have hpt : f x - heatSmooth t f x = ∫ y, (f x - f (x - y)) * Φ y := by
    have e : (fun y => (f x - f (x - y)) * Φ y) = fun y => f x * Φ y - Φ y * f (x - y) := by
      funext y
      ring
    rw [heatSmooth_apply, e, integral_sub (hK.const_mul _) hi2, integral_const_mul,
      integral_euclideanHeatKernel ht, mul_one]
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal h2
    (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (hK0 y))]
  exact ENNReal.ofReal_le_ofReal (sq_integral_mul_le hK0 (integral_euclideanHeatKernel ht) hK
    (hdom (hgm x) (hgb x)) h2)

/-- **The heat smoothing rate**: `∫ (f - Φ(t) ∗ f)² ≤ 8 · 2^{d/2} t ∫ |∇f|²` (Jensen in
`L²(Φ(t))`, the translation estimate `integral_sq_sub_comp_sub_le`, the second moment). -/
theorem lintegral_sq_sub_heatSmooth_le {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal ((f x - heatSmooth t f x) ^ 2) ≤
      ENNReal.ofReal (8 * 2 ^ ((d : ℝ) / 2) * t * ∫ x, gradSq f x) := by
  set Φ := euclideanHeatKernel (d := d) t with hΦ
  set I := ∫ x, gradSq f x with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => gradSq_nonneg f x
  have hK0 : ∀ y, 0 ≤ Φ y := euclideanHeatKernel_nonneg ht.le
  have hKc : Continuous Φ := (contDiff_euclideanHeatKernel t).continuous
  have hfcont := hf.continuous
  have htr : ∀ y, ∫⁻ x, ENNReal.ofReal ((f x - f (x - y)) ^ 2) ≤
      ENNReal.ofReal (euclideanSq y * I) := by
    intro y
    have hc : Continuous fun x => (f x - f (x - y)) ^ 2 := by fun_prop
    have h1 : HasCompactSupport fun x => f (x - y) := by
      simpa [Function.comp_def] using hfc.comp_homeomorph (Homeomorph.subRight y)
    have hs : HasCompactSupport fun x => f x - f (x - y) := hfc.sub h1
    have hcs : HasCompactSupport fun x => (f x - f (x - y)) ^ 2 :=
      hs.comp_left (g := fun s : ℝ => s ^ 2) (by simp)
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hcs)
      (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_sq_sub_comp_sub_le hf hfc y)
  have hmeas : AEMeasurable (Function.uncurry fun x y =>
      ENNReal.ofReal ((f x - f (x - y)) ^ 2 * Φ y))
      ((volume : Measure (Vec d)).prod volume) := by
    have hc : Continuous fun p : Vec d × Vec d => (f p.1 - f (p.1 - p.2)) ^ 2 * Φ p.2 := by
      fun_prop
    exact (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
  have h2t : (0 : ℝ) < 2 * t := by positivity
  calc ∫⁻ x, ENNReal.ofReal ((f x - heatSmooth t f x) ^ 2)
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f (x - y)) ^ 2 * Φ y) :=
        lintegral_sq_sub_heatSmooth_le_lintegral hf.continuous hfc ht
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((f x - f (x - y)) ^ 2 * Φ y) :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ y, ENNReal.ofReal (Φ y) * ∫⁻ x, ENNReal.ofReal ((f x - f (x - y)) ^ 2) := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    _ ≤ ∫⁻ y, ENNReal.ofReal (Φ y) * ENNReal.ofReal (euclideanSq y * I) :=
        lintegral_mono fun y => by gcongr; exact htr y
    _ ≤ ∫⁻ y, ENNReal.ofReal (8 * 2 ^ ((d : ℝ) / 2) * t * I) *
          ENNReal.ofReal (euclideanHeatKernel (2 * t) y) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (hK0 y), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := euclideanSq_mul_euclideanHeatKernel_le ht y
        calc Φ y * (euclideanSq y * I) = (euclideanSq y * Φ y) * I := by ring
          _ ≤ (8 * 2 ^ ((d : ℝ) / 2) * t * euclideanHeatKernel (2 * t) y) * I :=
              mul_le_mul_of_nonneg_right this hI0
          _ = _ := by ring
    _ = ENNReal.ofReal (8 * 2 ^ ((d : ℝ) / 2) * t * I) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_euclideanHeatKernel h2t)
            (ae_of_all _ fun y => euclideanHeatKernel_nonneg h2t.le y),
          integral_euclideanHeatKernel h2t, ENNReal.ofReal_one, mul_one]

/-- `‖f‖²_{L²} = ∫ f²`. -/
theorem eLpNorm_two_rpow_two_eq_lintegral {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat,
    ← lintegral_rpow_enorm_eq_rpow_eLpNorm' two_pos]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_two, sq_abs]

/-- `∫ |∇f|² = Σⱼ ‖∂ⱼ f‖²_{L²}`. -/
theorem ofReal_integral_gradSq_eq {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    ENNReal.ofReal (∫ x, gradSq f x) =
      ∑ j : Fin d, eLpNorm (coordinateDerivative j f) 2 volume ^ (2 : ℝ) := by
  have hint : ∀ j : Fin d, Integrable fun x => coordinateDerivative j f x ^ 2 := by
    intro j
    have hc : Continuous fun x => coordinateDerivative j f x ^ 2 :=
      (continuous_coordinateDerivative hf j).pow 2
    have hcs0 : HasCompactSupport (coordinateDerivative j f) :=
      hfc.fderiv_apply (𝕜 := ℝ) (unitVector j)
    have hcs : HasCompactSupport fun x => coordinateDerivative j f x ^ 2 :=
      hcs0.comp_left (g := fun s : ℝ => s ^ 2) (by simp)
    exact hc.integrable_of_hasCompactSupport hcs
  have e : (fun x => gradSq f x) = fun x => ∑ j : Fin d, coordinateDerivative j f x ^ 2 := rfl
  rw [e, integral_finsetSum _ fun j _ => hint j,
    ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eLpNorm_two_rpow_two_eq_lintegral (continuous_coordinateDerivative hf j).aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal (hint j) (ae_of_all _ fun x => sq_nonneg _)]

/-- **The heat smoothing rate in `L²`**: `‖f - Φ_ρ ∗ f‖_{L²} ≤ c ρ Σⱼ ‖∂ⱼ f‖_{L²}`,
`c = (8 · 2^{d/2})^{1/2}`, `Φ_ρ = Φ(ρ², ·)`. -/
theorem eLpNorm_sub_heatSmooth_le {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {ρ : ℝ} (hρ : 0 < ρ) :
    eLpNorm (fun x => f x - heatSmooth (ρ ^ 2) f x) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (8 * 2 ^ ((d : ℝ) / 2)) * ρ) *
        ∑ j : Fin d, eLpNorm (coordinateDerivative j f) 2 volume := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hc0 : (0 : ℝ) ≤ 8 * 2 ^ ((d : ℝ) / 2) := by positivity
  have hm : AEStronglyMeasurable (fun x => f x - heatSmooth (ρ ^ 2) f x) volume :=
    (hf.continuous.sub (contDiff_heatSmooth hρ2 hf hfc).continuous).aestronglyMeasurable
  have h1 := lintegral_sq_sub_heatSmooth_le hf1 hfc hρ2
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_gradSq_eq hf1 hfc,
    ← eLpNorm_two_rpow_two_eq_lintegral hm] at h1
  rw [← ENNReal.rpow_le_rpow_iff (two_pos : (0 : ℝ) < 2)]
  refine h1.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two, mul_pow,
    Real.sq_sqrt hc0]
  simp only [ENNReal.rpow_two]
  gcongr
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => zero_le

/-- One derivative of order `≤ m` of `f - Φ_ρ ∗ f`:
`‖∂_l (f - Φ_ρ ∗ f)‖_{L²} ≤ c ρ d ‖f‖_{W^{m+1,2}(ℝ^d)}`, `c = (8 · 2^{d/2})^{1/2}`. -/
theorem eLpNorm_listDerivative_sub_heatSmooth_le {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (l : List (Fin d))
    (hl : l.length ≤ m) :
    eLpNorm (listDerivative l (fun x => f x - heatSmooth (ρ ^ 2) f x)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (8 * 2 ^ ((d : ℝ) / 2)) * ρ) *
        (d * wkpNorm Set.univ 2 (m + 1) (fun l => listDerivative l f)) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  obtain ⟨hls, hlc⟩ := foldr_coordinateDerivative_smooth hf hfc l
  have e : listDerivative l (fun x => f x - heatSmooth (ρ ^ 2) f x) =
      fun x => l.foldr coordinateDerivative f x -
        heatSmooth (ρ ^ 2) (l.foldr coordinateDerivative f) x := by
    rw [show listDerivative l (fun x => f x - heatSmooth (ρ ^ 2) f x) =
      l.foldr coordinateDerivative (fun x => f x - heatSmooth (ρ ^ 2) f x) from rfl,
      foldr_coordinateDerivative_sub hf (contDiff_heatSmooth hρ2 hf hfc),
      foldr_coordinateDerivative_heatSmooth hρ2 hf hfc]
  rw [e]
  refine (eLpNorm_sub_heatSmooth_le hls hlc hρ).trans ?_
  gcongr
  calc ∑ j : Fin d, eLpNorm (coordinateDerivative j (l.foldr coordinateDerivative f)) 2 volume
      ≤ ∑ _j : Fin d, wkpNorm Set.univ 2 (m + 1) (fun l => listDerivative l f) :=
        Finset.sum_le_sum fun j _ => by
          have h1 := eLpNorm_listDerivative_le_wkpNorm (m := m + 1) Set.univ f (j :: l)
            (by simp only [List.length_cons]; omega)
          rw [Measure.restrict_univ] at h1
          exact h1
    _ = d * wkpNorm Set.univ 2 (m + 1) (fun l => listDerivative l f) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-! ## The fractional case: the rate from a Gagliardo seminorm, the zero extension -/

/-- **The heat smoothing rate from a Gagliardo seminorm** (`s > 0`):
`∫ (f - Φ(t) ∗ f)² ≤ c t^s ∫∫ |f(x) - f(y)|² / |x - y|^{d+2s}` (Jensen in `L²(Φ(t))` and
`|y|^{d+2s} Φ(t, y) ≤ c t^s`). -/
theorem lintegral_sq_sub_heatSmooth_le_gagliardo {f : Vec d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal ((f x - heatSmooth t f x) ^ 2) ≤
      ENNReal.ofReal (WhiteNoise.heatFractionalConstant d (s * 2) * (t / 2) ^ s) *
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) /
          euclideanNorm (x - y) ^ ((d : ℝ) + s * 2)) := by
  have ht2 : 0 < t / 2 := by positivity
  have hk := fun z : Vec d =>
    WhiteNoise.euclideanNorm_rpow_mul_euclideanHeatKernel_le ht2 (β := s * 2) (by positivity) z
  simp only [show s * 2 / 2 = s by ring, show 2 * (t / 2) = t by ring] at hk
  have hc : 0 ≤ WhiteNoise.heatFractionalConstant d (s * 2) * (t / 2) ^ s :=
    (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (euclideanHeatKernel_nonneg ht.le _)).trans (hk 0)
  refine (lintegral_sq_sub_heatSmooth_le_lintegral hf hfc ht).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq ?_ (lintegral_sub_left_eq_self (μ := volume) (fun y =>
    ENNReal.ofReal (WhiteNoise.heatFractionalConstant d (s * 2) * (t / 2) ^ s) * ENNReal.ofReal
      (|f x - f y| ^ (2 : ℝ) / euclideanNorm (x - y) ^ ((d : ℝ) + s * 2))) x)
  refine lintegral_mono fun y => ?_
  simp only [sub_sub_cancel]
  rw [← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne y 0 with rfl | hy
  · rw [sub_zero, sub_self, abs_zero, Real.zero_rpow two_ne_zero, zero_div, mul_zero]
    simp
  have hr : 0 < euclideanNorm y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine Real.sqrt_pos.2 ?_
    exact lt_of_lt_of_le (mul_self_pos.2 hi) (Finset.single_le_sum (f := fun j => y j * y j)
      (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i))
  have hrp : 0 < euclideanNorm y ^ ((d : ℝ) + s * 2) := Real.rpow_pos_of_pos hr _
  rw [Real.rpow_two, sq_abs, mul_div_assoc', le_div_iff₀ hrp]
  calc (f x - f (x - y)) ^ 2 * euclideanHeatKernel t y * euclideanNorm y ^ ((d : ℝ) + s * 2)
      = (f x - f (x - y)) ^ 2 * (euclideanNorm y ^ ((d : ℝ) + s * 2) *
          euclideanHeatKernel t y) := by ring
    _ ≤ (f x - f (x - y)) ^ 2 * (WhiteNoise.heatFractionalConstant d (s * 2) * (t / 2) ^ s) :=
        mul_le_mul_of_nonneg_left (hk y) (sq_nonneg _)
    _ = _ := by ring

/-- `[f]²_{W^{α,2}(U)} = (1 - α) ∫_U ∫_U |f(x) - f(y)|² / |x - y|^{d+2α}`. -/
theorem fractionalSeminormOn_two_rpow_two (α : ℝ) (U : Set (Vec d)) (f : Vec d → ℝ) :
    fractionalSeminormOn α 2 U f ^ (2 : ℝ) = ENNReal.ofReal (1 - α) *
      ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) /
        euclideanNorm (x - y) ^ ((d : ℝ) + α * 2)) := by
  simp only [fractionalSeminormOn, ENNReal.ofNat_ne_top, ↓reduceIte]
  rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
  norm_num

/-- Lowering the order on `B_R`: for `0 < s ≤ θ < 1`,
`[f]²_{W^{s,2}(B_R)} ≤ (1 - s)/(1 - θ) (2R)^{2(θ-s)} [f]²_{W^{θ,2}(B_R)}`.
(step of the T32-c Filled gap; see `heatSmoothing_pairing`) -/
theorem fractionalSeminormOn_ball_rpow_two_le {s θ : ℝ} (hs : 0 < s) (hsθ : s ≤ θ)
    (hθ : θ < 1) {R : ℝ} (hR : 0 < R) (f : Vec d → ℝ) :
    fractionalSeminormOn s 2 (QSH.ball (0 : Vec d) R) f ^ (2 : ℝ) ≤
      ENNReal.ofReal ((1 - s) / (1 - θ) * (2 * R) ^ ((θ - s) * 2)) *
        fractionalSeminormOn θ 2 (QSH.ball (0 : Vec d) R) f ^ (2 : ℝ) := by
  set B := QSH.ball (0 : Vec d) R with hB
  set M := (2 * R) ^ ((θ - s) * 2) with hM
  have hM0 : 0 ≤ M := by positivity
  have hBm : MeasurableSet B := measurableSet_ball 0 R
  have hpt : ∀ x ∈ B, ∀ y ∈ B, ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) /
      euclideanNorm (x - y) ^ ((d : ℝ) + s * 2)) ≤ ENNReal.ofReal M *
        ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) / euclideanNorm (x - y) ^ ((d : ℝ) + θ * 2)) := by
    intro x hx y hy
    rw [← ENNReal.ofReal_mul hM0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrD : euclideanNorm (x - y) ≤ 2 * R := by
      have h1 := euclideanNorm_sub_le_sub_add x y 0
      have h2 : euclideanNorm (x - 0) < R := hx
      have h3 : euclideanNorm (y - 0) < R := hy
      rw [euclideanNorm_sub_comm 0 y] at h1
      linarith
    set r := euclideanNorm (x - y) with hr
    set a := |f x - f y| ^ (2 : ℝ) with ha
    have ha0 : 0 ≤ a := by positivity
    rcases (show 0 ≤ r from Real.sqrt_nonneg _).eq_or_lt with h0 | hr0
    · rw [← h0, Real.zero_rpow (by positivity), div_zero]
      positivity
    have hA : 0 < r ^ ((d : ℝ) + s * 2) := Real.rpow_pos_of_pos hr0 _
    have hB' : 0 < r ^ ((θ - s) * 2) := Real.rpow_pos_of_pos hr0 _
    have hsplit : r ^ ((d : ℝ) + θ * 2) = r ^ ((d : ℝ) + s * 2) * r ^ ((θ - s) * 2) := by
      rw [← Real.rpow_add hr0]
      ring_nf
    have hrM : r ^ ((θ - s) * 2) ≤ M := Real.rpow_le_rpow hr0.le hrD (by nlinarith)
    rw [hsplit]
    calc a / r ^ ((d : ℝ) + s * 2) = 1 * (a / r ^ ((d : ℝ) + s * 2)) := (one_mul _).symm
      _ ≤ M / r ^ ((θ - s) * 2) * (a / r ^ ((d : ℝ) + s * 2)) :=
          mul_le_mul_of_nonneg_right ((one_le_div hB').2 hrM) (div_nonneg ha0 hA.le)
      _ = M * (a / (r ^ ((d : ℝ) + s * 2) * r ^ ((θ - s) * 2))) := by
          rw [div_mul_div_comm, mul_div_assoc', mul_comm (r ^ ((θ - s) * 2))]
  have hI : (∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) /
      euclideanNorm (x - y) ^ ((d : ℝ) + s * 2))) ≤ ENNReal.ofReal M *
        ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) /
          euclideanNorm (x - y) ^ ((d : ℝ) + θ * 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hBm fun x hx => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' hBm fun y hy => hpt x hx y hy
  rw [fractionalSeminormOn_two_rpow_two, fractionalSeminormOn_two_rpow_two]
  calc ENNReal.ofReal (1 - s) * _ ≤ ENNReal.ofReal (1 - s) * (ENNReal.ofReal M * _) := by
        gcongr
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (p := 1 - s) (by linarith),
        ← ENNReal.ofReal_mul (p := (1 - s) / (1 - θ) * M)
          (mul_nonneg (div_nonneg (by linarith) (by linarith)) hM0),
        mul_right_comm ((1 - s) / (1 - θ)), div_mul_cancel₀ _ (by linarith : (1 - θ) ≠ 0)]

/-- **The zero extension at radius `R`** (`fractionalSeminorm_rpow_le_of_test_of_lt_one` on `B₁`,
moved to `B_R` by dilation): for `s > 0`, `2s < 1` there is `K < ∞` with
`[f]²_{W^{s,2}(ℝ^d)} ≤ K (‖f‖²_{L²(B_R)} + [f]²_{W^{s,2}(B_R)})` for every test `f` of `B_R`.
(step of the T32-c Filled gap; see `heatSmoothing_pairing`) -/
theorem exists_fractionalSeminormOn_univ_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs2 : s * 2 < 1) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : Vec d → ℝ, IsSpatialTest (QSH.ball (0 : Vec d) R) f →
      fractionalSeminormOn s 2 Set.univ f ^ (2 : ℝ) ≤
        K * (eLpNorm f 2 (volume.restrict (QSH.ball (0 : Vec d) R)) ^ (2 : ℝ) +
          fractionalSeminormOn s 2 (QSH.ball (0 : Vec d) R) f ^ (2 : ℝ)) := by
  obtain ⟨C, hC, hZ⟩ := fractionalSeminorm_rpow_le_of_test_of_lt_one hd hs (by linarith)
    (by norm_num : (1 : ℝ) < 2) hs2
  set e := ENNReal.ofReal (R ^ s) with he
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hR s)).ne'
  have het : e ≠ ⊤ := ENNReal.ofReal_ne_top
  set c := ENNReal.ofReal (R ^ (-((d : ℝ) / 2))) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hR _)).ne'
  refine ⟨C * (e⁻¹ ^ 2 + 1), ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2
    ⟨ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 he0), ENNReal.one_ne_top⟩), fun f hf => ?_⟩
  rw [ball_zero_eq_originBall] at hf ⊢
  have hpre := originBall_preimage_smul (d := d) hR R
  rw [div_self hR.ne'] at hpre
  have hh := isSpatialTest_const_mul_comp_smul hR hf 1
  rw [hpre] at hh
  have hZh : fractionalSeminorm s 2 (fun y => 1 * f (R • y)) ^ (2 : ℝ) ≤
      C * ((∫⁻ x in originBall d 1, ENNReal.ofReal (|1 * f (R • x)| ^ (2 : ℝ))) +
        fractionalSeminormOn s (ENNReal.ofReal 2) (originBall d 1)
          (fun y => 1 * f (R • y)) ^ (2 : ℝ)) := hZ _ hh
  have h4 : ∫⁻ x in originBall d 1, ENNReal.ofReal (|1 * f (R • x)| ^ (2 : ℝ)) =
      eLpNorm (fun y => 1 * f (R • y)) 2 (volume.restrict (originBall d 1)) ^ (2 : ℝ) := by
    rw [eLpNorm_two_rpow_two_eq_lintegral hh.1.continuous.aestronglyMeasurable]
    simp only [Real.rpow_two, sq_abs]
  have h1 : fractionalSeminorm s 2 (fun y => 1 * f (R • y)) =
      fractionalSeminormOn s 2 Set.univ (fun y => 1 * f (R • y)) := by
    simp only [fractionalSeminormOn, ENNReal.ofNat_ne_top, ↓reduceIte]
    rw [ENNReal.toReal_ofNat, Measure.restrict_univ]
    rfl
  have h2 := fractionalSeminormOn_preimage_smul hR Set.univ f 1 s two_ne_zero
  have h3 := fractionalSeminormOn_preimage_smul hR (originBall d R) f 1 s two_ne_zero
  have h5 := eLpNorm_preimage_smul hR (originBall d R) f 1 2
  rw [Set.preimage_univ] at h2
  rw [hpre] at h3 h5
  rw [ENNReal.ofReal_ofNat, h1, h2, h4, h5, h3] at hZh
  simp only [abs_one, one_mul, ENNReal.toReal_ofNat,
    ENNReal.ofReal_mul (Real.rpow_nonneg hR.le s)] at hZh
  rw [← he, ← hc] at hZh
  set X := fractionalSeminormOn s 2 Set.univ f
  set Y := eLpNorm f 2 (volume.restrict (originBall d R))
  set Z := fractionalSeminormOn s 2 (originBall d R) f
  simp only [ENNReal.rpow_two] at hZh ⊢
  have key : e ^ 2 * X ^ 2 ≤ C * (Y ^ 2 + e ^ 2 * Z ^ 2) := by
    refine (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 hc0)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).1 ?_
    calc c ^ 2 * (e ^ 2 * X ^ 2) = (e * c * X) ^ 2 := by ring
      _ ≤ C * ((c * Y) ^ 2 + (e * c * Z) ^ 2) := hZh
      _ = c ^ 2 * (C * (Y ^ 2 + e ^ 2 * Z ^ 2)) := by ring
  have hee : e⁻¹ ^ 2 * e ^ 2 = 1 := by rw [← mul_pow, ENNReal.inv_mul_cancel he0 het, one_pow]
  calc X ^ 2 = e⁻¹ ^ 2 * (e ^ 2 * X ^ 2) := by rw [← mul_assoc, hee, one_mul]
    _ ≤ e⁻¹ ^ 2 * (C * (Y ^ 2 + e ^ 2 * Z ^ 2)) := by gcongr
    _ = C * (e⁻¹ ^ 2 * Y ^ 2 + e⁻¹ ^ 2 * e ^ 2 * Z ^ 2) := by ring
    _ = C * (e⁻¹ ^ 2 * Y ^ 2 + Z ^ 2) := by rw [hee, one_mul]
    _ ≤ C * (e⁻¹ ^ 2 * Y ^ 2 + Z ^ 2 + (e⁻¹ ^ 2 * Z ^ 2 + Y ^ 2)) :=
        mul_le_mul_of_nonneg_left le_self_add (by positivity)
    _ = C * (e⁻¹ ^ 2 + 1) * (Y ^ 2 + Z ^ 2) := by ring

/-! ## The norms of Definition B.3: cutoff, order, support, duality -/

/-- `‖w‖_{W^{k,2}(U)} < ∞` for a smooth compactly supported `w`. -/
theorem wkpNorm_listDerivative_ne_top {w : Vec d → ℝ} (hw : ContDiff ℝ ∞ w)
    (hcw : HasCompactSupport w) (U : Set (Vec d)) (k : ℕ) :
    wkpNorm U 2 k (fun l => listDerivative l w) ≠ ⊤ := by
  unfold wkpNorm
  refine ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun v _ => ?_
  obtain ⟨hs, hcs⟩ := foldr_coordinateDerivative_smooth hw hcw (List.ofFn v)
  exact ((hs.continuous.memLp_of_hasCompactSupport hcs).restrict U).eLpNorm_ne_top

/-- **The cutoff in `W^{m,2}`** (Leibniz rule): `‖χ w‖_{W^{m,2}(U)} ≤ K ‖w‖_{W^{m,2}(ℝ^d)}` for
every smooth `w`, with `K < ∞` depending on `χ` and `m` only. -/
theorem exists_wkpNorm_cutoff_mul_le {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (m : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (U : Set (Vec d)) (w : Vec d → ℝ), ContDiff ℝ ∞ w →
      wkpNorm U 2 m (fun l => listDerivative l (fun x => χ x * w x)) ≤
        K * wkpNorm Set.univ 2 m (fun l => listDerivative l w) := by
  have hl : ∀ l : List (Fin d), ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ (l.length ≤ m →
      ∀ (U : Set (Vec d)) (w : Vec d → ℝ), ContDiff ℝ ∞ w →
      eLpNorm (listDerivative l (fun x => χ x * w x)) 2 (volume.restrict U) ≤
        K * wkpNorm Set.univ 2 m (fun l => listDerivative l w)) := by
    intro l
    obtain ⟨ι, _, A, B, -, hlen, hL⟩ := WhiteNoise.foldr_coordinateDerivative_mul (d := d) l
    choose M hM0 hM using fun k => exists_bound_foldr_coordinateDerivative hχ hcχ (A k)
    refine ⟨∑ k, ENNReal.ofReal (M k), ENNReal.sum_ne_top.2 fun k _ => ENNReal.ofReal_ne_top,
      fun hlm U w hw => ?_⟩
    have he : listDerivative l (fun x => χ x * w x) = ∑ k, fun x =>
        (A k).foldr coordinateDerivative χ x * (B k).foldr coordinateDerivative w x := by
      rw [show listDerivative l (fun x => χ x * w x) =
        l.foldr coordinateDerivative (fun x => χ x * w x) from rfl, hL χ w hχ hw]
      funext x
      simp [Finset.sum_apply]
    rw [he, Finset.sum_mul]
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun k _ => ?_)
    have hm : ∀ x, ‖(A k).foldr coordinateDerivative χ x * (B k).foldr coordinateDerivative w x‖
        ≤ ‖(M k • (B k).foldr coordinateDerivative w) x‖ := fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM0 k)]
      exact mul_le_mul_of_nonneg_right (hM k x) (abs_nonneg _)
    have h1 := eLpNorm_listDerivative_le_wkpNorm (m := m) Set.univ w (B k)
      ((hlen k).2.trans hlm)
    rw [Measure.restrict_univ] at h1
    calc eLpNorm (fun x => (A k).foldr coordinateDerivative χ x *
          (B k).foldr coordinateDerivative w x) 2 (volume.restrict U)
        ≤ eLpNorm (M k • (B k).foldr coordinateDerivative w) 2 volume :=
          (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_mono
            (((foldr_coordinateDerivative_contDiff hχ (A k)).continuous.mul
              (foldr_coordinateDerivative_contDiff hw (B k)).continuous).aestronglyMeasurable) hm)
      _ = ENNReal.ofReal (M k) * eLpNorm ((B k).foldr coordinateDerivative w) 2 volume := by
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (hM0 k)]
      _ ≤ ENNReal.ofReal (M k) * wkpNorm Set.univ 2 m (fun l => listDerivative l w) := by
          gcongr
          exact h1
  choose K hKt hK using hl
  refine ⟨∑ j ∈ Finset.range (m + 1), ∑ v : Fin j → Fin d, K (List.ofFn v),
    ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun v _ => hKt _, fun U w hw => ?_⟩
  rw [wkpNorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => hK _ ?_ U w hw
  rw [List.length_ofFn]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- The norm (B.1) on `ℝ^d` of a function supported in `U` is its norm on `U`. -/
theorem wkpNorm_univ_eq_of_tsupport_subset {w : Vec d → ℝ} (hw : ContDiff ℝ ∞ w)
    (hcw : HasCompactSupport w) {U : Set (Vec d)} (hU : tsupport w ⊆ U) (k : ℕ) :
    wkpNorm Set.univ 2 k (fun l => listDerivative l w) =
      wkpNorm U 2 k (fun l => listDerivative l w) := by
  unfold wkpNorm
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
  have hs : Function.support (listDerivative (List.ofFn v) w) ⊆ U :=
    (subset_tsupport _).trans ((tsupport_foldr_coordinateDerivative_subset _ _).trans hU)
  have hm : AEStronglyMeasurable (listDerivative (List.ofFn v) w) volume :=
    (foldr_coordinateDerivative_smooth hw hcw _).1.continuous.aestronglyMeasurable
  rw [Measure.restrict_univ, eLpNorm_restrict_eq_of_support_subset hm hs]

/-- **Duality for (B.4) at integer order**: `|h g| ≤ ‖h‖_{W^{-m,2}(U)} c` when
`‖g‖_{W^{m,2}(U)} ≤ c`, `c > 0`. -/
theorem ofReal_abs_le_negativeSobolevNormOn_mul {m : ℕ} {U : Set (Vec d)}
    (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) (g : PDE.WeakTestFunction U) {c : ℝ} (hc : 0 < c)
    (hg : wkpNorm U 2 m (fun l => listDerivative l g.toFun) ≤ ENNReal.ofReal c) :
    ENNReal.ofReal |h g| ≤ negativeSobolevNormOn m 2 U h * ENNReal.ofReal c := by
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hscale : wkpNorm U 2 m (fun l => listDerivative l (c⁻¹ • g).toFun) =
      ENNReal.ofReal c⁻¹ * wkpNorm U 2 m (fun l => listDerivative l g.toFun) := by
    rw [PDE.WeakTestFunction.smul_toFun]
    unfold wkpNorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : listDerivative (List.ofFn v) (fun x => c⁻¹ * g x) =
        c⁻¹ • listDerivative (List.ofFn v) g.toFun :=
      foldr_coordinateDerivative_const_mul g.contDiff c⁻¹ _
    dsimp only
    rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal hci]
  have hadm : sobolevTestNormOn m (2 : ℝ≥0∞).conjExponent U (c⁻¹ • g).toFun ≤ 1 := by
    rw [sobolevTestNormOn_natCast_two, hscale]
    calc ENNReal.ofReal c⁻¹ * wkpNorm U 2 m (fun l => listDerivative l g.toFun)
        ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal c := by gcongr
      _ = 1 := by
          rw [← ENNReal.ofReal_mul hci, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  have hle : ENNReal.ofReal |h (c⁻¹ • g)| ≤ negativeSobolevNormOn m 2 U h :=
    le_iSup (fun g' : {g' : PDE.WeakTestFunction U //
      sobolevTestNormOn m (2 : ℝ≥0∞).conjExponent U g'.toFun ≤ 1} =>
        ENNReal.ofReal |h g'.1|) ⟨_, hadm⟩
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hci, ENNReal.ofReal_mul hci] at hle
  calc ENNReal.ofReal |h g|
      = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal |h g|) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ ENNReal.ofReal c * negativeSobolevNormOn m 2 U h := by gcongr
    _ = _ := mul_comm _ _

/-- **Duality for (B.4) at integer order**, by the test's own norm (`U` open):
`|h g| ≤ ‖h‖_{W^{-m,2}(U)} ‖g‖_{W^{m,2}(U)}`. -/
theorem ofReal_abs_le_negativeSobolevNormOn_mul_wkpNorm {m : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) (g : PDE.WeakTestFunction U) :
    ENNReal.ofReal |h g| ≤
      negativeSobolevNormOn m 2 U h * wkpNorm U 2 m (fun l => listDerivative l g.toFun) := by
  set W := wkpNorm U 2 m (fun l => listDerivative l g.toFun) with hW
  have hWt : W ≠ ⊤ := wkpNorm_listDerivative_ne_top g.contDiff g.hasCompactSupport U m
  rcases eq_or_ne W 0 with hW0 | hW0
  · have h0 : eLpNorm g.toFun 2 (volume.restrict U) = 0 := le_antisymm
      ((eLpNorm_listDerivative_le_wkpNorm (m := m) U g.toFun [] (by simp) :
        eLpNorm g.toFun 2 (volume.restrict U) ≤ W).trans hW0.le) zero_le
    have hEq := Measure.eqOn_open_of_ae_eq ((eLpNorm_eq_zero_iff two_ne_zero).1 h0) hU
      g.contDiff.continuous.continuousOn continuousOn_const
    have hg0 : g = 0 := by
      apply PDE.WeakTestFunction.ext
      funext x
      show g.toFun x = 0
      by_cases hx : x ∈ U
      · exact hEq hx
      · exact image_eq_zero_of_notMem_tsupport fun h' => hx (g.tsupport_subset h')
    rw [hg0, map_zero, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have hd := ofReal_abs_le_negativeSobolevNormOn_mul (m := m) h g
      (ENNReal.toReal_pos hW0 hWt) (by rw [ENNReal.ofReal_toReal hWt])
    rwa [ENNReal.ofReal_toReal hWt] at hd

/-- The components of a test field of `U` are tests of `U`. -/
theorem testVecField_component (G : TestVecField d) {U : Set (Vec d)}
    (hG : tsupport (G : Vec d → Vec d) ⊆ U) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => G x i) ∧ HasCompactSupport (fun x => G x i) ∧
      tsupport (fun x => G x i) ⊆ U :=
  ⟨contDiff_pi.1 G.contDiff i, G.hasCompactSupport.comp_left (g := fun v : Vec d => v i) rfl,
    (tsupport_comp_subset (g := fun v : Vec d => v i) rfl _).trans hG⟩

/-- For `m < γ < m + 1` (Definition B.3 at `⌊γ⌋ = m`): `‖∂_w g‖_{L²(U)}` and
`[∂_w g]_{W^{γ-m,2}(U)}`, `|w| = m`, are at most `‖g‖_{H^γ(U)}`. -/
theorem le_sobolevTestNormOn_of_lt_succ {m : ℕ} {γ : ℝ} (hmγ : (m : ℝ) < γ) (hγm : γ < m + 1)
    (U : Set (Vec d)) (g : Vec d → ℝ) (w : Fin m → Fin d) :
    eLpNorm (listDerivative (List.ofFn w) g) 2 (volume.restrict U) ≤ sobolevTestNormOn γ 2 U g ∧
      fractionalSeminormOn (γ - m) 2 U (listDerivative (List.ofFn w) g) ≤
        sobolevTestNormOn γ 2 U g := by
  have hfl : ⌊γ⌋₊ = m := (Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).2
    ⟨hmγ.le, hγm⟩
  subst hfl
  unfold sobolevTestNormOn
  simp only [hmγ.ne', ↓reduceIte, fractionalSobolevNormOn]
  refine ⟨(eLpNorm_listDerivative_le_wkpNorm U g _ (by simp)).trans le_self_add,
    le_trans ?_ le_add_self⟩
  exact Finset.single_le_sum (f := fun w : Fin ⌊γ⌋₊ → Fin d =>
    fractionalSeminormOn (γ - ⌊γ⌋₊) 2 U (listDerivative (List.ofFn w) g))
    (fun _ _ => zero_le) (Finset.mem_univ w)

/-- `K N Σᵢ c Fᵢ ≤ (K + 1) c N Σᵢ Fᵢ` (`K < ∞`, `c ≥ 0`). -/
theorem mul_mul_sum_ofReal_mul_le {K : ℝ≥0∞} (hK : K ≠ ⊤) {c : ℝ} (hc : 0 ≤ c) (N : ℝ≥0∞)
    (F : Fin d → ℝ≥0∞) :
    K * N * ∑ i, ENNReal.ofReal c * F i ≤ ENNReal.ofReal ((K.toReal + 1) * c) * N * ∑ i, F i := by
  rw [← Finset.mul_sum]
  calc K * N * (ENNReal.ofReal c * ∑ i, F i) = K * ENNReal.ofReal c * N * ∑ i, F i := by ring
    _ ≤ _ := by
      gcongr
      calc K * ENNReal.ofReal c = ENNReal.ofReal (K.toReal * c) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hc)

/-! ## T32-c: the reduction to the rate of `G - Φ_ρ ∗ G` in `W^{m,2}(ℝ^d)` -/

/-- **The reduction** (cutoff and duality): with `G' = χ (Φ_ρ ∗ G)` componentwise,
`|⟨u, G - G'⟩| ≤ K ‖u‖_{H^{-m}(B_{R+1})} Σᵢ Aᵢ` whenever `‖∂_l (Gᵢ - Φ_ρ ∗ Gᵢ)‖_{L²(ℝ^d)} ≤ Aᵢ`
for `|l| ≤ m`; `K < ∞` depends on `χ` and `m` only. -/
theorem exists_heatSmoothing_pairing_le (m : ℕ) {R : ℝ} {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ QSH.ball (0 : Vec d) (R + 1))
    (hχ1 : ∀ x ∈ QSH.ball (0 : Vec d) (R + 1 / 2), χ x = 1) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ ρ : ℝ, 0 < ρ → ∀ G : TestVecField d,
      tsupport (G : Vec d → Vec d) ⊆ QSH.ball (0 : Vec d) R → ∀ A : Fin d → ℝ≥0∞,
      (∀ i, ∀ j ∈ Finset.range (m + 1), ∀ v : Fin j → Fin d,
        eLpNorm (listDerivative (List.ofFn v)
          (fun x => G x i - heatSmooth (ρ ^ 2) (fun x => G x i) x)) 2 volume ≤ A i) →
      ∃ G' : TestVecField d, (∀ y, G' y = χ y • ∫ z, heatKernel z ρ y • G z) ∧
        ∀ u : TestVecField d →ₗ[ℝ] ℝ,
          ENNReal.ofReal |u G - u G'| ≤ K * negSobolevBallNorm m (R + 1) u * ∑ i, A i := by
  obtain ⟨Kχ, hKχ, hcut⟩ := exists_wkpNorm_cutoff_mul_le hχ hcχ m
  set Nc : ℝ≥0∞ := ∑ j ∈ Finset.range (m + 1), ∑ _v : Fin j → Fin d, (1 : ℝ≥0∞) with hNc
  have hNct : Nc ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun _ _ => ENNReal.one_ne_top
  refine ⟨Kχ * Nc, ENNReal.mul_ne_top hKχ hNct, fun ρ hρ G hG A hA => ?_⟩
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hFs : ∀ i, ContDiff ℝ ∞ (fun x => G x i) := fun i => (testVecField_component G hG i).1
  have hFc : ∀ i, HasCompactSupport (fun x => G x i) := fun i =>
    (testVecField_component G hG i).2.1
  have hH : ∀ i, ContDiff ℝ ∞ (heatSmooth (ρ ^ 2) (fun x => G x i)) := fun i =>
    contDiff_heatSmooth hρ2 (hFs i) (hFc i)
  have hw : ∀ i, ContDiff ℝ ∞ (fun x => G x i - heatSmooth (ρ ^ 2) (fun x => G x i) x) :=
    fun i => (hFs i).sub (hH i)
  let G' : TestVecField d :=
    { toFun := fun y => χ y • fun i => heatSmooth (ρ ^ 2) (fun x => G x i) y
      contDiff' := hχ.smul (contDiff_pi.2 hH)
      hasCompactSupport' := hcχ.smul_right
      tsupport_subset' := fun _ _ => trivial }
  have hG'eq : ∀ y, G' y = χ y • ∫ z, heatKernel z ρ y • G z := by
    intro y
    have hint : ∀ i, Integrable fun z => (heatKernel z ρ y • G z) i := by
      intro i
      have hc : Continuous fun z => heatKernel z ρ y * G z i :=
        ((contDiff_euclideanHeatKernel (ρ ^ 2)).continuous.comp
          (continuous_const.sub continuous_id)).mul (hFs i).continuous
      exact hc.integrable_of_hasCompactSupport
        ((hFc i).mul_left (f := fun z => heatKernel z ρ y))
    show χ y • (fun i => heatSmooth (ρ ^ 2) (fun x => G x i) y) = _
    congr 1
    funext i
    rw [eval_integral hint i, heatSmooth_apply,
      ← integral_sub_left_eq_self (fun z => (heatKernel z ρ y • G z) i) volume y]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, heatKernel, sub_sub_cancel]
  let h : Fin d → PDE.WeakTestFunction (QSH.ball (0 : Vec d) (R + 1)) := fun i =>
    { toFun := fun x => χ x * (G x i - heatSmooth (ρ ^ 2) (fun x => G x i) x)
      contDiff := hχ.mul (hw i)
      hasCompactSupport := hcχ.mul_right
      tsupport_subset := tsupport_mul_subset_left.trans hχR }
  have hsum : G - G' = ∑ i, weakTestVecField i (h i) := by
    refine TestFunction.ext fun x => funext fun j => ?_
    simp only [FunLike.coe_sub, FunLike.coe_sum, Pi.sub_apply, Finset.sum_apply]
    change G x j - χ x * heatSmooth (ρ ^ 2) (fun x => G x j) x =
      ∑ i, χ x * (G x i - heatSmooth (ρ ^ 2) (fun x => G x i) x) * (Pi.single i 1 : Vec d) j
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    by_cases hx : x ∈ QSH.ball (0 : Vec d) (R + 1 / 2)
    · rw [hχ1 x hx]
      ring
    · have hx' : x ∉ tsupport (G : Vec d → Vec d) := fun h' => by
        have h2 : euclideanNorm (x - 0) < R := hG h'
        exact hx (show euclideanNorm (x - 0) < R + 1 / 2 by linarith)
      have h0 : G x = 0 := image_eq_zero_of_notMem_tsupport hx'
      simp [h0]
  refine ⟨G', hG'eq, fun u => ?_⟩
  have hdec : u G - u G' =
      ∑ i, testVecComponent (QSH.ball (0 : Vec d) (R + 1)) i u (h i) := by
    rw [← map_sub, hsum, map_sum]
    rfl
  have hcomp : ∀ i, ENNReal.ofReal |testVecComponent (QSH.ball (0 : Vec d) (R + 1)) i u (h i)| ≤
      negSobolevBallNorm m (R + 1) u * (Kχ * Nc * A i) := by
    intro i
    have hNi : negativeSobolevNormOn (m : ℝ) 2 (QSH.ball (0 : Vec d) (R + 1))
        (testVecComponent _ i u) ≤ negSobolevBallNorm m (R + 1) u :=
      le_iSup (fun i => negativeSobolevNormOn (m : ℝ) 2 (QSH.ball (0 : Vec d) (R + 1))
        (testVecComponent _ i u)) i
    refine (ofReal_abs_le_negativeSobolevNormOn_mul_wkpNorm (isOpen_ball 0 (R + 1)) _
      (h i)).trans (mul_le_mul' hNi ((hcut _ _ (hw i)).trans ?_))
    rw [mul_assoc]
    gcongr
    rw [wkpNorm, hNc, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [one_mul, Measure.restrict_univ]
    exact hA i j hj v
  rw [hdec]
  calc ENNReal.ofReal |∑ i, testVecComponent (QSH.ball (0 : Vec d) (R + 1)) i u (h i)|
      ≤ ∑ i, ENNReal.ofReal |testVecComponent (QSH.ball (0 : Vec d) (R + 1)) i u (h i)| := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
        exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, negSobolevBallNorm m (R + 1) u * (Kχ * Nc * A i) :=
        Finset.sum_le_sum fun i _ => hcomp i
    _ = Kχ * Nc * negSobolevBallNorm m (R + 1) u * ∑ i, A i := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-! ## T32-c for `γ ≥ m + 1` -/

/-- **T32-c, integer-order case** (`γ ≥ m + 1`, rate `κ = 1`): `heatSmoothing_pairing_statement`
with the hypothesis `(m : ℝ) < γ` replaced by `(m : ℝ) + 1 ≤ γ`. -/
theorem heatSmoothing_pairing_of_succ_le :
    ∀ (m : ℕ) (γ R : ℝ), (m : ℝ) + 1 ≤ γ → 0 < R →
    ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ QSH.ball (0 : Vec d) (R + 1) →
      (∀ x ∈ QSH.ball (0 : Vec d) (R + 1 / 2), χ x = 1) →
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ G : TestVecField d, tsupport (G : Vec d → Vec d) ⊆ QSH.ball (0 : Vec d) R →
      ∃ G' : TestVecField d, (∀ y, G' y = χ y • ∫ z, heatKernel z ρ y • G z) ∧
        ∀ u : TestVecField d →ₗ[ℝ] ℝ,
          ENNReal.ofReal |u G - u G'| ≤
            ENNReal.ofReal (C * ρ ^ κ) * negSobolevBallNorm m (R + 1) u *
              vecSobolevTestNormOn γ (QSH.ball (0 : Vec d) R) (G : Vec d → Vec d) := by
  intro m γ R hmγ _ χ hχ hcχ hχR hχ1
  obtain ⟨K, hK, hcore⟩ := exists_heatSmoothing_pairing_le m hχ hcχ hχR hχ1
  obtain ⟨c0, hc0p, hc0⟩ : ∃ c0, 0 < c0 ∧ c0 = Real.sqrt (8 * 2 ^ ((d : ℝ) / 2)) :=
    ⟨_, Real.sqrt_pos.2 (by positivity), rfl⟩
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  refine ⟨1, (K.toReal + 1) * (c0 * (d + 1)), one_pos, by positivity, fun ρ hρ _ G hG => ?_⟩
  set F : Fin d → ℝ≥0∞ := fun i =>
    sobolevTestNormOn γ (2 : ℝ≥0∞).conjExponent (QSH.ball (0 : Vec d) R) (fun x => G x i)
  have hA : ∀ i, ∀ j ∈ Finset.range (m + 1), ∀ v : Fin j → Fin d,
      eLpNorm (listDerivative (List.ofFn v)
        (fun x => G x i - heatSmooth (ρ ^ 2) (fun x => G x i) x)) 2 volume ≤
          ENNReal.ofReal (c0 * (d + 1) * ρ ^ (1 : ℝ)) * F i := by
    intro i j hj v
    obtain ⟨hFs, hFc, hFt⟩ := testVecField_component G hG i
    have h1 := eLpNorm_listDerivative_sub_heatSmooth_le hFs hFc hρ (m := m) (List.ofFn v)
      (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [← hc0] at h1
    have hW : wkpNorm Set.univ 2 (m + 1) (fun l => listDerivative l (fun x => G x i)) ≤ F i := by
      show _ ≤ sobolevTestNormOn γ (2 : ℝ≥0∞).conjExponent _ _
      rw [wkpNorm_univ_eq_of_tsupport_subset hFs hFc hFt, conjExponent_two_eq_two]
      exact wkpNorm_le_sobolevTestNormOn (k := m + 1) (by push_cast; exact hmγ) _ _ _
    refine h1.trans ?_
    calc ENNReal.ofReal (c0 * ρ) *
          (d * wkpNorm Set.univ 2 (m + 1) (fun l => listDerivative l (fun x => G x i)))
        ≤ ENNReal.ofReal (c0 * ρ) * (d * F i) := by gcongr
      _ = ENNReal.ofReal (c0 * ρ * d) * F i := by
          rw [ENNReal.ofReal_mul (p := c0 * ρ) (mul_pos hc0p hρ).le, ENNReal.ofReal_natCast,
            mul_assoc]
      _ ≤ ENNReal.ofReal (c0 * (d + 1) * ρ ^ (1 : ℝ)) * F i :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by
            rw [Real.rpow_one]
            nlinarith [mul_pos hc0p hρ])) zero_le
  obtain ⟨G', hG'eq, hu⟩ := hcore ρ hρ G hG _ hA
  refine ⟨G', hG'eq, fun u => (hu u).trans ((mul_mul_sum_ofReal_mul_le hK
    (mul_nonneg (mul_nonneg hc0p.le hd1.le) (Real.rpow_nonneg hρ.le _)) _ F).trans
      (le_of_eq ?_))⟩
  rw [show (K.toReal + 1) * (c0 * (d + 1) * ρ ^ (1 : ℝ)) =
    (K.toReal + 1) * (c0 * (d + 1)) * ρ ^ (1 : ℝ) by ring]
  rfl

/-! ## T32-c for `m < γ < m + 1` -/

/-- **The fractional heat rate on `B_R`** (`d ≥ 1`, `0 < s ≤ θ < 1`, `2s < 1`): there is `C`
with `‖f - Φ_ρ ∗ f‖_{L²(ℝ^d)} ≤ C ρ^s F` for every test `f` of `B_R` with `‖f‖_{L²(B_R)} ≤ F` and
`[f]_{W^{θ,2}(B_R)} ≤ F` (Gagliardo rate, zero extension, lowering of the order). -/
theorem exists_eLpNorm_sub_heatSmooth_le_fractional (hd : 1 ≤ d) {s θ R : ℝ} (hs : 0 < s)
    (hs2 : s * 2 < 1) (hsθ : s ≤ θ) (hθ : θ < 1) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, IsSpatialTest (QSH.ball (0 : Vec d) R) f →
      ∀ ρ : ℝ, 0 < ρ → ∀ F : ℝ≥0∞,
        eLpNorm f 2 (volume.restrict (QSH.ball (0 : Vec d) R)) ≤ F →
        fractionalSeminormOn θ 2 (QSH.ball (0 : Vec d) R) f ≤ F →
        eLpNorm (fun x => f x - heatSmooth (ρ ^ 2) f x) 2 volume ≤
          ENNReal.ofReal (C * ρ ^ s) * F := by
  obtain ⟨Kz, hKz, hZ⟩ := exists_fractionalSeminormOn_univ_le hd hs hs2 hR
  set Ml := (1 - s) / (1 - θ) * (2 * R) ^ ((θ - s) * 2) with hMl
  have h1s : ENNReal.ofReal (1 - s) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  set Q : ℝ≥0∞ := ENNReal.ofReal (WhiteNoise.heatFractionalConstant d (s * 2)) *
    (ENNReal.ofReal (1 - s))⁻¹ * Kz * (1 + ENNReal.ofReal Ml) with hQdef
  have hQ : Q ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 h1s)) hKz)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
  have hQsq : Q = ENNReal.ofReal (Real.sqrt Q.toReal) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hQ]
  refine ⟨Real.sqrt Q.toReal, Real.sqrt_nonneg _, fun f hf ρ hρ F hY hZθ => ?_⟩
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hm : AEStronglyMeasurable (fun x => f x - heatSmooth (ρ ^ 2) f x) volume :=
    (hf.1.continuous.sub (contDiff_heatSmooth hρ2 hf.1 hf.2.1).continuous).aestronglyMeasurable
  have hJ := fractionalSeminormOn_two_rpow_two s Set.univ f
  have hl := fractionalSeminormOn_ball_rpow_two_le hs hsθ hθ hR f
  have hz := hZ f hf
  rw [Measure.restrict_univ] at hJ
  rw [← hMl] at hl
  simp only [ENNReal.rpow_two] at hJ hl hz
  have hX : fractionalSeminormOn s 2 Set.univ f ^ 2 ≤ Kz * (1 + ENNReal.ofReal Ml) * F ^ 2 :=
    calc _ ≤ Kz * (eLpNorm f 2 (volume.restrict (QSH.ball (0 : Vec d) R)) ^ 2 +
          fractionalSeminormOn s 2 (QSH.ball (0 : Vec d) R) f ^ 2) := hz
      _ ≤ Kz * (F ^ 2 + ENNReal.ofReal Ml * F ^ 2) := by
          gcongr
          exact hl.trans (by gcongr)
      _ = _ := by ring
  have hρs : (ρ ^ 2 / 2) ^ s ≤ (ρ ^ s) ^ 2 :=
    calc (ρ ^ 2 / 2) ^ s ≤ (ρ ^ 2) ^ s :=
          Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg ρ]) hs.le
      _ = (ρ ^ s) ^ 2 := by
          rw [← Real.rpow_natCast_mul hρ.le, ← Real.rpow_mul_natCast hρ.le]
          ring_nf
  have hsq : eLpNorm (fun x => f x - heatSmooth (ρ ^ 2) f x) 2 volume ^ 2 ≤
      (ENNReal.ofReal (Real.sqrt Q.toReal * ρ ^ s) * F) ^ 2 := by
    rw [← ENNReal.rpow_two, eLpNorm_two_rpow_two_eq_lintegral hm]
    refine (lintegral_sq_sub_heatSmooth_le_gagliardo hf.1.continuous hf.2.1 hρ2 hs).trans ?_
    rw [ENNReal.ofReal_mul' (q := (ρ ^ 2 / 2) ^ s) (by positivity),
      ENNReal.ofReal_mul (p := Real.sqrt Q.toReal) (Real.sqrt_nonneg _)]
    have hJ' : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) /
        euclideanNorm (x - y) ^ ((d : ℝ) + s * 2))) =
        (ENNReal.ofReal (1 - s))⁻¹ * fractionalSeminormOn s 2 Set.univ f ^ 2 := by
      rw [hJ, ← mul_assoc, ENNReal.inv_mul_cancel h1s ENNReal.ofReal_ne_top, one_mul]
    rw [hJ']
    calc ENNReal.ofReal (WhiteNoise.heatFractionalConstant d (s * 2)) *
          ENNReal.ofReal ((ρ ^ 2 / 2) ^ s) *
          ((ENNReal.ofReal (1 - s))⁻¹ * fractionalSeminormOn s 2 Set.univ f ^ 2)
        ≤ ENNReal.ofReal (WhiteNoise.heatFractionalConstant d (s * 2)) *
          ENNReal.ofReal ((ρ ^ s) ^ 2) *
          ((ENNReal.ofReal (1 - s))⁻¹ * (Kz * (1 + ENNReal.ofReal Ml) * F ^ 2)) := by
          gcongr
      _ = Q * (ENNReal.ofReal (ρ ^ s) * F) ^ 2 := by
          rw [ENNReal.ofReal_pow (Real.rpow_nonneg hρ.le s), hQdef]
          ring
      _ = _ := by
          conv_lhs => rw [hQsq]
          ring
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq

/-- **T32-c, fractional case** (`m < γ < m + 1`, rate `κ = (γ - m)/4`):
`heatSmoothing_pairing_statement` with the added hypothesis `γ < m + 1`. -/
theorem heatSmoothing_pairing_of_lt_succ :
    ∀ (m : ℕ) (γ R : ℝ), (m : ℝ) < γ → γ < m + 1 → 0 < R →
    ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ QSH.ball (0 : Vec d) (R + 1) →
      (∀ x ∈ QSH.ball (0 : Vec d) (R + 1 / 2), χ x = 1) →
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ G : TestVecField d, tsupport (G : Vec d → Vec d) ⊆ QSH.ball (0 : Vec d) R →
      ∃ G' : TestVecField d, (∀ y, G' y = χ y • ∫ z, heatKernel z ρ y • G z) ∧
        ∀ u : TestVecField d →ₗ[ℝ] ℝ,
          ENNReal.ofReal |u G - u G'| ≤
            ENNReal.ofReal (C * ρ ^ κ) * negSobolevBallNorm m (R + 1) u *
              vecSobolevTestNormOn γ (QSH.ball (0 : Vec d) R) (G : Vec d → Vec d) := by
  intro m γ R hmγ hγm hR χ hχ hcχ hχR hχ1
  obtain ⟨K, hK, hcore⟩ := exists_heatSmoothing_pairing_le m hχ hcχ hχR hχ1
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    refine ⟨1, 1, one_pos, one_pos, fun ρ hρ _ G hG => ?_⟩
    obtain ⟨G', hG'eq, hu⟩ := hcore ρ hρ G hG 0 fun i => i.elim0
    exact ⟨G', hG'eq, fun u => (hu u).trans (by simp)⟩
  obtain ⟨C1, hC1, hrate⟩ := exists_eLpNorm_sub_heatSmooth_le_fractional hd
    (s := (γ - m) / 4) (θ := γ - m) (R := R) (by linarith) (by linarith) (by linarith)
    (by linarith) hR
  obtain ⟨c0, hc0p, hc0⟩ : ∃ c0, 0 < c0 ∧ c0 = Real.sqrt (8 * 2 ^ ((d : ℝ) / 2)) :=
    ⟨_, Real.sqrt_pos.2 (by positivity), rfl⟩
  have hc0d : 0 ≤ c0 * d := mul_nonneg hc0p.le (Nat.cast_nonneg d)
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = C1 + c0 * d + 1 := ⟨_, rfl⟩
  have hC2p : 0 < C2 := by rw [hC2]; linarith
  refine ⟨(γ - m) / 4, (K.toReal + 1) * C2, by linarith, by positivity,
    fun ρ hρ hρ1 G hG => ?_⟩
  have hρs0 : 0 ≤ ρ ^ ((γ - m) / 4) := Real.rpow_nonneg hρ.le _
  set F : Fin d → ℝ≥0∞ := fun i =>
    sobolevTestNormOn γ (2 : ℝ≥0∞).conjExponent (QSH.ball (0 : Vec d) R) (fun x => G x i)
  have hA : ∀ i, ∀ j ∈ Finset.range (m + 1), ∀ v : Fin j → Fin d,
      eLpNorm (listDerivative (List.ofFn v)
        (fun x => G x i - heatSmooth (ρ ^ 2) (fun x => G x i) x)) 2 volume ≤
          ENNReal.ofReal (C2 * ρ ^ ((γ - m) / 4)) * F i := by
    intro i j hj v
    obtain ⟨hFs, hFc, hFt⟩ := testVecField_component G hG i
    show _ ≤ _ * sobolevTestNormOn γ (2 : ℝ≥0∞).conjExponent _ _
    rw [conjExponent_two_eq_two]
    rcases Nat.lt_or_ge j m with hjm | hjm
    · have h1 := eLpNorm_listDerivative_sub_heatSmooth_le hFs hFc hρ (m := m - 1) (List.ofFn v)
        (by rw [List.length_ofFn]; omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m), ← hc0,
        wkpNorm_univ_eq_of_tsupport_subset hFs hFc hFt] at h1
      have hρs : ρ ≤ ρ ^ ((γ - m) / 4) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith : (γ - m) / 4 ≤ 1)
      refine h1.trans ?_
      calc ENNReal.ofReal (c0 * ρ) *
            (d * wkpNorm (QSH.ball (0 : Vec d) R) 2 m (fun l => listDerivative l (fun x => G x i)))
          ≤ ENNReal.ofReal (c0 * ρ) * (d * sobolevTestNormOn γ 2 (QSH.ball (0 : Vec d) R)
              (fun x => G x i)) := by
            gcongr
            exact wkpNorm_le_sobolevTestNormOn hmγ.le 2 _ _
        _ = ENNReal.ofReal (c0 * ρ * d) *
              sobolevTestNormOn γ 2 (QSH.ball (0 : Vec d) R) (fun x => G x i) := by
            rw [ENNReal.ofReal_mul (p := c0 * ρ) (mul_pos hc0p hρ).le, ENNReal.ofReal_natCast,
              mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by
            rw [hC2]
            nlinarith [mul_le_mul_of_nonneg_left hρs hc0d,
              mul_nonneg (by linarith : 0 ≤ C1 + 1) hρs0])) zero_le
    · obtain rfl : j = m := by
        have := Finset.mem_range.mp hj
        omega
      obtain ⟨hfs, hfc⟩ := foldr_coordinateDerivative_smooth hFs hFc (List.ofFn v)
      have hft : tsupport ((List.ofFn v).foldr coordinateDerivative (fun x => G x i)) ⊆
          QSH.ball (0 : Vec d) R := (tsupport_foldr_coordinateDerivative_subset _ _).trans hFt
      obtain ⟨hY, hZ⟩ := le_sobolevTestNormOn_of_lt_succ hmγ hγm (QSH.ball (0 : Vec d) R)
        (fun x => G x i) v
      have e : listDerivative (List.ofFn v)
          (fun x => G x i - heatSmooth (ρ ^ 2) (fun x => G x i) x) =
          fun x => (List.ofFn v).foldr coordinateDerivative (fun x => G x i) x -
            heatSmooth (ρ ^ 2) ((List.ofFn v).foldr coordinateDerivative (fun x => G x i)) x := by
        rw [show listDerivative (List.ofFn v)
            (fun x => G x i - heatSmooth (ρ ^ 2) (fun x => G x i) x) =
          (List.ofFn v).foldr coordinateDerivative
            (fun x => G x i - heatSmooth (ρ ^ 2) (fun x => G x i) x) from rfl,
          foldr_coordinateDerivative_sub hFs (contDiff_heatSmooth (by positivity) hFs hFc),
          foldr_coordinateDerivative_heatSmooth (by positivity) hFs hFc]
      rw [e]
      refine (hrate _ ⟨hfs, hfc, hft⟩ ρ hρ _ hY hZ).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by rw [hC2]; linarith) hρs0)) zero_le)
  obtain ⟨G', hG'eq, hu⟩ := hcore ρ hρ G hG _ hA
  refine ⟨G', hG'eq, fun u => (hu u).trans ((mul_mul_sum_ofReal_mul_le hK
    (mul_nonneg hC2p.le hρs0) _ F).trans (le_of_eq ?_))⟩
  rw [show (K.toReal + 1) * (C2 * ρ ^ ((γ - m) / 4)) =
    (K.toReal + 1) * C2 * ρ ^ ((γ - m) / 4) by ring]
  rfl

/-- **T32-c** (`heatSmoothing_pairing_statement`): `heatSmoothing_pairing_of_succ_le` for
`γ ≥ m + 1`, `heatSmoothing_pairing_of_lt_succ` for `m < γ < m + 1`.

Filled gap: the print uses the compactness of H^{−γ′}_loc → H^{−γ}_loc (p. 238) without
proof or citation; standard argument, reconstructed (T32-c with T32-d): heat smoothing with a
cutoff and (B.4) duality; at the fractional order, the heat rate from the ℝ^d Gagliardo seminorm,
the zero extension from B_R at order s = (γ − m)/4 < 1/4 (the library fractional Hardy inequality
on B₁, `fractionalSeminorm_rpow_le_of_test_of_lt_one`, moved to B_R by the B.4 scaling laws), and
the lowering [f]_{s,B_R} ⩽ C(R, s, θ)[f]_{θ,B_R}; no deviation row. -/
theorem heatSmoothing_pairing : heatSmoothing_pairing_statement d := by
  intro m γ R hmγ hR
  rcases le_or_gt ((m : ℝ) + 1) γ with h | h
  · exact heatSmoothing_pairing_of_succ_le m γ R h hR
  · exact heatSmoothing_pairing_of_lt_succ m γ R hmγ h hR

end QSH
