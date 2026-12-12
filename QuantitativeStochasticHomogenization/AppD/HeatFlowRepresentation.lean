import QuantitativeStochasticHomogenization.AppD.RemarkB6Euclidean
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Annulus
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Duality

/-!
# Appendix D: the heat flow of `u` does not depend on the representation of `u`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proof of Proposition D.1 for `α ∈ ℕ`, Step 1, (b) (AKM.txt 29778-29782):
`|Φ(t, ·) ∗ u| ⩽ Σ_{0⩽|β|⩽α} |∂^β Φ(t, ·) ∗ f_β|`. The heat flow `distribHeatFlow S f` of
`u = Σ_{l ∈ S} ∂^l f_l` is defined from the representation `(S, f)`; this file proves that it is
the pairing of `u` with `Φ(t, x - ·)`, so that two representations with the same pairing on the
tests `C_c^∞(ℝ^d)` have the same heat flow (`distribHeatFlow_eq_of_representation`, the fill F2).

The test `Φ(t, x - ·)` is not compactly supported: it is approximated by `χ_n Φ(t, x - ·)`,
`χ_n = χ(·/(n+1))`, `χ` a smooth bump equal to `1` on `B_1`. The derivatives of `χ_n Φ(t, x - ·)`
are bounded uniformly in `n` by the Leibniz rule (`foldr_coordinateDerivative_mul`), they equal
those of `Φ(t, x - ·)` near each point for `n` large, and dominated convergence applies
(`tendsto_integral_mul_foldr_heatCutoff`).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The cutoffs -/

/-- A smooth bump `χ` on `ℝ^d`, equal to `1` on the closed unit ball, supported in `B_2`. -/
def heatCutoffBump : ContDiffBump (0 : Vec d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff `χ_n(y) = χ(y/(n+1))`. -/
def heatCutoff (n : ℕ) (y : Vec d) : ℝ := heatCutoffBump (((n : ℝ) + 1)⁻¹ • y)

theorem contDiff_heatCutoff (n : ℕ) : ContDiff ℝ ∞ (heatCutoff (d := d) n) :=
  heatCutoffBump.contDiff.comp (contDiff_const_smul _)

theorem hasCompactSupport_heatCutoff (n : ℕ) : HasCompactSupport (heatCutoff (d := d) n) :=
  heatCutoffBump.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))

theorem heatCutoff_eq_one {n : ℕ} {y : Vec d} (hy : ‖y‖ < (n : ℝ) + 1) : heatCutoff n y = 1 := by
  unfold heatCutoff
  refine heatCutoffBump.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by positivity)), inv_mul_le_iff₀ (by positivity)]
  change ‖y‖ ≤ ((n : ℝ) + 1) * 1
  linarith

/-- Iterated derivatives of functions that agree on an open set agree there. -/
theorem foldr_coordinateDerivative_eqOn {a b : Vec d → ℝ} {U : Set (Vec d)} (hU : IsOpen U)
    (hab : EqOn a b U) (l : List (Fin d)) :
    EqOn (l.foldr coordinateDerivative a) (l.foldr coordinateDerivative b) U := by
  induction l with
  | nil => exact hab
  | cons j l ih =>
    intro x hx
    have h : l.foldr coordinateDerivative a =ᶠ[𝓝 x] l.foldr coordinateDerivative b :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) ih
    simp only [List.foldr_cons, coordinateDerivative]
    rw [h.fderiv_eq]

/-- **The cutoff limit.** For `h ∈ L^p` and a smooth `g` whose derivatives are all in `L^q`,
`q = p/(p-1)`: `∫ h ∂^l (χ_n g) → ∫ h ∂^l g`. -/
theorem tendsto_integral_mul_foldr_heatCutoff {p : ℝ} (hp : 1 < p) {h : Vec d → ℝ}
    (hh : MemLp h (ENNReal.ofReal p) volume) {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgq : ∀ m : List (Fin d), MemLp (m.foldr coordinateDerivative g)
      (ENNReal.ofReal (p / (p - 1))) volume) (l : List (Fin d)) :
    Tendsto (fun n : ℕ => ∫ y, h y * l.foldr coordinateDerivative
        (fun y => heatCutoff n y * g y) y) atTop
      (𝓝 (∫ y, h y * l.foldr coordinateDerivative g y)) := by
  have hpq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  obtain ⟨ι, _, A, B, -, -, hL⟩ := WhiteNoise.foldr_coordinateDerivative_mul (d := d) l
  have hχ : ContDiff ℝ ∞ (heatCutoffBump : Vec d → ℝ) := heatCutoffBump.contDiff
  have hcχ : HasCompactSupport (heatCutoffBump : Vec d → ℝ) := heatCutoffBump.hasCompactSupport
  choose M hM0 hM using fun k => exists_bound_foldr_coordinateDerivative hχ hcχ (A k)
  -- the derivatives of the cutoffs are bounded uniformly
  have hA : ∀ n k y, |(A k).foldr coordinateDerivative (heatCutoff n) y| ≤ M k := by
    intro n k y
    have hc0 : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have hc1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    have heq := congrFun (foldr_coordinateDerivative_comp_smul hχ ((n : ℝ) + 1)⁻¹ (A k)) y
    change (A k).foldr coordinateDerivative (fun x => heatCutoffBump (((n : ℝ) + 1)⁻¹ • x)) y
      = _ at heq
    unfold heatCutoff
    rw [heq, abs_mul, abs_of_nonneg (pow_nonneg hc0 _)]
    calc ((n : ℝ) + 1)⁻¹ ^ (A k).length *
          |(A k).foldr coordinateDerivative heatCutoffBump (((n : ℝ) + 1)⁻¹ • y)|
        ≤ 1 * M k := mul_le_mul (pow_le_one₀ hc0 hc1) (hM k _) (abs_nonneg _) zero_le_one
      _ = M k := one_mul _
  have hexp : ∀ n, l.foldr coordinateDerivative (fun y => heatCutoff n y * g y) = fun y =>
      ∑ k, (A k).foldr coordinateDerivative (heatCutoff n) y *
        (B k).foldr coordinateDerivative g y := fun n => hL _ _ (contDiff_heatCutoff n) hg
  set bound : Vec d → ℝ := fun y => ∑ k, M k * |h y * (B k).foldr coordinateDerivative g y|
  refine tendsto_integral_of_dominated_convergence bound (fun n => ?_) ?_ (fun n => ?_) ?_
  · exact hh.aestronglyMeasurable.mul
      ((foldr_coordinateDerivative_contDiff ((contDiff_heatCutoff n).mul hg) l).continuous
        |>.aestronglyMeasurable)
  · exact integrable_finsetSum _ fun k _ =>
      ((hh.integrable_mul (hgq (B k))).abs).const_mul _
  · refine Eventually.of_forall fun y => ?_
    rw [hexp n, Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [show h y * ((A k).foldr coordinateDerivative (heatCutoff n) y *
        (B k).foldr coordinateDerivative g y) = (A k).foldr coordinateDerivative (heatCutoff n) y *
        (h y * (B k).foldr coordinateDerivative g y) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (hA n k y) (abs_nonneg _)
  · refine Eventually.of_forall fun y => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hUo : IsOpen {z : Vec d | ‖z‖ < (n : ℝ) + 1} := isOpen_lt continuous_norm continuous_const
    have hU : EqOn (fun y => heatCutoff n y * g y) g {z : Vec d | ‖z‖ < (n : ℝ) + 1} := by
      intro z hz
      simp only [heatCutoff_eq_one (show ‖z‖ < (n : ℝ) + 1 from hz), one_mul]
    have hy : y ∈ {z : Vec d | ‖z‖ < (n : ℝ) + 1} := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      show ‖y‖ < (n : ℝ) + 1
      linarith
    rw [foldr_coordinateDerivative_eqOn hUo hU l hy]

/-! ## The test `Φ(t, x - ·)` -/

/-- A continuous integrable bounded function is in every `L^r`, `r ≥ 1`. -/
theorem memLp_of_integrable_of_abs_le {K : Vec d → ℝ} (hK : Integrable K) {B : ℝ}
    (hB : ∀ z, |K z| ≤ B) {r : ℝ} (hr : 1 ≤ r) : MemLp K (ENNReal.ofReal r) volume := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hr0 ENNReal.ofReal_ne_top
    hK.aestronglyMeasurable).mpr ?_
  rw [ENNReal.toReal_ofReal (by linarith)]
  have hpt : ∀ z, ‖K z‖ₑ ^ r ≤ ENNReal.ofReal B ^ (r - 1) * ‖K z‖ₑ := by
    intro z
    have h1 : ‖K z‖ₑ ≤ ENNReal.ofReal B := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hB z)
    calc ‖K z‖ₑ ^ r = ‖K z‖ₑ ^ (r - 1) * ‖K z‖ₑ ^ (1 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
          ring_nf
      _ ≤ ENNReal.ofReal B ^ (r - 1) * ‖K z‖ₑ := by
          rw [ENNReal.rpow_one]
          gcongr
  calc ∫⁻ z, ‖K z‖ₑ ^ r ≤ ∫⁻ z, ENNReal.ofReal B ^ (r - 1) * ‖K z‖ₑ := lintegral_mono hpt
    _ = ENNReal.ofReal B ^ (r - 1) * ∫⁻ z, ‖K z‖ₑ :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
        hK.2

/-- `∂^l Φ(t, ·) ∈ L^r` for `r ≥ 1`. -/
theorem memLp_heatKernelDeriv_of_one_le {t : ℝ} (ht : 0 < t) (l : List (Fin d)) {r : ℝ}
    (hr : 1 ≤ r) : MemLp (heatKernelDeriv t l) (ENNReal.ofReal r) volume := by
  obtain ⟨M, hM0, hM⟩ := abs_heatKernelDeriv_le_heatKernel (d := d) ht l
  refine memLp_of_integrable_of_abs_le (integrable_heatKernelDeriv ht l)
    (B := M * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2)) (fun z => ?_) hr
  exact (hM z).trans (mul_le_mul_of_nonneg_left
    (euclideanHeatKernel_le_const (by linarith : (0 : ℝ) < 2 * t) z) hM0)

/-- The test `y ↦ Φ(t, y - x) = Φ(t, x - y)`. -/
def heatTest (t : ℝ) (x : Vec d) (y : Vec d) : ℝ := euclideanHeatKernel t (y - x)

theorem foldr_heatTest (t : ℝ) (x : Vec d) (l : List (Fin d)) :
    l.foldr coordinateDerivative (heatTest t x) = fun y => heatKernelDeriv t l (y - x) :=
  WhiteNoise.foldr_coordinateDerivative_comp_sub_const x l

theorem contDiff_heatTest (t : ℝ) (x : Vec d) : ContDiff ℝ ∞ (heatTest t x) :=
  (contDiff_heatKernelDeriv (d := d) t []).comp (contDiff_id.sub contDiff_const)

theorem memLp_foldr_heatTest {t : ℝ} (ht : 0 < t) (x : Vec d) (l : List (Fin d)) {r : ℝ}
    (hr : 1 ≤ r) :
    MemLp (l.foldr coordinateDerivative (heatTest t x)) (ENNReal.ofReal r) volume := by
  rw [foldr_heatTest]
  exact (memLp_heatKernelDeriv_of_one_le ht l hr).comp_measurePreserving
    (measurePreserving_sub_right volume x)

/-- `∫ h ∂^l Φ(t, x - ·) = (-1)^{|l|} (∂^l Φ(t, ·) ∗ h)(x)`. -/
theorem integral_mul_foldr_heatTest (t : ℝ) (x : Vec d) (l : List (Fin d)) (h : Vec d → ℝ) :
    ∫ y, h y * l.foldr coordinateDerivative (heatTest t x) y =
      (-1) ^ l.length * kconv (heatKernelDeriv t l) h x := by
  rw [foldr_heatTest]
  unfold kconv
  rw [convolution_eq_integral_comp_sub, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 := congrFun (heatKernelDeriv_neg t l) (x - y)
  simp only [neg_sub] at h1
  simp only
  rw [h1]
  ring

/-! ## The heat flow is the pairing with `Φ(t, x - ·)` -/

theorem contDiff_heatCutoff_mul_heatTest (n : ℕ) (t : ℝ) (x : Vec d) :
    ContDiff ℝ ∞ (fun y => heatCutoff n y * heatTest t x y) :=
  (contDiff_heatCutoff n).mul (contDiff_heatTest t x)

theorem hasCompactSupport_heatCutoff_mul_heatTest (n : ℕ) (t : ℝ) (x : Vec d) :
    HasCompactSupport (fun y => heatCutoff n y * heatTest t x y) :=
  (hasCompactSupport_heatCutoff n).mul_right

/-- `⟨u, χ_n Φ(t, x - ·)⟩ → (u ∗ Φ(t, ·))(x)`. -/
theorem tendsto_distribPairing_heatCutoff {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    Tendsto (fun n : ℕ => distribPairing S f (fun y => heatCutoff n y * heatTest t x y)) atTop
      (𝓝 (distribHeatFlow S f t x)) := by
  have hq1 : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold distribPairing distribHeatFlow
  refine tendsto_finsetSum _ fun l hl => ?_
  have h := ((tendsto_integral_mul_foldr_heatCutoff hp (hf l hl) (contDiff_heatTest t x)
    (fun m => memLp_foldr_heatTest ht x m hq1) l).const_mul ((-1 : ℝ) ^ l.length))
  rw [integral_mul_foldr_heatTest, ← mul_assoc, ← mul_pow] at h
  simpa using h

/-- **The heat flow does not depend on the representation.**
Filled gap (d1u F2; FILL ROUTE check lc-chk2 d1u: SOUND): the print treats Φ(t,·) ∗ u as independent
of the representation of u (AKM.txt 29778-29782); here the heat flow is defined from a
representation (S, f), and we prove that it equals the pairing of u with Φ(t, x − ·) (cutoffs χ_R, a
Leibniz bound uniform in R ⩾ 1, dominated convergence). The two representations therefore have the
same heat flow, and the printed bound (b) is the triangle inequality.

If `⟨u, g⟩ = Σ_i ∫ F_i ∂^{ℓ_i} g` for all `g ∈ C_c^∞(ℝ^d)`, with `F_i ∈ L^p`, then
`(u ∗ Φ(t, ·))(x) = Σ_i (-1)^{|ℓ_i|} (∂^{ℓ_i} Φ(t, ·) ∗ F_i)(x)`. -/
theorem distribHeatFlow_eq_of_representation {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    {N : ℕ} (ℓ : Fin N → List (Fin d)) {F : Fin N → Vec d → ℝ}
    (hF : ∀ i, MemLp (F i) (ENNReal.ofReal p) volume)
    (hrep : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      distribPairing S f g = ∑ i, ∫ y, F i y * (ℓ i).foldr coordinateDerivative g y)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    distribHeatFlow S f t x =
      ∑ i, (-1) ^ (ℓ i).length * kconv (heatKernelDeriv t (ℓ i)) (F i) x := by
  have hq1 : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h1 := tendsto_distribPairing_heatCutoff hp hf ht x
  have h2 : Tendsto (fun n : ℕ => distribPairing S f (fun y => heatCutoff n y * heatTest t x y))
      atTop (𝓝 (∑ i, (-1) ^ (ℓ i).length * kconv (heatKernelDeriv t (ℓ i)) (F i) x)) := by
    have h3 : (fun n : ℕ => distribPairing S f (fun y => heatCutoff n y * heatTest t x y)) =
        fun n => ∑ i, ∫ y, F i y * (ℓ i).foldr coordinateDerivative
          (fun y => heatCutoff n y * heatTest t x y) y := by
      funext n
      exact hrep _ (contDiff_heatCutoff_mul_heatTest n t x)
        (hasCompactSupport_heatCutoff_mul_heatTest n t x)
    rw [h3]
    refine tendsto_finsetSum _ fun i _ => ?_
    rw [← integral_mul_foldr_heatTest]
    exact tendsto_integral_mul_foldr_heatCutoff hp (hF i) (contDiff_heatTest t x)
      (fun m => memLp_foldr_heatTest ht x m hq1) (ℓ i)
  exact tendsto_nhds_unique h1 h2

/-- The printed bound (b): `|(u ∗ Φ(t, ·))(x)| ⩽ Σ_i |(∂^{ℓ_i} Φ(t, ·) ∗ F_i)(x)|`. -/
theorem abs_distribHeatFlow_le_of_representation {p : ℝ} (hp : 1 < p)
    {S : Finset (List (Fin d))} {f : List (Fin d) → Vec d → ℝ}
    (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    {N : ℕ} (ℓ : Fin N → List (Fin d)) {F : Fin N → Vec d → ℝ}
    (hF : ∀ i, MemLp (F i) (ENNReal.ofReal p) volume)
    (hrep : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      distribPairing S f g = ∑ i, ∫ y, F i y * (ℓ i).foldr coordinateDerivative g y)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    |distribHeatFlow S f t x| ≤ ∑ i, |kconv (heatKernelDeriv t (ℓ i)) (F i) x| := by
  rw [distribHeatFlow_eq_of_representation hp hf ℓ hF hrep ht x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end QSH
