import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Increment
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Localization
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatDualityEndpoint
import QuantitativeStochasticHomogenization.AppD.DistributionInterchange
import QuantitativeStochasticHomogenization.AppD.HeatSemigroupDerivatives
import QuantitativeStochasticHomogenization.AppD.HeatEnergyIdentity
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatNegativeNorm

/-!
# Proposition 5.21: the endpoint duality bound for a localized distribution

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21, Step 1 (AKM 13375-13382):
"By Propositions B.13 and D.1, it suffices to show that
`∫_0^1 t^{α/2-1} sup_x |W(χ₄ P_ā(χ Φ(t, · - x)))| dt ≤ O₂(C)`" (5.52), and Step 3 (AKM 13457-13460),
the same words for (5.56).

Filled gap: (5.52) ⟹ (5.50) "by Propositions B.13 and D.1" (AKM 13375-13382): the first
inequality of (D.2) at p = ∞, applied to the heat mollification of G₄ through the endpoint lemma of
Proposition 5.14, ε → 0; B.13 is not needed at p = ∞; the boundary term t = 1 is bounded by (5.53).
(Ruling FILL of lc-chk3 on qa-275f2-form.)

The lemma is written once for a continuous linear functional `L` on the tests and the localized
functional `G(f) = L(χ f)`, `χ = euclideanCutoff 1`; it serves `G₄` (Step 1, `L = ∇₄(· e_j)`) and
`G_{2r} − G_r` (Step 3). With `u_t(x) = L(χ Φ(t, · - x))` and `M(t) = sup_x |u_t(x)|`:
* `u_ε` is continuous with Gaussian decay, so `u_ε ∈ L²` (`memLp_two_map_cutoffHeatTest`);
* the interchange (`map_eq_integral_of_apply_eq_integral`) with the test weight `f` gives
  `∫ u_ε f = L(χ (Φ(ε) ∗ f))`, and with the Gaussian weight `Φ(s, y − ·)` and the semigroup property
  gives `Φ(s) ∗ u_t = u_{t+s}` (`heatSmooth_map_cutoffHeatTest`); hence `‖Φ(t) ∗ u_ε‖_∞ ≤ M(t)`;
* the endpoint bound (E) of Proposition 5.14 (`abs_integral_mul_le_heatTimeIntegral_of_norm_le`)
  applied to `u_ε`;
* `ε → 0`: `L` is bounded on `𝓓_{B̄₂}` by finitely many derivative norms
  (`exists_abs_map_le_of_norm_iteratedFDeriv_le`), and the derivatives of `χ (f − Φ(ε) ∗ f)` are
  `O(ε)` (`exists_abs_foldr_sub_heatSmooth_le`, by the heat equation).
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Distributions Interval

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The cutoff `χ` and the compact `B̄₂` -/

theorem tsupport_euclideanCutoff_one_subset :
    tsupport (euclideanCutoff (d := d) 1) ⊆ Metric.closedBall 0 2 := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  by_contra h
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
  exact hz (euclideanCutoff_eq_zero_of_norm one_pos (by linarith))

theorem euclideanNorm_le_two_of_mem_tsupport {z : Vec d}
    (hz : z ∈ tsupport (euclideanCutoff (d := d) 1)) : euclideanNorm z ≤ 2 := by
  have h : tsupport (euclideanCutoff (d := d) 1) ⊆ {z | euclideanNorm z ≤ 2} := by
    refine closure_minimal (fun z hz => ?_)
      (isClosed_le continuous_euclideanNorm_on_vec continuous_const)
    by_contra h
    simp only [mem_ofPred_eq, not_le] at h
    exact hz (euclideanCutoff_eq_zero one_pos (by linarith))
  exact h hz

theorem closedBallCompacts_two_subset_top :
    ((closedBallCompacts 2 : TopologicalSpace.Compacts (Vec d)) : Set (Vec d)) ⊆
      (⊤ : TopologicalSpace.Opens (Vec d)) := by
  simp

/-- `χ h ∈ 𝓓_{B̄₂}` for a smooth `h`. -/
def cutoffSmoothK {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h) : 𝓓_{closedBallCompacts 2}(Vec d, ℝ) :=
  ContDiffMapSupportedIn.of_support_subset ((contDiff_euclideanCutoff 1).mul hh)
    ((subset_tsupport _).trans (tsupport_mul_subset_left.trans tsupport_euclideanCutoff_one_subset))

theorem cutoffSmoothK_apply {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h) (z : Vec d) :
    cutoffSmoothK hh z = euclideanCutoff 1 z * h z := rfl

/-- The test `χ h` for a smooth `h`. -/
def cutoffSmoothTest {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h) : NoiseTest d :=
  TestFunction.ofSupportedIn closedBallCompacts_two_subset_top (cutoffSmoothK hh)

theorem cutoffSmoothTest_apply {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h) (z : Vec d) :
    cutoffSmoothTest hh z = euclideanCutoff 1 z * h z := rfl

/-- The restriction of a functional on tests to `𝓓_{B̄₂}`. -/
def restrictTwo (L : NoiseTest d →L[ℝ] ℝ) : 𝓓_{closedBallCompacts 2}(Vec d, ℝ) →L[ℝ] ℝ :=
  L.comp (TestFunction.ofSupportedInCLM ℝ closedBallCompacts_two_subset_top)

theorem restrictTwo_cutoffSmoothK (L : NoiseTest d →L[ℝ] ℝ) {h : Vec d → ℝ}
    (hh : ContDiff ℝ ∞ h) : restrictTwo L (cutoffSmoothK hh) = L (cutoffSmoothTest hh) := rfl

/-- **`L` is bounded on `𝓓_{B̄₂}` by finitely many derivative norms**: there are `N` and `C` such
that `|L g| ≤ C B` for every test `g` supported in `B̄₂` whose derivatives of order `≤ N` are at
most `B`. -/
theorem exists_abs_map_le_of_norm_iteratedFDeriv_le (L : NoiseTest d →L[ℝ] ℝ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : NoiseTest d,
      tsupport (g : Vec d → ℝ) ⊆ Metric.closedBall 0 2 → ∀ B : ℝ, 0 ≤ B →
        (∀ i ≤ N, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ B) → |L g| ≤ C * B := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ (Vec d) ℝ ⊤ (closedBallCompacts 2))
    ((normSeminorm ℝ ℝ).comp (restrictTwo L).toLinearMap)
    (continuous_norm.comp (restrictTwo L).continuous)
  refine ⟨s.sup id, C, C.2, fun g hg B hB0 hB => ?_⟩
  set ψ : 𝓓_{closedBallCompacts 2}(Vec d, ℝ) :=
    ContDiffMapSupportedIn.of_support_subset g.contDiff ((subset_tsupport _).trans hg)
  have hψ : TestFunction.ofSupportedIn closedBallCompacts_two_subset_top ψ = g :=
    TestFunction.ext fun z => rfl
  have h := hC ψ
  simp only [Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe,
    smul_apply, NNReal.smul_def, smul_eq_mul] at h
  have h2 : (s.sup (ContDiffMapSupportedIn.seminorm ℝ (Vec d) ℝ ⊤ (closedBallCompacts 2))) ψ ≤
      B := by
    refine Seminorm.finset_sup_apply_le hB0 fun i hi => ?_
    rw [ContDiffMapSupportedIn.seminorm_apply]
    refine (BoundedContinuousFunction.norm_le hB0).2 fun z => ?_
    rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
    exact hB i (Finset.le_sup (f := id) hi) z
  have e : restrictTwo L ψ = L g := by
    change L (TestFunction.ofSupportedIn closedBallCompacts_two_subset_top ψ) = L g
    rw [hψ]
  rw [← e, ← Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left h2 C.2)

/-! ## The tests `χ Φ(t, · - x)` in `𝓓_{B̄₂}` -/

theorem contDiff_heatKernel_sub (t : ℝ) (x : Vec d) :
    ContDiff ℝ ∞ fun w => euclideanHeatKernel (d := d) t (w - x) :=
  (contDiff_euclideanHeatKernel t).comp (contDiff_id.sub contDiff_const)

/-- `χ Φ(t, · - x)` in `𝓓_{B̄₂}`. -/
def cutoffHeatK (t : ℝ) (x : Vec d) : 𝓓_{closedBallCompacts 2}(Vec d, ℝ) :=
  cutoffSmoothK (contDiff_heatKernel_sub t x)

theorem restrictTwo_cutoffHeatK (L : NoiseTest d →L[ℝ] ℝ) (t : ℝ) (x : Vec d) :
    restrictTwo L (cutoffHeatK t x) = L (cutoffHeatTest t x) := by
  change L (TestFunction.ofSupportedIn closedBallCompacts_two_subset_top (cutoffHeatK t x)) = _
  congr 1

/-- **Gaussian decay of the derivatives of `χ Φ(t, · - x)` in `x`**: for fixed `t > 0`,
`|∂_l (χ Φ(t, · - x))(z)| ≤ A exp(-|x|²/(16 t))` for `|l| ≤ N`. Leibniz's rule, the Gaussian
majorant of the derivatives of `Φ` (`abs_heatKernelDeriv_ofFn_le`), and `|z| ≤ 2` on the support of
the derivatives of `χ`. -/
theorem exists_abs_foldr_cutoffHeat_le (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Vec d, ∀ l : List (Fin d), l.length ≤ N → ∀ z,
      |l.foldr coordinateDerivative
        (fun w => euclideanCutoff 1 w * euclideanHeatKernel t (w - x)) z|
        ≤ A * Real.exp (-(euclideanSq x) / (4 * (4 * t))) := by
  have h := fun (k : ℕ) (w : Fin k → Fin d) => abs_heatKernelDeriv_ofFn_le (d := d) w
  choose Ch hCh0 hCh using h
  set MΦ : ℝ := ∑ k ∈ Finset.range (N + 1), ∑ w : Fin k → Fin d,
    Ch k w * (Real.sqrt (2 * t))⁻¹ ^ k
  have hterm : ∀ k (w : Fin k → Fin d), 0 ≤ Ch k w * (Real.sqrt (2 * t))⁻¹ ^ k := fun k w =>
    mul_nonneg (hCh0 k w) (by positivity)
  have hMΦ0 : 0 ≤ MΦ := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun w _ => hterm k w
  have hχb : ∀ n : ℕ, ∃ b, ∀ x, ‖iteratedFDeriv ℝ n (euclideanCutoff (d := d) 1) x‖ ≤ b :=
    fun n => ((contDiff_euclideanCutoff 1).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
        ((hasCompactSupport_euclideanCutoff one_pos).iteratedFDeriv n)
  choose b hb using hχb
  set Mχ : ℝ := ∑ n ∈ Finset.range (N + 1), |b n|
  have hMχ0 : 0 ≤ Mχ := Finset.sum_nonneg fun n _ => abs_nonneg _
  have hχ : ContDiff ℝ ∞ (euclideanCutoff (d := d) 1) := contDiff_euclideanCutoff 1
  set c : ℝ := (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) * Real.exp (1 / (2 * t))
  have hc0 : 0 ≤ c := by positivity
  refine ⟨2 ^ N * (Mχ * (MΦ * c)), by positivity, fun x l hl z => ?_⟩
  set G := Real.exp (-(euclideanSq x) / (4 * (4 * t)))
  have hG0 : 0 ≤ G := (Real.exp_pos _).le
  have hKx := contDiff_heatKernel_sub (d := d) t x
  have hAχ : ∀ A : List (Fin d), A.length ≤ N → |A.foldr coordinateDerivative
      (euclideanCutoff (d := d) 1) z| ≤ Mχ := by
    intro A hA
    refine (abs_foldr_le_norm_iteratedFDeriv A hχ z).trans ((hb _ z).trans ?_)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun n => |b n|)
      (fun n _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  have hBΦ : ∀ B : List (Fin d), B.length ≤ N → |B.foldr coordinateDerivative
      (fun w => euclideanHeatKernel (d := d) t (w - x)) z| ≤
        MΦ * euclideanHeatKernel (2 * t) (z - x) := by
    intro B hB
    rw [foldr_coordinateDerivative_comp_sub_const (f := euclideanHeatKernel t)]
    have hk := hCh B.length B.get t ht (z - x)
    rw [List.ofFn_get] at hk
    refine hk.trans (mul_le_mul_of_nonneg_right ?_
      (euclideanHeatKernel_nonneg (by positivity) _))
    exact (Finset.single_le_sum (f := fun w => Ch B.length w * (Real.sqrt (2 * t))⁻¹ ^ B.length)
      (fun w _ => hterm _ w) (Finset.mem_univ B.get)).trans
      (Finset.single_le_sum (f := fun k => ∑ w : Fin k → Fin d,
        Ch k w * (Real.sqrt (2 * t))⁻¹ ^ k)
        (fun k _ => Finset.sum_nonneg fun w _ => hterm k w) (Finset.mem_range.2 (by omega)))
  have hGz : euclideanNorm z ≤ 2 → euclideanHeatKernel (2 * t) (z - x) ≤ c * G := by
    intro hz
    have h1 : euclideanSq x ≤ 2 * euclideanSq z + 2 * euclideanSq (z - x) := by
      simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (z i + (z i - x i))]
    have h2 : euclideanSq z ≤ 4 := by
      have hs := Real.sq_sqrt (euclideanSq_nonneg z)
      have hn := euclideanNorm_nonneg z
      rw [euclideanNorm] at hz hn
      nlinarith
    have e1 : -(euclideanSq (z - x)) / (4 * (2 * t)) =
        (-(2 * euclideanSq (z - x))) / (16 * t) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    have e2 : 1 / (2 * t) + -(euclideanSq x) / (4 * (4 * t)) = (8 - euclideanSq x) / (16 * t) := by
      field_simp
      ring
    rw [euclideanHeatKernel, show c * G = (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
      Real.exp (1 / (2 * t) + -(euclideanSq x) / (4 * (4 * t))) by
        rw [Real.exp_add]; ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨ι, _, A, B, hcard, hlen, hLe⟩ := foldr_coordinateDerivative_mul l
  rw [congrFun (hLe (euclideanCutoff 1) _ hχ hKx) z]
  calc |∑ k, (A k).foldr coordinateDerivative (euclideanCutoff 1) z *
        (B k).foldr coordinateDerivative (fun w => euclideanHeatKernel t (w - x)) z|
      ≤ ∑ k, |(A k).foldr coordinateDerivative (euclideanCutoff 1) z *
        (B k).foldr coordinateDerivative (fun w => euclideanHeatKernel t (w - x)) z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, Mχ * (MΦ * (c * G)) := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        by_cases hz : z ∈ tsupport (euclideanCutoff (d := d) 1)
        · exact mul_le_mul (hAχ _ ((hlen k).1.trans hl)) ((hBΦ _ ((hlen k).2.trans hl)).trans
            (mul_le_mul_of_nonneg_left (hGz (euclideanNorm_le_two_of_mem_tsupport hz)) hMΦ0))
            (abs_nonneg _) hMχ0
        · have h0 : (A k).foldr coordinateDerivative (euclideanCutoff (d := d) 1) z = 0 :=
            image_eq_zero_of_notMem_tsupport fun h =>
              hz (tsupport_foldr_coordinateDerivative_subset _ _ h)
          rw [h0, abs_zero, zero_mul]
          positivity
    _ = Fintype.card ι * (Mχ * (MΦ * (c * G))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 ^ N * (Mχ * (MΦ * (c * G))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (Fintype.card ι : ℝ) ≤ 2 ^ l.length := by exact_mod_cast hcard
          _ ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hl
    _ = 2 ^ N * (Mχ * (MΦ * c)) * G := by ring

theorem natCast_pow_le_succ_pow {i N : ℕ} (hi : i ≤ N) : (d : ℝ) ^ i ≤ ((d : ℝ) + 1) ^ N :=
  (pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) i).trans
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hi)

/-- The full derivatives of order `≤ N` of `χ Φ(t, · - x)`, with Gaussian decay in `x`. -/
theorem exists_norm_iteratedFDeriv_cutoffHeat_le (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Vec d, ∀ i ≤ N, ∀ z,
      ‖iteratedFDeriv ℝ i (fun w => euclideanCutoff 1 w * euclideanHeatKernel t (w - x)) z‖ ≤
        A * Real.exp (-(euclideanSq x) / (4 * (4 * t))) := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_foldr_cutoffHeat_le (d := d) N ht
  refine ⟨((d : ℝ) + 1) ^ N * A, by positivity, fun x i hi z => ?_⟩
  have hs : ContDiff ℝ ∞ fun w => euclideanCutoff (d := d) 1 w * euclideanHeatKernel t (w - x) :=
    (contDiff_euclideanCutoff 1).mul (contDiff_heatKernel_sub t x)
  refine (norm_iteratedFDeriv_le_of_foldr_le i hs z fun l hl => hA x l (hl ▸ hi) z).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (natCast_pow_le_succ_pow hi) hA0)
    (Real.exp_pos _).le

/-- The full derivatives of order `≤ N` of `χ [Φ(t, · - y) - Φ(t, · - x)]`, Lipschitz in `x`. -/
theorem exists_norm_iteratedFDeriv_cutoffHeat_sub_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x y : Vec d, ∀ i ≤ N, ∀ z,
      ‖iteratedFDeriv ℝ i (fun w => euclideanCutoff 1 w *
        (euclideanHeatKernel t (w - y) - euclideanHeatKernel t (w - x))) z‖ ≤
          C * (t ^ (-((d : ℝ) + N + 1) / 2) * ‖x - y‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_foldr_cutoffHeat_sub_le (d := d) N
  refine ⟨((d : ℝ) + 1) ^ N * C, by positivity, fun t ht ht1 x y i hi z => ?_⟩
  have hs : ContDiff ℝ ∞ fun w => euclideanCutoff (d := d) 1 w *
      (euclideanHeatKernel t (w - y) - euclideanHeatKernel t (w - x)) :=
    (contDiff_euclideanCutoff 1).mul ((contDiff_heatKernel_sub t y).sub
      (contDiff_heatKernel_sub t x))
  refine (norm_iteratedFDeriv_le_of_foldr_le i hs z fun l hl =>
    hC t ht ht1 x y l (hl ▸ hi) z).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (natCast_pow_le_succ_pow hi) hC0)
    (by positivity)

theorem coe_cutoffHeatK_sub (t : ℝ) (x y : Vec d) :
    ((cutoffHeatK t y - cutoffHeatK t x : 𝓓_{closedBallCompacts 2}(Vec d, ℝ)) : Vec d → ℝ) =
      fun w => euclideanCutoff 1 w *
        (euclideanHeatKernel t (w - y) - euclideanHeatKernel t (w - x)) := by
  funext w
  change euclideanCutoff 1 w * euclideanHeatKernel t (w - y) -
    euclideanCutoff 1 w * euclideanHeatKernel t (w - x) = _
  ring

/-- `x ↦ D^i(χ Φ(t, · - x))` is continuous into the bounded continuous functions. -/
theorem continuous_testDerivBCF_cutoffHeatK (i : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Continuous fun x : Vec d => testDerivBCF i (cutoffHeatK t x) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_cutoffHeat_sub_le (d := d) i
  refine (LipschitzWith.of_dist_le' (K := C * t ^ (-((d : ℝ) + i + 1) / 2))
    fun y x => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
  rw [testDerivBCF_apply, coe_cutoffHeatK_sub]
  refine (hC t ht ht1 x y i le_rfl z).trans_eq ?_
  rw [norm_sub_rev]
  ring

/-- The weighted family `g(x) χ Φ(t, · - x)` has Bochner integrable derivatives. -/
theorem integrable_testDerivBCF_smul_cutoffHeatK {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {g : Vec d → ℝ} (hg : Integrable g) (i : ℕ) :
    Integrable fun x => testDerivBCF i (g x • cutoffHeatK t x) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_iteratedFDeriv_cutoffHeat_le (d := d) i ht
  simp_rw [map_smul]
  refine hg.smul_of_top_left (memLp_top_of_bound
    (continuous_testDerivBCF_cutoffHeatK i ht ht1).aestronglyMeasurable A
    (ae_of_all _ fun x => ?_))
  refine (BoundedContinuousFunction.norm_le hA0).2 fun z => ?_
  rw [testDerivBCF_apply]
  refine (hA x i le_rfl z).trans (mul_le_of_le_one_right hA0 (Real.exp_le_one_iff.2 ?_))
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (euclideanSq_nonneg x)) (by positivity)

/-! ## The interchange -/

/-- **The interchange for `L(χ ·)`**: if `h(z) = ∫ g(x) Φ(t, z - x) dx` with `g` integrable, then
`L(χ h) = ∫ g(x) L(χ Φ(t, · - x)) dx`. The weight `g` may be a test or a Gaussian. -/
theorem map_cutoffSmoothTest_eq_integral (L : NoiseTest d →L[ℝ] ℝ) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) {g : Vec d → ℝ} (hg : Integrable g) {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhg : ∀ z, h z = ∫ x, g x * euclideanHeatKernel t (z - x)) :
    L (cutoffSmoothTest hh) = ∫ x, g x * L (cutoffHeatTest t x) := by
  have hψ : ∀ z, cutoffSmoothK hh z = ∫ x, (g x • cutoffHeatK t x) z := fun z => by
    rw [cutoffSmoothK_apply, hhg z, ← integral_const_mul]
    congr 1
    funext x
    change _ = g x * (euclideanCutoff 1 z * euclideanHeatKernel t (z - x))
    ring
  have h1 := map_eq_integral_of_apply_eq_integral (restrictTwo L)
    (integrable_testDerivBCF_smul_cutoffHeatK ht ht1 hg) hψ
  rw [restrictTwo_cutoffSmoothK] at h1
  rw [h1]
  congr 1
  funext x
  rw [map_smul, restrictTwo_cutoffHeatK, smul_eq_mul]

theorem contDiff_heatSmooth_of_test {ε : ℝ} (hε : 0 < ε) (f : NoiseTest d) :
    ContDiff ℝ ∞ (heatSmooth ε (f : Vec d → ℝ)) :=
  f.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (n := ⊤)
    (integrable_euclideanHeatKernel hε).locallyIntegrable f.contDiff

/-- `∫ u_ε f = L(χ (Φ(ε) ∗ f))`. -/
theorem map_cutoffSmoothTest_heatSmooth (L : NoiseTest d →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (f : NoiseTest d) :
    L (cutoffSmoothTest (contDiff_heatSmooth_of_test hε f)) =
      ∫ x, L (cutoffHeatTest ε x) * f x := by
  rw [map_cutoffSmoothTest_eq_integral L hε hε1
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) _ fun z => by
      rw [heatSmooth_eq_kconv, kconv_apply]
      congr 1
      funext x
      ring]
  congr 1
  funext x
  ring

/-- **`Φ(s) ∗ u_t = u_{t+s}`**: the interchange with the Gaussian weight `Φ(s, y - ·)` and the
semigroup property. -/
theorem heatSmooth_map_cutoffHeatTest (L : NoiseTest d →L[ℝ] ℝ) {t s : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hs : 0 < s) (y : Vec d) :
    heatSmooth s (fun x => L (cutoffHeatTest t x)) y = L (cutoffHeatTest (t + s) y) := by
  have hg : Integrable fun x => euclideanHeatKernel (d := d) s (y - x) :=
    (integrable_euclideanHeatKernel hs).comp_sub_left y
  have e : cutoffSmoothTest (contDiff_heatKernel_sub (d := d) (t + s) y) =
      cutoffHeatTest (t + s) y := TestFunction.ext fun _ => rfl
  rw [← e, map_cutoffSmoothTest_eq_integral L ht ht1 hg _ fun z => ?_, heatSmooth_eq_kconv,
    kconv_apply]
  have h := foldr_euclideanHeatKernel_semigroup (d := d) ht hs [] z y
  simp only [List.foldr_nil] at h
  rw [h]
  congr 1
  funext x
  rw [← euclideanHeatKernel_neg s (x - y), neg_sub]
  ring

/-! ## The bounds on `u_t(x) = L(χ Φ(t, · - x))` -/

/-- `‖Φ(t) ∗ u_ε‖_∞ ≤ sup_x |u_t(x)|` for `t, ε ∈ (0, 1]`: `Φ(t) ∗ u_ε = u_{ε+t} = Φ(ε) ∗ u_t`. -/
theorem eLpNormEssSup_heatSmooth_map_cutoffHeatTest_le (L : NoiseTest d →L[ℝ] ℝ) {ε t : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    eLpNormEssSup (heatSmooth t fun x => L (cutoffHeatTest ε x)) volume ≤
      ⨆ x, ENNReal.ofReal |L (cutoffHeatTest t x)| := by
  set M := ⨆ x, ENNReal.ofReal |L (cutoffHeatTest t x)|
  rcases eq_or_ne M ⊤ with hM | hM
  · rw [hM]
    exact le_top
  have hb : ∀ x, |L (cutoffHeatTest t x)| ≤ M.toReal := fun x =>
    (ENNReal.ofReal_le_iff_le_toReal hM).mp
      (le_iSup (fun x => ENNReal.ofReal |L (cutoffHeatTest t x)|) x)
  refine (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun y => ?_)).trans
    (ENNReal.ofReal_toReal hM).le
  rw [Real.norm_eq_abs, heatSmooth_map_cutoffHeatTest L hε hε1 ht y, add_comm,
    ← heatSmooth_map_cutoffHeatTest L ht ht1 hε y]
  exact abs_heatSmooth_le_of_abs_le hε hb y

theorem tsupport_cutoffHeatTest_sub_subset (t : ℝ) (x y : Vec d) :
    tsupport ((cutoffHeatTest t y - cutoffHeatTest t x : NoiseTest d) : Vec d → ℝ) ⊆
      Metric.closedBall 0 2 := by
  have e : ((cutoffHeatTest t y - cutoffHeatTest t x : NoiseTest d) : Vec d → ℝ) =
      fun w => euclideanCutoff 1 w *
        (euclideanHeatKernel t (w - y) - euclideanHeatKernel t (w - x)) := by
    funext w
    change euclideanCutoff 1 w * euclideanHeatKernel t (w - y) -
      euclideanCutoff 1 w * euclideanHeatKernel t (w - x) = _
    ring
  rw [e]
  exact tsupport_mul_subset_left.trans tsupport_euclideanCutoff_one_subset

/-- The Gaussian tail `exp(-|x|²/(16 ε))`. -/
def gaussTail (ε : ℝ) (x : Vec d) : ℝ := Real.exp (-(euclideanSq x) / (4 * (4 * ε)))

theorem memLp_two_gaussTail {ε : ℝ} (hε : 0 < ε) : MemLp (gaussTail (d := d) ε) 2 volume := by
  have hc : 0 < (4 * Real.pi * (2 * ε)) ^ (-(d : ℝ) / 2) := by positivity
  have hG2 : Integrable fun x => gaussTail (d := d) ε x ^ 2 := by
    refine ((integrable_euclideanHeatKernel (d := d) (by positivity : 0 < 2 * ε)).div_const
      ((4 * Real.pi * (2 * ε)) ^ (-(d : ℝ) / 2))).congr (ae_of_all _ fun x => ?_)
    simp only [euclideanHeatKernel, gaussTail]
    rw [mul_div_cancel_left₀ _ hc.ne', sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hGm : Continuous (gaussTail (d := d) ε) := by
    unfold gaussTail euclideanSq dot
    fun_prop
  exact (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).2 hG2

theorem continuous_map_cutoffHeatTest (L : NoiseTest d →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : Continuous fun x => L (cutoffHeatTest ε x) := by
  obtain ⟨N, CL, hCL0, hCL⟩ := exists_abs_map_le_of_norm_iteratedFDeriv_le L
  obtain ⟨Cs, hCs0, hCs⟩ := exists_norm_iteratedFDeriv_cutoffHeat_sub_le (d := d) N
  refine (LipschitzWith.of_dist_le' (K := CL * (Cs * ε ^ (-((d : ℝ) + N + 1) / 2)))
    fun y x => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, ← map_sub]
  have hB : 0 ≤ Cs * (ε ^ (-((d : ℝ) + N + 1) / 2) * ‖y - x‖) := by positivity
  refine (hCL _ (tsupport_cutoffHeatTest_sub_subset ε x y) _ hB fun i hi z => ?_).trans_eq
    (by ring)
  have e : ((cutoffHeatTest ε y - cutoffHeatTest ε x : NoiseTest d) : Vec d → ℝ) =
      fun w => euclideanCutoff 1 w *
        (euclideanHeatKernel ε (w - y) - euclideanHeatKernel ε (w - x)) := by
    funext w
    change euclideanCutoff 1 w * euclideanHeatKernel ε (w - y) -
      euclideanCutoff 1 w * euclideanHeatKernel ε (w - x) = _
    ring
  rw [e]
  have h := hCs ε hε hε1 x y i hi z
  rwa [norm_sub_rev] at h

/-- **`u_ε ∈ L²`**: it is Lipschitz and has Gaussian decay. -/
theorem memLp_two_map_cutoffHeatTest (L : NoiseTest d →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    MemLp (fun x => L (cutoffHeatTest ε x)) (ENNReal.ofReal 2) volume := by
  obtain ⟨N, CL, hCL0, hCL⟩ := exists_abs_map_le_of_norm_iteratedFDeriv_le L
  obtain ⟨A, hA0, hA⟩ := exists_norm_iteratedFDeriv_cutoffHeat_le (d := d) N hε
  rw [ENNReal.ofReal_ofNat]
  refine ((memLp_two_gaussTail (d := d) hε).const_mul (CL * A)).of_le
    (continuous_map_cutoffHeatTest L hε hε1).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hGx : 0 ≤ gaussTail (d := d) ε x := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hCL0 hA0) hGx)]
  have e : ((cutoffHeatTest ε x : NoiseTest d) : Vec d → ℝ) =
      fun w => euclideanCutoff 1 w * euclideanHeatKernel ε (w - x) := rfl
  have hs : tsupport ((cutoffHeatTest ε x : NoiseTest d) : Vec d → ℝ) ⊆ Metric.closedBall 0 2 := by
    rw [e]
    exact tsupport_mul_subset_left.trans tsupport_euclideanCutoff_one_subset
  refine (hCL _ hs _ (mul_nonneg hA0 hGx) fun i hi z => ?_).trans_eq ?_
  · rw [e]
    exact hA x i hi z
  · ring

/-! ## The limit `ε → 0` -/

/-- `|Φ(ε) ∗ φ - φ| ≤ ε sup |Δφ|`, by the heat equation (`heatKernelConvolution_sub_initial`). -/
theorem abs_heatSmooth_sub_le {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    {M : ℝ} (hM : ∀ y, |coordLaplacianFderiv φ y| ≤ M) {ε : ℝ} (hε : 0 < ε) (z : Vec d) :
    |heatSmooth ε φ z - φ z| ≤ ε * M := by
  have e : heatSmooth ε φ z = heatKernelConvolution ε φ z := by
    rw [heatKernelConvolution, ite_eq_right hε.ne', heatSmooth_eq_kconv, kconv_apply]
    congr 1
    funext x
    rw [mul_comm, ← euclideanHeatKernel_neg ε (z - x), neg_sub]
  rw [e, heatKernelConvolution_sub_initial (hφ.of_le (by simp)) hcφ z hε.le]
  have hb : ∀ t ∈ Ι (0 : ℝ) ε, ‖heatKernelConvolution t (coordLaplacianFderiv φ) z‖ ≤ M := by
    intro t ht
    rw [Set.uIoc_of_le hε.le] at ht
    rw [heatKernelConvolution_eq_scaled_nonneg ht.1.le]
    calc ‖∫ w, euclideanHeatKernel 1 w * coordLaplacianFderiv φ (Real.sqrt t • w + z)‖
        ≤ ∫ w, euclideanHeatKernel (d := d) 1 w * M := by
          refine norm_integral_le_of_norm_le
            ((integrable_euclideanHeatKernel one_pos).mul_const M)
            (Eventually.of_forall fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg zero_le_one w)]
          exact mul_le_mul_of_nonneg_left (hM _) (euclideanHeatKernel_nonneg zero_le_one w)
      _ = M := by rw [integral_mul_const, integral_euclideanHeatKernel one_pos, one_mul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hε] at h
  linarith

/-- **The derivatives of `f - Φ(ε) ∗ f` are `O(ε)`** for a smooth compactly supported `f`. -/
theorem exists_abs_foldr_sub_heatSmooth_le {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcf : HasCompactSupport f) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ l : List (Fin d), l.length ≤ N → ∀ z,
      |l.foldr coordinateDerivative (fun w => f w - heatSmooth ε f w) z| ≤ ε * B := by
  have hb : ∀ n : ℕ, ∃ b, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ b := fun n =>
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hcf.iteratedFDeriv n)
  choose b hb using hb
  set S : ℝ := ∑ n ∈ Finset.range (N + 3), |b n|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => abs_nonneg _
  refine ⟨d * S, by positivity, fun ε hε l hl z => ?_⟩
  have hsm : ContDiff ℝ ∞ (heatSmooth ε f) :=
    hcf.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (n := ⊤)
      (integrable_euclideanHeatKernel hε).locallyIntegrable hf
  rw [foldr_coordinateDerivative_sub l hf hsm, foldr_coordinateDerivative_heatSmooth hε hf hcf l,
    abs_sub_comm]
  have hs := foldr_coordinateDerivative_smooth hf hcf l
  refine abs_heatSmooth_sub_le hs.1 hs.2 (fun y => ?_) hε z
  have e : coordLaplacianFderiv (l.foldr coordinateDerivative f) y =
      ∑ i : Fin d, ([i, i] ++ l).foldr coordinateDerivative f y := rfl
  have hi : ∀ i : Fin d, |([i, i] ++ l).foldr coordinateDerivative f y| ≤ S := fun i => by
    refine (abs_foldr_le_norm_iteratedFDeriv _ hf y).trans ((hb _ y).trans ?_)
    refine (le_abs_self _).trans (Finset.single_le_sum (f := fun n => |b n|)
      (fun n _ => abs_nonneg _) (Finset.mem_range.2 ?_))
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Leibniz's rule with `χ`**: if the derivatives of order `≤ N` of `h` are at most `B`, those of
`χ h` are at most `C B`. -/
theorem exists_abs_foldr_cutoff_mul_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Vec d → ℝ, ContDiff ℝ ∞ h → ∀ B : ℝ,
      (∀ l : List (Fin d), l.length ≤ N → ∀ z, |l.foldr coordinateDerivative h z| ≤ B) →
        ∀ l : List (Fin d), l.length ≤ N → ∀ z,
          |l.foldr coordinateDerivative (fun w => euclideanCutoff 1 w * h w) z| ≤ C * B := by
  have hχb : ∀ n : ℕ, ∃ b, ∀ x, ‖iteratedFDeriv ℝ n (euclideanCutoff (d := d) 1) x‖ ≤ b :=
    fun n => ((contDiff_euclideanCutoff 1).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
        ((hasCompactSupport_euclideanCutoff one_pos).iteratedFDeriv n)
  choose b hb using hχb
  set Mχ : ℝ := ∑ n ∈ Finset.range (N + 1), |b n|
  have hMχ0 : 0 ≤ Mχ := Finset.sum_nonneg fun n _ => abs_nonneg _
  have hχ : ContDiff ℝ ∞ (euclideanCutoff (d := d) 1) := contDiff_euclideanCutoff 1
  refine ⟨2 ^ N * Mχ, by positivity, fun h hh B hB l hl z => ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB [] (Nat.zero_le N) z)
  have hAχ : ∀ A : List (Fin d), A.length ≤ N → |A.foldr coordinateDerivative
      (euclideanCutoff (d := d) 1) z| ≤ Mχ := by
    intro A hA
    refine (abs_foldr_le_norm_iteratedFDeriv A hχ z).trans ((hb _ z).trans ?_)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun n => |b n|)
      (fun n _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  obtain ⟨ι, _, A, B', hcard, hlen, hLe⟩ := foldr_coordinateDerivative_mul l
  rw [congrFun (hLe (euclideanCutoff 1) h hχ hh) z]
  calc |∑ k, (A k).foldr coordinateDerivative (euclideanCutoff 1) z *
        (B' k).foldr coordinateDerivative h z|
      ≤ ∑ k, |(A k).foldr coordinateDerivative (euclideanCutoff 1) z *
        (B' k).foldr coordinateDerivative h z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, Mχ * B := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hAχ _ ((hlen k).1.trans hl)) (hB _ ((hlen k).2.trans hl) z)
          (abs_nonneg _) hMχ0
    _ = Fintype.card ι * (Mχ * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 ^ N * (Mχ * B) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (Fintype.card ι : ℝ) ≤ 2 ^ l.length := by exact_mod_cast hcard
          _ ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hl
    _ = 2 ^ N * Mχ * B := by ring

/-- `|L(χ f) - L(χ (Φ(ε) ∗ f))| ≤ K ε`. -/
theorem exists_abs_map_cutoffTest_sub_le (L : NoiseTest d →L[ℝ] ℝ) (f : NoiseTest d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, ∀ hε : 0 < ε,
      |L (cutoffTest f) - L (cutoffSmoothTest (contDiff_heatSmooth_of_test hε f))| ≤ ε * K := by
  obtain ⟨N, CL, hCL0, hCL⟩ := exists_abs_map_le_of_norm_iteratedFDeriv_le L
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_abs_foldr_cutoff_mul_le (d := d) N
  obtain ⟨B, hB0, hB⟩ := exists_abs_foldr_sub_heatSmooth_le f.contDiff f.hasCompactSupport N
  refine ⟨CL * (((d : ℝ) + 1) ^ N * (Cχ * B)), by positivity, fun ε hε => ?_⟩
  have hsm := contDiff_heatSmooth_of_test hε f
  have e : ((cutoffTest f - cutoffSmoothTest hsm : NoiseTest d) : Vec d → ℝ) =
      fun w => euclideanCutoff 1 w * (f w - heatSmooth ε f w) := by
    funext w
    change euclideanCutoff 1 w * f w - euclideanCutoff 1 w * heatSmooth ε f w = _
    ring
  have hD : ContDiff ℝ ∞ fun w => f w - heatSmooth ε (f : Vec d → ℝ) w := f.contDiff.sub hsm
  have hs : tsupport ((cutoffTest f - cutoffSmoothTest hsm : NoiseTest d) : Vec d → ℝ) ⊆
      Metric.closedBall 0 2 := by
    rw [e]
    exact tsupport_mul_subset_left.trans tsupport_euclideanCutoff_one_subset
  have hB0 : 0 ≤ ((d : ℝ) + 1) ^ N * (Cχ * B) * ε := by positivity
  rw [← map_sub]
  refine (hCL _ hs _ hB0 fun i hi z => ?_).trans_eq (by ring)
  rw [e]
  refine (norm_iteratedFDeriv_le_of_foldr_le i ((contDiff_euclideanCutoff 1).mul hD) z
    fun l hl => hCχ _ hD (ε * B) (fun l' hl' z' => hB ε hε l' hl' z') l (hl ▸ hi) z).trans ?_
  rw [show ((d : ℝ) + 1) ^ N * (Cχ * B) * ε = ((d : ℝ) + 1) ^ N * (Cχ * (ε * B)) by ring]
  exact mul_le_mul_of_nonneg_right (natCast_pow_le_succ_pow hi) (by positivity)

/-! ## The endpoint duality bound for `L(χ ·)` -/

/-- **The endpoint duality bound for a localized functional** (HD1). For `α ≥ 0` there is
`C(d, α)` such that, for every continuous linear functional `L` on the tests and every test `f`
supported in `{‖z‖ ≤ R}`,
`|L(χ f)| ≤ C (∫_0^1 t^{α/2-1} sup_x |L(χ Φ(t, · - x))| dt + sup_x |L(χ Φ(1, · - x))|)
‖f‖_{W^{α,1}}`,
with the test norm of (5.20). For `L = ∇₄(· e_j)` the time integral is the left side of (5.52).

Filled gap: (5.52) ⟹ (5.50) "by Propositions B.13 and D.1" (AKM 13375-13382): the first
inequality of (D.2) at p = ∞, applied to the heat mollification of G₄ through the endpoint lemma of
Proposition 5.14, ε → 0; B.13 is not needed at p = ∞; the boundary term t = 1 is bounded by (5.53).
-/
theorem exists_abs_map_cutoffTest_le_heatTimeIntegral (α : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 ≤ R → ∀ (L : NoiseTest d →L[ℝ] ℝ) (f : NoiseTest d),
      (∀ z ∈ tsupport (f : Vec d → ℝ), ‖z‖ ≤ R) →
        ENNReal.ofReal |L (cutoffTest f)| ≤ ENNReal.ofReal C *
          ((∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ ((α : ℝ) / 2 - 1)) *
              ⨆ x, ENNReal.ofReal |L (cutoffHeatTest t x)|) +
            ⨆ x, ENNReal.ofReal |L (cutoffHeatTest 1 x)|) * smoothSobolevOneNorm α f := by
  obtain ⟨C, hC, hE⟩ := abs_integral_mul_le_heatTimeIntegral_of_norm_le (d := d) α
  refine ⟨C, hC, fun {R} hR L f hf => ?_⟩
  set X := (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ ((α : ℝ) / 2 - 1)) *
      ⨆ x, ENNReal.ofReal |L (cutoffHeatTest t x)|) +
    ⨆ x, ENNReal.ofReal |L (cutoffHeatTest 1 x)| with hX
  obtain ⟨K, hK0, hK⟩ := exists_abs_map_cutoffTest_sub_le L f
  have hstep : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ENNReal.ofReal |L (cutoffTest f)| ≤
      ENNReal.ofReal C * X * smoothSobolevOneNorm α f + ENNReal.ofReal (ε * K) := by
    intro ε hε hε1
    have ha : ENNReal.ofReal |L (cutoffSmoothTest (contDiff_heatSmooth_of_test hε f))| ≤
        ENNReal.ofReal C * X * smoothSobolevOneNorm α f := by
      rw [map_cutoffSmoothTest_heatSmooth L hε hε1 f]
      refine (hE hR (by norm_num : (1 : ℝ) < 2) _ (memLp_two_map_cutoffHeatTest L hε hε1) f
        hf).trans (mul_le_mul' (mul_le_mul' le_rfl (add_le_add ?_ ?_)) le_rfl)
      · exact setLIntegral_mono' measurableSet_Ioc fun t ht => mul_le_mul' le_rfl
          (eLpNormEssSup_heatSmooth_map_cutoffHeatTest_le L hε hε1 ht.1 ht.2)
      · exact eLpNormEssSup_heatSmooth_map_cutoffHeatTest_le L hε hε1 one_pos le_rfl
    have hb := hK ε hε
    calc ENNReal.ofReal |L (cutoffTest f)|
        ≤ ENNReal.ofReal (|L (cutoffSmoothTest (contDiff_heatSmooth_of_test hε f))| + ε * K) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := abs_sub_abs_le_abs_sub (L (cutoffTest f))
            (L (cutoffSmoothTest (contDiff_heatSmooth_of_test hε f)))
          linarith
      _ = ENNReal.ofReal |L (cutoffSmoothTest (contDiff_heatSmooth_of_test hε f))| +
          ENNReal.ofReal (ε * K) := ENNReal.ofReal_add (abs_nonneg _) (by positivity)
      _ ≤ _ := add_le_add ha le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ' : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ
  set ε := min 1 ((δ : ℝ) / (K + 1))
  have hε : 0 < ε := lt_min one_pos (div_pos hδ' (by positivity))
  refine (hstep ε hε (min_le_left _ _)).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ε * K ≤ (δ : ℝ) / (K + 1) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK0
    _ ≤ (δ : ℝ) / (K + 1) * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = δ := div_mul_cancel₀ _ (by positivity)

end QSH.WhiteNoise
