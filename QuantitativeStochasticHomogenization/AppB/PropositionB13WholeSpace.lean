import QuantitativeStochasticHomogenization.AppB.PropositionB13WholeSpaceStatement
import QuantitativeStochasticHomogenization.AppD.PropositionD5
import QuantitativeStochasticHomogenization.AppD.PropositionD2Fractional
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatDualityEndpoint

/-!
# Proposition B.13 on `ℝ^d` with the norm, `q > p`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.13 (p. 469). Filled gap (cited result): the print gives
no proof of Proposition B.13; it cites [1, Theorem 7.58] and Proposition B.14 (p. 469).
On `ℝ^d` with the norm the library proves the case `q > p` directly through Proposition D.5
(pp. 495–496) and (D.4) of Proposition D.2 (p. 482).

The step from `L^p` to `L^q`, `q > p`, on the heat flow:

* `∂^l Φ(τ + s) ∗ u = Φ(τ) ∗ (∂^l Φ(s) ∗ u)` (`kconv_heatKernelDeriv_add_eq`);
* Young's inequality `‖Φ(τ) ∗ f‖_{L^q} ≤ ‖Φ(τ)‖_∞^{1/p - 1/q} ‖f‖_{L^p}`, from `∫ Φ(τ) = 1` and
  `Φ(τ) ≤ (4πτ)^{-d/2}` (`lintegral_conv_rpow_le_of_le`), so that
  `‖∇^k Φ(τ + s) ∗ u‖_{L^q} ≤ C τ^{-d(1/p - 1/q)/2} ‖∇^k Φ(s) ∗ u‖_{L^p}`
  (`lintegral_heatGradSq_rpow_le`);
* averaging over `s ∈ [t/4, t/2]` (`ℓ^p ⊂ ℓ^q` on dyadic times,
  `lintegral_Ioi_inv_mul_setLIntegral_Icc_le`): the time integral of D.5 at order `β`, exponent `q`,
  is bounded by the `q/p` power of the time integral of (D.4) at order `α`, exponent `p`, when
  `β ≤ α - d(1/p - 1/q)` (`lintegral_heatGradSq_one_rpow_le`).

Assembly (`proposition_B_13_whole_space_of_lt`): D.5 with `m = 0` and (D.4) give
`[u]_{β,q} ≤ A ‖u‖_q + B [u]_{α,p}` on `L^p ∩ L^q` (`b13_seminorm_le_of_memLp`); `‖u‖_q` is absorbed
through `‖u‖_q ≤ ε [u]_{β,q} + L_ε ‖u‖_p` (`b13_eLpNorm_le`, `u = Φ(2t) ∗ u + (u − Φ(2t) ∗ u)`
under the integral); a measurable `u ∈ L^p` is reached by the truncations `max (min u N) (-N)`
and Fatou's lemma.
-/

open MeasureTheory Set Filter

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Young's inequality `L^p → L^q`** for a kernel with `∫ K = 1` and `K ≤ M`:
`∫ (K ∗ f)^q ≤ M^{q/p - 1} (∫ f^p)^{q/p}`. -/
theorem lintegral_conv_rpow_le_of_le {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {K f : Vec d → ℝ≥0∞} (hK : Measurable K) (hf : Measurable f) (hK1 : ∫⁻ z, K z = 1)
    {M : ℝ≥0∞} (hKM : ∀ z, K z ≤ M) :
    ∫⁻ x, (∫⁻ y, K (x - y) * f y) ^ q ≤ M ^ (q / p - 1) * (∫⁻ y, f y ^ p) ^ (q / p) := by
  have hp0 : 0 < p := by linarith
  have hs : 0 ≤ q / p - 1 := by rw [sub_nonneg, le_div_iff₀ hp0]; linarith
  set A := ∫⁻ y, f y ^ p with hA
  have hKx : ∀ x : Vec d, ∫⁻ y, K (x - y) = 1 := fun x => by
    rw [lintegral_sub_left_eq_self K x, hK1]
  have hJ : ∀ x, (∫⁻ y, K (x - y) * f y) ^ p ≤ ∫⁻ y, K (x - y) * f y ^ p := fun x => by
    have h := lintegral_mul_rpow_le hp (μ := volume) (w := fun y => K (x - y)) (f := f)
      (hK.comp (measurable_const.sub measurable_id)).aemeasurable hf.aemeasurable
    rwa [hKx, ENNReal.one_rpow, one_mul] at h
  have hsup : ∀ x, ∫⁻ y, K (x - y) * f y ^ p ≤ M * A := fun x =>
    (lintegral_mono fun y => by gcongr; exact hKM _).trans_eq
      (lintegral_const_mul _ (hf.pow_const _))
  have hm : Measurable (Function.uncurry fun (x y : Vec d) => K (x - y) * f y ^ p) :=
    (hK.comp (measurable_fst.sub measurable_snd)).mul ((hf.comp measurable_snd).pow_const _)
  have hint : ∫⁻ x, ∫⁻ y, K (x - y) * f y ^ p = A := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have h : ∀ y, ∫⁻ x, K (x - y) * f y ^ p = f y ^ p := fun y => by
      rw [lintegral_mul_const (f y ^ p)
        (show Measurable fun x : Vec d => K (x - y) from hK.comp (measurable_id.sub_const y)),
        lintegral_sub_right_eq_self K y, hK1, one_mul]
    simp_rw [h, hA]
  calc ∫⁻ x, (∫⁻ y, K (x - y) * f y) ^ q
      = ∫⁻ x, ((∫⁻ y, K (x - y) * f y) ^ p) ^ (q / p - 1) *
          (∫⁻ y, K (x - y) * f y) ^ p := by
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp0.le hs) hp0.le]
        congr 1
        field_simp
        ring
    _ ≤ ∫⁻ x, (M * A) ^ (q / p - 1) * ∫⁻ y, K (x - y) * f y ^ p :=
        lintegral_mono fun x => mul_le_mul' (ENNReal.rpow_le_rpow ((hJ x).trans (hsup x)) hs)
          (hJ x)
    _ = (M * A) ^ (q / p - 1) * A := by
        rw [lintegral_const_mul _ (show Measurable fun x : Vec d => ∫⁻ y, K (x - y) * f y ^ p
          from hm.lintegral_prod_right'), hint]
    _ = M ^ (q / p - 1) * A ^ (q / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs, mul_assoc]
        congr 1
        conv_rhs => rw [show q / p = (q / p - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ hs zero_le_one, ENNReal.rpow_one]

/-- `∂^l Φ(τ + s)(x - z) = ∫ Φ(τ)(x - y) ∂^l Φ(s)(y - z) dy`. -/
theorem heatKernelDeriv_add_sub_eq {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) (l : List (Fin d))
    (x z : Vec d) :
    heatKernelDeriv (τ + s) l (x - z) =
      ∫ y, euclideanHeatKernel τ (x - y) * heatKernelDeriv s l (y - z) := by
  have h := foldr_euclideanHeatKernel_semigroup hs hτ l x z
  rw [add_comm s τ] at h
  unfold heatKernelDeriv
  rw [h, ← integral_sub_left_eq_self _ volume (x + z)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [show x - (x + z - y) = y - z by abel, show x + z - y - z = x - y by abel, mul_comm]

/-- **The semigroup property** for `u ∈ L^q`: `∂^l Φ(τ + s) ∗ u = Φ(τ) ∗ (∂^l Φ(s) ∗ u)`. -/
theorem kconv_heatKernelDeriv_add_eq {q : ℝ} (hq : 1 ≤ q) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    (l : List (Fin d)) {u : Vec d → ℝ} (hum : Measurable u)
    (hu : MemLp u (ENNReal.ofReal q) volume) (x : Vec d) :
    kconv (heatKernelDeriv (τ + s) l) u x =
      ∫ y, euclideanHeatKernel τ (x - y) * kconv (heatKernelDeriv s l) u y := by
  obtain ⟨CB, -, hCB⟩ := abs_foldr_euclideanHeatKernel_le (d := d) hs l
  have huq : Integrable (fun z => |u z| ^ q) := by
    have h := hu.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at h
    simpa only [Real.norm_eq_abs] using h
  have hBi : Integrable (heatKernelDeriv s l) := integrable_heatKernelDeriv hs l
  have hAi : Integrable (fun z : Vec d => euclideanHeatKernel τ z) :=
    integrable_euclideanHeatKernel hτ
  have hAc := continuous_euclideanHeatKernel (d := d) τ
  have hBc : Continuous (heatKernelDeriv s l) := continuous_heatKernelDeriv _ _
  set KB := (∫ z, |heatKernelDeriv s l z|) + CB * ∫ z, |u z| ^ q with hKB
  have hzint : ∀ y, Integrable (fun z => heatKernelDeriv s l (y - z) * u z) := fun y =>
    integrable_mul_of_bound_of_memLp (K := fun z => heatKernelDeriv s l (y - z)) hq
      (hBi.comp_sub_left y) (hBc.comp (continuous_const.sub continuous_id))
      (fun z => hCB (y - z)) hu
  have hzbound : ∀ y, ∫ z, |heatKernelDeriv s l (y - z)| * |u z| ≤ KB := by
    intro y
    have h1 : ∀ z, |heatKernelDeriv s l (y - z)| * |u z| ≤
        |heatKernelDeriv s l (y - z)| + CB * |u z| ^ q := by
      intro z
      have := abs_le_one_add_abs_rpow hq (u z)
      calc |heatKernelDeriv s l (y - z)| * |u z|
          ≤ |heatKernelDeriv s l (y - z)| * (1 + |u z| ^ q) := by gcongr
        _ = |heatKernelDeriv s l (y - z)| + |heatKernelDeriv s l (y - z)| * |u z| ^ q := by
            ring
        _ ≤ |heatKernelDeriv s l (y - z)| + CB * |u z| ^ q := by
            gcongr
            exact hCB _
    have hi1 : Integrable (fun z => |heatKernelDeriv s l (y - z)| * |u z|) := by
      simpa only [abs_mul] using (hzint y).abs
    calc ∫ z, |heatKernelDeriv s l (y - z)| * |u z|
        ≤ ∫ z, (|heatKernelDeriv s l (y - z)| + CB * |u z| ^ q) :=
          integral_mono hi1 ((hBi.comp_sub_left y).abs.add (huq.const_mul CB)) h1
      _ = KB := by
          rw [integral_add (hBi.comp_sub_left y).abs (huq.const_mul CB), integral_const_mul,
            integral_sub_left_eq_self (fun z => |heatKernelDeriv s l z|) volume y, hKB]
  have hmeas : AEStronglyMeasurable (fun p : Vec d × Vec d =>
      euclideanHeatKernel τ (x - p.1) * (heatKernelDeriv s l (p.1 - p.2) * u p.2))
      (volume.prod volume) :=
    ((hAc.comp (continuous_const.sub continuous_fst)).measurable.mul
      ((hBc.comp (continuous_fst.sub continuous_snd)).measurable.mul
        (hum.comp measurable_snd))).aestronglyMeasurable
  have hprod : Integrable (fun p : Vec d × Vec d => euclideanHeatKernel τ (x - p.1) *
      (heatKernelDeriv s l (p.1 - p.2) * u p.2)) (volume.prod volume) := by
    refine (integrable_prod_iff hmeas).2 ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (hzint y).const_mul (euclideanHeatKernel τ (x - y))
    · refine ((hAi.comp_sub_left x).abs.mul_const KB).mono' hmeas.norm.integral_prod_right'
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      simp_rw [norm_mul, Real.norm_eq_abs]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hzbound y) (abs_nonneg _)
  rw [kconv_apply]
  calc ∫ z, heatKernelDeriv (τ + s) l (x - z) * u z
      = ∫ z, ∫ y, euclideanHeatKernel τ (x - y) * (heatKernelDeriv s l (y - z) * u z) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        rw [heatKernelDeriv_add_sub_eq hτ hs l x z, ← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    _ = ∫ y, ∫ z, euclideanHeatKernel τ (x - y) * (heatKernelDeriv s l (y - z) * u z) :=
        (integral_integral_swap hprod).symm
    _ = ∫ y, euclideanHeatKernel τ (x - y) * kconv (heatKernelDeriv s l) u y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [integral_const_mul, kconv_apply]

/-- `y ↦ |∇^k Φ(s) ∗ u|²(y)` is measurable for `s > 0`. -/
private theorem measurable_heatGradSq_b13 (k : ℕ) {u : Vec d → ℝ} (hum : Measurable u) {s : ℝ}
    (hs : 0 < s) : Measurable (fun y => heatGradSq k s u y) := by
  obtain ⟨H, hHm, hH⟩ := exists_measurable_heatGradSq k hum.aestronglyMeasurable
  rw [show (fun y => heatGradSq k s u y) = fun y => H (s, y) from funext fun y => hH s hs y]
  exact hHm.comp measurable_prodMk_left

/-- **The pointwise semigroup bound**:
`|∇^k Φ(τ + s) ∗ u|(x) ≤ d^k ∫ Φ(τ, x - y) |∇^k Φ(s) ∗ u|(y) dy`. -/
theorem ofReal_sqrt_heatGradSq_add_le {q : ℝ} (hq : 1 ≤ q) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    (k : ℕ) {u : Vec d → ℝ} (hum : Measurable u) (hu : MemLp u (ENNReal.ofReal q) volume)
    (x : Vec d) :
    ENNReal.ofReal (Real.sqrt (heatGradSq k (τ + s) u x)) ≤
      ENNReal.ofReal ((d : ℝ) ^ k) * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel τ (x - y)) *
        ENNReal.ofReal (Real.sqrt (heatGradSq k s u y)) := by
  have hterm : ∀ w : Fin k → Fin d,
      ENNReal.ofReal |kconv (heatKernelDeriv (τ + s) (List.ofFn w)) u x| ≤
        ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel τ (x - y)) *
          ENNReal.ofReal (Real.sqrt (heatGradSq k s u y)) := by
    intro w
    rw [kconv_heatKernelDeriv_add_eq hq hτ hs _ hum hu x, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (euclideanHeatKernel_nonneg hτ.le _)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt ?_))
    unfold heatGradSq
    exact Finset.single_le_sum (f := fun w => kconv (heatKernelDeriv s (List.ofFn w)) u y ^ 2)
      (fun w _ => sq_nonneg _) (Finset.mem_univ w)
  calc ENNReal.ofReal (Real.sqrt (heatGradSq k (τ + s) u x))
      ≤ ∑ w : Fin k → Fin d,
          ENNReal.ofReal |kconv (heatKernelDeriv (τ + s) (List.ofFn w)) u x| := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => abs_nonneg _]
        exact ENNReal.ofReal_le_ofReal (sqrt_sum_sq_le_sum_abs _ _)
    _ ≤ ∑ _w : Fin k → Fin d, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel τ (x - y)) *
          ENNReal.ofReal (Real.sqrt (heatGradSq k s u y)) :=
        Finset.sum_le_sum fun w _ => hterm w
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
        norm_cast

/-- **The `L^p → L^q` step on the heat flow**:
`∫ |∇^k Φ(τ + s) ∗ u|^q ≤ d^{kq} ((4πτ)^{-d/2})^{q/p - 1} (∫ |∇^k Φ(s) ∗ u|^p)^{q/p}`. -/
theorem lintegral_heatGradSq_rpow_le {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) {τ s : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (k : ℕ) {u : Vec d → ℝ} (hum : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) volume) :
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq k (τ + s) u x)) ^ q ≤
      ENNReal.ofReal ((d : ℝ) ^ k) ^ q *
        (ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(d : ℝ) / 2)) ^ (q / p - 1) *
          (∫⁻ y, ENNReal.ofReal (Real.sqrt (heatGradSq k s u y)) ^ p) ^ (q / p)) := by
  have hq0 : 0 ≤ q := by linarith
  set K : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (euclideanHeatKernel τ z) with hKdef
  set f : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt (heatGradSq k s u y)) with hf
  have hKm : Measurable K := (continuous_euclideanHeatKernel τ).measurable.ennreal_ofReal
  have hfm : Measurable f := (measurable_heatGradSq_b13 k hum hs).sqrt.ennreal_ofReal
  have hY := lintegral_conv_rpow_le_of_le hp hpq hKm hfm
    (lintegral_ofReal_euclideanHeatKernel_appD hτ)
    (fun z => ENNReal.ofReal_le_ofReal (euclideanHeatKernel_le_const hτ z))
  calc ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq k (τ + s) u x)) ^ q
      ≤ ∫⁻ x, (ENNReal.ofReal ((d : ℝ) ^ k) * ∫⁻ y, K (x - y) * f y) ^ q :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow
          (ofReal_sqrt_heatGradSq_add_le hp.le hτ hs k hum hu x) hq0
    _ = ENNReal.ofReal ((d : ℝ) ^ k) ^ q * ∫⁻ x, (∫⁻ y, K (x - y) * f y) ^ q := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
        exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)
    _ ≤ _ := by gcongr

/-- **Averaging over `s ∈ [t/4, t/2]`**: `∫_0^∞ (∫_{t/4}^{t/2} w(s) ds) dt/t ≤ ∫_0^∞ w(s) ds`
(Tonelli; `∫_{2s}^{4s} dt/t ≤ 1`). -/
theorem lintegral_Ioi_inv_mul_setLIntegral_Icc_le {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / t) * ∫⁻ s in Icc (t / 4) (t / 2), w s ≤
      ∫⁻ s in Ioi (0 : ℝ), w s := by
  set S : Set (ℝ × ℝ) := {z | z.1 / 4 ≤ z.2} ∩ {z | z.2 ≤ z.1 / 2} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_le (measurable_fst.div_const 4) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.div_const 2))
  set F : ℝ × ℝ → ℝ≥0∞ := S.indicator fun z => ENNReal.ofReal (1 / z.1) * w z.2 with hF
  have hFm : Measurable F := (Measurable.ennreal_ofReal (measurable_const.div measurable_fst)
    |>.mul (hw.comp measurable_snd)).indicator hSm
  have h1 : ∀ t, ENNReal.ofReal (1 / t) * ∫⁻ s in Icc (t / 4) (t / 2), w s =
      ∫⁻ s, F (t, s) := fun t => by
    rw [← lintegral_const_mul _ hw, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    simp only [hF, hS, Set.indicator, Set.mem_Icc, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have h2 : ∀ s, ∫⁻ t in Ioi (0 : ℝ), F (t, s) ≤ (Ioi (0 : ℝ)).indicator w s := by
    intro s
    rcases le_or_gt s 0 with hs | hs
    · refine le_of_eq_of_le ?_ zero_le
      refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_).trans
        (lintegral_zero)
      have : ¬ (t / 4 ≤ s) := by intro h; linarith
      simp [hF, hS, this]
    rw [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
    calc ∫⁻ t in Ioi (0 : ℝ), F (t, s)
        ≤ ∫⁻ t, (Icc (2 * s) (4 * s)).indicator (fun _ => ENNReal.ofReal (1 / (2 * s)) * w s) t :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t => by
            simp only [hF, hS, Set.indicator, Set.mem_Icc, Set.mem_inter_iff, Set.mem_ofPred_eq]
            split_ifs with h h'
            · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
              exact one_div_le_one_div_of_le (by linarith) (by linarith)
            · exact absurd ⟨by linarith, by linarith⟩ h'
            · exact zero_le
            · exact le_rfl)
      _ = w s := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
            mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show 1 / (2 * s) * (4 * s - 2 * s) = 1 by field_simp; ring, ENNReal.ofReal_one,
            mul_one]
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / t) * ∫⁻ s in Icc (t / 4) (t / 2), w s
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s, F (t, s) := by simp_rw [h1]
    _ = ∫⁻ s, ∫⁻ t in Ioi (0 : ℝ), F (t, s) := lintegral_lintegral_swap hFm.aemeasurable
    _ ≤ ∫⁻ s, (Ioi (0 : ℝ)).indicator w s := lintegral_mono h2
    _ = ∫⁻ s in Ioi (0 : ℝ), w s := lintegral_indicator measurableSet_Ioi w

/-- The exponent bookkeeping of the step `L^p → L^q`: for `0 < t ≤ 4s`, `s ≤ 1`,
`t^{q(1-β)/2} ((4πs)^{-d/2})^{q/p - 1} ≤ 4^{q(1-β)/2} (4π)^{-d(q/p - 1)/2} (s^{p(1-α)/2})^{q/p}`
when `β ≤ α - d(1/p - 1/q)`. -/
private theorem b13_weight_le {α β p q s t : ℝ} (hβ1 : β < 1) (hp : 0 < p) (hpq : p ≤ q)
    (hβ : β ≤ α - d * (1 / p - 1 / q)) (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) (hts : t ≤ 4 * s) :
    t ^ (q * (1 - β) / 2) * ((4 * Real.pi * s) ^ (-(d : ℝ) / 2)) ^ (q / p - 1) ≤
      4 ^ (q * (1 - β) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (q / p - 1)) *
        (s ^ (p * (1 - α) / 2)) ^ (q / p) := by
  have hq : 0 < q := by linarith
  have hA : 0 ≤ q * (1 - β) / 2 := by have : 0 < 1 - β := by linarith
                                      positivity
  have h4 : t ^ (q * (1 - β) / 2) ≤ 4 ^ (q * (1 - β) / 2) * s ^ (q * (1 - β) / 2) := by
    rw [← Real.mul_rpow (by norm_num) hs.le]
    exact Real.rpow_le_rpow ht.le hts hA
  have hexp : q * (1 - α) / 2 ≤ q * (1 - β) / 2 + -(d : ℝ) / 2 * (q / p - 1) := by
    have e : -(d : ℝ) / 2 * (q / p - 1) = -(q / 2) * (d * (1 / p - 1 / q)) := by
      field_simp
    rw [e]
    nlinarith
  rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) hs.le,
    ← Real.rpow_mul hs.le,
    show p * (1 - α) / 2 * (q / p) = q * (1 - α) / 2 by field_simp]
  calc t ^ (q * (1 - β) / 2) *
        ((4 * Real.pi) ^ (-(d : ℝ) / 2 * (q / p - 1)) * s ^ (-(d : ℝ) / 2 * (q / p - 1)))
      ≤ 4 ^ (q * (1 - β) / 2) * s ^ (q * (1 - β) / 2) *
          ((4 * Real.pi) ^ (-(d : ℝ) / 2 * (q / p - 1)) * s ^ (-(d : ℝ) / 2 * (q / p - 1))) := by
        gcongr
    _ = 4 ^ (q * (1 - β) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (q / p - 1)) *
          s ^ (q * (1 - β) / 2 + -(d : ℝ) / 2 * (q / p - 1)) := by
        rw [Real.rpow_add hs]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs hs1 hexp)
          (by positivity)

/-- **The time integral of Proposition D.5 (pp. 495–496) by the one of (D.4)
(p. 482)** (`q ≥ p`, `β ≤ α - d(1/p - 1/q)`):
`∫_0^1 t^{q(1-β)/2} ‖∇Φ(t) ∗ u‖_q^q dt/t ≤ C (∫_0^∞ t^{p(1-α)/2} ‖∇Φ(t) ∗ u‖_p^p dt/t)^{q/p}`.
Each `‖∇Φ(t) ∗ u‖_q` is bounded through every `s ∈ [t/4, t/2]` (`lintegral_heatGradSq_rpow_le`
with `τ = t - s`), then averaged over `s` (`ℓ^p ⊂ ℓ^q` on dyadic times). -/
theorem lintegral_heatGradSq_one_rpow_le {α β p q : ℝ} (hβ1 : β < 1) (hp : 1 < p) (hpq : p ≤ q)
    (hβ : β ≤ α - d * (1 / p - 1 / q)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Vec d → ℝ, Measurable u → MemLp u (ENNReal.ofReal p) volume →
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (q * (1 - β) / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t u x)) ^ q ≤
        C * (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p * (1 - α) / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t u x)) ^ p) ^ (q / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr : 0 ≤ q / p - 1 := by rw [sub_nonneg, le_div_iff₀ hp0]; linarith
  have hpq0 : 0 < p / q := by positivity
  have hqp0 : 0 < q / p := by positivity
  set K0 : ℝ := 4 ^ (q * (1 - β) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2 * (q / p - 1)) with hK0
  set C0 : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) ^ 1) ^ q * ENNReal.ofReal K0 with hC0
  have hC0top : C0 ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  set Cf : ℝ≥0∞ := (2 * C0 ^ (p / q)) ^ (q / p) with hCf
  have hCftop : Cf ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hqp0.le
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.rpow_ne_top_of_nonneg hpq0.le hC0top))
  refine ⟨Cf + 1, ENNReal.add_ne_top.2 ⟨hCftop, ENNReal.one_ne_top⟩, fun u hum hu => ?_⟩
  obtain ⟨Hm, hHm, hHeq⟩ := exists_measurable_heatGradSq 1 hum.aestronglyMeasurable
  set a : ℝ → ℝ≥0∞ := fun s => ∫⁻ y, ENNReal.ofReal (Real.sqrt (Hm (s, y))) ^ p with ha
  have ham : Measurable a := ((hHm.sqrt.ennreal_ofReal).pow_const p).lintegral_prod_right'
  have haeq : ∀ s, 0 < s →
      ∫⁻ y, ENNReal.ofReal (Real.sqrt (heatGradSq 1 s u y)) ^ p = a s := fun s hs => by
    simp_rw [ha, hHeq s hs]
  set w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (p * (1 - α) / 2) / s) * a s with hw
  have hwm : Measurable w :=
    (((measurable_id.pow_const _).div measurable_id).ennreal_ofReal).mul ham
  set I := ∫⁻ s in Ioi (0 : ℝ), w s with hI
  have hIeq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p * (1 - α) / 2) / t) *
      ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t u x)) ^ p = I :=
    setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by rw [haeq t ht]
  rw [hIeq]
  by_cases hItop : I = ⊤
  · rw [hItop, ENNReal.top_rpow_of_pos hqp0, ENNReal.mul_top (by simp)]
    exact le_top
  set H : ℝ → ℝ≥0∞ := fun t => ∫⁻ s in Icc (t / 4) (t / 2), w s with hH
  have hG : ∀ t ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (q * (1 - β) / 2)) *
      ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t u x)) ^ q ≤ Cf * (I ^ (q / p - 1) * H t) := by
    rintro t ⟨ht, ht1⟩
    set G := ENNReal.ofReal (t ^ (q * (1 - β) / 2)) *
      ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t u x)) ^ q with hGdef
    have h1 : ∀ s ∈ Icc (t / 4) (t / 2),
        G ^ (p / q) ≤ C0 ^ (p / q) * (ENNReal.ofReal (t / 2) * w s) := by
      rintro s ⟨hs4, hs2⟩
      have hs : 0 < s := by linarith
      have hτ : 0 < t - s := by linarith
      have hb := lintegral_heatGradSq_rpow_le hp hpq hτ hs 1 hum hu
      rw [sub_add_cancel, haeq s hs] at hb
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hφ : ENNReal.ofReal ((4 * Real.pi * (t - s)) ^ (-(d : ℝ) / 2)) ^ (q / p - 1) ≤
          ENNReal.ofReal (((4 * Real.pi * s) ^ (-(d : ℝ) / 2)) ^ (q / p - 1)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hr)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
          (by linarith)
      have hW := b13_weight_le (d := d) hβ1 hp0 hpq hβ hs (by linarith) ht (by linarith)
      have hGs : G ≤ C0 * (ENNReal.ofReal (s ^ (p * (1 - α) / 2)) * a s) ^ (q / p) := by
        calc G ≤ ENNReal.ofReal (t ^ (q * (1 - β) / 2)) * (ENNReal.ofReal ((d : ℝ) ^ 1) ^ q *
              (ENNReal.ofReal (((4 * Real.pi * s) ^ (-(d : ℝ) / 2)) ^ (q / p - 1)) *
                a s ^ (q / p))) :=
              (mul_le_mul' le_rfl hb).trans
                (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hφ le_rfl)))
          _ = ENNReal.ofReal ((d : ℝ) ^ 1) ^ q * ENNReal.ofReal (t ^ (q * (1 - β) / 2) *
                ((4 * Real.pi * s) ^ (-(d : ℝ) / 2)) ^ (q / p - 1)) * a s ^ (q / p) := by
              rw [ENNReal.ofReal_mul (by positivity)]
              ring
          _ ≤ ENNReal.ofReal ((d : ℝ) ^ 1) ^ q *
                ENNReal.ofReal (K0 * (s ^ (p * (1 - α) / 2)) ^ (q / p)) * a s ^ (q / p) :=
              mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hW)) le_rfl
          _ = _ := by
              rw [ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp0.le,
                ENNReal.mul_rpow_of_nonneg _ _ hqp0.le, hC0]
              ring
      have he : 0 ≤ s ^ (p * (1 - α) / 2) / s := by positivity
      have hst : s ^ (p * (1 - α) / 2) ≤ t / 2 * (s ^ (p * (1 - α) / 2) / s) :=
        calc s ^ (p * (1 - α) / 2) = s * (s ^ (p * (1 - α) / 2) / s) := by field_simp
          _ ≤ t / 2 * (s ^ (p * (1 - α) / 2) / s) := mul_le_mul_of_nonneg_right hs2 he
      calc G ^ (p / q)
          ≤ (C0 * (ENNReal.ofReal (s ^ (p * (1 - α) / 2)) * a s) ^ (q / p)) ^ (p / q) :=
            ENNReal.rpow_le_rpow hGs hpq0.le
        _ = C0 ^ (p / q) * (ENNReal.ofReal (s ^ (p * (1 - α) / 2)) * a s) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hpq0.le, ← ENNReal.rpow_mul,
              show q / p * (p / q) = 1 by field_simp, ENNReal.rpow_one]
        _ ≤ C0 ^ (p / q) * (ENNReal.ofReal (t / 2) * w s) := by
            refine mul_le_mul' le_rfl ?_
            simp only [hw]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal hst) le_rfl
    have ht4 : ENNReal.ofReal (t / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have h2 : ENNReal.ofReal (t / 4) * G ^ (p / q) ≤
        ENNReal.ofReal (t / 4) * (2 * C0 ^ (p / q) * H t) := by
      have hint := setLIntegral_mono_ae (μ := volume) (s := Icc (t / 4) (t / 2))
        (f := fun _ => G ^ (p / q)) (g := fun s => C0 ^ (p / q) * (ENNReal.ofReal (t / 2) * w s))
        ((hwm.const_mul _).const_mul _).aemeasurable
        (Eventually.of_forall fun s hs => h1 s hs)
      rw [setLIntegral_const, Real.volume_Icc,
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpq0.le hC0top),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        show t / 2 - t / 4 = t / 4 by ring, show t / 2 = t / 4 * 2 by ring,
        ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_ofNat] at hint
      calc ENNReal.ofReal (t / 4) * G ^ (p / q) = G ^ (p / q) * ENNReal.ofReal (t / 4) :=
            mul_comm _ _
        _ ≤ _ := hint
        _ = _ := by rw [hH]; ring_nf
    have h3 : G ≤ Cf * H t ^ (q / p) := by
      calc G = (G ^ (p / q)) ^ (q / p) := by
            rw [← ENNReal.rpow_mul, show p / q * (q / p) = 1 by field_simp, ENNReal.rpow_one]
        _ ≤ (2 * C0 ^ (p / q) * H t) ^ (q / p) :=
            ENNReal.rpow_le_rpow ((ENNReal.mul_le_mul_iff_right ht4 ENNReal.ofReal_ne_top).1 h2)
              hqp0.le
        _ = Cf * H t ^ (q / p) := ENNReal.mul_rpow_of_nonneg _ _ hqp0.le
    have hHI : H t ≤ I := lintegral_mono_set fun s (hs : s ∈ Icc (t / 4) (t / 2)) =>
      show 0 < s by linarith [hs.1]
    calc G ≤ Cf * H t ^ (q / p) := h3
      _ = Cf * (H t ^ (q / p - 1) * H t) := by
          conv_lhs => rw [show q / p = (q / p - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ hr zero_le_one, ENNReal.rpow_one]
      _ ≤ Cf * (I ^ (q / p - 1) * H t) :=
          mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hHI hr) le_rfl)
  have hc : Cf * I ^ (q / p - 1) ≠ ⊤ :=
    ENNReal.mul_ne_top hCftop (ENNReal.rpow_ne_top_of_nonneg hr hItop)
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (q * (1 - β) / 2) / t) *
        ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t u x)) ^ q
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, Cf * I ^ (q / p - 1) * (ENNReal.ofReal (1 / t) * H t) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2
          (Eventually.of_forall fun t ht => ?_))
        rw [show t ^ (q * (1 - β) / 2) / t = 1 / t * t ^ (q * (1 - β) / 2) by ring,
          ENNReal.ofReal_mul (one_div_nonneg.2 ht.1.le), mul_assoc]
        calc ENNReal.ofReal (1 / t) * (ENNReal.ofReal (t ^ (q * (1 - β) / 2)) *
              ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t u x)) ^ q)
            ≤ ENNReal.ofReal (1 / t) * (Cf * (I ^ (q / p - 1) * H t)) :=
              mul_le_mul' le_rfl (hG t ht)
          _ = _ := by ring
    _ = Cf * I ^ (q / p - 1) * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / t) * H t :=
        lintegral_const_mul' _ _ hc
    _ ≤ Cf * I ^ (q / p - 1) * I :=
        mul_le_mul' le_rfl ((lintegral_mono_set Ioc_subset_Ioi_self).trans
          (lintegral_Ioi_inv_mul_setLIntegral_Icc_le hwm))
    _ ≤ (Cf + 1) * I ^ (q / p) := by
        rw [mul_assoc]
        conv_rhs => rw [show q / p = (q / p - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ hr zero_le_one, ENNReal.rpow_one]
        exact mul_le_mul' le_self_add le_rfl

/-- `eLpNorm f (ofReal r) = (∫ ‖f‖^r)^{1/r}` for `r > 0`. -/
private theorem eLpNorm_ofReal_eq_b13 {r : ℝ} (hr : 0 < r) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (ENNReal.ofReal r) volume = (∫⁻ x, ‖f x‖ₑ ^ r) ^ (1 / r) := by
  rw [eLpNorm_eq_eLpNorm' (by simpa using hr) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr.le]
  rfl

/-- **D.5 + (D.4) for `u ∈ L^p ∩ L^q`**: `[u]_{β,q} ≤ A ‖u‖_q + B [u]_{α,p}`. -/
private theorem b13_seminorm_le_of_memLp {α β p q : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1)
    (hp : 1 < p) (hpq : p < q) (hβ : β ≤ α - d * (1 / p - 1 / q)) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ v : Vec d → ℝ, Measurable v →
      MemLp v (ENNReal.ofReal p) volume → MemLp v (ENNReal.ofReal q) volume →
      fractionalSeminorm β q v ≤
        A * eLpNorm v (ENNReal.ofReal q) volume + B * fractionalSeminorm α p v := by
  have hq : 1 < q := hp.trans hpq
  have hq0 : 0 < 1 / q := by positivity
  obtain ⟨C5, -, h5⟩ := propositionD5_fractional (d := d) 0 hβ0 (hβα.trans hα1) one_pos hq
  obtain ⟨Cq, hCq, hT⟩ := lintegral_heatGradSq_one_rpow_le (d := d) (hβα.trans hα1) hp hpq.le hβ
  obtain ⟨C2, -, h2⟩ := propositionD2_fractional_lt_one (d := d) (hβ0.trans hβα) hα1 one_pos hp
  refine ⟨ENNReal.ofReal C5, ENNReal.ofReal C5 * (Cq ^ (1 / q) * ENNReal.ofReal C2),
    ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq0.le hCq) ENNReal.ofReal_ne_top), fun v hv hvp hvq => ?_⟩
  have h5v := h5 v (fun _ => v) ⟨rfl, fun _ _ => hvq, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have h2v := h2 v hvp
  simp only [Nat.cast_one, Nat.cast_zero, zero_add] at h5v h2v
  have hT1 := ENNReal.rpow_le_rpow (hT v hv hvp) hq0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
    show q / p * (1 / q) = 1 / p by field_simp] at hT1
  have hleft : fractionalSeminorm β q v ≤ fractionalSobolevFamilyNorm 0 β q (fun _ => v) := by
    simp [fractionalSobolevFamilyNorm, fractionalSobolevSeminorm]
  refine hleft.trans (h5v.trans (add_le_add le_rfl ?_))
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul' le_rfl (hT1.trans (mul_le_mul' le_rfl h2v))

/-- **The `L^q` norm by absorption**: for every `ε > 0`,
`‖v‖_q ≤ ε [v]_{β,q} + L ‖v‖_p`, through `v(x) = ∫ Φ(2t, x - y) (v(x) - v(y) + v(y)) dy`. -/
private theorem b13_eLpNorm_le {β p q ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 1 < p) (hpq : p < q)
    (hε : 0 < ε) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ v : Vec d → ℝ, Measurable v → MemLp v (ENNReal.ofReal p) volume →
      eLpNorm v (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal ε * fractionalSeminorm β q v + L * eLpNorm v (ENNReal.ofReal p) volume := by
  have hq : 1 < q := hp.trans hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hr : 0 ≤ q / p - 1 := by rw [sub_nonneg, le_div_iff₀ hp0]; linarith
  set Ch := WhiteNoise.heatFractionalConstant d (β * q)
  have hCh : 0 ≤ Ch := WhiteNoise.heatFractionalConstant_nonneg d (by positivity)
  set K := (Ch / (1 - β)) ^ (1 / q) with hK
  have hK0 : 0 ≤ K := by positivity
  set t := (ε / (K + 1)) ^ (2 / β) with htdef
  have ht : 0 < t := by positivity
  have htβ : t ^ (β / 2) = ε / (K + 1) := by
    rw [htdef, ← Real.rpow_mul (by positivity), show 2 / β * (β / 2) = 1 by field_simp,
      Real.rpow_one]
  have hKt : (Ch * t ^ (β * q / 2) / (1 - β)) ^ (1 / q) ≤ ε := by
    rw [mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul ht.le, show β * q / 2 * (1 / q) = β / 2 by field_simp, ← hK, htβ,
      mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  set M := ENNReal.ofReal ((4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2))
  refine ⟨(M ^ (q / p - 1)) ^ (1 / q), ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.rpow_ne_top_of_nonneg hr ENNReal.ofReal_ne_top), fun v hv hvp => ?_⟩
  set Φ : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (euclideanHeatKernel (2 * t) z)
  have hΦm : Measurable Φ :=
    (continuous_euclideanHeatKernel (2 * t)).measurable.ennreal_ofReal
  have hΦ1 := lintegral_ofReal_euclideanHeatKernel_appD (d := d) (by positivity : 0 < 2 * t)
  have hm1 : Measurable fun z : Vec d × Vec d => Φ (z.1 - z.2) * ‖v z.1 - v z.2‖ₑ :=
    (hΦm.comp (measurable_fst.sub measurable_snd)).mul
      ((hv.comp measurable_fst).sub (hv.comp measurable_snd)).enorm
  have hm2 : Measurable fun z : Vec d × Vec d => Φ (z.1 - z.2) * ‖v z.2‖ₑ :=
    (hΦm.comp (measurable_fst.sub measurable_snd)).mul (hv.comp measurable_snd).enorm
  set F1 : Vec d → ℝ≥0∞ := fun x => ∫⁻ y, Φ (x - y) * ‖v x - v y‖ₑ
  set F2 : Vec d → ℝ≥0∞ := fun x => ∫⁻ y, Φ (x - y) * ‖v y‖ₑ
  have hpt : ∀ x, ‖v x‖ₑ ≤ F1 x + F2 x := fun x => by
    have h1 : ∫⁻ y, Φ (x - y) = 1 := by rw [lintegral_sub_left_eq_self Φ x, hΦ1]
    calc ‖v x‖ₑ = ∫⁻ y, Φ (x - y) * ‖v x‖ₑ := by
          rw [lintegral_mul_const _ (show Measurable fun y => Φ (x - y) from
            hΦm.comp (measurable_const.sub measurable_id)), h1, one_mul]
      _ ≤ ∫⁻ y, (Φ (x - y) * ‖v x - v y‖ₑ + Φ (x - y) * ‖v y‖ₑ) := lintegral_mono fun y => by
          rw [← mul_add]
          exact mul_le_mul' le_rfl ((enorm_add_le _ _).trans_eq' (by rw [sub_add_cancel]))
      _ = F1 x + F2 x := lintegral_add_left (hm1.comp measurable_prodMk_left) _
  -- the first term: Jensen and `Φ(2t, z) ≤ Ch t^{βq/2} |z|^{-d-βq}`
  have hF1 : ∫⁻ x, F1 x ^ q ≤ ENNReal.ofReal (Ch * t ^ (β * q / 2) / (1 - β)) *
      (ENNReal.ofReal (1 - β) * ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (|v x - v y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q))) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ (by linarith : (1 - β) ≠ 0),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have hJ := lintegral_mul_rpow_le hq (μ := volume) (w := fun y => Φ (x - y))
      (f := fun y => ‖v x - v y‖ₑ) (hΦm.comp (measurable_const.sub measurable_id)).aemeasurable
      (measurable_const.sub hv).enorm.aemeasurable
    rw [lintegral_sub_left_eq_self Φ x, hΦ1, ENNReal.one_rpow, one_mul] at hJ
    refine hJ.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rcases eq_or_ne x y with rfl | hxy
    · simp [ENNReal.zero_rpow_of_pos hq0]
    have hz : 0 < euclideanNorm (x - y) := euclideanNorm_pos_of_ne_zero (sub_ne_zero.2 hxy)
    have hb := WhiteNoise.euclideanNorm_rpow_mul_euclideanHeatKernel_le ht
      (by positivity : 0 ≤ β * q) (x - y)
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
      ← ENNReal.ofReal_mul (euclideanHeatKernel_nonneg (by positivity) _),
      ← ENNReal.ofReal_mul (mul_nonneg hCh (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc euclideanHeatKernel (2 * t) (x - y) * |v x - v y| ^ q *
          euclideanNorm (x - y) ^ ((d : ℝ) + β * q)
        = (euclideanNorm (x - y) ^ ((d : ℝ) + β * q) * euclideanHeatKernel (2 * t) (x - y)) *
            |v x - v y| ^ q := by ring
      _ ≤ (Ch * t ^ (β * q / 2)) * |v x - v y| ^ q := by gcongr
  have hF2 := lintegral_conv_rpow_le_of_le hp hpq.le hΦm hv.enorm hΦ1
    (M := M) fun z => ENNReal.ofReal_le_ofReal (euclideanHeatKernel_le_const (by positivity) z)
  rw [eLpNorm_ofReal_eq_b13 hq0 hv.aestronglyMeasurable,
    eLpNorm_ofReal_eq_b13 hp0 hv.aestronglyMeasurable]
  calc (∫⁻ x, ‖v x‖ₑ ^ q) ^ (1 / q)
      ≤ (∫⁻ x, (F1 + F2) x ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow
        (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hq0.le) (by positivity)
    _ ≤ (∫⁻ x, F1 x ^ q) ^ (1 / q) + (∫⁻ x, F2 x ^ q) ^ (1 / q) :=
        ENNReal.lintegral_Lp_add_le hm1.lintegral_prod_right'.aemeasurable
          hm2.lintegral_prod_right'.aemeasurable hq.le
    _ ≤ ENNReal.ofReal ε * fractionalSeminorm β q v +
          (M ^ (q / p - 1)) ^ (1 / q) * (∫⁻ y, ‖v y‖ₑ ^ p) ^ (1 / p) := by
        refine add_le_add ((ENNReal.rpow_le_rpow hF1 (by positivity)).trans ?_)
          ((ENNReal.rpow_le_rpow hF2 (by positivity)).trans_eq ?_)
        · rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hKt) le_rfl
        · rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          congr 1
          rw [← ENNReal.rpow_mul, show q / p * (1 / q) = 1 / p by field_simp]

/-- **Proposition B.13 on `ℝ^d` with the norm, `q > p`**
(`proposition_B_13_whole_space_of_lt_statement`).
Filled gap (cited result): the print gives no proof of Proposition B.13; it cites
[1, Theorem 7.58] and Proposition B.14 (p. 469). On `ℝ^d` with the norm the library
proves the case `q > p` directly through Proposition D.5 (pp. 495–496) and (D.4)
(p. 482). On `L^p ∩ L^q` by `b13_seminorm_le_of_memLp` and the
absorption of `‖u‖_q` (`b13_eLpNorm_le`), then for measurable `u` by the truncations
`max (min u N) (-N)` and Fatou's lemma. -/
theorem proposition_B_13_whole_space_of_lt : proposition_B_13_whole_space_of_lt_statement := by
  intro d α β p q hβ0 hβα hα1 hp hpq hβ
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨A, B, hA, hB, hAB⟩ := b13_seminorm_le_of_memLp hβ0 hβα hα1 hp hpq hβ
  set ε := 1 / (2 * (A.toReal + 1))
  obtain ⟨L, hL, hLv⟩ := b13_eLpNorm_le (d := d) hβ0 (hβα.trans hα1) hp hpq (by positivity : 0 < ε)
  have hεA : ENNReal.ofReal ε * A ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (by positivity), ← one_div,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [ENNReal.toReal_nonneg (a := A)]
  set Ce := A * 2 * (ENNReal.ofReal ε * B + L) + B with hCe
  have hmain : ∀ v : Vec d → ℝ, Measurable v → MemLp v (ENNReal.ofReal p) volume →
      MemLp v (ENNReal.ofReal q) volume → fractionalSeminorm β q v ≤
        Ce * (eLpNorm v (ENNReal.ofReal p) volume + fractionalSeminorm α p v) := by
    intro v hv hvp hvq
    have hS := hAB v hv hvp hvq
    set X := eLpNorm v (ENNReal.ofReal q) volume
    set R := ENNReal.ofReal ε * B * fractionalSeminorm α p v +
      L * eLpNorm v (ENNReal.ofReal p) volume
    have h1 : 2⁻¹ * X + 2⁻¹ * X ≤ 2⁻¹ * X + R := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      calc X ≤ ENNReal.ofReal ε * (A * X + B * fractionalSeminorm α p v) +
            L * eLpNorm v (ENNReal.ofReal p) volume :=
            (hLv v hv hvp).trans (add_le_add (mul_le_mul' le_rfl hS) le_rfl)
        _ = ENNReal.ofReal ε * A * X + R := by ring
        _ ≤ 2⁻¹ * X + R := add_le_add (mul_le_mul' hεA le_rfl) le_rfl
    have h2 := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (by simp) hvq.eLpNorm_ne_top)).1 h1
    have hX : X ≤ 2 * R := by
      calc X = 2 * (2⁻¹ * X) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2 * R := mul_le_mul' le_rfl h2
    calc fractionalSeminorm β q v ≤ A * (2 * R) + B * fractionalSeminorm α p v :=
          hS.trans (add_le_add (mul_le_mul' le_rfl hX) le_rfl)
      _ = A * 2 * L * eLpNorm v (ENNReal.ofReal p) volume +
            (A * 2 * (ENNReal.ofReal ε * B) + B) * fractionalSeminorm α p v := by ring
      _ ≤ Ce * eLpNorm v (ENNReal.ofReal p) volume + Ce * fractionalSeminorm α p v :=
          add_le_add (mul_le_mul' ((mul_le_mul' le_rfl le_add_self).trans le_self_add) le_rfl)
            (mul_le_mul' (add_le_add (mul_le_mul' le_rfl le_self_add) le_rfl) le_rfl)
      _ = _ := by ring
  have hCe' : Ce ≠ ⊤ := by finiteness
  refine ⟨Ce.toReal + 1, by positivity, fun u hu => ?_⟩
  have hbr : ∀ (γ r : ℝ) (v : Vec d → ℝ), 0 < r →
      fractionalSeminormOn γ (ENNReal.ofReal r) univ v = fractionalSeminorm γ r v := by
    intro γ r v hr
    simp [fractionalSeminormOn, fractionalSeminorm, ENNReal.toReal_ofReal hr.le]
  rw [hbr _ _ _ hq0, hbr _ _ _ hp0]
  by_cases hup : eLpNorm u (ENNReal.ofReal p) volume = ⊤
  · rw [hup, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  refine le_trans ?_ (mul_le_mul' ((ENNReal.le_ofReal_iff_toReal_le hCe' (by positivity)).2
    (by linarith)) le_rfl)
  have hup' : MemLp u (ENNReal.ofReal p) volume := lt_of_le_of_ne le_top hup
  set uN : ℕ → Vec d → ℝ := fun N x => max (min (u x) N) (-N)
  have hNm : ∀ N, Measurable (uN N) := fun N => (hu.min measurable_const).max measurable_const
  have hlip : ∀ N x y, |uN N x - uN N y| ≤ |u x - u y| := fun N x y =>
    (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans (by simp))
  have hle : ∀ (N : ℕ) x, |uN N x| ≤ |u x| := fun N x => by
    have := abs_nonneg (u x); have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    exact abs_le.2 ⟨le_max_of_le_left (le_min (neg_abs_le _) (by linarith)),
      max_le ((min_le_left _ _).trans (le_abs_self _)) (by linarith)⟩
  have hNp : ∀ N, MemLp (uN N) (ENNReal.ofReal p) volume := fun N =>
    hup'.mono (hNm N).aestronglyMeasurable (ae_of_all _ fun x => by simpa using hle N x)
  have hNq : ∀ N : ℕ, MemLp (uN N) (ENNReal.ofReal q) volume := fun N => by
    have hi := (hup'.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top).const_mul
      ((N : ℝ) ^ (q - p))
    refine (integrable_norm_rpow_iff (hNm N).aestronglyMeasurable (by simp; linarith)
      ENNReal.ofReal_ne_top).1 (hi.mono' ((hNm N).norm.pow_const _).aestronglyMeasurable
        (ae_of_all _ fun x => ?_))
    simp only [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs,
      abs_abs, Real.abs_rpow_of_nonneg (abs_nonneg _)]
    rw [show q = (q - p) + p by ring, Real.rpow_add' (abs_nonneg _) (by linarith),
      show q - p + p - p = q - p by ring]
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (abs_le.2 ⟨le_max_right _ _,
      max_le (min_le_right _ _) (by linarith [N.cast_nonneg (α := ℝ)])⟩) (by linarith))
      (Real.rpow_le_rpow (abs_nonneg _) (hle N x) hp0.le) (by positivity) (by positivity)
  have hb : ∀ N, fractionalSeminorm β q (uN N) ≤
      Ce * (eLpNorm u (ENNReal.ofReal p) volume + fractionalSeminorm α p u) := fun N =>
    (hmain _ (hNm N) (hNp N) (hNq N)).trans (mul_le_mul' le_rfl (add_le_add
      (eLpNorm_mono (hNm N).aestronglyMeasurable fun x => by simpa using hle N x)
      (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lintegral_mono fun x => lintegral_mono fun y =>
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
          (hlip N x y) hp0.le) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)))) (by positivity))))
  set R := Ce * (eLpNorm u (ENNReal.ofReal p) volume + fractionalSeminorm α p u)
  have hmeas : Measurable fun z : Vec d × Vec d => euclideanNorm (z.1 - z.2) := by
    unfold euclideanNorm euclideanSq dot; fun_prop
  set g : (Vec d → ℝ) → Vec d → Vec d → ℝ≥0∞ := fun v x y => ENNReal.ofReal (1 - β) *
    ENNReal.ofReal (|v x - v y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q))
  have hS : ∀ v, fractionalSeminorm β q v = (∫⁻ x, ∫⁻ y, g v x y) ^ (1 / q) := fun v => by
    simp only [fractionalSeminorm, g, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hgm : ∀ N, Measurable fun z : Vec d × Vec d => g (uN N) z.1 z.2 := fun N =>
    (ENNReal.measurable_ofReal.comp (((((hNm N).comp measurable_fst).sub
      ((hNm N).comp measurable_snd)).abs.pow_const _).div (hmeas.pow_const _))).const_mul _
  have hlim : ∀ x y, liminf (fun N => g (uN N) x y) atTop = g u x y := fun x y => by
    refine (tendsto_atTop_of_eventually_const (i₀ := ⌈max |u x| |u y|⌉₊) fun N hN => ?_).liminf_eq
    have hc : ∀ a, |a| ≤ max |u x| |u y| → max (min a N) (-N) = a := fun a ha => by
      have : |a| ≤ (N : ℝ) := ha.trans ((Nat.le_ceil _).trans (by exact_mod_cast hN))
      rw [min_eq_left (le_of_abs_le this), max_eq_left (neg_le_of_abs_le this)]
    simp only [g, uN, hc _ (le_max_left _ _), hc _ (le_max_right _ _)]
  have hq' : ∀ N, ∫⁻ x, ∫⁻ y, g (uN N) x y ≤ R ^ q := fun N => by
    have := ENNReal.rpow_le_rpow ((hS _).symm.trans_le (hb N)) hq0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at this
  rw [hS]
  calc (∫⁻ x, ∫⁻ y, g u x y) ^ (1 / q) ≤ (R ^ q) ^ (1 / q) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        calc ∫⁻ x, ∫⁻ y, g u x y = ∫⁻ x, ∫⁻ y, liminf (fun N => g (uN N) x y) atTop := by
              simp_rw [hlim]
          _ ≤ ∫⁻ x, liminf (fun N => ∫⁻ y, g (uN N) x y) atTop := lintegral_mono fun x =>
              lintegral_liminf_le' fun N => ((hgm N).comp measurable_prodMk_left).aemeasurable
          _ ≤ liminf (fun N => ∫⁻ x, ∫⁻ y, g (uN N) x y) atTop :=
              lintegral_liminf_le' fun N => (hgm N).lintegral_prod_right'.aemeasurable
          _ ≤ R ^ q := liminf_le_of_frequently_le' (Frequently.of_forall hq')
    _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end QSH
