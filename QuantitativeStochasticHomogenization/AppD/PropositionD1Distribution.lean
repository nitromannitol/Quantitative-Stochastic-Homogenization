import QuantitativeStochasticHomogenization.AppD.PropositionD1Fractional

/-!
# Appendix D: Proposition D.1 (`α ∉ ℕ`, first inequality of (D.2)) on `W^{-α,p}(ℝ^d)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proposition D.1, (D.2) (AKM.txt 29086-29102): for `p ∈ (1, ∞)` and `α ∈ (0, ∞) \ ℕ`
there is `C(α, p, d)` such that for every `u ∈ W^{-α,p}(ℝ^d)`,
`‖u‖_{W^{-α,p}(ℝ^d)} ≤ C (∫_0^1 (t^{α/2} ‖u ∗ Φ(t, ·)‖_{L^p(ℝ^d)})^p dt/t)^{1/p}`.

**The class.** As in the printed proof ("By Remark B.6, every distribution u ∈ W^{-α,p}(ℝ^d) can be
expressed in the form u = ∑_{0⩽|β|⩽α} ∂^β f_β, with f_β ∈ L^p(ℝ^d)", AKM.txt 29764-29770, to which
Step 1 for `α ∉ ℕ` refers, 29920), `u = ∑_{l ∈ S} ∂^l f_l` with a finite set `S` of lists of
coordinates and `f_l ∈ L^p(ℝ^d)`. Its value at a test `g` is
`⟨u, g⟩ = ∑_{l ∈ S} (-1)^{|l|} ∫ f_l ∂^l g` (`distribPairing`), its norm (B.4) is the supremum of
`|⟨u, g⟩|` over `g ∈ C_c^∞(ℝ^d)` with `‖g‖_{W^{α,q}(ℝ^d)} ≤ 1` (`negativeFractionalSobolevNormDistrib`),
and `u ∗ Φ(t, ·) = ∑_{l ∈ S} ∂^l Φ(t, ·) ∗ f_l` (`distribHeatFlow`). Both depend only on the
distribution `u`, not on the representation.

**The proof** is the book's Step 1 (`propositionD1_distribution`), with `ρ(t) = ⟨u, Φ(t) ∗ g⟩` and
`2k > α`, `k = ⌊m/2⌋ + 1`:
* the Taylor formula (D.21) for `ρ` (`distribPairing_eq_taylor`), from the paired Taylor formula of the
  heat semigroup for each `f_l` against `∂^l g`, and (D.22),
  `ρ^{(j)}(t) = ∫ (u ∗ Φ(t, ·)) Δ^j g` (`integral_mul_heatSmooth_iterLaplacian_foldr`: the derivatives
  move from `g` onto the heat kernel and, by its parity, onto `f_l`);
* the terms `ρ^{(j)}(1)`, `j < k`: Hölder's inequality and the step `τ ∈ (1/2, 1)` (D.24), from the
  contraction of `L^p` norms by the heat flow and the semigroup property
  (`heatSmooth_distribHeatFlow`, `rpow_le_lintegral_weight_of_le`);
* the remainder `∫_0^1 t^{k-1} ρ^{(k)}(t) dt`: `ρ^{(k)}(t) = ∫ (u ∗ Φ(t/2, ·)) (Δ^k g ∗ Φ(t/2, ·))`,
  Hölder's inequality in space and in time (D.23) and Proposition D.2 for `g`
  (`propositionD2_fractional`).
`propositionD1_fractional` (`u ∈ L^p(ℝ^d)`) is the case `S = {[]}`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff Convolution Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The parity of the derivatives of the heat kernel -/

/-- `∂_i (f ∘ (-·)) (z) = -∂_i f (-z)`. -/
theorem coordinateDerivative_comp_neg {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d)
    (z : Vec d) :
    coordinateDerivative i (fun y => f (-y)) z = -coordinateDerivative i f (-z) := by
  have h1 : HasFDerivAt (fun y : Vec d => -y) (-ContinuousLinearMap.id ℝ (Vec d)) z :=
    (hasFDerivAt_id z).neg
  have h2 : HasFDerivAt (fun y => f (-y))
      ((fderiv ℝ f (-z)).comp (-ContinuousLinearMap.id ℝ (Vec d))) z :=
    ((hf.differentiable (by simp) (-z)).hasFDerivAt).comp z h1
  unfold coordinateDerivative
  rw [h2.fderiv]
  simp

/-- `∂^l Φ(t, -z) = (-1)^{|l|} ∂^l Φ(t, z)`. -/
theorem heatKernelDeriv_neg (t : ℝ) (l : List (Fin d)) :
    (fun z => heatKernelDeriv t l (-z)) = fun z => (-1) ^ l.length * heatKernelDeriv t l z := by
  induction l with
  | nil =>
    funext z
    simp [heatKernelDeriv, euclideanHeatKernel_neg]
  | cons i l ih =>
    funext z
    have hs := contDiff_heatKernelDeriv (d := d) t l
    have hc : coordinateDerivative i (fun y => (-1) ^ l.length * heatKernelDeriv t l y) z =
        (-1) ^ l.length * coordinateDerivative i (heatKernelDeriv t l) z := by
      unfold coordinateDerivative
      rw [fderiv_const_mul (hs.differentiable (by simp) z)]
      simp
    have h1 := coordinateDerivative_comp_neg hs i z
    rw [ih, hc] at h1
    show coordinateDerivative i (heatKernelDeriv t l) (-z) =
      (-1) ^ (l.length + 1) * coordinateDerivative i (heatKernelDeriv t l) z
    rw [pow_succ]
    linear_combination h1

/-! ## The heat flow of `∂^l Φ(b, ·) ∗ u` -/

/-- `|∂^l Φ(b, z)| ≤ M Φ(2b, z)`. -/
theorem abs_heatKernelDeriv_le_heatKernel {b : ℝ} (hb : 0 < b) (l : List (Fin d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |heatKernelDeriv b l z| ≤ M * euclideanHeatKernel (2 * b) z := by
  obtain ⟨C, hC, h⟩ := abs_heatKernelDeriv_ofFn_le (d := d) l.get
  refine ⟨C * (Real.sqrt (2 * b))⁻¹ ^ l.length, by positivity, fun z => ?_⟩
  have := h b hb z
  rwa [List.ofFn_get] at this

/-- `(y, z) ↦ Φ(a, x - y) Φ(b, y - z) u(z)` is integrable for `u ∈ L^p`. -/
theorem integrable_heatKernel_prod_of_memLp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℝ}
    (hp : 1 ≤ p) {u : Vec d → ℝ} (hu : MemLp u (ENNReal.ofReal p) volume) (x : Vec d) :
    Integrable (fun q : Vec d × Vec d =>
      euclideanHeatKernel a (x - q.1) * (euclideanHeatKernel b (q.1 - q.2) * u q.2))
      (volume.prod volume) := by
  have hsg : ∀ z, euclideanHeatKernel (d := d) (a + b) (x - z) =
      ∫ y, euclideanHeatKernel a (x - y) * euclideanHeatKernel b (y - z) := fun z => by
    have h := foldr_euclideanHeatKernel_semigroup (d := d) ha hb [] x z
    simpa using h
  set F : Vec d × Vec d → ℝ := fun q =>
    euclideanHeatKernel a (x - q.1) * (euclideanHeatKernel b (q.1 - q.2) * u q.2) with hF
  have hm : AEStronglyMeasurable F (volume.prod volume) := by
    refine (((continuous_euclideanHeatKernel a).comp
      (continuous_const.sub continuous_fst)).aestronglyMeasurable).mul
      ((((continuous_euclideanHeatKernel b).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul ?_)
    exact hu.aestronglyMeasurable.comp_snd
  refine ⟨hm, ?_⟩
  have hint := integrable_euclideanHeatKernel_mul_of_memLp (add_pos ha hb) hp hu x
  rw [HasFiniteIntegral, lintegral_prod_symm _ hm.enorm]
  have hz : ∀ z, ∫⁻ y, ‖F (y, z)‖ₑ = ENNReal.ofReal (euclideanHeatKernel (a + b) (x - z)) *
      ‖u z‖ₑ := fun z => by
    simp only [hF, enorm_mul]
    have hnn : ∀ w, ‖euclideanHeatKernel (d := d) a w‖ₑ = ENNReal.ofReal (euclideanHeatKernel a w) :=
      fun w => Real.enorm_of_nonneg (euclideanHeatKernel_nonneg ha.le w)
    have hnn' : ∀ w, ‖euclideanHeatKernel (d := d) b w‖ₑ = ENNReal.ofReal (euclideanHeatKernel b w) :=
      fun w => Real.enorm_of_nonneg (euclideanHeatKernel_nonneg hb.le w)
    simp_rw [hnn, hnn', ← mul_assoc]
    rw [lintegral_mul_const' _ _ enorm_ne_top, hsg z]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun y => ?_
      rw [ENNReal.ofReal_mul (euclideanHeatKernel_nonneg ha.le _)]
    · exact ((integrable_euclideanHeatKernel ha).comp_sub_left x).mul_of_top_left
        (memLp_top_of_bound ((continuous_euclideanHeatKernel b).comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable
          ((4 * Real.pi * b) ^ (-(d : ℝ) / 2)) (Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (euclideanHeatKernel_nonneg hb.le _)]
            exact euclideanHeatKernel_le_const hb _))
    · exact Eventually.of_forall fun y => mul_nonneg (euclideanHeatKernel_nonneg ha.le _)
        (euclideanHeatKernel_nonneg hb.le _)
  simp_rw [hz]
  have h2 := hint.hasFiniteIntegral
  rw [HasFiniteIntegral] at h2
  refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) h2
  rw [enorm_mul, Real.enorm_of_nonneg (euclideanHeatKernel_nonneg (add_pos ha hb).le _)]

/-- **The semigroup property for the derivatives of the heat kernel on `L^p`**:
`Φ(a) ∗ (∂^l Φ(b, ·) ∗ u) = ∂^l Φ(a + b, ·) ∗ u`. -/
theorem heatSmooth_kconv_heatKernelDeriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℝ} (hp : 1 ≤ p)
    {u : Vec d → ℝ} (hu : MemLp u (ENNReal.ofReal p) volume) (l : List (Fin d)) (x : Vec d) :
    heatSmooth a (kconv (heatKernelDeriv b l) u) x = kconv (heatKernelDeriv (a + b) l) u x := by
  have hsg : ∀ z, heatKernelDeriv (a + b) l (x - z) =
      ∫ y, euclideanHeatKernel a (x - y) * heatKernelDeriv b l (y - z) := fun z => by
    have h := foldr_euclideanHeatKernel_semigroup (d := d) hb ha l x z
    calc heatKernelDeriv (a + b) l (x - z)
        = ∫ y, l.foldr coordinateDerivative (euclideanHeatKernel (d := d) b) (x - y) *
            euclideanHeatKernel a (y - z) := by
          rw [add_comm a b]
          exact h
      _ = ∫ y, (fun y => l.foldr coordinateDerivative (euclideanHeatKernel (d := d) b) (x - y) *
            euclideanHeatKernel a (y - z)) (x + z - y) :=
          (integral_sub_left_eq_self _ volume (x + z)).symm
      _ = ∫ y, euclideanHeatKernel a (x - y) * heatKernelDeriv b l (y - z) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [heatKernelDeriv]
          rw [mul_comm, show x - (x + z - y) = y - z by abel, show x + z - y - z = x - y by abel]
  obtain ⟨M, hM, hMb⟩ := abs_heatKernelDeriv_le_heatKernel hb l
  set F : Vec d × Vec d → ℝ := fun q =>
    euclideanHeatKernel a (x - q.1) * (heatKernelDeriv b l (q.1 - q.2) * u q.2) with hF
  have hFi : Integrable F (volume.prod volume) := by
    have hG := (integrable_heatKernel_prod_of_memLp ha (by positivity : (0 : ℝ) < 2 * b) hp
      hu.norm x).const_mul M
    refine hG.mono' ?_ (Eventually.of_forall fun q => ?_)
    · exact (((continuous_euclideanHeatKernel a).comp
        (continuous_const.sub continuous_fst)).aestronglyMeasurable).mul
        ((((continuous_heatKernelDeriv b l).comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
          hu.aestronglyMeasurable.comp_snd)
    · simp only [hF]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ha.le _),
        ← Real.norm_eq_abs (u q.2)]
      have h0 := euclideanHeatKernel_nonneg (d := d) ha.le (x - q.1)
      calc euclideanHeatKernel a (x - q.1) * (|heatKernelDeriv b l (q.1 - q.2)| * ‖u q.2‖)
          ≤ euclideanHeatKernel a (x - q.1) *
              (M * euclideanHeatKernel (2 * b) (q.1 - q.2) * ‖u q.2‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hMb _) (norm_nonneg _)) h0
        _ = M * (euclideanHeatKernel a (x - q.1) *
              (euclideanHeatKernel (2 * b) (q.1 - q.2) * ‖u q.2‖)) := by ring
  rw [heatSmooth_eq_kconv, kconv_apply, kconv_apply]
  calc ∫ y, euclideanHeatKernel a (x - y) * kconv (heatKernelDeriv b l) u y
      = ∫ y, ∫ z, F (y, z) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hF]
        rw [kconv_apply, integral_const_mul]
    _ = ∫ z, ∫ y, F (y, z) := integral_integral_swap hFi
    _ = ∫ z, heatKernelDeriv (a + b) l (x - z) * u z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hF]
        rw [hsg z, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        ring

/-- `∂^l Φ(t, ·) ∗ u ∈ L^p` for `u ∈ L^p`. -/
theorem memLp_kconv_heatKernelDeriv {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 1 < p) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (l : List (Fin d)) :
    MemLp (kconv (heatKernelDeriv t l) u) (ENNReal.ofReal p) volume :=
  (memLp_kconv_of_memLp hp (integrable_heatKernelDeriv ht l)
    (continuous_heatKernelDeriv t l).measurable hu).1


/-! ## The pairing with a derivative -/

/-- `∫ u (Φ(ε) ∗ ∂^l g) = (-1)^{|l|} ∫ (∂^l Φ(ε, ·) ∗ u) g`. -/
theorem integral_mul_heatSmooth_foldr_eq {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp : 1 < p)
    {u : Vec d → ℝ} (hu : MemLp u (ENNReal.ofReal p) volume) {g : Vec d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) (l : List (Fin d)) :
    ∫ x, u x * heatSmooth ε (l.foldr coordinateDerivative g) x =
      (-1) ^ l.length * ∫ y, kconv (heatKernelDeriv ε l) u y * g y := by
  have h1 : heatSmooth ε (l.foldr coordinateDerivative g) =
      (l.reverse.foldr coordinateDerivative (euclideanHeatKernel ε)) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] g :=
    convolution_foldr_coordinateDerivative hg hcg l (contDiff_euclideanHeatKernel ε)
  have hperm : l.reverse.foldr coordinateDerivative (euclideanHeatKernel (d := d) ε) =
      heatKernelDeriv ε l :=
    foldr_coordinateDerivative_perm (contDiff_euclideanHeatKernel ε) (List.reverse_perm l)
  rw [h1, integral_mul_convolution_eq hε l.reverse hu.aestronglyMeasurable
    (integrable_mul_euclideanHeatKernel_of_memLp (by positivity) hp.le hu) hg.continuous hcg,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  have hpar : ∀ x : Vec d, heatKernelDeriv ε l (x - y) =
      (-1) ^ l.length * heatKernelDeriv ε l (y - x) := fun x => by
    have := congrFun (heatKernelDeriv_neg ε l) (y - x)
    simp only [neg_sub] at this
    exact this
  rw [hperm, kconv_apply]
  simp_rw [hpar]
  rw [show (fun x => u x * ((-1) ^ l.length * heatKernelDeriv ε l (y - x))) =
      fun x => (-1) ^ l.length * (heatKernelDeriv ε l (y - x) * u x) from
    funext fun x => by ring, integral_const_mul]
  ring


/-! ## Derivatives of a sum, and the Laplacian of a derivative -/

/-- `∂^l ∑_i f_i = ∑_i ∂^l f_i` for smooth `f_i`. -/
theorem foldr_coordinateDerivative_finsetSum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (l : List (Fin d)) :
    l.foldr coordinateDerivative (fun x => ∑ i ∈ s, f i x) =
      fun x => ∑ i ∈ s, l.foldr coordinateDerivative (f i) x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, ih, coordinateDerivative_finsetSum s
      (fun i hi => foldr_coordinateDerivative_contDiff (hf i hi) l) j]
    simp only [List.foldr_cons]

/-- `Δ^k ∂^l g = ∂^l Δ^k g` for smooth `g`. -/
theorem iterLaplacian_foldr_comm {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ)
    (l : List (Fin d)) :
    iterLaplacian k (l.foldr coordinateDerivative g) =
      l.foldr coordinateDerivative (iterLaplacian k g) := by
  rw [iterLaplacian_eq_sum (foldr_coordinateDerivative_contDiff hg l) k, iterLaplacian_eq_sum hg k,
    foldr_coordinateDerivative_finsetSum _ (fun w _ => foldr_coordinateDerivative_contDiff hg _) l]
  funext x
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← List.foldr_append, ← List.foldr_append]
  exact congrFun (foldr_coordinateDerivative_perm hg List.perm_append_comm) x

/-- The support of a derivative is in the support of the function. -/
theorem tsupport_foldr_coordinateDerivative_subset_appD (g : Vec d → ℝ) (l : List (Fin d)) :
    tsupport (l.foldr coordinateDerivative g) ⊆ tsupport g := by
  induction l with
  | nil => exact subset_rfl
  | cons j l ih => exact (tsupport_coordinateDerivative_subset _ j).trans ih

/-- **(D.22) for one derivative**: `(-1)^{|l|} ∫ f (Φ(s) ∗ Δ^k ∂^l g) = ∫ (∂^l Φ(s, ·) ∗ f) Δ^k g`. -/
theorem integral_mul_heatSmooth_iterLaplacian_foldr {s : ℝ} (hs : 0 < s) {p : ℝ} (hp : 1 < p)
    {u : Vec d → ℝ} (hu : MemLp u (ENNReal.ofReal p) volume) {g : Vec d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) (k : ℕ) (l : List (Fin d)) :
    (-1) ^ l.length * ∫ x, u x * heatSmooth s (iterLaplacian k (l.foldr coordinateDerivative g)) x =
      ∫ y, kconv (heatKernelDeriv s l) u y * iterLaplacian k g y := by
  have hk := iterLaplacian_smooth hg hcg k
  rw [iterLaplacian_foldr_comm hg k l, integral_mul_heatSmooth_foldr_eq hs hp hu hk.1 hk.2 l,
    ← mul_assoc, ← mul_pow]
  norm_num

/-- `s ↦ ∫ F (Φ(s) ∗ ψ)` is integrable on `(0, 1]` for `F exp(-‖x‖²/16) ∈ L¹` and a test `ψ`. -/
theorem intervalIntegrable_integral_mul_heatSmooth {F : Vec d → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => F x * Real.exp (-(‖x‖ ^ 2) / 16))) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    IntervalIntegrable (fun s => ∫ x, F x * heatSmooth s ψ x) volume 0 1 := by
  obtain ⟨R, hR⟩ := hcψ.isCompact.isBounded.exists_norm_le
  obtain ⟨M, hM'⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
  have hM : ∀ z, |ψ z| ≤ M := fun z => by
    rw [← Real.norm_eq_abs]
    exact hM' z
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  have hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ max R 0 := fun z hz =>
    (hR z (subset_tsupport _ hz)).trans (le_max_left _ _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hint : Integrable (fun p : Vec d × ℝ => F p.1 * heatSmooth p.2 ψ p.1)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hmeas : AEStronglyMeasurable (fun p : Vec d × ℝ => F p.1 * heatSmooth p.2 ψ p.1)
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      (hFm.comp_fst (ν := volume.restrict (Ioc (0 : ℝ) 1))).mul
        (stronglyMeasurable_heatSmooth_uncurry hψ.continuous.measurable).aestronglyMeasurable
    have hbound : Integrable (fun p : Vec d × ℝ =>
        (M * 2 ^ ((d : ℝ) / 2) * Real.exp (max R 0 ^ 2 / 8)) *
          (‖F p.1 * Real.exp (-(‖p.1‖ ^ 2) / 16)‖ * 1))
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      (hF.norm.mul_prod (integrable_const (1 : ℝ))).const_mul _
    refine hbound.mono' hmeas ?_
    have hae : ∀ᵐ p : Vec d × ℝ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))),
        p.2 ∈ Ioc (0 : ℝ) 1 :=
      Measure.QuasiMeasurePreserving.ae (μa := volume.prod (volume.restrict (Ioc (0 : ℝ) 1)))
        (p := fun s : ℝ => s ∈ Ioc (0 : ℝ) 1) Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    obtain ⟨x, s⟩ := p
    have h := abs_heatSmooth_le_exp_ball hR0 hp.1 hp.2 hM hsupp x
    simp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    calc |F x| * |heatSmooth s ψ x| ≤ |F x| * (M * 2 ^ ((d : ℝ) / 2) * Real.exp (max R 0 ^ 2 / 8) *
          Real.exp (-(‖x‖ ^ 2) / 16)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  exact hint.integral_prod_right

/-! ## Distributions of `W^{-α,p}(ℝ^d)` in the form of Remark B.6 -/

/-- The value `⟨u, g⟩ = ∑_{l ∈ S} (-1)^{|l|} ∫ f_l ∂^l g` of `u = ∑_{l ∈ S} ∂^l f_l` at a test `g`. -/
def distribPairing (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ) (g : Vec d → ℝ) : ℝ :=
  ∑ l ∈ S, (-1) ^ l.length * ∫ x, f l x * l.foldr coordinateDerivative g x

/-- The heat flow `u ∗ Φ(t, ·) = ∑_{l ∈ S} ∂^l Φ(t, ·) ∗ f_l` of `u = ∑_{l ∈ S} ∂^l f_l`. -/
def distribHeatFlow (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ) (t : ℝ)
    (x : Vec d) : ℝ :=
  ∑ l ∈ S, kconv (heatKernelDeriv t l) (f l) x

/-- The norm (B.4) of `u = ∑_{l ∈ S} ∂^l f_l` in `W^{-(m+β),p}(ℝ^d)`: the supremum of `|⟨u, g⟩|`
over `g ∈ C_c^∞(ℝ^d)` with `‖g‖_{W^{m+β,p/(p-1)}(ℝ^d)} ≤ 1`. -/
def negativeFractionalSobolevNormDistrib (m : ℕ) (β p : ℝ) (S : Finset (List (Fin d)))
    (f : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ g : {g : Vec d → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      fractionalSobolevNorm m β (p / (p - 1)) g ≤ 1},
    ENNReal.ofReal |distribPairing S f g.1|

/-- `u ∗ Φ(t, ·) ∈ L^p` for `t > 0`. -/
theorem memLp_distribHeatFlow {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) {t : ℝ}
    (ht : 0 < t) : MemLp (distribHeatFlow S f t) (ENNReal.ofReal p) volume := by
  have h : distribHeatFlow S f t = ∑ l ∈ S, kconv (heatKernelDeriv t l) (f l) := by
    funext x
    simp [distribHeatFlow, Finset.sum_apply]
  rw [h]
  exact memLp_finsetSum' S fun l hl => memLp_kconv_heatKernelDeriv ht hp (hf l hl) l

/-- **The semigroup property** `Φ(a) ∗ (u ∗ Φ(b, ·)) = u ∗ Φ(a + b, ·)`. -/
theorem heatSmooth_distribHeatFlow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℝ} (hp : 1 < p)
    {S : Finset (List (Fin d))} {f : List (Fin d) → Vec d → ℝ}
    (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) (x : Vec d) :
    heatSmooth a (distribHeatFlow S f b) x = distribHeatFlow S f (a + b) x := by
  have hint : ∀ l ∈ S, Integrable (fun y =>
      euclideanHeatKernel a (x - y) * kconv (heatKernelDeriv b l) (f l) y) := fun l hl =>
    integrable_mul_of_bound_of_memLp hp.le ((integrable_euclideanHeatKernel ha).comp_sub_left x)
      ((continuous_euclideanHeatKernel a).comp (continuous_const.sub continuous_id))
      (fun z => by
        rw [abs_of_nonneg (euclideanHeatKernel_nonneg ha.le _)]
        exact euclideanHeatKernel_le_const ha _)
      (memLp_kconv_heatKernelDeriv hb hp (hf l hl) l)
  rw [heatSmooth_eq_kconv, kconv_apply]
  simp only [distribHeatFlow, Finset.mul_sum]
  rw [integral_finsetSum S hint]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← kconv_apply, ← heatSmooth_eq_kconv, heatSmooth_kconv_heatKernelDeriv ha hb hp.le (hf l hl) l x]

/-- For `g` measurable, `∂^l Φ(t, ·) ∗ g (x)` agrees for `t > 0` with a jointly measurable function. -/
theorem exists_measurable_kconv_heatKernelDeriv (l : List (Fin d)) {g : Vec d → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    ∃ H : ℝ × Vec d → ℝ, Measurable H ∧
      ∀ t, 0 < t → ∀ x, kconv (heatKernelDeriv t l) g x = H (t, x) := by
  set g' := hg.mk g
  have hg'm : Measurable g' := hg.stronglyMeasurable_mk.measurable
  refine ⟨fun p => ∫ y, heatKernelDerivFormula l (p.1, p.2 - y) * g' y, ?_, ?_⟩
  · have h : StronglyMeasurable (fun p : ℝ × Vec d =>
        ∫ y, heatKernelDerivFormula l (p.1, p.2 - y) * g' y) := by
      refine StronglyMeasurable.integral_prod_right' (f := fun q : (ℝ × Vec d) × Vec d =>
        heatKernelDerivFormula l (q.1.1, q.1.2 - q.2) * g' q.2) ?_
      exact (((measurable_heatKernelDerivFormula _).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
        (hg'm.comp measurable_snd)).stronglyMeasurable
    exact h.measurable
  · intro t ht x
    rw [kconv_apply]
    refine integral_congr_ae ?_
    filter_upwards [hg.ae_eq_mk] with y hy
    rw [hy, heatKernelDeriv_eq_formula ht]

/-- `u ∗ Φ(t, ·)(x)` agrees for `t > 0` with a jointly measurable function of `(t, x)`. -/
theorem exists_measurable_distribHeatFlow (S : Finset (List (Fin d)))
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, AEStronglyMeasurable (f l) volume) :
    ∃ H : ℝ × Vec d → ℝ, Measurable H ∧
      ∀ t, 0 < t → ∀ x, distribHeatFlow S f t x = H (t, x) := by
  have h : ∀ l : S, ∃ H : ℝ × Vec d → ℝ, Measurable H ∧ ∀ t, 0 < t → ∀ x,
      kconv (heatKernelDeriv t l.1) (f l.1) x = H (t, x) := fun l =>
    exists_measurable_kconv_heatKernelDeriv l.1 (hf l.1 l.2)
  choose H hHm hH using h
  refine ⟨fun z => ∑ l : S, H l z, Finset.measurable_sum _ fun l _ => hHm l, fun t ht x => ?_⟩
  rw [distribHeatFlow, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun l _ => hH l t ht x

/-- **The Taylor formula (D.21) with (D.22)**: for `ρ(t) = ⟨u, Φ(t) ∗ g⟩`,
`ρ(0) = ∑_{j ≤ n} (-1)^j/j! ∫ (u ∗ Φ(1, ·)) Δ^j g - ∫_0^1 (-s)^n/n! ∫ (u ∗ Φ(s, ·)) Δ^{n+1} g ds`. -/
theorem distribPairing_eq_taylor {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) (n : ℕ) :
    distribPairing S f g = (∑ j ∈ Finset.range (n + 1), (-1) ^ j / (j ! : ℝ) *
        ∫ x, distribHeatFlow S f 1 x * iterLaplacian j g x) -
      ∫ s in (0 : ℝ)..1, (-s) ^ n / (n ! : ℝ) *
        ∫ x, distribHeatFlow S f s x * iterLaplacian (n + 1) g x := by
  obtain ⟨R, hR⟩ := hcg.isCompact.isBounded.exists_norm_le
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  have hsm := iterLaplacian_smooth hg hcg
  have hI : ∀ l ∈ S, ∀ j, ∀ s : ℝ, 0 < s →
      Integrable (fun x => kconv (heatKernelDeriv s l) (f l) x * iterLaplacian j g x) := by
    intro l hl j s hs
    obtain ⟨M, hM'⟩ := (hsm j).1.continuous.bounded_above_of_compact_support (hsm j).2
    refine (integrable_mul_of_bound_of_memLp hp.le
      ((hsm j).1.continuous.integrable_of_hasCompactSupport (hsm j).2) (hsm j).1.continuous (C := M)
      (fun z => ?_) (memLp_kconv_heatKernelDeriv hs hp (hf l hl) l)).congr
      (Eventually.of_forall fun x => mul_comm _ _)
    rw [← Real.norm_eq_abs]
    exact hM' z
  have hsumx : ∀ j, ∀ s : ℝ, 0 < s → ∫ x, distribHeatFlow S f s x * iterLaplacian j g x =
      ∑ l ∈ S, ∫ x, kconv (heatKernelDeriv s l) (f l) x * iterLaplacian j g x := by
    intro j s hs
    simp only [distribHeatFlow, Finset.sum_mul]
    exact integral_finsetSum S fun l hl => hI l hl j s hs
  have hper : ∀ l ∈ S, (-1) ^ l.length * ∫ x, f l x * l.foldr coordinateDerivative g x =
      (∑ j ∈ Finset.range (n + 1), (-1) ^ j / (j ! : ℝ) *
        ∫ x, kconv (heatKernelDeriv 1 l) (f l) x * iterLaplacian j g x) -
      ∫ s in (0 : ℝ)..1, (-s) ^ n / (n ! : ℝ) *
        ∫ x, kconv (heatKernelDeriv s l) (f l) x * iterLaplacian (n + 1) g x := by
    intro l hl
    have hψ := foldr_coordinateDerivative_contDiff hg l
    have hcψ := hasCompactSupport_foldr_coordinateDerivative hcg l
    have hsupp : ∀ z ∈ tsupport (l.foldr coordinateDerivative g), ‖z‖ ≤ max R 0 := fun z hz =>
      (hR z (tsupport_foldr_coordinateDerivative_subset_appD g l hz)).trans (le_max_left _ _)
    rw [integral_mul_heatTaylor_ball hR0 (hf l hl).aestronglyMeasurable
      (integrable_mul_exp_neg_norm_sq_of_memLp hp.le (hf l hl)) hψ hcψ hsupp n, mul_sub,
      Finset.mul_sum, ← intervalIntegral.integral_const_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_mul_heatSmooth_iterLaplacian_foldr one_pos hp (hf l hl) hg hcg j l]
      ring
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
      rw [uIoc_of_le zero_le_one] at hs
      rw [← integral_mul_heatSmooth_iterLaplacian_foldr hs.1 hp (hf l hl) hg hcg (n + 1) l]
      ring
  have hII : ∀ l ∈ S, IntervalIntegrable (fun s => (-s) ^ n / (n ! : ℝ) *
      ∫ x, kconv (heatKernelDeriv s l) (f l) x * iterLaplacian (n + 1) g x) volume 0 1 := by
    intro l hl
    have hψ := foldr_coordinateDerivative_contDiff hg l
    have hcψ := hasCompactSupport_foldr_coordinateDerivative hcg l
    have hk := iterLaplacian_smooth hψ hcψ (n + 1)
    have h0 := (intervalIntegrable_integral_mul_heatSmooth (hf l hl).aestronglyMeasurable
      (integrable_mul_exp_neg_norm_sq_of_memLp hp.le (hf l hl)) hk.1 hk.2).continuousOn_mul
      (g := fun s : ℝ => (-1) ^ l.length * ((-s) ^ n / (n ! : ℝ))) (by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0 ⊢
    refine h0.congr_fun (fun s hs => ?_) measurableSet_Ioc
    simp only
    rw [← integral_mul_heatSmooth_iterLaplacian_foldr hs.1 hp (hf l hl) hg hcg (n + 1) l]
    ring
  unfold distribPairing
  rw [Finset.sum_congr rfl hper, Finset.sum_sub_distrib, Finset.sum_comm,
    ← intervalIntegral.integral_finsetSum hII]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsumx j 1 one_pos, Finset.mul_sum]
  · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le zero_le_one] at hs
    rw [hsumx (n + 1) s hs.1, Finset.mul_sum]

/-! ## Proposition D.1 -/

/-- **Proposition D.1, the first inequality of (D.2)** (AKM.txt 29086-29102; proof, Step 1,
AKM.txt 29916-29960): for `p ∈ (1, ∞)` and `α = m + β` with `m ∈ ℕ` and `β ∈ (0, 1)`, there is
`C(α, p, d)` such that, for every `u = ∑_{l ∈ S} ∂^l f_l ∈ W^{-α,p}(ℝ^d)` with `f_l ∈ L^p(ℝ^d)`
(Remark B.6),
`‖u‖_{W^{-α,p}(ℝ^d)} ≤ C (∫_0^1 (t^{α/2} ‖u ∗ Φ(t, ·)‖_{L^p(ℝ^d)})^p dt/t)^{1/p}`. -/
theorem propositionD1_distribution (m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
        negativeFractionalSobolevNormDistrib m β p S f ≤ ENNReal.ofReal C *
          (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * (m + β) / 2) / t) *
            ∫⁻ x, ‖distribHeatFlow S f t x‖ₑ ^ p) ^ (1 / p) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set q := p / (p - 1) with hq
  have hq1 : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := hpq.pos
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  set n := m / 2 with hn
  have hmn : m < 2 * (n + 1) := by omega
  obtain ⟨C₂, hC₂, hD2q⟩ := propositionD2_fractional (d := d) m hβ hβ1 hmn
  have hD2 := hD2q q hq1
  have ha : 0 < p * (m + β) / 2 := by positivity
  set a := p * (m + β) / 2 with ha_def
  set b := q * (((2 * (n + 1) : ℕ) : ℝ) - (m + β)) / 2 with hb_def
  have hab : a / p + b / q = n + 1 := by
    rw [ha_def, hb_def, div_add_div _ _ hp0.ne' hpq.symm.ne_zero,
      div_eq_iff (mul_ne_zero hp0.ne' hpq.symm.ne_zero)]
    push_cast
    ring
  set C₁ : ℝ := ∑ j ∈ Finset.range (n + 1),
    1 / (j ! : ℝ) * ((d : ℝ) ^ j * (2 ^ (a + 1)) ^ (1 / p)) with hC₁_def
  set C₃ : ℝ := 1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1) * (2 ^ a) ^ (1 / p) * (2 ^ b) ^ (1 / q) * C₂
    with hC₃_def
  have hC₁ : 0 ≤ C₁ := by
    rw [hC₁_def]
    exact Finset.sum_nonneg fun j _ => by positivity
  have hC₃ : 0 ≤ C₃ := by
    rw [hC₃_def]
    positivity
  refine ⟨C₁ + C₃, add_nonneg hC₁ hC₃, fun S f hf => ?_⟩
  set U := distribHeatFlow S f with hU
  have hUL : ∀ t : ℝ, 0 < t → MemLp (U t) (ENNReal.ofReal p) volume := fun t ht =>
    memLp_distribHeatFlow hp hf ht
  have heq : ∀ t : ℝ, 0 < t → eLpNorm (U t) (ENNReal.ofReal p) volume =
      (∫⁻ x, ‖U t x‖ₑ ^ p) ^ (1 / p) := fun t ht => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top
      (hUL t ht).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  unfold negativeFractionalSobolevNormDistrib
  refine iSup_le ?_
  rintro ⟨g, hg, hcg, hgn⟩
  dsimp only
  rw [← Real.enorm_eq_ofReal_abs, distribPairing_eq_taylor hp hf hg hcg n]
  set P := (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ a / t) *
    ∫⁻ x, ‖U t x‖ₑ ^ p) ^ (1 / p) with hP
  -- the step `τ ∈ (1/2, 1)`: `‖u ∗ Φ(1, ·)‖_{L^p} ≤ ‖u ∗ Φ(τ, ·)‖_{L^p}`
  have hU1 : eLpNorm (U 1) (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (2 ^ (a + 1)) * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ a / t) *
        ∫⁻ x, ‖U t x‖ₑ ^ p) ^ (1 / p) := by
    rw [heq 1 one_pos]
    refine rpow_le_lintegral_weight_of_le hp0 (A := fun t => ∫⁻ x, ‖U t x‖ₑ ^ p)
      (fun t ht => ?_) ha
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 : U 1 = heatSmooth (1 - t) (U t) := funext fun x => by
      rw [hU, heatSmooth_distribHeatFlow (sub_pos.mpr ht.2) ht0 hp hf x, sub_add_cancel]
    have h2 := (memLp_heatSmooth_of_memLp (sub_pos.mpr ht.2) hp (hUL t ht0)).2
    rw [← h1, heq 1 one_pos, heq t ht0] at h2
    exact (ENNReal.rpow_le_rpow_iff (by positivity)).mp h2
  -- the terms `ρ^{(j)}(1)`
  have hT : ∀ j ∈ Finset.range (n + 1),
      ‖(-1) ^ j / (j ! : ℝ) * ∫ x, U 1 x * iterLaplacian j g x‖ₑ ≤
        ENNReal.ofReal (1 / (j ! : ℝ) * ((d : ℝ) ^ j * (2 ^ (a + 1)) ^ (1 / p))) * P := by
    intro j hj
    have h2j : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
    have hsm := iterLaplacian_smooth hg hcg j
    have hc : ‖(-1) ^ j / (j ! : ℝ)‖ₑ = ENNReal.ofReal (1 / (j ! : ℝ)) := by
      rw [Real.enorm_eq_ofReal_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    calc ‖(-1) ^ j / (j ! : ℝ) * ∫ x, U 1 x * iterLaplacian j g x‖ₑ
        = ‖(-1) ^ j / (j ! : ℝ)‖ₑ * ‖∫ x, U 1 x * iterLaplacian j g x‖ₑ := enorm_mul _ _
      _ ≤ ENNReal.ofReal (1 / (j ! : ℝ)) * (eLpNorm (U 1) (ENNReal.ofReal p) volume *
          eLpNorm (iterLaplacian j g) (ENNReal.ofReal q) volume) :=
          mul_le_mul' hc.le (enorm_integral_mul_le_eLpNorm_mul hpq
            (hUL 1 one_pos).aestronglyMeasurable hsm.1.continuous.aestronglyMeasurable)
      _ ≤ ENNReal.ofReal (1 / (j ! : ℝ)) * ((ENNReal.ofReal (2 ^ (a + 1)) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ a / t) * ∫⁻ x, ‖U t x‖ₑ ^ p) ^ (1 / p) *
            ((d : ℝ≥0∞) ^ j * 1)) :=
          mul_le_mul' le_rfl (mul_le_mul' hU1
            ((eLpNorm_iterLaplacian_le β hq1.le hg h2j).trans (mul_le_mul' le_rfl hgn)))
      _ = _ := by
          rw [mul_one, ENNReal.mul_rpow_of_nonneg _ _ hpq.one_div_nonneg,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq.one_div_nonneg,
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (j ! : ℝ)),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg d),
            ENNReal.ofReal_natCast]
          ring
  -- the remainder `∫_0^1 s^n ρ^{(n+1)}(s) ds`
  have hRem : ‖∫ s in (0 : ℝ)..1, (-s) ^ n / (n ! : ℝ) *
      ∫ x, U s x * iterLaplacian (n + 1) g x‖ₑ ≤ ENNReal.ofReal C₃ * P := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    obtain ⟨H, hHm, hH⟩ :=
      exists_measurable_heatGradSq (2 * (n + 1)) hg.continuous.aestronglyMeasurable
    obtain ⟨HU, hHUm, hHU⟩ := exists_measurable_distribHeatFlow S
      (fun l hl => (hf l hl).aestronglyMeasurable)
    have hAm : AEMeasurable (fun s => ∫⁻ x, ‖U (s / 2) x‖ₑ ^ p)
        (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hF : Measurable (fun z : ℝ × Vec d => ‖HU z‖ₑ ^ p) := hHUm.enorm.pow_const p
      refine ((Measurable.lintegral_prod_right' (ν := volume) hF).comp
        (measurable_id.div_const 2)).aemeasurable.congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_))
      simp only [Function.comp_apply, id]
      refine lintegral_congr fun x => ?_
      rw [hU, hHU (s / 2) (half_pos hs.1) x]
    have hBm : AEMeasurable (fun s => ∫⁻ x,
        ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x)) ^ q)
        (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hF : Measurable (fun z : ℝ × Vec d => ENNReal.ofReal (Real.sqrt (H z)) ^ q) :=
        (hHm.sqrt.ennreal_ofReal).pow_const q
      refine ((Measurable.lintegral_prod_right' (ν := volume) hF).comp
        (measurable_id.div_const 2)).aemeasurable.congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_))
      simp only [Function.comp_apply, id]
      refine lintegral_congr fun x => ?_
      rw [hH (s / 2) (half_pos hs.1) x]
    have hL2 := lintegral_Ioc_mul_rpow_le hpq hab
      (A := fun r => ∫⁻ x, ‖U r x‖ₑ ^ p)
      (B := fun r => ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) r g x)) ^ q) hAm hBm
    have hD : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b / t) *
        ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) t g x)) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C₂ := by
      refine (hD2 g _ (isSobolevFamilyLp_of_smooth q m hg hcg)).trans ?_
      calc ENNReal.ofReal C₂ * fractionalSobolevSeminorm m β q
            (fun l => l.foldr coordinateDerivative g)
          ≤ ENNReal.ofReal C₂ * 1 := mul_le_mul' le_rfl ((le_add_left le_rfl).trans hgn)
        _ = _ := mul_one _
    -- (D.22): `ρ^{(n+1)}(s) = ∫ (u ∗ Φ(s/2, ·)) (Δ^{n+1} g ∗ Φ(s/2, ·))`
    have hsplit : ∀ s : ℝ, 0 < s → ∫ x, U s x * iterLaplacian (n + 1) g x =
        ∫ x, U (s / 2) x * heatSmooth (s / 2) (iterLaplacian (n + 1) g) x := by
      intro s hs
      have hs2 : 0 < s / 2 := half_pos hs
      have hk := iterLaplacian_smooth hg hcg (n + 1)
      rw [integral_mul_heatSmooth_comm hs2 (hUL (s / 2) hs2).aestronglyMeasurable
        (integrable_mul_euclideanHeatKernel_of_memLp (by positivity) hp.le (hUL (s / 2) hs2))
        hk.1.continuous hk.2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hU, heatSmooth_distribHeatFlow hs2 hs2 hp hf x, add_halves]
    have e1 : (0 : ℝ) ≤ 1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1) := by positivity
    have e2 : (0 : ℝ) ≤ 1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1) * (2 ^ a) ^ (1 / p) := by positivity
    have e3 : (0 : ℝ) ≤ 1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1) * (2 ^ a) ^ (1 / p) *
        (2 ^ b) ^ (1 / q) := by positivity
    calc ∫⁻ s in Ioc (0 : ℝ) 1, ‖(-s) ^ n / (n ! : ℝ) *
          ∫ x, U s x * iterLaplacian (n + 1) g x‖ₑ
        ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1)) *
            (ENNReal.ofReal (s ^ n) * (∫⁻ x, ‖U (s / 2) x‖ₑ ^ p) ^ (1 / p) *
              (∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x)) ^ q) ^
                (1 / q)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hc : ‖(-s) ^ n / (n ! : ℝ)‖ₑ =
              ENNReal.ofReal (s ^ n) * ENNReal.ofReal (1 / (n ! : ℝ)) := by
            rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (pow_nonneg hs.1.le n)]
            congr 1
            rw [abs_div, abs_pow, abs_neg, abs_of_pos hs.1, Nat.abs_cast, mul_one_div]
          rw [enorm_mul, hc, hsplit s hs.1]
          calc ENNReal.ofReal (s ^ n) * ENNReal.ofReal (1 / (n ! : ℝ)) *
                ‖∫ x, U (s / 2) x * heatSmooth (s / 2) (iterLaplacian (n + 1) g) x‖ₑ
              ≤ ENNReal.ofReal (s ^ n) * ENNReal.ofReal (1 / (n ! : ℝ)) *
                  (ENNReal.ofReal ((d : ℝ) ^ (n + 1)) *
                    (∫⁻ x, ‖U (s / 2) x‖ₑ ^ p) ^ (1 / p) *
                    (∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x)) ^ q) ^
                      (1 / q)) :=
                mul_le_mul' le_rfl (enorm_integral_mul_heatSmooth_iterLaplacian_le hpq
                  (hUL (s / 2) (half_pos hs.1)).aestronglyMeasurable hg hcg (half_pos hs.1) (n + 1))
            _ = _ := by
                rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (n ! : ℝ))]
                ring
      _ = ENNReal.ofReal (1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1)) *
            ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) *
              (∫⁻ x, ‖U (s / 2) x‖ₑ ^ p) ^ (1 / p) *
              (∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x)) ^ q) ^
                (1 / q) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1)) *
            ((ENNReal.ofReal (2 ^ a) * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ a / t) *
              ∫⁻ x, ‖U t x‖ₑ ^ p) ^ (1 / p) *
            (ENNReal.ofReal (2 ^ b) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b / t) *
              ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) t g x)) ^ q) ^ (1 / q)) :=
          mul_le_mul' le_rfl hL2
      _ ≤ ENNReal.ofReal (1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1)) *
            ((ENNReal.ofReal ((2 ^ a) ^ (1 / p)) * P) *
              (ENNReal.ofReal ((2 ^ b) ^ (1 / q)) * ENNReal.ofReal C₂)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.one_div_nonneg,
            ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.one_div_nonneg,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq.one_div_nonneg,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq.symm.one_div_nonneg]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hD))
      _ = ENNReal.ofReal C₃ * P := by
          rw [hC₃_def, ENNReal.ofReal_mul e3, ENNReal.ofReal_mul e2, ENNReal.ofReal_mul e1]
          ring
  refine (enorm_sub_le).trans ?_
  refine (add_le_add (enorm_sum_le _ _) le_rfl).trans ?_
  refine (add_le_add (Finset.sum_le_sum hT) hRem).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),
    ENNReal.ofReal_add hC₁ hC₃, add_mul, hC₁_def]

/-- **Proposition D.1, the first inequality of (D.2), for `u ∈ L^p(ℝ^d)`** (the case `S = {[]}` of
`propositionD1_distribution`): for `p ∈ (1, ∞)` and `α = m + β` with `m ∈ ℕ` and `β ∈ (0, 1)`,
`‖u‖_{W^{-α,p}(ℝ^d)} ≤ C (∫_0^1 (t^{α/2} ‖u ∗ Φ(t, ·)‖_{L^p(ℝ^d)})^p dt/t)^{1/p}`. -/
theorem propositionD1_fractional (m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, MemLp u (ENNReal.ofReal p) volume →
      negativeFractionalSobolevNorm m β p u ≤ ENNReal.ofReal C *
        (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * (m + β) / 2) / t) *
          ∫⁻ x, ‖heatSmooth t u x‖ₑ ^ p) ^ (1 / p) := by
  obtain ⟨C, hC, h⟩ := propositionD1_distribution (d := d) m hβ hβ1 hp
  refine ⟨C, hC, fun u hu => ?_⟩
  have h1 := h {[]} (fun _ => u) (fun _ _ => hu)
  have hpair : ∀ g, distribPairing {[]} (fun _ => u) g = ∫ x, u x * g x := fun g => by
    simp [distribPairing]
  have hheat : ∀ t, distribHeatFlow {[]} (fun _ => u) t = heatSmooth t u := fun t => by
    funext x
    simp [distribHeatFlow, heatKernelDeriv, heatSmooth_eq_kconv]
  unfold negativeFractionalSobolevNorm
  simpa only [negativeFractionalSobolevNormDistrib, hpair, hheat] using h1

end QSH
