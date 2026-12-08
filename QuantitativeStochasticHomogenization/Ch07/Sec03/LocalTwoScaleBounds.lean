import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69

/-!
# Section 7.3: Lemma 6.9 in `L^{p/2}` form, after a second mollification

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.3, the step of the proofs of Proposition 7.17 (AKM 18355-18395) and
Lemma 7.18 (AKM 18451-18487) that applies Lemma 6.9 "with `U = B_{2ε}(z)`" (resp. "with
`U = B_ε(z)`") at every centre `z`, then Hölder's inequality in `z` with the exponents `q` and
`qp/(q-p)`, the corrector norm, and Jensen's inequality for the local norms of `∇u`.

For `p ∈ (2, ∞)`, `q ∈ (p, ∞]`, `α ∈ [0, 1]`, `κ ≥ 1` (the radius `κε` of the balls of the
print), a bounded open set `L`, `ε > 0` and functions `f`, `g`, with `r = (1/p - 1/q)⁻¹ = qp/(q-p)`:

* `‖ζ_ε ∗ (1_L |f ζ_ε ∗ g|²)‖_{L^{p/2}(ℝ^d)} ≤ (C N_r(f) ‖g‖_{L^q(L + 3ε □₀)})²`
  (`exists_eLpNorm_mollifierConv_indicator_sq_mul_mollifierConv_le`);
* `‖ζ_ε ∗ (1_L |f ∇(ζ_ε ∗ g)|²)‖_{L^{p/2}(ℝ^d)} ≤ (C ε^{α-1} N_r(f) [g]_{W^{α,q}(L + 3ε □₀)})²`
  (`exists_eLpNorm_mollifierConv_indicator_sq_mul_gradient_le`),

where `N_r(f) = (ε^d ∑_{z ∈ εℤ^d ∩ (L + ε □₀)} ‖f‖_{L̲²(z + 2ε □₀)}^r)^{1/r}` is the lattice norm of
(6.23) and (6.46) (`latticeLqNorm`).

The route is the print's, in the order of the proof of Proposition 7.17 (AKM 18355-18395):

* Lemma 6.9 "with `U = B_{2ε}(z)`" at each centre `z` (18355-18364): the outer mollification at
  `z` is at most `C ε^{-d} ‖f H‖²_{L²(B_{κε}(z) ∩ L)}` (`enorm_mollifierConv_indicator_sq_le_ball`),
  and Lemma 6.9 (`lemma_6_9`, exponent `q`) on `U = B_{κε}(z) ∩ L` bounds this by
  `C ε^{-d} (N_{2q/(q-2)}(f; U) [g]_{U + 3ε □₀})²`;
* Hölder's inequality in `L^{p/2}` over the centres with the exponents for `L^q × L^{qp/(q-p)}`
  (18365-18379; `lintegral_rpow_mul_rpow_le_of_holder`);
* the corrector norm (18380-18390): difference of form, see below
  (`latticeLqNorm_ball_inter_rpow_le`, `lintegral_localLatticeMajorant_eq`);
* Jensen's inequality for the local norms of `∇u` (18391-18395): the integral over `z` of
  `[g]^q` on the cubes around `z` is `C ε^d [g]^q_{W^{α,q}(L + 3ε □₀)}` (`lintegral_lintegral_cube_eq`,
  `exists_sobolevSeminorm_cube_majorant`).

Difference of form (the corrector norm): the print measures the correctors by
`‖‖S^ε + φ^ε‖_{L̲²(· + 3ε □₀)}‖_{L^{qp/(q-p)}(B_3)}` and bounds it by (6.25); the approved statements of
Proposition 7.17 and Lemma 7.18 measure them by the lattice norm `X_{ε,p'}` of (6.23), which forces the
comparison of the integral over the centres of the local lattice norms of Lemma 6.9 with the lattice norm
`N_r(f; L)` (each lattice cube is seen from a set of centres of measure `C(d, κ) ε^d`).

The balls are the Euclidean balls `ball` of the library. The abstract form of these steps is `exists_eLpNorm_mollifierConv_indicator_sq_le_of_centres`.

For the consumers, `eLpNorm_restrict_mollifierConv_le_indicator` passes from a norm on a set `V`
to the norm on `ℝ^d` of the mollification of `1_L h`, for `L ⊇ V + B_ε`.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Measurability and localization of the mollification -/

/-- The mollification of a measurable function is measurable. -/
theorem aestronglyMeasurable_mollifierConv_of_aestronglyMeasurable {ε : ℝ} {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h volume) : AEStronglyMeasurable (mollifierConv ε h) volume := by
  have hk : Continuous (fun z : Vec d × Vec d => scaledMollifier ε (z.1 - z.2)) :=
    (contDiff_scaledMollifier (ε := ε)).continuous.comp (continuous_fst.sub continuous_snd)
  have hF : AEStronglyMeasurable (fun z : Vec d × Vec d => scaledMollifier ε (z.1 - z.2) * h z.2)
      ((volume : Measure (Vec d)).prod volume) :=
    hk.aestronglyMeasurable.mul hh.comp_snd
  exact hF.integral_prod_right'

/-- The mollification at `x` sees `h` on the ball `B_ε(x)` only: if that ball lies in `L`, then
`ζ_ε ∗ (1_L h)(x) = ζ_ε ∗ h(x)`. -/
theorem mollifierConv_indicator_eq {ε : ℝ} (hε : 0 < ε) {L : Set (Vec d)} {x : Vec d}
    (hx : ∀ y ∈ ball x ε, y ∈ L) (h : Vec d → ℝ) :
    mollifierConv ε (L.indicator h) x = mollifierConv ε h x := by
  unfold mollifierConv
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ L
  · simp only [Set.indicator_of_mem hy]
  · have h1 : ε ≤ euclideanNorm (y - x) := not_lt.1 fun h' => hy (hx y h')
    simp only [Set.indicator_of_notMem hy, scaledMollifier_sub_eq_zero_of_le hε h1, zero_mul,
      mul_zero]

/-- **Localization of the norm**: if the `ε`-balls around the points of `V` lie in `L`, then
`‖ζ_ε ∗ h‖_{L^t(V)} ≤ ‖ζ_ε ∗ (1_L h)‖_{L^t(ℝ^d)}`. -/
theorem eLpNorm_restrict_mollifierConv_le_indicator {ε : ℝ} (hε : 0 < ε) {V L : Set (Vec d)}
    (hV : MeasurableSet V) (hVL : ∀ x ∈ V, ∀ y ∈ ball x ε, y ∈ L) (h : Vec d → ℝ)
    (t : ℝ≥0∞) :
    eLpNorm (mollifierConv ε h) t (volume.restrict V) ≤
      eLpNorm (mollifierConv ε (L.indicator h)) t volume := by
  have h1 : mollifierConv ε h =ᵐ[volume.restrict V] mollifierConv ε (L.indicator h) :=
    (ae_restrict_iff' hV).2 (Eventually.of_forall fun x hx =>
      (mollifierConv_indicator_eq hε (hVL x hx) h).symm)
  rw [eLpNorm_congr_ae h1]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self


/-! ## The Euclidean balls around the centres -/

private theorem euclideanNorm_nonneg_l2s (v : Vec d) : 0 ≤ euclideanNorm v :=
  Real.sqrt_nonneg _

private theorem isOpen_ball_l2s (z : Vec d) (r : ℝ) : IsOpen (ball z r) :=
  isOpen_lt (mollifier_continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem abs_sub_lt_of_mem_ball_l2s {z v : Vec d} {r : ℝ} (hv : v ∈ ball z r) (i : Fin d) :
    |v i - z i| < r :=
  (abs_apply_le_euclideanNorm' (v - z) i).trans_lt hv

private theorem isBounded_ball_l2s (z : Vec d) (r : ℝ) : Bornology.IsBounded (ball z r) := by
  rcases le_or_gt r 0 with hr | hr
  · refine Bornology.IsBounded.subset Bornology.isBounded_empty fun v hv => ?_
    exact absurd ((euclideanNorm_nonneg_l2s (v - z)).trans_lt hv) (not_lt.2 hr)
  · refine Metric.isBounded_ball (x := z) (r := r) |>.subset fun v hv => ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq]
    exact abs_sub_lt_of_mem_ball_l2s hv i

/-! ## Lemma 6.9 at one centre: the outer mollification -/

/-- **The outer mollification at one centre**: for `κ ≥ 1`,
`ζ_ε ∗ (1_L F²)(z) ≤ ‖ζ‖⁻¹ ε^{-d} ‖F‖²_{L²(B_{κε}(z) ∩ L)}`. -/
theorem enorm_mollifierConv_indicator_sq_le_ball {ε κ : ℝ} (hε : 0 < ε) (hκ : 1 ≤ κ)
    {L : Set (Vec d)} (hL : MeasurableSet L) (z : Vec d) (F : Vec d → ℝ) :
    ‖mollifierConv ε (L.indicator fun y => F y ^ 2) z‖ₑ ≤
      ENNReal.ofReal ((∫ y : Vec d, standardMollifierProfile y)⁻¹ * (ε ^ d)⁻¹) *
        eLpNorm F 2 (volume.restrict (ball z (κ * ε) ∩ L)) ^ (2 : ℝ) := by
  have hεκ : ε ≤ κ * ε := le_mul_of_one_le_left hε.le hκ
  refine (enorm_mollifierConv_le hε (isOpen_ball_l2s z (κ * ε)).measurableSet
    (fun y hy => lt_of_lt_of_le hy hεκ) _).trans (mul_le_mul' le_rfl ?_)
  calc ∫⁻ y in ball z (κ * ε), ‖L.indicator (fun y => F y ^ 2) y‖ₑ
      = ∫⁻ y in ball z (κ * ε), L.indicator (fun y => ‖F y‖ₑ ^ (2 : ℝ)) y := by
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ L
        · simp only [Set.indicator_of_mem hy, enorm_pow, ENNReal.rpow_two]
        · simp only [Set.indicator_of_notMem hy, enorm_zero]
    _ = ∫⁻ y in ball z (κ * ε) ∩ L, ‖F y‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_indicator hL, Measure.restrict_restrict hL, Set.inter_comm]
    _ ≤ _ := lintegral_enorm_rpow_two_le _ F

/-- The lattice points of `(B_{κε}(z) ∩ L) + ε □₀` lie in `L + ε □₀`, and the centre `z` lies in
their cube `ε n + (2κ+1)ε □₀`. -/
theorem mem_cube_of_mem_cubeThickening_ball_inter {ε κ : ℝ} {z : Vec d} {L : Set (Vec d)}
    {n : LatticeIndex d} (hn : ε • latticeShift n ∈ cubeThickening (ball z (κ * ε) ∩ L) ε) :
    z ∈ cube (ε • latticeShift n) ((2 * κ + 1) * ε) ∧
      ε • latticeShift n ∈ cubeThickening L ε := by
  obtain ⟨v, ⟨hvz, hvL⟩, hnv⟩ := hn
  refine ⟨fun i => ?_, ⟨v, hvL, hnv⟩⟩
  have h1 : |v i - z i| < κ * ε := abs_sub_lt_of_mem_ball_l2s hvz i
  have h2 : |(ε • latticeShift n) i - v i| < ε / 2 := hnv i
  have h3 := abs_sub_le (z i) (v i) ((ε • latticeShift n) i)
  have h4 := abs_sub_comm (z i) (v i)
  have h5 := abs_sub_comm (v i) ((ε • latticeShift n) i)
  show |z i - (ε • latticeShift n) i| < (2 * κ + 1) * ε / 2
  linarith

/-- The `3ε`-thickening of `B_{κε}(z) ∩ L` lies in `(z + (2κ+3)ε □₀) ∩ (L + 3ε □₀)`. -/
theorem cubeThickening_ball_inter_subset {ε κ : ℝ} (z : Vec d) (L : Set (Vec d)) :
    cubeThickening (ball z (κ * ε) ∩ L) (3 * ε) ⊆
      cube z ((2 * κ + 3) * ε) ∩ cubeThickening L (3 * ε) := by
  rintro y ⟨v, ⟨hvz, hvL⟩, hyv⟩
  refine ⟨fun i => ?_, v, hvL, hyv⟩
  have h1 : |v i - z i| < κ * ε := abs_sub_lt_of_mem_ball_l2s hvz i
  have h2 : |y i - v i| < 3 * ε / 2 := hyv i
  have h3 := abs_sub_le (y i) (v i) (z i)
  show |y i - z i| < (2 * κ + 3) * ε / 2
  linarith

/-! ## The corrector norm: the local lattice norms against the lattice norm on `L` -/

/-- **A local lattice norm against the larger exponent**: if all the lattice points of `U` lie in
cubes `ε n + κ ε □₀` around one point `w` (at most `⌈κ⌉₊^d` of them), then for `0 < s ≤ r`,
`N_s(A; U)^r ≤ (ε^d ⌈κ⌉₊^d)^{r/s} ∑_{z ∈ εℤ^d ∩ U} A(z)^r`. -/
theorem latticeLqNorm_rpow_le_mul_tsum {ε : ℝ} (hε : 0 < ε) (κ : ℝ) {U : Set (Vec d)} {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (A : Vec d → ℝ≥0∞) (w : Vec d)
    (hU : ∀ z : LatticeIndex d, ε • latticeShift z ∈ U → w ∈ cube (ε • latticeShift z) (κ * ε)) :
    latticeLqNorm ε U s A ^ r ≤ (ENNReal.ofReal (ε ^ d) * ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞)) ^ (r / s) *
      ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ U}, A (ε • latticeShift z.1) ^ r := by
  have hr : 0 < r := hs.trans_le hsr
  set T := ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ U}, A (ε • latticeShift z.1) ^ r
    with hT
  have h1 : ∀ z : {n : LatticeIndex d // ε • latticeShift n ∈ U},
      A (ε • latticeShift z.1) ^ s ≤
        T ^ (s / r) * (cube (ε • latticeShift z.1) (κ * ε)).indicator (fun _ => (1 : ℝ≥0∞)) w := by
    intro z
    rw [Set.indicator_of_mem (hU z.1 z.2), mul_one]
    calc A (ε • latticeShift z.1) ^ s = (A (ε • latticeShift z.1) ^ r) ^ (s / r) := by
          rw [← ENNReal.rpow_mul]
          congr 1
          field_simp
      _ ≤ T ^ (s / r) :=
          ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun z : {n : LatticeIndex d //
            ε • latticeShift n ∈ U} => A (ε • latticeShift z.1) ^ r) z) (by positivity)
  have h2 : ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ U}, A (ε • latticeShift z.1) ^ s ≤
      T ^ (s / r) * ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) := by
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (tsum_indicator_cube_le hε κ {n : LatticeIndex d | ε • latticeShift n ∈ U} w)
  unfold latticeLqNorm
  rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  calc (ENNReal.ofReal (ε ^ d) * ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ U},
        A (ε • latticeShift z.1) ^ s) ^ (r / s)
      ≤ (ENNReal.ofReal (ε ^ d) * (T ^ (s / r) * ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞))) ^ (r / s) :=
        ENNReal.rpow_le_rpow (mul_le_mul' le_rfl h2) (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show s / r * (r / s) = 1 by field_simp, ENNReal.rpow_one]
        ring

/-- **The majorant of the local lattice sums**: `Ψ(z) = ∑_{n ∈ εℤ^d ∩ (L + ε □₀)} 1_{ε n + R □₀}(z) A(ε n)^r`,
a measurable function of the centre `z`. -/
def localLatticeMajorant (ε R r : ℝ) (L : Set (Vec d)) (A : Vec d → ℝ≥0∞) (z : Vec d) : ℝ≥0∞ :=
  ∑' n : {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening L ε},
    (cube (ε • latticeShift n.1) R).indicator (fun _ => (1 : ℝ≥0∞)) z * A (ε • latticeShift n.1) ^ r

theorem measurable_localLatticeMajorant (ε R r : ℝ) (L : Set (Vec d)) (A : Vec d → ℝ≥0∞) :
    Measurable (localLatticeMajorant ε R r L A) :=
  Measurable.tsum fun _ =>
    (measurable_const.indicator (measurableSet_cube_eq _ _)).mul measurable_const

/-- **The integral over the centres of the majorant** (the difference of form):
`∫ Ψ = R^d ∑_{n ∈ εℤ^d ∩ (L + ε □₀)} A(ε n)^r`. -/
theorem lintegral_localLatticeMajorant_eq (ε R r : ℝ) (L : Set (Vec d)) (A : Vec d → ℝ≥0∞) :
    ∫⁻ z, localLatticeMajorant ε R r L A z = ENNReal.ofReal R ^ d *
      ∑' n : {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening L ε},
        A (ε • latticeShift n.1) ^ r := by
  unfold localLatticeMajorant
  rw [lintegral_tsum fun _ =>
    ((measurable_const.indicator (measurableSet_cube_eq _ _)).mul_const _).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [lintegral_mul_const _ (measurable_const.indicator (measurableSet_cube_eq _ _)),
    lintegral_indicator_const (measurableSet_cube_eq _ _), one_mul, volume_cube_eq_ofReal_pow]

/-- **The local lattice norm at a centre against the majorant**: for `U = B_{κε}(z) ∩ L`,
`N_s(A; U + ε □₀)^r ≤ (ε^d ⌈2κ+1⌉₊^d)^{r/s} Ψ(z)` with `R = (2κ+1)ε`. -/
theorem latticeLqNorm_ball_inter_rpow_le {ε κ s r : ℝ} (hε : 0 < ε) (hs : 0 < s) (hsr : s ≤ r)
    (L : Set (Vec d)) (A : Vec d → ℝ≥0∞) (z : Vec d) :
    latticeLqNorm ε (cubeThickening (ball z (κ * ε) ∩ L) ε) s A ^ r ≤
      (ENNReal.ofReal (ε ^ d) * ((⌈2 * κ + 1⌉₊ ^ d : ℕ) : ℝ≥0∞)) ^ (r / s) *
        localLatticeMajorant ε ((2 * κ + 1) * ε) r L A z := by
  refine (latticeLqNorm_rpow_le_mul_tsum hε (2 * κ + 1) hs hsr A z
    fun n hn => (mem_cube_of_mem_cubeThickening_ball_inter hn).1).trans
    (mul_le_mul' le_rfl ?_)
  unfold localLatticeMajorant
  set G : {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening L ε} → ℝ≥0∞ := fun n =>
    (cube (ε • latticeShift n.1) ((2 * κ + 1) * ε)).indicator (fun _ => (1 : ℝ≥0∞)) z *
      A (ε • latticeShift n.1) ^ r with hG
  obtain ⟨ι, hιv⟩ : ∃ ι : {n : LatticeIndex d //
      ε • latticeShift n ∈ cubeThickening (ball z (κ * ε) ∩ L) ε} →
      {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening L ε}, ∀ n, (ι n).1 = n.1 :=
    ⟨fun n => ⟨n.1, (mem_cube_of_mem_cubeThickening_ball_inter n.2).2⟩, fun _ => rfl⟩
  have hι : Function.Injective ι := fun n n' h =>
    Subtype.ext (by rw [← hιv n, ← hιv n', h])
  calc ∑' n : {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening (ball z (κ * ε) ∩ L) ε},
        A (ε • latticeShift n.1) ^ r = ∑' n, G (ι n) := by
        refine tsum_congr fun n => ?_
        simp only [hG, hιv]
        rw [Set.indicator_of_mem (mem_cube_of_mem_cubeThickening_ball_inter n.2).1, one_mul]
    _ ≤ ∑' n, G n := ENNReal.tsum_comp_le_tsum_of_injective hι G

/-! ## Jensen's inequality for the local norms (Fubini over the centres) -/

/-- **Averages over the cubes around the centres**: for an a.e.-measurable `G ≥ 0`,
`z ↦ ∫_{z + R □₀} G` is a.e.-measurable and `∫_{ℝ^d} ∫_{z + R □₀} G dz = R^d ∫ G`. -/
theorem lintegral_lintegral_cube_eq {G : Vec d → ℝ≥0∞} (hG : AEMeasurable G volume) (R : ℝ) :
    AEMeasurable (fun z => ∫⁻ x, (cube z R).indicator G x) volume ∧
      ∫⁻ z, ∫⁻ x, (cube z R).indicator G x = ENNReal.ofReal R ^ d * ∫⁻ x, G x := by
  set G' := hG.mk G with hG'
  have hG'm : Measurable G' := hG.measurable_mk
  have hGG : G =ᵐ[volume] G' := hG.ae_eq_mk
  set E : Set (Vec d × Vec d) := {q | q.2 ∈ cube q.1 R} with hE
  have hEm : MeasurableSet E := by
    have h : E = ⋂ i : Fin d, {q : Vec d × Vec d | |q.2 i - q.1 i| < R / 2} := by
      ext q
      simp [hE, cube]
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_lt
      ((((continuous_apply i).comp continuous_snd).sub
        ((continuous_apply i).comp continuous_fst)).abs.measurable) measurable_const
  have hF : Measurable (E.indicator fun q : Vec d × Vec d => G' q.2) :=
    (hG'm.comp measurable_snd).indicator hEm
  have hz : ∀ z, ∫⁻ x, (cube z R).indicator G x =
      ∫⁻ x, E.indicator (fun q : Vec d × Vec d => G' q.2) (z, x) := by
    intro z
    refine lintegral_congr_ae ?_
    filter_upwards [hGG] with x hx
    by_cases hxz : x ∈ cube z R
    · rw [Set.indicator_of_mem hxz, Set.indicator_of_mem (show (z, x) ∈ E from hxz), hx]
    · rw [Set.indicator_of_notMem hxz, Set.indicator_of_notMem (show (z, x) ∉ E from hxz)]
  have hfun : (fun z => ∫⁻ x, (cube z R).indicator G x) =
      fun z => ∫⁻ x, E.indicator (fun q : Vec d × Vec d => G' q.2) (z, x) := funext hz
  refine ⟨hfun ▸ hF.lintegral_prod_right'.aemeasurable, ?_⟩
  have hF' : AEMeasurable (Function.uncurry fun z x =>
      E.indicator (fun q : Vec d × Vec d => G' q.2) (z, x)) (volume.prod volume) :=
    hF.aemeasurable
  rw [hfun, lintegral_lintegral_swap hF']
  have hx : ∀ x, ∫⁻ z, E.indicator (fun q : Vec d × Vec d => G' q.2) (z, x) =
      G' x * ENNReal.ofReal R ^ d := by
    intro x
    have h : (fun z => E.indicator (fun q : Vec d × Vec d => G' q.2) (z, x)) =
        (cube x R).indicator fun _ => G' x := by
      funext z
      by_cases hzx : z ∈ cube x R
      · have hxz : (z, x) ∈ E := fun i => by rw [abs_sub_comm]; exact hzx i
        rw [Set.indicator_of_mem hxz, Set.indicator_of_mem hzx]
      · have hxz : (z, x) ∉ E := fun h => hzx fun i => by rw [abs_sub_comm]; exact h i
        rw [Set.indicator_of_notMem hxz, Set.indicator_of_notMem hzx]
    rw [h, lintegral_indicator_const (measurableSet_cube_eq _ _), volume_cube_eq_ofReal_pow]
  simp only [hx]
  rw [lintegral_mul_const _ hG'm, mul_comm, lintegral_congr_ae hGG]

/-- The integral of `F` over `(z + R □₀) ∩ V` as the integral of `1_{z + R □₀} 1_V F`. -/
theorem setLIntegral_cube_inter_eq {V : Set (Vec d)} (hV : MeasurableSet V) (z : Vec d) (R : ℝ)
    (F : Vec d → ℝ≥0∞) :
    ∫⁻ x in cube z R ∩ V, F x = ∫⁻ x, (cube z R).indicator (V.indicator F) x := by
  rw [lintegral_indicator (measurableSet_cube_eq z R), lintegral_indicator hV,
    Measure.restrict_restrict hV, Set.inter_comm]

/-- **A measurable majorant from a density**: if `[·]^q` on `(z + R □₀) ∩ V` is at most
`c ∫_{z + R □₀} G` and `c ∫ G = [·]_V^q`, then `B(z) = (c ∫_{z + R □₀} G)^{1/q}` is a measurable
majorant with `∫ B^q = R^d [·]_V^q`. -/
theorem exists_cube_majorant_of_density {q : ℝ} (hq : 0 < q) (R : ℝ) (N : Vec d → ℝ≥0∞)
    (N0 : ℝ≥0∞) (c : ℝ≥0∞) {G : Vec d → ℝ≥0∞} (hG : AEMeasurable G volume)
    (hN : ∀ z, N z ^ q ≤ c * ∫⁻ x, (cube z R).indicator G x) (h0 : c * ∫⁻ x, G x = N0 ^ q) :
    ∃ B : Vec d → ℝ≥0∞, (∀ z, N z ≤ B z) ∧ AEMeasurable B volume ∧
      ∫⁻ z, B z ^ q = ENNReal.ofReal R ^ d * N0 ^ q := by
  obtain ⟨hm, hI⟩ := lintegral_lintegral_cube_eq hG R
  refine ⟨fun z => (c * ∫⁻ x, (cube z R).indicator G x) ^ (1 / q), fun z => ?_,
    (hm.const_mul c).pow_const _, ?_⟩
  · calc N z = (N z ^ q) ^ (1 / q) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow (hN z) (by positivity)
  · have h1 : ∀ z, ((c * ∫⁻ x, (cube z R).indicator G x) ^ (1 / q)) ^ q =
        c * ∫⁻ x, (cube z R).indicator G x := fun z => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
    simp only [h1]
    rw [lintegral_const_mul'' c hm, hI, ← h0]
    ring

/-- **Jensen's inequality for the local seminorms, as a majorant**: for a measurable `V`,
`q ∈ (0, ∞]`, `α ≥ 0` and `g` measurable on `V` (`|Dg|` measurable on `V` if `α ≥ 1`), there is
`B(z) ≥ [g]_{W^{α,q}((z + R □₀) ∩ V)}` with `B ≤ [g]_{W^{α,q}(V)}` if `q = ∞` and, if `q < ∞`,
`B` measurable with `∫ B^q = R^d [g]^q_{W^{α,q}(V)}`. -/
theorem exists_sobolevSeminorm_cube_majorant (R : ℝ) {V : Set (Vec d)} (hV : MeasurableSet V)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) {α : ℝ} (hα0 : 0 ≤ α) (g : Vec d → ℝ) (Dg : Vec d → Vec d)
    (hg : AEStronglyMeasurable g (volume.restrict V))
    (hDg : 1 ≤ α → AEStronglyMeasurable (fun x => euclideanNorm (Dg x)) (volume.restrict V)) :
    ∃ B : Vec d → ℝ≥0∞, (∀ z, sobolevSeminorm α q (cube z R ∩ V) g Dg ≤ B z) ∧
      (q = ⊤ → ∀ z, B z ≤ sobolevSeminorm α q V g Dg) ∧
      (q ≠ ⊤ → AEMeasurable B volume ∧
        ∫⁻ z, B z ^ q.toReal = ENNReal.ofReal R ^ d * sobolevSeminorm α q V g Dg ^ q.toReal) := by
  by_cases htop : q = ⊤
  · exact ⟨fun z => sobolevSeminorm α q (cube z R ∩ V) g Dg, fun z => le_rfl,
      fun _ z => sobolevSeminorm_mono Set.inter_subset_right g Dg, fun h => absurd htop h⟩
  have hqt : 0 < q.toReal := ENNReal.toReal_pos hq0 htop
  -- the `L^q` norms of a function measurable on `V`
  have hLq : ∀ h : Vec d → ℝ, AEStronglyMeasurable h (volume.restrict V) →
      ∃ B : Vec d → ℝ≥0∞, (∀ z, eLpNorm h q (volume.restrict (cube z R ∩ V)) ≤ B z) ∧
        AEMeasurable B volume ∧
        ∫⁻ z, B z ^ q.toReal =
          ENNReal.ofReal R ^ d * eLpNorm h q (volume.restrict V) ^ q.toReal := by
    intro h hh
    have hG : AEMeasurable (V.indicator fun x => ‖h x‖ₑ ^ q.toReal) volume :=
      (aemeasurable_indicator_iff hV).2 (hh.enorm.pow_const _)
    refine exists_cube_majorant_of_density hqt R _ _ 1 hG (fun z => le_of_eq ?_) ?_
    · rw [one_mul, eLpNorm_toReal_rpow_eq_lintegral hqt
        (hh.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)),
        setLIntegral_cube_inter_eq hV]
    · rw [one_mul, eLpNorm_toReal_rpow_eq_lintegral hqt hh, lintegral_indicator hV]
  rcases hα0.eq_or_lt with h0 | h0
  · obtain ⟨B, hB, hBm, hBI⟩ := hLq g hg
    refine ⟨B, fun z => ?_, fun h => absurd h htop, fun _ => ⟨hBm, ?_⟩⟩
    · rw [sobolevSeminorm_of_eq_zero h0.symm]
      exact hB z
    · rw [sobolevSeminorm_of_eq_zero h0.symm]
      exact hBI
  rcases lt_or_ge α 1 with h1 | h1
  · -- the fractional seminorm: Fubini on the double integral, the inner one over all of `V`
    set k : Vec d → Vec d → ℝ≥0∞ := fun x y => ENNReal.ofReal (|g x - g y| ^ q.toReal /
      euclideanNorm (x - y) ^ ((d : ℝ) + α * q.toReal)) with hk
    set g' := hg.mk g with hg'
    have hg'm : StronglyMeasurable g' := hg.stronglyMeasurable_mk
    have hgg : g =ᵐ[volume.restrict V] g' := hg.ae_eq_mk
    set k' : Vec d → Vec d → ℝ≥0∞ := fun x y => ENNReal.ofReal (|g' x - g' y| ^ q.toReal /
      euclideanNorm (x - y) ^ ((d : ℝ) + α * q.toReal)) with hk'
    have hk'm : Measurable fun w : Vec d × Vec d => k' w.1 w.2 := by
      have hm1 : Measurable fun w : Vec d × Vec d => g' w.1 - g' w.2 :=
        (hg'm.measurable.comp measurable_fst).sub (hg'm.measurable.comp measurable_snd)
      have hm2 : Measurable fun w : Vec d × Vec d => euclideanNorm (w.1 - w.2) :=
        (mollifier_continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)).measurable
      exact (((continuous_abs.measurable.comp hm1).pow_const _).div
        (hm2.pow_const _)).ennreal_ofReal
    have hK'm : Measurable fun x => ∫⁻ y in V, k' x y := hk'm.lintegral_prod_right'
    have hKK' : (fun x => ∫⁻ y in V, k x y) =ᵐ[volume.restrict V] fun x => ∫⁻ y in V, k' x y := by
      filter_upwards [hgg] with x hx
      refine lintegral_congr_ae ?_
      filter_upwards [hgg] with y hy
      simp only [hk, hk', hx, hy]
    have hG : AEMeasurable (V.indicator fun x => ∫⁻ y in V, k x y) volume :=
      (aemeasurable_indicator_iff hV).2 (hK'm.aemeasurable.congr hKK'.symm)
    have hNz : ∀ z, sobolevSeminorm α q (cube z R ∩ V) g Dg ^ q.toReal ≤
        ENNReal.ofReal (1 - α) *
          ∫⁻ x, (cube z R).indicator (V.indicator fun x => ∫⁻ y in V, k x y) x := by
      intro z
      rw [sobolevSeminorm_of_pos_of_lt_one h0 h1, fractionalSeminormOn_rpow_eq hqt,
        ← setLIntegral_cube_inter_eq hV]
      exact mul_le_mul' le_rfl (lintegral_mono fun x =>
        lintegral_mono_set Set.inter_subset_right)
    have hN0 : ENNReal.ofReal (1 - α) * ∫⁻ x, V.indicator (fun x => ∫⁻ y in V, k x y) x =
        sobolevSeminorm α q V g Dg ^ q.toReal := by
      rw [lintegral_indicator hV, sobolevSeminorm_of_pos_of_lt_one h0 h1,
        fractionalSeminormOn_rpow_eq hqt]
    obtain ⟨B, hB, hBm, hBI⟩ := exists_cube_majorant_of_density hqt R
      (fun z => sobolevSeminorm α q (cube z R ∩ V) g Dg) (sobolevSeminorm α q V g Dg)
      (ENNReal.ofReal (1 - α)) hG hNz hN0
    exact ⟨B, hB, fun h => absurd h htop, fun _ => ⟨hBm, hBI⟩⟩
  · obtain ⟨B, hB, hBm, hBI⟩ := hLq _ (hDg h1)
    refine ⟨B, fun z => ?_, fun h => absurd h htop, fun _ => ⟨hBm, ?_⟩⟩
    · rw [sobolevSeminorm_of_one_le h1]
      exact hB z
    · rw [sobolevSeminorm_of_one_le h1]
      exact hBI

/-! ## Hölder's inequality over the centres -/

/-- **Hölder's inequality for the integral over the centres**, with the exponents `r/p` and `q/p`,
`1/r = 1/p - 1/q`: `∫ a^p b^p ≤ M^{p/q} (∫ a^r)^{p/r} B^p` if `∫ b^q ≤ M B^q` (`q < ∞`), and
`∫ a^p b^p ≤ (∫ a^p) B^p` if `b ≤ B` (`q = ∞`, then `r = p`). -/
theorem lintegral_rpow_mul_rpow_le_of_holder {a b : Vec d → ℝ≥0∞} {p r : ℝ} {q : ℝ≥0∞}
    (hp : 0 < p) (hr : 1 / r = 1 / p - 1 / q.toReal) (hqp : 1 / q.toReal < 1 / p)
    (hqt : q ≠ ⊤ → 0 < q.toReal) (ha : AEMeasurable a volume) (M B0 : ℝ≥0∞)
    (hBtop : q = ⊤ → ∀ x, b x ≤ B0) (hb : q ≠ ⊤ → AEMeasurable b volume)
    (hBfin : q ≠ ⊤ → ∫⁻ x, b x ^ q.toReal ≤ M * B0 ^ q.toReal) :
    ∫⁻ x, a x ^ p * b x ^ p ≤ M ^ (p / q.toReal) * (∫⁻ x, a x ^ r) ^ (p / r) * B0 ^ p := by
  have hpne : p ≠ 0 := hp.ne'
  have hr0 : 0 < r := one_div_pos.1 (by rw [hr]; linarith)
  by_cases htop : q = ⊤
  · have hq0 : q.toReal = 0 := by rw [htop, ENNReal.toReal_top]
    have hrp : r = p := by
      rw [hq0, div_zero, sub_zero] at hr
      have h := congrArg (fun x : ℝ => x⁻¹) hr
      simpa using h
    rw [hq0, div_zero, ENNReal.rpow_zero, one_mul, hrp, div_self hpne, ENNReal.rpow_one,
      ← lintegral_mul_const'' _ (ha.pow_const p)]
    exact lintegral_mono fun x =>
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hBtop htop x) hp.le)
  · have hq' := hqt htop
    have hhol : (r / p).HolderConjugate (q.toReal / p) := by
      rw [Real.holderConjugate_iff]
      constructor
      · rw [lt_div_iff₀ hp, one_mul]
        have h1 : 1 / r < 1 / p := by
          rw [hr]
          have := one_div_pos.2 hq'
          linarith
        exact (one_div_lt_one_div hr0 hp).1 h1
      · rw [inv_div, inv_div, div_eq_mul_one_div p r, hr, mul_sub, mul_one_div_cancel hpne,
          mul_one_div]
        ring
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhol (ha.pow_const p)
      ((hb htop).pow_const p)
    have e1 : ∀ x, (a x ^ p) ^ (r / p) = a x ^ r := fun x => by
      rw [← ENNReal.rpow_mul, show p * (r / p) = r by field_simp]
    have e2 : ∀ x, (b x ^ p) ^ (q.toReal / p) = b x ^ q.toReal := fun x => by
      rw [← ENNReal.rpow_mul, show p * (q.toReal / p) = q.toReal by field_simp]
    simp only [Pi.mul_apply, e1, e2, one_div_div] at h1
    refine h1.trans ?_
    calc (∫⁻ x, a x ^ r) ^ (p / r) * (∫⁻ x, b x ^ q.toReal) ^ (p / q.toReal)
        ≤ (∫⁻ x, a x ^ r) ^ (p / r) * (M * B0 ^ q.toReal) ^ (p / q.toReal) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hBfin htop) (by positivity))
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show q.toReal * (p / q.toReal) = p by field_simp]
          ring

/-! ## Lemma 6.9 at every centre, Hölder and the corrector norm -/

/-- **The `L^{p/2}` norm of the mollified square, from Lemma 6.9 at every centre.** For
`p ∈ (2, ∞)`, `q ∈ (p, ∞]`, `κ ≥ 1` and `M > 0` there is `C` such that the following holds for an
open `L`, `ε > 0`, functions `f`, `H`, a number `c` and a function `B ≥ 0` of the centres: if at
every centre `z` Lemma 6.9 holds on `U = B_{κε}(z) ∩ L` in the form
`‖f H‖_{L²(U)} ≤ c N_{2q/(q-2)}(f; U) B(z)`, and `∫ B^q ≤ M ε^d B₀^q` (`B ≤ B₀` if `q = ∞`), then
`‖ζ_ε ∗ (1_L |f H|²)‖_{L^{p/2}(ℝ^d)} ≤ (C c N_r(f; L) B₀)²` with `r = qp/(q-p)`.
`H` is measurable on `L` and `B` is measurable when `B₀ < ∞`. -/
theorem exists_eLpNorm_mollifierConv_indicator_sq_le_of_centres {p : ℝ} (hp : 2 < p)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p < q) {κ : ℝ} (hκ : 1 ≤ κ) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Set (Vec d)), IsOpen L → ∀ ε : ℝ, 0 < ε →
      ∀ (f H : Vec d → ℝ) (c : ℝ≥0∞) (B : Vec d → ℝ≥0∞) (B0 : ℝ≥0∞),
      (B0 ≠ ⊤ → AEStronglyMeasurable H (volume.restrict L)) →
      (∀ z : Vec d, eLpNorm (fun x => f x * H x) 2 (volume.restrict (ball z (κ * ε) ∩ L)) ≤
        c * latticeLqNorm ε (cubeThickening (ball z (κ * ε) ∩ L) ε) (dualExponent q)
          (cubeMeanL2 ε f) * B z) →
      (q = ⊤ → ∀ z, B z ≤ B0) →
      (q ≠ ⊤ → B0 ≠ ⊤ → AEMeasurable B volume) →
      (q ≠ ⊤ → ∫⁻ z, B z ^ q.toReal ≤ ENNReal.ofReal (M * ε ^ d) * B0 ^ q.toReal) →
      eLpNorm (mollifierConv ε (L.indicator fun x => (f x * H x) ^ 2)) (ENNReal.ofReal (p / 2))
          volume ≤
        (ENNReal.ofReal C * c *
          latticeLqNorm ε (cubeThickening L ε) (1 / p - 1 / q.toReal)⁻¹ (cubeMeanL2 ε f) *
          B0) ^ 2 := by
  -- the exponents
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  have hq2 : 2 < q := by
    have h2 : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
    exact h2.trans hq
  have hqp : 1 / q.toReal < 1 / p := by
    by_cases htop : q = ⊤
    · rw [htop, ENNReal.toReal_top, div_zero]
      exact one_div_pos.2 hp0
    · exact one_div_lt_one_div_of_lt hp0 ((ENNReal.ofReal_lt_iff_lt_toReal hp0.le htop).1 hq)
  have hqt : q ≠ ⊤ → 0 < q.toReal := fun htop =>
    hp0.trans ((ENNReal.ofReal_lt_iff_lt_toReal hp0.le htop).1 hq)
  have hs0 : 0 < dualExponent q := dualExponent_pos hq2
  have hs1 : 1 / dualExponent q = 1 / 2 - 1 / q.toReal := one_div_dualExponent hq2
  set s := dualExponent q with hs_def
  set r := (1 / p - 1 / q.toReal)⁻¹ with hr_def
  have hr0 : 0 < r := inv_pos.2 (by linarith)
  have hr1 : 1 / r = 1 / p - 1 / q.toReal := by rw [hr_def, one_div, inv_inv]
  have hsr : s ≤ r := by
    have h1 : 1 / r ≤ 1 / s := by
      rw [hr1, hs1]
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp.le
      linarith
    exact (one_div_le_one_div hr0 hs0).1 h1
  have hps : 0 ≤ p / s := by positivity
  have hpr : 0 ≤ p / r := by positivity
  have hpq : 0 ≤ p / q.toReal := div_nonneg hp0.le ENNReal.toReal_nonneg
  have hRc : 0 < 2 * κ + 1 := by linarith
  -- the constant
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (∫ y : Vec d, standardMollifierProfile y)⁻¹ := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ inv_pos.2 integral_standardMollifierProfile_pos
  set m : ℝ≥0∞ := ((⌈2 * κ + 1⌉₊ ^ d : ℕ) : ℝ≥0∞) with hm
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact_mod_cast (pow_pos (Nat.ceil_pos.2 hRc) d).ne'
  have hmt : m ≠ ⊤ := ENNReal.natCast_ne_top _
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ≥0∞, A = ENNReal.ofReal (K ^ (p / 2) * M ^ (p / q.toReal) *
      ((2 * κ + 1) ^ d) ^ (p / r)) * m ^ (p / s) := ⟨_, rfl⟩
  have hA0 : A ≠ 0 := by
    rw [hA_def]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hm0) hmt).ne'
  have hAt : A ≠ ⊤ := by
    rw [hA_def]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hps hmt)
  have hCpos : 0 < A.toReal ^ (1 / p) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hA0 hAt) _
  refine ⟨A.toReal ^ (1 / p), hCpos, ?_⟩
  have hCA : ENNReal.ofReal (A.toReal ^ (1 / p)) = A ^ (1 / p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hAt]
  intro L hL ε hε f H c B B0 hH hcentre hBtop hBmeas hBfin
  have hR0 : 0 < (2 * κ + 1) * ε := mul_pos hRc hε
  set N := latticeLqNorm ε (cubeThickening L ε) r (cubeMeanL2 ε f) with hN
  set Φ := mollifierConv ε (L.indicator fun x => (f x * H x) ^ 2) with hΦ
  set S := ∑' n : {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening L ε},
    cubeMeanL2 ε f (ε • latticeShift n.1) ^ r with hS
  set Ψ := localLatticeMajorant ε ((2 * κ + 1) * ε) r L (cubeMeanL2 ε f) with hΨ
  set Nt : Vec d → ℝ≥0∞ := fun z => ((ENNReal.ofReal (ε ^ d) * m) ^ (r / s) * Ψ z) ^ (1 / r)
    with hNt
  -- Lemma 6.9 at one centre and the local lattice norm against the majorant
  have hNNt : ∀ z, latticeLqNorm ε (cubeThickening (ball z (κ * ε) ∩ L) ε) s
      (cubeMeanL2 ε f) ≤ Nt z := by
    intro z
    calc latticeLqNorm ε (cubeThickening (ball z (κ * ε) ∩ L) ε) s (cubeMeanL2 ε f)
        = (latticeLqNorm ε (cubeThickening (ball z (κ * ε) ∩ L) ε) s (cubeMeanL2 ε f) ^ r) ^
            (1 / r) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
      _ ≤ Nt z := ENNReal.rpow_le_rpow (latticeLqNorm_ball_inter_rpow_le hε hs0 hsr L _ z)
          (by positivity)
  have hPB : ∀ z, ‖Φ z‖ₑ ≤ ENNReal.ofReal (K * (ε ^ d)⁻¹) * (c * Nt z * B z) ^ (2 : ℝ) := by
    intro z
    have h1 := enorm_mollifierConv_indicator_sq_le_ball hε hκ hL.measurableSet z
      (fun y => f y * H y)
    rw [← hK] at h1
    exact h1.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ((hcentre z).trans
      (mul_le_mul' (mul_le_mul' le_rfl (hNNt z)) le_rfl)) (by norm_num)))
  by_cases hX : ENNReal.ofReal (A.toReal ^ (1 / p)) * c * N * B0 = ⊤
  · rw [hX]
    simp
  have hC0 : ENNReal.ofReal (A.toReal ^ (1 / p)) ≠ 0 := (ENNReal.ofReal_pos.2 hCpos).ne'
  by_cases h0 : c * N * B0 = 0
  · -- the degenerate case: the bound vanishes at almost every centre
    have hz : ∀ᵐ z ∂(volume : Measure (Vec d)), c * Nt z * B z = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · exact Eventually.of_forall fun z => by rw [h2, zero_mul, zero_mul]
        · have hΨ0 : ∀ z, Ψ z = 0 := by
            intro z
            refine ENNReal.tsum_eq_zero.2 fun n => ?_
            rw [cubeMeanL2_eq_zero_of_latticeLqNorm_eq_zero hε hr0 h2 n,
              ENNReal.zero_rpow_of_pos hr0, mul_zero]
          refine Eventually.of_forall fun z => ?_
          have hNt0 : Nt z = 0 := by
            simp only [hNt, hΨ0 z, mul_zero]
            exact ENNReal.zero_rpow_of_pos (one_div_pos.2 hr0)
          rw [hNt0, mul_zero, zero_mul]
      · by_cases htop : q = ⊤
        · refine Eventually.of_forall fun z => ?_
          have h4 := hBtop htop z
          rw [h1] at h4
          rw [nonpos_iff_eq_zero.1 h4, mul_zero]
        · have hBm := hBmeas htop (by rw [h1]; exact ENNReal.zero_ne_top)
          have h3 := hBfin htop
          rw [h1, ENNReal.zero_rpow_of_pos (hqt htop), mul_zero, nonpos_iff_eq_zero,
            lintegral_eq_zero_iff' (hBm.pow_const _)] at h3
          filter_upwards [h3] with z hz
          have hz' : B z ^ q.toReal = 0 := hz
          rcases ENNReal.rpow_eq_zero_iff.1 hz' with ⟨h5, _⟩ | ⟨_, h5⟩
          · rw [h5, mul_zero]
          · exact absurd h5 (not_lt.2 (hqt htop).le)
    have hΦ0 : Φ =ᵐ[volume] 0 := by
      filter_upwards [hz] with z hz
      have h1 := hPB z
      rw [hz, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, nonpos_iff_eq_zero,
        enorm_eq_zero] at h1
      exact h1
    rw [eLpNorm_congr_ae hΦ0, eLpNorm_zero]
    exact zero_le
  -- the main case
  have hc0 : c * N ≠ 0 := fun h => h0 (by rw [h, zero_mul])
  have hB0ne : B0 ≠ 0 := fun h => h0 (by rw [h, mul_zero])
  have hNne : N ≠ 0 := fun h => hc0 (by rw [h, mul_zero])
  have hcne : c ≠ 0 := fun h => hc0 (by rw [h, zero_mul])
  have hNtop : N ≠ ⊤ := by
    intro h
    apply hX
    rw [h, ENNReal.mul_top (mul_ne_zero hC0 hcne), ENNReal.top_mul hB0ne]
  have hB0top : B0 ≠ ⊤ := by
    intro h
    apply hX
    rw [h, ENNReal.mul_top (mul_ne_zero (mul_ne_zero hC0 hcne) hNne)]
  have hctop : c ≠ ⊤ := by
    intro h
    apply hX
    rw [h, ENNReal.mul_top hC0, ENNReal.top_mul hNne, ENNReal.top_mul hB0ne]
  have hf : AEStronglyMeasurable f (volume.restrict L) :=
    aestronglyMeasurable_of_eLpNorm_cubes_ne_top hε fun z => by
      rw [eLpNorm_cube_two_eq hε]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (cubeMeanL2_ne_top_of_latticeLqNorm_ne_top hε hr0 hNtop z)
  have hΦm : AEStronglyMeasurable Φ volume :=
    aestronglyMeasurable_mollifierConv_of_aestronglyMeasurable
      ((aestronglyMeasurable_indicator_iff hL.measurableSet).2 ((hf.mul (hH hB0top)).pow 2))
  have hNtm : AEMeasurable Nt volume :=
    ((measurable_const.mul (measurable_localLatticeMajorant _ _ _ _ _)).pow_const _).aemeasurable
  have ht0 : 0 < p / 2 := by positivity
  -- the outer mollification integrated over the centres
  have hI1 : ∫⁻ z, ‖Φ z‖ₑ ^ (p / 2) ≤
      (ENNReal.ofReal (K * (ε ^ d)⁻¹) ^ (p / 2) * c ^ p) * ∫⁻ z, Nt z ^ p * B z ^ p := by
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ht0.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hp0.le hctop))]
    refine lintegral_mono fun z => ?_
    calc ‖Φ z‖ₑ ^ (p / 2)
        ≤ (ENNReal.ofReal (K * (ε ^ d)⁻¹) * (c * Nt z * B z) ^ (2 : ℝ)) ^ (p / 2) :=
          ENNReal.rpow_le_rpow (hPB z) ht0.le
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ← ENNReal.rpow_mul,
            show (2 : ℝ) * (p / 2) = p by ring, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          ring
  -- Hölder over the centres
  have hhol := lintegral_rpow_mul_rpow_le_of_holder hp0 hr1 hqp hqt hNtm
    (ENNReal.ofReal (M * ε ^ d)) B0 hBtop (fun h => hBmeas h hB0top) hBfin
  -- the corrector norm (difference of form)
  have hNtr : (∫⁻ z, Nt z ^ r) ^ (p / r) = ENNReal.ofReal (ε ^ d) ^ (p / s) * m ^ (p / s) *
      (ENNReal.ofReal (((2 * κ + 1) * ε) ^ d) ^ (p / r) * S ^ (p / r)) := by
    have h1 : ∀ z, Nt z ^ r = (ENNReal.ofReal (ε ^ d) * m) ^ (r / s) * Ψ z := fun z => by
      simp only [hNt]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    simp only [h1]
    rw [lintegral_const_mul _ (measurable_localLatticeMajorant _ _ _ _ _),
      lintegral_localLatticeMajorant_eq, ← hS, ← ENNReal.ofReal_pow hR0.le d,
      ENNReal.mul_rpow_of_nonneg _ _ hpr, ← ENNReal.rpow_mul,
      show r / s * (p / r) = p / s by field_simp, ENNReal.mul_rpow_of_nonneg _ _ hps,
      ENNReal.mul_rpow_of_nonneg _ _ hpr]
  have hNp : N ^ p = ENNReal.ofReal (ε ^ d) ^ (p / r) * S ^ (p / r) := by
    rw [hN]
    unfold latticeLqNorm
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ENNReal.mul_rpow_of_nonneg _ _ hpr]
  -- the powers of `ε`
  have hu : 0 < ε ^ d := pow_pos hε d
  have hE : ENNReal.ofReal (K * (ε ^ d)⁻¹) ^ (p / 2) * ENNReal.ofReal (M * ε ^ d) ^ (p / q.toReal) *
      ENNReal.ofReal (ε ^ d) ^ (p / s) * ENNReal.ofReal (((2 * κ + 1) * ε) ^ d) ^ (p / r) =
      ENNReal.ofReal (K ^ (p / 2) * M ^ (p / q.toReal) * ((2 * κ + 1) ^ d) ^ (p / r)) *
        ENNReal.ofReal (ε ^ d) ^ (p / r) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq,
      ENNReal.ofReal_rpow_of_nonneg hu.le hps,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hpr,
      ENNReal.ofReal_rpow_of_nonneg hu.le hpr,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : p / s = p / 2 + -(p / q.toReal) := by
      rw [div_eq_mul_one_div p s, hs1, mul_sub, mul_one_div, mul_one_div]
      ring
    have hut : 0 < (ε ^ d) ^ (p / 2) := Real.rpow_pos_of_pos hu _
    have huq : 0 < (ε ^ d) ^ (p / q.toReal) := Real.rpow_pos_of_pos hu _
    rw [mul_pow, Real.mul_rpow hK0.le (inv_nonneg.2 hu.le), Real.mul_rpow hM.le hu.le,
      Real.mul_rpow (pow_nonneg hRc.le d) hu.le, Real.inv_rpow hu.le, e1, Real.rpow_add hu,
      Real.rpow_neg hu.le]
    field_simp
  have hI : ∫⁻ z, ‖Φ z‖ₑ ^ (p / 2) ≤ A * (c * N * B0) ^ p := by
    calc ∫⁻ z, ‖Φ z‖ₑ ^ (p / 2)
        ≤ (ENNReal.ofReal (K * (ε ^ d)⁻¹) ^ (p / 2) * c ^ p) *
            (ENNReal.ofReal (M * ε ^ d) ^ (p / q.toReal) * (∫⁻ z, Nt z ^ r) ^ (p / r) *
              B0 ^ p) := hI1.trans (mul_le_mul' le_rfl hhol)
      _ = (ENNReal.ofReal (K * (ε ^ d)⁻¹) ^ (p / 2) *
            ENNReal.ofReal (M * ε ^ d) ^ (p / q.toReal) * ENNReal.ofReal (ε ^ d) ^ (p / s) *
            ENNReal.ofReal (((2 * κ + 1) * ε) ^ d) ^ (p / r)) *
            (c ^ p * m ^ (p / s) * S ^ (p / r) * B0 ^ p) := by
          rw [hNtr]
          ring
      _ = A * (c * N * B0) ^ p := by
          rw [hE, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            hNp, hA_def]
          ring
  -- conclusion
  have hpt : ENNReal.ofReal (p / 2) ≠ 0 := (ENNReal.ofReal_pos.2 ht0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpt ENNReal.ofReal_ne_top hΦm,
    ENNReal.toReal_ofReal ht0.le]
  calc (∫⁻ x, ‖Φ x‖ₑ ^ (p / 2)) ^ (1 / (p / 2)) ≤ (A * (c * N * B0) ^ p) ^ (1 / (p / 2)) :=
        ENNReal.rpow_le_rpow hI (one_div_pos.2 ht0).le
    _ = (A ^ (1 / p) * (c * N * B0)) ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 ht0).le, ← ENNReal.rpow_mul,
          ENNReal.mul_rpow_of_nonneg (A ^ (1 / p)) _ (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.rpow_mul]
        congr 2 <;> field_simp
    _ = (ENNReal.ofReal (A.toReal ^ (1 / p)) * c * N * B0) ^ 2 := by
        rw [hCA, ENNReal.rpow_two]
        ring

/-! ## Lemma 6.9 in `L^{p/2}` form -/

/-- The seminorm on the `3ε`-thickening of `B_{κε}(z) ∩ L` is at most the seminorm on
`(z + (2κ+3)ε □₀) ∩ (L + 3ε □₀)`. -/
theorem sobolevSeminorm_cubeThickening_ball_inter_le {ε κ : ℝ} (z : Vec d) (L : Set (Vec d))
    (α : ℝ) (q : ℝ≥0∞) (g : Vec d → ℝ) (Dg : Vec d → Vec d) :
    sobolevSeminorm α q (cubeThickening (ball z (κ * ε) ∩ L) (3 * ε)) g Dg ≤
      sobolevSeminorm α q (cube z ((2 * κ + 3) * ε) ∩ cubeThickening L (3 * ε)) g Dg :=
  sobolevSeminorm_mono (cubeThickening_ball_inter_subset z L) g Dg

/-- The majorants of the local seminorms of `g` on the `3ε`-thickenings of `B_{κε}(z) ∩ L`, in the
form of the hypotheses of `exists_eLpNorm_mollifierConv_indicator_sq_le_of_centres`, with
`M = (2κ+3)^d`. If `g` is not measurable on `L + 3ε □₀` (`α < 1`) the bound is `∞`. -/
theorem exists_sobolevSeminorm_ball_inter_majorant {ε κ : ℝ} (hε : 0 < ε) (hκ : 1 ≤ κ)
    (L : Set (Vec d)) {q : ℝ≥0∞} (hq0 : q ≠ 0) {α : ℝ} (hα0 : 0 ≤ α) (g : Vec d → ℝ)
    (Dg : Vec d → Vec d)
    (hg : sobolevSeminorm α q (cubeThickening L (3 * ε)) g Dg ≠ ⊤ →
      AEStronglyMeasurable g (volume.restrict (cubeThickening L (3 * ε))))
    (hDg : 1 ≤ α → AEStronglyMeasurable (fun x => euclideanNorm (Dg x))
      (volume.restrict (cubeThickening L (3 * ε)))) :
    ∃ B : Vec d → ℝ≥0∞,
      (∀ z, sobolevSeminorm α q (cubeThickening (ball z (κ * ε) ∩ L) (3 * ε)) g Dg ≤ B z) ∧
      (q = ⊤ → ∀ z, B z ≤ sobolevSeminorm α q (cubeThickening L (3 * ε)) g Dg) ∧
      (q ≠ ⊤ → sobolevSeminorm α q (cubeThickening L (3 * ε)) g Dg ≠ ⊤ →
        AEMeasurable B volume) ∧
      (q ≠ ⊤ → ∫⁻ z, B z ^ q.toReal ≤ ENNReal.ofReal ((2 * κ + 3) ^ d * ε ^ d) *
        sobolevSeminorm α q (cubeThickening L (3 * ε)) g Dg ^ q.toReal) := by
  set V := cubeThickening L (3 * ε) with hV
  have hVm : MeasurableSet V := (isOpen_cubeThickening L _).measurableSet
  have hR : ENNReal.ofReal ((2 * κ + 3) ^ d * ε ^ d) = ENNReal.ofReal ((2 * κ + 3) * ε) ^ d := by
    rw [← mul_pow, ENNReal.ofReal_pow (by nlinarith)]
  by_cases htop : sobolevSeminorm α q V g Dg = ⊤
  · refine ⟨fun z => sobolevSeminorm α q (cubeThickening (ball z (κ * ε) ∩ L) (3 * ε)) g Dg,
      fun z => le_rfl, fun _ z => ?_, fun _ h => absurd htop h, fun hq => ?_⟩
    · rw [htop]
      exact le_top
    · rw [htop, ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hq0 hq),
        ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
  obtain ⟨B, hB, hBt, hBf⟩ := exists_sobolevSeminorm_cube_majorant ((2 * κ + 3) * ε) hVm hq0 hα0
    g Dg (hg htop) hDg
  refine ⟨B, fun z => (sobolevSeminorm_cubeThickening_ball_inter_le z L α q g Dg).trans (hB z),
    hBt, fun hq _ => (hBf hq).1, fun hq => ?_⟩
  rw [(hBf hq).2, hR]

/-- **The bound (6.33) of Lemma 6.9 after a second mollification, in `L^{p/2}`.** For `d ≥ 1`,
`p ∈ (2, ∞)`, `q ∈ (p, ∞]` and `κ ≥ 1` there is `C(p, q, κ, d)` such that for every bounded open
`L`, `ε > 0` and functions `f`, `g`,
`‖ζ_ε ∗ (1_L |f ζ_ε ∗ g|²)‖_{L^{p/2}(ℝ^d)} ≤ (C N_r(f; L) ‖g‖_{L^q(L + 3ε □₀)})²`,
`r = qp/(q-p)`, `N_r(f; L) = (ε^d ∑_{z ∈ εℤ^d ∩ (L + ε □₀)} ‖f‖_{L̲²(z + 2ε □₀)}^r)^{1/r}`.
The proof applies Lemma 6.9 on `B_{κε}(z) ∩ L` at every centre `z`. -/
theorem exists_eLpNorm_mollifierConv_indicator_sq_mul_mollifierConv_le (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {q : ℝ≥0∞} (hq : ENNReal.ofReal p < q) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Set (Vec d)), IsOpen L → Bornology.IsBounded L → ∀ ε : ℝ, 0 < ε →
      ∀ f g : Vec d → ℝ,
      eLpNorm (mollifierConv ε (L.indicator fun x => (f x * mollifierConv ε g x) ^ 2))
          (ENNReal.ofReal (p / 2)) volume ≤
        (ENNReal.ofReal C *
          latticeLqNorm ε (cubeThickening L ε) (1 / p - 1 / q.toReal)⁻¹ (cubeMeanL2 ε f) *
          eLpNorm g q (volume.restrict (cubeThickening L (3 * ε)))) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hq2 : 2 < q := by
    have h2 : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
    exact h2.trans hq
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq2.le
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  obtain ⟨C1, hC1, h69⟩ := lemma_6_9 d q 0 hd hq2 le_rfl zero_le_one
  obtain ⟨C0, hC0, hcore⟩ := exists_eLpNorm_mollifierConv_indicator_sq_le_of_centres (d := d) hp hq
    hκ (M := (2 * κ + 3) ^ d) (by positivity)
  refine ⟨C0 * C1, by positivity, fun L hL hLb ε hε f g => ?_⟩
  have hs : ∀ U : Set (Vec d), sobolevSeminorm 0 q U g (fun _ => 0) =
      eLpNorm g q (volume.restrict U) := fun U => sobolevSeminorm_of_eq_zero rfl q U g _
  obtain ⟨B, hB, hBt, hBm, hBf⟩ := exists_sobolevSeminorm_ball_inter_majorant hε hκ L hq0 le_rfl g
    (fun _ => 0) (fun h => by
      by_contra hg
      apply h
      rw [hs]
      unfold eLpNorm
      simp [hg])
    (fun h => absurd h (by norm_num))
  simp only [hs] at hB hBt hBm hBf
  have h := hcore L hL ε hε f (mollifierConv ε g) (ENNReal.ofReal C1) B
    (eLpNorm g q (volume.restrict (cubeThickening L (3 * ε))))
    (fun hB0 => aestronglyMeasurable_mollifierConv hL hLb hε hq1 (lt_top_iff_ne_top.2 hB0))
    (fun z => ((h69 _ ((isOpen_ball_l2s z (κ * ε)).inter hL)
      ((isBounded_ball_l2s z (κ * ε)).subset Set.inter_subset_left) ε hε f g (fun _ => 0)).1).trans
      (mul_le_mul' le_rfl (hB z)))
    hBt hBm hBf
  rw [ENNReal.ofReal_mul hC0.le]
  exact h

/-- **The bound (6.34) of Lemma 6.9 after a second mollification, in `L^{p/2}`.** For `d ≥ 1`,
`p ∈ (2, ∞)`, `q ∈ (p, ∞]`, `α ∈ [0, 1]` and `κ ≥ 1` there is `C(α, p, q, κ, d)` such that for every
bounded open `L`, `ε > 0`, functions `f` and `g ∈ L^q(L + 3ε □₀)` (with weak gradient `Dg` there if
`α = 1`),
`‖ζ_ε ∗ (1_L |f ∇(ζ_ε ∗ g)|²)‖_{L^{p/2}(ℝ^d)} ≤ (C ε^{α-1} N_r(f; L) [g]_{W^{α,q}(L + 3ε □₀)})²`,
`r = qp/(q-p)`, with the lattice norm `N_r` of
`exists_eLpNorm_mollifierConv_indicator_sq_mul_mollifierConv_le`. This is the estimate of the
proof of Proposition 7.17 for `ε² ζ_ε ∗ (|S^ε|² + |φ^ε|²)|∇(ζ_ε ∗ ∇u)|²`, from Lemma 6.9 on
`B_{κε}(z) ∩ L` at every centre `z`. -/
theorem exists_eLpNorm_mollifierConv_indicator_sq_mul_gradient_le (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {q : ℝ≥0∞} (hq : ENNReal.ofReal p < q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Set (Vec d)), IsOpen L → Bornology.IsBounded L → ∀ ε : ℝ, 0 < ε →
      ∀ (f g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g q (volume.restrict (cubeThickening L (3 * ε))) →
      (α = 1 → HasWeakGradient (cubeThickening L (3 * ε)) g Dg) →
      eLpNorm (mollifierConv ε (L.indicator fun x =>
          (f x * euclideanNorm (gradient (mollifierConv ε g) x)) ^ 2))
          (ENNReal.ofReal (p / 2)) volume ≤
        (ENNReal.ofReal (C * ε ^ (α - 1)) *
          latticeLqNorm ε (cubeThickening L ε) (1 / p - 1 / q.toReal)⁻¹ (cubeMeanL2 ε f) *
          sobolevSeminorm α q (cubeThickening L (3 * ε)) g Dg) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hq2 : 2 < q := by
    have h2 : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
    exact h2.trans hq
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq2.le
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  obtain ⟨C1, hC1, h69⟩ := lemma_6_9 d q α hd hq2 hα0 hα1
  obtain ⟨C0, hC0, hcore⟩ := exists_eLpNorm_mollifierConv_indicator_sq_le_of_centres (d := d) hp hq
    hκ (M := (2 * κ + 3) ^ d) (by positivity)
  refine ⟨C0 * C1, by positivity, fun L hL hLb ε hε f g Dg hg hDg => ?_⟩
  have hsub : ∀ z : Vec d, cubeThickening (ball z (κ * ε) ∩ L) (3 * ε) ⊆
      cubeThickening L (3 * ε) := fun z => cubeThickening_mono_set Set.inter_subset_right
  obtain ⟨B, hB, hBt, hBm, hBf⟩ := exists_sobolevSeminorm_ball_inter_majorant hε hκ L hq0 hα0 g Dg
    (fun _ => hg.aestronglyMeasurable)
    (fun h1 => aestronglyMeasurable_euclideanNorm_of_hasWeakGradient (hDg (le_antisymm hα1 h1)))
  have h := hcore L hL ε hε f (fun x => euclideanNorm (gradient (mollifierConv ε g) x))
    (ENNReal.ofReal (C1 * ε ^ (α - 1))) B
    (sobolevSeminorm α q (cubeThickening L (3 * ε)) g Dg)
    (fun _ => aestronglyMeasurable_euclideanNorm_gradient_mollifierConv hL hLb hε hq1 hg)
    (fun z => ((h69 _ ((isOpen_ball_l2s z (κ * ε)).inter hL)
      ((isBounded_ball_l2s z (κ * ε)).subset Set.inter_subset_left) ε hε f g Dg).2
      (hg.mono_measure (Measure.restrict_mono (hsub z) le_rfl))
      (fun h1 => (hDg h1).mono (hsub z))).trans (mul_le_mul' le_rfl (hB z)))
    hBt hBm hBf
  rw [mul_assoc C0 C1, ENNReal.ofReal_mul hC0.le]
  exact h

end QSH
