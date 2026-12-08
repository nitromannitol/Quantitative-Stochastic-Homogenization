import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69

/-!
# Section 7.3: Lemma 6.9 in `L^{p/2}` form, after a second mollification

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.3, the step of the proofs of Proposition 7.17 and Lemma 7.18 that applies
Lemma 6.9 "with `U = B_ε(z)`" and then Hölder's inequality with the exponents `q` and `qp/(q-p)`.

For `p ∈ (2, ∞)`, `q ∈ (p, ∞]`, `α ∈ [0, 1]`, a bounded open set `L`, `ε > 0` and functions `f`,
`g`, with `r = (1/p - 1/q)⁻¹ = qp/(q-p)`:

* `‖ζ_ε ∗ (1_L |f ζ_ε ∗ g|²)‖_{L^{p/2}(ℝ^d)} ≤ (C N_r(f) ‖g‖_{L^q(L + 3ε □₀)})²`
  (`exists_eLpNorm_mollifierConv_indicator_sq_mul_mollifierConv_le`);
* `‖ζ_ε ∗ (1_L |f ∇(ζ_ε ∗ g)|²)‖_{L^{p/2}(ℝ^d)} ≤ (C ε^{α-1} N_r(f) [g]_{W^{α,q}(L + 3ε □₀)})²`
  (`exists_eLpNorm_mollifierConv_indicator_sq_mul_gradient_le`),

where `N_r(f) = (ε^d ∑_{z ∈ εℤ^d ∩ (L + ε □₀)} ‖f‖_{L̲²(z + 2ε □₀)}^r)^{1/r}` is the lattice norm of
(6.23) and (6.46) (`latticeLqNorm`). With `r = 2p'/(p'-2)` for the exponent `p'` of
`lpTwoScaleExponent` (`dualExponent_lpTwoScaleExponent`), `N_r` is the corrector norm of
`twoScaleXOn` and of the layer norms of Section 6.3 at the exponent `p'`.

The route is the print's. On a piece `x ∈ w + (ε/2) □₀` of the lattice of mesh `ε/2`, the outer
mollification is at most `C ε^{-d} ‖f H‖²_{L²(Q ∩ L)}` with `Q = w + 5(ε/2) □₀ ⊇ B_ε(x)`
(`enorm_mollifierConv_indicator_sq_le`), and Lemma 6.9 (`lemma_6_9`, exponent `q`) on the open set
`Q ∩ L` bounds this by `C ε^{-d} (N_{2q/(q-2)}(f; Q ∩ L) B_Q)²`. The `L^{p/2}` norm is then a sum
over the pieces, bounded by Hölder's inequality for sums with the exponents `r/p` and `q/p`
(`tsum_rpow_mul_rpow_le_of_holder`); the local lattice norms are summed with the bounded overlap of
the cubes (`latticeLqNorm_rpow_le_mul_tsum`, `tsum_tsum_lattice_subtype_le`), and so are the local
norms of `g` (`tsum_eLpNorm_restrict_rpow_le`, `tsum_sobolevSeminorm_rpow_le`). The powers of `ε`
cancel. The abstract form of this step is
`exists_eLpNorm_mollifierConv_indicator_sq_le_of_pieces`.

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

/-! ## The bound on one piece -/

/-- **The outer mollification on one piece**: for `x ∈ w + (ε/2) □₀`,
`ζ_ε ∗ (1_L F²)(x) ≤ ‖ζ‖⁻¹ ε^{-d} ‖F‖²_{L²((w + 5(ε/2) □₀) ∩ L)}`. -/
theorem enorm_mollifierConv_indicator_sq_le {ε : ℝ} (hε : 0 < ε) {L : Set (Vec d)}
    (hL : MeasurableSet L) {w x : Vec d} (hx : x ∈ cube w (ε / 2)) (F : Vec d → ℝ) :
    ‖mollifierConv ε (L.indicator fun y => F y ^ 2) x‖ₑ ≤
      ENNReal.ofReal ((∫ y : Vec d, standardMollifierProfile y)⁻¹ * (ε ^ d)⁻¹) *
        eLpNorm F 2 (volume.restrict (cube w (5 * (ε / 2)) ∩ L)) ^ (2 : ℝ) := by
  refine (enorm_mollifierConv_le hε (measurableSet_cube_eq w (5 * (ε / 2)))
    (fun y hy => mem_cube_five_of_mem_ball hx hy) _).trans (mul_le_mul' le_rfl ?_)
  calc ∫⁻ y in cube w (5 * (ε / 2)), ‖L.indicator (fun y => F y ^ 2) y‖ₑ
      = ∫⁻ y in cube w (5 * (ε / 2)), L.indicator (fun y => ‖F y‖ₑ ^ (2 : ℝ)) y := by
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ L
        · simp only [Set.indicator_of_mem hy, enorm_pow, ENNReal.rpow_two]
        · simp only [Set.indicator_of_notMem hy, enorm_zero]
    _ = ∫⁻ y in cube w (5 * (ε / 2)) ∩ L, ‖F y‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_indicator hL, Measure.restrict_restrict hL, Set.inter_comm]
    _ ≤ _ := lintegral_enorm_rpow_two_le _ F

/-- The thickening of a piece cube: `((w + 5(ε/2) □₀) ∩ L) + 3ε □₀ ⊆ (w + 11(ε/2) □₀) ∩ (L + 3ε □₀)`. -/
theorem cubeThickening_cube_inter_subset {ε : ℝ} (w : Vec d) (L : Set (Vec d)) :
    cubeThickening (cube w (5 * (ε / 2)) ∩ L) (3 * ε) ⊆
      cube w (11 * (ε / 2)) ∩ cubeThickening L (3 * ε) := by
  rintro y ⟨v, ⟨hvw, hvL⟩, hyv⟩
  have hy : y ∈ cube w (11 * (ε / 2)) := by
    intro i
    have h1 : |v i - w i| < 5 * (ε / 2) / 2 := hvw i
    have h2 : |y i - v i| < 3 * ε / 2 := hyv i
    have h3 := abs_sub_le (y i) (v i) (w i)
    show |y i - w i| < 11 * (ε / 2) / 2
    linarith
  exact ⟨hy, v, hvL, hyv⟩

/-- A lattice point `z ∈ εℤ^d ∩ (((w + 5(ε/2) □₀) ∩ L) + ε □₀)` is close to `w`:
`w ∈ z + 4ε □₀` and `z ∈ w + 7(ε/2) □₀`. -/
theorem mem_cube_of_mem_cubeThickening_cube_inter {ε : ℝ} (hε : 0 < ε) {w : Vec d}
    {L : Set (Vec d)} {z : LatticeIndex d}
    (hz : ε • latticeShift z ∈ cubeThickening (cube w (5 * (ε / 2)) ∩ L) ε) :
    w ∈ cube (ε • latticeShift z) (4 * ε) ∧ ε • latticeShift z ∈ cube w (7 * (ε / 2)) := by
  obtain ⟨v, ⟨hvw, -⟩, hzv⟩ := hz
  constructor
  · intro i
    have h1 : |v i - w i| < 5 * (ε / 2) / 2 := hvw i
    have h2 : |(ε • latticeShift z) i - v i| < ε / 2 := hzv i
    have h3 := abs_sub_le (w i) (v i) ((ε • latticeShift z) i)
    have h4 := abs_sub_comm (w i) (v i)
    have h5 := abs_sub_comm (v i) ((ε • latticeShift z) i)
    show |w i - (ε • latticeShift z) i| < 4 * ε / 2
    linarith
  · intro i
    have h1 : |v i - w i| < 5 * (ε / 2) / 2 := hvw i
    have h2 : |(ε • latticeShift z) i - v i| < ε / 2 := hzv i
    have h3 := abs_sub_le ((ε • latticeShift z) i) (v i) (w i)
    show |(ε • latticeShift z) i - w i| < 7 * (ε / 2) / 2
    linarith

/-! ## Sums over the pieces -/

/-- **A local lattice norm against the larger exponent**: if all the lattice points of `U` lie in
one cube `w + 4ε □₀`-neighbourhood (at most `4^d` of them), then for `0 < s ≤ r`,
`N_s(A; U)^r ≤ (ε^d 4^d)^{r/s} ∑_{z ∈ εℤ^d ∩ U} A(z)^r`. -/
theorem latticeLqNorm_rpow_le_mul_tsum {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (A : Vec d → ℝ≥0∞) (w : Vec d)
    (hU : ∀ z : LatticeIndex d, ε • latticeShift z ∈ U → w ∈ cube (ε • latticeShift z) (4 * ε)) :
    latticeLqNorm ε U s A ^ r ≤ (ENNReal.ofReal (ε ^ d) * ((4 ^ d : ℕ) : ℝ≥0∞)) ^ (r / s) *
      ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ U}, A (ε • latticeShift z.1) ^ r := by
  have hr : 0 < r := hs.trans_le hsr
  set T := ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ U}, A (ε • latticeShift z.1) ^ r
    with hT
  have h1 : ∀ z : {n : LatticeIndex d // ε • latticeShift n ∈ U},
      A (ε • latticeShift z.1) ^ s ≤
        T ^ (s / r) * (cube (ε • latticeShift z.1) (4 * ε)).indicator (fun _ => (1 : ℝ≥0∞)) w := by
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
      T ^ (s / r) * ((4 ^ d : ℕ) : ℝ≥0∞) := by
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left]
    have h4 := tsum_indicator_cube_le hε 4 {n : LatticeIndex d | ε • latticeShift n ∈ U} w
    have h5 : ⌈(4 : ℝ)⌉₊ = 4 := by norm_num
    rw [h5] at h4
    exact mul_le_mul' le_rfl h4
  unfold latticeLqNorm
  rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  calc (ENNReal.ofReal (ε ^ d) * ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ U},
        A (ε • latticeShift z.1) ^ s) ^ (r / s)
      ≤ (ENNReal.ofReal (ε ^ d) * (T ^ (s / r) * ((4 ^ d : ℕ) : ℝ≥0∞))) ^ (r / s) :=
        ENNReal.rpow_le_rpow (mul_le_mul' le_rfl h2) (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show s / r * (r / s) = 1 by field_simp, ENNReal.rpow_one]
        ring

/-- **Bounded overlap of the local lattice sums**: if every lattice point `z` of the `n`-th local
set (`P n z`) is a lattice point of `L` (`Q z`) and lies in `n (ε/2) + 7(ε/2) □₀`, then
`∑_n ∑_{z : P n z} G(z) ≤ 7^d ∑_{z : Q z} G(z)`. -/
theorem tsum_tsum_lattice_subtype_le {ε : ℝ} (hε : 0 < ε)
    (P : LatticeIndex d → LatticeIndex d → Prop) (Q : LatticeIndex d → Prop)
    (hPQ : ∀ n z, P n z → Q z)
    (hP : ∀ n z, P n z → ε • latticeShift z ∈ cube ((ε / 2) • latticeShift n) (7 * (ε / 2)))
    (G : LatticeIndex d → ℝ≥0∞) :
    ∑' n : LatticeIndex d, ∑' z : {z // P n z}, G z.1 ≤
      ((7 ^ d : ℕ) : ℝ≥0∞) * ∑' z : {z // Q z}, G z.1 := by
  have h1 : ∀ n, ∑' z : {z // P n z}, G z.1 ≤ ∑' z,
      (cube ((ε / 2) • latticeShift n) (7 * (ε / 2))).indicator (fun _ => (1 : ℝ≥0∞))
        (ε • latticeShift z) * {z | Q z}.indicator G z := by
    intro n
    rw [show (∑' z : {z // P n z}, G z.1) = ∑' z, {z | P n z}.indicator G z from
      tsum_subtype {z | P n z} G]
    refine ENNReal.tsum_le_tsum fun z => ?_
    by_cases hz : P n z
    · rw [Set.indicator_of_mem (show z ∈ {z | P n z} from hz),
        Set.indicator_of_mem (show z ∈ {z | Q z} from hPQ n z hz),
        Set.indicator_of_mem (hP n z hz), one_mul]
    · rw [Set.indicator_of_notMem (show z ∉ {z | P n z} from hz)]
      exact zero_le
  have h2 : ∀ z : LatticeIndex d, ∑' n : LatticeIndex d,
      (cube ((ε / 2) • latticeShift n) (7 * (ε / 2))).indicator (fun _ => (1 : ℝ≥0∞))
        (ε • latticeShift z) ≤ ((7 ^ d : ℕ) : ℝ≥0∞) := by
    intro z
    have h := tsum_indicator_cube_le (half_pos hε) 7 (Set.univ : Set (LatticeIndex d))
      (ε • latticeShift z)
    have h7 : ⌈(7 : ℝ)⌉₊ = 7 := by norm_num
    rw [h7] at h
    rw [← tsum_univ]
    exact h
  calc ∑' n : LatticeIndex d, ∑' z : {z // P n z}, G z.1
      ≤ ∑' n : LatticeIndex d, ∑' z,
          (cube ((ε / 2) • latticeShift n) (7 * (ε / 2))).indicator (fun _ => (1 : ℝ≥0∞))
            (ε • latticeShift z) * {z | Q z}.indicator G z := ENNReal.tsum_le_tsum h1
    _ = ∑' z, (∑' n : LatticeIndex d,
          (cube ((ε / 2) • latticeShift n) (7 * (ε / 2))).indicator (fun _ => (1 : ℝ≥0∞))
            (ε • latticeShift z)) * {z | Q z}.indicator G z := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun z => ENNReal.tsum_mul_right
    _ ≤ ∑' z, ((7 ^ d : ℕ) : ℝ≥0∞) * {z | Q z}.indicator G z :=
        ENNReal.tsum_le_tsum fun z => mul_le_mul' (h2 z) le_rfl
    _ = _ := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (tsum_subtype {z | Q z} G).symm

/-- **Hölder's inequality for the sum over the pieces**, with the exponents `r/p` and `q/p`,
`1/r = 1/p - 1/q`: `∑ a_i^p b_i^p ≤ M^{p/q} (∑ a_i^r)^{p/r} B^p` if `∑ b_i^q ≤ M B^q`
(`q < ∞`), and `∑ a_i^p b_i^p ≤ (∑ a_i^p) B^p` if `b_i ≤ B` (`q = ∞`, then `r = p`). -/
theorem tsum_rpow_mul_rpow_le_of_holder {ι : Type*} (a b : ι → ℝ≥0∞) {p r : ℝ} {q : ℝ≥0∞}
    (hp : 0 < p) (hr : 1 / r = 1 / p - 1 / q.toReal) (hqp : 1 / q.toReal < 1 / p)
    (hqt : q ≠ ⊤ → 0 < q.toReal) (M B0 : ℝ≥0∞) (hBtop : q = ⊤ → ∀ i, b i ≤ B0)
    (hBfin : q ≠ ⊤ → ∑' i, b i ^ q.toReal ≤ M * B0 ^ q.toReal) :
    ∑' i, a i ^ p * b i ^ p ≤ M ^ (p / q.toReal) * (∑' i, a i ^ r) ^ (p / r) * B0 ^ p := by
  have hpne : p ≠ 0 := hp.ne'
  have hr0 : 0 < r := one_div_pos.1 (by rw [hr]; linarith)
  by_cases htop : q = ⊤
  · have hq0 : q.toReal = 0 := by rw [htop, ENNReal.toReal_top]
    have hrp : r = p := by
      rw [hq0, div_zero, sub_zero] at hr
      have h := congrArg (fun x : ℝ => x⁻¹) hr
      simpa using h
    rw [hq0, div_zero, ENNReal.rpow_zero, one_mul, hrp, div_self hpne, ENNReal.rpow_one,
      ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i =>
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hBtop htop i) hp.le)
  · have hq' := hqt htop
    have hqne : q.toReal ≠ 0 := hq'.ne'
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
    have h1 := tsum_mul_le_rpow_mul_rpow (fun i => a i ^ p) (fun i => b i ^ p) hhol
    have e1 : ∀ i, (a i ^ p) ^ (r / p) = a i ^ r := fun i => by
      rw [← ENNReal.rpow_mul, show p * (r / p) = r by field_simp]
    have e2 : ∀ i, (b i ^ p) ^ (q.toReal / p) = b i ^ q.toReal := fun i => by
      rw [← ENNReal.rpow_mul, show p * (q.toReal / p) = q.toReal by field_simp]
    simp only [e1, e2, one_div_div] at h1
    refine h1.trans ?_
    calc (∑' i, a i ^ r) ^ (p / r) * (∑' i, b i ^ q.toReal) ^ (p / q.toReal)
        ≤ (∑' i, a i ^ r) ^ (p / r) * (M * B0 ^ q.toReal) ^ (p / q.toReal) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hBfin htop) (by positivity))
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show q.toReal * (p / q.toReal) = p by field_simp]
          ring

/-! ## The estimate over the pieces -/

/-- **The `L^{p/2}` norm of the mollified square, from bounds on the pieces.** For `p ∈ (2, ∞)`,
`q ∈ (p, ∞]` and `M > 0` there is `C` such that the following holds for an open `L`, `ε > 0`,
functions `f`, `H` and numbers `c`, `B_n`, `B₀`: if on every piece cube
`Q_n = n (ε/2) + 5(ε/2) □₀` Lemma 6.9 holds in the form
`‖f H‖_{L²(Q_n ∩ L)} ≤ c N_{2q/(q-2)}(f; Q_n ∩ L) B_n` and `∑ B_n^q ≤ M B₀^q` (`sup B_n ≤ B₀` if
`q = ∞`), then `‖ζ_ε ∗ (1_L |f H|²)‖_{L^{p/2}(ℝ^d)} ≤ (C c N_r(f; L) B₀)²` with `r = qp/(q-p)`.
`H` is measurable on `L` when `B₀ < ∞`. -/
theorem exists_eLpNorm_mollifierConv_indicator_sq_le_of_pieces {p : ℝ} (hp : 2 < p)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p < q) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Set (Vec d)), IsOpen L → ∀ ε : ℝ, 0 < ε →
      ∀ (f H : Vec d → ℝ) (c : ℝ≥0∞) (B : LatticeIndex d → ℝ≥0∞) (B0 : ℝ≥0∞),
      (B0 ≠ ⊤ → AEStronglyMeasurable H (volume.restrict L)) →
      (∀ n : LatticeIndex d, eLpNorm (fun x => f x * H x) 2
          (volume.restrict (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L)) ≤
        c * latticeLqNorm ε (cubeThickening (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) ε)
          (dualExponent q) (cubeMeanL2 ε f) * B n) →
      (q = ⊤ → ∀ n, B n ≤ B0) →
      (q ≠ ⊤ → ∑' n, B n ^ q.toReal ≤ ENNReal.ofReal M * B0 ^ q.toReal) →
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
  -- the constant
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (∫ y : Vec d, standardMollifierProfile y)⁻¹ := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ inv_pos.2 integral_standardMollifierProfile_pos
  have h4 : (0 : ℝ≥0∞) < ((4 ^ d : ℕ) : ℝ≥0∞) := by exact_mod_cast pow_pos (by norm_num) d
  have h7 : (0 : ℝ≥0∞) < ((7 ^ d : ℕ) : ℝ≥0∞) := by exact_mod_cast pow_pos (by norm_num) d
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ≥0∞, A = ENNReal.ofReal (K ^ (p / 2) / 2 ^ d) *
      ((4 ^ d : ℕ) : ℝ≥0∞) ^ (p / s) * ((7 ^ d : ℕ) : ℝ≥0∞) ^ (p / r) *
      ENNReal.ofReal M ^ (p / q.toReal) := ⟨_, rfl⟩
  have hA0 : A ≠ 0 := by
    rw [hA_def]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (ENNReal.rpow_pos h4 (ENNReal.natCast_ne_top _)).ne')
      (ENNReal.rpow_pos h7 (ENNReal.natCast_ne_top _)).ne')
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hM) ENNReal.ofReal_ne_top).ne'
  have hAt : A ≠ ⊤ := by
    rw [hA_def]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hps (ENNReal.natCast_ne_top _)))
      (ENNReal.rpow_ne_top_of_nonneg hpr (ENNReal.natCast_ne_top _)))
      (ENNReal.rpow_ne_top_of_nonneg hpq ENNReal.ofReal_ne_top)
  have hCpos : 0 < A.toReal ^ (1 / p) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hA0 hAt) _
  refine ⟨A.toReal ^ (1 / p), hCpos, ?_⟩
  have hCA : ENNReal.ofReal (A.toReal ^ (1 / p)) = A ^ (1 / p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hAt]
  intro L hL ε hε f H c B B0 hH hpiece hBtop hBfin
  set Nn : LatticeIndex d → ℝ≥0∞ := fun n =>
    latticeLqNorm ε (cubeThickening (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) ε) s
      (cubeMeanL2 ε f) with hNn
  set N := latticeLqNorm ε (cubeThickening L ε) r (cubeMeanL2 ε f) with hN
  set Φ := mollifierConv ε (L.indicator fun x => (f x * H x) ^ 2) with hΦ
  have hpiece' : ∀ n, eLpNorm (fun x => f x * H x) 2
      (volume.restrict (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L)) ≤ c * Nn n * B n :=
    hpiece
  -- the pointwise bound on the pieces
  have hPB : ∀ n : LatticeIndex d, ∀ x ∈ cube ((ε / 2) • latticeShift n) (ε / 2),
      ‖Φ x‖ₑ ≤ ENNReal.ofReal (K * (ε ^ d)⁻¹) * (c * Nn n * B n) ^ (2 : ℝ) := by
    intro n x hx
    have h1 := enorm_mollifierConv_indicator_sq_le hε hL.measurableSet hx (fun y => f y * H y)
    rw [← hK] at h1
    exact h1.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hpiece' n) (by norm_num)))
  by_cases hX : ENNReal.ofReal (A.toReal ^ (1 / p)) * c * N * B0 = ⊤
  · rw [hX]
    simp
  have hC0 : ENNReal.ofReal (A.toReal ^ (1 / p)) ≠ 0 := (ENNReal.ofReal_pos.2 hCpos).ne'
  by_cases h0 : c * N * B0 = 0
  · -- the degenerate case: the bound vanishes on every piece
    have hz : ∀ n, c * Nn n * B n = 0 := by
      intro n
      rcases mul_eq_zero.1 h0 with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · rw [h2, zero_mul, zero_mul]
        · have hNn0 : Nn n = 0 := by
            show latticeLqNorm ε (cubeThickening (cube ((ε / 2) • latticeShift n)
              (5 * (ε / 2)) ∩ L) ε) s (cubeMeanL2 ε f) = 0
            unfold latticeLqNorm
            have hsum : ∑' z : {z : LatticeIndex d // ε • latticeShift z ∈ cubeThickening
                (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) ε},
                cubeMeanL2 ε f (ε • latticeShift z.1) ^ s = 0 := by
              refine ENNReal.tsum_eq_zero.2 fun z => ?_
              have hz : ε • latticeShift z.1 ∈ cubeThickening L ε :=
                cubeThickening_mono_set Set.inter_subset_right z.2
              rw [cubeMeanL2_eq_zero_of_latticeLqNorm_eq_zero hε hr0 h2 ⟨z.1, hz⟩]
              exact ENNReal.zero_rpow_of_pos hs0
            rw [hsum, mul_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 hs0)]
          rw [hNn0, mul_zero, zero_mul]
      · have hBn : B n = 0 := by
          by_cases htop : q = ⊤
          · exact nonpos_iff_eq_zero.1 (h1 ▸ hBtop htop n)
          · have h3 := hBfin htop
            rw [h1, ENNReal.zero_rpow_of_pos (hqt htop), mul_zero, nonpos_iff_eq_zero,
              ENNReal.tsum_eq_zero] at h3
            rcases ENNReal.rpow_eq_zero_iff.1 (h3 n) with ⟨h5, _⟩ | ⟨_, h5⟩
            · exact h5
            · exact absurd h5 (not_lt.2 (hqt htop).le)
        rw [hBn, mul_zero]
    have hΦ0 : Φ =ᵐ[volume] 0 := by
      have h0' : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ latticeCubeBoundary d (ε / 2) :=
        measure_eq_zero_iff_ae_notMem.1 (volume_latticeCubeBoundary d (ε / 2))
      filter_upwards [h0'] with x hx
      obtain ⟨n, hn⟩ := exists_lattice_cube_of_notMem (half_pos hε) hx
      have h1 := hPB n x hn
      rw [hz n, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, nonpos_iff_eq_zero,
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
  have hf : AEStronglyMeasurable f (volume.restrict L) :=
    aestronglyMeasurable_of_eLpNorm_cubes_ne_top hε fun z => by
      rw [eLpNorm_cube_two_eq hε]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (cubeMeanL2_ne_top_of_latticeLqNorm_ne_top hε hr0 hNtop z)
  have hΦm : AEStronglyMeasurable Φ volume :=
    aestronglyMeasurable_mollifierConv_of_aestronglyMeasurable
      ((aestronglyMeasurable_indicator_iff hL.measurableSet).2 ((hf.mul (hH hB0top)).pow 2))
  -- the cover by the pieces
  have hcov : ∫⁻ x, ‖Φ x‖ₑ ^ (p / 2) ≤ ∑' n : LatticeIndex d,
      ∫⁻ x in cube ((ε / 2) • latticeShift n) (ε / 2), ‖Φ x‖ₑ ^ (p / 2) := by
    have h := lintegral_le_tsum_lintegral_cubes (half_pos hε) (Set.univ : Set (Vec d))
      (fun x => ‖Φ x‖ₑ ^ (p / 2))
    rw [Measure.restrict_univ] at h
    simp only [Set.univ_inter] at h
    exact h.trans (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun n => ∫⁻ x in cube ((ε / 2) • latticeShift n) (ε / 2), ‖Φ x‖ₑ ^ (p / 2)))
  have ht0 : 0 < p / 2 := by positivity
  have hpc : ∀ n : LatticeIndex d,
      ∫⁻ x in cube ((ε / 2) • latticeShift n) (ε / 2), ‖Φ x‖ₑ ^ (p / 2) ≤
        (ENNReal.ofReal (K * (ε ^ d)⁻¹) ^ (p / 2) * ENNReal.ofReal ((ε / 2) ^ d) * c ^ p) *
          (Nn n ^ p * B n ^ p) := by
    intro n
    calc ∫⁻ x in cube ((ε / 2) • latticeShift n) (ε / 2), ‖Φ x‖ₑ ^ (p / 2)
        ≤ ∫⁻ _ in cube ((ε / 2) • latticeShift n) (ε / 2),
            (ENNReal.ofReal (K * (ε ^ d)⁻¹) * (c * Nn n * B n) ^ (2 : ℝ)) ^ (p / 2) :=
          setLIntegral_mono' (measurableSet_cube_eq _ _) fun x hx =>
            ENNReal.rpow_le_rpow (hPB n x hx) ht0.le
      _ = (ENNReal.ofReal (K * (ε ^ d)⁻¹) * (c * Nn n * B n) ^ (2 : ℝ)) ^ (p / 2) *
            ENNReal.ofReal ((ε / 2) ^ d) := by
          rw [setLIntegral_const, volume_cube_eq_ofReal_pow, ENNReal.ofReal_pow (by positivity)]
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ← ENNReal.rpow_mul,
            show (2 : ℝ) * (p / 2) = p by ring, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          ring
  have hsum : ∫⁻ x, ‖Φ x‖ₑ ^ (p / 2) ≤
      (ENNReal.ofReal (K * (ε ^ d)⁻¹) ^ (p / 2) * ENNReal.ofReal ((ε / 2) ^ d) * c ^ p) *
        ∑' n, Nn n ^ p * B n ^ p := by
    rw [← ENNReal.tsum_mul_left]
    exact hcov.trans (ENNReal.tsum_le_tsum hpc)
  -- Hölder's inequality over the pieces
  have hhol := tsum_rpow_mul_rpow_le_of_holder Nn B hp0 hr1 hqp hqt (ENNReal.ofReal M) B0
    hBtop hBfin
  -- the local lattice norms
  set S := ∑' z : {z : LatticeIndex d // ε • latticeShift z ∈ cubeThickening L ε},
    cubeMeanL2 ε f (ε • latticeShift z.1) ^ r with hS
  have hsumN : ∑' n, Nn n ^ r ≤ (ENNReal.ofReal (ε ^ d) * ((4 ^ d : ℕ) : ℝ≥0∞)) ^ (r / s) *
      (((7 ^ d : ℕ) : ℝ≥0∞) * S) := by
    refine (ENNReal.tsum_le_tsum fun n => latticeLqNorm_rpow_le_mul_tsum hε hs0 hsr _ _
      fun z hz => (mem_cube_of_mem_cubeThickening_cube_inter hε hz).1).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (tsum_tsum_lattice_subtype_le hε
      (fun n z => ε • latticeShift z ∈ cubeThickening
        (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) ε)
      (fun z => ε • latticeShift z ∈ cubeThickening L ε)
      (fun _ _ hz => cubeThickening_mono_set Set.inter_subset_right hz)
      (fun _ _ hz => (mem_cube_of_mem_cubeThickening_cube_inter hε hz).2)
      (fun z => cubeMeanL2 ε f (ε • latticeShift z) ^ r))
  have hNp : N ^ p = ENNReal.ofReal (ε ^ d) ^ (p / r) * S ^ (p / r) := by
    rw [hN]
    unfold latticeLqNorm
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ENNReal.mul_rpow_of_nonneg _ _ hpr]
  -- the powers of `ε`
  have hu : 0 < ε ^ d := pow_pos hε d
  have hE : ENNReal.ofReal (K * (ε ^ d)⁻¹) ^ (p / 2) * ENNReal.ofReal ((ε / 2) ^ d) *
      ENNReal.ofReal (ε ^ d) ^ (p / s) =
      ENNReal.ofReal (K ^ (p / 2) / 2 ^ d) * ENNReal.ofReal (ε ^ d) ^ (p / r) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0.le,
      ENNReal.ofReal_rpow_of_nonneg hu.le hps, ENNReal.ofReal_rpow_of_nonneg hu.le hpr,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : p / s = p / 2 + -(p / q.toReal) := by
      rw [div_eq_mul_one_div p s, hs1, mul_sub, mul_one_div, mul_one_div]
      ring
    have e2 : p / r = 1 + -(p / q.toReal) := by
      rw [div_eq_mul_one_div p r, hr1, mul_sub, mul_one_div_cancel hpne, mul_one_div]
      ring
    have hut : 0 < (ε ^ d) ^ (p / 2) := Real.rpow_pos_of_pos hu _
    rw [e1, e2, Real.rpow_add hu, Real.rpow_add hu, Real.rpow_one,
      Real.mul_rpow hK0.le (inv_nonneg.2 hu.le), Real.inv_rpow hu.le, div_pow]
    field_simp
  have hI : ∫⁻ x, ‖Φ x‖ₑ ^ (p / 2) ≤ A * (c * N * B0) ^ p := by
    calc ∫⁻ x, ‖Φ x‖ₑ ^ (p / 2)
        ≤ (ENNReal.ofReal (K * (ε ^ d)⁻¹) ^ (p / 2) * ENNReal.ofReal ((ε / 2) ^ d) * c ^ p) *
            (ENNReal.ofReal M ^ (p / q.toReal) * (∑' n, Nn n ^ r) ^ (p / r) * B0 ^ p) :=
          hsum.trans (mul_le_mul' le_rfl hhol)
      _ ≤ (ENNReal.ofReal (K * (ε ^ d)⁻¹) ^ (p / 2) * ENNReal.ofReal ((ε / 2) ^ d) * c ^ p) *
            (ENNReal.ofReal M ^ (p / q.toReal) *
              (ENNReal.ofReal (ε ^ d) ^ (p / s) * ((4 ^ d : ℕ) : ℝ≥0∞) ^ (p / s) *
                ((7 ^ d : ℕ) : ℝ≥0∞) ^ (p / r) * S ^ (p / r)) * B0 ^ p) := by
          refine mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl)
          calc (∑' n, Nn n ^ r) ^ (p / r)
              ≤ ((ENNReal.ofReal (ε ^ d) * ((4 ^ d : ℕ) : ℝ≥0∞)) ^ (r / s) *
                  (((7 ^ d : ℕ) : ℝ≥0∞) * S)) ^ (p / r) := ENNReal.rpow_le_rpow hsumN hpr
            _ = _ := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hpr, ← ENNReal.rpow_mul,
                  show r / s * (p / r) = p / s by field_simp, ENNReal.mul_rpow_of_nonneg _ _ hps,
                  ENNReal.mul_rpow_of_nonneg _ _ hpr]
                ring
      _ = (ENNReal.ofReal (K * (ε ^ d)⁻¹) ^ (p / 2) * ENNReal.ofReal ((ε / 2) ^ d) *
              ENNReal.ofReal (ε ^ d) ^ (p / s)) *
            (c ^ p * ENNReal.ofReal M ^ (p / q.toReal) * ((4 ^ d : ℕ) : ℝ≥0∞) ^ (p / s) *
              ((7 ^ d : ℕ) : ℝ≥0∞) ^ (p / r) * S ^ (p / r) * B0 ^ p) := by ring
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

/-- The overlap constant `⌈11⌉₊^d` of the cubes `n (ε/2) + 11(ε/2) □₀`, as a real number. -/
theorem natCast_ceil_eleven_pow_eq_ofReal (d : ℕ) :
    ((⌈(11 : ℝ)⌉₊ ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((11 : ℝ) ^ d) := by
  have h11 : ⌈(11 : ℝ)⌉₊ = 11 := by norm_num
  rw [h11, ← ENNReal.ofReal_natCast]
  norm_num

/-- **The bound (6.33) of Lemma 6.9 after a second mollification, in `L^{p/2}`.** For `d ≥ 1`,
`p ∈ (2, ∞)` and `q ∈ (p, ∞]` there is `C(p, q, d)` such that for every bounded open `L`, `ε > 0`
and functions `f`, `g`,
`‖ζ_ε ∗ (1_L |f ζ_ε ∗ g|²)‖_{L^{p/2}(ℝ^d)} ≤ (C N_r(f; L) ‖g‖_{L^q(L + 3ε □₀)})²`,
`r = qp/(q-p)`, `N_r(f; L) = (ε^d ∑_{z ∈ εℤ^d ∩ (L + ε □₀)} ‖f‖_{L̲²(z + 2ε □₀)}^r)^{1/r}`. -/
theorem exists_eLpNorm_mollifierConv_indicator_sq_mul_mollifierConv_le (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {q : ℝ≥0∞} (hq : ENNReal.ofReal p < q) :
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
  obtain ⟨C1, hC1, h69⟩ := lemma_6_9 d q 0 hd hq2 le_rfl zero_le_one
  obtain ⟨C0, hC0, hcore⟩ := exists_eLpNorm_mollifierConv_indicator_sq_le_of_pieces (d := d) hp hq
    (M := (11 : ℝ) ^ d) (by positivity)
  refine ⟨C0 * C1, by positivity, fun L hL hLb ε hε f g => ?_⟩
  have hsub : ∀ n : LatticeIndex d,
      cubeThickening (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) (3 * ε) ⊆
        cube ((ε / 2) • latticeShift n) (11 * (ε / 2)) ∩ cubeThickening L (3 * ε) :=
    fun n => cubeThickening_cube_inter_subset _ L
  have hsum : q ≠ ⊤ → ∑' n : LatticeIndex d, eLpNorm g q (volume.restrict (cubeThickening
      (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) (3 * ε))) ^ q.toReal ≤
      ENNReal.ofReal ((11 : ℝ) ^ d) *
        eLpNorm g q (volume.restrict (cubeThickening L (3 * ε))) ^ q.toReal := by
    intro htop
    have hqt : 0 < q.toReal := (ENNReal.toReal_pos (by positivity) htop)
    by_cases hg : AEStronglyMeasurable g (volume.restrict (cubeThickening L (3 * ε)))
    · have h3 := tsum_eLpNorm_restrict_rpow_le (half_pos hε) 11
        (S := (Set.univ : Set (LatticeIndex d))) (V := cubeThickening L (3 * ε))
        (fun n => cubeThickening (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) ∩ L) (3 * ε))
        (fun n => hsub n.1) hqt hg
      rw [natCast_ceil_eleven_pow_eq_ofReal] at h3
      rw [← tsum_univ]
      exact h3
    · have h3 : eLpNorm g q (volume.restrict (cubeThickening L (3 * ε))) = ⊤ := by
        unfold eLpNorm
        simp [hg]
      rw [h3, ENNReal.top_rpow_of_pos hqt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
  have h := hcore L hL ε hε f (mollifierConv ε g) (ENNReal.ofReal C1)
    (fun n => eLpNorm g q (volume.restrict (cubeThickening
      (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) (3 * ε))))
    (eLpNorm g q (volume.restrict (cubeThickening L (3 * ε))))
    (fun hB => aestronglyMeasurable_mollifierConv hL hLb hε hq1
      (lt_top_iff_ne_top.2 hB))
    (fun n => (h69 _ ((isOpen_cube_eq _ _).inter hL) (hLb.subset Set.inter_subset_right) ε hε f g
      (fun _ => 0)).1)
    (fun _ n => eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => (hsub n hx).2) le_rfl))
    hsum
  rw [ENNReal.ofReal_mul hC0.le]
  exact h

/-- **The bound (6.34) of Lemma 6.9 after a second mollification, in `L^{p/2}`.** For `d ≥ 1`,
`p ∈ (2, ∞)`, `q ∈ (p, ∞]` and `α ∈ [0, 1]` there is `C(α, p, q, d)` such that for every bounded
open `L`, `ε > 0`, functions `f` and `g ∈ L^q(L + 3ε □₀)` (with weak gradient `Dg` there if
`α = 1`),
`‖ζ_ε ∗ (1_L |f ∇(ζ_ε ∗ g)|²)‖_{L^{p/2}(ℝ^d)} ≤ (C ε^{α-1} N_r(f; L) [g]_{W^{α,q}(L + 3ε □₀)})²`,
`r = qp/(q-p)`, with the lattice norm `N_r` of
`exists_eLpNorm_mollifierConv_indicator_sq_mul_mollifierConv_le`. This is the estimate of the
proof of Proposition 7.17 for `ε² ζ_ε ∗ (|S^ε|² + |φ^ε|²)|∇(ζ_ε ∗ ∇u)|²`. -/
theorem exists_eLpNorm_mollifierConv_indicator_sq_mul_gradient_le (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {q : ℝ≥0∞} (hq : ENNReal.ofReal p < q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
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
  obtain ⟨C1, hC1, h69⟩ := lemma_6_9 d q α hd hq2 hα0 hα1
  obtain ⟨C0, hC0, hcore⟩ := exists_eLpNorm_mollifierConv_indicator_sq_le_of_pieces (d := d) hp hq
    (M := (11 : ℝ) ^ d) (by positivity)
  refine ⟨C0 * C1, by positivity, fun L hL hLb ε hε f g Dg hg hDg => ?_⟩
  have hsub : ∀ n : LatticeIndex d,
      cubeThickening (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) (3 * ε) ⊆
        cube ((ε / 2) • latticeShift n) (11 * (ε / 2)) ∩ cubeThickening L (3 * ε) :=
    fun n => cubeThickening_cube_inter_subset _ L
  have hsub' : ∀ n : LatticeIndex d,
      cubeThickening (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) (3 * ε) ⊆
        cubeThickening L (3 * ε) :=
    fun n => cubeThickening_mono_set Set.inter_subset_right
  have hsum : q ≠ ⊤ → ∑' n : LatticeIndex d, sobolevSeminorm α q (cubeThickening
      (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) (3 * ε)) g Dg ^ q.toReal ≤
      ENNReal.ofReal ((11 : ℝ) ^ d) *
        sobolevSeminorm α q (cubeThickening L (3 * ε)) g Dg ^ q.toReal := by
    intro htop
    have hqt : 0 < q.toReal := (ENNReal.toReal_pos (by positivity) htop)
    have h3 := tsum_sobolevSeminorm_rpow_le (half_pos hε) 11
      (S := (Set.univ : Set (LatticeIndex d))) (V := cubeThickening L (3 * ε))
      (fun n => cubeThickening (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) ∩ L) (3 * ε))
      (fun n => hsub n.1) hqt hα0 g Dg (fun _ => hg.aestronglyMeasurable)
      (fun h1 => aestronglyMeasurable_euclideanNorm_of_hasWeakGradient
        (hDg (le_antisymm hα1 h1)))
    rw [natCast_ceil_eleven_pow_eq_ofReal] at h3
    rw [← tsum_univ]
    exact h3
  have h := hcore L hL ε hε f (fun x => euclideanNorm (gradient (mollifierConv ε g) x))
    (ENNReal.ofReal (C1 * ε ^ (α - 1)))
    (fun n => sobolevSeminorm α q (cubeThickening
      (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) ∩ L) (3 * ε)) g Dg)
    (sobolevSeminorm α q (cubeThickening L (3 * ε)) g Dg)
    (fun _ => aestronglyMeasurable_euclideanNorm_gradient_mollifierConv hL hLb hε hq1 hg)
    (fun n => (h69 _ ((isOpen_cube_eq _ _).inter hL) (hLb.subset Set.inter_subset_right) ε hε f g
      Dg).2 (hg.mono_measure (Measure.restrict_mono (hsub' n) le_rfl))
      (fun h1 => (hDg h1).mono (hsub' n)))
    (fun _ n => sobolevSeminorm_mono (fun x hx => (hsub n hx).2) g Dg)
    hsum
  rw [mul_assoc C0 C1, ENNReal.ofReal_mul hC0.le]
  exact h

end QSH
