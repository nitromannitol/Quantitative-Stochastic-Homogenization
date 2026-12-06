import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68a

/-!
# Section 6.2: Lemma 6.9

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, Lemma 6.9 (`lemma_6_9`, the statement `lemma_6_9_statement`).

For `p ∈ (2, ∞]`, `α ∈ [0, 1]`, a bounded open `U`, `ε > 0`, a function `f` and `g ∈ L^p(U + 3ε □₀)`,
`‖f |ζ_ε ∗ g|‖_{L²(U)} ≤ C N(f) ‖g‖_{L^p(U + 3ε □₀)}` and
`‖f ∇(ζ_ε ∗ g)‖_{L²(U)} ≤ C ε^{α-1} N(f) [g]_{W^{α,p}(U + 3ε □₀)}`, where
`N(f) = (ε^d ∑_{z ∈ εℤ^d ∩ (U + ε □₀)} ‖f‖_{L̲²(z + 2ε □₀)}^{2p/(p-2)})^{(p-2)/(2p)}`.

The route is the one of the print: on a piece of a cut of `U` the mollification is bounded pointwise
by the `L¹` norm of `g` (respectively of `g - (g)_Q` for the gradient, using that `∇ζ_ε` has integral
zero) over a cube `Q` containing the `ε`-ball, hence by the `L^p` norm of `g` (respectively
`g - (g)_Q`) over `Q`; then Hölder's inequality on the sum over the pieces with exponents
`p/(p-2)` and `p/2` (`eLpNorm_mul_le_of_pieces`), and the Poincaré inequality of
`FracPoincare` together with the overlap bound of `CubeLattice` for the sum of the `L^p` norms.

As in `Lemma68a`, the cut uses the lattice of mesh `ε / 2` and the cubes `z + (5/2) ε □₀`, so that the
cubes lie in `U + 3ε □₀`; the pieces `U ∩ (z + (ε/2) □₀)` lie in a cube `z' + 2ε □₀` with
`z' ∈ εℤ^d ∩ (U + ε □₀)`, at most `3^d` pieces for each `z'`.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

/-- The index set of the lattice `δℤ^d ∩ (U + δ □₀)`. -/
abbrev LatticePieceIndex (d : ℕ) (U : Set (Vec d)) (δ : ℝ) : Type :=
  {n : LatticeIndex d // δ • latticeShift n ∈ cubeThickening U δ}

/-- Hölder's inequality for sums with values in `[0, ∞]`. -/
theorem tsum_mul_le_rpow_mul_rpow {ι : Type*} (a b : ι → ℝ≥0∞) {s t : ℝ}
    (hst : s.HolderConjugate t) :
    ∑' i, a i * b i ≤ (∑' i, a i ^ s) ^ (1 / s) * (∑' i, b i ^ t) ^ (1 / t) := by
  have hs : 0 < s := hst.pos
  have ht : 0 < t := hst.symm.pos
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => (ENNReal.inner_le_Lp_mul_Lq F a b hst).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum F) (by positivity))
    (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum F) (by positivity))

/-- A sum over the fibres of a map with at most `N` points in each fibre. -/
theorem tsum_comp_le_mul_tsum {ι κ : Type*} (φ : ι → κ) (N : ℕ)
    (hφ : ∀ z : κ, ∃ s : Finset ι, s.card ≤ N ∧ ∀ i, φ i = z → i ∈ s) (G : κ → ℝ≥0∞) :
    ∑' i, G (φ i) ≤ (N : ℝ≥0∞) * ∑' z, G z := by
  classical
  have h1 : ∑' i, G (φ i) = ∑' i, ∑' z, if φ i = z then G z else 0 := by
    refine tsum_congr fun i => ?_
    rw [tsum_eq_single (φ i) (fun z hz => by simp [Ne.symm hz])]
    simp
  rw [h1, ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  obtain ⟨s, hs, hsub⟩ := hφ z
  have h2 : ∑' i, (if φ i = z then G z else 0) = ∑ i ∈ s, (if φ i = z then G z else 0) :=
    tsum_eq_sum fun i hi => by
      rw [ite_eq_right_iff]
      exact fun h => absurd (hsub i h) hi
  rw [h2]
  calc ∑ i ∈ s, (if φ i = z then G z else 0) ≤ ∑ _i ∈ s, G z :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = s.card * G z := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * G z := by gcongr

/-- `y ∈ ball x ε` and `x ∈ z + (ε/2) □₀` give `y ∈ z + 5 (ε/2) □₀`. -/
theorem mem_cube_five_of_mem_ball {ε : ℝ} {w x y : Vec d} (hx : x ∈ cube w (ε / 2))
    (hy : y ∈ ball x ε) : y ∈ cube w (5 * (ε / 2)) := by
  intro i
  have h1 : |x i - w i| < ε / 2 / 2 := hx i
  have h2 : |y i - x i| < ε := by
    have h3 : ‖(y - x) i‖ ≤ euclideanNorm (y - x) :=
      (norm_le_pi_norm (y - x) i).trans (mollifier_norm_le_euclideanNorm _)
    rw [Pi.sub_apply, Real.norm_eq_abs] at h3
    exact h3.trans_lt hy
  calc |y i - w i| ≤ |y i - x i| + |x i - w i| := abs_sub_le _ _ _
    _ < ε + ε / 2 / 2 := add_lt_add h2 h1
    _ = 5 * (ε / 2) / 2 := by ring

/-- The cut: every piece `U ∩ (z + (ε/2) □₀)` lies in a cube `z' + 2ε □₀`, `z' ∈ εℤ^d ∩ (U + ε □₀)`,
and at most `3^d` pieces share the same `z'`. -/
theorem exists_piece_map {U : Set (Vec d)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : LatticePieceIndex d U (ε / 2) → LatticePieceIndex d U ε,
      (∀ n : LatticePieceIndex d U (ε / 2), ∀ y ∈ U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2),
        y ∈ cube (ε • latticeShift (φ n).1) (2 * ε)) ∧
      ∀ z : LatticePieceIndex d U ε, ∃ s : Finset (LatticePieceIndex d U (ε / 2)),
        s.card ≤ 3 ^ d ∧ ∀ n, φ n = z → n ∈ s := by
  have key : ∀ n : LatticePieceIndex d U (ε / 2), ∃ m : LatticePieceIndex d U ε, ∃ x : Vec d,
      x ∈ U ∧ x ∈ cube ((ε / 2) • latticeShift n.1) (ε / 2) ∧
        x ∈ cube (ε • latticeShift m.1) ε := by
    intro n
    obtain ⟨y, hyU, hyc⟩ := n.2
    have hW : IsOpen (U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2)) :=
      hU.inter (isOpen_cube_eq _ _)
    have hpos : 0 < volume (U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2)) :=
      hW.measure_pos volume ⟨y, hyU, mem_cube_comm.1 hyc⟩
    obtain ⟨x, hxW, hxb⟩ : ∃ x ∈ U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2),
        x ∉ latticeCubeBoundary d ε := by
      by_contra hcon
      have h0 := measure_mono_null (fun x hx => by_contra fun hb => hcon ⟨x, hx, hb⟩)
        (volume_latticeCubeBoundary d ε)
      exact hpos.ne' h0
    obtain ⟨m, hm⟩ := exists_lattice_cube_of_notMem hε hxb
    exact ⟨⟨m, x, hxW.1, mem_cube_comm.1 hm⟩, x, hxW.1, hxW.2, hm⟩
  choose φ x hxU hxw hxz using key
  refine ⟨φ, ?_, ?_⟩
  · intro n y hy i
    have h1 : |y i - ((ε / 2) • latticeShift n.1) i| < ε / 2 / 2 := hy.2 i
    have h2 : |x n i - ((ε / 2) • latticeShift n.1) i| < ε / 2 / 2 := hxw n i
    have h3 : |x n i - (ε • latticeShift (φ n).1) i| < ε / 2 := hxz n i
    have e1 := abs_sub_le (y i) (x n i) ((ε • latticeShift (φ n).1) i)
    have e2 := abs_sub_le (y i) (((ε / 2) • latticeShift n.1) i) (x n i)
    have e3 := abs_sub_comm (((ε / 2) • latticeShift n.1) i) (x n i)
    show |y i - (ε • latticeShift (φ n).1) i| < 2 * ε / 2
    linarith
  · intro z
    classical
    obtain ⟨s0, hs0, hsub0⟩ :=
      exists_finset_lattice_cube_card_le (d := d) (half_pos hε) 3 (ε • latticeShift z.1)
    have h3 : ⌈(3 : ℝ)⌉₊ = 3 := by norm_num
    rw [h3] at hs0
    refine ⟨s0.subtype (fun n : LatticeIndex d => (ε / 2) • latticeShift n ∈
      cubeThickening U (ε / 2)), ?_, ?_⟩
    · exact (Finset.card_subtype _ _).trans_le ((Finset.card_filter_le _ _).trans hs0)
    · intro n hn
      subst hn
      rw [Finset.mem_subtype]
      refine hsub0 n.1 ?_
      intro i
      have h2 : |x n i - ((ε / 2) • latticeShift n.1) i| < ε / 2 / 2 := hxw n i
      have h3 : |x n i - (ε • latticeShift (φ n).1) i| < ε / 2 := hxz n i
      have h4 := abs_sub_le ((ε • latticeShift (φ n).1) i) (x n i) (((ε / 2) • latticeShift n.1) i)
      rw [abs_sub_comm ((ε • latticeShift (φ n).1) i) (x n i)] at h4
      show |(ε • latticeShift (φ n).1) i - ((ε / 2) • latticeShift n.1) i| < 3 * (ε / 2) / 2
      linarith

/-! ## Norms on cubes and the cover of `U` -/

/-- `|v| ≤ ∑ |v_j|` for the Euclidean norm. -/
theorem euclideanNorm_le_sum_abs_coord (v : Vec d) : euclideanNorm v ≤ ∑ j, |v j| := by
  rw [euclideanNorm, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => |v j|)
    fun j _ => abs_nonneg _
  simp only [sq_abs] at h
  simpa [euclideanSq, dot, pow_two] using h

/-- The `L²` norm to the power two is at least the integral of `|f|²` (equality if `f` is
measurable, and the norm is `∞` otherwise). -/
theorem lintegral_enorm_rpow_two_le (s : Set (Vec d)) (f : Vec d → ℝ) :
    ∫⁻ x in s, ‖f x‖ₑ ^ (2 : ℝ) ≤ eLpNorm f 2 (volume.restrict s) ^ (2 : ℝ) := by
  by_cases hf : AEStronglyMeasurable f (volume.restrict s)
  · have h := eLpNorm_toReal_rpow_eq_lintegral (μ := volume.restrict s) (p := 2)
      (by norm_num) hf
    simp only [ENNReal.toReal_ofNat] at h
    exact h.ge
  · have : eLpNorm f 2 (volume.restrict s) = ⊤ := by
      unfold eLpNorm
      simp [hf]
    rw [this, ENNReal.top_rpow_of_pos (by norm_num)]
    exact le_top

/-- The unnormalized `L²` norm over the cube `z + 2ε □₀` against the normalized one. -/
theorem eLpNorm_cube_two_eq {ε : ℝ} (hε : 0 < ε) (f : Vec d → ℝ) (z : Vec d) :
    eLpNorm f 2 (volume.restrict (cube z (2 * ε))) =
      ENNReal.ofReal ((2 * ε) ^ d) ^ (1 / 2 : ℝ) * cubeMeanL2 ε f z := by
  have hpos : 0 < volume (cube z (2 * ε)) :=
    pos_iff_ne_zero.2 (volume_cube_ne_zero z (by positivity))
  have h := PDE.eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos (volume_cube_lt_top z (2 * ε)) 2 f
  rw [volume_cube_eq_ofReal_pow, ← ENNReal.ofReal_pow (by positivity)] at h
  have h2 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
    rw [one_div, ENNReal.toReal_inv]
    simp
  rw [h2] at h
  exact h

/-- A function whose `L²` norms over the cubes `z + 2ε □₀`, `z ∈ εℤ^d ∩ (U + ε □₀)`, are finite is
measurable on `U`. -/
theorem aestronglyMeasurable_of_eLpNorm_cubes_ne_top {U : Set (Vec d)} {ε : ℝ} (hε : 0 < ε)
    {f : Vec d → ℝ}
    (h : ∀ z : LatticePieceIndex d U ε,
      eLpNorm f 2 (volume.restrict (cube (ε • latticeShift z.1) (2 * ε))) ≠ ⊤) :
    AEStronglyMeasurable f (volume.restrict U) := by
  refine AEStronglyMeasurable.mono_measure ?_ (volume_restrict_le_sum_cubes hε U)
  rw [aestronglyMeasurable_sum_measure_iff]
  intro z
  have hf : AEStronglyMeasurable f (volume.restrict (cube (ε • latticeShift z.1) (2 * ε))) := by
    by_contra hc
    refine h z ?_
    unfold eLpNorm
    simp [hc]
  exact hf.mono_measure (Measure.restrict_mono
    (Set.inter_subset_right.trans (cube_subset_cube_of_le _ (by linarith))) le_rfl)

/-- A function with vanishing `L²` norms over the cubes `z + 2ε □₀` vanishes almost everywhere
on `U`. -/
theorem ae_eq_zero_of_eLpNorm_cubes_eq_zero {U : Set (Vec d)} {ε : ℝ} (hε : 0 < ε)
    {f : Vec d → ℝ}
    (h : ∀ z : LatticePieceIndex d U ε,
      eLpNorm f 2 (volume.restrict (cube (ε • latticeShift z.1) (2 * ε))) = 0) :
    f =ᵐ[volume.restrict U] 0 := by
  refine Filter.Eventually.filter_mono (ae_mono (volume_restrict_le_sum_cubes hε U)) ?_
  rw [Measure.ae_sum_eq, Filter.eventually_iSup]
  intro z
  have h0 := (eLpNorm_eq_zero_iff (by norm_num)).1 (h z)
  exact ae_mono (Measure.restrict_mono
    (Set.inter_subset_right.trans (cube_subset_cube_of_le _ (by linarith))) le_rfl) h0

/-- A function vanishing on all the pieces `U ∩ (z + (ε/2) □₀)` vanishes almost everywhere on `U`. -/
theorem ae_eq_zero_of_forall_piece {U : Set (Vec d)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {H : Vec d → ℝ}
    (h : ∀ n : LatticePieceIndex d U (ε / 2), ∀ x ∈ U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2),
      H x = 0) : H =ᵐ[volume.restrict U] 0 := by
  refine Filter.Eventually.filter_mono (ae_mono (volume_restrict_le_sum_cubes (half_pos hε) U)) ?_
  rw [Measure.ae_sum_eq, Filter.eventually_iSup]
  intro n
  have h2 : ∀ᵐ x ∂(volume.restrict (U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2))), H x = 0 :=
    (ae_restrict_iff' (hU.measurableSet.inter (measurableSet_cube_eq _ _))).2
      (Eventually.of_forall fun x hx => h n x hx)
  exact h2

/-- Hölder's inequality `‖f‖_{L¹(Q)} ≤ ‖f‖_{L^p(Q)} |Q|^{1-1/p}`. -/
theorem lintegral_enorm_le_eLpNorm_mul {Q : Set (Vec d)} (hQt : volume Q ≠ ⊤) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Q)) :
    ∫⁻ y in Q, ‖f y‖ₑ ≤ eLpNorm f p (volume.restrict Q) * volume Q ^ (1 - 1 / p.toReal) := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hQt.lt_top⟩
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Q) (f := f) hp hf
  rw [eLpNorm_one_eq_lintegral_enorm hf, Measure.restrict_apply_univ, ENNReal.toReal_one,
    div_one] at h
  exact h

/-! ## Pointwise bounds for the mollification and its gradient -/

/-- `|∫ ker(x - y) f(y) dy| ≤ sup|ker| ∫_Q |f|` for a kernel supported in the `ε`-ball. -/
theorem enorm_integral_kernel_mul_le {ε : ℝ} {ker : Vec d → ℝ} {K : ℝ}
    (hK : ∀ z, |ker z| ≤ K) (hsupp : ∀ x y : Vec d, ε ≤ euclideanNorm (y - x) → ker (x - y) = 0)
    {x : Vec d} {Q : Set (Vec d)} (hQ : MeasurableSet Q) (hball : ∀ y ∈ ball x ε, y ∈ Q)
    (f : Vec d → ℝ) :
    ‖∫ y, ker (x - y) * f y‖ₑ ≤ ENNReal.ofReal K * ∫⁻ y in Q, ‖f y‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have key : ∀ y, ‖ker (x - y) * f y‖ₑ ≤
      Q.indicator (fun y => ENNReal.ofReal K * ‖f y‖ₑ) y := by
    intro y
    by_cases hy : y ∈ Q
    · rw [Set.indicator_of_mem hy, enorm_mul]
      gcongr
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hK _)
    · rw [Set.indicator_of_notMem hy]
      have h1 : ¬ euclideanNorm (y - x) < ε := fun h => hy (hball y h)
      have h0 : ker (x - y) = 0 := hsupp x y (not_lt.1 h1)
      simp [h0]
  calc _ ≤ ∫⁻ y, Q.indicator (fun y => ENNReal.ofReal K * ‖f y‖ₑ) y := lintegral_mono key
    _ = ∫⁻ y in Q, ENNReal.ofReal K * ‖f y‖ₑ := lintegral_indicator hQ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Pointwise bound of the mollification: `|ζ_ε ∗ g (x)| ≤ ‖ζ‖⁻¹ ε^{-d} ∫_Q |g|` if `B_ε(x) ⊆ Q`. -/
theorem enorm_mollifierConv_le {ε : ℝ} (hε : 0 < ε) {x : Vec d} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hball : ∀ y ∈ ball x ε, y ∈ Q) (g : Vec d → ℝ) :
    ‖mollifierConv ε g x‖ₑ ≤
      ENNReal.ofReal ((∫ y : Vec d, standardMollifierProfile y)⁻¹ * (ε ^ d)⁻¹) *
        ∫⁻ y in Q, ‖g y‖ₑ := by
  refine enorm_integral_kernel_mul_le (ker := scaledMollifier ε) (fun z => ?_)
    (fun x y h => scaledMollifier_sub_eq_zero_of_le hε h) hQ hball g
  rw [abs_of_nonneg (scaledMollifier_nonneg hε z)]
  exact scaledMollifier_le hε z

/-- Pointwise bound of the gradient of the mollification: for a ball `B_ε(x) ⊆ Q` and any constant
`m`, `|∇(ζ_ε ∗ g)(x)| ≤ C ε^{-d-1} ∫_Q |g - m|` (the gradient of `ζ_ε` has integral zero). -/
theorem exists_enorm_euclideanNorm_gradient_mollifierConv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ), 0 < ε → ∀ (V : Set (Vec d)), IsOpen V → ∀ (g : Vec d → ℝ),
      LocallyIntegrableOn g V volume → ∀ (x : Vec d),
      (∀ y, euclideanNorm (y - x) ≤ ε → y ∈ V) → ∀ (Q : Set (Vec d)), MeasurableSet Q →
      (∀ y ∈ ball x ε, y ∈ Q) → IntegrableOn g Q → ∀ m : ℝ,
      ‖euclideanNorm (gradient (mollifierConv ε g) x)‖ₑ ≤
        ENNReal.ofReal (C * (ε ^ d)⁻¹ * ε⁻¹) * ∫⁻ y in Q, ‖g y - m‖ₑ := by
  obtain ⟨C1, hC1, hC1b⟩ := exists_abs_coordinateDerivative_scaledMollifier_le (d := d)
  refine ⟨((d : ℝ) + 1) * C1, by positivity, ?_⟩
  intro ε hε V hV g hg x hx Q hQ hball hgQ m
  have hk : ∀ k : Fin d, ‖coordinateDerivative k (mollifierConv ε g) x‖ₑ ≤
      ENNReal.ofReal (C1 * (ε ^ d)⁻¹ * ε⁻¹) * ∫⁻ y in Q, ‖g y - m‖ₑ := by
    intro k
    rw [coordinateDerivative_mollifierConv_of_locallyIntegrableOn hε hV hg hx k]
    have hker : Continuous (fun y => coordinateDerivative k (scaledMollifier ε) (x - y)) :=
      (isSmoothCompact_coordinateDerivative_scaledMollifier hε k).1.continuous.comp
        (continuous_const.sub continuous_id)
    have hF : Integrable (Q.indicator g) volume := hgQ.integrable_indicator hQ
    have hint1 : Integrable (fun y => coordinateDerivative k (scaledMollifier ε) (x - y) * g y) := by
      have h := hF.bdd_mul (f := fun y => coordinateDerivative k (scaledMollifier ε) (x - y))
        (c := C1 * (ε ^ d)⁻¹ * ε⁻¹) hker.aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact hC1b ε hε k _)
      refine h.congr (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Q
      · simp [Set.indicator_of_mem hy]
      · have h1 : ¬ euclideanNorm (y - x) < ε := fun h => hy (hball y h)
        simp [Set.indicator_of_notMem hy,
          coordinateDerivative_scaledMollifier_sub_eq_zero_of_le hε (not_lt.1 h1) k]
    have hint2 : Integrable (fun y => coordinateDerivative k (scaledMollifier ε) (x - y) * m) :=
      ((integrable_coordinateDerivative_scaledMollifier hε k).comp_sub_left x).mul_const m
    have hid : ∫ y, coordinateDerivative k (scaledMollifier ε) (x - y) * g y =
        ∫ y, coordinateDerivative k (scaledMollifier ε) (x - y) * (g y - m) := by
      have e1 : (fun y => coordinateDerivative k (scaledMollifier ε) (x - y) * (g y - m)) =
          fun y => coordinateDerivative k (scaledMollifier ε) (x - y) * g y -
            coordinateDerivative k (scaledMollifier ε) (x - y) * m :=
        funext fun y => mul_sub _ _ _
      rw [e1, integral_sub hint1 hint2, integral_mul_const,
        integral_sub_left_eq_self (fun u => coordinateDerivative k (scaledMollifier ε) u) volume x,
        integral_coordinateDerivative_scaledMollifier hε k, zero_mul, sub_zero]
    rw [hid]
    exact enorm_integral_kernel_mul_le (K := C1 * (ε ^ d)⁻¹ * ε⁻¹) (fun z => hC1b ε hε k z)
      (fun x y h => coordinateDerivative_scaledMollifier_sub_eq_zero_of_le hε h k) hQ hball _
  have hnorm : ‖euclideanNorm (gradient (mollifierConv ε g) x)‖ₑ ≤
      ∑ k : Fin d, ‖coordinateDerivative k (mollifierConv ε g) x‖ₑ := by
    have h0 : ‖euclideanNorm (gradient (mollifierConv ε g) x)‖ₑ =
        ENNReal.ofReal (euclideanNorm (gradient (mollifierConv ε g) x)) :=
      Real.enorm_eq_ofReal (Real.sqrt_nonneg _)
    rw [h0]
    refine (ENNReal.ofReal_le_ofReal (euclideanNorm_le_sum_abs_coord _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Real.enorm_eq_ofReal_abs]
    rfl
  refine hnorm.trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (d : ℝ≥0∞) ≤ ENNReal.ofReal ((d : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : ENNReal.ofReal (((d : ℝ) + 1) * C1 * (ε ^ d)⁻¹ * ε⁻¹) =
      ENNReal.ofReal ((d : ℝ) + 1) * ENNReal.ofReal (C1 * (ε ^ d)⁻¹ * ε⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc (d : ℝ≥0∞) * (ENNReal.ofReal (C1 * (ε ^ d)⁻¹ * ε⁻¹) * ∫⁻ y in Q, ‖g y - m‖ₑ)
      ≤ ENNReal.ofReal ((d : ℝ) + 1) *
        (ENNReal.ofReal (C1 * (ε ^ d)⁻¹ * ε⁻¹) * ∫⁻ y in Q, ‖g y - m‖ₑ) := mul_le_mul' h1 le_rfl
    _ = _ := by rw [h2]; ring

/-! ## Smoothness of the mollification on `U` -/

/-- A function in `L^p(U + r □₀)` is integrable there if `U` is bounded. -/
theorem integrableOn_cubeThickening_of_memLp {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (r : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cubeThickening U r))) :
    IntegrableOn g (cubeThickening U r) := by
  have : IsFiniteMeasure (volume.restrict (cubeThickening U r)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isBounded_cubeThickening hUb r).measure_lt_top⟩
  exact hg.integrable hp

/-- For `x ∈ U` the closed `ε`-ball around `x` lies in `U + 3ε □₀`. -/
theorem euclideanNorm_le_mem_cubeThickening {U : Set (Vec d)} {ε : ℝ} (hε : 0 < ε) {x : Vec d}
    (hx : x ∈ U) : ∀ y, euclideanNorm (y - x) ≤ ε → y ∈ cubeThickening U (3 * ε) := fun y hy =>
  ⟨x, hx, fun i => by
    have h1 : ‖(y - x) i‖ ≤ euclideanNorm (y - x) :=
      (norm_le_pi_norm (y - x) i).trans (mollifier_norm_le_euclideanNorm _)
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    linarith⟩

/-- `ζ_ε ∗ g` is smooth on `U` if `g ∈ L^p(U + 3ε □₀)`, `U` bounded. -/
theorem contDiffOn_mollifierConv_of_memLp {U : Set (Vec d)} (hUb : Bornology.IsBounded U) {ε : ℝ}
    (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cubeThickening U (3 * ε)))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mollifierConv ε g) U := fun _ hx =>
  (contDiffAt_mollifierConv_of_locallyIntegrableOn hε (isOpen_cubeThickening U (3 * ε))
    (integrableOn_cubeThickening_of_memLp hUb _ hp hg).locallyIntegrableOn
    (euclideanNorm_le_mem_cubeThickening hε hx)).contDiffWithinAt

/-- `ζ_ε ∗ g` is measurable on `U`. -/
theorem aestronglyMeasurable_mollifierConv {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cubeThickening U (3 * ε)))) :
    AEStronglyMeasurable (mollifierConv ε g) (volume.restrict U) :=
  (contDiffOn_mollifierConv_of_memLp hUb hε hp hg).continuousOn.aestronglyMeasurable
    hU.measurableSet

/-- `|∇(ζ_ε ∗ g)|` is measurable on `U`. -/
theorem aestronglyMeasurable_euclideanNorm_gradient_mollifierConv {U : Set (Vec d)}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : Vec d → ℝ} (hg : MemLp g p (volume.restrict (cubeThickening U (3 * ε)))) :
    AEStronglyMeasurable (fun x => euclideanNorm (gradient (mollifierConv ε g) x))
      (volume.restrict U) := by
  have hfd := (contDiffOn_mollifierConv_of_memLp hUb hε hp hg).continuousOn_fderiv_of_isOpen hU
    (by exact_mod_cast le_top)
  have hc : ContinuousOn (fun x => gradient (mollifierConv ε g) x) U :=
    continuousOn_pi.2 fun i => hfd.clm_apply continuousOn_const
  exact (mollifier_continuous_euclideanNorm.comp_continuousOn hc).aestronglyMeasurable
    hU.measurableSet

/-! ## The exponent `2p / (p - 2)` -/

theorem dualExponent_top : dualExponent (⊤ : ℝ≥0∞) = 2 := by simp [dualExponent]

theorem dualExponent_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    dualExponent p = 2 * p.toReal / (p.toReal - 2) := by simp [dualExponent, hp]

theorem two_lt_toReal {p : ℝ≥0∞} (hp : 2 < p) (hpt : p ≠ ⊤) : 2 < p.toReal := by
  simpa using ENNReal.toReal_strict_mono hpt hp

/-- `(p - 2) / (2p) = 1/2 - 1/p`. -/
theorem one_div_dualExponent {p : ℝ≥0∞} (hp : 2 < p) :
    1 / dualExponent p = 1 / 2 - 1 / p.toReal := by
  by_cases hpt : p = ⊤
  · subst hpt
    simp [dualExponent]
  · have hP := two_lt_toReal hp hpt
    have h1 : p.toReal - 2 ≠ 0 := by linarith
    have h2 : p.toReal ≠ 0 := by linarith
    rw [dualExponent_of_ne_top hpt, one_div_div]
    field_simp

theorem dualExponent_pos {p : ℝ≥0∞} (hp : 2 < p) : 0 < dualExponent p := by
  by_cases hpt : p = ⊤
  · subst hpt
    simp [dualExponent]
  · have hP := two_lt_toReal hp hpt
    rw [dualExponent_of_ne_top hpt]
    exact div_pos (by linarith) (by linarith)

/-! ## The lattice norm -/

theorem cubeMeanL2_eq_zero_of_latticeLqNorm_eq_zero {U : Set (Vec d)} {ε : ℝ} (hε : 0 < ε)
    {r : ℝ} (hr : 0 < r) {A : Vec d → ℝ≥0∞}
    (h : latticeLqNorm ε (cubeThickening U ε) r A = 0) (z : LatticePieceIndex d U ε) :
    A (ε • latticeShift z.1) = 0 := by
  unfold latticeLqNorm at h
  have h1 : ENNReal.ofReal (ε ^ d) * ∑' z : LatticePieceIndex d U ε,
      A (ε • latticeShift z.1) ^ r = 0 := by
    rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd h2 (not_lt.2 (by positivity))
  have h2 := (mul_eq_zero.1 h1).resolve_left (ENNReal.ofReal_pos.2 (pow_pos hε d)).ne'
  have h3 := (ENNReal.tsum_eq_zero.1 h2) z
  rcases ENNReal.rpow_eq_zero_iff.1 h3 with ⟨h4, _⟩ | ⟨_, h5⟩
  · exact h4
  · exact absurd h5 (not_lt.2 hr.le)

theorem cubeMeanL2_ne_top_of_latticeLqNorm_ne_top {U : Set (Vec d)} {ε : ℝ} (hε : 0 < ε)
    {r : ℝ} (hr : 0 < r) {A : Vec d → ℝ≥0∞}
    (h : latticeLqNorm ε (cubeThickening U ε) r A ≠ ⊤) (z : LatticePieceIndex d U ε) :
    A (ε • latticeShift z.1) ≠ ⊤ := by
  unfold latticeLqNorm at h
  have h1 : ENNReal.ofReal (ε ^ d) * ∑' z : LatticePieceIndex d U ε,
      A (ε • latticeShift z.1) ^ r ≠ ⊤ := fun h0 =>
    h (by rw [h0]; exact ENNReal.top_rpow_of_pos (by positivity))
  have h2 : ∑' z : LatticePieceIndex d U ε, A (ε • latticeShift z.1) ^ r ≠ ⊤ := fun h0 =>
    h1 (by rw [h0]; exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (pow_pos hε d)).ne')
  have h3 := ENNReal.ne_top_of_tsum_ne_top h2 z
  intro h4
  exact h3 (by rw [h4]; exact ENNReal.top_rpow_of_pos hr)

/-- Pulling a constant out of an `ℓ^r` norm. -/
theorem tsum_rpow_mul_rpow_inv {ι : Type*} (c : ℝ≥0∞) (A : ι → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (∑' i, (c * A i) ^ r) ^ (1 / r) = c * (∑' i, A i ^ r) ^ (1 / r) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-! ## Hölder's inequality over the pieces -/

/-- **The estimate of the print for one pair of exponents**: if `|H| ≤ κ e_n` on the piece
`U ∩ (z + (ε/2) □₀)`, `n = (ε/2)^{-1} z`, then
`‖f H‖_{L²(U)} ≤ κ 3^{d/r} (∑_{z'} ‖f‖_{L²(z' + 2ε □₀)}^r)^{1/r} 5^{d/p} B`, `r = 2p/(p-2)`,
if `(∑_n e_n^p)^{1/p} ≤ 5^{d/p} B` (`sup e_n ≤ B` if `p = ∞`). -/
theorem eLpNorm_mul_le_of_pieces {U : Set (Vec d)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ≥0∞} (hp : 2 < p) (f H : Vec d → ℝ)
    (hfH : AEStronglyMeasurable (fun x => f x * H x) (volume.restrict U)) (κ : ℝ≥0∞)
    (e : LatticePieceIndex d U (ε / 2) → ℝ≥0∞) (B : ℝ≥0∞)
    (hH : ∀ n : LatticePieceIndex d U (ε / 2),
      ∀ x ∈ U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2), ‖H x‖ₑ ≤ κ * e n)
    (hfin : ∀ n, κ * e n ≠ ⊤) (hBtop : p = ⊤ → ∀ n, e n ≤ B)
    (hBfin : p ≠ ⊤ → ∑' n, e n ^ p.toReal ≤ ((5 ^ d : ℕ) : ℝ≥0∞) * B ^ p.toReal) :
    eLpNorm (fun x => f x * H x) 2 (volume.restrict U) ≤
      κ * ((3 ^ d : ℕ) : ℝ≥0∞) ^ (1 / dualExponent p) *
        (∑' z : LatticePieceIndex d U ε,
          eLpNorm f 2 (volume.restrict (cube (ε • latticeShift z.1) (2 * ε))) ^
            dualExponent p) ^ (1 / dualExponent p) *
        ((5 ^ d : ℕ) : ℝ≥0∞) ^ (1 / p.toReal) * B := by
  obtain ⟨φ, hφ1, hφ2⟩ := exists_piece_map hU hε
  set a : LatticePieceIndex d U ε → ℝ≥0∞ := fun z =>
    eLpNorm f 2 (volume.restrict (cube (ε • latticeShift z.1) (2 * ε))) with ha
  have hA : eLpNorm (fun x => f x * H x) 2 (volume.restrict U) ^ (2 : ℝ) ≤
      ∑' n : LatticePieceIndex d U (ε / 2), (κ * e n) ^ (2 : ℝ) * a (φ n) ^ (2 : ℝ) := by
    have h0 := eLpNorm_toReal_rpow_eq_lintegral (μ := volume.restrict U) (p := 2) (by norm_num)
      hfH
    simp only [ENNReal.toReal_ofNat] at h0
    rw [h0]
    refine (lintegral_le_tsum_lintegral_cubes (half_pos hε) U _).trans ?_
    refine ENNReal.tsum_le_tsum fun n => ?_
    have hW : MeasurableSet (U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2)) :=
      hU.measurableSet.inter (measurableSet_cube_eq _ _)
    calc ∫⁻ x in U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2), ‖f x * H x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2),
            (κ * e n) ^ (2 : ℝ) * ‖f x‖ₑ ^ (2 : ℝ) := by
          refine setLIntegral_mono' hW fun x hx => ?_
          rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]
          gcongr
          exact hH n x hx
      _ = (κ * e n) ^ (2 : ℝ) *
            ∫⁻ x in U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2), ‖f x‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hfin n))
      _ ≤ (κ * e n) ^ (2 : ℝ) *
            ∫⁻ x in cube (ε • latticeShift (φ n).1) (2 * ε), ‖f x‖ₑ ^ (2 : ℝ) :=
          mul_le_mul' le_rfl (lintegral_mono_set fun y hy => hφ1 n y hy)
      _ ≤ (κ * e n) ^ (2 : ℝ) * a (φ n) ^ (2 : ℝ) :=
          mul_le_mul' le_rfl (lintegral_enorm_rpow_two_le _ _)
  have hr0 := dualExponent_pos hp
  by_cases hpt : p = ⊤
  · subst hpt
    have hr : dualExponent (⊤ : ℝ≥0∞) = 2 := dualExponent_top
    rw [hr, ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]
    have hsum : ∑' n : LatticePieceIndex d U (ε / 2), (κ * e n) ^ (2 : ℝ) * a (φ n) ^ (2 : ℝ) ≤
        (κ * B) ^ (2 : ℝ) * (((3 ^ d : ℕ) : ℝ≥0∞) * ∑' z, a z ^ (2 : ℝ)) := by
      calc _ ≤ ∑' n : LatticePieceIndex d U (ε / 2), (κ * B) ^ (2 : ℝ) * a (φ n) ^ (2 : ℝ) := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            gcongr
            exact hBtop rfl n
        _ = (κ * B) ^ (2 : ℝ) * ∑' n : LatticePieceIndex d U (ε / 2), a (φ n) ^ (2 : ℝ) :=
            ENNReal.tsum_mul_left
        _ ≤ _ := mul_le_mul' le_rfl (tsum_comp_le_mul_tsum φ (3 ^ d) hφ2
            (fun z => a z ^ (2 : ℝ)))
    have key : eLpNorm (fun x => f x * H x) 2 (volume.restrict U) ^ (2 : ℝ) ≤
        (κ * ((3 ^ d : ℕ) : ℝ≥0∞) ^ (1 / 2 : ℝ) * (∑' z, a z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * B) ^
          (2 : ℝ) := by
      refine (hA.trans hsum).trans (le_of_eq ?_)
      set X3 := ((3 ^ d : ℕ) : ℝ≥0∞) ^ (1 / 2 : ℝ) with hX3
      set Y := (∑' z, a z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) with hY
      have h3 : X3 ^ (2 : ℝ) = ((3 ^ d : ℕ) : ℝ≥0∞) := by
        rw [hX3, ← ENNReal.rpow_mul]
        norm_num
      have h4 : Y ^ (2 : ℝ) = ∑' z, a z ^ (2 : ℝ) := by
        rw [hY, ← ENNReal.rpow_mul]
        norm_num
      have h5 : κ * X3 * Y * B = (κ * B) * (X3 * Y) := by ring
      rw [h5, ENNReal.mul_rpow_of_nonneg (κ * B) (X3 * Y) (by norm_num),
        ENNReal.mul_rpow_of_nonneg X3 Y (by norm_num), h3, h4]
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 key
  · have hP := two_lt_toReal hp hpt
    have hP0 : p.toReal ≠ 0 := by linarith
    have hP20 : p.toReal - 2 ≠ 0 := by linarith
    have hr := dualExponent_of_ne_top hpt
    set P := p.toReal with hPdef
    set s := P / (P - 2) with hs
    set t := P / 2 with ht
    have hs1 : 1 < s := by
      rw [hs, lt_div_iff₀ (by linarith)]
      linarith
    have hst : s.HolderConjugate t := by
      refine Real.holderConjugate_iff.2 ⟨hs1, ?_⟩
      rw [hs, ht]
      field_simp
      ring
    have hs0 : 0 < s := by linarith
    have ht0 : 0 < t := by rw [ht]; linarith
    have hH1 : ∑' n : LatticePieceIndex d U (ε / 2), (κ * e n) ^ (2 : ℝ) * a (φ n) ^ (2 : ℝ) ≤
        (∑' n : LatticePieceIndex d U (ε / 2), (a (φ n) ^ (2 : ℝ)) ^ s) ^ (1 / s) *
          (∑' n : LatticePieceIndex d U (ε / 2), ((κ * e n) ^ (2 : ℝ)) ^ t) ^ (1 / t) := by
      calc _ = ∑' n : LatticePieceIndex d U (ε / 2), a (φ n) ^ (2 : ℝ) * (κ * e n) ^ (2 : ℝ) :=
            tsum_congr fun n => mul_comm _ _
        _ ≤ _ := tsum_mul_le_rpow_mul_rpow _ _ hst
    have hx : ∀ n : LatticePieceIndex d U (ε / 2),
        (a (φ n) ^ (2 : ℝ)) ^ s = a (φ n) ^ dualExponent p := fun n => by
      rw [← ENNReal.rpow_mul, hr, hs]
      congr 1
      ring
    have hy : ∀ n : LatticePieceIndex d U (ε / 2),
        ((κ * e n) ^ (2 : ℝ)) ^ t = κ ^ P * e n ^ P := fun n => by
      rw [← ENNReal.rpow_mul, show 2 * t = P by rw [ht]; ring,
        ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    have hxs : ∑' n : LatticePieceIndex d U (ε / 2), (a (φ n) ^ (2 : ℝ)) ^ s ≤
        ((3 ^ d : ℕ) : ℝ≥0∞) * ∑' z, a z ^ dualExponent p := by
      simp_rw [hx]
      exact tsum_comp_le_mul_tsum φ (3 ^ d) hφ2 (fun z => a z ^ dualExponent p)
    have hys : ∑' n : LatticePieceIndex d U (ε / 2), ((κ * e n) ^ (2 : ℝ)) ^ t ≤
        κ ^ P * (((5 ^ d : ℕ) : ℝ≥0∞) * B ^ P) := by
      simp_rw [hy]
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (hBfin hpt)
    have h1P : 0 ≤ 1 / P := by positivity
    have hr1 : 0 < 1 / dualExponent p := by positivity
    have e1 : 1 / s = 1 / dualExponent p * 2 := by
      rw [hr, hs]
      field_simp
    have e2 : 1 / t = 1 / P * 2 := by
      rw [ht]
      field_simp
    have hX : (((3 ^ d : ℕ) : ℝ≥0∞) * ∑' z, a z ^ dualExponent p) ^ (1 / s) =
        (((3 ^ d : ℕ) : ℝ≥0∞) ^ (1 / dualExponent p) *
          (∑' z, a z ^ dualExponent p) ^ (1 / dualExponent p)) ^ (2 : ℝ) := by
      rw [e1, ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hr1.le]
    have hY : (κ ^ P * (((5 ^ d : ℕ) : ℝ≥0∞) * B ^ P)) ^ (1 / t) =
        (κ * (((5 ^ d : ℕ) : ℝ≥0∞) ^ (1 / P) * B)) ^ (2 : ℝ) := by
      rw [e2, ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ h1P,
        ENNReal.mul_rpow_of_nonneg _ _ h1P, ← ENNReal.rpow_mul κ, mul_one_div_cancel hP0,
        ENNReal.rpow_one, ← ENNReal.rpow_mul B, mul_one_div_cancel hP0, ENNReal.rpow_one]
    have key : eLpNorm (fun x => f x * H x) 2 (volume.restrict U) ^ (2 : ℝ) ≤
        (κ * ((3 ^ d : ℕ) : ℝ≥0∞) ^ (1 / dualExponent p) *
          (∑' z, a z ^ dualExponent p) ^ (1 / dualExponent p) *
          ((5 ^ d : ℕ) : ℝ≥0∞) ^ (1 / P) * B) ^ (2 : ℝ) := by
      refine (hA.trans (hH1.trans (mul_le_mul' (ENNReal.rpow_le_rpow hxs (by positivity))
        (ENNReal.rpow_le_rpow hys (by positivity))))).trans (le_of_eq ?_)
      rw [hX, hY, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 key

/-- If the bound `B` vanishes, so do the pieces. -/
theorem piece_eq_zero_of_eq_zero {p : ℝ≥0∞} (hp : 2 < p) {ι : Type*} (e : ι → ℝ≥0∞) (B : ℝ≥0∞)
    (hB0 : B = 0) (hBtop : p = ⊤ → ∀ n, e n ≤ B)
    (hBfin : p ≠ ⊤ → ∑' n, e n ^ p.toReal ≤ ((5 ^ d : ℕ) : ℝ≥0∞) * B ^ p.toReal) (n : ι) :
    e n = 0 := by
  by_cases hpt : p = ⊤
  · exact le_antisymm ((hBtop hpt n).trans hB0.le) bot_le
  · have hP := two_lt_toReal hp hpt
    have h1 : e n ^ p.toReal ≤ 0 := by
      refine (ENNReal.le_tsum n).trans ((hBfin hpt).trans ?_)
      rw [hB0, ENNReal.zero_rpow_of_pos (by linarith), mul_zero]
    rcases ENNReal.rpow_eq_zero_iff.1 (le_antisymm h1 bot_le) with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h (not_lt.2 (by linarith))

/-- **Hölder's inequality over the pieces, in the form of the lattice norm of Lemma 6.9.** -/
theorem eLpNorm_mul_le_latticeLqNorm {U : Set (Vec d)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ≥0∞} (hp : 2 < p) (f H : Vec d → ℝ)
    (hHm : AEStronglyMeasurable H (volume.restrict U)) (κ : ℝ≥0∞)
    (e : LatticePieceIndex d U (ε / 2) → ℝ≥0∞) (B : ℝ≥0∞)
    (hH : ∀ n : LatticePieceIndex d U (ε / 2),
      ∀ x ∈ U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2), ‖H x‖ₑ ≤ κ * e n)
    (hfin : ∀ n, κ * e n ≠ ⊤) (hBtop : p = ⊤ → ∀ n, e n ≤ B)
    (hBfin : p ≠ ⊤ → ∑' n, e n ^ p.toReal ≤ ((5 ^ d : ℕ) : ℝ≥0∞) * B ^ p.toReal) {c : ℝ}
    (hc : κ * ENNReal.ofReal ((2 * ε) ^ d) ^ (1 / 2 : ℝ) *
        ((3 ^ d : ℕ) : ℝ≥0∞) ^ (1 / dualExponent p) * ((5 ^ d : ℕ) : ℝ≥0∞) ^ (1 / p.toReal) =
      ENNReal.ofReal c * ENNReal.ofReal (ε ^ d) ^ (1 / dualExponent p))
    (hroute : latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) ≠ ⊤ ∨
      B = 0) :
    eLpNorm (fun x => f x * H x) 2 (volume.restrict U) ≤
      ENNReal.ofReal c * latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) *
        B := by
  have hr0 := dualExponent_pos hp
  have hr1 : 0 < 1 / dualExponent p := by positivity
  have hfH : AEStronglyMeasurable (fun x => f x * H x) (volume.restrict U) := by
    rcases hroute with hΛ | hB0
    · have hfin' : ∀ z : LatticePieceIndex d U ε,
          eLpNorm f 2 (volume.restrict (cube (ε • latticeShift z.1) (2 * ε))) ≠ ⊤ := by
        intro z
        rw [eLpNorm_cube_two_eq hε]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          ENNReal.ofReal_ne_top) (cubeMeanL2_ne_top_of_latticeLqNorm_ne_top hε hr0 hΛ z)
      exact (aestronglyMeasurable_of_eLpNorm_cubes_ne_top hε hfin').mul hHm
    · have hH0 : H =ᵐ[volume.restrict U] 0 := by
        refine ae_eq_zero_of_forall_piece hU hε fun n x hx => ?_
        have h1 := hH n x hx
        rw [piece_eq_zero_of_eq_zero hp e B hB0 hBtop hBfin n, mul_zero, nonpos_iff_eq_zero,
          enorm_eq_zero] at h1
        exact h1
      refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
      filter_upwards [hH0] with x hx
      simp only [Pi.zero_apply] at hx
      simp [hx]
  have h1 := eLpNorm_mul_le_of_pieces hU hε hp f H hfH κ e B hH hfin hBtop hBfin
  refine h1.trans (le_of_eq ?_)
  have ha : ∀ z : LatticePieceIndex d U ε,
      eLpNorm f 2 (volume.restrict (cube (ε • latticeShift z.1) (2 * ε))) =
        ENNReal.ofReal ((2 * ε) ^ d) ^ (1 / 2 : ℝ) * cubeMeanL2 ε f (ε • latticeShift z.1) :=
    fun z => eLpNorm_cube_two_eq hε f _
  have hsum : (∑' z : LatticePieceIndex d U ε,
      eLpNorm f 2 (volume.restrict (cube (ε • latticeShift z.1) (2 * ε))) ^ dualExponent p) ^
        (1 / dualExponent p) =
      ENNReal.ofReal ((2 * ε) ^ d) ^ (1 / 2 : ℝ) *
        (∑' z : LatticePieceIndex d U ε,
          cubeMeanL2 ε f (ε • latticeShift z.1) ^ dualExponent p) ^ (1 / dualExponent p) := by
    simp_rw [ha]
    exact tsum_rpow_mul_rpow_inv _ _ hr0
  have hΛ : latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) =
      ENNReal.ofReal (ε ^ d) ^ (1 / dualExponent p) *
        (∑' z : LatticePieceIndex d U ε,
          cubeMeanL2 ε f (ε • latticeShift z.1) ^ dualExponent p) ^ (1 / dualExponent p) := by
    unfold latticeLqNorm
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr1.le]
  rw [hsum, hΛ]
  calc _ = (κ * ENNReal.ofReal ((2 * ε) ^ d) ^ (1 / 2 : ℝ) *
        ((3 ^ d : ℕ) : ℝ≥0∞) ^ (1 / dualExponent p) * ((5 ^ d : ℕ) : ℝ≥0∞) ^ (1 / p.toReal)) *
        (∑' z : LatticePieceIndex d U ε,
          cubeMeanL2 ε f (ε • latticeShift z.1) ^ dualExponent p) ^ (1 / dualExponent p) * B := by
        ring
    _ = _ := by
        rw [hc]
        ring

/-! ## The constants -/

/-- The powers of `ε` and the numerical constants in the pointwise bound. -/
theorem const_identity {K : ℝ} (hK : 0 < K) {θ r : ℝ} (hr : 1 / r = 1 / 2 - θ) {ε : ℝ}
    (hε : 0 < ε) :
    ENNReal.ofReal (K * (ε ^ d)⁻¹) * ENNReal.ofReal ((5 * (ε / 2)) ^ d) ^ (1 - θ) *
        ENNReal.ofReal ((2 * ε) ^ d) ^ (1 / 2 : ℝ) * ((3 ^ d : ℕ) : ℝ≥0∞) ^ (1 / r) *
        ((5 ^ d : ℕ) : ℝ≥0∞) ^ θ =
      ENNReal.ofReal (K * ((5 / 2 : ℝ) ^ d) ^ (1 - θ) * ((3 : ℝ) ^ d) ^ (1 / r) *
        ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ((5 : ℝ) ^ d) ^ θ) * ENNReal.ofReal (ε ^ d) ^ (1 / r) := by
  have hu : 0 < ε ^ d := pow_pos hε d
  have e3 : ((3 ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have e5 : ((5 ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((5 : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have h1 : (5 * (ε / 2)) ^ d = (5 / 2 : ℝ) ^ d * ε ^ d := by
    rw [← mul_pow]
    congr 1
    ring
  have h2 : (2 * ε) ^ d = (2 : ℝ) ^ d * ε ^ d := mul_pow _ _ _
  have p1 : 0 < (5 / 2 : ℝ) ^ d * ε ^ d := by positivity
  have p2 : 0 < (2 : ℝ) ^ d * ε ^ d := by positivity
  have p3 : 0 < (3 : ℝ) ^ d := by positivity
  have p5 : 0 < (5 : ℝ) ^ d := by positivity
  rw [e3, e5, h1, h2, ENNReal.ofReal_rpow_of_pos p1, ENNReal.ofReal_rpow_of_pos p2,
    ENNReal.ofReal_rpow_of_pos p3, ENNReal.ofReal_rpow_of_pos p5,
    ENNReal.ofReal_rpow_of_pos hu]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have key : (ε ^ d)⁻¹ * (ε ^ d) ^ (1 - θ) * (ε ^ d) ^ (1 / 2 : ℝ) = (ε ^ d) ^ (1 / r) := by
    rw [hr, ← Real.rpow_neg_one, ← Real.rpow_add hu, ← Real.rpow_add hu]
    congr 1
    ring
  calc _ = (K * ((5 / 2 : ℝ) ^ d) ^ (1 - θ) * ((3 : ℝ) ^ d) ^ (1 / r) *
        ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ((5 : ℝ) ^ d) ^ θ) *
        ((ε ^ d)⁻¹ * (ε ^ d) ^ (1 - θ) * (ε ^ d) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [key]

/-! ## The Poincaré inequality on the pieces -/

/-- The bounds for `e_n = ‖g - (g)_{Q_n}‖_{L^p(Q_n)}`, `Q_n = z_n + 5 (ε/2) □₀`. -/
theorem exists_poincare_pieces {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)) (ε : ℝ), 0 < ε → ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) →
      (p = ⊤ → ∀ n : LatticePieceIndex d U (ε / 2),
        eLpNorm (fun x => g x - ⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y) p
            (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) ≤
          ENNReal.ofReal (C * (5 * (ε / 2)) ^ α) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg) ∧
      (p ≠ ⊤ → ∑' n : LatticePieceIndex d U (ε / 2),
        eLpNorm (fun x => g x - ⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y) p
            (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) ^ p.toReal ≤
          ((5 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (C * (5 * (ε / 2)) ^ α) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg) ^ p.toReal) := by
  by_cases hpt : p = ⊤
  · subst hpt
    obtain ⟨CP, hCP0, hCP⟩ := exists_eLpNorm_sub_setAverage_cube_le (d := d) (α := α) (p := ⊤)
      hp hα0 hα1
    refine ⟨CP, hCP0, fun U ε hε g Dg hg hDg => ⟨fun _ n => ?_, fun h => absurd rfl h⟩⟩
    have hQV : cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) ⊆ cubeThickening U (3 * ε) := by
      have h := cube_subset_cubeThickening_add (z := (ε / 2) • latticeShift n.1) (r := ε / 2) n.2
        (5 * (ε / 2))
      have e : ε / 2 + 5 * (ε / 2) = 3 * ε := by ring
      rwa [e] at h
    have hgQ := hg.mono_measure (Measure.restrict_mono hQV le_rfl)
    have h2 := hCP ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) (by positivity) g Dg hgQ
      (fun h => (hDg h).mono hQV)
    exact h2.trans (mul_le_mul' le_rfl (sobolevSeminorm_mono (α := α) (p := ⊤) hQV g Dg))
  · obtain ⟨CT, hCT0, hCT⟩ := tsum_eLpNorm_sub_setAverage_cube_rpow_le (d := d) (α := α) hp hpt
      hα0 hα1
    have hpt1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    have hpt0 : 0 < p.toReal := by linarith
    refine ⟨CT, hCT0, fun U ε hε g Dg hg hDg => ⟨fun h => absurd h hpt, fun _ => ?_⟩⟩
    have hQV : ∀ n : {n : LatticeIndex d // (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)},
        cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) ⊆ cubeThickening U (3 * ε) := by
      intro n
      have h := cube_subset_cubeThickening_add (z := (ε / 2) • latticeShift n.1) (r := ε / 2) n.2
        (5 * (ε / 2))
      have e : ε / 2 + 5 * (ε / 2) = 3 * ε := by ring
      rwa [e] at h
    have h3 := hCT (ε / 2) 5 (half_pos hε) (by norm_num)
      {n : LatticeIndex d | (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)}
      (cubeThickening U (3 * ε)) hQV g Dg hg hDg
    have h5 : ⌈(5 : ℝ)⌉₊ = 5 := by norm_num
    rw [h5] at h3
    refine h3.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpt0.le,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hpt0.le]
    ring

/-! ## The first bound (6.33) -/

theorem exists_eLpNorm_mul_mollifierConv_le {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ f g : Vec d → ℝ,
      eLpNorm (fun x => f x * mollifierConv ε g x) 2 (volume.restrict U) ≤
        ENNReal.ofReal C *
          latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) *
          eLpNorm g p (volume.restrict (cubeThickening U (3 * ε))) := by
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp.le
  have hK0 : 0 < (∫ y : Vec d, standardMollifierProfile y)⁻¹ :=
    inv_pos.2 integral_standardMollifierProfile_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (∫ y : Vec d, standardMollifierProfile y)⁻¹ := ⟨_, rfl⟩
  rw [← hK] at hK0
  obtain ⟨hθ0, hθ1⟩ := one_div_toReal_mem hp1
  have hr0 : 0 < dualExponent p := dualExponent_pos hp
  have hr1 : 1 / dualExponent p = 1 / 2 - 1 / p.toReal := one_div_dualExponent hp
  refine ⟨K * ((5 / 2 : ℝ) ^ d) ^ (1 - 1 / p.toReal) * ((3 : ℝ) ^ d) ^ (1 / dualExponent p) *
    ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ((5 : ℝ) ^ d) ^ (1 / p.toReal), by positivity, ?_⟩
  intro U hU hUb ε hε f g
  have hδ : 0 < ε / 2 := half_pos hε
  have hC0 : (ENNReal.ofReal (K * ((5 / 2 : ℝ) ^ d) ^ (1 - 1 / p.toReal) *
      ((3 : ℝ) ^ d) ^ (1 / dualExponent p) * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) *
      ((5 : ℝ) ^ d) ^ (1 / p.toReal))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  by_cases hG : eLpNorm g p (volume.restrict (cubeThickening U (3 * ε))) = ⊤
  · by_cases hΛ0 : latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) = 0
    · have hf0 : f =ᵐ[volume.restrict U] 0 :=
        ae_eq_zero_of_eLpNorm_cubes_eq_zero hε fun z => by
          rw [eLpNorm_cube_two_eq hε,
            cubeMeanL2_eq_zero_of_latticeLqNorm_eq_zero hε hr0 hΛ0 z, mul_zero]
      have h0 : (fun x => f x * mollifierConv ε g x) =ᵐ[volume.restrict U] 0 := by
        filter_upwards [hf0] with x hx
        simp only [Pi.zero_apply] at hx
        simp [hx]
      rw [eLpNorm_congr_ae h0, eLpNorm_zero]
      exact bot_le
    · rw [hG, ENNReal.mul_top (mul_ne_zero hC0 hΛ0)]
      exact le_top
  · have hg : MemLp g p (volume.restrict (cubeThickening U (3 * ε))) :=
      lt_top_iff_ne_top.2 hG
    by_cases htriv : ENNReal.ofReal (K * ((5 / 2 : ℝ) ^ d) ^ (1 - 1 / p.toReal) *
        ((3 : ℝ) ^ d) ^ (1 / dualExponent p) * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) *
        ((5 : ℝ) ^ d) ^ (1 / p.toReal)) *
        latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) *
        eLpNorm g p (volume.restrict (cubeThickening U (3 * ε))) = ⊤
    · rw [htriv]
      exact le_top
    have hroute : latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) ≠ ⊤ ∨
        eLpNorm g p (volume.restrict (cubeThickening U (3 * ε))) = 0 := by
      by_cases hΛ : latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) = ⊤
      · right
        by_contra hG0
        exact htriv (by rw [hΛ, ENNReal.mul_top hC0, ENNReal.top_mul hG0])
      · exact Or.inl hΛ
    have hQV : ∀ n : LatticePieceIndex d U (ε / 2),
        cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) ⊆ cubeThickening U (3 * ε) := by
      intro n
      have h := cube_subset_cubeThickening_add (z := (ε / 2) • latticeShift n.1) (r := ε / 2) n.2
        (5 * (ε / 2))
      have e : ε / 2 + 5 * (ε / 2) = 3 * ε := by ring
      rwa [e] at h
    have hvol : ∀ n : LatticePieceIndex d U (ε / 2),
        volume (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2))) =
          ENNReal.ofReal ((5 * (ε / 2)) ^ d) := fun n => by
      rw [volume_cube_eq_ofReal_pow, ENNReal.ofReal_pow (by positivity)]
    have hcub : ∀ n : LatticePieceIndex d U (ε / 2),
        eLpNorm g p (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) ≤
          eLpNorm g p (volume.restrict (cubeThickening U (3 * ε))) := fun n =>
      eLpNorm_mono_measure _ (Measure.restrict_mono (hQV n) le_rfl)
    have hfin : ∀ n : LatticePieceIndex d U (ε / 2),
        ENNReal.ofReal (K * (ε ^ d)⁻¹) * ENNReal.ofReal ((5 * (ε / 2)) ^ d) ^ (1 - 1 / p.toReal) *
          eLpNorm g p (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) ≠ ⊤ :=
      fun n => ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
        (ne_top_of_le_ne_top hG (hcub n))
    have hhp := eLpNorm_mul_le_latticeLqNorm hU hε hp f (mollifierConv ε g)
      (aestronglyMeasurable_mollifierConv hU hUb hε hp1 hg)
      (ENNReal.ofReal (K * (ε ^ d)⁻¹) * ENNReal.ofReal ((5 * (ε / 2)) ^ d) ^ (1 - 1 / p.toReal))
      (fun n => eLpNorm g p (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))))
      (eLpNorm g p (volume.restrict (cubeThickening U (3 * ε)))) ?_ hfin
      (fun _ n => hcub n) ?_
      (const_identity hK0 hr1 hε) hroute
    · exact hhp
    · intro n x hx
      have hgQ : MemLp g p (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) :=
        hg.mono_measure (Measure.restrict_mono (hQV n) le_rfl)
      have h1 := enorm_mollifierConv_le hε
        (measurableSet_cube_eq ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))
        (fun y hy => mem_cube_five_of_mem_ball hx.2 hy) g
      rw [← hK] at h1
      have h2 := lintegral_enorm_le_eLpNorm_mul (volume_cube_lt_top _ _).ne hp1
        hgQ.aestronglyMeasurable
      rw [hvol n] at h2
      calc _ ≤ _ := h1
        _ ≤ ENNReal.ofReal (K * (ε ^ d)⁻¹) * (eLpNorm g p
            (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) *
              ENNReal.ofReal ((5 * (ε / 2)) ^ d) ^ (1 - 1 / p.toReal)) := mul_le_mul' le_rfl h2
        _ = _ := by ring
    · intro hpt
      have hpt0 : 0 < p.toReal := by
        have := two_lt_toReal hp hpt
        linarith
      have h3 := tsum_eLpNorm_restrict_rpow_le hδ 5
        (S := {n : LatticeIndex d | (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)})
        (V := cubeThickening U (3 * ε))
        (fun n => cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))
        (fun n => Set.subset_inter Set.Subset.rfl (hQV n)) hpt0 hg.aestronglyMeasurable
      have h5 : ⌈(5 : ℝ)⌉₊ = 5 := by norm_num
      rw [h5] at h3
      exact h3

/-! ## The second bound (6.34) -/

theorem exists_eLpNorm_mul_gradient_mollifierConv_le {p : ℝ≥0∞} (hp : 2 < p) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ (f g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) →
      eLpNorm (fun x => f x * euclideanNorm (gradient (mollifierConv ε g) x)) 2
          (volume.restrict U) ≤
        ENNReal.ofReal (C * ε ^ (α - 1)) *
          latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) *
          sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp.le
  obtain ⟨C1, hC1, hC1b⟩ := exists_enorm_euclideanNorm_gradient_mollifierConv_le (d := d)
  obtain ⟨CP, hCP0, hCP⟩ := exists_poincare_pieces (d := d) (α := α) (p := p) hp1 hα0 hα1
  obtain ⟨hθ0, hθ1⟩ := one_div_toReal_mem hp1
  have hr0 : 0 < dualExponent p := dualExponent_pos hp
  have hr1 : 1 / dualExponent p = 1 / 2 - 1 / p.toReal := one_div_dualExponent hp
  refine ⟨C1 * ((5 / 2 : ℝ) ^ d) ^ (1 - 1 / p.toReal) * ((3 : ℝ) ^ d) ^ (1 / dualExponent p) *
    ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ((5 : ℝ) ^ d) ^ (1 / p.toReal) * (CP * (5 / 2 : ℝ) ^ α),
    by positivity, ?_⟩
  intro U hU hUb ε hε f g Dg hg hDg
  have hδ : 0 < ε / 2 := half_pos hε
  have hC0 : ENNReal.ofReal ((C1 * ((5 / 2 : ℝ) ^ d) ^ (1 - 1 / p.toReal) *
      ((3 : ℝ) ^ d) ^ (1 / dualExponent p) * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) *
      ((5 : ℝ) ^ d) ^ (1 / p.toReal) * (CP * (5 / 2 : ℝ) ^ α)) * ε ^ (α - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  by_cases htriv : ENNReal.ofReal ((C1 * ((5 / 2 : ℝ) ^ d) ^ (1 - 1 / p.toReal) *
      ((3 : ℝ) ^ d) ^ (1 / dualExponent p) * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) *
      ((5 : ℝ) ^ d) ^ (1 / p.toReal) * (CP * (5 / 2 : ℝ) ^ α)) * ε ^ (α - 1)) *
      latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) *
      sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg = ⊤
  · rw [htriv]
    exact le_top
  obtain ⟨hBtop, hBfin⟩ := hCP U ε hε g Dg hg hDg
  have hroute : latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) ≠ ⊤ ∨
      ENNReal.ofReal (CP * (5 * (ε / 2)) ^ α) *
        sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg = 0 := by
    by_cases hΛ : latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) = ⊤
    · right
      have hS0 : sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg = 0 := by
        by_contra hS
        exact htriv (by rw [hΛ, ENNReal.mul_top hC0, ENNReal.top_mul hS])
      rw [hS0, mul_zero]
    · exact Or.inl hΛ
  have hQV : ∀ n : LatticePieceIndex d U (ε / 2),
      cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) ⊆ cubeThickening U (3 * ε) := by
    intro n
    have h := cube_subset_cubeThickening_add (z := (ε / 2) • latticeShift n.1) (r := ε / 2) n.2
      (5 * (ε / 2))
    have e : ε / 2 + 5 * (ε / 2) = 3 * ε := by ring
    rwa [e] at h
  have hvol : ∀ n : LatticePieceIndex d U (ε / 2),
      volume (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2))) =
        ENNReal.ofReal ((5 * (ε / 2)) ^ d) := fun n => by
    rw [volume_cube_eq_ofReal_pow, ENNReal.ofReal_pow (by positivity)]
  have hgQ : ∀ n : LatticePieceIndex d U (ε / 2),
      MemLp g p (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) := fun n =>
    hg.mono_measure (Measure.restrict_mono (hQV n) le_rfl)
  have hfin : ∀ n : LatticePieceIndex d U (ε / 2),
      ENNReal.ofReal (C1 * ε⁻¹ * (ε ^ d)⁻¹) * ENNReal.ofReal ((5 * (ε / 2)) ^ d) ^
          (1 - 1 / p.toReal) *
        eLpNorm (fun x => g x - ⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y) p
          (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) ≠ ⊤ := by
    intro n
    have := isFiniteMeasure_restrict_cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2))
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
      ((hgQ n).sub (memLp_const _)).eLpNorm_lt_top.ne
  have hhp := eLpNorm_mul_le_latticeLqNorm hU hε hp f
    (fun x => euclideanNorm (gradient (mollifierConv ε g) x))
    (aestronglyMeasurable_euclideanNorm_gradient_mollifierConv hU hUb hε hp1 hg)
    (ENNReal.ofReal (C1 * ε⁻¹ * (ε ^ d)⁻¹) * ENNReal.ofReal ((5 * (ε / 2)) ^ d) ^
      (1 - 1 / p.toReal))
    (fun n => eLpNorm (fun x => g x - ⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y)
      p (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))))
    (ENNReal.ofReal (CP * (5 * (ε / 2)) ^ α) *
      sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg) ?_ hfin hBtop hBfin
    (const_identity (mul_pos hC1 (inv_pos.2 hε)) hr1 hε) hroute
  · refine hhp.trans (le_of_eq ?_)
    have hc2 : 0 ≤ C1 * ε⁻¹ * ((5 / 2 : ℝ) ^ d) ^ (1 - 1 / p.toReal) *
        ((3 : ℝ) ^ d) ^ (1 / dualExponent p) * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) *
        ((5 : ℝ) ^ d) ^ (1 / p.toReal) := by positivity
    have hreal : (C1 * ε⁻¹ * ((5 / 2 : ℝ) ^ d) ^ (1 - 1 / p.toReal) *
        ((3 : ℝ) ^ d) ^ (1 / dualExponent p) * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) *
        ((5 : ℝ) ^ d) ^ (1 / p.toReal)) * (CP * (5 * (ε / 2)) ^ α) =
        (C1 * ((5 / 2 : ℝ) ^ d) ^ (1 - 1 / p.toReal) * ((3 : ℝ) ^ d) ^ (1 / dualExponent p) *
        ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ((5 : ℝ) ^ d) ^ (1 / p.toReal) * (CP * (5 / 2 : ℝ) ^ α)) *
          ε ^ (α - 1) := by
      rw [show 5 * (ε / 2) = 5 / 2 * ε by ring, Real.mul_rpow (by norm_num) hε.le,
        Real.rpow_sub_one hε.ne']
      field_simp
    calc _ = (ENNReal.ofReal (C1 * ε⁻¹ * ((5 / 2 : ℝ) ^ d) ^ (1 - 1 / p.toReal) *
          ((3 : ℝ) ^ d) ^ (1 / dualExponent p) * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) *
          ((5 : ℝ) ^ d) ^ (1 / p.toReal)) * ENNReal.ofReal (CP * (5 * (ε / 2)) ^ α)) *
        latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) *
          sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by ring
      _ = _ := by rw [← ENNReal.ofReal_mul hc2, hreal]
  · intro n x hx
    have := isFiniteMeasure_restrict_cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2))
    have hint : IntegrableOn g (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2))) :=
      (hgQ n).integrable hp1
    have h1 := hC1b ε hε (cubeThickening U (3 * ε)) (isOpen_cubeThickening U (3 * ε)) g
      (integrableOn_cubeThickening_of_memLp hUb _ hp1 hg).locallyIntegrableOn x
      (euclideanNorm_le_mem_cubeThickening hε hx.1)
      (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))
      (measurableSet_cube_eq _ _) (fun y hy => mem_cube_five_of_mem_ball hx.2 hy) hint
      (⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y)
    rw [mul_right_comm C1 ((ε ^ d)⁻¹) ε⁻¹] at h1
    have h2 := lintegral_enorm_le_eLpNorm_mul
      (f := fun y => g y - ⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y)
      (volume_cube_lt_top _ _).ne hp1
      ((hgQ n).aestronglyMeasurable.sub aestronglyMeasurable_const)
    rw [hvol n] at h2
    calc _ ≤ _ := h1
      _ ≤ ENNReal.ofReal (C1 * ε⁻¹ * (ε ^ d)⁻¹) *
          (eLpNorm (fun x => g x - ⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y)
            p (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) *
            ENNReal.ofReal ((5 * (ε / 2)) ^ d) ^ (1 - 1 / p.toReal)) := mul_le_mul' le_rfl h2
      _ = _ := by ring

/-! ## Lemma 6.9 -/

/-- **Lemma 6.9** (6.33)-(6.34): the statement `lemma_6_9_statement`. -/
theorem lemma_6_9 : lemma_6_9_statement := by
  unfold lemma_6_9_statement
  intro d p α _ hp hα0 hα1
  obtain ⟨C1, hC1, h1⟩ := exists_eLpNorm_mul_mollifierConv_le (d := d) hp
  obtain ⟨C2, hC2, h2⟩ := exists_eLpNorm_mul_gradient_mollifierConv_le (d := d) hp hα0 hα1
  refine ⟨C1 + C2, by positivity, fun U hU hUb ε hε f g Dg => ⟨?_, fun hg hDg => ?_⟩⟩
  · refine (h1 U hU hUb ε hε f g).trans ?_
    gcongr
    linarith
  · refine (h2 U hU hUb ε hε f g Dg hg hDg).trans ?_
    gcongr
    linarith

end QSH
