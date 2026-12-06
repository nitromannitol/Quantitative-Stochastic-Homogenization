import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68a

/-!
# Section 6.2: the second bound (6.32) of Lemma 6.8, case `β = 1`, and the cut into cells

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, proof of Lemma 6.8, second step.

For `0 ≤ α ≤ 1`, `1 ≤ p ≤ ∞`, a bounded open set `U`, `ε > 0` and `g ∈ L^p(U + 3ε □₀)` (with a
weak gradient there if `α = 1`), this file proves the bound (6.32) for `β = 1`:
`‖∇(ζ_ε ∗ g)‖_{L^p(U)} ≤ C ε^{α-1} [g]_{W^{α,p}(U + 3ε □₀)}`
(`exists_eLpNorm_gradient_mollifierConv_le`), and the tools for the fractional case `β < 1`.

The cut of `U` is the one of the first bound with the mesh `ε / 4`: the cells are
`U ∩ (z + (ε/4) □₀)` for `z ∈ (ε/4) ℤ^d ∩ (U + (ε/4) □₀)`, and the cube
`Q_z = z + (11 ε / 4) □₀` contains the `ε`-balls around all points within `ε / 4` of a point of
the cell and lies in `U + 3ε □₀`.  The difference of two values of `ζ_ε ∗ g` is bounded by the
Lipschitz constant `C ε^{-d-1}` of `ζ_ε` and the `L¹` norm of `g - (g)_{Q_z}` on `Q_z`
(`enorm_mollifierConv_sub_le_of_cell`), which is where the Poincaré inequality enters; the
gradient bound at a point of the cell follows by letting the second point tend to the first
(`ofReal_euclideanNorm_gradient_mollifierConv_le_of_cell`).  The sum over the cells with the
overlap bound is `exists_eLpNorm_le_of_cells`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

/-- The mollifier `ζ_ε` is Lipschitz with constant `C ε^{-d-1}` for the supremum norm. -/
theorem exists_abs_scaledMollifier_sub_le :
    ∃ L : ℝ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∀ a b : Vec d,
      |scaledMollifier ε a - scaledMollifier ε b| ≤ L * (ε ^ d)⁻¹ * ε⁻¹ * ‖a - b‖ := by
  obtain ⟨L0, hL0⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_standardMollifier (d := d)) contDiff_standardMollifier (by simp)
  refine ⟨max (L0 : ℝ) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun ε hε a b => ?_⟩
  have h1 : |standardMollifier (ε⁻¹ • a) - standardMollifier (ε⁻¹ • b)| ≤
      L0 * ‖ε⁻¹ • a - ε⁻¹ • b‖ := by
    have := hL0.dist_le_mul (ε⁻¹ • a) (ε⁻¹ • b)
    rwa [Real.dist_eq, dist_eq_norm] at this
  have h2 : ‖ε⁻¹ • a - ε⁻¹ • b‖ = ε⁻¹ * ‖a - b‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
  have hpos : 0 < (ε ^ d)⁻¹ := inv_pos.2 (pow_pos hε d)
  calc |scaledMollifier ε a - scaledMollifier ε b|
      = (ε ^ d)⁻¹ * |standardMollifier (ε⁻¹ • a) - standardMollifier (ε⁻¹ • b)| := by
        unfold scaledMollifier
        rw [← mul_sub, abs_mul, abs_of_pos hpos]
    _ ≤ (ε ^ d)⁻¹ * (L0 * (ε⁻¹ * ‖a - b‖)) := by rw [← h2]; gcongr
    _ ≤ (ε ^ d)⁻¹ * (max (L0 : ℝ) 1 * (ε⁻¹ * ‖a - b‖)) := by
        gcongr
        exact le_max_left _ _
    _ = _ := by ring

/-- A coordinate of a difference is smaller than the Euclidean norm of the difference. -/
theorem abs_sub_lt_of_euclideanNorm_lt {a b : Vec d} {r : ℝ} (h : euclideanNorm (a - b) < r)
    (i : Fin d) : |a i - b i| < r := by
  have h1 : ‖(a - b) i‖ ≤ euclideanNorm (a - b) :=
    (norm_le_pi_norm (a - b) i).trans (mollifier_norm_le_euclideanNorm _)
  rw [Pi.sub_apply, Real.norm_eq_abs] at h1
  exact h1.trans_lt h

/-- If every coordinate of `v` has size at most `B`, then `|v| ≤ d B`. -/
theorem euclideanNorm_le_card_mul {v : Vec d} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |v i| ≤ B) :
    euclideanNorm v ≤ d * B := by
  unfold euclideanNorm euclideanSq dot
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∀ i, v i * v i ≤ B * B := fun i =>
    (abs_mul_abs_self (v i)).symm.le.trans (mul_self_le_mul_self (abs_nonneg _) (h i))
  calc ∑ i, v i * v i ≤ ∑ _i : Fin d, B * B := Finset.sum_le_sum fun i _ => h1 i
    _ = d * (B * B) := by simp
    _ ≤ (d * B) ^ 2 := by
        have hd : (d : ℝ) ≤ d * d := by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp
          · exact le_mul_of_one_le_right (Nat.cast_nonneg d) (by exact_mod_cast hd)
        nlinarith [mul_self_nonneg B]

/-! ## The difference of two values of the mollification -/

/-- **The `L¹` bound of a difference of mollifications.** If the `ε`-balls around `x` and `y` lie
in the measurable set `Q` of finite measure and `ζ_ε` is `Λ`-Lipschitz, then
`|(ζ_ε ∗ f)(x) - (ζ_ε ∗ f)(y)| ≤ Λ ‖x - y‖ ∫_Q |f - c|` for every constant `c`. -/
theorem enorm_mollifierConv_sub_le {ε : ℝ} (hε : 0 < ε) {Λ : ℝ}
    (hΛ : ∀ a b : Vec d, |scaledMollifier ε a - scaledMollifier ε b| ≤ Λ * ‖a - b‖)
    {x y : Vec d} {Q : Set (Vec d)} (hQ : MeasurableSet Q) (hQt : volume Q ≠ ⊤)
    (hx : ∀ w ∈ ball x ε, w ∈ Q) (hy : ∀ w ∈ ball y ε, w ∈ Q) {f : Vec d → ℝ}
    (hf : IntegrableOn f Q) (c : ℝ) :
    ‖mollifierConv ε f x - mollifierConv ε f y‖ₑ ≤
      ENNReal.ofReal (Λ * ‖x - y‖) * ∫⁻ w in Q, ‖f w - c‖ₑ := by
  have hfc : IntegrableOn (fun w => f w - c) Q := hf.sub (integrableOn_const hQt)
  have h1 := integrable_scaledMollifier_sub_mul hε (x := x) (f := fun w => f w - c)
    (hfc.mono_set hx)
  have h2 := integrable_scaledMollifier_sub_mul hε (x := y) (f := fun w => f w - c)
    (hfc.mono_set hy)
  have hxe := mollifierConv_sub_const hε (hf.mono_set hx) c
  have hye := mollifierConv_sub_const hε (hf.mono_set hy) c
  have hdiff : mollifierConv ε f x - mollifierConv ε f y =
      ∫ w, (scaledMollifier ε (x - w) - scaledMollifier ε (y - w)) * (f w - c) := by
    have e : mollifierConv ε f x - mollifierConv ε f y =
        (mollifierConv ε f x - c) - (mollifierConv ε f y - c) := by ring
    rw [e, hxe, hye, ← integral_sub h1 h2]
    congr 1
    funext w
    ring
  rw [hdiff]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have key : ∀ w, ‖(scaledMollifier ε (x - w) - scaledMollifier ε (y - w)) * (f w - c)‖ₑ ≤
      Q.indicator (fun w => ENNReal.ofReal (Λ * ‖x - y‖) * ‖f w - c‖ₑ) w := by
    intro w
    by_cases hw : w ∈ Q
    · rw [Set.indicator_of_mem hw, enorm_mul]
      gcongr
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ((hΛ _ _).trans ?_)
      rw [sub_sub_sub_cancel_right]
    · rw [Set.indicator_of_notMem hw]
      have hx0 : scaledMollifier ε (x - w) = 0 :=
        scaledMollifier_sub_eq_zero_of_le hε (not_lt.1 fun h => hw (hx w h))
      have hy0 : scaledMollifier ε (y - w) = 0 :=
        scaledMollifier_sub_eq_zero_of_le hε (not_lt.1 fun h => hw (hy w h))
      simp [hx0, hy0]
  calc _ ≤ ∫⁻ w, Q.indicator (fun w => ENNReal.ofReal (Λ * ‖x - y‖) * ‖f w - c‖ₑ) w :=
        lintegral_mono key
    _ = ∫⁻ w in Q, ENNReal.ofReal (Λ * ‖x - y‖) * ‖f w - c‖ₑ := lintegral_indicator hQ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The `L¹` norm over a cube is at most the `L^p` norm times the volume to the power `1 - 1/p`. -/
theorem lintegral_enorm_sub_le_of_cube {p : ℝ≥0∞} (hp : 1 ≤ p) {z : Vec d} {s : ℝ}
    {g : Vec d → ℝ} (hg : MemLp g p (volume.restrict (cube z s))) (m : ℝ) :
    ∫⁻ y in cube z s, ‖g y - m‖ₑ ≤
      eLpNorm (fun y => g y - m) p (volume.restrict (cube z s)) *
        volume (cube z s) ^ (1 - 1 / p.toReal) := by
  have : IsFiniteMeasure (volume.restrict (cube z s)) := isFiniteMeasure_restrict_cube z s
  have hgm : AEStronglyMeasurable (fun y => g y - m) (volume.restrict (cube z s)) :=
    hg.aestronglyMeasurable.sub aestronglyMeasurable_const
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (cube z s))
    (f := fun y => g y - m) hp hgm
  rw [eLpNorm_one_eq_lintegral_enorm hgm, Measure.restrict_apply_univ, ENNReal.toReal_one,
    div_one] at h
  exact h

/-- **The difference of two values of `ζ_ε ∗ g` near a cell.** If `x` lies in the cell
`z + (ε/4) □₀` and `|y - x| < ε/4`, and `ζ_ε` is `Λ`-Lipschitz, then
`|(ζ_ε ∗ g)(x) - (ζ_ε ∗ g)(y)| ≤ Λ ‖x - y‖ |Q|^{1 - 1/p} ‖g - (g)_Q‖_{L^p(Q)}`,
`Q = z + (11ε/4) □₀`. -/
theorem enorm_mollifierConv_sub_le_of_cell {ε : ℝ} (hε : 0 < ε) {Λ : ℝ}
    (hΛ : ∀ a b : Vec d, |scaledMollifier ε a - scaledMollifier ε b| ≤ Λ * ‖a - b‖)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {z x y : Vec d} (hx : x ∈ cube z (ε / 4))
    (hxy : euclideanNorm (y - x) < ε / 4) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cube z (11 * (ε / 4))))) :
    ‖mollifierConv ε g x - mollifierConv ε g y‖ₑ ≤
      ENNReal.ofReal (Λ * ‖x - y‖) *
        (eLpNorm (fun w => g w - ⨍ v in cube z (11 * (ε / 4)), g v) p
            (volume.restrict (cube z (11 * (ε / 4)))) *
          volume (cube z (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) := by
  have hQm : MeasurableSet (cube z (11 * (ε / 4))) := measurableSet_cube_eq _ _
  have hball : ∀ w ∈ ball x ε, w ∈ cube z (11 * (ε / 4)) := by
    intro w hw i
    have h1 : |x i - z i| < ε / 4 / 2 := hx i
    have h2 : |w i - x i| < ε := abs_sub_lt_of_euclideanNorm_lt hw i
    calc |w i - z i| ≤ |w i - x i| + |x i - z i| := abs_sub_le _ _ _
      _ < ε + ε / 4 / 2 := add_lt_add h2 h1
      _ ≤ 11 * (ε / 4) / 2 := by linarith
  have hball' : ∀ w ∈ ball y ε, w ∈ cube z (11 * (ε / 4)) := by
    intro w hw i
    have h1 : |x i - z i| < ε / 4 / 2 := hx i
    have h2 : |w i - y i| < ε := abs_sub_lt_of_euclideanNorm_lt hw i
    have h3 : |y i - x i| < ε / 4 := abs_sub_lt_of_euclideanNorm_lt hxy i
    calc |w i - z i| = |(w i - y i) + (y i - x i) + (x i - z i)| := by ring_nf
      _ ≤ |w i - y i| + |y i - x i| + |x i - z i| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ < ε + ε / 4 + ε / 4 / 2 := by linarith
      _ = 11 * (ε / 4) / 2 := by ring
  have : IsFiniteMeasure (volume.restrict (cube z (11 * (ε / 4)))) :=
    isFiniteMeasure_restrict_cube _ _
  have hgi : IntegrableOn g (cube z (11 * (ε / 4))) := hg.integrable hp
  have h := enorm_mollifierConv_sub_le hε hΛ hQm (volume_cube_lt_top _ _).ne hball hball' hgi
    (⨍ v in cube z (11 * (ε / 4)), g v)
  exact h.trans (mul_le_mul' le_rfl (lintegral_enorm_sub_le_of_cube hp hg _))
/-! ## The gradient of `ζ_ε ∗ g` at a point of a cell -/

/-- **The gradient bound at a point of a cell**: for `x ∈ z + (ε/4) □₀`,
`|∇(ζ_ε ∗ g)(x)| ≤ (d + 1) Λ |Q|^{1 - 1/p} ‖g - (g)_Q‖_{L^p(Q)}`, `Q = z + (11ε/4) □₀`. -/
theorem ofReal_euclideanNorm_gradient_mollifierConv_le_of_cell {ε : ℝ} (hε : 0 < ε) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a b : Vec d, |scaledMollifier ε a - scaledMollifier ε b| ≤ Λ * ‖a - b‖)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {z x : Vec d} (hx : x ∈ cube z (ε / 4)) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cube z (11 * (ε / 4))))) :
    ENNReal.ofReal (euclideanNorm (gradient (mollifierConv ε g) x)) ≤
      ENNReal.ofReal ((d + 1) * Λ) *
        (eLpNorm (fun w => g w - ⨍ v in cube z (11 * (ε / 4)), g v) p
            (volume.restrict (cube z (11 * (ε / 4)))) *
          volume (cube z (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = eLpNorm (fun w => g w - ⨍ v in cube z (11 * (ε / 4)), g v) p
            (volume.restrict (cube z (11 * (ε / 4)))) *
          volume (cube z (11 * (ε / 4))) ^ (1 - 1 / p.toReal) := ⟨_, rfl⟩
  rw [← hM]
  have : IsFiniteMeasure (volume.restrict (cube z (11 * (ε / 4)))) :=
    isFiniteMeasure_restrict_cube _ _
  have hgm' : MemLp (fun w => g w - ⨍ v in cube z (11 * (ε / 4)), g v) p
      (volume.restrict (cube z (11 * (ε / 4)))) := hg.sub (memLp_const _)
  have hMt : M ≠ ⊤ := by
    rw [hM]
    exact ENNReal.mul_ne_top hgm'.eLpNorm_lt_top.ne
      (ENNReal.rpow_ne_top_of_nonneg (by linarith [(one_div_toReal_mem hp).2])
        (volume_cube_lt_top _ _).ne)
  have hlip : ∀ᶠ y in 𝓝 x, ‖mollifierConv ε g y - mollifierConv ε g x‖ ≤
      Λ * M.toReal * ‖y - x‖ := by
    have hopen : IsOpen {y : Vec d | euclideanNorm (y - x) < ε / 4} :=
      isOpen_lt (mollifier_continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const
    have hx0 : euclideanNorm (x - x) < ε / 4 := by
      have : euclideanNorm (x - x) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      rw [this]
      positivity
    filter_upwards [hopen.mem_nhds hx0] with y hy
    have h := enorm_mollifierConv_sub_le_of_cell hε hΛ hp hx hy hg
    rw [← hM] at h
    have h2 : ENNReal.ofReal ‖mollifierConv ε g y - mollifierConv ε g x‖ ≤
        ENNReal.ofReal (Λ * ‖y - x‖ * M.toReal) := by
      calc ENNReal.ofReal ‖mollifierConv ε g y - mollifierConv ε g x‖
          = ‖mollifierConv ε g x - mollifierConv ε g y‖ₑ := by
            rw [norm_sub_rev, ofReal_norm]
        _ ≤ ENNReal.ofReal (Λ * ‖x - y‖) * M := h
        _ = ENNReal.ofReal (Λ * ‖y - x‖ * M.toReal) := by
            rw [norm_sub_rev x y, ENNReal.ofReal_mul (show 0 ≤ Λ * ‖y - x‖ by positivity),
              ENNReal.ofReal_toReal hMt]
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    calc _ ≤ _ := h3
      _ = _ := by ring
  have hder := norm_fderiv_le_of_lip' ℝ (by positivity) hlip
  have hcoord : ∀ i, |gradient (mollifierConv ε g) x i| ≤ Λ * M.toReal := by
    intro i
    have h1 : |gradient (mollifierConv ε g) x i| =
        ‖fderiv ℝ (mollifierConv ε g) x (unitVector i)‖ := by
      rw [← Real.norm_eq_abs]
      rfl
    rw [h1]
    refine ((fderiv ℝ (mollifierConv ε g) x).le_opNorm _).trans ?_
    have h2 : ‖unitVector i‖ = 1 := by
      unfold unitVector
      rw [Pi.norm_single]
      simp
    rw [h2, mul_one]
    exact hder
  have hE := euclideanNorm_le_card_mul (by positivity) hcoord
  calc ENNReal.ofReal (euclideanNorm (gradient (mollifierConv ε g) x))
      ≤ ENNReal.ofReal ((d + 1) * (Λ * M.toReal)) := by
        refine ENNReal.ofReal_le_ofReal (hE.trans ?_)
        nlinarith [mul_nonneg hΛ0 (ENNReal.toReal_nonneg (a := M))]
    _ = ENNReal.ofReal ((d + 1) * Λ) * M := by
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hMt]

/-- The Euclidean length of the gradient of `ζ_ε ∗ g` is measurable on `U`. -/
private theorem aestronglyMeasurable_euclideanNorm_gradient_mollifierConv {U : Set (Vec d)}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : Vec d → ℝ} (hg : MemLp g p (volume.restrict (cubeThickening U (3 * ε)))) :
    AEStronglyMeasurable (fun x => euclideanNorm (gradient (mollifierConv ε g) x))
      (volume.restrict U) := by
  have hV : IsOpen (cubeThickening U (3 * ε)) := isOpen_cubeThickening _ _
  have hVb := isBounded_cubeThickening hUb (3 * ε)
  have : IsFiniteMeasure (volume.restrict (cubeThickening U (3 * ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  have hint : IntegrableOn g (cubeThickening U (3 * ε)) := hg.integrable hp
  have hloc : LocallyIntegrableOn g (cubeThickening U (3 * ε)) volume :=
    hint.locallyIntegrableOn
  have hcont : ContinuousOn (fun x => euclideanNorm (gradient (mollifierConv ε g) x)) U := by
    intro x hx
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (mollifierConv ε g) x :=
      contDiffAt_mollifierConv_of_locallyIntegrableOn hε hV hloc (x := x) (fun y hy =>
        ⟨x, hx, fun i => by
          have h1 : ‖(y - x) i‖ ≤ euclideanNorm (y - x) :=
            (norm_le_pi_norm (y - x) i).trans (mollifier_norm_le_euclideanNorm _)
          rw [Pi.sub_apply, Real.norm_eq_abs] at h1
          linarith⟩)
    have h1 : ContDiffAt ℝ 1 (mollifierConv ε g) x := hcd.of_le (by exact_mod_cast le_top)
    have h2 : ContinuousAt (fderiv ℝ (mollifierConv ε g)) x :=
      (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
    refine (mollifier_continuous_euclideanNorm.continuousAt.comp ?_).continuousWithinAt
    refine continuousAt_pi.2 fun i => ?_
    exact h2.clm_apply continuousAt_const
  exact hcont.aestronglyMeasurable hU.measurableSet

/-! ## Summing an estimate over the cells -/

/-- The center `(ε/4) z` of the cell with index `z ∈ ℤ^d`. -/
abbrev mollifierCellCenter (ε : ℝ) (n : LatticeIndex d) : Vec d := (ε / 4) • latticeShift n

/-- **Sum over the cells.** If `F` satisfies on each cell `U ∩ (z + (ε/4) □₀)` the bound
`‖F‖_{L^p} ≤ A ‖g - (g)_Q‖_{L^p(Q)}`, `Q = z + (11ε/4) □₀`, then
`‖F‖_{L^p(U)} ≤ C A ε^α [g]_{W^{α,p}(U + 3ε □₀)}`, with `C = C(α, p, d)`. -/
theorem exists_eLpNorm_le_of_cells {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)) (ε : ℝ), 0 < ε → ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) →
      ∀ (F : Vec d → ℝ) (A : ℝ), 0 ≤ A → AEStronglyMeasurable F (volume.restrict U) →
      (∀ n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
        eLpNorm F p (volume.restrict (U ∩ cube (mollifierCellCenter ε n.1) (ε / 4))) ≤
          ENNReal.ofReal A *
            eLpNorm (fun x => g x - ⨍ y in cube (mollifierCellCenter ε n.1) (11 * (ε / 4)), g y) p
              (volume.restrict (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))))) →
      eLpNorm F p (volume.restrict U) ≤
        ENNReal.ofReal (A * (C * ε ^ α)) *
          sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by
  by_cases hpt : p = ⊤
  · subst hpt
    obtain ⟨CP, hCP0, hCP⟩ := exists_eLpNorm_sub_setAverage_cube_le (d := d) (α := α) (p := ⊤)
      hp hα0 hα1
    refine ⟨CP * (11 / 4) ^ α, by positivity, ?_⟩
    intro U ε hε g Dg hg hDg F A hA hF hcell
    have hδ : 0 < ε / 4 := by positivity
    have hQV : ∀ n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
        cube (mollifierCellCenter ε n.1) (11 * (ε / 4)) ⊆ cubeThickening U (3 * ε) := by
      intro n
      have h := cube_subset_cubeThickening_add (z := mollifierCellCenter ε n.1) (r := ε / 4) n.2
        (11 * (ε / 4))
      have e : ε / 4 + 11 * (ε / 4) = 3 * ε := by ring
      rwa [e] at h
    have hreal : A * (CP * (11 * (ε / 4)) ^ α) = A * (CP * (11 / 4) ^ α * ε ^ α) := by
      rw [show 11 * (ε / 4) = 11 / 4 * ε by ring, Real.mul_rpow (by norm_num) hε.le]
      ring
    have hB : ∀ n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
        eLpNorm F ⊤ (volume.restrict (U ∩ cube (mollifierCellCenter ε n.1) (ε / 4))) ≤
          ENNReal.ofReal (A * (CP * (11 / 4) ^ α * ε ^ α)) *
            sobolevSeminorm α ⊤ (cubeThickening U (3 * ε)) g Dg := by
      intro n
      have hgQ := hg.mono_measure (Measure.restrict_mono (hQV n) le_rfl)
      have h2 := hCP (mollifierCellCenter ε n.1) (11 * (ε / 4)) (by positivity) g Dg hgQ
        (fun h => (hDg h).mono (hQV n))
      have h3 := sobolevSeminorm_mono (α := α) (p := ⊤) (hQV n) g Dg
      calc _ ≤ _ := hcell n
        _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (CP * (11 * (ε / 4)) ^ α) *
              sobolevSeminorm α ⊤ (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) g Dg) := by
          gcongr
        _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (CP * (11 * (ε / 4)) ^ α) *
              sobolevSeminorm α ⊤ (cubeThickening U (3 * ε)) g Dg) := by
          gcongr
        _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hA, hreal]
    have hae : ∀ᵐ x ∂(volume.restrict U), ‖F x‖ₑ ≤
        ENNReal.ofReal (A * (CP * (11 / 4) ^ α * ε ^ α)) *
          sobolevSeminorm α ⊤ (cubeThickening U (3 * ε)) g Dg := by
      refine Filter.Eventually.filter_mono (ae_mono (volume_restrict_le_sum_cubes hδ U)) ?_
      rw [Measure.ae_sum_eq, Filter.eventually_iSup]
      intro n
      have hFW := hF.mono_measure (Measure.restrict_mono
        (Set.inter_subset_left : U ∩ cube (mollifierCellCenter ε n.1) (ε / 4) ⊆ U) le_rfl)
      filter_upwards [enorm_ae_le_eLpNormEssSup F
        (volume.restrict (U ∩ cube (mollifierCellCenter ε n.1) (ε / 4)))] with x hx
      refine hx.trans ?_
      rw [← eLpNorm_exponent_top hFW]
      exact hB n
    rw [eLpNorm_exponent_top hF]
    calc _ ≤ _ := essSup_le_of_ae_le _ hae
      _ = _ := by rw [mul_assoc]
  · obtain ⟨CT, hCT0, hCT⟩ := tsum_eLpNorm_sub_setAverage_cube_rpow_le (d := d) (α := α) hp hpt
      hα0 hα1
    have hpt1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    have hpt0 : 0 < p.toReal := by linarith
    refine ⟨11 ^ d * CT * (11 / 4) ^ α, by positivity, ?_⟩
    intro U ε hε g Dg hg hDg F A hA hF hcell
    have hδ : 0 < ε / 4 := by positivity
    have hQV : ∀ n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
        cube (mollifierCellCenter ε n.1) (11 * (ε / 4)) ⊆ cubeThickening U (3 * ε) := by
      intro n
      have h := cube_subset_cubeThickening_add (z := mollifierCellCenter ε n.1) (r := ε / 4) n.2
        (11 * (ε / 4))
      have e : ε / 4 + 11 * (ε / 4) = 3 * ε := by ring
      rwa [e] at h
    have hsum : eLpNorm F p (volume.restrict U) ^ p.toReal ≤
        ∑' n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
          (ENNReal.ofReal A *
            eLpNorm (fun x => g x - ⨍ y in cube (mollifierCellCenter ε n.1) (11 * (ε / 4)), g y) p
              (volume.restrict (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))))) ^ p.toReal := by
      calc eLpNorm F p (volume.restrict U) ^ p.toReal
          = ∫⁻ x in U, ‖F x‖ₑ ^ p.toReal := eLpNorm_toReal_rpow_eq_lintegral hpt0 hF
        _ ≤ ∑' n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
            ∫⁻ x in U ∩ cube (mollifierCellCenter ε n.1) (ε / 4), ‖F x‖ₑ ^ p.toReal :=
            lintegral_le_tsum_lintegral_cubes hδ U _
        _ = ∑' n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
            eLpNorm F p (volume.restrict (U ∩ cube (mollifierCellCenter ε n.1) (ε / 4))) ^ p.toReal :=
            tsum_congr fun n => (eLpNorm_toReal_rpow_eq_lintegral hpt0
              (hF.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))).symm
        _ ≤ _ := ENNReal.tsum_le_tsum fun n => ENNReal.rpow_le_rpow (hcell n) hpt0.le
    have h3 := hCT (ε / 4) 11 hδ (by norm_num)
      {n : LatticeIndex d | mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)}
      (cubeThickening U (3 * ε)) hQV g Dg hg hDg
    have h5 : ⌈(11 : ℝ)⌉₊ = 11 := by norm_num
    rw [h5] at h3
    have hN : (1 : ℝ≥0∞) ≤ ((11 ^ d : ℕ) : ℝ≥0∞) :=
      Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by norm_num))
    have hX : eLpNorm F p (volume.restrict U) ^ p.toReal ≤
        ((11 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal A * ENNReal.ofReal (CT * (11 * (ε / 4)) ^ α) *
          sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg) ^ p.toReal := by
      calc _ ≤ _ := hsum
        _ ≤ ENNReal.ofReal A ^ p.toReal *
            (ENNReal.ofReal ((CT * (11 * (ε / 4)) ^ α) ^ p.toReal) * ((11 ^ d : ℕ) : ℝ≥0∞) *
              sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg ^ p.toReal) := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpt0.le]
          rw [ENNReal.tsum_mul_left]
          gcongr
          exact h3
        _ = _ := by
          simp only [ENNReal.mul_rpow_of_nonneg _ _ hpt0.le]
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hpt0.le]
          ring
    have hfin := le_mul_of_rpow_le_mul hpt1 hN hX
    have hNr : ((11 ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((11 : ℝ) ^ d) := by
      rw [← ENNReal.ofReal_natCast]
      push_cast
      rfl
    have hreal : (11 : ℝ) ^ d * (A * (CT * (11 * (ε / 4)) ^ α)) =
        A * (11 ^ d * CT * (11 / 4) ^ α * ε ^ α) := by
      rw [show 11 * (ε / 4) = 11 / 4 * ε by ring, Real.mul_rpow (by norm_num) hε.le]
      ring
    calc _ ≤ _ := hfin
      _ = (((11 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal A *
          ENNReal.ofReal (CT * (11 * (ε / 4)) ^ α))) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by ring
      _ = ENNReal.ofReal ((11 : ℝ) ^ d * (A * (CT * (11 * (ε / 4)) ^ α))) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by
        rw [hNr, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by rw [hreal]

/-! ## The case `β = 1` -/

/-- **(6.32) for `β = 1`**: `‖∇(ζ_ε ∗ g)‖_{L^p(U)} ≤ C ε^{α-1} [g]_{W^{α,p}(U + 3ε □₀)}`. -/
theorem exists_eLpNorm_gradient_mollifierConv_le {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) →
      eLpNorm (fun x => euclideanNorm (gradient (mollifierConv ε g) x)) p (volume.restrict U) ≤
        ENNReal.ofReal (C * ε ^ (α - 1)) *
          sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by
  obtain ⟨L0, hL0, hL⟩ := exists_abs_scaledMollifier_sub_le (d := d)
  obtain ⟨CS, hCS0, hCS⟩ := exists_eLpNorm_le_of_cells (d := d) hp hα0 hα1
  refine ⟨((d : ℝ) + 1) * L0 * (11 / 4) ^ d * CS, by positivity, ?_⟩
  intro U hU hUb ε hε g Dg hg hDg
  have hΛ0 : 0 ≤ L0 * (ε ^ d)⁻¹ * ε⁻¹ := by positivity
  have hΛ := hL ε hε
  have hFm := aestronglyMeasurable_euclideanNorm_gradient_mollifierConv hU hUb hε hp hg
  have hA : 0 ≤ ((d : ℝ) + 1) * L0 * (11 / 4) ^ d * ε⁻¹ := by positivity
  have hQV : ∀ n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
      cube (mollifierCellCenter ε n.1) (11 * (ε / 4)) ⊆ cubeThickening U (3 * ε) := by
    intro n
    have h := cube_subset_cubeThickening_add (z := mollifierCellCenter ε n.1) (r := ε / 4) n.2
      (11 * (ε / 4))
    have e : ε / 4 + 11 * (ε / 4) = 3 * ε := by ring
    rwa [e] at h
  have hcell : ∀ n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
      eLpNorm (fun x => euclideanNorm (gradient (mollifierConv ε g) x)) p
          (volume.restrict (U ∩ cube (mollifierCellCenter ε n.1) (ε / 4))) ≤
        ENNReal.ofReal (((d : ℝ) + 1) * L0 * (11 / 4) ^ d * ε⁻¹) *
          eLpNorm (fun x => g x - ⨍ y in cube (mollifierCellCenter ε n.1) (11 * (ε / 4)), g y) p
            (volume.restrict (cube (mollifierCellCenter ε n.1) (11 * (ε / 4)))) := by
    intro n
    have hW : MeasurableSet (U ∩ cube (mollifierCellCenter ε n.1) (ε / 4)) :=
      hU.measurableSet.inter (measurableSet_cube_eq _ _)
    have hWQ : U ∩ cube (mollifierCellCenter ε n.1) (ε / 4) ⊆ cube (mollifierCellCenter ε n.1) (11 * (ε / 4)) :=
      Set.inter_subset_right.trans (cube_subset_cube_of_le _ (by linarith))
    have hgQ := hg.mono_measure (Measure.restrict_mono (hQV n) le_rfl)
    obtain ⟨e, he⟩ : ∃ e : ℝ≥0∞,
        e = eLpNorm (fun x => g x - ⨍ y in cube (mollifierCellCenter ε n.1) (11 * (ε / 4)), g y) p
          (volume.restrict (cube (mollifierCellCenter ε n.1) (11 * (ε / 4)))) := ⟨_, rfl⟩
    rw [← he]
    have hpt : ∀ x ∈ U ∩ cube (mollifierCellCenter ε n.1) (ε / 4),
        ‖euclideanNorm (gradient (mollifierConv ε g) x)‖ₑ ≤
          ENNReal.ofReal (((d : ℝ) + 1) * (L0 * (ε ^ d)⁻¹ * ε⁻¹)) *
            (e * volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) := by
      intro x hx
      rw [Real.enorm_eq_ofReal (show 0 ≤ euclideanNorm _ from Real.sqrt_nonneg _), he]
      exact ofReal_euclideanNorm_gradient_mollifierConv_le_of_cell hε hΛ0 hΛ hp hx.2 hgQ
    have hFW := hFm.mono_measure (Measure.restrict_mono
      (Set.inter_subset_left : U ∩ cube (mollifierCellCenter ε n.1) (ε / 4) ⊆ U) le_rfl)
    have h1 := eLpNorm_le_of_ae_enorm_bound (p := p) hFW
      ((ae_restrict_iff' hW).2 (Eventually.of_forall hpt))
    rw [smul_eq_mul, Measure.restrict_apply_univ] at h1
    have hvol : volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) =
        ENNReal.ofReal ((11 * (ε / 4)) ^ d) := by
      rw [volume_cube_eq_ofReal_pow, ENNReal.ofReal_pow (by positivity)]
    have hvol0 : volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ≠ 0 :=
      volume_cube_ne_zero _ (by positivity)
    have hvolt : volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ≠ ⊤ :=
      (volume_cube_lt_top _ _).ne
    have hV : volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (p.toReal)⁻¹ *
        volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (1 - 1 / p.toReal) =
        volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) := by
      rw [← ENNReal.rpow_add _ _ hvol0 hvolt, one_div, add_sub_cancel, ENNReal.rpow_one]
    have hWV : volume (U ∩ cube (mollifierCellCenter ε n.1) (ε / 4)) ^ (p.toReal)⁻¹ ≤
        volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (p.toReal)⁻¹ :=
      ENNReal.rpow_le_rpow (measure_mono hWQ) (by positivity)
    have hA' : ENNReal.ofReal (((d : ℝ) + 1) * (L0 * (ε ^ d)⁻¹ * ε⁻¹)) *
        ENNReal.ofReal ((11 * (ε / 4)) ^ d) =
        ENNReal.ofReal (((d : ℝ) + 1) * L0 * (11 / 4) ^ d * ε⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hε' : ε ≠ 0 := hε.ne'
      rw [show 11 * (ε / 4) = 11 / 4 * ε by ring, mul_pow]
      field_simp
    calc _ ≤ _ := h1
      _ ≤ (ENNReal.ofReal (((d : ℝ) + 1) * (L0 * (ε ^ d)⁻¹ * ε⁻¹)) *
            (e * volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (1 - 1 / p.toReal))) *
          volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (p.toReal)⁻¹ :=
        mul_le_mul' le_rfl hWV
      _ = ENNReal.ofReal (((d : ℝ) + 1) * (L0 * (ε ^ d)⁻¹ * ε⁻¹)) * e *
          (volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (p.toReal)⁻¹ *
            volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) := by ring
      _ = ENNReal.ofReal (((d : ℝ) + 1) * (L0 * (ε ^ d)⁻¹ * ε⁻¹)) *
            ENNReal.ofReal ((11 * (ε / 4)) ^ d) * e := by rw [hV, hvol]; ring
      _ = _ := by rw [hA']
  have h := hCS U ε hε g Dg hg hDg _ _ hA hFm hcell
  have hreal : ((d : ℝ) + 1) * L0 * (11 / 4) ^ d * ε⁻¹ * (CS * ε ^ α) =
      ((d : ℝ) + 1) * L0 * (11 / 4) ^ d * CS * ε ^ (α - 1) := by
    rw [Real.rpow_sub_one hε.ne']
    field_simp
  rwa [hreal] at h

end QSH
