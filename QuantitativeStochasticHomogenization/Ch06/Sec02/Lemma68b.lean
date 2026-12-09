import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68a
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69

/-!
# Section 6.2: the second bound (6.32) of Lemma 6.8: the centred cubes and the case `β = 1`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, proof of Lemma 6.8, second step (AKM 15935-15958).

For `x ∈ U` the centred cube `Q_x = x + 3ε □₀` lies in `U + 3ε □₀` and contains the closed ball
`B̄_ε(w)` for every `w` with `|w - x| < ε/2`. Since `∇ζ_ε` has integral zero,
`∇(ζ_ε ∗ g) = (g - (g)_{Q_x}) ∗ ∇ζ_ε` near `x`, so that
`|∇(ζ_ε ∗ g)(w)| ≤ C ε^{-d-1} ∫_{Q_x} |g - (g)_{Q_x}|`
(`exists_euclideanNorm_gradient_mollifierConv_le_centred`). For a near pair `|x - y| < ε/2` the
mean value inequality along the segment `[x, y]` gives
`|(ζ_ε ∗ g)(y) - (ζ_ε ∗ g)(x)| ≤ |y - x| sup_{[x, y]} |∇(ζ_ε ∗ g)|`
(`abs_sub_le_of_euclideanNorm_gradient_le`), and the fractional Poincaré inequality on `Q_x`
turns both bounds into `C ε^{α - 1 - d/p} [g]_{W^{α,p}(Q_x)}`
(`exists_enorm_mollifierConv_sub_le_seminorm`). The integration over `x ∈ U` is the Fubini step
`∫_U ∫_{Q_x} H ≤ |3ε □₀| ∫_{U + 3ε □₀} H` (`lintegral_setLIntegral_cube_le`,
`lintegral_sobolevSeminorm_cube_rpow_le`).

For `β = 1` this gives `‖∇(ζ_ε ∗ g)‖_{L^p(U)} ≤ C ε^{α-1} [g]_{W^{α,p}(U + 3ε □₀)}` directly
from the bound of `∇(ζ_ε ∗ g) = (g - (g)_{Q_x}) ∗ ∇ζ_ε` (`exists_eLpNorm_gradient_mollifierConv_le`).

The print takes the near pairs `|x - y| ≤ ε` and the cube `x + 2ε □₀` (erratum E-i): the balls
`B_ε(z)`, `z ∈ B_ε(x)`, leave that cube. The near pairs here are `|x - y| < ε/2` and the cube is
`x + 3ε □₀ ⊆ U + 3ε □₀`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

/-- The Euclidean norm is measurable. -/
theorem measurable_euclideanNorm_vec : Measurable (fun z : Vec d => euclideanNorm z) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- The Euclidean norm of a difference is symmetric. -/
theorem euclideanNorm_sub_swap (a b : Vec d) : euclideanNorm (a - b) = euclideanNorm (b - a) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

/-- A coordinate of a difference is smaller than the Euclidean norm of the difference. -/
theorem abs_sub_lt_of_euclideanNorm_lt {a b : Vec d} {r : ℝ} (h : euclideanNorm (a - b) < r)
    (i : Fin d) : |a i - b i| < r := by
  have h1 : ‖(a - b) i‖ ≤ euclideanNorm (a - b) :=
    (norm_le_pi_norm (a - b) i).trans (mollifier_norm_le_euclideanNorm _)
  rw [Pi.sub_apply, Real.norm_eq_abs] at h1
  exact h1.trans_lt h

/-- A coordinate of a difference is at most the Euclidean norm of the difference. -/
theorem abs_sub_le_of_euclideanNorm_le {a b : Vec d} {r : ℝ} (h : euclideanNorm (a - b) ≤ r)
    (i : Fin d) : |a i - b i| ≤ r := by
  have h1 : ‖(a - b) i‖ ≤ euclideanNorm (a - b) :=
    (norm_le_pi_norm (a - b) i).trans (mollifier_norm_le_euclideanNorm _)
  rw [Pi.sub_apply, Real.norm_eq_abs] at h1
  exact h1.trans h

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

/-- The Cauchy-Schwarz inequality `|u · v| ≤ |u| |v|`. -/
theorem abs_dot_le_euclideanNorm_mul_euclideanNorm (u v : Vec d) :
    |dot u v| ≤ euclideanNorm u * euclideanNorm v := by
  have h : dot u v ^ 2 ≤ euclideanSq u * euclideanSq v :=
    calc dot u v ^ 2 = (∑ i, u i * v i) ^ 2 := rfl
      _ ≤ (∑ i, u i ^ 2) * ∑ i, v i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = euclideanSq u * euclideanSq v := by simp only [euclideanSq, dot, sq]
  have hu : 0 ≤ euclideanSq u := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [euclideanNorm, euclideanNorm, ← Real.sqrt_mul hu]
  exact Real.abs_le_sqrt h

/-- The Euclidean norm is homogeneous: `|t v| = |t| |v|`. -/
theorem euclideanNorm_smul_eq (t : ℝ) (v : Vec d) :
    euclideanNorm (t • v) = |t| * euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  have h : ∑ i, (t • v) i * (t • v) i = t ^ 2 * ∑ i, v i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- The directional derivative is the scalar product with the gradient:
`Df(x) h = h · ∇f(x)`. -/
theorem fderiv_apply_eq_dot_gradient_left (f : Vec d → ℝ) (x h : Vec d) :
    fderiv ℝ f x h = dot h (gradient f x) := by
  conv_lhs => rw [← Finset.univ_sum_single h]
  rw [map_sum]
  show _ = ∑ i, h i * gradient f x i
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : Pi.single i (h i) = h i • unitVector i := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [unitVector]
    · simp [unitVector, hj]
  rw [e, map_smul, smul_eq_mul]
  rfl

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

/-- The real algebra of the constants of the centred cubes:
`C₁ ε^{-d-1} C₂ (3ε)^α ((3ε)^d)^{1-r} ((3ε)^d)^r = C₁ C₂ 3^α 3^d ε^{α-1}`. -/
theorem centred_const_eq {ε C1 C2 α r : ℝ} (hε : 0 < ε) :
    C1 * (ε ^ d)⁻¹ * ε⁻¹ * (C2 * (3 * ε) ^ α) * ((3 * ε) ^ d) ^ (1 - r) * ((3 * ε) ^ d) ^ r =
      C1 * C2 * 3 ^ α * 3 ^ d * ε ^ (α - 1) := by
  have hX : 0 < (3 * ε) ^ d := by positivity
  rw [mul_assoc _ (((3 * ε) ^ d) ^ (1 - r)), ← Real.rpow_add hX, sub_add_cancel, Real.rpow_one,
    Real.mul_rpow (by norm_num) hε.le, mul_pow, Real.rpow_sub_one hε.ne']
  field_simp

/-- The same constant without the last factor:
`C₁ ε^{-d-1} C₂ (3ε)^α ((3ε)^d)^{1-r} = C₁ C₂ 3^α 3^d ε^{α-1} ((3ε)^d)^{-r}`. -/
theorem centred_const_eq' {ε C1 C2 α r : ℝ} (hε : 0 < ε) :
    C1 * (ε ^ d)⁻¹ * ε⁻¹ * (C2 * (3 * ε) ^ α) * ((3 * ε) ^ d) ^ (1 - r) =
      C1 * C2 * 3 ^ α * 3 ^ d * ε ^ (α - 1) * ((3 * ε) ^ d) ^ (-r) := by
  have hX : 0 < (3 * ε) ^ d := by positivity
  rw [← centred_const_eq (d := d) (C1 := C1) (C2 := C2) (α := α) (r := r) hε,
    mul_assoc _ (((3 * ε) ^ d) ^ r), ← Real.rpow_add hX, add_neg_cancel, Real.rpow_zero, mul_one]

/-! ## The Fubini step over the centred cubes -/

/-- **The Fubini step**: if the centred cubes `x + s □₀`, `x ∈ U`, lie in `V`, then
`∫_U ∫_{x + s □₀} H ≤ s^d ∫_V H` (a point `u` lies in `x + s □₀` exactly when `x` lies in
`u + s □₀`, a set of measure `s^d`). -/
theorem lintegral_setLIntegral_cube_le {U V : Set (Vec d)} (hU : MeasurableSet U)
    (hV : MeasurableSet V) {s : ℝ} (hs : 0 ≤ s) (hUV : ∀ x ∈ U, cube x s ⊆ V)
    {H : Vec d → ℝ≥0∞} (hH : AEMeasurable H (volume.restrict V)) :
    ∫⁻ x in U, ∫⁻ u in cube x s, H u ≤ ENNReal.ofReal (s ^ d) * ∫⁻ u in V, H u := by
  obtain ⟨S, hS_def⟩ : ∃ S : Set (Vec d × Vec d), S = {z | ∀ i, |z.2 i - z.1 i| < s / 2} :=
    ⟨_, rfl⟩
  have hmemS : ∀ x u : Vec d, (x, u) ∈ S ↔ u ∈ cube x s := fun x u => by
    rw [hS_def]
    rfl
  have hmemS' : ∀ x u : Vec d, (x, u) ∈ S ↔ x ∈ cube u s := fun x u =>
    (hmemS x u).trans mem_cube_comm
  have hS : MeasurableSet S := by
    have hc : ∀ i : Fin d, Continuous fun z : Vec d × Vec d => |z.2 i - z.1 i| := fun i =>
      (((continuous_apply i).comp continuous_snd).sub
        ((continuous_apply i).comp continuous_fst)).abs
    have e : S = ⋂ i, {z : Vec d × Vec d | |z.2 i - z.1 i| < s / 2} := by
      ext z
      simp [hS_def]
    rw [e]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt (hc i) continuous_const).measurableSet
  have hH' : AEMeasurable (V.indicator H) volume := (aemeasurable_indicator_iff hV).2 hH
  have hG : AEMeasurable (Function.uncurry fun x u =>
      S.indicator (fun z : Vec d × Vec d => V.indicator H z.2) (x, u)) (volume.prod volume) :=
    (hH'.comp_snd).indicator hS
  have h1 : ∀ x ∈ U, ∫⁻ u in cube x s, H u =
      ∫⁻ u, S.indicator (fun z : Vec d × Vec d => V.indicator H z.2) (x, u) := by
    intro x hx
    rw [← lintegral_indicator (measurableSet_cube_eq x s)]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ cube x s
    · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem ((hmemS x u).2 hu),
        Set.indicator_of_mem (hUV x hx hu)]
    · simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt (hmemS x u).1 hu)]
  calc ∫⁻ x in U, ∫⁻ u in cube x s, H u
      = ∫⁻ x in U, ∫⁻ u, S.indicator (fun z : Vec d × Vec d => V.indicator H z.2) (x, u) :=
        setLIntegral_congr_fun hU h1
    _ ≤ ∫⁻ x, ∫⁻ u, S.indicator (fun z : Vec d × Vec d => V.indicator H z.2) (x, u) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ u, ∫⁻ x, S.indicator (fun z : Vec d × Vec d => V.indicator H z.2) (x, u) :=
        lintegral_lintegral_swap hG
    _ = ∫⁻ u, V.indicator H u * ENNReal.ofReal (s ^ d) := by
        refine lintegral_congr fun u => ?_
        have e : ∀ x, S.indicator (fun z : Vec d × Vec d => V.indicator H z.2) (x, u) =
            (cube u s).indicator (fun _ => V.indicator H u) x := by
          intro x
          by_cases hx : x ∈ cube u s
          · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmemS' x u).2 hx)]
          · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hmemS' x u).1 hx)]
        rw [lintegral_congr e, lintegral_indicator_const (measurableSet_cube_eq u s),
          volume_cube_eq_ofReal_pow, ENNReal.ofReal_pow hs]
    _ = ENNReal.ofReal (s ^ d) * ∫⁻ u in V, H u := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hV, mul_comm]

/-- The Fubini step for `‖f‖_{L^p}^p`: `∫_U ‖f‖^p_{L^p(x + s □₀)} dx ≤ s^d ‖f‖^p_{L^p(V)}`. -/
theorem lintegral_eLpNorm_cube_rpow_le {U V : Set (Vec d)} (hU : MeasurableSet U)
    (hV : MeasurableSet V) {s : ℝ} (hs : 0 ≤ s) (hUV : ∀ x ∈ U, cube x s ⊆ V) {p : ℝ≥0∞}
    (hp : 0 < p.toReal) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict V)) :
    ∫⁻ x in U, eLpNorm f p (volume.restrict (cube x s)) ^ p.toReal ≤
      ENNReal.ofReal (s ^ d) * eLpNorm f p (volume.restrict V) ^ p.toReal := by
  rw [eLpNorm_toReal_rpow_eq_lintegral hp hf]
  calc ∫⁻ x in U, eLpNorm f p (volume.restrict (cube x s)) ^ p.toReal
      = ∫⁻ x in U, ∫⁻ u in cube x s, ‖f u‖ₑ ^ p.toReal :=
        setLIntegral_congr_fun hU fun x hx => eLpNorm_toReal_rpow_eq_lintegral hp
          (hf.mono_measure (Measure.restrict_mono (hUV x hx) le_rfl))
    _ ≤ _ := lintegral_setLIntegral_cube_le hU hV hs hUV (hf.enorm.pow_const _)

/-- **The Fubini step for the seminorms** (AKM 15920-15925, 15948-15958):
`∫_U [g]^p_{W^{α,p}(x + s □₀)} dx ≤ s^d [g]^p_{W^{α,p}(V)}` if `x + s □₀ ⊆ V` for `x ∈ U`. For
`0 < α < 1` as printed: `[g]^p_{W^{α,p}(x + s □₀)} ≤ (1 - α) ∫_{x + s □₀} ∫_V`, then Fubini. -/
theorem lintegral_sobolevSeminorm_cube_rpow_le {U V : Set (Vec d)} (hU : MeasurableSet U)
    (hV : MeasurableSet V) {s : ℝ} (hs : 0 ≤ s) (hUV : ∀ x ∈ U, cube x s ⊆ V) {p : ℝ≥0∞}
    (hp : 0 < p.toReal) {α : ℝ} (hα : 0 ≤ α) {g : Vec d → ℝ} {Dg : Vec d → Vec d}
    (hg : AEStronglyMeasurable g (volume.restrict V))
    (hDg : 1 ≤ α → AEStronglyMeasurable (fun x => euclideanNorm (Dg x)) (volume.restrict V)) :
    ∫⁻ x in U, sobolevSeminorm α p (cube x s) g Dg ^ p.toReal ≤
      ENNReal.ofReal (s ^ d) * sobolevSeminorm α p V g Dg ^ p.toReal := by
  rcases hα.eq_or_lt with h0 | h0
  · simp only [sobolevSeminorm_of_eq_zero h0.symm]
    exact lintegral_eLpNorm_cube_rpow_le hU hV hs hUV hp hg
  · rcases lt_or_ge α 1 with h1 | h1
    · simp only [sobolevSeminorm_of_pos_of_lt_one h0 h1, fractionalSeminormOn_rpow_eq hp]
      have hK : AEMeasurable (fun q : Vec d × Vec d => ENNReal.ofReal (|g q.1 - g q.2| ^ p.toReal /
          euclideanNorm (q.1 - q.2) ^ ((d : ℝ) + α * p.toReal)))
          ((volume.restrict V).prod (volume.restrict V)) := by
        have h1' : AEMeasurable (fun q : Vec d × Vec d => g q.1 - g q.2)
            ((volume.restrict V).prod (volume.restrict V)) :=
          (hg.comp_fst.sub hg.comp_snd).aemeasurable
        have h2 : Measurable (fun q : Vec d × Vec d =>
            euclideanNorm (q.1 - q.2) ^ ((d : ℝ) + α * p.toReal)) :=
          (measurable_euclideanNorm_vec.comp (measurable_fst.sub measurable_snd)).pow_const _
        exact (((continuous_abs.measurable.comp_aemeasurable h1').pow_const _).div
          h2.aemeasurable).ennreal_ofReal
      calc ∫⁻ x in U, ENNReal.ofReal (1 - α) * ∫⁻ u in cube x s, ∫⁻ v in cube x s,
            ENNReal.ofReal (|g u - g v| ^ p.toReal /
              euclideanNorm (u - v) ^ ((d : ℝ) + α * p.toReal))
          ≤ ∫⁻ x in U, ENNReal.ofReal (1 - α) * ∫⁻ u in cube x s, ∫⁻ v in V,
            ENNReal.ofReal (|g u - g v| ^ p.toReal /
              euclideanNorm (u - v) ^ ((d : ℝ) + α * p.toReal)) :=
          setLIntegral_mono' hU fun x hx => mul_le_mul' le_rfl
            (lintegral_mono fun u => lintegral_mono_set (hUV x hx))
        _ = ENNReal.ofReal (1 - α) * ∫⁻ x in U, ∫⁻ u in cube x s, ∫⁻ v in V,
            ENNReal.ofReal (|g u - g v| ^ p.toReal /
              euclideanNorm (u - v) ^ ((d : ℝ) + α * p.toReal)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (1 - α) * (ENNReal.ofReal (s ^ d) * ∫⁻ u in V, ∫⁻ v in V,
            ENNReal.ofReal (|g u - g v| ^ p.toReal /
              euclideanNorm (u - v) ^ ((d : ℝ) + α * p.toReal))) :=
          mul_le_mul' le_rfl (lintegral_setLIntegral_cube_le hU hV hs hUV hK.lintegral_prod_right')
        _ = _ := by ring
    · simp only [sobolevSeminorm_of_one_le h1]
      exact lintegral_eLpNorm_cube_rpow_le hU hV hs hUV hp (hDg h1)

/-- **Sum over the centred cubes**: if `‖F(x)‖ ≤ A [g]_{W^{α,p}(x + s □₀)}` for every `x ∈ U`
and `x + s □₀ ⊆ V`, then `‖F‖_{L^p(U)} ≤ A s^{d/p} [g]_{W^{α,p}(V)}` (for `p = ∞` the factor
`s^{d/p}` is `1`). -/
theorem eLpNorm_le_of_centred_cubes {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    {U V : Set (Vec d)} (hU : MeasurableSet U) (hV : MeasurableSet V) {s : ℝ} (hs : 0 < s)
    (hUV : ∀ x ∈ U, cube x s ⊆ V) {g : Vec d → ℝ} {Dg : Vec d → Vec d}
    (hg : AEStronglyMeasurable g (volume.restrict V))
    (hDg : 1 ≤ α → AEStronglyMeasurable (fun x => euclideanNorm (Dg x)) (volume.restrict V))
    {F : Vec d → ℝ} (hF : AEStronglyMeasurable F (volume.restrict U)) {A : ℝ} (hA : 0 ≤ A)
    (hFx : ∀ x ∈ U, ‖F x‖ₑ ≤ ENNReal.ofReal A * sobolevSeminorm α p (cube x s) g Dg) :
    eLpNorm F p (volume.restrict U) ≤
      ENNReal.ofReal (A * (s ^ d) ^ (1 / p.toReal)) * sobolevSeminorm α p V g Dg := by
  by_cases hpt : p = ⊤
  · subst hpt
    rw [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one, eLpNorm_exponent_top hF]
    refine essSup_le_of_ae_le _ (ae_restrict_of_forall_mem hU fun x hx => ?_)
    exact (hFx x hx).trans (mul_le_mul' le_rfl (sobolevSeminorm_mono (hUV x hx) g Dg))
  · have hP : 0 < p.toReal := by
      have := ENNReal.toReal_mono hpt hp
      simp only [ENNReal.toReal_one] at this
      linarith
    have hX : 0 ≤ s ^ d := by positivity
    rw [← ENNReal.rpow_le_rpow_iff hP, ENNReal.mul_rpow_of_nonneg _ _ hP.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hX _)) hP.le,
      Real.mul_rpow hA (Real.rpow_nonneg hX _), ← Real.rpow_mul hX, one_div_mul_cancel hP.ne',
      Real.rpow_one, eLpNorm_toReal_rpow_eq_lintegral hP hF]
    calc ∫⁻ x in U, ‖F x‖ₑ ^ p.toReal
        ≤ ∫⁻ x in U, ENNReal.ofReal (A ^ p.toReal) *
            sobolevSeminorm α p (cube x s) g Dg ^ p.toReal := by
          refine setLIntegral_mono' hU fun x hx => ?_
          calc ‖F x‖ₑ ^ p.toReal
              ≤ (ENNReal.ofReal A * sobolevSeminorm α p (cube x s) g Dg) ^ p.toReal :=
                ENNReal.rpow_le_rpow (hFx x hx) hP.le
            _ = _ := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le, ENNReal.ofReal_rpow_of_nonneg hA hP.le]
      _ = ENNReal.ofReal (A ^ p.toReal) *
            ∫⁻ x in U, sobolevSeminorm α p (cube x s) g Dg ^ p.toReal :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A ^ p.toReal) *
            (ENNReal.ofReal (s ^ d) * sobolevSeminorm α p V g Dg ^ p.toReal) :=
          mul_le_mul' le_rfl (lintegral_sobolevSeminorm_cube_rpow_le hU hV hs.le hUV hP hα0 hg hDg)
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]

/-! ## The gradient of `ζ_ε ∗ g` near the centre of a cube -/

/-- For `|w - x| < ε/2`, the closed ball `B̄_ε(w)` lies in the centred cube `x + 3ε □₀`. -/
theorem mem_cube_of_euclideanNorm_le {ε : ℝ} {x w y : Vec d} (hw : euclideanNorm (w - x) < ε / 2)
    (hy : euclideanNorm (y - w) ≤ ε) : y ∈ cube x (3 * ε) := by
  intro i
  have h1 := abs_sub_le_of_euclideanNorm_le hy i
  have h2 := abs_sub_lt_of_euclideanNorm_lt hw i
  calc |y i - x i| ≤ |y i - w i| + |w i - x i| := abs_sub_le _ _ _
    _ < 3 * ε / 2 := by linarith

/-- The mollification `ζ_ε ∗ g` is differentiable at `w` if `|w - x| < ε/2` for some `x ∈ U`. -/
theorem differentiableAt_mollifierConv_centred {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cubeThickening U (3 * ε)))) {x w : Vec d} (hx : x ∈ U)
    (hw : euclideanNorm (w - x) < ε / 2) : DifferentiableAt ℝ (mollifierConv ε g) w := by
  have hV : IsOpen (cubeThickening U (3 * ε)) := isOpen_cubeThickening _ _
  have hVb := isBounded_cubeThickening hUb (3 * ε)
  have : IsFiniteMeasure (volume.restrict (cubeThickening U (3 * ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  have hint : IntegrableOn g (cubeThickening U (3 * ε)) := hg.integrable hp
  have hloc : LocallyIntegrableOn g (cubeThickening U (3 * ε)) volume := hint.locallyIntegrableOn
  have hcd := contDiffAt_mollifierConv_of_locallyIntegrableOn hε hV hloc (x := w)
    (fun y hy => cube_subset_cubeThickening_of_mem hx _ (mem_cube_of_euclideanNorm_le hw hy))
  have h1 : ContDiffAt ℝ 1 (mollifierConv ε g) w := hcd.of_le (by exact_mod_cast le_top)
  exact h1.differentiableAt (by norm_num)

/-- **The gradient of `ζ_ε ∗ g` near the centre of `Q_x = x + 3ε □₀`** (AKM 15937-15943): since
`∇ζ_ε` has integral zero, `∇(ζ_ε ∗ g) = (g - (g)_{Q_x}) ∗ ∇ζ_ε`, and for `x ∈ U`, `|w - x| < ε/2`,
`|∇(ζ_ε ∗ g)(w)| ≤ C ε^{-d-1} |Q_x|^{1 - 1/p} ‖g - (g)_{Q_x}‖_{L^p(Q_x)}`. -/
theorem exists_euclideanNorm_gradient_mollifierConv_le_centred :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ g : Vec d → ℝ,
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) → ∀ x ∈ U, ∀ w : Vec d,
      euclideanNorm (w - x) < ε / 2 →
      ENNReal.ofReal (euclideanNorm (gradient (mollifierConv ε g) w)) ≤
        ENNReal.ofReal (C * (ε ^ d)⁻¹ * ε⁻¹) *
          (eLpNorm (fun v => g v - ⨍ u in cube x (3 * ε), g u) p
              (volume.restrict (cube x (3 * ε))) *
            volume (cube x (3 * ε)) ^ (1 - 1 / p.toReal)) := by
  obtain ⟨C, hC, hG⟩ := exists_enorm_euclideanNorm_gradient_mollifierConv_le (d := d)
  refine ⟨C, hC, fun U hUb ε hε p hp g hg x hx w hw => ?_⟩
  have hV : IsOpen (cubeThickening U (3 * ε)) := isOpen_cubeThickening _ _
  have hVb := isBounded_cubeThickening hUb (3 * ε)
  have : IsFiniteMeasure (volume.restrict (cubeThickening U (3 * ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  have hint : IntegrableOn g (cubeThickening U (3 * ε)) := hg.integrable hp
  have hloc : LocallyIntegrableOn g (cubeThickening U (3 * ε)) volume := hint.locallyIntegrableOn
  have hQV : cube x (3 * ε) ⊆ cubeThickening U (3 * ε) := cube_subset_cubeThickening_of_mem hx _
  have hgQ : MemLp g p (volume.restrict (cube x (3 * ε))) :=
    hg.mono_measure (Measure.restrict_mono hQV le_rfl)
  have : IsFiniteMeasure (volume.restrict (cube x (3 * ε))) := isFiniteMeasure_restrict_cube _ _
  have h1 := hG ε hε _ hV g hloc w (fun y hy => hQV (mem_cube_of_euclideanNorm_le hw hy))
    (cube x (3 * ε)) (measurableSet_cube_eq _ _)
    (fun y hy => mem_cube_of_euclideanNorm_le hw (le_of_lt (show euclideanNorm (y - w) < ε from hy)))
    (hgQ.integrable hp) (⨍ u in cube x (3 * ε), g u)
  rw [Real.enorm_eq_ofReal (show 0 ≤ euclideanNorm _ from Real.sqrt_nonneg _)] at h1
  exact h1.trans (mul_le_mul' le_rfl (lintegral_enorm_sub_le_of_cube hp hgQ _))

/-- **The mean value inequality** (AKM 15937): if `F` is differentiable on the segment `[x, y]` and
`|∇F| ≤ M` there, then `|F(y) - F(x)| ≤ |y - x| M`. -/
theorem abs_sub_le_of_euclideanNorm_gradient_le {F : Vec d → ℝ} {x y : Vec d} {M : ℝ}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ F (x + t • (y - x)))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, euclideanNorm (gradient F (x + t • (y - x))) ≤ M) :
    |F y - F x| ≤ euclideanNorm (y - x) * M := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => F (x + t • (y - x)))
      (fderiv ℝ F (x + t • (y - x)) (y - x)) (Set.Icc 0 1) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact ((hF t ht).hasFDerivAt.comp_hasDerivAt t hl).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖fderiv ℝ F (x + t • (y - x)) (y - x)‖ ≤ euclideanNorm (y - x) * M := by
    intro t ht
    rw [Real.norm_eq_abs, fderiv_apply_eq_dot_gradient_left]
    exact (abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hM t (Set.Ico_subset_Icc_self ht)) (Real.sqrt_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simpa [Real.norm_eq_abs] using h

/-- **A near pair** (AKM 15936-15943): for `x ∈ U` and `|y - x| < ε/2`, by the mean value inequality
along `[x, y] ⊆ B_{ε/2}(x)`,
`|(ζ_ε ∗ g)(x) - (ζ_ε ∗ g)(y)| ≤ C ε^{-d-1} |y - x| |Q_x|^{1 - 1/p} ‖g - (g)_{Q_x}‖_{L^p(Q_x)}`. -/
theorem exists_enorm_mollifierConv_sub_le_near :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ g : Vec d → ℝ,
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) → ∀ x ∈ U, ∀ y : Vec d,
      euclideanNorm (y - x) < ε / 2 →
      ‖mollifierConv ε g x - mollifierConv ε g y‖ₑ ≤
        ENNReal.ofReal (C * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (y - x)) *
          (eLpNorm (fun v => g v - ⨍ u in cube x (3 * ε), g u) p
              (volume.restrict (cube x (3 * ε))) *
            volume (cube x (3 * ε)) ^ (1 - 1 / p.toReal)) := by
  obtain ⟨C, hC, hG⟩ := exists_euclideanNorm_gradient_mollifierConv_le_centred (d := d)
  refine ⟨C, hC, fun U hUb ε hε p hp g hg x hx y hy => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = eLpNorm (fun v => g v - ⨍ u in cube x (3 * ε), g u) p
      (volume.restrict (cube x (3 * ε))) * volume (cube x (3 * ε)) ^ (1 - 1 / p.toReal) :=
    ⟨_, rfl⟩
  rw [← hM]
  have hQV : cube x (3 * ε) ⊆ cubeThickening U (3 * ε) := cube_subset_cubeThickening_of_mem hx _
  have hgQ : MemLp g p (volume.restrict (cube x (3 * ε))) :=
    hg.mono_measure (Measure.restrict_mono hQV le_rfl)
  have : IsFiniteMeasure (volume.restrict (cube x (3 * ε))) := isFiniteMeasure_restrict_cube _ _
  have hMt : M ≠ ⊤ := by
    rw [hM]
    exact ENNReal.mul_ne_top (hgQ.sub (memLp_const _)).eLpNorm_lt_top.ne
      (ENNReal.rpow_ne_top_of_nonneg (by linarith [(one_div_toReal_mem hp).2])
        (volume_cube_lt_top _ _).ne)
  have hK : 0 ≤ C * (ε ^ d)⁻¹ * ε⁻¹ := by positivity
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, euclideanNorm (x + t • (y - x) - x) < ε / 2 := by
    intro t ht
    rw [add_sub_cancel_left, euclideanNorm_smul_eq, abs_of_nonneg ht.1]
    calc t * euclideanNorm (y - x) ≤ 1 * euclideanNorm (y - x) :=
          mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)
      _ < ε / 2 := by rwa [one_mul]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      euclideanNorm (gradient (mollifierConv ε g) (x + t • (y - x))) ≤
        C * (ε ^ d)⁻¹ * ε⁻¹ * M.toReal := by
    intro t ht
    have h := hG U hUb ε hε p hp g hg x hx _ (hseg t ht)
    rw [← hM] at h
    have h2 : ENNReal.ofReal (euclideanNorm (gradient (mollifierConv ε g) (x + t • (y - x)))) ≤
        ENNReal.ofReal (C * (ε ^ d)⁻¹ * ε⁻¹ * M.toReal) := by
      rwa [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hMt]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK ENNReal.toReal_nonneg)).1 h2
  have h := abs_sub_le_of_euclideanNorm_gradient_le
    (fun t ht => differentiableAt_mollifierConv_centred hUb hε hp hg hx (hseg t ht)) hbound
  rw [enorm_sub_rev, Real.enorm_eq_ofReal_abs]
  calc ENNReal.ofReal |mollifierConv ε g y - mollifierConv ε g x|
      ≤ ENNReal.ofReal (euclideanNorm (y - x) * (C * (ε ^ d)⁻¹ * ε⁻¹ * M.toReal)) :=
        ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal (C * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (y - x)) * M := by
        rw [show euclideanNorm (y - x) * (C * (ε ^ d)⁻¹ * ε⁻¹ * M.toReal) =
            C * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (y - x) * M.toReal by ring,
          ENNReal.ofReal_mul (mul_nonneg hK (show 0 ≤ euclideanNorm (y - x) from Real.sqrt_nonneg _)),
          ENNReal.ofReal_toReal hMt]

/-- **A near pair, with the Poincaré inequality on the centred cube** (AKM 15937-15943): for `x ∈ U`
and `|y - x| < ε/2`,
`|(ζ_ε ∗ g)(x) - (ζ_ε ∗ g)(y)| ≤ C ε^{α-1} |3ε □₀|^{-1/p} |y - x| [g]_{W^{α,p}(x + 3ε □₀)}`. -/
theorem exists_enorm_mollifierConv_sub_le_seminorm {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) → ∀ x ∈ U, ∀ y : Vec d,
      euclideanNorm (y - x) < ε / 2 →
      ‖mollifierConv ε g x - mollifierConv ε g y‖ₑ ≤
        ENNReal.ofReal (C * ε ^ (α - 1) * ((3 * ε) ^ d) ^ (-(1 / p.toReal)) *
          euclideanNorm (y - x)) * sobolevSeminorm α p (cube x (3 * ε)) g Dg := by
  obtain ⟨CN, hCN, hN⟩ := exists_enorm_mollifierConv_sub_le_near (d := d)
  obtain ⟨CP, hCP0, hCP⟩ := exists_eLpNorm_sub_setAverage_cube_le (d := d) (α := α) (p := p)
    hp hα0 hα1
  refine ⟨CN * CP * 3 ^ α * 3 ^ d, by positivity, ?_⟩
  intro U hUb ε hε g Dg hg hDg x hx y hy
  have hs : (0 : ℝ) < 3 * ε := by positivity
  have hQV : cube x (3 * ε) ⊆ cubeThickening U (3 * ε) := cube_subset_cubeThickening_of_mem hx _
  have hgQ : MemLp g p (volume.restrict (cube x (3 * ε))) :=
    hg.mono_measure (Measure.restrict_mono hQV le_rfl)
  have h1 := hN U hUb ε hε p hp g hg x hx y hy
  have h2 := hCP x (3 * ε) hs g Dg hgQ (fun h => (hDg h).mono hQV)
  have hr := one_div_toReal_mem hp
  have hvol : volume (cube x (3 * ε)) ^ (1 - 1 / p.toReal) =
      ENNReal.ofReal (((3 * ε) ^ d) ^ (1 - 1 / p.toReal)) := by
    rw [volume_cube_eq_ofReal_pow, ← ENNReal.ofReal_pow hs.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith [hr.2])]
  have hr0 : 0 ≤ euclideanNorm (y - x) := Real.sqrt_nonneg _
  have hreal : CN * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (y - x) * (CP * (3 * ε) ^ α) *
      ((3 * ε) ^ d) ^ (1 - 1 / p.toReal) =
      CN * CP * 3 ^ α * 3 ^ d * ε ^ (α - 1) * ((3 * ε) ^ d) ^ (-(1 / p.toReal)) *
        euclideanNorm (y - x) := by
    rw [← centred_const_eq' (d := d) (C1 := CN) (C2 := CP) (α := α) (r := 1 / p.toReal) hε]
    ring
  calc _ ≤ _ := h1
    _ ≤ ENNReal.ofReal (CN * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (y - x)) *
        ((ENNReal.ofReal (CP * (3 * ε) ^ α) * sobolevSeminorm α p (cube x (3 * ε)) g Dg) *
          ENNReal.ofReal (((3 * ε) ^ d) ^ (1 - 1 / p.toReal))) := by
        rw [hvol]
        gcongr
    _ = ENNReal.ofReal (CN * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (y - x) * (CP * (3 * ε) ^ α) *
          ((3 * ε) ^ d) ^ (1 - 1 / p.toReal)) * sobolevSeminorm α p (cube x (3 * ε)) g Dg := by
        have hK0 : 0 ≤ CN * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (y - x) := mul_nonneg (by positivity) hr0
        have hP0 : 0 ≤ CP * (3 * ε) ^ α := by positivity
        rw [ENNReal.ofReal_mul (mul_nonneg hK0 hP0), ENNReal.ofReal_mul hK0]
        ring
    _ = _ := by rw [hreal]

/-! ## The case `β = 1` -/

/-- **(6.32) for `β = 1`** ("the case `β = 1` is similar", AKM 15935): by the bound of
`∇(ζ_ε ∗ g) = (g - (g)_{Q_x}) ∗ ∇ζ_ε` at `x ∈ U`, the Poincaré inequality on `Q_x = x + 3ε □₀`
and the Fubini step, `‖∇(ζ_ε ∗ g)‖_{L^p(U)} ≤ C ε^{α-1} [g]_{W^{α,p}(U + 3ε □₀)}`. -/
theorem exists_eLpNorm_gradient_mollifierConv_le {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) →
      eLpNorm (fun x => euclideanNorm (gradient (mollifierConv ε g) x)) p (volume.restrict U) ≤
        ENNReal.ofReal (C * ε ^ (α - 1)) *
          sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by
  obtain ⟨CG, hCG, hG⟩ := exists_euclideanNorm_gradient_mollifierConv_le_centred (d := d)
  obtain ⟨CP, hCP0, hCP⟩ := exists_eLpNorm_sub_setAverage_cube_le (d := d) (α := α) (p := p)
    hp hα0 hα1
  refine ⟨CG * CP * 3 ^ α * 3 ^ d, by positivity, ?_⟩
  intro U hU hUb ε hε g Dg hg hDg
  have hs : (0 : ℝ) < 3 * ε := by positivity
  have hUV : ∀ x ∈ U, cube x (3 * ε) ⊆ cubeThickening U (3 * ε) := fun x hx =>
    cube_subset_cubeThickening_of_mem hx _
  have hFm := aestronglyMeasurable_euclideanNorm_gradient_mollifierConv hU hUb hε hp hg
  have hr := one_div_toReal_mem hp
  have hA : 0 ≤ CG * (ε ^ d)⁻¹ * ε⁻¹ * (CP * (3 * ε) ^ α) * ((3 * ε) ^ d) ^ (1 - 1 / p.toReal) := by
    positivity
  have hpt : ∀ x ∈ U, ‖euclideanNorm (gradient (mollifierConv ε g) x)‖ₑ ≤
      ENNReal.ofReal (CG * (ε ^ d)⁻¹ * ε⁻¹ * (CP * (3 * ε) ^ α) *
        ((3 * ε) ^ d) ^ (1 - 1 / p.toReal)) * sobolevSeminorm α p (cube x (3 * ε)) g Dg := by
    intro x hx
    have hgQ := hg.mono_measure (Measure.restrict_mono (hUV x hx) le_rfl)
    have hxx : euclideanNorm (x - x) < ε / 2 := by
      have : euclideanNorm (x - x) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      rw [this]
      positivity
    have h1 := hG U hUb ε hε p hp g hg x hx x hxx
    have h2 := hCP x (3 * ε) hs g Dg hgQ (fun h => (hDg h).mono (hUV x hx))
    have hvol : volume (cube x (3 * ε)) ^ (1 - 1 / p.toReal) =
        ENNReal.ofReal (((3 * ε) ^ d) ^ (1 - 1 / p.toReal)) := by
      rw [volume_cube_eq_ofReal_pow, ← ENNReal.ofReal_pow hs.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith [hr.2])]
    rw [Real.enorm_eq_ofReal (show 0 ≤ euclideanNorm _ from Real.sqrt_nonneg _)]
    calc _ ≤ _ := h1
      _ ≤ ENNReal.ofReal (CG * (ε ^ d)⁻¹ * ε⁻¹) *
          ((ENNReal.ofReal (CP * (3 * ε) ^ α) * sobolevSeminorm α p (cube x (3 * ε)) g Dg) *
            ENNReal.ofReal (((3 * ε) ^ d) ^ (1 - 1 / p.toReal))) := by
          rw [hvol]
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ CG * (ε ^ d)⁻¹ * ε⁻¹ * (CP * (3 * ε) ^ α)),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ CG * (ε ^ d)⁻¹ * ε⁻¹)]
          ring
  have h := eLpNorm_le_of_centred_cubes hp hα0 hU.measurableSet (measurableSet_cubeThickening _ _)
    hs hUV hg.aestronglyMeasurable
    (fun h => aestronglyMeasurable_euclideanNorm_of_hasWeakGradient (hDg (le_antisymm hα1 h)))
    hFm hA hpt
  refine h.trans (le_of_eq ?_)
  rw [centred_const_eq hε]

end QSH
