import QuantitativeStochasticHomogenization.Ch08.Sec01.FluxEnergy
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Approx
import EllipticRegularity.Parabolic.Rescale.SpatialRestrict
import EllipticRegularity.Parabolic.Sobolev.ParabolicSlices
import QuantitativeStochasticHomogenization.AppC.VanishingSobolevPoincare

/-!
# The Sobolev–Poincaré inequality on the time slices of a parabolic cylinder

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2: the parabolic Meyers estimate (8.17) (AKM 19150-19163), which the book does not prove
("it is quite close to that of the elliptic version presented in Appendix C (cf. Theorem C.7). A
complete proof of the parabolic Meyers estimate can be found in [7, Proposition B.2]").
It is used in the proof of Lemma 8.4 (AKM 19269, 19303) and Lemma 8.6 (AKM 19446).

The parabolic Gehring argument behind (8.17) needs a Sobolev–Poincaré inequality on the time
slices of a cylinder `Q = B_r(x₀) × (t₀ - r², t₀]` in which the time oscillation of the slice means
is controlled through the equation. This file proves it for a weak solution of `∂ₜu = ∇·G`:
there is `C(d)` and a constant `c` such that, for almost every `τ ∈ (t₀ - r², t₀]`,

`‖u(·, τ) - c‖_{L̲²(B_r(x₀))} ≤ C r ‖∇u(·, τ)‖_{L̲^{2_*}(B_r(x₀))} + C r ⨍_Q |G|`

(`exists_parabolicSobolevPoincare_slice`). The proof is the standard one:

* the slice means `m(τ) = ∫ u(x, τ) ζ(x) dx` against a mollifier `ζ` of unit mass supported in
  `B_r(x₀)` satisfy `m(t) - m(s) = -∫_s^t ∫ G · ∇ζ` (`fluxWeakSlice`), so that
  `|m(τ) - m(t₀)| ≤ C r ⨍_Q |G|` (`abs_sliceMean_sub_le`);
* on each slice, `|⨍_B u(·, τ) - m(τ)| ≤ C ‖u(·, τ) - ⨍_B u(·, τ)‖_{L̲²(B)}`
  (`ofReal_abs_setAverage_sub_integral_zeta_le`), and the elliptic Sobolev–Poincaré inequality
  `exists_sobolevPoincare_ball` bounds the last norm by `C r ‖∇u(·, τ)‖_{L̲^{2_*}(B)}`.

The constant is `c = m(t₀)`.

For the zero extension of a solution of the Cauchy–Dirichlet problem no mean is subtracted:

* at the initial time, `exists_parabolicSobolevPoincare_slice_initial`: when the slice means tend
  to `0` as `t ↓ t₀`, the same argument with `c = 0` bounds `‖u(·, τ)‖_{L̲²(B)}`;
* at the lateral boundary, `exists_parabolicSobolevPoincare_slice_lateral`: when the slices are in
  `H¹₀(U)` and `|B \ U| ≥ θ |B|`, the vanishing Sobolev–Poincaré inequality
  `sobolevPoincare_of_vanishing` applies on each slice.
-/

open MeasureTheory Set Filter
open PDE.Parabolic.Energy PDE.Parabolic.WeakSlice
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The mollifier at scale `a` -/

/-- The mollifier at scale `a` is the rescaled unit mollifier:
`kern a y = a^{-d} kern 1 (y / a)`. -/
theorem kern_eq_inv_pow_mul_kern_one (a : ℝ) (y : Vec d) :
    kern a y = (a ^ d)⁻¹ * kern 1 (a⁻¹ • y) := by
  show (a ^ d)⁻¹ * PDE.unitConvexApproxKernel (a⁻¹ • y) =
    (a ^ d)⁻¹ * (((1 : ℝ) ^ d)⁻¹ * PDE.unitConvexApproxKernel ((1 : ℝ)⁻¹ • (a⁻¹ • y)))
  simp

/-- The derivative of the mollifier at scale `a`:
`∂_e kern a (y) = a^{-d} a^{-1} ∂_e kern 1 (y / a)`. -/
theorem fderiv_kern_eq (a : ℝ) (y e : Vec d) :
    fderiv ℝ (kern a) y e = (a ^ d)⁻¹ * (a⁻¹ * fderiv ℝ (kern 1) (a⁻¹ • y) e) := by
  have hk : kern (d := d) a = fun y => (a ^ d)⁻¹ * kern 1 (a⁻¹ • y) :=
    funext (kern_eq_inv_pow_mul_kern_one a)
  have h1 : HasFDerivAt (kern (d := d) 1) (fderiv ℝ (kern 1) (a⁻¹ • y)) (a⁻¹ • y) :=
    (((kern_smooth (d := d) 1).differentiable (by simp)) _).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Vec d => a⁻¹ • y) (a⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) y :=
    (hasFDerivAt_id y).const_smul a⁻¹
  have h3 : HasFDerivAt (fun y : Vec d => (a ^ d)⁻¹ * kern 1 (a⁻¹ • y))
      ((a ^ d)⁻¹ • (fderiv ℝ (kern 1) (a⁻¹ • y)).comp
        (a⁻¹ • ContinuousLinearMap.id ℝ (Vec d))) y :=
    (h1.comp y h2).const_mul _
  rw [hk, h3.fderiv]
  simp [smul_eq_mul]

/-- A bound `K` of the unit mollifier and of its first partial derivatives. -/
theorem exists_kern_one_bounds :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ y : Vec d, |kern 1 y| ≤ K) ∧
      ∀ (i : Fin d) (y : Vec d), |fderiv ℝ (kern 1) y (PDE.basisVec i)| ≤ K := by
  obtain ⟨K0, hK0⟩ := kern_bound (d := d) one_pos
  have h := fun i : Fin d => kern_fderiv_bound (d := d) one_pos (PDE.basisVec i)
  choose K1 hK1 using h
  have hs : 0 ≤ ∑ i, |K1 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨|K0| + ∑ i, |K1 i|, add_nonneg (abs_nonneg _) hs, fun y => ?_, fun i y => ?_⟩
  · exact (hK0 y).trans ((le_abs_self K0).trans (le_add_of_nonneg_right hs))
  · refine (hK1 i y).trans ((le_abs_self _).trans ?_)
    refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
    exact Finset.single_le_sum (f := fun j => |K1 j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)

/-- `|ζ| ≤ a^{-d} K` for `ζ = zeta a x`. -/
theorem abs_zeta_le {K : ℝ} (hK : ∀ y : Vec d, |kern 1 y| ≤ K) {a : ℝ} (ha : 0 < a)
    (x y : Vec d) : |zeta a x y| ≤ (a ^ d)⁻¹ * K := by
  have hpos : 0 < (a ^ d)⁻¹ := inv_pos.2 (pow_pos ha d)
  show |kern a (x - y)| ≤ _
  rw [kern_eq_inv_pow_mul_kern_one, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left (hK _) hpos.le

/-- `|∂ᵢζ| ≤ a^{-d} a^{-1} K` for `ζ = zeta a x`. -/
theorem abs_spaceGradC1_zeta_le {K : ℝ}
    (hK : ∀ (i : Fin d) (y : Vec d), |fderiv ℝ (kern 1) y (PDE.basisVec i)| ≤ K) {a : ℝ}
    (ha : 0 < a) (x y : Vec d) (i : Fin d) :
    |PDE.spaceGradC1 (zeta a x) y i| ≤ (a ^ d)⁻¹ * (a⁻¹ * K) := by
  have h1 : 0 < (a ^ d)⁻¹ := inv_pos.2 (pow_pos ha d)
  have h2 : 0 < a⁻¹ := inv_pos.2 ha
  show |fderiv ℝ (zeta a x) y (PDE.basisVec i)| ≤ _
  rw [fderiv_zeta, abs_neg, fderiv_kern_eq, abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK _ _) h2.le) h1.le

/-- `ζ = zeta a x` has unit mass. -/
theorem integral_zeta {a : ℝ} (ha : 0 < a) (x : Vec d) : ∫ y, zeta a x y = 1 := by
  show ∫ y, kern a (x - y) = 1
  rw [integral_sub_left_eq_self (kern (d := d) a) volume x]
  exact integral_kern ha

/-! ## The time oscillation of the slice means -/

private theorem volume_prod_Ioc_lt_top {B : Set (Vec d)} (hB : volume B < ⊤) (s t : ℝ) :
    volume (B ×ˢ Ioc s t) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top hB (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)

private theorem integrableOn_norm_of_memLp {U : Set (Vec d)} {I : Set ℝ}
    {G : Vec d × ℝ → Vec d} (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ I)))
    {S : Set (Vec d × ℝ)} (hSUI : S ⊆ U ×ˢ I) (hS : volume S < ⊤) :
    IntegrableOn (fun z => ‖G z‖) S := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.ne
  exact (((memLp_pi_iff.2 hG).mono_measure (Measure.restrict_mono hSUI le_rfl)).integrable
    one_le_two).norm

/-- **The oscillation in time of a slice mean.** For a weak solution of `∂ₜu = ∇·G` with
`G ∈ L²(U × I)`, a `C¹` function `ζ` with compact support in `B ⊆ U` and `|∂ᵢζ| ≤ L`:
`|∫_U u(t) ζ - ∫_U u(s) ζ| ≤ d L ∫_{B × (s, t]} |G|`. -/
theorem abs_sliceMean_sub_le {U : Set (Vec d)} {I : Set ℝ} (hU : IsOpen U) (hI : I.OrdConnected)
    (u : PDE.ParH1Function U I) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ I)))
    (hu : IsParabolicFluxSolution U I u G) {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) {B : Set (Vec d)} (hBm : MeasurableSet B) (hBfin : volume B < ⊤)
    (hζB : tsupport ζ ⊆ B) (hBU : B ⊆ U) {L : ℝ} (hL : ∀ x i, |PDE.spaceGradC1 ζ x i| ≤ L)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) :
    |(∫ x in U, u.toFun (x, t) * ζ x) - ∫ x in U, u.toFun (x, s) * ζ x| ≤
      d * L * ∫ z in B ×ˢ Ioc s t, ‖G z‖ := by
  obtain ⟨hint, heq⟩ := fluxWeakSlice hU hI u hG hu hζ hζc (hζB.trans hBU) hs ht hst
  rw [heq, abs_neg]
  have hzero : ∀ z : Vec d × ℝ, z.1 ∉ B → dot (G z) (PDE.spaceGradC1 ζ z.1) = 0 := by
    intro z hz
    have hz' : z.1 ∉ tsupport ζ := fun h => hz (hζB h)
    simp [spaceGradC1_eq_zero_of_notMem hz', dot]
  have hsub : B ×ˢ Ioc s t ⊆ U ×ˢ Ioc s t := prod_mono hBU subset_rfl
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU.measurableSet.prod measurableSet_Ioc)
    hsub (fun z hz => hzero z (fun h => hz.2 ⟨h, hz.1.2⟩))]
  have hGB : IntegrableOn (fun z => ‖G z‖) (B ×ˢ Ioc s t) :=
    integrableOn_norm_of_memLp hG
      (prod_mono hBU (fun τ hτ => hI.out hs ht ⟨hτ.1.le, hτ.2⟩))
      (volume_prod_Ioc_lt_top hBfin s t)
  have hfB : IntegrableOn (fun z : Vec d × ℝ => dot (G z) (PDE.spaceGradC1 ζ z.1))
      (B ×ˢ Ioc s t) := hint.mono_set hsub
  calc |∫ z in B ×ˢ Ioc s t, dot (G z) (PDE.spaceGradC1 ζ z.1)|
      ≤ ∫ z in B ×ˢ Ioc s t, |dot (G z) (PDE.spaceGradC1 ζ z.1)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z in B ×ˢ Ioc s t, d * L * ‖G z‖ := by
        refine setIntegral_mono_on hfB.abs (hGB.const_mul _) (hBm.prod measurableSet_Ioc)
          fun z _ => ?_
        unfold dot
        calc |∑ i, G z i * PDE.spaceGradC1 ζ z.1 i|
            ≤ ∑ i, |G z i * PDE.spaceGradC1 ζ z.1 i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, ‖G z‖ * L := Finset.sum_le_sum fun i _ => by
              have hi : |G z i| ≤ ‖G z‖ := by
                have := norm_le_pi_norm (G z) i
                rwa [Real.norm_eq_abs] at this
              rw [abs_mul]
              exact mul_le_mul hi (hL _ _) (abs_nonneg _) (norm_nonneg _)
          _ = d * L * ‖G z‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    _ = d * L * ∫ z in B ×ˢ Ioc s t, ‖G z‖ := integral_const_mul _ _

/-! ## The slice estimate -/

private theorem euclideanNorm_le_succ_mul_norm_aux (v : Vec d) :
    euclideanNorm v ≤ (d + 1) * ‖v‖ := by
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (d + 1) * ‖v‖)]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  have h1 : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs (v i)) ▸ norm_le_pi_norm v i) 2
  calc ∑ i, v i * v i ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = d * ‖v‖ ^ 2 := by simp
    _ ≤ ((d + 1) * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]

/-- The mollifier of the slice means lives at the scale `r / (2(d + 1))`: the closed ball of the
supremum norm of this radius lies in the Euclidean ball `B_r(x₀)`. -/
private theorem closedBall_subset_ball_kernelScale (x₀ : Vec d) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall x₀ (r / (2 * (d + 1))) ⊆ ball x₀ r := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  show euclideanNorm (y - x₀) < r
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  calc euclideanNorm (y - x₀) ≤ (d + 1) * ‖y - x₀‖ := euclideanNorm_le_succ_mul_norm_aux _
    _ ≤ (d + 1) * (r / (2 * (d + 1))) := mul_le_mul_of_nonneg_left hy hd1.le
    _ = r / 2 := by field_simp
    _ < r := by linarith

/-- **The slice mean and the weighted mean.** For `w ∈ L²(B_r(x₀))` and
`ζ = zeta (r / (2(d + 1))) x₀` (unit mass, supported in `B_r(x₀)`, `|ζ| ≤ (r / (2(d + 1)))^{-d} K`):
`|⨍_B w - ∫_B w ζ| ≤ |B_1| (2(d + 1))^d K ‖w - ⨍_B w‖_{L̲²(B)}`. -/
theorem ofReal_abs_setAverage_sub_integral_zeta_le {K : ℝ}
    (hK : ∀ y : Vec d, |kern 1 y| ≤ K) {x₀ : Vec d} {r : ℝ} (hr : 0 < r) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict (ball x₀ r))) :
    ENNReal.ofReal |(⨍ x in ball x₀ r, w x) -
        ∫ x in ball x₀ r, w x * zeta (r / (2 * (d + 1))) x₀ x| ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) 1) * (2 * (d + 1)) ^ d * K) *
        PDE.eLpMeanNormOn (ball x₀ r) 2 (fun x => w x - ⨍ x' in ball x₀ r, w x') := by
  set B := ball x₀ r with hBdef
  set a : ℝ := r / (2 * (d + 1)) with hadef
  set ζ := zeta a x₀ with hζdef
  set wb := ⨍ x' in B, w x' with hwb
  set g : Vec d → ℝ := fun x => w x - wb with hg
  set ω : ℝ := volume.real (ball (0 : Vec d) 1) with hωdef
  have ha : 0 < a := div_pos hr (by positivity)
  have hVpos : 0 < volume B := volume_ball_pos x₀ hr
  have hVtop : volume B < ⊤ := volume_ball_lt_top x₀ r
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hVtop.ne
  have hprob : IsProbabilityMeasure (PDE.normalizedVolumeOn B) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hVpos hVtop
  have hzero : ∀ x, x ∉ B → ζ x = 0 := fun x hx =>
    zeta_eq_zero ha (fun h => hx (closedBall_subset_ball_kernelScale x₀ hr h))
  have hζcont : Continuous ζ := (zeta_contDiff_one a x₀).continuous
  have hζint : Integrable ζ :=
    hζcont.integrable_of_hasCompactSupport (zeta_hasCompactSupport ha x₀)
  have hζB : ∫ x in B, ζ x = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact integral_zeta ha x₀
  have hwint : Integrable w (volume.restrict B) := hw.integrable one_le_two
  set M : ℝ := (a ^ d)⁻¹ * K with hMdef
  have hbd : ∀ x, ‖ζ x‖ ≤ M := fun x => by
    rw [Real.norm_eq_abs]
    exact abs_zeta_le hK ha x₀ x
  have heq : wb - ∫ x in B, w x * ζ x = -∫ x in B, g x * ζ x := by
    have h1 : Integrable (fun x => w x * ζ x) (volume.restrict B) :=
      hwint.mul_bdd hζcont.aestronglyMeasurable (Eventually.of_forall hbd)
    have h2 : Integrable (fun x => wb * ζ x) (volume.restrict B) :=
      hζint.integrableOn.const_mul wb
    simp_rw [hg, sub_mul]
    rw [integral_sub h1 h2, integral_const_mul, hζB, mul_one]
    ring
  rw [heq, abs_neg, ← Real.enorm_eq_ofReal_abs]
  have hV : volume B = ENNReal.ofReal (r ^ d * ω) := by
    rw [← ENNReal.ofReal_toReal hVtop.ne, ← measureReal_def, hBdef,
      volume_real_ball_eq_pow_mul x₀ hr]
  have hlin : ∫⁻ x in B, ‖g x‖ₑ = volume B * ∫⁻ x, ‖g x‖ₑ ∂(PDE.normalizedVolumeOn B) := by
    rw [PDE.normalizedVolumeOn, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hVpos.ne' hVtop.ne, one_mul]
  have hL1 : ∫⁻ x, ‖g x‖ₑ ∂(PDE.normalizedVolumeOn B) ≤ PDE.eLpMeanNormOn B 2 g := by
    have hgm : AEStronglyMeasurable g (PDE.normalizedVolumeOn B) :=
      (hw.aestronglyMeasurable.sub aestronglyMeasurable_const).smul_measure _
    rw [← eLpNorm_one_eq_lintegral_enorm hgm]
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have hω0 : 0 ≤ ω := measureReal_nonneg
  have hM : r ^ d * ω * M = ω * (2 * (d + 1)) ^ d * K := by
    have hrd : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
    calc r ^ d * ω * M = ω * (2 * (d + 1)) ^ d * K * (r ^ d * (r ^ d)⁻¹) := by
          rw [hMdef, hadef, div_pow, inv_div]
          ring
      _ = ω * (2 * (d + 1)) ^ d * K := by rw [mul_inv_cancel₀ hrd, mul_one]
  calc ‖∫ x in B, g x * ζ x‖ₑ ≤ ∫⁻ x in B, ‖g x * ζ x‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x in B, ‖g x‖ₑ * ENNReal.ofReal M := lintegral_mono fun x => by
        rw [enorm_mul]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hbd x)
    _ = (∫⁻ x in B, ‖g x‖ₑ) * ENNReal.ofReal M := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ volume B * PDE.eLpMeanNormOn B 2 g * ENNReal.ofReal M := by
        rw [hlin]
        gcongr
    _ = ENNReal.ofReal (ω * (2 * (d + 1)) ^ d * K) * PDE.eLpMeanNormOn B 2 g := by
        rw [hV, mul_right_comm, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr.le d) hω0), hM]

/-- **The slice estimate.** For `w ∈ L²(B_r(x₀))`, `ζ = zeta (r / (2(d + 1))) x₀` and a constant
`c` with `|∫_B w ζ - c| ≤ X`:
`‖w - c‖_{L̲²(B)} ≤ (1 + |B_1| (2(d + 1))^d K) ‖w - ⨍_B w‖_{L̲²(B)} + X`. -/
theorem eLpMeanNormOn_sub_le_of_abs_integral_zeta_sub_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y : Vec d, |kern 1 y| ≤ K) {x₀ : Vec d} {r : ℝ} (hr : 0 < r) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict (ball x₀ r))) {c X : ℝ}
    (hc : |(∫ x in ball x₀ r, w x * zeta (r / (2 * (d + 1))) x₀ x) - c| ≤ X) :
    PDE.eLpMeanNormOn (ball x₀ r) 2 (fun x => w x - c) ≤
      ENNReal.ofReal (1 + volume.real (ball (0 : Vec d) 1) * (2 * (d + 1)) ^ d * K) *
        PDE.eLpMeanNormOn (ball x₀ r) 2 (fun x => w x - ⨍ x' in ball x₀ r, w x') +
      ENNReal.ofReal X := by
  have hmean := ofReal_abs_setAverage_sub_integral_zeta_le hK hr hw
  set B := ball x₀ r with hBdef
  set wb := ⨍ x' in B, w x' with hwb
  set E := PDE.eLpMeanNormOn B 2 (fun x => w x - wb) with hEdef
  set k : ℝ := volume.real (ball (0 : Vec d) 1) * (2 * (d + 1)) ^ d * K with hkdef
  have hVpos : 0 < volume B := volume_ball_pos x₀ hr
  have hVtop : volume B < ⊤ := volume_ball_lt_top x₀ r
  have hprob : IsProbabilityMeasure (PDE.normalizedVolumeOn B) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hVpos hVtop
  have hk0 : 0 ≤ k :=
    mul_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg (by positivity) d)) hK0
  have hX : 0 ≤ X := (abs_nonneg _).trans hc
  have hsplit : PDE.eLpMeanNormOn B 2 (fun x => w x - c) ≤ E + ENNReal.ofReal |wb - c| := by
    have hconst : eLpNorm (fun _ : Vec d => wb - c) 2 (PDE.normalizedVolumeOn B) =
        ENNReal.ofReal |wb - c| := by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ,
        ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs]
    have hfun : (fun x => w x - c) = fun x => (w x - wb) + (wb - c) := funext fun x => by ring
    rw [hfun]
    exact (eLpNorm_add_le (f := fun x => w x - wb) (g := fun _ => wb - c) one_le_two).trans
      (add_le_add le_rfl hconst.le)
  have hwc : ENNReal.ofReal |wb - c| ≤ ENNReal.ofReal k * E + ENNReal.ofReal X := by
    have h1 : |wb - c| ≤ |wb - ∫ x in B, w x * zeta (r / (2 * (d + 1))) x₀ x| + X :=
      (abs_sub_le wb (∫ x in B, w x * zeta (r / (2 * (d + 1))) x₀ x) c).trans
        (add_le_add le_rfl hc)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) hX]
    exact add_le_add hmean le_rfl
  calc PDE.eLpMeanNormOn B 2 (fun x => w x - c)
      ≤ E + (ENNReal.ofReal k * E + ENNReal.ofReal X) :=
        hsplit.trans (add_le_add le_rfl hwc)
    _ = ENNReal.ofReal (1 + k) * E + ENNReal.ofReal X := by
        rw [ENNReal.ofReal_add zero_le_one hk0, ENNReal.ofReal_one]
        ring

private theorem le_ofReal_mul_add_ofReal {L E Gr : ℝ≥0∞} {k P C r X Y : ℝ} (hk : 0 ≤ k)
    (hr : 0 ≤ r) (h1 : L ≤ ENNReal.ofReal k * E + ENNReal.ofReal X)
    (hE : E ≤ ENNReal.ofReal (P * r) * Gr) (hkP : k * P ≤ C) (hX : X ≤ Y) :
    L ≤ ENNReal.ofReal (C * r) * Gr + ENNReal.ofReal Y := by
  refine h1.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal hX))
  calc ENNReal.ofReal k * E ≤ ENNReal.ofReal k * (ENNReal.ofReal (P * r) * Gr) := by gcongr
    _ = ENNReal.ofReal (k * (P * r)) * Gr := by rw [← mul_assoc, ← ENNReal.ofReal_mul hk]
    _ ≤ ENNReal.ofReal (C * r) * Gr := by
        gcongr ENNReal.ofReal ?_ * _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hkP hr

/-- For almost every time, the slice of `u ∈ H¹_par(I × U)` is in `H¹(B_r(x₀))`. -/
private theorem ae_H1_slice {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I)
    {x₀ : Vec d} {r : ℝ} (hBU : ball x₀ r ⊆ U) :
    ∀ᵐ τ ∂(volume.restrict I),
      H1 (ball x₀ r) (fun x => u.toFun (x, τ)) (fun x => u.grad (x, τ)) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_lt_top x₀ r).ne
  filter_upwards [PDE.Parabolic.ae_parH1_slice_h1 (isOpen_ball x₀ r)
    (PDE.Parabolic.Rescale.restrictParH1Space hBU u)] with τ hτ
  obtain ⟨v, hv1, hv2⟩ := hτ
  have e1 : (fun x => u.toFun (x, τ)) = v.toFun := hv1.symm
  have e2 : (fun x => u.grad (x, τ)) = v.grad := hv2.symm
  rw [e1, e2]
  exact ⟨v.memL2, MemLp.of_eval v.gradMemL2,
    hasWeakGradient_of_pdeHasWeakGradientOn v.hasWeakGradient
      (IntegrableOn.locallyIntegrableOn (v.memL2.integrable one_le_two))
      fun i => IntegrableOn.locallyIntegrableOn ((v.gradMemL2 i).integrable one_le_two)⟩

private theorem volumeReal_ball_prod_Ioc {x₀ : Vec d} {r : ℝ} (hr : 0 < r) (t₀ : ℝ) :
    volume.real (ball x₀ r ×ˢ Ioc (t₀ - r ^ 2) t₀) =
      r ^ d * volume.real (ball (0 : Vec d) 1) * r ^ 2 := by
  have hb := volume_real_ball_eq_pow_mul x₀ hr
  rw [measureReal_def] at hb
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, hb,
    Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal (sq_nonneg r)]

private theorem natCast_mul_zeta_bound_mul_volume {K r ω : ℝ} (hr : 0 < r) :
    (d : ℝ) * (((r / (2 * (d + 1))) ^ d)⁻¹ * ((r / (2 * (d + 1)))⁻¹ * K)) *
        (r ^ d * ω * r ^ 2) = d * ω * (2 * (d + 1)) ^ (d + 1) * K * r := by
  have hrd : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
  calc (d : ℝ) * (((r / (2 * (d + 1))) ^ d)⁻¹ * ((r / (2 * (d + 1)))⁻¹ * K)) *
        (r ^ d * ω * r ^ 2)
      = d * ω * (2 * (d + 1)) ^ (d + 1) * K * r * ((r ^ d * (r ^ d)⁻¹) * (r * r⁻¹)) := by
        rw [div_pow, inv_div, inv_div]
        ring
    _ = d * ω * (2 * (d + 1)) ^ (d + 1) * K * r := by
        rw [mul_inv_cancel₀ hrd, mul_inv_cancel₀ hr.ne', mul_one, mul_one]

/-! ## The Sobolev–Poincaré inequality on the slices -/

/-- **The parabolic Sobolev–Poincaré inequality on the time slices.** There is `C(d)` such that,
for a weak solution `u` of `∂ₜu = ∇·G` in `I × U` with `G ∈ L²(U × I)` and a cylinder
`Q = B_r(x₀) × (t₀ - r², t₀]` with `B_r(x₀) ⊆ U` and `(t₀ - r², t₀] ⊆ I`, there is a constant `c`
with, for almost every `τ ∈ (t₀ - r², t₀]`,
`‖u(·, τ) - c‖_{L̲²(B_r(x₀))} ≤ C r ‖∇u(·, τ)‖_{L̲^{2_*}(B_r(x₀))} + C r ⨍_Q |G|`.

This is a step of the standard proof of the parabolic Meyers estimate (8.17), which the book does
not give (AKM 19158-19163). -/
theorem exists_parabolicSobolevPoincare_slice (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (Vec d)} {I : Set ℝ}, IsOpen U → I.OrdConnected →
      ∀ (u : PDE.ParH1Function U I) {G : Vec d × ℝ → Vec d},
      (∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ I))) →
      IsParabolicFluxSolution U I u G →
      ∀ {x₀ : Vec d} {t₀ r : ℝ}, 0 < r → ball x₀ r ⊆ U → Ioc (t₀ - r ^ 2) t₀ ⊆ I →
      ∃ c : ℝ, ∀ᵐ τ ∂(volume.restrict (Ioc (t₀ - r ^ 2) t₀)),
        PDE.eLpMeanNormOn (ball x₀ r) 2 (fun x => u.toFun (x, τ) - c) ≤
          ENNReal.ofReal (C * r) * PDE.eLpMeanNormOn (ball x₀ r)
            (ENNReal.ofReal (lowerSobolevExponent d)) (fun x => euclideanNorm (u.grad (x, τ))) +
          ENNReal.ofReal (C * r * ⨍ z in ball x₀ r ×ˢ Ioc (t₀ - r ^ 2) t₀, ‖G z‖) := by
  obtain ⟨CP, hCP, hSP⟩ := exists_sobolevPoincare_ball (d := d) hd
  obtain ⟨K, hK0, hKv, hKg⟩ := exists_kern_one_bounds (d := d)
  set ω : ℝ := volume.real (ball (0 : Vec d) 1) with hωdef
  have hω0 : 0 ≤ ω := measureReal_nonneg
  have hω : 0 < ω := volume_real_ball_pos 0 one_pos
  have hN0 : (0 : ℝ) ≤ 2 * (d + 1) := by positivity
  set k : ℝ := 1 + ω * (2 * (d + 1)) ^ d * K with hkdef
  have hk0 : 0 ≤ k := add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg hω0 (pow_nonneg hN0 d)) hK0)
  set C₂ : ℝ := d * ω * (2 * (d + 1)) ^ (d + 1) * K with hC₂
  have hC₂0 : 0 ≤ C₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hω0) (pow_nonneg hN0 _)) hK0
  set C : ℝ := max (k * CP) C₂ + 1 with hCdef
  have hkP : k * CP ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC₂C : C₂ ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, add_pos_of_nonneg_of_pos (le_max_of_le_left (mul_nonneg hk0 hCP.le)) one_pos, ?_⟩
  intro U I hU hI u G hG hu x₀ t₀ r hr hBU hJI
  set B := ball x₀ r with hBdef
  set J := Ioc (t₀ - r ^ 2) t₀ with hJdef
  set a : ℝ := r / (2 * (d + 1)) with hadef
  have ha : 0 < a := div_pos hr (by positivity)
  set ζ := zeta a x₀ with hζdef
  set L : ℝ := (a ^ d)⁻¹ * (a⁻¹ * K) with hLdef
  set A : ℝ := ⨍ z in B ×ˢ J, ‖G z‖ with hAdef
  have hBfin : volume B < ⊤ := volume_ball_lt_top x₀ r
  have hζB : tsupport ζ ⊆ B :=
    (zeta_tsupport_subset ha x₀).trans (closedBall_subset_ball_kernelScale x₀ hr)
  have hζzero : ∀ x, x ∉ B → ζ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hζB h))
  have ht₀J : t₀ ∈ J := ⟨sub_lt_self t₀ (pow_pos hr 2), le_rfl⟩
  have ht₀ : t₀ ∈ I := hJI ht₀J
  have hUB : ∀ τ, ∫ x in U, u.toFun (x, τ) * ζ x = ∫ x in B, u.toFun (x, τ) * ζ x := fun τ =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hBU
      (fun x hx => by simp [hζzero x hx.2])
  have hQint : ∫ z in B ×ˢ J, ‖G z‖ = r ^ d * ω * r ^ 2 * A := by
    rw [hAdef, setAverage_eq, volumeReal_ball_prod_Ioc hr, smul_eq_mul,
      mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero d hr.ne') hω.ne')
        (pow_ne_zero 2 hr.ne'))]
  have hA0 : 0 ≤ A := by
    rw [hAdef, setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun _ => norm_nonneg _)
  have hGQ : IntegrableOn (fun z => ‖G z‖) (B ×ˢ J) :=
    integrableOn_norm_of_memLp hG (prod_mono hBU hJI) (volume_prod_Ioc_lt_top hBfin _ _)
  have hLQ : d * L * (r ^ d * ω * r ^ 2) = C₂ * r := natCast_mul_zeta_bound_mul_volume hr
  have hL0 : 0 ≤ (d : ℝ) * L := mul_nonneg (Nat.cast_nonneg d)
    (mul_nonneg (inv_nonneg.2 (pow_nonneg ha.le d)) (mul_nonneg (inv_nonneg.2 ha.le) hK0))
  have hCA : 0 ≤ C₂ * r * A := mul_nonneg (mul_nonneg hC₂0 hr.le) hA0
  refine ⟨∫ x in U, u.toFun (x, t₀) * ζ x, ?_⟩
  -- the time oscillation of the slice means
  have hosc : ∀ τ ∈ J, |(∫ x in U, u.toFun (x, τ) * ζ x) - ∫ x in U, u.toFun (x, t₀) * ζ x| ≤
      C₂ * r * A := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with hlt | heq
    · rw [abs_sub_comm]
      refine (abs_sliceMean_sub_le hU hI u hG hu (zeta_contDiff_one a x₀)
        (zeta_hasCompactSupport ha x₀) (measurableSet_ball' x₀ r) hBfin hζB hBU
        (fun x i => abs_spaceGradC1_zeta_le hKg ha x₀ x i) (hJI hτ) ht₀ hlt).trans ?_
      calc (d : ℝ) * L * ∫ z in B ×ˢ Ioc τ t₀, ‖G z‖ ≤ d * L * ∫ z in B ×ˢ J, ‖G z‖ := by
            refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hGQ
              (Eventually.of_forall fun _ => norm_nonneg _) ?_) hL0
            exact (prod_mono subset_rfl
              (fun σ hσ => ⟨hτ.1.trans hσ.1, hσ.2⟩ : Ioc τ t₀ ⊆ J)).eventuallyLE
        _ = C₂ * r * A := by rw [hQint, ← hLQ]; ring
    · rw [heq, sub_self, abs_zero]
      exact hCA
  -- the slices
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hJI (ae_H1_slice u hBU),
    ae_restrict_mem measurableSet_Ioc] with τ hH1 hτJ
  have hX : |(∫ x in B, u.toFun (x, τ) * ζ x) - ∫ x in U, u.toFun (x, t₀) * ζ x| ≤
      C₂ * r * A := by
    rw [← hUB τ]
    exact hosc τ hτJ
  exact le_ofReal_mul_add_ofReal hk0 hr.le
    (eLpMeanNormOn_sub_le_of_abs_integral_zeta_sub_le hK0 hKv hr hH1.1 hX)
    (hSP x₀ r hr _ _ hH1) hkP (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂C hr.le) hA0)

/-- **The parabolic Sobolev–Poincaré inequality at the initial time.** There is `C(d)` such
that, for a weak solution `u` of `∂ₜu = ∇·G` in `(t₀, t₁) × U` with `G ∈ L²(U × (t₀, t₁))` and
initial values zero (`∫_U u(t) ψ → 0` as `t ↓ t₀` for `ψ ∈ L²_c(U)`, as in
`IsParabolicDirichletZero`), a ball `B_r(x₀) ⊆ U` and `s ∈ (t₀, t₁)`, for almost every
`τ ∈ (t₀, s]`, with no mean subtracted,
`‖u(·, τ)‖_{L̲²(B_r(x₀))} ≤ C r ‖∇u(·, τ)‖_{L̲^{2_*}(B_r(x₀))} +
C r |Q|⁻¹ ∫_{B_r(x₀) × (t₀, s]} |G|`,
with `Q = B_r(x₀) × (s - r², s]`. When `s - r² ≤ t₀`, the last term is `C r ⨍_Q |G|` for `G`
extended by zero to `t ≤ t₀`. -/
theorem exists_parabolicSobolevPoincare_slice_initial (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (Vec d)} {t₀ t₁ : ℝ}, IsOpen U →
      ∀ (u : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d},
      (∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
      IsParabolicFluxSolution U (Ioo t₀ t₁) u G →
      (∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
        Tendsto (fun t => ∫ x in U, u.toFun (x, t) * ψ x) (𝓝[>] t₀) (𝓝 0)) →
      ∀ {x₀ : Vec d} {s r : ℝ}, 0 < r → ball x₀ r ⊆ U → s ∈ Ioo t₀ t₁ →
      ∀ᵐ τ ∂(volume.restrict (Ioc t₀ s)),
        PDE.eLpMeanNormOn (ball x₀ r) 2 (fun x => u.toFun (x, τ)) ≤
          ENNReal.ofReal (C * r) * PDE.eLpMeanNormOn (ball x₀ r)
            (ENNReal.ofReal (lowerSobolevExponent d)) (fun x => euclideanNorm (u.grad (x, τ))) +
          ENNReal.ofReal (C * r * ((volume.real (ball x₀ r ×ˢ Ioc (s - r ^ 2) s))⁻¹ *
            ∫ z in ball x₀ r ×ˢ Ioc t₀ s, ‖G z‖)) := by
  obtain ⟨CP, hCP, hSP⟩ := exists_sobolevPoincare_ball (d := d) hd
  obtain ⟨K, hK0, hKv, hKg⟩ := exists_kern_one_bounds (d := d)
  set ω : ℝ := volume.real (ball (0 : Vec d) 1) with hωdef
  have hω0 : 0 ≤ ω := measureReal_nonneg
  have hω : 0 < ω := volume_real_ball_pos 0 one_pos
  have hN0 : (0 : ℝ) ≤ 2 * (d + 1) := by positivity
  set k : ℝ := 1 + ω * (2 * (d + 1)) ^ d * K with hkdef
  have hk0 : 0 ≤ k := add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg hω0 (pow_nonneg hN0 d)) hK0)
  set C₂ : ℝ := d * ω * (2 * (d + 1)) ^ (d + 1) * K with hC₂
  have hC₂0 : 0 ≤ C₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hω0) (pow_nonneg hN0 _)) hK0
  set C : ℝ := max (k * CP) C₂ + 1 with hCdef
  have hkP : k * CP ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC₂C : C₂ ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, add_pos_of_nonneg_of_pos (le_max_of_le_left (mul_nonneg hk0 hCP.le)) one_pos, ?_⟩
  intro U t₀ t₁ hU u G hG hu hinit x₀ s r hr hBU hs
  set B := ball x₀ r with hBdef
  set a : ℝ := r / (2 * (d + 1)) with hadef
  have ha : 0 < a := div_pos hr (by positivity)
  set ζ := zeta a x₀ with hζdef
  set L : ℝ := (a ^ d)⁻¹ * (a⁻¹ * K) with hLdef
  set A : ℝ := (volume.real (B ×ˢ Ioc (s - r ^ 2) s))⁻¹ * ∫ z in B ×ˢ Ioc t₀ s, ‖G z‖
    with hAdef
  have hBfin : volume B < ⊤ := volume_ball_lt_top x₀ r
  have hζB : tsupport ζ ⊆ B :=
    (zeta_tsupport_subset ha x₀).trans (closedBall_subset_ball_kernelScale x₀ hr)
  have hζzero : ∀ x, x ∉ B → ζ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hζB h))
  have hUB : ∀ τ, ∫ x in U, u.toFun (x, τ) * ζ x = ∫ x in B, u.toFun (x, τ) * ζ x := fun τ =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hBU
      (fun x hx => by simp [hζzero x hx.2])
  have hsI : Ioc t₀ s ⊆ Ioo t₀ t₁ := fun σ hσ => ⟨hσ.1, hσ.2.trans_lt hs.2⟩
  have hQint : ∫ z in B ×ˢ Ioc t₀ s, ‖G z‖ = r ^ d * ω * r ^ 2 * A := by
    rw [hAdef, volumeReal_ball_prod_Ioc hr,
      mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero d hr.ne') hω.ne')
        (pow_ne_zero 2 hr.ne'))]
  have hA0 : 0 ≤ A := mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (integral_nonneg fun _ => norm_nonneg _)
  have hGs : IntegrableOn (fun z => ‖G z‖) (B ×ˢ Ioc t₀ s) :=
    integrableOn_norm_of_memLp hG (prod_mono hBU hsI) (volume_prod_Ioc_lt_top hBfin _ _)
  have hLQ : d * L * (r ^ d * ω * r ^ 2) = C₂ * r := natCast_mul_zeta_bound_mul_volume hr
  have hL0 : 0 ≤ (d : ℝ) * L := mul_nonneg (Nat.cast_nonneg d)
    (mul_nonneg (inv_nonneg.2 (pow_nonneg ha.le d)) (mul_nonneg (inv_nonneg.2 ha.le) hK0))
  have hζL2c : PDE.IsL2c U ζ :=
    ⟨(zeta_contDiff_one a x₀).continuous.memLp_of_hasCompactSupport
      (μ := volume.restrict U) (zeta_hasCompactSupport ha x₀),
      tsupport ζ, zeta_hasCompactSupport ha x₀, hζB.trans hBU,
      fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  -- the slice means vanish at the initial time; their oscillation up to `τ`
  have hosc : ∀ τ ∈ Ioc t₀ s, |∫ x in U, u.toFun (x, τ) * ζ x| ≤ C₂ * r * A := by
    intro τ hτ
    have hτI : τ ∈ Ioo t₀ t₁ := hsI hτ
    have hτs : Ioc t₀ τ ⊆ Ioc t₀ s := fun σ hσ => ⟨hσ.1, hσ.2.trans hτ.2⟩
    have hev : ∀ᶠ σ in 𝓝[>] t₀,
        |(∫ x in U, u.toFun (x, τ) * ζ x) - ∫ x in U, u.toFun (x, σ) * ζ x| ≤
          d * L * ∫ z in B ×ˢ Ioc t₀ s, ‖G z‖ := by
      filter_upwards [Ioo_mem_nhdsGT hτ.1] with σ hσ
      refine (abs_sliceMean_sub_le hU Set.ordConnected_Ioo u hG hu (zeta_contDiff_one a x₀)
        (zeta_hasCompactSupport ha x₀) (measurableSet_ball' x₀ r) hBfin hζB hBU
        (fun x i => abs_spaceGradC1_zeta_le hKg ha x₀ x i) ⟨hσ.1, hσ.2.trans hτI.2⟩ hτI
        hσ.2).trans ?_
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hGs
        (Eventually.of_forall fun _ => norm_nonneg _) ?_) hL0
      exact (prod_mono subset_rfl
        (fun σ' hσ' => hτs ⟨hσ.1.trans hσ'.1, hσ'.2⟩ : Ioc σ τ ⊆ Ioc t₀ s)).eventuallyLE
    have hlim : Tendsto (fun σ => |(∫ x in U, u.toFun (x, τ) * ζ x) -
        ∫ x in U, u.toFun (x, σ) * ζ x|) (𝓝[>] t₀) (𝓝 |(∫ x in U, u.toFun (x, τ) * ζ x) - 0|) :=
      (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub (hinit ζ hζL2c))
    have h1 := le_of_tendsto hlim hev
    rw [sub_zero] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hQint, ← hLQ]
    ring
  -- the slices
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsI (ae_H1_slice u hBU),
    ae_restrict_mem measurableSet_Ioc] with τ hH1 hτJ
  have hX : |(∫ x in B, u.toFun (x, τ) * ζ x) - 0| ≤ C₂ * r * A := by
    rw [sub_zero, ← hUB τ]
    exact hosc τ hτJ
  have h := le_ofReal_mul_add_ofReal hk0 hr.le
    (eLpMeanNormOn_sub_le_of_abs_integral_zeta_sub_le hK0 hKv hr hH1.1 hX)
    (hSP x₀ r hr _ _ hH1) hkP (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂C hr.le) hA0)
  simpa only [sub_zero] using h

/-- **The Sobolev–Poincaré inequality at the lateral boundary**, slice by slice. For `d ≥ 2` there
is `C(d)` such that, for `v` whose slices are in `H¹₀(U)` for almost every `t ∈ (t₀, t₁)` (as in
`IsParabolicDirichletZero`) and a ball `B_ρ(y)` with `|B_ρ(y) \ U| ≥ θ |B_ρ(y)|`, for almost every
`t`, with no mean subtracted and `v` extended by zero outside `U`,
`‖v(·, t)‖_{L̲²(B_ρ(y))} ≤ (1 + θ^{-1/2}) C ρ ‖∇v(·, t)‖_{L̲^{2_*}(B_ρ(y))}`. It is
`sobolevPoincare_of_vanishing` on each slice. -/
theorem exists_parabolicSobolevPoincare_slice_lateral (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (Vec d)}, IsOpen U → ∀ {t₀ t₁ : ℝ} {v : Vec d × ℝ → ℝ}
      {Dv : Vec d × ℝ → Vec d},
      (∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)), H01 U (PDE.parSlice v t) (PDE.parSlice Dv t)) →
      ∀ {y : Vec d} {ρ θ : ℝ}, 0 < ρ → 0 < θ →
      θ * volume.real (ball y ρ) ≤ volume.real (ball y ρ \ U) →
      ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)),
        PDE.eLpMeanNormOn (ball y ρ) 2 (U.indicator (fun x => v (x, t))) ≤
          ENNReal.ofReal ((1 + θ ^ (-(1 : ℝ) / 2)) * C * ρ) *
            PDE.eLpMeanNormOn (ball y ρ) (ENNReal.ofReal (2 * d / (d + 2)))
              (fun x => euclideanNorm (U.indicator (fun x => Dv (x, t)) x)) := by
  obtain ⟨C, hC, hSP⟩ := sobolevPoincare_of_vanishing (d := d) hd
  refine ⟨C, hC, ?_⟩
  intro U hU t₀ t₁ v Dv hv y ρ θ hρ hθ hdens
  filter_upwards [hv] with t ht
  exact hSP U hU _ _ ht y ρ hρ θ hθ hdens

end QSH
