import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenGradientVersion
import QuantitativeStochasticHomogenization.Ch09.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate
import EllipticRegularity.Parabolic.WeakSlice.Result
import EllipticRegularity.Parabolic.Cauchy.Energy.Cutoff

/-!
# Lemma 9.14, the deterministic estimate (9.63)

Part of the proof of Lemma 9.14 (pp. 373–374): for the first moment
`m(t, y) = ∫ (x − y) P(t, x, y) dx` (9.58),

* the Nash–Aronson bound: `|m(t, y)| ≤ C t^{1/2}` (the bound (E.7) of Proposition E.1 integrated
  against `|x − y|`, `norm_greenFirstMoment_le`);
* (9.67): `t ↦ m(t, y)` is differentiable with
  `∂ₜm(t, y) · e_k = −∫ (a(x)∇ₓP(t, x, y))_k dx = Λ u_k(t, y)`, where `u_k` is the solution (9.2)
  with the datum `Λ⁻¹ a(·)e_k` (`hasDerivAt_greenMoment`). This is the weak equation for
  `P(·, y, ·)` (`P` symmetric, (E.2), (E.3)) tested against `χ_R(x)(x − y)_k`
  (`PDE.Parabolic.weak_slice`), with the cutoff removed by dominated convergence (Gaussian tails
  (E.7) and the `L¹` bound of `∇P`), and the fundamental theorem of calculus with the continuity of
  the solution (9.2);
* `|∂ₜm(t, y)| ≤ C t^{−1/2}`: the bound `‖∇P(t, y, ·)‖_{L¹} ≤ C t^{-1/2}` (`lintegral_gradY_le`).

The printed proof step by step:
| book step | Lean | status |
|---|---|---|
| `|m(t,y)| ≤ C t^{1/2}` (Nash–Aronson) | `norm_greenFirstMoment_le` | proved from (E.7) |
| (9.67) | `moment_sub_eq_integral`, `hasDerivAt_greenMoment` | proved from (E.1)–(E.4) |
| `‖∇P(t,·,y)‖_{L¹} ≤ Ct^{-1/2}` | `lintegral_gradY_le`, `mul_gradYBound` | from (E.7), (E.8) |
| (9.63) | `estimate_9_63_of` | printed step proved; input Proposition E.1 open |

The gradient `∇_yP` is replaced by its jointly measurable version (`GreenGradientVersion`, Filled
gap), which changes no integral.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

namespace Lemma914

open SemigroupRegularity GreenGradientVersion

variable {d : ℕ}

/-! ## Elementary bounds -/

private theorem euclideanSq_nonneg'' (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- `|z| e^{-α|z|²/(4t)} ≤ √(8t/α) e^{-(α/2)|z|²/(4t)}`. -/
theorem norm_mul_exp_le {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (z : Vec d) :
    euclideanNorm z * Real.exp (-α * euclideanSq z / (4 * t)) ≤
      Real.sqrt (8 * t / α) * Real.exp (-(α / 2) * euclideanSq z / (4 * t)) := by
  set q := euclideanSq z with hqdef
  have hq : 0 ≤ q := euclideanSq_nonneg'' z
  set n := euclideanNorm z with hndef
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hn : n ^ 2 = q := Real.sq_sqrt hq
  set c := Real.sqrt (8 * t / α) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = 8 * t / α := Real.sq_sqrt (by positivity)
  set s := α * q / (8 * t) with hsdef
  have e1 : -α * q / (4 * t) = -s + -s := by rw [hsdef]; field_simp; ring
  have e2 : -(α / 2) * q / (4 * t) = -s := by rw [hsdef]; field_simp; ring
  rw [e1, e2, Real.exp_add]
  have hs' : s = n ^ 2 / c ^ 2 := by rw [hn, hc2, hsdef]; field_simp
  have h1 : n ≤ c * (1 + s) := by
    have hnc : (n - c) * c ≤ n ^ 2 := by nlinarith [sq_nonneg (n - c), mul_nonneg hn0 hc.le]
    have h := (le_div_iff₀ hc).2 hnc
    rw [hs', mul_add, mul_one, show c * (n ^ 2 / c ^ 2) = n ^ 2 / c by field_simp]
    linarith
  have h2 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hE : 0 ≤ Real.exp (-s) * Real.exp (-s) := by positivity
  calc n * (Real.exp (-s) * Real.exp (-s)) ≤ c * (1 + s) * (Real.exp (-s) * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_right h1 hE
    _ ≤ c * Real.exp s * (Real.exp (-s) * Real.exp (-s)) := by gcongr
    _ = c * Real.exp (-s) := by
        rw [show c * Real.exp s * (Real.exp (-s) * Real.exp (-s)) =
          c * (Real.exp s * Real.exp (-s)) * Real.exp (-s) by ring, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, mul_one]

/-- `t^{-d/2} (8πt/α)^{d/2} = (8π/α)^{d/2}`. -/
private theorem rpow_neg_mul_mass {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    t ^ (-(d : ℝ) / 2) * (4 * Real.pi * t / (α / 2)) ^ ((d : ℝ) / 2) =
      (8 * Real.pi / α) ^ ((d : ℝ) / 2) := by
  rw [neg_div, Real.rpow_neg ht.le, ← Real.inv_rpow ht.le,
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- `(t/2)^{-d/2} (4πt/α)^{d/2} = (8π/α)^{d/2}`. -/
private theorem rpow_half_neg_mul_mass {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    (t / 2) ^ (-(d : ℝ) / 2) * (4 * Real.pi * t / α) ^ ((d : ℝ) / 2) =
      (8 * Real.pi / α) ^ ((d : ℝ) / 2) := by
  rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- The constant `K` of `t M(t) = K √t` (`mul_gradYBound`). -/
def gradYConst (d : ℕ) (C α : ℝ) : ℝ :=
  4 * d * C ^ 2 * (4 * Real.pi / α) ^ ((d : ℝ) / 2) * (8 * Real.pi / α) ^ ((d : ℝ) / 2) /
    Real.sqrt 2

theorem gradYConst_nonneg {C α : ℝ} (hα : 0 < α) : 0 ≤ gradYConst d C α := by
  unfold gradYConst
  positivity

/-- **The bound of `∫ |∇P(t, x, ·)|` is `K t^{-1/2}`**: `t M(t) = K √t`. -/
theorem mul_gradYBound {C α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    t * gradYBound d C α t = gradYConst d C α * Real.sqrt t := by
  have h1 : (Real.sqrt (t / 2) / 2) ^ 2 = t / 8 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have h3 : C * (t / 2) ^ (-(d : ℝ) / 2) * (4 * Real.pi * t / α) ^ ((d : ℝ) / 2) =
      C * (8 * Real.pi / α) ^ ((d : ℝ) / 2) := by
    rw [mul_assoc, rpow_half_neg_mul_mass hα ht]
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hst : Real.sqrt (t / 2) = Real.sqrt t / Real.sqrt 2 := Real.sqrt_div ht.le 2
  unfold gradYBound gradYConst
  rw [h1, h3, hst]
  field_simp
  ring

theorem gradYBound_le {C α t₁ s : ℝ} (hα : 0 < α) (ht₁ : 0 < t₁) (hs : t₁ ≤ s) :
    gradYBound d C α s ≤ gradYConst d C α / Real.sqrt t₁ := by
  have hs0 : 0 < s := ht₁.trans_le hs
  have h := mul_gradYBound (d := d) (C := C) hα hs0
  have e : gradYBound d C α s = gradYConst d C α / Real.sqrt s := by
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
    have hsp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
    rw [eq_div_iff hsp.ne']
    apply mul_left_cancel₀ hsp.ne'
    have h' : Real.sqrt s ^ 2 * gradYBound d C α s = gradYConst d C α * Real.sqrt s := by
      rw [hsq]; exact h
    linear_combination h'
  rw [e]
  exact div_le_div_of_nonneg_left (gradYConst_nonneg hα) (Real.sqrt_pos.2 ht₁)
    (Real.sqrt_le_sqrt hs)

/-! ## The first moment -/

section Moment

variable {Λ : ℝ} {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG D : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}

/-- `∫ |P(t, x, y)| |x − y| dx ≤ C (8π/α)^{d/2} √(8/α) √t`, from (E.7). -/
theorem lintegral_green_mul_norm_le (hGa : HasGaussianBound G C α) (hC : 0 ≤ C) (hα : 0 < α)
    {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal (|G t x y| * euclideanNorm (x - y)) ≤
      ENNReal.ofReal (C * (8 * Real.pi / α) ^ ((d : ℝ) / 2) * Real.sqrt (8 / α) *
        Real.sqrt t) := by
  set K := C * t ^ (-(d : ℝ) / 2) * Real.sqrt (8 * t / α) with hK
  have hK0 : 0 ≤ K := by positivity
  calc ∫⁻ x, ENNReal.ofReal (|G t x y| * euclideanNorm (x - y))
      ≤ ∫⁻ x, ENNReal.ofReal K *
          ENNReal.ofReal (Real.exp (-(α / 2) * euclideanSq (x - y) / (4 * t))) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul hK0]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |G t x y| * euclideanNorm (x - y)
            ≤ C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) *
                euclideanNorm (x - y) :=
              mul_le_mul_of_nonneg_right (hGa t ht x y) (Real.sqrt_nonneg _)
          _ = C * t ^ (-(d : ℝ) / 2) *
                (euclideanNorm (x - y) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
              ring
          _ ≤ C * t ^ (-(d : ℝ) / 2) * (Real.sqrt (8 * t / α) *
                Real.exp (-(α / 2) * euclideanSq (x - y) / (4 * t))) :=
              mul_le_mul_of_nonneg_left (norm_mul_exp_le hα ht (x - y)) (by positivity)
          _ = K * Real.exp (-(α / 2) * euclideanSq (x - y) / (4 * t)) := by rw [hK]; ring
    _ = ENNReal.ofReal K * ENNReal.ofReal ((4 * Real.pi * t / (α / 2)) ^ ((d : ℝ) / 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_exp_neg_euclideanSq_sub (half_pos hα) ht y]
    _ = _ := by
        rw [← ENNReal.ofReal_mul hK0]
        congr 1
        rw [hK, show 8 * t / α = 8 / α * t by ring, Real.sqrt_mul (by positivity)]
        have h := rpow_neg_mul_mass (d := d) hα ht
        calc C * t ^ (-(d : ℝ) / 2) * (Real.sqrt (8 / α) * Real.sqrt t) *
              (4 * Real.pi * t / (α / 2)) ^ ((d : ℝ) / 2)
            = C * (t ^ (-(d : ℝ) / 2) * (4 * Real.pi * t / (α / 2)) ^ ((d : ℝ) / 2)) *
                Real.sqrt (8 / α) * Real.sqrt t := by ring
          _ = _ := by rw [h]

theorem integrable_green_mul_coord (hG : IsParabolicGreenFunction a G DxG D)
    (hGa : HasGaussianBound G C α) (hC : 0 ≤ C) (hα : 0 < α) {t : ℝ} (ht : 0 < t) (y : Vec d)
    (k : Fin d) : Integrable (fun x => G t x y * (x - y) k) := by
  refine ⟨((continuous_green_fst hG ht y).mul ((continuous_apply k).comp
    (continuous_id.sub continuous_const))).aestronglyMeasurable, ?_⟩
  show ∫⁻ x, ‖G t x y * (x - y) k‖ₑ < ⊤
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
    (lt_of_le_of_lt (lintegral_green_mul_norm_le hGa hC hα ht y) ENNReal.ofReal_lt_top)
  rw [Real.enorm_eq_ofReal_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (abs_apply_le_euclideanNorm'' _ k) (abs_nonneg _))

/-- The components of the first moment (9.58). -/
theorem greenFirstMoment_apply (hG : IsParabolicGreenFunction a G DxG D)
    (hGa : HasGaussianBound G C α) (hC : 0 ≤ C) (hα : 0 < α) {t : ℝ} (ht : 0 < t) (y : Vec d)
    (k : Fin d) : greenFirstMoment G t y k = ∫ x, G t x y * (x - y) k := by
  unfold greenFirstMoment
  exact eval_integral (fun i => integrable_green_mul_coord hG hGa hC hα ht y i) k

theorem abs_integral_green_mul_coord_le (hGa : HasGaussianBound G C α) (hC : 0 ≤ C)
    (hα : 0 < α) {t : ℝ} (ht : 0 < t) (y : Vec d) (k : Fin d) :
    |∫ x, G t x y * (x - y) k| ≤
      C * (8 * Real.pi / α) ^ ((d : ℝ) / 2) * Real.sqrt (8 / α) * Real.sqrt t := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  refine le_trans (lintegral_mono fun x => ?_) (lintegral_green_mul_norm_le hGa hC hα ht y)
  rw [Real.norm_eq_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (abs_apply_le_euclideanNorm'' _ k) (abs_nonneg _))

/-- **The Nash–Aronson bound on the first moment**: `|m(t, y)| ≤ C' t^{1/2}`. -/
theorem norm_greenFirstMoment_le (hG : IsParabolicGreenFunction a G DxG D)
    (hGa : HasGaussianBound G C α) (hC : 0 ≤ C) (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    (y : Vec d) :
    euclideanNorm (greenFirstMoment G t y) ≤
      d * (C * (8 * Real.pi / α) ^ ((d : ℝ) / 2) * Real.sqrt (8 / α)) * Real.sqrt t := by
  refine (PDE.vecEuclideanNorm_le_sum_abs _).trans ?_
  calc ∑ k : Fin d, |greenFirstMoment G t y k|
      ≤ ∑ _k : Fin d, C * (8 * Real.pi / α) ^ ((d : ℝ) / 2) * Real.sqrt (8 / α) *
          Real.sqrt t := Finset.sum_le_sum fun k _ => by
        rw [greenFirstMoment_apply hG hGa hC hα ht y k]
        exact abs_integral_green_mul_coord_le hGa hC hα ht y k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Moment

/-! ## The cutoff test functions -/

/-- The cutoff `χ_R` of the elliptic regularity library: `1` on `B_R`, supported in `B_{2R}`,
with gradient at most `32/R`. -/
def cutoff (R : ℝ) (hR : 0 < R) : Vec d → ℝ :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).toFun

/-- The test function `ζ_R(x) = χ_R(x) (x − y)_k`. -/
def cutoffCoord (R : ℝ) (hR : 0 < R) (y : Vec d) (k : Fin d) (x : Vec d) : ℝ :=
  cutoff R hR x * (x - y) k

theorem contDiff_cutoff (R : ℝ) (hR : 0 < R) : ContDiff ℝ 1 (cutoff (d := d) R hR) :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).smooth.of_le (by norm_num)

theorem contDiff_coord (y : Vec d) (k : Fin d) : ContDiff ℝ 1 (fun x : Vec d => (x - y) k) :=
  (contDiff_apply ℝ ℝ k).comp (contDiff_id.sub contDiff_const)

theorem contDiff_cutoffCoord (R : ℝ) (hR : 0 < R) (y : Vec d) (k : Fin d) :
    ContDiff ℝ 1 (cutoffCoord R hR y k) :=
  (contDiff_cutoff R hR).mul (contDiff_coord y k)

theorem hasCompactSupport_cutoffCoord (R : ℝ) (hR : 0 < R) (y : Vec d) (k : Fin d) :
    HasCompactSupport (cutoffCoord R hR y k) :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).hasCompactSupport.mul_right

theorem norm_lt_of_mem_euclideanBall {x : Vec d} {R : ℝ} (hx : x ∈ PDE.euclideanBall 0 R)
    (hR : 0 ≤ R) : euclideanNorm x < R := by
  have h : euclideanSq x < R ^ 2 := by
    have h0 : euclideanSq (x - 0) < R ^ 2 := hx
    rwa [sub_zero] at h0
  have e := Real.sqrt_lt_sqrt (euclideanSq_nonneg'' x) h
  rwa [Real.sqrt_sq hR] at e

theorem mem_euclideanBall_of_norm_lt {x : Vec d} {R : ℝ} (h : euclideanNorm x < R) :
    x ∈ PDE.euclideanBall 0 R := by
  have hR : 0 < R := lt_of_le_of_lt (Real.sqrt_nonneg _) h
  have h2 : euclideanSq x < R ^ 2 := (Real.sqrt_lt' hR).1 h
  show euclideanSq (x - 0) < R ^ 2
  rwa [sub_zero]

theorem tsupport_cutoff_subset (R : ℝ) (hR : 0 < R) :
    tsupport (cutoff (d := d) R hR) ⊆ PDE.euclideanBall 0 (2 * R) :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).tsupport_subset

theorem tsupport_cutoffCoord_subset (R : ℝ) (hR : 0 < R) (y : Vec d) (k : Fin d) :
    tsupport (cutoffCoord R hR y k) ⊆ ball (0 : Vec d) (3 * R) := by
  refine (tsupport_mul_subset_left).trans ((tsupport_cutoff_subset R hR).trans fun x hx => ?_)
  have h := norm_lt_of_mem_euclideanBall hx (by positivity)
  show euclideanNorm (x - 0) < 3 * R
  rw [sub_zero]
  linarith

theorem spaceGradC1_eq_zero_of_notMem {ζ : Vec d → ℝ} {x : Vec d} (hx : x ∉ tsupport ζ) :
    PDE.spaceGradC1 ζ x = 0 := by
  have h : fderiv ℝ ζ x = 0 := by
    by_contra hne
    exact hx (support_fderiv_subset ℝ (Function.mem_support.2 hne))
  funext i
  simp [PDE.spaceGradC1, h]

/-- The gradient of `ζ_R`: `∂_iζ_R(x) = χ_R(x) δ_{ik} + (x − y)_k ∂_iχ_R(x)`. -/
theorem spaceGradC1_cutoffCoord (R : ℝ) (hR : 0 < R) (y : Vec d) (k : Fin d) (x : Vec d) :
    PDE.spaceGradC1 (cutoffCoord R hR y k) x = fun i =>
      cutoff R hR x * PDE.basisVec i k +
        (x - y) k * fderiv ℝ (cutoff R hR) x (PDE.basisVec i) := by
  have hχ : DifferentiableAt ℝ (cutoff (d := d) R hR) x :=
    (contDiff_cutoff R hR).differentiable (by simp) x
  have hℓ : HasFDerivAt (fun x : Vec d => (x - y) k) (ContinuousLinearMap.proj (R := ℝ) k) x :=
    (hasFDerivAt_apply k x).sub_const (y k)
  have h : HasFDerivAt (fun x => cutoff R hR x * (x - y) k)
      (cutoff R hR x • ContinuousLinearMap.proj (R := ℝ) k +
        (x - y) k • fderiv ℝ (cutoff R hR) x) x := hχ.hasFDerivAt.mul hℓ
  funext i
  unfold PDE.spaceGradC1
  rw [show cutoffCoord R hR y k = fun x => cutoff R hR x * (x - y) k from rfl, h.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

theorem sum_mul_basisVec (F : Vec d) (k : Fin d) : ∑ i, F i * PDE.basisVec i k = F k := by
  simp only [show ∀ i : Fin d, PDE.basisVec i = Pi.single i (1 : ℝ) from fun _ => rfl,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `|F · ∇ζ_R(x)| ≤ |F| (65 + 32|y|)` for `R ≥ 1`. -/
theorem abs_vecDot_spaceGradC1_le {R : ℝ} (hR : 0 < R) (hR1 : 1 ≤ R) (y : Vec d) (k : Fin d)
    (F x : Vec d) :
    |PDE.vecDot F (PDE.spaceGradC1 (cutoffCoord R hR y k) x)| ≤
      euclideanNorm F * (65 + 32 * euclideanNorm y) := by
  set χ := PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR with hχdef
  have hgrad : PDE.vecDot F (PDE.spaceGradC1 (cutoffCoord R hR y k) x) =
      cutoff R hR x * F k + (x - y) k * PDE.vecDot F (PDE.classicalGradient (cutoff R hR) x) := by
    rw [spaceGradC1_cutoffCoord]
    simp only [PDE.vecDot, PDE.classicalGradient, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← sum_mul_basisVec F k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hF0 : 0 ≤ euclideanNorm F := Real.sqrt_nonneg _
  have hy0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
  have hχ01 : 0 ≤ cutoff R hR x ∧ cutoff R hR x ≤ 1 := ⟨χ.nonneg x, χ.le_one x⟩
  -- `|x − y|_k |∇χ(x)| ≤ 64 + 32|y|`
  have hprod : |(x - y) k| * euclideanNorm (PDE.classicalGradient (cutoff R hR) x) ≤
      64 + 32 * euclideanNorm y := by
    by_cases hx : x ∈ tsupport (cutoff (d := d) R hR)
    · have hxn := norm_lt_of_mem_euclideanBall (tsupport_cutoff_subset R hR hx) (by positivity)
      have h1 : |(x - y) k| ≤ 2 * R + euclideanNorm y := by
        refine (abs_apply_le_euclideanNorm'' _ k).trans ?_
        have := PDE.vecEuclideanNorm_add_le x (-y)
        have hneg : PDE.vecEuclideanNorm (-y) = euclideanNorm y := PDE.vecEuclideanNorm_neg y
        have e : x - y = x + -y := sub_eq_add_neg x y
        rw [e]
        show PDE.vecEuclideanNorm (x + -y) ≤ _
        have hxn' : PDE.vecEuclideanNorm x < 2 * R := hxn
        linarith
      have h2 : euclideanNorm (PDE.classicalGradient (cutoff R hR) x) ≤ 32 / R :=
        χ.gradient_bound x
      calc |(x - y) k| * euclideanNorm (PDE.classicalGradient (cutoff R hR) x)
          ≤ (2 * R + euclideanNorm y) * (32 / R) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
        _ = 64 + 32 * euclideanNorm y / R := by field_simp; ring
        _ ≤ 64 + 32 * euclideanNorm y := by
            gcongr
            exact div_le_self (by positivity) hR1
    · have h0 : PDE.classicalGradient (cutoff (d := d) R hR) x = 0 := by
        have := spaceGradC1_eq_zero_of_notMem hx
        exact this
      rw [h0]
      have : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      rw [this, mul_zero]
      positivity
  rw [hgrad]
  calc |cutoff R hR x * F k + (x - y) k * PDE.vecDot F (PDE.classicalGradient (cutoff R hR) x)|
      ≤ |cutoff R hR x * F k| +
          |(x - y) k * PDE.vecDot F (PDE.classicalGradient (cutoff R hR) x)| := abs_add_le _ _
    _ ≤ 1 * euclideanNorm F + |(x - y) k| *
          (euclideanNorm F * euclideanNorm (PDE.classicalGradient (cutoff R hR) x)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hχ01.1]
        gcongr
        · exact hχ01.2
        · exact abs_apply_le_euclideanNorm'' F k
        · exact PDE.abs_vecDot_le_vecEuclideanNorm_mul _ _
    _ = euclideanNorm F * (1 + |(x - y) k| *
          euclideanNorm (PDE.classicalGradient (cutoff R hR) x)) := by ring
    _ ≤ euclideanNorm F * (1 + (64 + 32 * euclideanNorm y)) := by gcongr
    _ = euclideanNorm F * (65 + 32 * euclideanNorm y) := by ring

/-- The cutoff test functions at the radii `R = n + 1`. -/
def cutoffSeq (n : ℕ) (y : Vec d) (k : Fin d) : Vec d → ℝ :=
  cutoffCoord ((n : ℝ) + 1) (Nat.cast_add_one_pos n) y k

/-- Eventually in `n`, `χ_{n+1} = 1` near `x`. -/
theorem eventually_cutoff_eq_one (x : Vec d) : ∀ᶠ n : ℕ in atTop,
    x ∈ PDE.euclideanBall 0 ((n : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm x)
  refine eventually_atTop.2 ⟨N, fun n hn => mem_euclideanBall_of_norm_lt ?_⟩
  have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
  linarith

theorem cutoffSeq_eq (n : ℕ) (y : Vec d) (k : Fin d) {x : Vec d}
    (hx : x ∈ PDE.euclideanBall 0 ((n : ℝ) + 1)) : cutoffSeq n y k x = (x - y) k := by
  unfold cutoffSeq cutoffCoord cutoff
  rw [(PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) _ _).eq_one_on_inner x hx,
    one_mul]

theorem spaceGradC1_cutoffSeq_eq (n : ℕ) (y : Vec d) (k : Fin d) {x : Vec d}
    (hx : x ∈ PDE.euclideanBall 0 ((n : ℝ) + 1)) :
    PDE.spaceGradC1 (cutoffSeq n y k) x = fun i => PDE.basisVec i k := by
  set χ := PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) ((n : ℝ) + 1)
    (Nat.cast_add_one_pos n) with hχ
  have hloc : cutoff (d := d) ((n : ℝ) + 1) (Nat.cast_add_one_pos n) =ᶠ[𝓝 x]
      fun _ => (1 : ℝ) :=
    Filter.mem_of_superset ((PDE.isOpen_euclideanBall 0 _).mem_nhds hx)
      fun x' hx' => χ.eq_one_on_inner x' hx'
  have h0 : fderiv ℝ (cutoff (d := d) ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) x = 0 := by
    rw [hloc.fderiv_eq]
    exact fderiv_const_apply _
  have h1 : cutoff (d := d) ((n : ℝ) + 1) (Nat.cast_add_one_pos n) x = 1 := χ.eq_one_on_inner x hx
  unfold cutoffSeq
  rw [spaceGradC1_cutoffCoord, h0, h1]
  funext i
  simp

/-! ## The weak equation tested against `ζ_R`, and the limit `R → ∞` -/

section Slice

variable {Λ : ℝ} {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG D : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}

/-- The flux integrand `a(x)∇_yP(s, y, x) · ∇ζ(x)` at `z = (x, s)`. -/
def fluxIntegrand (a : CoefficientField d Λ) (D : ℝ → Vec d → Vec d → Vec d) (y : Vec d)
    (ζ : Vec d → ℝ) (z : Vec d × ℝ) : ℝ :=
  PDE.vecDot (PDE.matVecMul (a z.1) (D z.2 y z.1)) (PDE.spaceGradC1 ζ z.1)

/-- **The weak equation tested against `ζ_R`** (`PDE.Parabolic.weak_slice` on `B_{3R} × [t₁, t₂]`
for `P(·, y, ·)`, which solves (E.2)). -/
theorem cutoff_identity (hG : IsParabolicGreenFunction a G DxG D) {R : ℝ} (hR : 0 < R)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) (y : Vec d) (k : Fin d) :
    (∫ x, G t₂ y x * cutoffCoord R hR y k x) - (∫ x, G t₁ y x * cutoffCoord R hR y k x) =
      -∫ z in univ ×ˢ Ioc t₁ t₂, fluxIntegrand a D y (cutoffCoord R hR y k) z := by
  set ζ := cutoffCoord R hR y k with hζ
  set U := ball (0 : Vec d) (3 * R) with hU
  have hUo : IsOpen U := isOpen_ball 0 (3 * R)
  have hUm : MeasurableSet U := hUo.measurableSet
  have hsupp : tsupport ζ ⊆ U := tsupport_cutoffCoord_subset R hR y k
  have hζ0 : ∀ x, x ∉ U → ζ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  obtain ⟨u, hu, hsol⟩ := hG.solves_snd y (3 * R) (by positivity) t₁ t₂ ht₁ h12
  have hweak := isParabolicWeakSolution_of_isParabolicSolution a hsol
  obtain ⟨-, hid⟩ := PDE.Parabolic.weak_slice d 1 (max Λ 1) U hUo (Icc t₁ t₂) ordConnected_Icc
    (fun z : Vec d × ℝ => a z.1) (isParabolicCoeff_coefficientField a U (Icc t₁ t₂)) u hweak ζ
    (contDiff_cutoffCoord R hR y k) (hasCompactSupport_cutoffCoord R hR y k) hsupp t₁ t₂
    ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12
  have hpair : ∀ τ ∈ Icc t₁ t₂, ∫ x in U, u.toFun (x, τ) * ζ x = ∫ x, G τ y x * ζ x := by
    intro τ hτ
    rw [setIntegral_congr_fun hUm (g := fun x => G τ y x * ζ x) fun x hx => by
      simp only [(hu (x, τ) ⟨hx, hτ⟩).1]]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hζ0 x hx, mul_zero]
  have hflux : ∫ z in U ×ˢ Ioc t₁ t₂, PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z))
      (PDE.spaceGradC1 ζ z.1) = ∫ z in univ ×ˢ Ioc t₁ t₂, fluxIntegrand a D y ζ z := by
    rw [setIntegral_congr_fun (hUm.prod measurableSet_Ioc) (g := fluxIntegrand a D y ζ)
      fun z hz => by
        simp only [fluxIntegrand, (hu z ⟨hz.1, Ioc_subset_Icc_self hz.2⟩).2]]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod measurableSet_Ioc) (prod_mono (subset_univ _) subset_rfl)
      fun z hz => ?_).symm
    have hz1 : z.1 ∉ U := fun h => hz.2 ⟨h, hz.1.2⟩
    simp only [fluxIntegrand, spaceGradC1_eq_zero_of_notMem (fun h => hz1 (hsupp h))]
    simp [PDE.vecDot]
  rw [← hpair t₂ ⟨h12.le, le_rfl⟩, ← hpair t₁ ⟨le_rfl, h12.le⟩, hid]
  exact congrArg Neg.neg hflux

theorem euclideanNorm_coefficient_mulVec_le (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ)
    (x v : Vec d) : euclideanNorm ((a x).mulVec v) ≤ Λ * euclideanNorm v := by
  have h := euclideanSq_coefficient_mulVec_le_sq a x v
  calc euclideanNorm ((a x).mulVec v) = Real.sqrt (euclideanSq ((a x).mulVec v)) := rfl
    _ ≤ Real.sqrt (Λ ^ 2 * euclideanSq v) := Real.sqrt_le_sqrt h
    _ = Λ * euclideanNorm v := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΛ]
        rfl

theorem measure_slab_eq (t₁ t₂ : ℝ) :
    (volume : Measure (Vec d × ℝ)).restrict (univ ×ˢ Ioc t₁ t₂) =
      (volume : Measure (Vec d)).prod (volume.restrict (Ioc t₁ t₂)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem aestronglyMeasurable_coeff (a : CoefficientField d Λ) (i j : Fin d)
    (μ : Measure (Vec d × ℝ)) (hμ : μ ≤ volume) :
    AEStronglyMeasurable (fun z : Vec d × ℝ => a z.1 i j) μ := by
  have h1 := (a.locally_integrable i j).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun z : Vec d × ℝ => a z.1 i j) volume := by
    rw [Measure.volume_eq_prod]
    exact h1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  exact h2.mono_measure hμ

/-- `∇_yP(·, y, ·)` is integrable on every slab `ℝ^d × (t₁, t₂]`, `t₁ > 0`. -/
theorem integrable_norm_gradY_slab (hG : IsParabolicGreenFunction a G DxG D)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound D C α) (hC : 0 ≤ C)
    (hα : 0 < α) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (y : Vec d) :
    Integrable (fun z : Vec d × ℝ => euclideanNorm (D z.2 y z.1))
      (volume.restrict (univ ×ˢ Ioc t₁ t₂)) := by
  have hDm : Measurable (fun z : Vec d × ℝ => D z.2 y z.1) :=
    hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hnm : Measurable (fun z : Vec d × ℝ => euclideanNorm (D z.2 y z.1)) :=
    continuous_euclideanNorm_vec.measurable.comp hDm
  refine ⟨hnm.aestronglyMeasurable, ?_⟩
  show ∫⁻ z in univ ×ˢ Ioc t₁ t₂, ‖euclideanNorm (D z.2 y z.1)‖ₑ < ⊤
  have e : ∀ z : Vec d × ℝ, ‖euclideanNorm (D z.2 y z.1)‖ₑ =
      ENNReal.ofReal (euclideanNorm (D z.2 y z.1)) := fun z =>
    Real.enorm_eq_ofReal (Real.sqrt_nonneg _)
  simp_rw [e]
  rw [measure_slab_eq, lintegral_prod_symm _ hnm.ennreal_ofReal.aemeasurable]
  calc ∫⁻ s in Ioc t₁ t₂, ∫⁻ x, ENNReal.ofReal (euclideanNorm (D (x, s).2 y (x, s).1))
      ≤ ∫⁻ _s in Ioc t₁ t₂, ENNReal.ofReal (gradYConst d C α / Real.sqrt t₁) :=
        setLIntegral_mono' measurableSet_Ioc fun s hs =>
          (lintegral_gradY_le hG hY hm hGa hB hC hα (ht₁.trans hs.1) y).trans
            (ENNReal.ofReal_le_ofReal (gradYBound_le hα ht₁ hs.1.le))
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem tendsto_cutoff_pairing (hG : IsParabolicGreenFunction a G DxG D)
    (hGa : HasGaussianBound G C α) (hC : 0 ≤ C) (hα : 0 < α) {τ : ℝ} (hτ : 0 < τ) (y : Vec d)
    (k : Fin d) :
    Tendsto (fun n : ℕ => ∫ x, G τ y x * cutoffSeq n y k x) atTop
      (𝓝 (∫ x, G τ x y * (x - y) k)) := by
  have hsym : ∀ x, G τ y x = G τ x y := fun x => hG.symm τ hτ y x
  simp_rw [hsym]
  have hbm : Continuous (fun x => |G τ x y| * euclideanNorm (x - y)) :=
    (continuous_green_fst hG hτ y).abs.mul
      (continuous_euclideanNorm_vec.comp (continuous_id.sub continuous_const))
  refine tendsto_integral_of_dominated_convergence (fun x => |G τ x y| * euclideanNorm (x - y))
    (fun n => ?_) ?_ (fun n => ?_) ?_
  · exact ((continuous_green_fst hG hτ y).mul
      (contDiff_cutoffCoord _ _ y k).continuous).aestronglyMeasurable
  · refine ⟨hbm.aestronglyMeasurable, ?_⟩
    show ∫⁻ x, ‖|G τ x y| * euclideanNorm (x - y)‖ₑ < ⊤
    refine lt_of_le_of_lt (lintegral_mono fun x =>
      le_of_eq (Real.enorm_eq_ofReal (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))))
      (lt_of_le_of_lt (lintegral_green_mul_norm_le hGa hC hα hτ y) ENNReal.ofReal_lt_top)
  · refine Eventually.of_forall fun x => ?_
    set χ := PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) ((n : ℝ) + 1)
      (Nat.cast_add_one_pos n)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    show |χ.toFun x * (x - y) k| ≤ _
    rw [abs_mul, abs_of_nonneg (χ.nonneg x)]
    calc χ.toFun x * |(x - y) k| ≤ 1 * |(x - y) k| :=
          mul_le_mul_of_nonneg_right (χ.le_one x) (abs_nonneg _)
      _ ≤ euclideanNorm (x - y) := by rw [one_mul]; exact abs_apply_le_euclideanNorm'' _ k
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoff_eq_one x] with n hn
    rw [cutoffSeq_eq n y k hn]

theorem tendsto_cutoff_flux (hG : IsParabolicGreenFunction a G DxG D)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound D C α) (hC : 0 ≤ C)
    (hα : 0 < α) (hΛ : 0 ≤ Λ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (y : Vec d) (k : Fin d) :
    Tendsto (fun n : ℕ => ∫ z in univ ×ˢ Ioc t₁ t₂, fluxIntegrand a D y (cutoffSeq n y k) z)
      atTop (𝓝 (∫ z in univ ×ˢ Ioc t₁ t₂, PDE.matVecMul (a z.1) (D z.2 y z.1) k)) := by
  set μ := (volume : Measure (Vec d × ℝ)).restrict (univ ×ˢ Ioc t₁ t₂) with hμ
  have hDm : Measurable (fun z : Vec d × ℝ => D z.2 y z.1) :=
    hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hint := integrable_norm_gradY_slab (t₂ := t₂) hG hY hm hGa hB hC hα ht₁ y
  refine tendsto_integral_of_dominated_convergence
    (fun z => Λ * euclideanNorm (D z.2 y z.1) * (65 + 32 * euclideanNorm y))
    (fun n => ?_) ((hint.const_mul Λ).mul_const _) (fun n => ?_) ?_
  · have hg : ∀ i, Continuous (fun z : Vec d × ℝ => PDE.spaceGradC1 (cutoffSeq n y k) z.1 i) :=
      fun i => (((contDiff_cutoffCoord _ _ y k).continuous_fderiv (by simp)).clm_apply
        continuous_const).comp continuous_fst
    unfold fluxIntegrand PDE.vecDot PDE.matVecMul
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => AEStronglyMeasurable.mul ?_
      (hg i).aestronglyMeasurable
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (aestronglyMeasurable_coeff a i j μ Measure.restrict_le_self).mul
        ((measurable_pi_apply j).comp hDm).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    refine (abs_vecDot_spaceGradC1_le (Nat.cast_add_one_pos n)
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) y k _ z.1).trans ?_
    have hy0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_right (euclideanNorm_coefficient_mulVec_le hΛ a z.1 _)
      (by linarith)
  · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoff_eq_one z.1] with n hn
    unfold fluxIntegrand
    rw [spaceGradC1_cutoffSeq_eq n y k hn]
    exact (sum_mul_basisVec _ k).symm

/-- **(9.67) in integrated form**:
`m_k(t₂) − m_k(t₁) = −∫_{t₁}^{t₂} ∫ (a(x)∇P(s, y, x))_k dx ds`. -/
theorem moment_sub_eq_flux (hG : IsParabolicGreenFunction a G DxG D)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound D C α) (hC : 0 ≤ C)
    (hα : 0 < α) (hΛ : 0 ≤ Λ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) (y : Vec d)
    (k : Fin d) :
    (∫ x, G t₂ x y * (x - y) k) - (∫ x, G t₁ x y * (x - y) k) =
      -∫ z in univ ×ˢ Ioc t₁ t₂, PDE.matVecMul (a z.1) (D z.2 y z.1) k := by
  have h1 := (tendsto_cutoff_pairing hG hGa hC hα (ht₁.trans h12) y k).sub
    (tendsto_cutoff_pairing hG hGa hC hα ht₁ y k)
  have e : (fun n : ℕ => (∫ x, G t₂ y x * cutoffSeq n y k x) -
      ∫ x, G t₁ y x * cutoffSeq n y k x) =
      fun n => -∫ z in univ ×ˢ Ioc t₁ t₂, fluxIntegrand a D y (cutoffSeq n y k) z :=
    funext fun n => cutoff_identity hG (Nat.cast_add_one_pos n) ht₁ h12 y k
  have h2 : Tendsto (fun n : ℕ => (∫ x, G t₂ y x * cutoffSeq n y k x) -
      ∫ x, G t₁ y x * cutoffSeq n y k x) atTop
      (𝓝 (-∫ z in univ ×ˢ Ioc t₁ t₂, PDE.matVecMul (a z.1) (D z.2 y z.1) k)) := by
    rw [e]
    exact (tendsto_cutoff_flux hG hY hm hGa hB hC hα hΛ ht₁ y k).neg
  exact tendsto_nhds_unique h1 h2

end Slice

/-! ## The datum `a(·)e_k` and the time derivative -/

section Derivative

variable {Λ : ℝ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG D : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}

/-- The datum `Λ⁻¹ a(·)e_k` of (9.68), normalized to `|·| ≤ 1`. -/
def colField (a : CoefficientField d Λ) (k : Fin d) (x : Vec d) : Vec d :=
  Λ⁻¹ • (a x).mulVec (unitVector k)

theorem aemeasurable_colField (a : CoefficientField d Λ) (k : Fin d) :
    AEMeasurable (colField a k) volume := by
  refine aemeasurable_pi_iff.2 fun j => ?_
  simp only [colField, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact ((Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    ((a.locally_integrable j i).aestronglyMeasurable.mul_const _)).const_mul _).aemeasurable

/-- A measurable version of the datum. -/
def colFieldMeas (a : CoefficientField d Λ) (k : Fin d) : Vec d → Vec d :=
  (aemeasurable_colField a k).mk (colField a k)

theorem measurable_colFieldMeas (a : CoefficientField d Λ) (k : Fin d) :
    Measurable (colFieldMeas a k) :=
  (aemeasurable_colField a k).measurable_mk

theorem colField_ae_eq (a : CoefficientField d Λ) (k : Fin d) :
    colField a k =ᵐ[volume] colFieldMeas a k :=
  (aemeasurable_colField a k).ae_eq_mk

theorem euclideanNorm_colField_le (hΛ : 0 < Λ) (a : CoefficientField d Λ) (k : Fin d)
    (x : Vec d) : euclideanNorm (colField a k x) ≤ 1 := by
  have h1 : euclideanNorm (unitVector (d := d) k) = 1 := by
    have : euclideanSq (unitVector (d := d) k) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [euclideanNorm, this, Real.sqrt_one]
  have h2 := euclideanNorm_coefficient_mulVec_le hΛ.le a x (unitVector k)
  rw [h1, mul_one] at h2
  show PDE.vecEuclideanNorm (Λ⁻¹ • (a x).mulVec (unitVector k)) ≤ 1
  rw [PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.2 hΛ)]
  calc Λ⁻¹ * PDE.vecEuclideanNorm ((a x).mulVec (unitVector k)) ≤ Λ⁻¹ * Λ :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hΛ.le)
    _ = 1 := inv_mul_cancel₀ hΛ.ne'

theorem colFieldMeas_le (hΛ : 0 < Λ) (a : CoefficientField d Λ) (k : Fin d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), euclideanNorm (colFieldMeas a k x) ≤ 1 := by
  filter_upwards [colField_ae_eq a k] with x hx
  rw [← hx]
  exact euclideanNorm_colField_le hΛ a k x

/-- `Λ (Λ⁻¹ a(x)e_k) · v = (a(x)v)_k` (`a` symmetric). -/
theorem mul_dot_colField (hΛ : Λ ≠ 0) (a : CoefficientField d Λ) (k : Fin d) (x v : Vec d) :
    Λ * dot (colField a k x) v = PDE.matVecMul (a x) v k := by
  have hw : ∀ j, (a x).mulVec (unitVector k) j = a x k j := fun j => by
    have hs : a x j k = a x k j := by
      have h := congrFun (congrFun (a.symmetric x) k) j
      rwa [Matrix.transpose_apply] at h
    rw [← hs]
    simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]
  calc Λ * dot (colField a k x) v
      = Λ * Λ⁻¹ * ∑ j, (a x).mulVec (unitVector k) j * v j := by
        simp only [colField, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, a x k j * v j := by
        rw [mul_inv_cancel₀ hΛ, one_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [hw j]
    _ = PDE.matVecMul (a x) v k := rfl

theorem integral_flux_eq (hΛ : Λ ≠ 0) (a : CoefficientField d Λ) (s : ℝ) (y : Vec d)
    (k : Fin d) :
    ∫ x, PDE.matVecMul (a x) (D s y x) k = -(Λ * kernelSolution (colFieldMeas a k) D s y) := by
  rw [kernelSolution, mul_neg, neg_neg, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [colField_ae_eq a k] with x hx
  rw [← hx, mul_dot_colField hΛ]

variable {a : CoefficientField d Λ}

/-- **(9.67)**: `m_k(t₂) − m_k(t₁) = ∫_{t₁}^{t₂} Λ u_k(s, y) ds`, `u_k` the solution (9.2) with
the datum `Λ⁻¹ a(·)e_k`. -/
theorem moment_sub_eq_integral (hG : IsParabolicGreenFunction a G DxG D)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound D C α) (hC : 0 ≤ C)
    (hα : 0 < α) (hΛ : 0 < Λ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) (y : Vec d)
    (k : Fin d) :
    (∫ x, G t₂ x y * (x - y) k) - (∫ x, G t₁ x y * (x - y) k) =
      ∫ s in Ioc t₁ t₂, Λ * kernelSolution (colFieldMeas a k) D s y := by
  rw [moment_sub_eq_flux hG hY hm hGa hB hC hα hΛ.le ht₁ h12 y k]
  have hDm : Measurable (fun z : Vec d × ℝ => D z.2 y z.1) :=
    hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hint : Integrable (fun z : Vec d × ℝ => PDE.matVecMul (a z.1) (D z.2 y z.1) k)
      (volume.restrict (univ ×ˢ Ioc t₁ t₂)) := by
    refine ((integrable_norm_gradY_slab (t₂ := t₂) hG hY hm hGa hB hC hα ht₁ y).const_mul
      Λ).mono' ?_ (Eventually.of_forall fun z => ?_)
    · unfold PDE.matVecMul
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (aestronglyMeasurable_coeff a k j _ Measure.restrict_le_self).mul
          ((measurable_pi_apply j).comp hDm).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact (abs_apply_le_euclideanNorm'' _ k).trans
        (euclideanNorm_coefficient_mulVec_le hΛ.le a z.1 _)
  rw [measure_slab_eq] at hint ⊢
  rw [integral_prod_symm _ hint, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  simp only
  rw [integral_flux_eq hΛ.ne' a s y k, neg_neg]

/-- The time derivative `Λ u_k(t, y)` is continuous in `t > 0`. -/
theorem continuousOn_kernel_colField (hG : IsParabolicGreenFunction a G DxG D)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound D C α) (hC : 0 ≤ C)
    (hα : 0 < α) (hΛ : 0 < Λ) (y : Vec d) (k : Fin d) :
    ContinuousOn (fun s => Λ * kernelSolution (colFieldMeas a k) D s y) (Ioi 0) :=
  continuousOn_const.mul ((continuousOn_kernelSolution hG hY hm hGa hB hC hα
    (measurable_colFieldMeas a k) (colFieldMeas_le hΛ a k)).comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hs => ⟨hs, mem_univ _⟩)

theorem hasDerivAt_moment_coord (hG : IsParabolicGreenFunction a G DxG D)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound D C α) (hC : 0 ≤ C)
    (hα : 0 < α) (hΛ : 0 < Λ) {t : ℝ} (ht : 0 < t) (y : Vec d) (k : Fin d) :
    HasDerivAt (fun τ => ∫ x, G τ x y * (x - y) k)
      (Λ * kernelSolution (colFieldMeas a k) D t y) t := by
  set H : ℝ → ℝ := fun s => Λ * kernelSolution (colFieldMeas a k) D s y with hH
  have hHc := continuousOn_kernel_colField hG hY hm hGa hB hC hα hΛ y k
  have ht₁ : 0 < t / 2 := half_pos ht
  have hlt : t / 2 < t := half_lt_self ht
  have hint : IntervalIntegrable H volume (t / 2) t := by
    refine (hHc.mono fun s hs => ?_).intervalIntegrable
    rw [uIcc_of_le hlt.le] at hs
    exact ht₁.trans_le hs.1
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hint
    (hHc.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hHc.continuousAt (isOpen_Ioi.mem_nhds ht))).const_add (∫ x, G (t / 2) x y * (x - y) k)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hlt] with τ hτ
  rw [intervalIntegral.integral_of_le (le_of_lt hτ),
    ← moment_sub_eq_integral hG hY hm hGa hB hC hα hΛ ht₁ hτ y k]
  ring

/-- **(9.67)**: `t ↦ m(t, y)` is differentiable, with derivative `(Λ u_k(t, y))_k`. -/
theorem hasDerivAt_greenMoment (hG : IsParabolicGreenFunction a G DxG D)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound D C α) (hC : 0 ≤ C)
    (hα : 0 < α) (hΛ : 0 < Λ) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    HasDerivAt (fun τ => greenFirstMoment G τ y)
      (fun k => Λ * kernelSolution (colFieldMeas a k) D t y) t := by
  refine hasDerivAt_pi.2 fun k => ?_
  refine (hasDerivAt_moment_coord hG hY hm hGa hB hC hα hΛ ht y k).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact greenFirstMoment_apply hG hGa hC hα hτ y k

/-- **(9.63) for one coefficient field**. -/
theorem estimate_963_of_bounds (hG : IsParabolicGreenFunction a G DxG D)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound D C α) (hC : 0 ≤ C)
    (hα : 0 < α) (hΛ : 0 < Λ) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t ∧
      euclideanNorm (greenFirstMoment G t y) +
          t * euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) t) ≤
        (d * (C * (8 * Real.pi / α) ^ ((d : ℝ) / 2) * Real.sqrt (8 / α)) +
          d * Λ * gradYConst d C α) * t ^ (1 / 2 : ℝ) := by
  have hd := hasDerivAt_greenMoment hG hY hm hGa hB hC hα hΛ ht y
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, ← Real.sqrt_eq_rpow]
  have h1 := norm_greenFirstMoment_le hG hGa hC hα ht y
  have h2 : euclideanNorm (fun k => Λ * kernelSolution (colFieldMeas a k) D t y) ≤
      d * Λ * gradYBound d C α t := by
    refine (PDE.vecEuclideanNorm_le_sum_abs _).trans ?_
    calc ∑ k : Fin d, |Λ * kernelSolution (colFieldMeas a k) D t y|
        ≤ ∑ _k : Fin d, Λ * gradYBound d C α t := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_pos hΛ]
          exact mul_le_mul_of_nonneg_left (abs_kernelSolution_le hG hY hm hGa hB hC hα
            (colFieldMeas_le hΛ a k) ht y) hΛ.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h3 : t * euclideanNorm (fun k => Λ * kernelSolution (colFieldMeas a k) D t y) ≤
      d * Λ * gradYConst d C α * Real.sqrt t := by
    calc t * euclideanNorm (fun k => Λ * kernelSolution (colFieldMeas a k) D t y)
        ≤ t * (d * Λ * gradYBound d C α t) := mul_le_mul_of_nonneg_left h2 ht.le
      _ = d * Λ * (t * gradYBound d C α t) := by ring
      _ = _ := by rw [mul_gradYBound hα ht]; ring
  linarith

end Derivative

/-- **(9.63) from Proposition E.1** (the first conjunct of `lemma_9_14_statement`):
`|m(t, y)| + t|∂ₜm(t, y)| ≤ C t^{1/2}` for every Green family, every coefficient field, `t > 0`
and `y`, with the differentiability of `t ↦ m(t, y)`. Printed step proved; input Proposition E.1
open. -/
theorem estimate_9_63_of {Λ : ℝ} (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) :
    ∃ C' : ℝ, ∀ (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFamily G DxG DyG → ∀ a, ∀ t : ℝ, 0 < t → ∀ y : Vec d,
        DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t ∧
        euclideanNorm (greenFirstMoment (G a) t y) +
            t * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t) ≤
          C' * t ^ (1 / 2 : ℝ) := by
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  set α : ℝ := (2 * Λ)⁻¹ with hαdef
  have hα : α ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, by
    rw [hαdef]; exact inv_strictAnti₀ (by positivity) (by linarith)⟩
  refine ⟨d * (Cf α * (8 * Real.pi / α) ^ ((d : ℝ) / 2) * Real.sqrt (8 / α)) +
    d * Λ * gradYConst d (Cf α) α, fun G DxG DyG hF a t ht y => ?_⟩
  obtain ⟨D, hGD, hYD, hmD, -⟩ := exists_measurable_gradY (hF.green a) (hF.sliceGradY a)
  have hb := hCf a (G a) (DxG a) D hGD α hα
  have hGa : HasGaussianBound (G a) (Cf α) α := fun t ht x y => (hb t ht x y).1
  have hB : HasGradYCylinderBound D (Cf α) α := fun t ht x y r hr =>
    le_trans (by gcongr; exact le_add_self) ((hb t ht x y).2 r hr)
  have hC : 0 ≤ Cf α := by
    have h := hGa 1 one_pos 0 0
    simp only [sub_self, Real.one_rpow, mul_one] at h
    have e : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
    rw [e, mul_zero, zero_div, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  exact estimate_963_of_bounds hGD hYD hmD hGa hB hC hα.1 (by linarith) ht y

end Lemma914

end QSH
