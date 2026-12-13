import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417Measurable
import QuantitativeStochasticHomogenization.Ch04.Sec01.Lemma44

/-!
# Lemma 4.25 for `α ∈ (0, d/2]`, and its variational form at `α = d`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.6, Lemma 4.25, first paragraph of the proof: "By Theorem 4.6, `Fluc(s, d/2)` holds for
every `s ∈ (0, 2)`. Therefore Lemma 4.17 holds for `α = d/2` and `s ∈ (0, 2)` which, in view of
(4.13) and (4.14), implies the lemma for such `α` and `s`", and "(4.138) is an immediate
consequence of (4.19) and (4.128)".

The book states the lemma for `α ∈ (0, d]`; its proof for `α > d/2` has a wrong step (4.140), and
the statement is expected to fail there (exact in a `d = 1` model; see `CORRESPONDENCE.md`).
Proved here: (4.137) and the energy reading of (4.138) for `α ∈ (0, d/2]`, and at `α = d` the
variational form that (4.19) and (4.128) give.

Range of the energy reading: (4.138) in the energy reading is proved here for `s ∈ (0, 1)` only.
With (4.14), `J₁ - ½∫Φ G_ξ·aG_ξ = ∫Φ δ·a∇v - ½∫Φ δ·aδ`. The first term is linear in `δ` (and
`∇v` is bounded), so it is `O_s(C r^{-d/2})` for every `s < 2` by (4.128). The second is `≥ 0`,
it is not bounded, and it is only `O_{s/2}(C r^{-d})`, which is not `O_s(C r^{-α})` for `s ≥ 1`
(its tail at large values is heavier). Since `|X| ≥ ½∫Φδ·aδ - C‖δ‖`, the energy reading at
`s ≥ 1` needs a tail bound on `‖δ‖²` that the book does not prove; that range stays open. The same
point limits (4.4) of Theorem 4.1 to `s < 1` by the book's argument. (4.138) is used nowhere later
in the book.

Notation: `Φ = Φ_{x,r}`, `ξ = -p + ā⁻¹q`, `G_ξ = ξ + ∇φ_ξ` (`lemma425Field`), `v` the maximizer of
`J₁(Φ, p, q)` and `δ = ∇v - G_ξ`, `ℓ(g) = -p·ag + q·g`.

* Step 1 (`lemma_4_25_maximizer_distance`), (4.128) at `α = d/2`: `‖δ‖_{L²(Φ)} ≤ O_s(C r^{-d/2})`
  for every `s ∈ (0, 2)`, with the constant chosen before the law, from `lemma_4_17` and
  `Fluc(s, d/2)` for every law (`exists_uniform_flucEstimateAt_half_dim`).
* Pathwise (`J1_sub_bounds_l425`): almost surely `G_ξ` is the gradient of an element `w` of `A₁`
  ((4.12)). By (4.13) and (4.14), `J₁ = ½ ∫ Φ ℓ(∇v)`, so `J₁ - ½ ∫ Φ ℓ(G_ξ) = ½ ∫ Φ ℓ(δ)`, which
  is at most `C ‖δ‖` by Cauchy–Schwarz (`∫ Φ = 1`, `|a| ≤ Λ`). By (4.19) with `w`,
  `J₁ - j₁(G_ξ) = ½ ∫ Φ δ·aδ ∈ [0, (Λ/2) ‖δ‖²]`. Finally
  `J₁ - ½ ∫ Φ G_ξ·aG_ξ = 2 (J₁ - ½ ∫ Φ ℓ(G_ξ)) - (J₁ - j₁(G_ξ))`.
* (4.137) (`lemma_4_25`), the variational form (`lemma_4_25_variational`, `O_{s/2}(C r^{-d})`
  from `‖δ‖² ≤ O_{s/2}(C r^{-d})`), and the energy reading (`lemma_4_25_energy`, for `s < 1`: the
  variational form at the exponent `2s`, and `|X| ≤ 2 max(2|J₁ - ½ ∫ Φ ℓ(G_ξ)|, J₁ - j₁(G_ξ))`
  with the maximum rule `osBound_max`).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- The corrected field `G_ξ = ξ + ∇φ_ξ` of slope `ξ = -p + ā⁻¹ q` (the field of `lemma_4_17`). -/
def lemma425Field {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (p q : Vec d)
    (a : CoefficientField d Λ) (y : Vec d) : Vec d :=
  homogenizedSlope S.homogenized p q + (S.corrector (homogenizedSlope S.homogenized p q)).grad a y

/-! ## Deterministic facts -/

/-- **Cauchy–Schwarz against a mask of mass one**: `|∫ Ψ f| ≤ (∫ Ψ f²)^{1/2}` for `Ψ ≥ 0`,
`∫ Ψ = 1`. -/
theorem abs_integral_mask_le_sqrt_l425 {Ψ f : Vec d → ℝ} (hΨ0 : ∀ y, 0 ≤ Ψ y)
    (hΨ : Integrable Ψ) (h1 : ∫ y, Ψ y = 1) (hf : Integrable fun y => Ψ y * f y)
    (hf2 : Integrable fun y => Ψ y * f y ^ 2) :
    |∫ y, Ψ y * f y| ≤ Real.sqrt (∫ y, Ψ y * f y ^ 2) := by
  set m := ∫ y, Ψ y * f y with hm
  have h0 : 0 ≤ ∫ y, Ψ y * (f y - m) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hΨ0 y) (sq_nonneg _)
  have e : (∫ y, Ψ y * (f y - m) ^ 2) = (∫ y, Ψ y * f y ^ 2) - 2 * m * m + m ^ 2 := by
    calc (∫ y, Ψ y * (f y - m) ^ 2)
        = ∫ y, ((Ψ y * f y ^ 2 - (2 * m) * (Ψ y * f y)) + m ^ 2 * Ψ y) := by
          congr 1
          funext y
          ring
      _ = (∫ y, (Ψ y * f y ^ 2 - (2 * m) * (Ψ y * f y))) + ∫ y, m ^ 2 * Ψ y :=
          integral_add (hf2.sub (hf.const_mul _)) (hΨ.const_mul _)
      _ = _ := by
          rw [integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const_mul, h1, ← hm]
          ring
  rw [e] at h0
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- `ℓ(g)² ≤ 2 (Λ² + 1) |g|²` for `ℓ(g) = -p·a g + q·g` and `|p|, |q| ≤ 1`. -/
theorem sq_load_le_l425 (a : CoefficientField d Λ) (y : Vec d) {p q : Vec d}
    (hp : euclideanNorm p ≤ 1) (hq : euclideanNorm q ≤ 1) (g : Vec d) :
    (-dot p ((a y).mulVec g) + dot q g) ^ 2 ≤ 2 * (Λ ^ 2 + 1) * euclideanNorm g ^ 2 := by
  have hp2 : euclideanSq p ≤ 1 := by
    rw [← euclideanNorm_sq]
    nlinarith [euclideanNorm_nonneg p]
  have hq2 : euclideanSq q ≤ 1 := by
    rw [← euclideanNorm_sq]
    nlinarith [euclideanNorm_nonneg q]
  have h1 := sq_dot_le' p ((a y).mulVec g)
  have h2 := sq_dot_le' q g
  have h3 := euclideanSq_mulVec_le a y g
  have hag := euclideanSq_nonneg ((a y).mulVec g)
  have hg := euclideanSq_nonneg g
  have h1' : dot p ((a y).mulVec g) ^ 2 ≤ euclideanSq ((a y).mulVec g) :=
    h1.trans (by nlinarith [mul_le_mul_of_nonneg_right hp2 hag])
  have h2' : dot q g ^ 2 ≤ euclideanSq g :=
    h2.trans (by nlinarith [mul_le_mul_of_nonneg_right hq2 hg])
  rw [euclideanNorm_sq]
  nlinarith [sq_nonneg (dot p ((a y).mulVec g) + dot q g)]

/-- `|u - v|² = |v - u|²`. -/
theorem euclideanSq_sub_comm_l425 (u v : Vec d) : euclideanSq (u - v) = euclideanSq (v - u) := by
  simp only [euclideanSq, dot]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

section Pathwise

variable {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P}
  {a : CoefficientField d Λ} {Ψ : Vec d → ℝ}

/-- **The pathwise part of the proof.** Let `v` maximize `J₁(Ψ, p, q)`, let `G` agree almost
everywhere with the gradient of `w ∈ A₁`, and write `‖δ‖² = ∫ Ψ |∇v - G|²`. Then `‖δ‖² < ∞`;
by (4.13)-(4.14), `|J₁ - ½ ∫ Ψ ℓ(G)| ≤ (2 (Λ² + 1))^{1/2} / 2 · ‖δ‖`; by (4.19),
`0 ≤ J₁ - j₁(G) ≤ (Λ/2) ‖δ‖²`; and `J₁ - ½ ∫ Ψ G·aG = 2 (J₁ - ½ ∫ Ψ ℓ(G)) - (J₁ - j₁(G))`. -/
theorem J1_sub_bounds_l425 (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) {p q : Vec d}
    (hp : euclideanNorm p ≤ 1) (hq : euclideanNorm q ≤ 1) {v w : HarmonicA1 a}
    (hv : IsJ1Maximizer a Ψ p q v) {G : Vec d → Vec d} (hG : G =ᵐ[volume] w.grad) :
    Integrable (fun y => Ψ y * euclideanNorm (v.grad y - G y) ^ 2) ∧
    |J1 a Ψ p q - (1 / 2 : ℝ) * ∫ y, Ψ y * (-dot p ((a y).mulVec (G y)) + dot q (G y))| ≤
      Real.sqrt (2 * (Λ ^ 2 + 1)) / 2 *
        Real.sqrt (∫ y, Ψ y * euclideanNorm (v.grad y - G y) ^ 2) ∧
    0 ≤ J1 a Ψ p q - j1Functional a Ψ p q G ∧
    J1 a Ψ p q - j1Functional a Ψ p q G ≤
      Λ / 2 * ∫ y, Ψ y * euclideanNorm (v.grad y - G y) ^ 2 ∧
    J1 a Ψ p q - (1 / 2 : ℝ) * ∫ y, Ψ y * dot (G y) ((a y).mulVec (G y)) =
      2 * (J1 a Ψ p q - (1 / 2 : ℝ) * ∫ y, Ψ y * (-dot p ((a y).mulVec (G y)) + dot q (G y))) -
        (J1 a Ψ p q - j1Functional a Ψ p q G) := by
  obtain ⟨hint, hiff⟩ := hS.isJ1Maximizer_iff_firstVariation hΨ p q v
  have hfv := hiff.mp hv
  obtain ⟨-, hJv⟩ := hv.J1_eq_integral hS hΨ
  obtain ⟨i1, i2, e2⟩ := hv.secondVariation hS hΨ w
  obtain ⟨cw, hcw⟩ := hS.liouville w
  have hww := (hΨ.integral_grad_dot_eq hcw hcw).1
  have hΨm : AEMeasurable Ψ volume := hΨ.integrable.aestronglyMeasurable.aemeasurable
  have hvm : AEMeasurable v.grad volume :=
    (measurable_correctedAffineGrad S a _).aemeasurable.congr
      ((hv.grad_ae_eq hS hΨ).mono fun _ h => h.symm)
  have hwm : AEMeasurable w.grad volume :=
    (measurable_correctedAffineGrad S a cw).aemeasurable.congr (hcw.mono fun _ h => h.symm)
  have hN : Measurable fun z : Vec d => euclideanNorm z := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  -- `‖δ‖² < ∞`, with `δ = ∇v - ∇w`
  have hδ : ∀ y, euclideanNorm (v.grad y - w.grad y) ^ 2 ≤
      dot (w.grad y - v.grad y) ((a y).mulVec (w.grad y - v.grad y)) := by
    intro y
    rw [euclideanNorm_sq, euclideanSq_sub_comm_l425]
    exact (a.elliptic y _).1
  have iδ : Integrable fun y => Ψ y * euclideanNorm (v.grad y - w.grad y) ^ 2 := by
    refine i1.mono'
      ((hΨm.mul ((hN.comp_aemeasurable (hvm.sub hwm)).pow_const 2)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΨ.nonneg y) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hδ y) (hΨ.nonneg y)
  have hEG : (∫ y, Ψ y * euclideanNorm (v.grad y - G y) ^ 2) =
      ∫ y, Ψ y * euclideanNorm (v.grad y - w.grad y) ^ 2 :=
    integral_congr_ae (hG.mono fun y hy => by simp only [hy])
  have iδG : Integrable fun y => Ψ y * euclideanNorm (v.grad y - G y) ^ 2 :=
    iδ.congr (hG.mono fun y hy => by simp only [hy])
  -- the integrals at `G` are those at `∇w`
  have hLG : (∫ y, Ψ y * (-dot p ((a y).mulVec (G y)) + dot q (G y))) =
      ∫ y, Ψ y * (-dot p ((a y).mulVec (w.grad y)) + dot q (w.grad y)) :=
    integral_congr_ae (hG.mono fun y hy => by simp only [hy])
  have hQG : (∫ y, Ψ y * dot (G y) ((a y).mulVec (G y))) =
      ∫ y, Ψ y * dot (w.grad y) ((a y).mulVec (w.grad y)) :=
    integral_congr_ae (hG.mono fun y hy => by simp only [hy])
  have hjG : j1Functional a Ψ p q G = j1Functional a Ψ p q w.grad :=
    j1Functional_congr_ae a Ψ p q hG
  -- `j₁(∇w) = -½ ∫ Ψ ∇w·a∇w + ∫ Ψ ℓ(∇w)`
  have hj : j1Functional a Ψ p q w.grad =
      -(1 / 2 : ℝ) * (∫ y, Ψ y * dot (w.grad y) ((a y).mulVec (w.grad y))) +
        ∫ y, Ψ y * (-dot p ((a y).mulVec (w.grad y)) + dot q (w.grad y)) := by
    unfold j1Functional
    rw [← integral_const_mul, ← integral_add (hww.const_mul _) (hint w).2]
    congr 1
    funext y
    ring
  -- (4.13) with `w = v` and (4.14): `J₁ = ½ ∫ Ψ ℓ(∇v)`
  have hJℓ : J1 a Ψ p q =
      (1 / 2 : ℝ) * ∫ y, Ψ y * (-dot p ((a y).mulVec (v.grad y)) + dot q (v.grad y)) := by
    rw [hJv, hfv v]
  -- `J₁ - ½ ∫ Ψ ℓ(G) = ½ ∫ Ψ ℓ(δ)`
  set f : Vec d → ℝ := fun y =>
    -dot p ((a y).mulVec (v.grad y - w.grad y)) + dot q (v.grad y - w.grad y) with hfdef
  have hf : (fun y => Ψ y * f y) = fun y =>
      Ψ y * (-dot p ((a y).mulVec (v.grad y)) + dot q (v.grad y)) -
        Ψ y * (-dot p ((a y).mulVec (w.grad y)) + dot q (w.grad y)) := by
    funext y
    simp only [hfdef, Matrix.mulVec_sub, dot]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have ifl : Integrable fun y => Ψ y * f y := by
    rw [hf]
    exact (hint v).2.sub (hint w).2
  have hlin : J1 a Ψ p q - (1 / 2 : ℝ) *
      ∫ y, Ψ y * (-dot p ((a y).mulVec (G y)) + dot q (G y)) =
      (1 / 2 : ℝ) * ∫ y, Ψ y * f y := by
    rw [hLG, hJℓ, hf, integral_sub (hint v).2 (hint w).2]
    ring
  have hfm : AEMeasurable f volume := by
    have hd := hvm.sub hwm
    exact ((aemeasurable_dot aemeasurable_const (aemeasurable_mulVec a hd)).neg).add
      (aemeasurable_dot aemeasurable_const hd)
  have hf2le : ∀ y, Ψ y * f y ^ 2 ≤
      2 * (Λ ^ 2 + 1) * (Ψ y * euclideanNorm (v.grad y - w.grad y) ^ 2) := by
    intro y
    have := mul_le_mul_of_nonneg_left (sq_load_le_l425 a y hp hq (v.grad y - w.grad y))
      (hΨ.nonneg y)
    linarith
  have if2 : Integrable fun y => Ψ y * f y ^ 2 := by
    refine (iδ.const_mul (2 * (Λ ^ 2 + 1))).mono' (hΨm.mul (hfm.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΨ.nonneg y) (sq_nonneg _))]
    exact hf2le y
  have hcs := abs_integral_mask_le_sqrt_l425 hΨ.nonneg hΨ.integrable hΨ.integral_eq_one ifl if2
  have hf2int : (∫ y, Ψ y * f y ^ 2) ≤
      2 * (Λ ^ 2 + 1) * ∫ y, Ψ y * euclideanNorm (v.grad y - w.grad y) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono if2 (iδ.const_mul _) hf2le
  have hΛ2 : 0 ≤ 2 * (Λ ^ 2 + 1) := by positivity
  -- (4.19): `J₁ - j₁(G) = ½ ∫ Ψ δ·aδ`
  have hvar : J1 a Ψ p q - j1Functional a Ψ p q G =
      (1 / 2 : ℝ) * ∫ y, Ψ y * dot (w.grad y - v.grad y) ((a y).mulVec (w.grad y - v.grad y)) := by
    rw [hjG, e2]
  refine ⟨iδG, ?_, ?_, ?_, ?_⟩
  · rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hEG]
    calc (1 / 2 : ℝ) * |∫ y, Ψ y * f y|
        ≤ (1 / 2 : ℝ) * Real.sqrt (∫ y, Ψ y * f y ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ (1 / 2 : ℝ) * Real.sqrt (2 * (Λ ^ 2 + 1) *
            ∫ y, Ψ y * euclideanNorm (v.grad y - w.grad y) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf2int) (by norm_num)
      _ = _ := by
          rw [Real.sqrt_mul hΛ2]
          ring
  · rw [hvar]
    exact mul_nonneg (by norm_num) (integral_nonneg fun y =>
      mul_nonneg (hΨ.nonneg y) (form_nonneg a y _))
  · rw [hvar, hEG, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono (i1.const_mul _) ((iδ.const_mul _)) fun y => ?_
    have h := (a.elliptic y (w.grad y - v.grad y)).2
    have he : euclideanSq (w.grad y - v.grad y) = euclideanNorm (v.grad y - w.grad y) ^ 2 := by
      rw [euclideanNorm_sq, euclideanSq_sub_comm_l425]
    rw [he] at h
    have := mul_le_mul_of_nonneg_left h (hΨ.nonneg y)
    simp only
    nlinarith [hΨ.nonneg y]
  · rw [hQG, hjG, hj, hLG]
    ring

end Pathwise

/-! ## Almost sure facts and measurability -/

section Random

variable {P : Measure (CoefficientField d Λ)}

/-- **(4.12) for `G_ξ`**: almost surely, `G_ξ` is, up to a null set, the gradient of an element of
`A₁`. -/
theorem ae_exists_harmonicA1_lemma425Field_l425 (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (p q : Vec d) :
    ∀ᵐ a ∂P, ∃ w : HarmonicA1 a, lemma425Field S p q a =ᵐ[volume] w.grad := by
  filter_upwards [ae_j1Structure hd hΛ hP S,
    ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S (homogenizedSlope S.homogenized p q)]
    with a hS hc
  obtain ⟨w, hw⟩ := hS.exists_affine (homogenizedSlope S.homogenized p q)
  refine ⟨w, ?_⟩
  filter_upwards [hc] with y hy
  rw [hw, correctedAffineGrad_eq_correctedField]
  exact hy

/-- **A family of maximizers** `v(·, Φ_{x,r}, p, q)`, almost surely (Lemma 4.4). -/
theorem exists_maximizer_family_l425 (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (x : Vec d) {r : ℝ} (hr : 0 < r) (p q : Vec d) :
    ∃ v : (a : CoefficientField d Λ) → HarmonicA1 a,
      ∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a) := by
  classical
  refine ⟨fun a => if h : ∃ w : HarmonicA1 a, IsJ1Maximizer a (heatKernel x r) p q w then
    h.choose else zeroHarmonicA1 a, ?_⟩
  filter_upwards [ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S] with a hS hM
  obtain ⟨w, hw, -⟩ := hS.exists_isJ1Maximizer (hM x r hr) p q
  split_ifs with h
  · exact h.choose_spec
  · exact absurd ⟨w, hw⟩ h

/-- **Measurability of the averages of `G_ξ`**: for a measurable `f`,
`a ↦ ∫ Φ_{x,r} f(G_ξ, aG_ξ)` is measurable (the corrector gradients are jointly measurable, and
`a(y)` agrees for almost every `y` with the jointly measurable `coefficientVersion a y`). -/
theorem measurable_integral_lemma425Field_l425 (S : HomogenizationData P) (x : Vec d) (r : ℝ)
    (p q : Vec d) (f : Vec d → Vec d → ℝ) (hf : Measurable fun m : Vec d × Vec d => f m.1 m.2) :
    Measurable fun a : CoefficientField d Λ => ∫ y, heatKernel x r y *
      f (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y)) := by
  have hG : Measurable fun w : CoefficientField d Λ × Vec d => lemma425Field S p q w.1 w.2 :=
    measurable_const.add (S.corrector _).measurable_grad
  have hAG := measurable_mulVec_coefficientVersion hG
  have hg : Measurable fun w : CoefficientField d Λ × Vec d => ((x, r), w.2) :=
    measurable_const.prodMk measurable_snd
  have hK : Measurable fun w : CoefficientField d Λ × Vec d => heatKernel x r w.2 :=
    (measurable_heatKernel_center_radius (d := d)).comp hg
  let F : CoefficientField d Λ × Vec d → ℝ := fun w => heatKernel x r w.2 *
    f (lemma425Field S p q w.1 w.2)
      ((coefficientVersion w.1 w.2).mulVec (lemma425Field S p q w.1 w.2))
  have h2 : Measurable fun w : CoefficientField d Λ × Vec d => (lemma425Field S p q w.1 w.2,
      (coefficientVersion w.1 w.2).mulVec (lemma425Field S p q w.1 w.2)) := hG.prodMk hAG
  have h3 : Measurable fun w : CoefficientField d Λ × Vec d => f (lemma425Field S p q w.1 w.2)
      ((coefficientVersion w.1 w.2).mulVec (lemma425Field S p q w.1 w.2)) := hf.comp h2
  have hF : Measurable F := hK.mul h3
  have hfun : (fun a : CoefficientField d Λ => ∫ y, heatKernel x r y *
      f (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y))) =
      fun a => ∫ y, F (a, y) := by
    funext a
    refine integral_congr_ae ?_
    filter_upwards [ae_coefficientVersion_eq a] with y hy
    show _ = heatKernel x r y * f (lemma425Field S p q a y)
      ((coefficientVersion a y).mulVec (lemma425Field S p q a y))
    rw [hy]
  rw [hfun]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

end Random

/-! ## `O_s` bounds for almost surely measurable variables -/

section Os

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `X ≥ 0` and `X ≤ O_s(θ)` give `X² ≤ O_{s/2}(θ²)`. -/
theorem AEOsBound.sq_l425 {X : Ω → ℝ} {s θ : ℝ} (h : AEOsBound P X s θ)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) : AEOsBound P (fun ω => X ω ^ 2) (s / 2) (θ ^ 2) := by
  obtain ⟨Y, hXY, hY⟩ := h.exists_osBound
  have hY' : OsBound P (fun ω => max (Y ω) 0) s θ := by
    refine ⟨hY.1.max measurable_const, hY.2.1, hY.2.2.1, ?_⟩
    calc (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (max (Y ω) 0) 0) ^ s)) ∂P)
        = ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (Y ω) 0) ^ s)) ∂P := by
          simp only [max_eq_left (le_max_right _ (0 : ℝ))]
      _ ≤ 2 := hY.2.2.2
  have h2 := hY'.rpow (fun ω => le_max_right _ _) (t := 2) two_pos
  have hθ : θ ^ (2 : ℝ) = θ ^ 2 := Real.rpow_natCast θ 2
  rw [hθ] at h2
  refine h2.aeOsBound_of_ae_eq ?_
  filter_upwards [hXY, hX0] with ω h1 h2'
  rw [← h1, max_eq_left h2', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `max(X, Y) ≤ O_s(2^{1/s} max(θ₁, θ₂))` for `X ≤ O_s(θ₁)`, `Y ≤ O_s(θ₂)`, every `s > 0`. -/
theorem AEOsBound.max_l425 {X Y : Ω → ℝ} {s θ₁ θ₂ : ℝ} (hX : AEOsBound P X s θ₁)
    (hY : AEOsBound P Y s θ₂) :
    AEOsBound P (fun ω => max (X ω) (Y ω)) s ((2 : ℝ) ^ s⁻¹ * max θ₁ θ₂) := by
  obtain ⟨X', hXX', hX'⟩ := hX.exists_osBound
  obtain ⟨Y', hYY', hY'⟩ := hY.exists_osBound
  refine (osBound_max hX' hY').aeOsBound_of_ae_eq ?_
  filter_upwards [hXX', hYY'] with ω h1 h2
  rw [h1, h2]

end Os

/-! ## Lemma 4.25 -/

/-- **Step 1, (4.128) at `α = d/2`**: for every `s ∈ (0, 2)` there is `C` with
`‖∇v - G_ξ‖_{L²(Φ_{x,r})} ≤ O_s(C r^{-d/2})` for every law, every family `v` of maximizers of
`J₁(Φ_{x,r}, p, q)`, `r ≥ 1` and `p, q ∈ B₁`: Lemma 4.17 at `α = d/2`, with `Fluc(s, d/2)` for
every law (Theorem 4.6). -/
theorem lemma_4_25_maximizer_distance (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
          (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
          AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x r y *
              euclideanNorm ((v a).grad y - lemma425Field S p q a y) ^ 2))
            s (C * r ^ (-((d : ℝ) / 2))) := by
  have hG := uniformGaussianInputs_holds hd hΛ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb2 : 0 < (d : ℝ) / 2 := by linarith
  obtain ⟨CF, hCF, hF⟩ := exists_uniform_flucEstimateAt_half_dim hd
    (hG.uniformBaseFluctuation hd hΛ) (uniformImprovementOfAdditivity_holds hd hΛ)
    (uniformLocalizationEstimates_holds hd hΛ) hs0 hs2
  obtain ⟨C, hC, h417⟩ := lemma_4_17 hd hΛ hs0 hs2 hb2 le_rfl hCF
  refine ⟨C, hC, fun P hP S x r hr p q hp hq v hv => ?_⟩
  have := hP.1
  obtain ⟨J, hJ⟩ := (hG.hasJointHeatVersion hd hΛ P hP).exists_isBoundedJointVersion (by omega)
  exact h417 P hP S J hJ (hF P hP J hJ) x r hr p q hp hq v hv

private theorem measurable_load_l425 (p q : Vec d) :
    Measurable fun m : Vec d × Vec d => -dot p m.2 + dot q m.1 := by
  unfold dot
  fun_prop

private theorem measurable_energy_l425 :
    Measurable fun m : Vec d × Vec d => dot m.1 m.2 := by
  unfold dot
  fun_prop

private theorem measurable_objective_l425 (p q : Vec d) :
    Measurable fun m : Vec d × Vec d => -(1 / 2 : ℝ) * dot m.1 m.2 - dot p m.2 + dot q m.1 := by
  unfold dot
  fun_prop

/-- **Lemma 4.25, (4.137)**, corrected range `α ∈ (0, d/2]`, `s ∈ (0, 2)`:
`|J₁(Φ_{x,r}, p, q) - ½ ∫ Φ_{x,r} (-p·aG_ξ + q·G_ξ)| ≤ O_s(C r^{-α})`, with `ξ = -p + ā⁻¹ q`.
The book states it for `α ∈ (0, d]`; its proof for `α > d/2` rests on the wrong step (4.140), and
the statement is expected to fail there (see `CORRESPONDENCE.md`). -/
theorem lemma_4_25 (hd : 2 ≤ d) (hΛ : 1 < Λ) {α s : ℝ} (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2)
    (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        AEOsBound P (fun a => |J1Heat a x r p q - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
            (-dot p ((a y).mulVec (lemma425Field S p q a y)) + dot q (lemma425Field S p q a y))|)
          s (C * r ^ (-α)) := by
  -- the bound holds for every `α ≤ d/2`; `α > 0` is part of the book's statement only
  have _ := hα0
  obtain ⟨C₁, hC₁, h1⟩ := lemma_4_25_maximizer_distance hd hΛ hs0 hs2
  have hK0 : 0 < Real.sqrt (2 * (Λ ^ 2 + 1)) / 2 :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos
  refine ⟨Real.sqrt (2 * (Λ ^ 2 + 1)) / 2 * C₁, mul_pos hK0 hC₁,
    fun P hP S x r hr p q hp hq => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨v, hv⟩ := exists_maximizer_family_l425 hd hΛ hP S x hr0 p q
  have hY := (h1 P hP S x r hr p q hp hq v hv).const_mul hK0
  have hm : AEMeasurable (fun a => |J1Heat a x r p q - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
      (-dot p ((a y).mulVec (lemma425Field S p q a y)) + dot q (lemma425Field S p q a y))|) P :=
    ((aestronglyMeasurable_J1Heat hΛ0 P x r hr0 p q).aemeasurable.sub
      ((measurable_integral_lemma425Field_l425 S x r p q (fun g h => -dot p h + dot q g)
        (measurable_load_l425 p q)).const_mul _).aemeasurable).abs
  refine (hY.of_le_ae hm ?_).mono_scale ?_
  · filter_upwards [hv, ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S,
      ae_exists_harmonicA1_lemma425Field_l425 hd hΛ hP S p q] with a hva hS hM hw
    obtain ⟨w, hw⟩ := hw
    exact (J1_sub_bounds_l425 hS (hM x r hr0) hp.le hq.le hva hw).2.1
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) hC₁.le) hK0.le

/-- **Lemma 4.25 at `α = d`, variational form**: (4.19) with `w = G_ξ` and (4.128).
For `s ∈ (0, 2)`,
`0 ≤ J₁(Φ_{x,r}, p, q) - j₁(G_ξ) ≤ O_{s/2}(C r^{-d})`, where
`j₁(G_ξ) = ∫ Φ_{x,r} (-½ G_ξ·aG_ξ - p·aG_ξ + q·G_ξ)` (`j1Functional`); the difference is
`½ ∫ Φ δ·aδ`. -/
theorem lemma_4_25_variational (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        (∀ᵐ a ∂P, 0 ≤ J1Heat a x r p q -
          j1Functional a (heatKernel x r) p q (lemma425Field S p q a)) ∧
        AEOsBound P (fun a => J1Heat a x r p q -
            j1Functional a (heatKernel x r) p q (lemma425Field S p q a))
          (s / 2) (C * r ^ (-(d : ℝ))) := by
  obtain ⟨C₁, hC₁, h1⟩ := lemma_4_25_maximizer_distance hd hΛ hs0 hs2
  have hΛ2 : 0 < Λ / 2 := by linarith
  refine ⟨Λ / 2 * C₁ ^ 2, by positivity, fun P hP S x r hr p q hp hq => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨v, hv⟩ := exists_maximizer_family_l425 hd hΛ hP S x hr0 p q
  have hae : ∀ᵐ a ∂P,
      0 ≤ J1Heat a x r p q - j1Functional a (heatKernel x r) p q (lemma425Field S p q a) ∧
      J1Heat a x r p q - j1Functional a (heatKernel x r) p q (lemma425Field S p q a) ≤
        Λ / 2 * Real.sqrt (∫ y, heatKernel x r y *
          euclideanNorm ((v a).grad y - lemma425Field S p q a y) ^ 2) ^ 2 := by
    filter_upwards [hv, ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S,
      ae_exists_harmonicA1_lemma425Field_l425 hd hΛ hP S p q] with a hva hS hM hw
    obtain ⟨w, hw⟩ := hw
    obtain ⟨-, -, h0, hle, -⟩ := J1_sub_bounds_l425 hS (hM x r hr0) hp.le hq.le hva hw
    refine ⟨h0, hle.trans_eq ?_⟩
    rw [Real.sq_sqrt (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x r y) (sq_nonneg _))]
  have hY := ((h1 P hP S x r hr p q hp hq v hv).sq_l425
    (Eventually.of_forall fun a => Real.sqrt_nonneg _)).const_mul hΛ2
  have hm : AEMeasurable (fun a => J1Heat a x r p q -
      j1Functional a (heatKernel x r) p q (lemma425Field S p q a)) P :=
    (aestronglyMeasurable_J1Heat hΛ0 P x r hr0 p q).aemeasurable.sub
      (measurable_integral_lemma425Field_l425 S x r p q
        (fun g h => -(1 / 2 : ℝ) * dot g h - dot p h + dot q g)
        (measurable_objective_l425 p q)).aemeasurable
  refine ⟨hae.mono fun a h => h.1, (hY.of_le_ae hm (hae.mono fun a h => h.2)).mono_scale
    (le_of_eq ?_)⟩
  have e : (r ^ (-((d : ℝ) / 2))) ^ 2 = r ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    ring
  rw [mul_pow, e]
  ring

/-- **Lemma 4.25, (4.138)** (energy reading, as printed), for `α ∈ (0, d/2]` and `s ∈ (0, 1)`:
`|J₁(Φ_{x,r}, p, q) - ½ ∫ Φ_{x,r} G_ξ·aG_ξ| ≤ O_s(C r^{-α})`, with the almost sure integrability
of `Φ_{x,r} G_ξ·aG_ξ` (so the integral is a genuine one). For the range of `s`, see the header.

STATEMENT ERRATUM (E-4.138-s): (4.138) is proved for s ∈ (0, 1). For s ∈ [1, 2) the printed step
(the triangle inequality with (4.128)) bounds the nonnegative quadratic term `½∫Φ_r δ·aδ` only as
`O_{s/2}(Cr^{−d})`, s/2 < 1 (ERRATUM E-4.4-s / E-4.138-s). Not shown false. Slightly larger s is
reachable in d ⩾ 3 through (4.5); not pursued (no consumer).
The range `α ∈ (0, d/2]` is STATEMENT ERRATUM (E-4.25-alpha). -/
theorem lemma_4_25_energy (hd : 2 ≤ d) (hΛ : 1 < Λ) {α s : ℝ} (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y *
          dot (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y))) volume) ∧
        AEOsBound P (fun a => |J1Heat a x r p q - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
            dot (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y))|)
          s (C * r ^ (-α)) := by
  -- the bound holds for every `α ≤ d/2`; `α > 0` is part of the book's statement only
  have _ := hα0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨Ca, hCa, hA⟩ := lemma_4_25 hd hΛ (α := (d : ℝ) / 2) (by linarith) le_rfl hs0
    (by linarith)
  obtain ⟨Cb, hCb, hB⟩ := lemma_4_25_variational hd hΛ (s := 2 * s) (by linarith) (by linarith)
  have hc : 0 < (2 : ℝ) ^ s⁻¹ := Real.rpow_pos_of_pos two_pos _
  refine ⟨2 * ((2 : ℝ) ^ s⁻¹ * (2 * Ca + Cb)), by positivity,
    fun P hP S x r hr p q hp hq => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  -- almost surely the field is `∇w` for `w ∈ A₁`, so the energy density is integrable
  have hint : ∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y *
      dot (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y))) volume := by
    filter_upwards [ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S,
      ae_exists_harmonicA1_lemma425Field_l425 hd hΛ hP S p q] with a hS hM hw
    obtain ⟨w, hw⟩ := hw
    obtain ⟨c, hc⟩ := hS.liouville w
    have hg : ∀ᵐ y ∂(volume : Measure (Vec d)), lemma425Field S p q a y =
        correctedAffineGrad S a c y := by
      filter_upwards [hw, hc] with y h1 h2
      rw [h1, h2]
    exact ((hM x r hr0).integral_grad_dot_eq hg hg).1
  refine ⟨hint, ?_⟩
  obtain ⟨v, hv⟩ := exists_maximizer_family_l425 hd hΛ hP S x hr0 p q
  have hA' := (hA P hP S x r hr p q hp hq).const_mul two_pos
  obtain ⟨hB0, hB'⟩ := hB P hP S x r hr p q hp hq
  rw [show 2 * s / 2 = s by ring] at hB'
  have hmax := (hA'.max_l425 hB').const_mul two_pos
  have hm : AEMeasurable (fun a => |J1Heat a x r p q - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
      dot (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y))|) P :=
    ((aestronglyMeasurable_J1Heat hΛ0 P x r hr0 p q).aemeasurable.sub
      ((measurable_integral_lemma425Field_l425 S x r p q (fun g h => dot g h)
        measurable_energy_l425).const_mul _).aemeasurable).abs
  refine (hmax.of_le_ae hm ?_).mono_scale ?_
  · filter_upwards [hv, hB0, ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S,
      ae_exists_harmonicA1_lemma425Field_l425 hd hΛ hP S p q] with a hva h0 hS hM hw
    obtain ⟨w, hw⟩ := hw
    obtain ⟨-, -, -, -, e⟩ := J1_sub_bounds_l425 hS (hM x r hr0) hp.le hq.le hva hw
    set L := J1Heat a x r p q - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
      (-dot p ((a y).mulVec (lemma425Field S p q a y)) + dot q (lemma425Field S p q a y))
    set V := J1Heat a x r p q - j1Functional a (heatKernel x r) p q (lemma425Field S p q a)
    have e' : J1Heat a x r p q - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
        dot (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y)) = 2 * L - V := e
    rw [e']
    have h1 := le_max_left (2 * |L|) V
    have h2 := le_max_right (2 * |L|) V
    have h3 := le_abs_self L
    have h4 := neg_abs_le L
    rw [abs_le]
    constructor <;> linarith
  · have hr1 : r ^ (-((d : ℝ) / 2)) ≤ r ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    have hr2 : r ^ (-(d : ℝ)) ≤ r ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    have hp1 : 0 ≤ r ^ (-((d : ℝ) / 2)) := Real.rpow_nonneg hr0.le _
    have hp2 : 0 ≤ r ^ (-(d : ℝ)) := Real.rpow_nonneg hr0.le _
    have hmx : max (2 * (Ca * r ^ (-((d : ℝ) / 2)))) (Cb * r ^ (-(d : ℝ))) ≤
        (2 * Ca + Cb) * r ^ (-α) := by
      refine max_le ?_ ?_
      · nlinarith [mul_le_mul_of_nonneg_left hr1 hCa.le, mul_nonneg hCb.le hp2]
      · nlinarith [mul_le_mul_of_nonneg_left hr2 hCb.le, mul_nonneg hCa.le hp1]
    have := mul_le_mul_of_nonneg_left hmx hc.le
    nlinarith

end QSH

end
