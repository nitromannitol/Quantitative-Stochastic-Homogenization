import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329Large
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329Comparison
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch01.Sec05.HarmonicInterior
import QuantitativeStochasticHomogenization.AppB.H2Energy

/-!
# Lemma 3.29 below the chart scale: the reduction `g(0) = 0`, `∇g(0) = 0`

Armstrong–Kuusi–Mourrat, proof of Lemma 3.29 (AKM 7511-7513): "since `u − g(0) − ∇g(0)·x` still
solves the same equation, we may assume that both `g(0) = 0` and `∇g(0) = 0`."

* `UpToFlat d Λ γ U R₀ C`: (3.119) for `R ≤ R₀` and boundary data with `g(0) = 0`, `∇g(0) = 0`.
* `upTo_of_upToFlat`: the reduction. With `ℓ(x) = g(0) + ∇g(0)·x`, the pair `(u − ℓ, g − ℓ)`
  satisfies the hypotheses of (3.119) with the same `A`; the class `L_g` is moved by `∇g(0)`
  (so the infima over `q` are unchanged), `u − g` is unchanged, and `∇(g − ℓ) = ∇g − ∇g(0)` has
  the same Hölder seminorm.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Matrix

noncomputable section

namespace QSH

namespace Lemma329

variable {d : ℕ}

/-- (3.119) for `R ≤ R₀` and boundary data `g` with `g(0) = 0` and `∇g(0) = 0`. -/
def UpToFlat (d : ℕ) (Λ : ℝ) (γ : ℝ≥0) (U : Set (Vec d)) (R₀ C : ℝ) : Prop :=
  ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ R : ℝ, 0 < R → R ≤ R₀ → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g → g 0 = 0 → gradient g 0 = 0 →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 R ∩ U) u G →
      HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x) (fun x => G x - gradient g x) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
        ENNReal.ofReal (⨅ q : Vec d,
            scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
          ENNReal.ofReal (C * θ ^ 2 * ⨅ q : Vec d,
            scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
          ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
              ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g))

/-- The affine function `ℓ(x) = c + p·x` is in `H¹(B_ρ ∩ U)` with gradient `p`. -/
theorem h1_affine (U : Set (Vec d)) (ρ c : ℝ) (p : Vec d) :
    H1 (ball 0 ρ ∩ U) (fun x => c + dot p x) (fun _ => p) := by
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ ∩ U)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (Lemma332.volume_ball_inter_ne_top ρ).lt_top⟩
  refine ⟨(memLp_affine_ball c p ρ).mono_measure (Measure.restrict_mono inter_subset_left le_rfl),
    memLp_const p, ?_⟩
  have h := hasWeakGradient_add (hasWeakGradient_const (d := d) c) (hasWeakGradient_dot p)
  have e : (fun x : Vec d => (0 : Vec d) + p) = fun _ => p := funext fun _ => zero_add p
  rw [e] at h
  exact hasWeakGradient_mono (subset_univ _) h

/-- The Hölder seminorm does not see a constant shift. -/
theorem holderSeminorm_sub_const (β : ℝ) (V : Set (Vec d)) (F : Vec d → Vec d) (p : Vec d) :
    holderSeminorm β V (fun x => F x - p) = holderSeminorm β V F := by
  unfold holderSeminorm
  simp only [sub_sub_sub_cancel_right]

/-- The infimum over the class `L_g` does not see a shift of the slope. -/
theorem iInf_shift (S : Set (Vec d)) (u : Vec d → ℝ) (c : ℝ) (p : Vec d) :
    ⨅ q : Vec d, scalarRms volume S (fun x => u x - (c + dot p x) - (0 + dot q x)) =
      ⨅ q : Vec d, scalarRms volume S (fun x => u x - (c + dot q x)) := by
  have e : ∀ q : Vec d, (fun x => u x - (c + dot p x) - (0 + dot q x)) =
      fun x => u x - (c + dot (p + q) x) := fun q => funext fun x => by
    rw [dot_add_left]; ring
  simp only [e]
  exact (Equiv.addLeft p).iInf_comp
    (g := fun q => scalarRms volume S (fun x => u x - (c + dot q x)))

/-- **The reduction `g(0) = 0`, `∇g(0) = 0`** (AKM 7511-7513): "since `u − g(0) − ∇g(0)·x`
still solves the same equation, we may assume that both `g(0) = 0` and `∇g(0) = 0`." -/
theorem upTo_of_upToFlat {Λ : ℝ} {γ : ℝ≥0} {U : Set (Vec d)} {R₀ C : ℝ}
    (h : UpToFlat d Λ γ U R₀ C) : UpTo d Λ γ U R₀ C := by
  intro A hAs hA R hR hRR₀ g hg u G hu hdiv hbc θ hθ hθ8
  set c := g 0 with hc
  set p := gradient g 0 with hp
  set g' : Vec d → ℝ := fun x => g x - (c + dot p x) with hg'def
  have hdotc : ContDiff ℝ 1 (fun x : Vec d => c + dot p x) := by
    unfold dot; fun_prop
  have hg' : ContDiff ℝ 1 g' := hg.sub hdotc
  have hgrad : ∀ y, gradient g' y = gradient g y - p := fun y =>
    gradient_sub_affine (hg.differentiable one_ne_zero) c p y
  have hg'0 : g' 0 = 0 := by
    simp only [hg'def, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hc, sub_self]
  have hg'd : gradient g' 0 = 0 := by rw [hgrad, hp, sub_self]
  have hu' := hu.sub (h1_affine U R c p)
  have hdiv' : HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x - p)) (fun _ => 0) := by
    have h2 := HasWeakDivergence.sub hdiv (HasWeakDivergence.mono_univ (U := ball 0 R ∩ U)
      (hasWeakDivergence_const_field (A.mulVec p)))
    have e1 : (fun x => A.mulVec (G x) - A.mulVec p) = fun x => A.mulVec (G x - p) :=
      funext fun x => (Matrix.mulVec_sub A (G x) p).symm
    have e2 : (fun _ : Vec d => (0 : ℝ) - 0) = fun _ => 0 := funext fun _ => sub_zero 0
    rw [e1, e2] at h2
    exact h2
  have hbc' : VanishesOnFrontierWithin (ball 0 R) U
      (fun x => (u x - (c + dot p x)) - g' x) (fun x => (G x - p) - gradient g' x) := by
    have e1 : (fun x => (u x - (c + dot p x)) - g' x) = fun x => u x - g x :=
      funext fun x => by simp only [hg'def]; ring
    have e2 : (fun x => (G x - p) - gradient g' x) = fun x => G x - gradient g x :=
      funext fun x => by rw [hgrad]; abel
    rw [e1, e2]
    exact hbc
  have key := h A hAs hA R hR hRR₀ g' hg' hg'0 hg'd _ _ hu' hdiv' hbc' θ hθ hθ8
  have e3 : (fun x => (u x - (c + dot p x)) - g' x) = fun x => u x - g x :=
    funext fun x => by simp only [hg'def]; ring
  have e4 : gradient g' = fun x => gradient g x - p := funext hgrad
  rw [hg'0, iInf_shift, iInf_shift, e3, e4, holderSeminorm_sub_const] at key
  exact key

/-! ## Step 3 in the flat coordinates: (3.128)-(3.132) -/

/-- `|x + y|² ⩽ 2|x|² + 2|y|²`. -/
theorem euclideanSq_add_le_two (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  have h := euclideanSq_sub_le_two_mul_add x (-y)
  have e : euclideanSq (-y) = euclideanSq y := by simp [euclideanSq, dot]
  rwa [sub_neg_eq_add, e] at h

/-- `∫ f ⩽ 2∫ a + 2∫ b` from `f ⩽ 2a + 2b`. -/
theorem setIntegral_le_two_add {O : Set (Vec d)} {f a b : Vec d → ℝ}
    (hf : Integrable f (volume.restrict O)) (ha : Integrable a (volume.restrict O))
    (hb : Integrable b (volume.restrict O)) (h : ∀ x, f x ≤ 2 * a x + 2 * b x) :
    (∫ x in O, f x) ≤ 2 * (∫ x in O, a x) + 2 * (∫ x in O, b x) := by
  have e : ∫ x in O, (2 * a x + 2 * b x) = 2 * (∫ x in O, a x) + 2 * (∫ x in O, b x) := by
    rw [integral_add (ha.const_mul 2) (hb.const_mul 2), integral_const_mul, integral_const_mul]
  exact (integral_mono hf ((ha.const_mul 2).add (hb.const_mul 2)) h).trans_eq e

/-- A field `b` with measurable entries and `|b(x)ξ| ⩽ K|ξ|` on `O` maps `L²(O)` to `L²(O)`. -/
theorem memLp_field_mulVec {O : Set (Vec d)} (hOm : MeasurableSet O) {b : Vec d → Mat d}
    {K : ℝ} (hK : 0 ≤ K) (hbm : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume)
    (hbd : ∀ x ∈ O, ∀ ξ, euclideanNorm (b x *ᵥ ξ) ≤ K * euclideanNorm ξ)
    {Z : Vec d → Vec d} (hZ : MemLp Z 2 (volume.restrict O)) :
    MemLp (fun x => b x *ᵥ Z x) 2 (volume.restrict O) := by
  refine MemLp.of_eval fun i => ?_
  have hm : AEStronglyMeasurable (fun x => (b x *ᵥ Z x) i) (volume.restrict O) := by
    have e : (fun x => (b x *ᵥ Z x) i) = fun x => ∑ j, b x i j * Z x j := funext fun x => rfl
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      ((hbm i j).restrict).mul (MemLp.eval hZ j).aestronglyMeasurable
  refine hZ.of_le_mul (c := K * d) hm ?_
  filter_upwards [ae_restrict_mem hOm] with x hx
  have h1 : |(b x *ᵥ Z x) i| ≤ euclideanNorm (b x *ᵥ Z x) := BoundaryChartNormal.abs_apply_le' _ i
  have h2 : euclideanNorm (Z x) ≤ d * ‖Z x‖ :=
    BoundaryChartNormal.euclideanNorm_le_card_mul_of_abs_le (norm_nonneg _)
      fun j => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (Z x) j
  rw [Real.norm_eq_abs]
  calc |(b x *ᵥ Z x) i| ≤ K * euclideanNorm (Z x) := h1.trans (hbd x hx _)
    _ ≤ K * (d * ‖Z x‖) := mul_le_mul_of_nonneg_left h2 hK
    _ = K * d * ‖Z x‖ := by ring

/-- `∫_O |M∇f|² ⩽ K² ∫_O |∇f|²` when `|M(x)ξ| ⩽ K|ξ|` on `O`. -/
theorem integral_euclideanSq_mulVec_le {O : Set (Vec d)} (hOm : MeasurableSet O)
    {M : Vec d → Mat d} {K : ℝ} (hbd : ∀ x ∈ O, ∀ ξ, euclideanNorm (M x *ᵥ ξ) ≤ K * euclideanNorm ξ)
    {Z : Vec d → Vec d} (hZ : MemLp Z 2 (volume.restrict O))
    (hMZ : MemLp (fun x => M x *ᵥ Z x) 2 (volume.restrict O)) :
    (∫ x in O, euclideanSq (M x *ᵥ Z x)) ≤ K ^ 2 * (∫ x in O, euclideanSq (Z x)) := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrable_euclideanSq_of_memLp hMZ)
    ((integrable_euclideanSq_of_memLp hZ).const_mul _) hOm fun x hx => ?_
  have h := hbd x hx (Z x)
  have h0 := euclideanNorm_nonneg (M x *ᵥ Z x)
  rw [← sq_euclideanNorm, ← sq_euclideanNorm]
  calc euclideanNorm (M x *ᵥ Z x) ^ 2 ≤ (K * euclideanNorm (Z x)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = K ^ 2 * euclideanNorm (Z x) ^ 2 := by ring

/-- **Step 3 of the proof of Lemma 3.29 in the flat coordinates**, (3.128)-(3.132): on a bounded
open `O`, for a symmetric field `b` with `λ|ξ|² ⩽ ξ·bξ ⩽ Λ_b|ξ|²` and `|bξ| ⩽ Λ_b|ξ|` on `O`, a
constant symmetric `ā` with `|ξ|² ⩽ ξ·āξ ⩽ Λ|ξ|²` and `|(b − ā)ξ| ⩽ δ|ξ|` on `O`, a solution
`ũ ∈ H¹(O)` of `−∇·(b∇ũ) = 0` and data `g̃ ∈ H¹(O)`: with `ṽ = ũ − z`, `z` the `b`-solution with
`z − g̃ ∈ H¹₀(O)` (so `ṽ − (ũ − g̃) ∈ H¹₀(O)`, (3.128)), and `w̃` the `ā`-solution with
`w̃ − ṽ ∈ H¹₀(O)` (3.130), `w̃ − ũ + g̃ ∈ H¹₀(O)` and
`∫_O |∇w̃ − ∇ũ|² ⩽ 4δ² ∫_O |∇ũ|² + (4δ² + 2)·2(1 + Λ_b²/λ²) ∫_O |∇g̃|²` (3.132), from (3.129)
and (3.131). -/
theorem flat_comparison {O : Set (Vec d)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {b : Vec d → Mat d} {lam Λb : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λb)
    (hbm : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume)
    (hbs : ∀ x ∈ O, (b x).transpose = b x)
    (hbe : ∀ x ∈ O, ∀ ξ, lam * euclideanSq ξ ≤ dot ξ (b x *ᵥ ξ) ∧
      dot ξ (b x *ᵥ ξ) ≤ Λb * euclideanSq ξ)
    (hbd : ∀ x ∈ O, ∀ ξ, euclideanNorm (b x *ᵥ ξ) ≤ Λb * euclideanNorm ξ)
    {A : Mat d} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hAs : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hbA : ∀ x ∈ O, ∀ ξ, euclideanNorm ((A - b x) *ᵥ ξ) ≤ δ * euclideanNorm ξ)
    {u : Vec d → ℝ} {Gu : Vec d → Vec d} (hu : H1 O u Gu)
    (hdiv : HasWeakDivergence O (fun x => b x *ᵥ Gu x) (fun _ => 0))
    {g : Vec d → ℝ} {Gg : Vec d → Vec d} (hg : H1 O g Gg) :
    ∃ (w : Vec d → ℝ) (Gw : Vec d → Vec d), H1 O w Gw ∧
      HasWeakDivergence O (fun x => A *ᵥ Gw x) (fun _ => 0) ∧
      H01 O (fun x => w x - u x + g x) (fun x => Gw x - Gu x + Gg x) ∧
      (∫ x in O, euclideanSq (Gw x - Gu x)) ≤
        4 * δ ^ 2 * (∫ x in O, euclideanSq (Gu x)) +
          (4 * δ ^ 2 + 2) * (2 * (1 + Λb ^ 2 / lam ^ 2)) * (∫ x in O, euclideanSq (Gg x)) := by
  have hOm : MeasurableSet O := hOo.measurableSet
  have hΛb : 0 ≤ Λb := hlam.le.trans hlamΛ
  -- (3.128): `z` with `z − g̃ ∈ H¹₀(O)`, `−∇·(b∇z) = 0`
  obtain ⟨z, Gz, hz0, hz1, hzdiv⟩ :=
    exists_fieldDirichlet_solution hOo hOb hlam hlamΛ hbm hbs hbe hg
  have hbmv : ∀ {Z : Vec d → Vec d}, MemLp Z 2 (volume.restrict O) →
      MemLp (fun x => b x *ᵥ Z x) 2 (volume.restrict O) := fun hZ =>
    memLp_field_mulVec hOm hΛb hbm hbd hZ
  -- (3.129): `∫ |∇z − ∇g̃|² ⩽ λ⁻² Λ_b² ∫ |∇g̃|²`
  have hE1 : (∫ x in O, euclideanSq (Gz x - Gg x)) ≤
      (lam ^ 2)⁻¹ * (Λb ^ 2 * (∫ x in O, euclideanSq (Gg x))) := by
    have hdiv1 : HasWeakDivergence O (fun x => b x *ᵥ (Gz x - Gg x) + b x *ᵥ Gg x)
        (fun _ => 0) := by
      have e : (fun x => b x *ᵥ (Gz x - Gg x) + b x *ᵥ Gg x) = fun x => b x *ᵥ Gz x :=
        funext fun x => by rw [Matrix.mulVec_sub]; abel
      rw [e]; exact hzdiv
    refine (integral_euclideanSq_le_of_H01 hOm hlam (fun x hx ξ => (hbe x hx ξ).1) hz0
      (hbmv hz0.2.1) (hbmv hg.2.1) hdiv1).trans ?_
    exact mul_le_mul_of_nonneg_left (integral_euclideanSq_mulVec_le hOm hbd hg.2.1 (hbmv hg.2.1))
      (inv_nonneg.2 (sq_nonneg _))
  -- `ṽ = ũ − z`
  have hv : H1 O (fun x => u x - z x) (fun x => Gu x - Gz x) := hu.sub hz1
  have hvdiv : HasWeakDivergence O (fun x => b x *ᵥ (Gu x - Gz x)) (fun _ => 0) := by
    have h := HasWeakDivergence.sub hdiv hzdiv
    have e1 : (fun x => b x *ᵥ Gu x - b x *ᵥ Gz x) = fun x => b x *ᵥ (Gu x - Gz x) :=
      funext fun x => (Matrix.mulVec_sub _ _ _).symm
    have e2 : (fun _ : Vec d => (0 : ℝ) - 0) = fun _ => 0 := funext fun _ => sub_zero 0
    rw [e1, e2] at h; exact h
  -- (3.130): `w̃` with `w̃ − ṽ ∈ H¹₀(O)`, `−∇·(ā∇w̃) = 0`
  have hAe : ∀ x ∈ O, ∀ ξ, 1 * euclideanSq ξ ≤ dot ξ ((fun _ : Vec d => A) x *ᵥ ξ) ∧
      dot ξ ((fun _ : Vec d => A) x *ᵥ ξ) ≤ Λ * euclideanSq ξ := fun _ _ ξ => by
    rw [one_mul]; exact hA ξ
  obtain ⟨w, Gw, hw0, hw1, hwdiv⟩ := exists_fieldDirichlet_solution (b := fun _ => A) hOo hOb
    one_pos hΛ (fun _ _ => aestronglyMeasurable_const) (fun _ _ => hAs) hAe hv
  -- (3.131): `∫ |∇w̃ − ∇ṽ|² ⩽ δ² ∫ |∇ṽ|²`
  have hAbm : ∀ i j, AEStronglyMeasurable (fun x => (A - b x) i j) volume := fun i j =>
    aestronglyMeasurable_const.sub (hbm i j)
  have hE2 : (∫ x in O, euclideanSq (Gw x - (Gu x - Gz x))) ≤
      δ ^ 2 * (∫ x in O, euclideanSq (Gu x - Gz x)) := by
    have hdiv2 : HasWeakDivergence O (fun x => A *ᵥ (Gw x - (Gu x - Gz x)) +
        (A - b x) *ᵥ (Gu x - Gz x)) (fun _ => 0) := by
      have h := HasWeakDivergence.sub hwdiv hvdiv
      have e1 : (fun x => A *ᵥ Gw x - b x *ᵥ (Gu x - Gz x)) = fun x =>
          A *ᵥ (Gw x - (Gu x - Gz x)) + (A - b x) *ᵥ (Gu x - Gz x) :=
        funext fun x => by simp only [Matrix.mulVec_sub, Matrix.sub_mulVec]; abel
      have e2 : (fun _ : Vec d => (0 : ℝ) - 0) = fun _ => 0 := funext fun _ => sub_zero 0
      rw [e1, e2] at h; exact h
    have hAZ := memLp_field_mulVec (b := fun _ => A) hOm (by linarith : (0 : ℝ) ≤ Λ)
      (fun _ _ => aestronglyMeasurable_const)
      (fun _ _ ξ => euclideanNorm_mulVec_le_of_abs_dot_le hAs (by linarith) (fun η => by
        rw [abs_of_nonneg ((euclideanSq_nonneg η).trans (hA η).1)]; exact (hA η).2) ξ) hw0.2.1
    have hF := memLp_field_mulVec hOm hδ hAbm hbA hv.2.1
    exact (integral_euclideanSq_le_of_H01 (b := fun _ => A) hOm one_pos
      (fun x hx ξ => (hAe x hx ξ).1) hw0 hAZ hF hdiv2).trans (by
        rw [one_pow, inv_one, one_mul]
        exact integral_euclideanSq_mulVec_le hOm hbA hv.2.1 hF)
  refine ⟨w, Gw, hw1, hwdiv, ?_, ?_⟩
  · exact (hw0.sub hz0).congr (fun x => by ring) (fun x => by abel)
  -- (3.132)
  have iGg := integrable_euclideanSq_of_memLp hg.2.1
  have iGu := integrable_euclideanSq_of_memLp hu.2.1
  have iGz := integrable_euclideanSq_of_memLp hz1.2.1
  have iGzg := integrable_euclideanSq_of_memLp hz0.2.1
  have iGv := integrable_euclideanSq_of_memLp hv.2.1
  have iGwv := integrable_euclideanSq_of_memLp hw0.2.1
  have iGwu := integrable_euclideanSq_of_memLp (hw1.2.1.sub hu.2.1)
  have hZ : (∫ x in O, euclideanSq (Gz x)) ≤
      2 * (∫ x in O, euclideanSq (Gz x - Gg x)) + 2 * (∫ x in O, euclideanSq (Gg x)) :=
    setIntegral_le_two_add iGz iGzg iGg fun x => by
      have h := euclideanSq_add_le_two (Gz x - Gg x) (Gg x)
      rwa [sub_add_cancel] at h
  have hV : (∫ x in O, euclideanSq (Gu x - Gz x)) ≤
      2 * (∫ x in O, euclideanSq (Gu x)) + 2 * (∫ x in O, euclideanSq (Gz x)) :=
    setIntegral_le_two_add iGv iGu iGz fun x => euclideanSq_sub_le_two_mul_add _ _
  have hW : (∫ x in O, euclideanSq (Gw x - Gu x)) ≤
      2 * (∫ x in O, euclideanSq (Gw x - (Gu x - Gz x))) + 2 * (∫ x in O, euclideanSq (Gz x)) :=
    setIntegral_le_two_add iGwu iGwv iGz fun x => by
      have h := euclideanSq_sub_le_two_mul_add (Gw x - (Gu x - Gz x)) (Gz x)
      have e : Gw x - (Gu x - Gz x) - Gz x = Gw x - Gu x := by abel
      rwa [e] at h
  have hE1' : (∫ x in O, euclideanSq (Gz x - Gg x)) ≤
      Λb ^ 2 / lam ^ 2 * (∫ x in O, euclideanSq (Gg x)) := by
    rw [div_eq_inv_mul, mul_assoc]; exact hE1
  have hZ' : (∫ x in O, euclideanSq (Gz x)) ≤
      2 * (1 + Λb ^ 2 / lam ^ 2) * (∫ x in O, euclideanSq (Gg x)) :=
    calc (∫ x in O, euclideanSq (Gz x))
        ≤ 2 * (∫ x in O, euclideanSq (Gz x - Gg x)) + 2 * (∫ x in O, euclideanSq (Gg x)) := hZ
      _ ≤ 2 * (Λb ^ 2 / lam ^ 2 * (∫ x in O, euclideanSq (Gg x))) +
          2 * (∫ x in O, euclideanSq (Gg x)) := by linarith [hE1']
      _ = 2 * (1 + Λb ^ 2 / lam ^ 2) * (∫ x in O, euclideanSq (Gg x)) := by ring
  have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have h4 : 0 ≤ 4 * δ ^ 2 + 2 := by positivity
  calc (∫ x in O, euclideanSq (Gw x - Gu x))
      ≤ 2 * (∫ x in O, euclideanSq (Gw x - (Gu x - Gz x))) +
        2 * (∫ x in O, euclideanSq (Gz x)) := hW
    _ ≤ 2 * (δ ^ 2 * (2 * (∫ x in O, euclideanSq (Gu x)) + 2 * (∫ x in O, euclideanSq (Gz x)))) +
        2 * (∫ x in O, euclideanSq (Gz x)) := by
      linarith [hE2.trans (mul_le_mul_of_nonneg_left hV hδ2)]
    _ = 4 * δ ^ 2 * (∫ x in O, euclideanSq (Gu x)) +
        (4 * δ ^ 2 + 2) * (∫ x in O, euclideanSq (Gz x)) := by ring
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left hZ' h4]

/-! ## The chart: half balls between the images of balls -/

section Chart

variable {U : Set (Vec d)} {α : ℝ≥0} {H ρ ε : ℝ} {Q : Mat d} {i : Fin d}
  {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}

theorem euclideanNorm_smul_single (t : ℝ) (i : Fin d) :
    euclideanNorm (t • (Pi.single i 1 : Vec d)) = |t| := by
  have h : euclideanSq (t • (Pi.single i 1 : Vec d)) = t ^ 2 := by
    simp [euclideanSq, dot, Pi.single_apply, sq]
  rw [euclideanNorm, h, Real.sqrt_sq_eq_abs]

theorem transpose_mem_orthogonalGroup (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ

/-- The chart function vanishes at the boundary point `0`. -/
theorem _root_.QSH.IsC1HolderChartBall.apply_zero (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) : ψ 0 = 0 := by
  have := h.apply_eq hUo h0
  rwa [Matrix.mulVec_zero, Pi.zero_apply,
    show coordsExcept i (0 : Vec d) = 0 from rfl] at this

/-- **(3.124) for the inverse map**: for a chart ball centered at `0 ∈ ∂U` with `∇ψ(0) = 0`,
`r ≤ ρ` and `y ∈ B_r`, `|Ψ(y) − Qᵀy| = |ψ(y')| ≤ H r^{1+α}`. -/
theorem _root_.QSH.IsC1HolderChartBall.euclideanNorm_chartUnflatten_sub_le
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {r : ℝ} (hr : r ≤ ρ) {y : Vec d}
    (hy : y ∈ ball 0 r) :
    euclideanNorm (chartUnflatten Q i ψ y - Qᵀ *ᵥ y) ≤ H * r ^ (1 + (α : ℝ)) := by
  have hQ := h.2.1
  have hψ0 := h.apply_zero hUo h0
  have hy0 : euclideanNorm y < r := by
    have : euclideanNorm (y - 0) < r := hy
    rwa [sub_zero] at this
  have hQty : Qᵀ *ᵥ y ∈ ball (0 : Vec d) ρ := by
    show euclideanNorm (Qᵀ *ᵥ y - 0) < ρ
    rw [sub_zero, BoundaryChartNormal.euclideanNorm_mulVec (transpose_mem_orthogonalGroup hQ)]
    linarith
  have hz : coordsExcept i y ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε := by
    have := h.2.2.1 hQty
    simp only at this
    rwa [mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ, Matrix.mulVec_zero,
      show coordsExcept i (0 : Vec d) = 0 from rfl] at this
  have hnz : ‖coordsExcept i y‖ ≤ r :=
    (BoundaryChartNormal.norm_coordsExcept_le i y).trans hy0.le
  have hdiff : chartUnflatten Q i ψ y - Qᵀ *ᵥ y =
      Qᵀ *ᵥ (ψ (coordsExcept i y) • (Pi.single i 1 : Vec d)) := by
    simp only [chartUnflatten, chartShear, Matrix.mulVec_add]
    abel
  have hdo := h.differentiableOn
  have hHo := h.2.2.2.2.1
  rw [Matrix.mulVec_zero, show coordsExcept i (0 : Vec d) = 0 from rfl] at hdo hHo
  have hT := abs_sub_le_of_holder_fderiv (α := (α : ℝ)) α.2 hH0 hz hdo hHo hD
  rw [hψ0, sub_zero, sub_zero] at hT
  rw [hdiff, BoundaryChartNormal.euclideanNorm_mulVec (transpose_mem_orthogonalGroup hQ),
    euclideanNorm_smul_single]
  refine hT.trans (mul_le_mul_of_nonneg_left ?_ hH0)
  exact Real.rpow_le_rpow (norm_nonneg _) hnz (by positivity)

/-- `H r^{1+α} ≤ r` when `H r^α ≤ 1`. -/
theorem mul_rpow_one_add_le {H r : ℝ} {α : ℝ} (hr : 0 < r) (hHr : H * r ^ α ≤ 1) :
    H * r ^ (1 + α) ≤ r := by
  rw [Real.rpow_add hr, Real.rpow_one]
  nlinarith

/-- **`Ψ(E_s) ⊆ B_{2s} ∩ U`** for `2s ≤ ρ` and `H s^α ≤ 1`. -/
theorem _root_.QSH.IsC1HolderChartBall.chartUnflatten_mem_of_halfBall
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {s : ℝ} (hs : 0 < s)
    (hsρ : 2 * s ≤ ρ) (hHs : H * s ^ (α : ℝ) ≤ 1) {y : Vec d}
    (hy : y ∈ ball 0 s ∩ {y | 0 < y i}) :
    chartUnflatten Q i ψ y ∈ ball (0 : Vec d) (2 * s) ∩ U := by
  have hb := h.euclideanNorm_chartUnflatten_sub_le hH0 hUo h0 hD (by linarith) hy.1
  have hy0 : euclideanNorm y < s := by
    have : euclideanNorm (y - 0) < s := hy.1
    rwa [sub_zero] at this
  have hQy := BoundaryChartNormal.euclideanNorm_mulVec (transpose_mem_orthogonalGroup h.2.1) y
  have hle := mul_rpow_one_add_le hs hHs
  have h2 : euclideanNorm (chartUnflatten Q i ψ y) < 2 * s := by
    have htri := euclideanNorm_add_le (chartUnflatten Q i ψ y - Qᵀ *ᵥ y) (Qᵀ *ᵥ y)
    rw [sub_add_cancel] at htri
    linarith
  have hmem : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) (2 * s) := by
    show euclideanNorm (chartUnflatten Q i ψ y - 0) < 2 * s
    rwa [sub_zero]
  refine ⟨hmem, (h.chartUnflatten_mem_iff ?_).2 hy.2⟩
  show euclideanNorm (chartUnflatten Q i ψ y - 0) < ρ
  rw [sub_zero]; linarith

/-- **`Φ(B_s ∩ U) ⊆ E_{2s}`** for `s ≤ ρ` and `H s^α ≤ 1`. -/
theorem _root_.QSH.IsC1HolderChartBall.chartFlatten_mem_halfBall
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {s : ℝ} (hs : 0 < s)
    (hsρ : s ≤ ρ) (hHs : H * s ^ (α : ℝ) ≤ 1) {x : Vec d} (hx : x ∈ ball 0 s ∩ U) :
    chartFlatten Q i ψ x ∈ ball (0 : Vec d) (2 * s) ∩ {y | 0 < y i} := by
  have hb := h.euclideanNorm_chartFlatten_sub_le hH0 hUo h0 hD hsρ hx.1
  have hx0 : euclideanNorm x < s := by
    have : euclideanNorm (x - 0) < s := hx.1
    rwa [sub_zero] at this
  have hQx := BoundaryChartNormal.euclideanNorm_mulVec h.2.1 x
  have hle := mul_rpow_one_add_le hs hHs
  have h2 : euclideanNorm (chartFlatten Q i ψ x) < 2 * s := by
    have htri := euclideanNorm_add_le (chartFlatten Q i ψ x - Q *ᵥ x) (Q *ᵥ x)
    rw [sub_add_cancel] at htri
    linarith
  refine ⟨?_, ?_⟩
  · show euclideanNorm (chartFlatten Q i ψ x - 0) < 2 * s
    rwa [sub_zero]
  · have hΨ : chartUnflatten Q i ψ (chartFlatten Q i ψ x) = x :=
      chartUnflatten_chartFlatten h.2.1 i ψ x
    have hxρ : chartUnflatten Q i ψ (chartFlatten Q i ψ x) ∈ ball (0 : Vec d) ρ := by
      rw [hΨ]
      show euclideanNorm (x - 0) < ρ
      rw [sub_zero]; linarith
    have := (h.chartUnflatten_mem_iff hxρ).1 (by rw [hΨ]; exact hx.2)
    exact this

end Chart

end Lemma329

end QSH
