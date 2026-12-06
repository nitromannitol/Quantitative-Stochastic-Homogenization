import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallPoincareFromPDE
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexMeyers
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationTranslation
import QuantitativeStochasticHomogenization.Ch11.Sec04.BallTranslation
import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceEquation

/-!
# Gradient regularity of `ā`-harmonic functions, (4.51)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Step 2 of the proof of Lemma 4.15: for a constant symmetric matrix `ā` with
`I ≤ ā ≤ Λ I`, an `ā`-harmonic function `h` in `B_t(x)` with weak gradient `G` satisfies, for every
`η ∈ ℝ^d` and `θ ∈ (0, 1]`,

  `inf_{ξ ∈ ℝ^d} ‖G - ξ‖_{L̲²(B_{θt}(x))} ≤ C θ ‖G - η‖_{L̲²(B_t(x))}`,         (4.51)

with `C` depending only on `d` and `Λ` (`gradient_regularity_homogenized`).

The function `h` is given as an element `H1 (B_t(x)) h G` of `H¹` with `-∇·(ā G) = 0` weakly in
`B_t(x)`, the form produced by the Dirichlet problem `exists_ballDirichlet_field` with the constant
field `ā` together with `H01.h1` and `H1.add`.

For `θ` comparable to one, `ξ = η` and the volume factor suffice. For small `θ`, the `C^{1,1}`
estimate (`exists_affine_scalarRms_ball_le`) applied to `h - η·y - (h - η·y)_{B_t}` gives an affine
function `ℓ` with `‖h - η·y - ℓ‖_{L̲²(B_{2θt})} ≤ C θ² ‖h - η·y - (h - η·y)_{B_t}‖_{L̲²(B_t)}`; the
Caccioppoli inequality (`caccioppoli_ball`) on `B_{θt} ⊆ B_{2θt}` and the Poincaré inequality on
`B_t` (`ballPoincareEstimate_from_pde`) conclude with `ξ = η + ∇ℓ`.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

namespace Lemma415Regularity

private theorem integrable_euclideanSq_sub {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) (ξ : Vec d) :
    Integrable (fun y => euclideanSq (G y - ξ)) (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU
  have hG' : MemLp (fun y => G y - ξ) 2 (volume.restrict U) := hG.sub (memLp_const ξ)
  have h : ∀ y, euclideanSq (G y - ξ) = ∑ i, ((G y - ξ) i) ^ 2 := fun y => by
    simp [euclideanSq, dot, sq]
  simp_rw [h]
  exact integrable_finsetSum _ fun i _ => (MemLp.eval hG' i).integrable_sq

private theorem le_sq_mul_of_sqrt_le {X Y c : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : Real.sqrt X ≤ c * Real.sqrt Y) : X ≤ c ^ 2 * Y := by
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg X) h 2
  rwa [Real.sq_sqrt hX, mul_pow, Real.sq_sqrt hY] at h2

private theorem volume_real_ball_zero_pos {t : ℝ} (ht : 0 < t) :
    0 < volume.real (ball (0 : Vec d) t) :=
  ENNReal.toReal_pos (volume_ball_ne_zero' 0 ht) (volume_ball_ne_top' 0 t)

private theorem one_le_pow_mul_pow {L θ : ℝ} (hL1 : 1 ≤ L) (hθ : 0 < θ) (hLθ : 1 ≤ L * θ) :
    1 ≤ (L ^ (d + 1) * θ) ^ 2 * θ ^ d := by
  calc (1 : ℝ) ≤ (L * θ) ^ (d + 2) := one_le_pow₀ hLθ
    _ = L ^ (d + 2) * θ ^ (d + 2) := mul_pow L θ (d + 2)
    _ ≤ L ^ (2 * d + 2) * θ ^ (d + 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
    _ = (L ^ (d + 1) * θ) ^ 2 * θ ^ d := by ring

/-- The normalized form of an estimate between the integrals of `|F|²` on `B_{θt}` and `B_t`. -/
private theorem vectorRms_le_of_integral_le {t θ K : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hK : 0 ≤ K)
    {F F' : Vec d → Vec d}
    (h : ∫ y in ball (0 : Vec d) (θ * t), euclideanSq (F y) ≤
      (K * θ) ^ 2 * θ ^ d * ∫ y in ball (0 : Vec d) t, euclideanSq (F' y)) :
    vectorRms volume (ball (0 : Vec d) (θ * t)) F ≤
      K * θ * vectorRms volume (ball (0 : Vec d) t) F' := by
  have hVt := volume_real_ball_zero_pos (d := d) ht
  unfold vectorRms
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, volume_real_ball_mul hθ,
    ← Real.sqrt_sq (mul_nonneg hK hθ.le), ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  set Vt := volume.real (ball (0 : Vec d) t)
  have hθd : 0 < θ ^ d := pow_pos hθ d
  have e : (K * θ) ^ 2 * (Vt⁻¹ * ∫ y in ball (0 : Vec d) t, euclideanSq (F' y)) =
      (θ ^ d)⁻¹ * (Vt⁻¹ * ((K * θ) ^ 2 * θ ^ d *
        ∫ y in ball (0 : Vec d) t, euclideanSq (F' y))) := by
    field_simp
  rw [e, mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hVt.le))
    (inv_nonneg.2 hθd.le)

open BaseExponent in
/-- `h - (c + p·y)` keeps the equation, with weak gradient `G - p`. -/
private theorem sub_affine_data {A : Mat d} {t : ℝ} {h : Vec d → ℝ} {G : Vec d → Vec d}
    (hH : H1 (ball (0 : Vec d) t) h G)
    (hdiv : HasWeakDivergence (ball (0 : Vec d) t) (fun y => A.mulVec (G y)) (fun _ => 0))
    (c : ℝ) (p : Vec d) :
    H1 (ball (0 : Vec d) t) (fun y => h y - (c + dot p y)) (fun y => G y - p) ∧
      HasWeakDivergence (ball (0 : Vec d) t) (fun y => A.mulVec (G y - p)) (fun _ => 0) := by
  refine ⟨⟨hH.1.sub (memLp_affine_ball c p t), hH.2.1.sub (memLp_const p), ?_⟩, ?_⟩
  · have h1 : HasWeakGradient (ball 0 t) (fun x => -c + dot (-p) x) (fun _ => 0 + -p) :=
      hasWeakGradient_mono (subset_univ _)
        (hasWeakGradient_add (hasWeakGradient_const (-c)) (hasWeakGradient_dot (-p)))
    have h2 := hasWeakGradient_add hH.2.2 h1
    convert h2 using 1
    · funext x
      simp only [dot_eq_dotProduct, neg_dotProduct]
      ring
    · funext x
      simp only [zero_add, sub_eq_add_neg]
  · have h3 := hasWeakDivergence_add hdiv
      ((hasWeakDivergence_const_field (-(A.mulVec p))).mono' (subset_univ (ball (0 : Vec d) t)))
    convert h3 using 1
    · funext x
      rw [Matrix.mulVec_sub, sub_eq_add_neg]
    · funext x
      simp

/-- (4.51) at the centre `0`. -/
private theorem regularity_zero (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ (h : Vec d → ℝ) (G : Vec d → Vec d), H1 (ball (0 : Vec d) t) h G →
      HasWeakDivergence (ball (0 : Vec d) t) (fun y => A.mulVec (G y)) (fun _ => 0) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ η : Vec d, ∃ ξ : Vec d,
        vectorRms volume (ball (0 : Vec d) (θ * t)) (fun y => G y - ξ) ≤
          C * θ * vectorRms volume (ball (0 : Vec d) t) (fun y => G y - η) := by
  obtain ⟨C₁, hC₁, hexp⟩ := exists_affine_scalarRms_ball_le hd hΛ
  obtain ⟨CP, hCP, hP⟩ := ballPoincareEstimate_from_pde d hd
  have hΛ0 : 0 < Λ := by linarith
  have hsΛ1 : 1 ≤ Real.sqrt Λ := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hΛ
  set L : ℝ := 4 * Real.sqrt Λ with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef]; linarith
  set Cs : ℝ := 256 * Real.sqrt (Λ * 2 ^ d) * C₁ * CP with hCsdef
  set Cb : ℝ := L ^ (d + 1) with hCbdef
  have hCs : 0 ≤ Cs := by rw [hCsdef]; positivity
  have hCb : 0 < Cb := by rw [hCbdef]; exact pow_pos (by linarith) _
  refine ⟨max Cs Cb, lt_max_of_lt_right hCb, ?_⟩
  intro A hsym hA t ht h G hH hdiv θ hθ hθ1 η
  have hmono : ∀ (K : ℝ) (ξ : Vec d), K ≤ max Cs Cb →
      vectorRms volume (ball (0 : Vec d) (θ * t)) (fun y => G y - ξ) ≤
        K * θ * vectorRms volume (ball (0 : Vec d) t) (fun y => G y - η) →
      vectorRms volume (ball (0 : Vec d) (θ * t)) (fun y => G y - ξ) ≤
        max Cs Cb * θ * vectorRms volume (ball (0 : Vec d) t) (fun y => G y - η) :=
    fun K ξ hK hle => hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK hθ.le) (Real.sqrt_nonneg _))
  have hI₄ : 0 ≤ ∫ y in ball (0 : Vec d) t, euclideanSq (G y - η) :=
    integral_nonneg fun y => euclideanSq_nonneg _
  by_cases hθL : 1 ≤ L * θ
  · -- `θ` comparable to one: `ξ = η`.
    refine ⟨η, hmono Cb η (le_max_right _ _) (vectorRms_le_of_integral_le ht hθ hCb.le ?_)⟩
    have hsub : ball (0 : Vec d) (θ * t) ⊆ ball 0 t :=
      ball_zero_subset_ball_zero (mul_le_of_le_one_left ht.le hθ1)
    have h1 : ∫ y in ball (0 : Vec d) (θ * t), euclideanSq (G y - η) ≤
        ∫ y in ball (0 : Vec d) t, euclideanSq (G y - η) :=
      setIntegral_mono_set (integrable_euclideanSq_sub (volume_ball_ne_top' 0 t) hH.2.1 η)
        (Eventually.of_forall fun y => euclideanSq_nonneg _) hsub.eventuallyLE
    have h2 : 1 ≤ (Cb * θ) ^ 2 * θ ^ d := one_le_pow_mul_pow hL1 hθ hθL
    exact h1.trans (le_mul_of_one_le_left hI₄ h2)
  · -- small `θ`: the `C^{1,1}` estimate, Caccioppoli and Poincaré.
    push Not at hθL
    have hθ4 : 4 * θ < 1 := by nlinarith
    have h2θ : 0 < 2 * θ := by positivity
    have hs : 0 < 2 * θ * t := by positivity
    have hθs : θ * t < 2 * θ * t := by nlinarith
    have hst : 2 * θ * t ≤ t := by nlinarith
    have hsΛ : 2 * θ * t < t / Real.sqrt Λ := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    -- `u = h - η·y` and its mean `m` on `B_t`.
    obtain ⟨hu, -⟩ := sub_affine_data hH hdiv 0 η
    have hPo := hP 0 t ht _ _ hu.1 hu.2.1 hu.2.2
    set m : ℝ := ⨍ z in ball (0 : Vec d) t, (h z - (0 + dot η z)) with hm
    obtain ⟨hv, hvdiv⟩ := sub_affine_data hH hdiv m η
    have hvL2 : IsL2HarmonicOn A (ball 0 t) (fun y => h y - (m + dot η y)) :=
      ⟨hv.1, fun y => G y - η, fun i => MemLp.eval hv.2.1 i, hv.2.2, hvdiv⟩
    obtain ⟨c, q, hdec, -⟩ := hexp A hsym hA t ht _ hvL2
    obtain ⟨hw, hwdiv⟩ := sub_affine_data hv hvdiv c q
    refine ⟨η + q, hmono Cs (η + q) (le_max_left _ _)
      (vectorRms_le_of_integral_le ht hθ hCs ?_)⟩
    set I₁ := ∫ y in ball (0 : Vec d) (θ * t), euclideanSq (G y - (η + q)) with hI₁
    set I₂ := ∫ y in ball (0 : Vec d) (2 * θ * t),
      ((h y - (m + dot η y)) - (c + dot q y)) ^ 2 with hI₂
    set I₃ := ∫ y in ball (0 : Vec d) t, (h y - (m + dot η y)) ^ 2 with hI₃
    set I₄ := ∫ y in ball (0 : Vec d) t, euclideanSq (G y - η) with hI₄def
    have hI₂0 : 0 ≤ I₂ := integral_nonneg fun y => sq_nonneg _
    have hI₃0 : 0 ≤ I₃ := integral_nonneg fun y => sq_nonneg _
    -- Caccioppoli on `B_{θt} ⊆ B_{2θt}`.
    have hsub : ball (0 : Vec d) (2 * θ * t) ⊆ ball 0 t := ball_zero_subset_ball_zero hst
    have hle : volume.restrict (ball (0 : Vec d) (2 * θ * t)) ≤ volume.restrict (ball 0 t) :=
      Measure.restrict_mono hsub le_rfl
    have hcac := caccioppoli_ball hΛ
      (constantCoefficientField A hsym (fun ξ => (hA ξ).1) (fun ξ => (hA ξ).2))
      (z := 0) (mul_pos hθ ht) hθs (hw.1.mono_measure hle)
      (fun i => (MemLp.eval hw.2.1 i).mono_measure hle) (hasWeakGradient_mono hsub hw.2.2)
      (hwdiv.mono' hsub) 0
    have hcac' : I₁ ≤ 4 * Λ * (32 / (θ * t)) ^ 2 * I₂ := by
      have e1 : 2 * θ * t - θ * t = θ * t := by ring
      have e2 : ∀ y : Vec d, G y - (η + q) = G y - η - q := fun y => by
        rw [sub_add_eq_sub_sub]
      simp only [e1, sub_zero] at hcac
      simp only [hI₁, hI₂, e2]
      exact hcac
    -- the `C^{1,1}` estimate at the radius `2θt`.
    have hdec' := hdec (2 * θ * t) hs hsΛ
    have hratio : 2 * θ * t / t = 2 * θ := by field_simp
    rw [hratio] at hdec'
    unfold scalarRms at hdec'
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, volume_real_ball_mul h2θ] at hdec'
    have hVt := volume_real_ball_zero_pos (d := d) ht
    have hexp' := le_sq_mul_of_sqrt_le
      (mul_nonneg (inv_nonneg.2 (mul_nonneg (pow_nonneg h2θ.le d) hVt.le)) hI₂0)
      (mul_nonneg (inv_nonneg.2 hVt.le) hI₃0) hdec'
    have hI₂le : I₂ ≤ (C₁ * (2 * θ) ^ 2) ^ 2 * (2 * θ) ^ d * I₃ := by
      have h2d : 0 < (2 * θ) ^ d := pow_pos h2θ d
      have e : I₂ = (2 * θ) ^ d * volume.real (ball (0 : Vec d) t) *
          (((2 * θ) ^ d * volume.real (ball (0 : Vec d) t))⁻¹ * I₂) := by
        field_simp
      rw [e]
      calc (2 * θ) ^ d * volume.real (ball (0 : Vec d) t) *
            (((2 * θ) ^ d * volume.real (ball (0 : Vec d) t))⁻¹ * I₂)
          ≤ (2 * θ) ^ d * volume.real (ball (0 : Vec d) t) *
            ((C₁ * (2 * θ) ^ 2) ^ 2 * ((volume.real (ball (0 : Vec d) t))⁻¹ * I₃)) :=
            mul_le_mul_of_nonneg_left hexp' (by positivity)
        _ = (C₁ * (2 * θ) ^ 2) ^ 2 * (2 * θ) ^ d * I₃ := by
            field_simp
    -- the Poincaré inequality on `B_t`.
    have hI₃le : I₃ ≤ (CP * t) ^ 2 * I₄ := by
      have e : ∀ y, |h y - (0 + dot η y) - m| ^ 2 = (h y - (m + dot η y)) ^ 2 := fun y => by
        rw [sq_abs]
        ring
      simp only [e] at hPo
      exact le_sq_mul_of_sqrt_le hI₃0 hI₄ hPo
    have hsq : Real.sqrt (Λ * 2 ^ d) ^ 2 = Λ * 2 ^ d := Real.sq_sqrt (by positivity)
    have hK : 0 ≤ 4 * Λ * (32 / (θ * t)) ^ 2 := by positivity
    calc I₁ ≤ 4 * Λ * (32 / (θ * t)) ^ 2 * I₂ := hcac'
      _ ≤ 4 * Λ * (32 / (θ * t)) ^ 2 * ((C₁ * (2 * θ) ^ 2) ^ 2 * (2 * θ) ^ d * I₃) :=
          mul_le_mul_of_nonneg_left hI₂le hK
      _ ≤ 4 * Λ * (32 / (θ * t)) ^ 2 * ((C₁ * (2 * θ) ^ 2) ^ 2 * (2 * θ) ^ d *
            ((CP * t) ^ 2 * I₄)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI₃le (by positivity)) hK
      _ = (Cs * θ) ^ 2 * θ ^ d * I₄ := by
          rw [hCsdef]
          simp only [mul_pow, hsq]
          field_simp
          ring

end Lemma415Regularity

open Lemma415Regularity in
/-- **(4.51), the gradient regularity of `ā`-harmonic functions** (Step 2 of the proof of
Lemma 4.15): for a symmetric `ā` with `I ≤ ā ≤ Λ I` and `h ∈ H¹(B_t(x))` with weak gradient `G`
solving `-∇·(ā G) = 0` in `B_t(x)`, for every `θ ∈ (0, 1]` and `η ∈ ℝ^d` there is `ξ ∈ ℝ^d` with
`‖G - ξ‖_{L̲²(B_{θt}(x))} ≤ C θ ‖G - η‖_{L̲²(B_t(x))}`, where `C` depends only on `d` and `Λ`. -/
theorem gradient_regularity_homogenized (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (x : Vec d) (t : ℝ), 0 < t → ∀ (h : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball x t) h G →
      HasWeakDivergence (ball x t) (fun y => A.mulVec (G y)) (fun _ => 0) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ η : Vec d, ∃ ξ : Vec d,
        vectorRms volume (ball x (θ * t)) (fun y => G y - ξ) ≤
          C * θ * vectorRms volume (ball x t) (fun y => G y - η) := by
  obtain ⟨C, hC, hreg⟩ := regularity_zero hd hΛ
  refine ⟨C, hC, ?_⟩
  intro A hsym hA x t ht h G hH hdiv θ hθ hθ1 η
  have hsub : ∀ y ∈ ball (0 : Vec d) t, y + x ∈ ball x t := fun y hy => by
    have : euclideanNorm (y - 0) < t := hy
    show euclideanNorm (y + x - x) < t
    rwa [add_sub_cancel_right, ← sub_zero y]
  have hgrad := hasWeakGradient_comp_add_of_subset (isOpen_ball_vitali x t)
    (isOpen_ball_vitali 0 t) hsub hH.2.2
  have hdiv0 := hasWeakDivergence_comp_add_of_subset (isOpen_ball_vitali x t)
    (isOpen_ball_vitali 0 t) hsub hdiv
  have hH0 : H1 (ball (0 : Vec d) t) (fun y => h (x + y)) (fun y => G (x + y)) := by
    refine ⟨MemLp.ball_add (c := x) (z := x) (z' := 0) (by simp) hH.1,
      MemLp.ball_add (c := x) (z := x) (z' := 0) (by simp) hH.2.1, ?_⟩
    simpa only [add_comm _ x] using hgrad
  have hdiv0' : HasWeakDivergence (ball (0 : Vec d) t) (fun y => A.mulVec (G (x + y)))
      (fun _ => 0) := by
    simpa only [add_comm _ x] using hdiv0
  obtain ⟨ξ, hξ⟩ := hreg A hsym hA t ht _ _ hH0 hdiv0' θ hθ hθ1 η
  refine ⟨ξ, ?_⟩
  rw [← vectorRms_shift (c := x) (z' := 0) (by simp) (fun y => G y - ξ),
    ← vectorRms_shift (c := x) (z' := 0) (by simp) (fun y => G y - η)]
  exact hξ

end QSH
