import QuantitativeStochasticHomogenization.Ch11.Sec04.TwoScaleCore
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchCutoffs
import QuantitativeStochasticHomogenization.Ch11.Sec04.LagrangianRescale
import QuantitativeStochasticHomogenization.Ch03.Sec04.HatNegativeNormScaling
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyTranslation
import QuantitativeStochasticHomogenization.AppB.PropositionB11

/-!
# The two-scale estimate with the concrete patches and rescaled minimizers

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Theorem 11.10, Steps 4–8 at the scale `ε`.

The deterministic core `QSH.exists_twoScale_core_le` is applied to the oscillating Lagrangian
`(p, x) ↦ L(p, x / ε)`, to the patches `Qₙ = ε (y + □_{k+2})` with `y = 3ᵏ n`, to the rescaled
minimizers `x ↦ ε vₙ(x / ε)` and to the cutoffs of `QSH.exists_patchCutoffs` at scales `r` and
`ρ = 3ᵏ ε`. The five error terms of the core are rewritten in the unit scale.

* `QSH.exists_twoScale_patch_le`: the resulting bound on the `Ĥ⁻¹(U)` norms, with a constant
  depending only on `d` and `Λ`.
-/

open MeasureTheory

open scoped Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The unit-scale patch `{y | y - 3ᵏ n ∈ □_{k+2}}` of the proof of Theorem 11.10. -/
private def patchCube (k : ℕ) (n : Fin d → ℤ) : Set (Vec d) :=
  {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}

private theorem isOpen_patchCube (k : ℕ) (n : Fin d → ℤ) : IsOpen (patchCube k n) :=
  (isOpen_triadicCube (k + 2)).preimage (continuous_id.sub continuous_const)

private theorem convex_patchCube (k : ℕ) (n : Fin d → ℤ) : Convex ℝ (patchCube k n) := by
  have h := (convex_triadicCube (d := d) (k + 2)).translate_preimage_right
    (-latticeShift ((3 ^ k : ℤ) • n))
  convert h using 1
  ext y
  show y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2) ↔
    -latticeShift ((3 ^ k : ℤ) • n) + y ∈ triadicCube d (k + 2)
  rw [sub_eq_neg_add]

private theorem isBounded_patchCube (k : ℕ) (n : Fin d → ℤ) :
    Bornology.IsBounded (patchCube k n) := by
  obtain ⟨R, hR⟩ := (isBounded_triadicCube (d := d) (k + 2)).subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := latticeShift ((3 ^ k : ℤ) • n)) (r := R)).subset
    fun y hy => ?_
  have h := hR hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  simpa [dist_eq_norm] using h

private theorem isOpenBoundedConvexDomain_smul_patchCube (k : ℕ) (n : Fin d → ℤ) {ε : ℝ}
    (hε : 0 < ε) : PDE.IsOpenBoundedConvexDomain (ε • patchCube k n) :=
  isOpenBoundedConvexDomain_of_isBounded ((isOpen_patchCube k n).smul₀ hε.ne')
    ((isBounded_patchCube k n).smul₀ ε) ((convex_patchCube k n).smul ε)

private theorem volume_patchCube (k : ℕ) (n : Fin d → ℤ) :
    volume (patchCube k n) = volume (triadicCube d (k + 2)) :=
  (measurePreserving_sub_right volume (latticeShift ((3 ^ k : ℤ) • n))).measure_preimage
    (isOpen_triadicCube (k + 2)).measurableSet.nullMeasurableSet

private theorem volumeReal_smul_patchCube (k : ℕ) (n : Fin d → ℤ) {ε : ℝ} (hε : 0 < ε) :
    (volume (ε • patchCube k n)).toReal = ε ^ d * (volume (triadicCube d (k + 2))).toReal := by
  rw [Measure.addHaar_smul, volume_patchCube, ENNReal.toReal_mul, Module.finrank_fin_fun,
    abs_of_pos (pow_pos hε d), ENNReal.toReal_ofReal (pow_nonneg hε.le d)]

private theorem rpow_volume_smul_patchCube (hd : 0 < d) (k : ℕ) (n : Fin d → ℤ) {ε : ℝ}
    (hε : 0 < ε) :
    (volume (ε • patchCube k n)).toReal ^ ((-1 : ℝ) / d) = (ε * 3 ^ (k + 2))⁻¹ := by
  rw [volumeReal_smul_patchCube k n hε, ← measureReal_def, volumeReal_triadicCube,
    ← mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show (d : ℝ) * (-1 / d) = -1 by field_simp, Real.rpow_neg_one]

private theorem inv_mul_three_pow_add_two_le {ε C : ℝ} (hε : 0 < ε) (hC : 1 ≤ C) (k : ℕ) :
    (ε * 3 ^ (k + 2))⁻¹ ≤ C / ((3 : ℝ) ^ k * ε) := by
  have hρ : 0 < (3 : ℝ) ^ k * ε := by positivity
  have h : (ε * (3 : ℝ) ^ (k + 2))⁻¹ = (1 / 9) * ((3 : ℝ) ^ k * ε)⁻¹ := by
    rw [pow_add, show ε * ((3 : ℝ) ^ k * 3 ^ 2) = 9 * ((3 : ℝ) ^ k * ε) by ring, mul_inv]
    norm_num
  rw [h, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hρ.le)

private theorem dot_smul_aux (c : ℝ) (p y : Vec d) : dot p (c • y) = c * dot p y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem setIntegral_smul_corrector {ε : ℝ} (hε : 0 < ε) (Q : Set (Vec d)) (p : Vec d)
    (v : Vec d → ℝ) :
    ∫ x in ε • Q, (ε * v (ε⁻¹ • x) - dot p x) ^ 2 =
      ε ^ (d + 2) * ∫ y in Q, (v y - dot p y) ^ 2 := by
  have h := Measure.setIntegral_comp_smul_of_pos volume
    (fun x => (ε * v (ε⁻¹ • x) - dot p x) ^ 2) Q hε
  have hL : ∫ y in Q, (ε * v (ε⁻¹ • ε • y) - dot p (ε • y)) ^ 2 =
      ε ^ 2 * ∫ y in Q, (v y - dot p y) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [inv_smul_smul₀ hε.ne', dot_smul_aux]
    ring
  beta_reduce at h
  rw [hL, Module.finrank_fin_fun, smul_eq_mul] at h
  have hd0 : ε ^ d ≠ 0 := (pow_pos hε d).ne'
  have h' : ∫ x in ε • Q, (ε * v (ε⁻¹ • x) - dot p x) ^ 2 =
      ε ^ d * (ε ^ 2 * ∫ y in Q, (v y - dot p y) ^ 2) := by
    rw [h]
    field_simp
  rw [h', pow_add]
  ring

private theorem mem_smul_patchCube {ε : ℝ} (hε : 0 < ε) (k : ℕ) (n : Fin d → ℤ) {x : Vec d}
    (hx : ∀ i, |x i - (3 : ℝ) ^ k * ε * (n i : ℝ)| ≤ (3 : ℝ) ^ k * ε) :
    x ∈ ε • patchCube k n := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hε.ne']
  show ε⁻¹ • x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)
  rw [mem_triadicCube_iff]
  intro i
  have e : (ε⁻¹ • x - latticeShift ((3 ^ k : ℤ) • n)) i =
      ε⁻¹ * (x i - (3 : ℝ) ^ k * ε * (n i : ℝ)) := by
    simp only [latticeShift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hε)]
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  calc ε⁻¹ * |x i - (3 : ℝ) ^ k * ε * (n i : ℝ)| ≤ ε⁻¹ * ((3 : ℝ) ^ k * ε) :=
        mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.2 hε.le)
    _ = 3 ^ k := by field_simp
    _ < 3 ^ (k + 2) / 2 := by rw [pow_add]; nlinarith

private theorem mem_of_two_mul_le_infDist {U : Set (Vec d)} {x : Vec d} {r : ℝ}
    (hr : 0 < r) (h : 2 * r ≤ Metric.infDist x Uᶜ) : x ∈ U := by
  by_contra hx
  have := Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hx)
  linarith

private theorem patch_combine_aux {C W Cb X Y a1 a4 t2 t3 t5 : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hCb : 1 ≤ Cb) (hX : X ≤ Cb ^ 2 * Y) (h1 : 0 ≤ a1) (h4 : 0 ≤ a4) (h2 : 0 ≤ t2)
    (h3 : 0 ≤ t3) (h5 : 0 ≤ t5) :
    C * W * (X * (a1 + a4) + t2 + t3 + t5) ≤
      C * Cb ^ 2 * W * (Y * (a1 + a4) + t2 + t3 + t5) := by
  have hCb2 : 1 ≤ Cb ^ 2 := one_le_pow₀ hCb
  have e1 : X * (a1 + a4) ≤ Cb ^ 2 * Y * (a1 + a4) :=
    mul_le_mul_of_nonneg_right hX (add_nonneg h1 h4)
  have e2 : t2 + t3 + t5 ≤ Cb ^ 2 * (t2 + t3 + t5) := by
    have := mul_le_mul_of_nonneg_right hCb2 (add_nonneg (add_nonneg h2 h3) h5)
    linarith
  calc C * W * (X * (a1 + a4) + t2 + t3 + t5)
      ≤ C * W * (Cb ^ 2 * (Y * (a1 + a4) + t2 + t3 + t5)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hW)
    _ = _ := by ring

/-- **The two-scale estimate with the concrete patches** (Steps 4–8 of the proof of
Theorem 11.10): for minimizers `vₙ` of `μ(3ᵏ n + □_{k+2}, pₙ)` at unit scale, the cutoffs `θₙ` of
`QSH.exists_patchCutoffs` at scales `r` and `3ᵏ ε`, and the two-scale expansion at scale `ε`, the
`Ĥ⁻¹(U)` norms of `∇uᵋ - ∇u` and of `D_pL(∇uᵋ, ·/ε) - D L̄(∇u)` are bounded by `C |U|^{-1/2}`
times the sum of the five error terms of the core, expressed in the unit scale, where the corrector
and patch flux terms carry the factor `(1 + (3ᵏ ε)⁻¹)²`. -/
theorem exists_twoScale_patch_le [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 1 ≤ K → ∀ (P : Measure (Lagrangian d Λ K)),
      LagrangianLawHypotheses P → ∀ (L : Lagrangian d Λ K) (U : Set (Vec d)), IsOpen U →
      U ⊆ triadicCube d 0 → volume U ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - u x) (fun x => gε x - g x) → H1 U u g →
      HasWeakDivergence U (fun x => L.flux (gε x) (ε⁻¹ • x)) (fun _ => 0) →
      HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
      ∀ (k : ℕ) (r : ℝ), (3 : ℝ) ^ k * ε ≤ r →
      ∀ (p : (Fin d → ℤ) → Vec d) (v : (Fin d → ℤ) → Vec d → ℝ)
        (G : (Fin d → ℤ) → Vec d → Vec d),
      (∀ n, L.IsMinimizer {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
        (p n) (v n) (G n)) →
      ∀ (b : (Fin d → ℤ) → ℝ), (∀ n, 0 ≤ b n) →
      (∀ n, vectorHatNegativeSobolevNorm
        {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
        (fun y => L.flux (G n y) y - effFlux P (p n)) ≤ ENNReal.ofReal (b n)) →
      ∃ (η : Vec d → ℝ) (S : Finset (Fin d → ℤ)) (θ : (Fin d → ℤ) → Vec d → ℝ),
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x, 3 * r < Metric.infDist x Uᶜ → η x = 1) ∧
        (∀ n, ∀ x ∈ tsupport (θ n),
          (∀ i, |x i - (3 : ℝ) ^ k * ε * (n i : ℝ)| ≤ (3 : ℝ) ^ k * ε) ∧
            2 * r ≤ Metric.infDist x Uᶜ) ∧
        (∀ n x, 0 ≤ θ n x) ∧ (∀ x, ∑ n ∈ S, θ n x = η x) ∧
        (∀ n ∈ S, ∃ x, θ n x ≠ 0) ∧ (∀ n, n ∉ S → θ n = 0) ∧
        (∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ 3 ^ d) ∧
        vectorHatNegativeSobolevNorm U (fun x => gε x - g x) +
            vectorHatNegativeSobolevNorm U
              (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) ≤
          ENNReal.ofReal (C * (volume U).toReal ^ ((-1 : ℝ) / 2) *
            ((1 + ((3 : ℝ) ^ k * ε)⁻¹) ^ 2 *
                (Real.sqrt (∑ n ∈ S, ε ^ (d + 2) *
                    ∫ y in {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)},
                      (v n y - dot (p n) y) ^ 2) +
                  Real.sqrt (∑ n ∈ S, ε ^ (d + 2) * (volume (triadicCube d (k + 2))).toReal *
                    b n ^ 2)) +
              Real.sqrt (∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - p n)) +
              Real.sqrt (∫ x in U, ∑ n ∈ S, ∑ m ∈ S,
                θ n x * θ m x * euclideanSq (G m (ε⁻¹ • x) - G n (ε⁻¹ • x))) +
              Real.sqrt (∫ x in U, (1 - ∑ n ∈ S, θ n x) ^ 2 *
                (K + euclideanNorm (effFlux P 0) + euclideanNorm (g x) +
                  ∑ n ∈ S, θ n x * (euclideanNorm (G n (ε⁻¹ • x)) +
                    euclideanNorm (p n))) ^ 2))) := by

  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨C₀, hC₀, hcut⟩ := exists_patchCutoffs d
  obtain ⟨C₁, hC₁, hcore⟩ := exists_twoScale_core_le (d := d) Λ (3 ^ d)
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = max C₀ 1 := ⟨_, rfl⟩
  have hCb1 : 1 ≤ Cb := hCb ▸ le_max_right _ _
  have hC₀b : C₀ ≤ Cb := hCb ▸ le_max_left _ _
  refine ⟨C₁ * Cb ^ 2, by positivity, ?_⟩
  intro K hK P hP L U hUo hUc hU0 ε hε uε u gε g hdiff hu hsolε hsolg k r hkr p v G hv b hb0 hb
  have hρ : 0 < (3 : ℝ) ^ k * ε := by positivity
  have hr : 0 < r := hρ.trans_le hkr
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUc
  obtain ⟨η, hη01, hη1, S₀, θ, hθs, hθc, hθsupp, hθ0, hθsum₀, hnS₀, hθ1, hθ2, hθN₀⟩ :=
    hcut U hUb r ((3 : ℝ) ^ k * ε) hρ hkr
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin d → ℤ), S = S₀.filter fun n => ∃ x, θ n x ≠ 0 :=
    ⟨_, rfl⟩
  have hθsum : ∀ x, ∑ n ∈ S, θ n x = η x := fun x => by
    rw [hS, Finset.sum_filter_of_ne fun n _ hne => ⟨x, hne⟩, hθsum₀ x]
  have hSne : ∀ n ∈ S, ∃ x, θ n x ≠ 0 := fun n hn => by
    rw [hS] at hn
    exact (Finset.mem_filter.1 hn).2
  have hnS : ∀ n, n ∉ S → θ n = 0 := fun n hn => by
    by_cases hn₀ : n ∈ S₀
    · by_contra hne
      exact hn (by rw [hS]; exact Finset.mem_filter.2 ⟨hn₀, Function.ne_iff.1 hne⟩)
    · exact hnS₀ n hn₀
  have hθN : ∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ 3 ^ d := fun x =>
    le_trans (Finset.card_le_card fun n hn => by
      obtain ⟨hnS', hne⟩ := Finset.mem_filter.1 hn
      rw [hS] at hnS'
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hnS').1, hne⟩) (hθN₀ x)
  refine ⟨η, S, θ, hη01, hη1, hθsupp, hθ0, hθsum, hSne, hnS, hθN, ?_⟩
  have hε' : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
  have hQm : ∀ n, MeasurableSet (patchCube (d := d) k n) := fun n =>
    (isOpen_patchCube k n).measurableSet
  have hQt : ∀ n, volume (patchCube (d := d) k n) ≠ ⊤ := fun n => by
    rw [volume_patchCube]
    exact volume_triadicCube_ne_top d (k + 2)
  have hmin : ∀ n, (L.rescale ε⁻¹ hε').IsMinimizer (ε • patchCube k n) (p n)
      (fun x => ε * v n (ε⁻¹ • x)) (fun x => G n (ε⁻¹ • x)) := fun n => by
    have := Lagrangian.IsMinimizer.rescale (inv_pos.2 hε) (hQm n) (hQt n) (hv n)
    simpa only [inv_inv] using this
  have hb' : ∀ n, vectorHatNegativeSobolevNorm (ε • patchCube k n)
      (fun x => (L.rescale ε⁻¹ hε').flux (G n (ε⁻¹ • x)) x - effFlux P (p n)) ≤
        ENNReal.ofReal (ε * b n) := fun n => by
    have h1 := vectorHatNegativeSobolevNorm_comp_inv_smul_le hd (hQm n) (hQt n) hε
      (fun y => L.flux (G n y) y - effFlux P (p n))
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul hε.le]
    exact mul_le_mul' le_rfl (hb n)
  have hB0 : 0 ≤ Cb / ((3 : ℝ) ^ k * ε) := by positivity
  have hθQU : ∀ n ∈ S, tsupport (θ n) ⊆ ε • patchCube k n ∩ U := fun n _ x hx =>
    ⟨mem_smul_patchCube hε k n (hθsupp n x hx).1, mem_of_two_mul_le_infDist hr (hθsupp n x hx).2⟩
  have key := hcore K hK P hP (L.rescale ε⁻¹ hε') U hUo hUc hU0 uε u gε g hdiff hu hsolε hsolg S
    (fun n => ε • patchCube k n) (fun n _ => isOpenBoundedConvexDomain_smul_patchCube k n hε)
    p (fun n x => ε * v n (ε⁻¹ • x)) (fun n x => G n (ε⁻¹ • x)) (fun n _ => hmin n) θ
    (fun n _ => hθs n) (fun n _ => hθc n) hθQU (fun n _ => hθ0 n)
    (fun x => by rw [hθsum x]; exact (hη01 x).2) (Cb / ((3 : ℝ) ^ k * ε)) hB0
    (fun n _ i x => (hθ1 n i x).trans (by gcongr))
    (fun n _ i j x => (hθ2 n i j x).trans (by gcongr))
    (fun n _ => by
      rw [rpow_volume_smul_patchCube hd k n hε]
      exact inv_mul_three_pow_add_two_le hε hCb1 k)
    hθN (fun n => ε * b n) (fun n _ => mul_nonneg hε.le (hb0 n)) (fun n _ => hb' n)
  beta_reduce at key
  have hT1 : ∑ n ∈ S, ∫ x in ε • patchCube k n, (ε * v n (ε⁻¹ • x) - dot (p n) x) ^ 2 =
      ∑ n ∈ S, ε ^ (d + 2) * ∫ y in patchCube k n, (v n y - dot (p n) y) ^ 2 :=
    Finset.sum_congr rfl fun n _ => setIntegral_smul_corrector hε _ _ _
  have hT4 : ∑ n ∈ S, (volume (ε • patchCube k n)).toReal * (ε * b n) ^ 2 =
      ∑ n ∈ S, ε ^ (d + 2) * (volume (triadicCube d (k + 2))).toReal * b n ^ 2 :=
    Finset.sum_congr rfl fun n _ => by
      rw [volumeReal_smul_patchCube k n hε]
      ring
  rw [hT1, hT4] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hρ0 : 0 ≤ ((3 : ℝ) ^ k * ε)⁻¹ := inv_nonneg.2 hρ.le
  have hBle : 1 + Cb / ((3 : ℝ) ^ k * ε) ≤ Cb * (1 + ((3 : ℝ) ^ k * ε)⁻¹) := by
    rw [div_eq_mul_inv]
    nlinarith
  have hsq : (1 + Cb / ((3 : ℝ) ^ k * ε)) ^ 2 ≤ Cb ^ 2 * (1 + ((3 : ℝ) ^ k * ε)⁻¹) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hBle 2
  exact patch_combine_aux hC₁.le (Real.rpow_nonneg ENNReal.toReal_nonneg _) hCb1 hsq
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

end QSH
