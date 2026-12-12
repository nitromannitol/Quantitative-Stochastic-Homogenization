import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelEnergy

/-!
# The Duhamel identity b20: integrability up to the terminal time (piece D5, part 2, of c80p)

Filled gap: the proof of the Duhamel identity for the two-scale class, named input b20
(`duhamelTwoScale_statement`), behind (9.74) (AKM.txt 23340–23353) and (9.84) (AKM.txt
23676–23693). The book says only "by an integration by parts" and (AKM.txt 23701–23704) that the
interval near `t′ = t + s` is "tricky".

Step R5 of the plan (tasks/c80.report.md, 'c80p plan'): the time integrand
`h(t′) = ∫ (∂ₜW P + a∇W · ∇_zP)(t′, z) dz`, `P = P(T − t′, x, ·)`, is integrable on `[t₀, T]`.
Filled gap: near-terminal integrability by the energy identity for `ζ u_k²` (check
c80p-nearterm (lc-chk2 SOUND with correction, RULING lc-coord2)), in place of De Giorgi +
Caccioppoli (coord-check-b20); no De Giorgi or Morrey decay is used. With `ζ = χ_R`,
`R = |x| + 2`, `τ = T − t′ ∈ (0, s]`:
* the `φ_k`-weighted terms `B′_k φ_k P`, `φ_k a∇B_k · ∇P` and `a∇A · ∇P` go by the ζ-split of
  the ruling's correction: bounded weights on `B_1(x)` (the potentials are continuous), the
  Gaussian-weighted `L²` bounds of the class away from `x` (`integral_abs_mul_gradY_le`,
  `integral_abs_mul_green_le`), giving `C (1 + τ^{-1/2})`;
* `B_k a∇φ_k · ∇P` (ruling (iii)): the corrector equation, tested against `χ_R B_k P(τ)` with
  `R → ∞` (`integral_corrector_test_eq_zero`: `corrector_cutoff_test` and
  `tendsto_flux_cutoff_general`), gives `∫ a(e_k + ∇φ_k) · (B_k ∇P + P ∇B_k) = 0`, so the term
  becomes `−∫ B_k a e_k · ∇P − ∫ P a(e_k + ∇φ_k) · ∇B_k`; the first goes by the ζ-split, and
  the second is split by ζ: `ζ P a(e_k + ∇φ_k) · ∇B_k ≤ C (ζ P + ζ P a∇u_k · ∇u_k)` by Young
  (`∇B_k` bounded on `supp ζ`), `(1 − ζ) P a(e_k + ∇φ_k) · ∇B_k` lives off `B_1(x)`.
* `E_k(τ) = ∫ ζ P(τ) a∇u_k · ∇u_k ∈ L¹(0, s]` (`integrableOn_energy`, ruling (iv)).
So `|h(t′)| ≤ c₀ + c₁ τ^{-1/2} + c₂ Σ_k E_k(τ)`, integrable on `[t₀, T]`; the measurability of
`h` comes from piece D3 on `[t₀, T − δ]`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Duhamel

open CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-- Gaussian-weighted `L²` around `x` from Gaussian-weighted `L²` of a majorant around `0`. -/
theorem integrable_gauss_sub_mul_sq {f w : Vec d → ℝ} (hfm : AEStronglyMeasurable f volume)
    {K : ℝ} (hfw : ∀ z, |f z| ≤ K * w z)
    (hw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) * w z ^ 2))
    {c : ℝ} (hc : 0 < c) (x : Vec d) :
    Integrable (fun z => Real.exp (-c * euclideanSq (x - z)) * f z ^ 2) := by
  refine ((gauss_of_abs_le hfm hfw hw (γ := c / 2) (by positivity)).const_mul
    (Real.exp (c * euclideanSq x))).mono' (((Real.continuous_exp.comp (continuous_const.mul
      (continuous_euclideanSq.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable).mul
      (hfm.pow 2)) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), ← mul_assoc,
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  have h1 := euclideanSq_sub_le_two_mul z x 0
  rw [sub_zero, sub_zero, euclideanSq_sub_comm z x] at h1
  nlinarith

/-- `∑_k` commutes with `dot v`. -/
theorem dot_finsetSum_right (v : Vec d) (w : Fin d → Vec d) :
    dot v (∑ k, w k) = ∑ k, dot v (w k) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The space integrands are integrable** for `t′ ∈ [t₀, T)`. -/
theorem integrable_duhamel_space (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d} (hφ : ClassPotentials φ Dφ)
    {t₀ T : ℝ} {A A' : ℝ → Vec d → ℝ} {B B' : Fin d → ℝ → Vec d → ℝ}
    (hW : IsTwoScaleCoefficients t₀ T A A' B B') (x : Vec d) {t' : ℝ} (ht' : t' ∈ Ico t₀ T) :
    Integrable (fun z => twoScaleClassTime A' B' φ t' z * G (T - t') x z) ∧
      Integrable (fun z => dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ t' z))
        (D (T - t') x z)) := by
  have hτ : 0 < T - t' := sub_pos.2 ht'.2
  have hr : t' ∈ Icc t₀ T := ⟨ht'.1, ht'.2.le⟩
  obtain ⟨CG, α, -, hα, hGa'⟩ := exists_hasGaussianBound_cr hE1 hΛ
  obtain ⟨M₀, -, N₀, hb⟩ := hW.exists_classBound φ Dφ
  have hsl := hW.aestronglyMeasurable_slice hφ hr
  have hww := fun γ (hγ : 0 < γ) => hφ.gauss_weight N₀ hγ
  refine ⟨(integrable_green_mul_of_gauss (hGa' a G DxG D hG) hα hτ x
    (continuous_green_slice_cr hG hτ x) hsl.2.1 fun γ hγ =>
      gauss_of_abs_le hsl.2.1 (fun z => (hb t' hr z).2.1) hww hγ).congr
    (Eventually.of_forall fun z => mul_comm _ _), ?_⟩
  obtain ⟨γ, hγ, MD, hMD⟩ := exists_lintegral_gaussWeight_gradY_le_Icc hE1 hΛ a hG hm hY x hτ
    le_rfl
  exact (flux_bound (by linarith) a hsl.2.2 (hm.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))).aestronglyMeasurable one_pos (le_max_right MD 0)
    (gauss_vec_of_norm_le hsl.2.2 (fun z => (hb t' hr z).2.2) hww hγ)
    ((hMD _ ⟨le_rfl, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))).1

/-- **The corrector equation tested against `f p`** (ruling (iii)): for continuous `f`, `p`
with weak gradients in `L²_loc` and `(f ∇p + p ∇f)`, `f p` integrable against `|e + g|`,
`∫ a(e + g) · (f ∇p + p ∇f) = 0`: the tests against `χ_R f p` (`corrector_cutoff_test`) vanish
and converge as `R → ∞` (`tendsto_flux_cutoff_general`). -/
theorem integral_corrector_test_eq_zero (hΛ0 : 0 ≤ Λ) (a : CoefficientField d Λ) (e : Vec d)
    {g : Vec d → Vec d}
    (hdiv : HasWeakDivergence univ (fun z => (a z).mulVec (e + g z)) (fun _ => 0))
    (hgloc : ∀ r : ℝ, 0 < r → MemLp g 2 (volume.restrict (ball 0 r)))
    (hgm : AEStronglyMeasurable g volume)
    {f p : Vec d → ℝ} {Df Dp : Vec d → Vec d} (hf : Continuous f) (hp : Continuous p)
    (hfw : HasWeakGradient univ f Df) (hpw : HasWeakGradient univ p Dp)
    (hDf : ∀ r : ℝ, 0 < r → MemLp Df 2 (volume.restrict (ball 0 r)))
    (hDp : ∀ r : ℝ, 0 < r → MemLp Dp 2 (volume.restrict (ball 0 r)))
    (hVm : AEStronglyMeasurable (fun z => f z • Dp z + p z • Df z) volume)
    (hV : Integrable (fun z => |euclideanNorm (f z • Dp z + p z • Df z)| *
      euclideanNorm (e + g z)))
    (hfp : Integrable (fun z => |f z * p z| * euclideanNorm (e + g z))) :
    ∫ z, dot ((a z).mulVec (e + g z)) (f z • Dp z + p z • Df z) = 0 := by
  have h := (tendsto_flux_cutoff_general hΛ0 a (ψ := fun z => f z * p z)
    (Dt := fun z => e + g z) (hf.mul hp).aestronglyMeasurable hVm
    (aestronglyMeasurable_const.add hgm) hV hfp le_rfl le_rfl).1
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => ?_)
  exact (corrector_cutoff_test a e hdiv hgloc hf hp hfw hpw hDf hDp _ _).symm

/-- **The pointwise bound of the integrand minus the corrector tests** (ruling (iii) and the
ζ-split (a), (b)): at a point `z`, with `χ = χ_R(z) ∈ [0, 1]`, `G = P(τ, x, z) ≥ 0`,
`g_k = e_k + ∇φ_k`, the integrand `∂ₜW G + a∇W · ∇P` minus `∑_k a g_k · (B_k ∇P + G ∇B_k)` is
`∂ₜW G + a∇A · ∇P + ∑_k (φ_k a∇B_k · ∇P − B_k a e_k · ∇P − G a g_k · ∇B_k)`, bounded by
`Λ(P + ∑_k(|φ_k|P + P))|∇P| + (P(1 + ∑_k|φ_k|) + ∑_k(ΛK/2 + (1 − χ)ΛP|g_k|))G
+ (ΛK/2) ∑_k χ G a g_k · g_k`, where `P` bounds the coefficients and `K` bounds `∇B_k` where
`χ ≠ 0`. -/
theorem abs_integrand_sub_tests_le (a : CoefficientField d Λ) (hΛ0 : 0 ≤ Λ) (z Dz dA : Vec d)
    {Gz χz A'z Pz K : ℝ} (hG0 : 0 ≤ Gz) (hχ0 : 0 ≤ χz) (hχ1 : χz ≤ 1) (hK : 0 ≤ K)
    (Bz B'z φz : Fin d → ℝ) (dB Dφz : Fin d → Vec d) (hA' : |A'z| ≤ Pz)
    (hdA : euclideanNorm dA ≤ Pz) (hB : ∀ k, |Bz k| ≤ Pz) (hB' : ∀ k, |B'z k| ≤ Pz)
    (hdB : ∀ k, euclideanNorm (dB k) ≤ Pz) (hdBK : ∀ k, χz * euclideanNorm (dB k) ≤ χz * K) :
    |(A'z + ∑ k, B'z k * φz k) * Gz +
        dot ((a z).mulVec (dA + ∑ k, (φz k • dB k + Bz k • Dφz k))) Dz -
        ∑ k, dot ((a z).mulVec (unitVector k + Dφz k)) (Bz k • Dz + Gz • dB k)| ≤
      Λ * (Pz + ∑ k, (|φz k| * Pz + Pz)) * euclideanNorm Dz +
        (Pz * (1 + ∑ k, |φz k|) + ∑ k, (Λ * K / 2 + (1 - χz) * Λ * Pz *
          euclideanNorm (unitVector k + Dφz k))) * Gz +
        Λ * K / 2 * ∑ k, χz * Gz * dot ((a z).mulVec (unitVector k + Dφz k))
          (unitVector k + Dφz k) := by
  have hadd : ∀ p q r : Vec d, dot p (q + r) = dot p q + dot p r := fun p q r => by
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsm : ∀ (c : ℝ) (p q : Vec d), dot p (c • q) = c * dot p q := fun c p q => by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsym : ∀ v w : Vec d, dot ((a z).mulVec v) w = dot ((a z).mulVec w) v := fun v w => by
    rw [dot_comm' _ w, dot_mulVec_comm_of_coefficientField a z w v, dot_comm']
  have hPz : 0 ≤ Pz := (abs_nonneg _).trans hA'
  set g : Fin d → Vec d := fun k => unitVector k + Dφz k with hg
  have he1 : ∀ k, euclideanNorm (unitVector k : Vec d) = 1 := fun k => by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  set S : Fin d → ℝ := fun k => φz k * dot ((a z).mulVec Dz) (dB k) -
    Bz k * dot ((a z).mulVec Dz) (unitVector k) - Gz * dot ((a z).mulVec (g k)) (dB k) with hS
  have hid : (A'z + ∑ k, B'z k * φz k) * Gz +
      dot ((a z).mulVec (dA + ∑ k, (φz k • dB k + Bz k • Dφz k))) Dz -
      ∑ k, dot ((a z).mulVec (g k)) (Bz k • Dz + Gz • dB k) =
      (A'z + ∑ k, B'z k * φz k) * Gz + dot ((a z).mulVec Dz) dA + ∑ k, S k := by
    rw [hsym, hadd, dot_finsetSum_right, add_sub_assoc, add_sub_assoc, ← Finset.sum_sub_distrib,
      ← add_assoc]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hS, hg, hadd, hsm, hsym (unitVector k + Dφz k) Dz]
    ring
  have hSb : ∀ k, |S k| ≤ Λ * (|φz k| * Pz + Pz) * euclideanNorm Dz +
      (Λ * K / 2 + (1 - χz) * Λ * Pz * euclideanNorm (g k)) * Gz +
      Λ * K / 2 * (χz * Gz * dot ((a z).mulVec (g k)) (g k)) := fun k => by
    have hD := zero_le_euclideanNorm Dz
    have hgn := zero_le_euclideanNorm (g k)
    have h1 := abs_dot_coeff_le hΛ0 a z Dz (dB k)
    have h3 := abs_dot_coeff_le hΛ0 a z Dz (unitVector k)
    have h4 := abs_dot_coeff_le hΛ0 a z (g k) (dB k)
    rw [he1] at h3
    have hell : euclideanSq (g k) ≤ dot ((a z).mulVec (g k)) (g k) := by
      rw [dot_comm']; exact (a.elliptic z (g k)).1
    have hq : euclideanNorm (g k) ≤ (1 + euclideanSq (g k)) / 2 := by
      rw [← sq_euclideanNorm]; nlinarith [sq_nonneg (euclideanNorm (g k) - 1)]
    have t1 : |φz k * dot ((a z).mulVec Dz) (dB k)| ≤ Λ * (|φz k| * Pz) * euclideanNorm Dz := by
      rw [abs_mul]
      calc |φz k| * |dot ((a z).mulVec Dz) (dB k)| ≤ |φz k| * (Λ * (euclideanNorm Dz * Pz)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hdB k) hD) hΛ0)) (abs_nonneg _)
        _ = _ := by ring
    have t3 : |Bz k * dot ((a z).mulVec Dz) (unitVector k)| ≤ Λ * Pz * euclideanNorm Dz := by
      rw [abs_mul]
      calc |Bz k| * |dot ((a z).mulVec Dz) (unitVector k)| ≤ Pz * (Λ * (euclideanNorm Dz * 1)) :=
            mul_le_mul (hB k) h3 (abs_nonneg _) hPz
        _ = _ := by ring
    have t4 : |Gz * dot ((a z).mulVec (g k)) (dB k)| ≤ Λ * K / 2 * Gz +
        (1 - χz) * Λ * Pz * euclideanNorm (g k) * Gz +
        Λ * K / 2 * (χz * Gz * dot ((a z).mulVec (g k)) (g k)) := by
      rw [abs_mul, abs_of_nonneg hG0]
      have hb : Gz * |dot ((a z).mulVec (g k)) (dB k)| ≤ Λ * Gz * euclideanNorm (g k) *
          (χz * euclideanNorm (dB k)) + Λ * Gz * euclideanNorm (g k) *
          ((1 - χz) * euclideanNorm (dB k)) := by
        nlinarith [mul_le_mul_of_nonneg_left h4 hG0]
      have hc1 : Λ * Gz * euclideanNorm (g k) * (χz * euclideanNorm (dB k)) ≤
          Λ * K / 2 * Gz + Λ * K / 2 * (χz * Gz * dot ((a z).mulVec (g k)) (g k)) := by
        have h5 := mul_le_mul_of_nonneg_left (hdBK k) (mul_nonneg (mul_nonneg hΛ0 hG0) hgn)
        have hχG : 0 ≤ χz * Gz := mul_nonneg hχ0 hG0
        have hc : χz * Gz * euclideanNorm (g k) ≤
            (Gz + χz * Gz * dot ((a z).mulVec (g k)) (g k)) / 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hq hχG, mul_le_mul_of_nonneg_left hell hχG,
            mul_le_mul_of_nonneg_right hχ1 hG0]
        nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hΛ0 hK)]
      have hc2 : Λ * Gz * euclideanNorm (g k) * ((1 - χz) * euclideanNorm (dB k)) ≤
          (1 - χz) * Λ * Pz * euclideanNorm (g k) * Gz := by
        have := mul_le_mul_of_nonneg_left (hdB k) (mul_nonneg (mul_nonneg (mul_nonneg hΛ0 hG0)
          hgn) (by linarith : 0 ≤ 1 - χz))
        nlinarith
      linarith
    have := abs_sub (φz k * dot ((a z).mulVec Dz) (dB k) -
      Bz k * dot ((a z).mulVec Dz) (unitVector k)) (Gz * dot ((a z).mulVec (g k)) (dB k))
    have := abs_sub (φz k * dot ((a z).mulVec Dz) (dB k))
      (Bz k * dot ((a z).mulVec Dz) (unitVector k))
    simp only [hS]
    nlinarith
  have hT0 : |(A'z + ∑ k, B'z k * φz k) * Gz| ≤ Pz * (1 + ∑ k, |φz k|) * Gz := by
    rw [abs_mul, abs_of_nonneg hG0]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hG0
    rw [mul_add, mul_one, Finset.mul_sum]
    refine add_le_add hA' ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB' k) (abs_nonneg _)
  have hT1 : |dot ((a z).mulVec Dz) dA| ≤ Λ * Pz * euclideanNorm Dz := by
    refine (abs_dot_coeff_le hΛ0 a z Dz dA).trans ?_
    calc Λ * (euclideanNorm Dz * euclideanNorm dA) ≤ Λ * (euclideanNorm Dz * Pz) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdA (zero_le_euclideanNorm _)) hΛ0
      _ = _ := by ring
  rw [hid]
  have hsum := (Finset.abs_sum_le_sum_abs S Finset.univ).trans (Finset.sum_le_sum fun k _ => hSb k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have := abs_add_le ((A'z + ∑ k, B'z k * φz k) * Gz + dot ((a z).mulVec Dz) dA) (∑ k, S k)
  have := abs_add_le ((A'z + ∑ k, B'z k * φz k) * Gz) (dot ((a z).mulVec Dz) dA)
  nlinarith

/-- **The time integrand is integrable on `[t₀, T]`** (step R5): `|h(t′)| ≤ c₀ + c₁ τ^{-1/2}
+ c₂ ∑_k E_k(τ)`, `τ = T − t′`, by `abs_integrand_sub_tests_le` (the corrector tests have
integral `0`, `corrector_cutoff_test`), the split bounds and `integrableOn_energy`. -/
theorem intervalIntegrable_duhamel_integrand (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d} (hφ : ClassPotentials φ Dφ)
    (hφc : ∀ k, Continuous (φ k))
    (hdiv : ∀ k, HasWeakDivergence univ (fun z => (a z).mulVec (unitVector k + Dφ k z))
      (fun _ => 0))
    {t₀ T : ℝ} {A A' : ℝ → Vec d → ℝ} {B B' : Fin d → ℝ → Vec d → ℝ}
    (hW : IsTwoScaleCoefficients t₀ T A A' B B') (x : Vec d) (h0T : t₀ < T) :
    IntervalIntegrable (fun t' => ∫ z, (twoScaleClassTime A' B' φ t' z * G (T - t') x z +
      dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ t' z)) (D (T - t') x z))) volume t₀ T := by
  have hΛ0 : 0 ≤ Λ := by linarith
  set s := T - t₀ with hsdef
  have hs : 0 < s := sub_pos.2 h0T
  obtain ⟨β, hβ, C, hC, hD1⟩ := exists_lintegral_gaussWeight_gradY_le hE1 hΛ
  obtain ⟨CG, α, hCG, hα, hGa'⟩ := exists_hasGaussianBound_cr hE1 hΛ
  have hGa := hGa' a G DxG D hG
  obtain ⟨L₁, hL₁0, hL₁⟩ := exists_rpow_mul_exp_le d (c := α / 8) (by positivity) s
  obtain ⟨L₂, hL₂0, hL₂'⟩ := exists_rpow_mul_exp_le (d + 1) (c := β / 2) (by positivity) s
  have hL₂ : ∀ τ : ℝ, 0 < τ → τ ≤ s →
      τ ^ (-((d : ℝ) / 2 + 1 / 2)) * Real.exp (-(β / 2) / τ) ≤ L₂ := fun τ h1 h2 => by
    have h := hL₂' τ h1 h2
    rwa [show ((d + 1 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 / 2 by push_cast; ring] at h
  obtain ⟨M, N, hgr⟩ := hW.growth
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hR : 0 < euclideanNorm x + 2 := by linarith [zero_le_euclideanNorm x]
  have hRx : euclideanNorm x + 1 < euclideanNorm x + 2 := by linarith
  set R := euclideanNorm x + 2 with hRdef
  have hR3 : 0 < 3 * R := by positivity
  set χ := Lemma914.cutoff (d := d) R hR with hχdef
  have hχc : Continuous χ := (cutoff_smooth R hR).continuous
  set U := ball (0 : Vec d) (3 * R) with hU
  set P : Vec d → ℝ := fun z => M' * (1 + euclideanNorm z) ^ N with hPdef
  set K : ℝ := M' * (1 + 3 * R) ^ N with hKdef
  have hPc : Continuous P :=
    continuous_const.mul ((continuous_const.add euclideanNorm_continuous).pow N)
  have hK0 : 0 ≤ K := mul_nonneg hM'0 (pow_nonneg (by linarith) _)
  have hgr' : ∀ t' ∈ Icc t₀ T, ∀ z, |A' t' z| ≤ P z ∧ euclideanNorm (gradient (A t') z) ≤ P z ∧
      ∀ k, |B k t' z| ≤ P z ∧ euclideanNorm (gradient (B k t') z) ≤ P z ∧ |B' k t' z| ≤ P z := by
    intro t' ht' z
    obtain ⟨hA, hB⟩ := hgr t' ht' z
    have hMM : M * (1 + euclideanNorm z) ^ N ≤ P z := mul_le_mul_of_nonneg_right
      (le_max_left _ _) (pow_nonneg (by linarith [zero_le_euclideanNorm z]) _)
    have := abs_nonneg (A t' z); have := abs_nonneg (A' t' z)
    have := zero_le_euclideanNorm (gradient (A t') z)
    refine ⟨by linarith, by linarith, fun k => ?_⟩
    have := hB k; have := abs_nonneg (B k t' z); have := abs_nonneg (B' k t' z)
    have := zero_le_euclideanNorm (gradient (B k t') z)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hPr : ∀ r : ℝ, ∀ z ∈ ball (0 : Vec d) r, P z ≤ M' * (1 + r) ^ N := fun r z hz => by
    have h : euclideanNorm (z - 0) < r := hz
    rw [sub_zero] at h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [zero_le_euclideanNorm z])
      (by linarith) N) hM'0
  have hgloc : ∀ k, ∀ r : ℝ, 0 < r → MemLp (Dφ k) 2 (volume.restrict (ball 0 r)) :=
    fun k r _ => memLp_ball_vec_of_gauss (hφ.measD k) (hφ.gaussD k) r
  have hL2g : ∀ k, MemLp (fun z => unitVector k + Dφ k z) 2 (volume.restrict U) := fun k =>
    (memLp_const (unitVector k : Vec d)).add (hgloc k _ hR3)
  -- the energies
  set E : Fin d → ℝ → ℝ := fun k τ => ∫ z, χ z * G τ x z *
    dot ((a z).mulVec (unitVector k + Dφ k z)) (unitVector k + Dφ k z) with hE
  have hEi : ∀ k, IntegrableOn (E k) (Ioc 0 s) := fun k =>
    integrableOn_energy hE1 hΛ a hG hm hY (unitVector k) (u := fun z => dot (unitVector k) z +
      φ k z) ((continuous_dot_cr.comp (continuous_const.prodMk continuous_id)).add (hφc k))
      (hasWeakGradient_add (hasWeakGradient_dot _) (hφ.weak k)) (hφ.measD k) (hgloc k) (hdiv k)
      x hs hR hRx
  -- the majorants and their bounds
  set fD : Vec d → ℝ := fun z => Λ * (P z + ∑ k, (|φ k z| * P z + P z)) with hfD
  set fG : Vec d → ℝ := fun z => P z * (1 + ∑ k, |φ k z|) + ∑ k, (Λ * K / 2 + (1 - χ z) * Λ *
    P z * euclideanNorm (unitVector k + Dφ k z)) with hfG
  have hfDc : Continuous fD := continuous_const.mul (hPc.add (continuous_finsetSum _ fun k _ =>
    ((continuous_abs.comp (hφc k)).mul hPc).add hPc))
  have hng : ∀ k, AEStronglyMeasurable (fun z => euclideanNorm (unitVector k + Dφ k z)) volume :=
    fun k => euclideanNorm_continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hφ.measD k))
  have hfGm : AEStronglyMeasurable fG volume :=
    (hPc.mul (continuous_const.add (continuous_finsetSum _ fun k _ =>
      continuous_abs.comp (hφc k)))).aestronglyMeasurable.add
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ => aestronglyMeasurable_const.add
        ((((continuous_const.sub hχc).mul continuous_const).mul hPc).aestronglyMeasurable.mul
          (hng k)))
  -- bounds of the majorants: near `x`, and by the class weight
  set cw := classWeight N φ Dφ with hcw
  have hww := fun γ (hγ : 0 < γ) => hφ.gauss_weight N hγ
  have htsm : ∀ z, (∑ k, |φ k z|) ≤ twoScaleMajorant φ Dφ z - 1 ∧
      ∀ k, 1 + euclideanNorm (Dφ k z) ≤ twoScaleMajorant φ Dφ z := fun z => by
    have e : twoScaleMajorant φ Dφ z - 1 = ∑ k, (|φ k z| + euclideanNorm (Dφ k z)) := by
      simp [twoScaleMajorant]
    refine ⟨e ▸ Finset.sum_le_sum fun k _ => le_add_of_nonneg_right (zero_le_euclideanNorm _),
      fun k => ?_⟩
    have := Finset.single_le_sum (f := fun k => |φ k z| + euclideanNorm (Dφ k z))
      (fun k _ => add_nonneg (abs_nonneg _) (zero_le_euclideanNorm _)) (Finset.mem_univ k)
    linarith [abs_nonneg (φ k z)]
  have hcw1 : ∀ z, P z * twoScaleMajorant φ Dφ z = M' * cw z := fun z => by
    simp only [hcw, classWeight, hPdef]; ring
  have hone : ∀ z, 1 ≤ cw z := fun z => one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [zero_le_euclideanNorm z])) (one_le_twoScaleMajorant φ Dφ z)
  have hP0 : ∀ z, 0 ≤ P z := fun z =>
    mul_nonneg hM'0 (pow_nonneg (by linarith [zero_le_euclideanNorm z]) _)
  have hgn : ∀ k z, euclideanNorm (unitVector k + Dφ k z) ≤ 1 + euclideanNorm (Dφ k z) :=
    fun k z => (euclideanNorm_add_le_add _ _).trans_eq (by
      simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply])
  have hfDw : ∀ z, |fD z| ≤ (Λ * (1 + d) * M') * cw z := fun z => by
    have h1 := (htsm z).1
    have hs : ∑ k, (|φ k z| * P z + P z) = P z * (∑ k, |φ k z| + d) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 := one_le_twoScaleMajorant φ Dφ z
    rw [abs_of_nonneg (mul_nonneg hΛ0 (add_nonneg (hP0 z) (Finset.sum_nonneg fun k _ =>
      add_nonneg (mul_nonneg (abs_nonneg _) (hP0 z)) (hP0 z))))]
    rw [hs, show Λ * (1 + d) * M' * cw z = Λ * ((1 + d) * (P z * twoScaleMajorant φ Dφ z)) by
      rw [hcw1]; ring]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine mul_le_mul_of_nonneg_left ?_ hΛ0
    nlinarith [hP0 z, mul_le_mul_of_nonneg_left h1 (hP0 z), mul_le_mul_of_nonneg_left h2 (hP0 z),
      mul_nonneg hd (hP0 z), mul_le_mul_of_nonneg_left h2 (mul_nonneg hd (hP0 z))]
  set KG : ℝ := M' + d * (Λ * K / 2) + d * (Λ * M') with hKG
  have hfGw : ∀ z, |fG z| ≤ KG * cw z := fun z => by
    have hχ := cutoff_le_one_cr R hR z
    have hχ0 := cutoff_nonneg_cr R hR z
    have hk : ∀ k, Λ * K / 2 + (1 - χ z) * Λ * P z * euclideanNorm (unitVector k + Dφ k z) ≤
        (Λ * K / 2 + Λ * M') * cw z := fun k => by
      have := mul_le_mul_of_nonneg_left ((hgn k z).trans ((htsm z).2 k))
        (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - χ z) hΛ0) (hP0 z))
      have h3 : (1 - χ z) * Λ * P z * twoScaleMajorant φ Dφ z ≤ Λ * M' * cw z := by
        rw [mul_assoc, hcw1]; nlinarith [mul_nonneg hΛ0 (mul_nonneg hM'0 (zero_le_one.trans
          (hone z)))]
      nlinarith [mul_le_mul_of_nonneg_left (hone z) (by positivity : 0 ≤ Λ * K / 2)]
    have h0 : 0 ≤ fG z := add_nonneg (mul_nonneg (hP0 z) (by positivity))
      (Finset.sum_nonneg fun k _ => add_nonneg (by positivity) (mul_nonneg (mul_nonneg
        (mul_nonneg (by linarith) hΛ0) (hP0 z)) (zero_le_euclideanNorm _)))
    have hA : P z * (1 + ∑ k, |φ k z|) ≤ M' * cw z := by
      rw [← hcw1]; exact mul_le_mul_of_nonneg_left (by linarith [(htsm z).1]) (hP0 z)
    have hB := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hB
    rw [abs_of_nonneg h0, hKG]
    simp only [hfG]
    nlinarith
  obtain ⟨K₁, hK₁0, hK₁⟩ := Lemma415Approx.exists_bound_ball_of_continuous hfDc x 1
  obtain ⟨K₂, hK₂0, hK₂⟩ := Lemma415Approx.exists_bound_ball_of_continuous (f := fun z =>
    P z * (1 + ∑ k, |φ k z|) + ∑ _k : Fin d, Λ * K / 2) ((hPc.mul (continuous_const.add
      (continuous_finsetSum _ fun k _ => continuous_abs.comp (hφc k)))).add continuous_const) x 1
  have hfGn : ∀ z, euclideanNorm (z - x) < 1 → |fG z| ≤ K₂ := fun z hz => by
    have h : χ z = 1 := (cutoff_near hR hRx hz).1
    have e : fG z = P z * (1 + ∑ k, |φ k z|) + ∑ _k : Fin d, Λ * K / 2 := by
      simp only [hfG, h, sub_self, zero_mul, add_zero]
    rw [e]; exact hK₂ z hz
  set JD := ∫ z, Real.exp (-(β / (2 * s)) * euclideanSq (x - z)) * fD z ^ 2 with hJD
  set JG := ∫ z, Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) * |fG z| with hJG
  have hJDi := integrable_gauss_sub_mul_sq hfDc.aestronglyMeasurable hfDw hww
    (c := β / (2 * s)) (by positivity) x
  have hJGi : Integrable (fun z => Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) * |fG z|) :=
    ((integrable_gaussKernel_mul (hφ.aestronglyMeasurable_weight N) hww (c := α / (8 * s))
      (by positivity) x).const_mul KG).mono' ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_euclideanSq.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable hfGm)) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
        have := mul_le_mul_of_nonneg_left (hfGw z) (Real.exp_pos (-(α / (8 * s)) *
          euclideanSq (x - z))).le
        linarith)
  have hJD0 : 0 ≤ JD := integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  set c₀ := L₂ * JD / 2 + (K₂ * CG * (Real.pi / (α / 4)) ^ ((d : ℝ) / 2) + CG * L₁ * JG)
    with hc₀
  set c₁ := (K₁ ^ 2 * (Real.pi / β) ^ ((d : ℝ) / 2) + C) / 2 with hc₁
  -- the bound at each time
  have hbound : ∀ t' ∈ Ico t₀ T, |∫ z, (twoScaleClassTime A' B' φ t' z * G (T - t') x z +
      dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ t' z)) (D (T - t') x z))| ≤
      c₁ * (T - t') ^ (-(1 / 2 : ℝ)) + c₀ + Λ * K / 2 * ∑ k, E k (T - t') := by
    intro t' ht'
    have hτ : 0 < T - t' := sub_pos.2 ht'.2
    have hτs : T - t' ≤ s := by linarith [ht'.1]
    have hr : t' ∈ Icc t₀ T := ⟨ht'.1, ht'.2.le⟩
    set τ := T - t' with hτdef
    have hGc := continuous_green_slice_cr hG hτ x
    have hG0 := hG.nonneg τ hτ x
    have hDm : AEStronglyMeasurable (D τ x) volume := (hm.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    obtain ⟨hF1, hF2⟩ := integrable_duhamel_space hE1 hΛ a hG hm hY hφ hW x ht'
    have hBd : ∀ k, Differentiable ℝ (B k t') := fun k =>
      ((hW.contDiff t' hr).2 k).differentiable one_ne_zero
    have hdBc : ∀ k, Continuous (gradient (B k t')) := fun k => continuous_pi fun i =>
      (((hW.contDiff t' hr).2 k).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdBloc : ∀ k, ∀ r : ℝ, 0 < r → MemLp (gradient (B k t')) 2
        (volume.restrict (ball 0 r)) := fun k r _ =>
      memLp_ball_of_bound (hdBc k).aestronglyMeasurable fun z hz =>
        (norm_le_euclideanNorm_l910 _).trans (((hgr' t' hr z).2.2 k).2.1.trans (hPr r z hz))
    -- the corrector tests and their integrability
    obtain ⟨γ, hγ, MD, hMD⟩ := exists_lintegral_gaussWeight_gradY_le_Icc hE1 hΛ a hG hm hY x hτ
      le_rfl
    have hwk : ∀ k, Integrable (fun z => P z * euclideanNorm (unitVector k + Dφ k z) *
        euclideanNorm (D τ x z) + G τ x z * (P z * euclideanNorm (unitVector k + Dφ k z))) :=
      fun k => by
        have hwm : AEStronglyMeasurable (fun z => P z * euclideanNorm (unitVector k + Dφ k z))
            volume := hPc.aestronglyMeasurable.mul (hng k)
        have hwb : ∀ z, |P z * euclideanNorm (unitVector k + Dφ k z)| ≤ M' * cw z := fun z => by
          rw [abs_of_nonneg (mul_nonneg (hP0 z) (zero_le_euclideanNorm _)), ← hcw1]
          exact mul_le_mul_of_nonneg_left ((hgn k z).trans ((htsm z).2 k)) (hP0 z)
        have h1 := (integrable_abs_mul_norm_of_gauss hwm hDm
          (integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          (le_max_right MD 0) (lintegral_le_of_integrable (gauss_of_abs_le hwm hwb hww hγ)
            fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          ((hMD _ ⟨le_rfl, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))).1
        refine (h1.congr (Eventually.of_forall fun z => ?_)).add
          (integrable_green_mul_of_gauss hGa hα hτ x hGc hwm fun γ hγ =>
            gauss_of_abs_le hwm hwb hww hγ)
        show |_| * _ = _
        rw [abs_of_nonneg (mul_nonneg (hP0 z) (zero_le_euclideanNorm _))]
    set V : Fin d → Vec d → Vec d := fun k z => B k t' z • D τ x z + G τ x z •
      gradient (B k t') z with hV
    have hVb : ∀ k z, euclideanNorm (V k z) * euclideanNorm (unitVector k + Dφ k z) ≤
        P z * euclideanNorm (unitVector k + Dφ k z) * euclideanNorm (D τ x z) +
          G τ x z * (P z * euclideanNorm (unitVector k + Dφ k z)) := fun k z => by
      have h := (euclideanNorm_add_le_add (B k t' z • D τ x z) (G τ x z • gradient (B k t') z)
        ).trans (add_le_add (euclideanNorm_const_smul (B k t' z) (D τ x z)).le
        (euclideanNorm_const_smul (G τ x z) (gradient (B k t') z)).le)
      rw [abs_of_nonneg (hG0 z)] at h
      have := mul_le_mul_of_nonneg_right (h.trans (add_le_add (mul_le_mul_of_nonneg_right
        ((hgr' t' hr z).2.2 k).1 (zero_le_euclideanNorm _)) (mul_le_mul_of_nonneg_left
        ((hgr' t' hr z).2.2 k).2.1 (hG0 z)))) (zero_le_euclideanNorm (unitVector k + Dφ k z))
      linarith
    have hVm : ∀ k, AEStronglyMeasurable (V k) volume := fun k =>
      ((hBd k).continuous.aestronglyMeasurable.smul hDm).add
        (hGc.aestronglyMeasurable.smul (hdBc k).aestronglyMeasurable)
    have hTi : ∀ k, Integrable (fun z => dot ((a z).mulVec (unitVector k + Dφ k z)) (V k z)) :=
      fun k => ((hwk k).const_mul Λ).mono' (aestronglyMeasurable_dot_coeff a
        (aestronglyMeasurable_const.add (hφ.measD k)) (hVm k)) (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]
          refine (abs_dot_coeff_le hΛ0 a z _ _).trans ?_
          rw [mul_comm (euclideanNorm (unitVector k + Dφ k z))]
          exact mul_le_mul_of_nonneg_left (hVb k z) hΛ0)
    have hT0 : ∀ k, ∫ z, dot ((a z).mulVec (unitVector k + Dφ k z)) (V k z) = 0 := fun k =>
      integral_corrector_test_eq_zero hΛ0 a (unitVector k) (hdiv k) (hgloc k) (hφ.measD k)
        (hBd k).continuous hGc (Lemma415Approx.hasWeakGradient_gradient_of_differentiable (hBd k)
          (hdBc k) univ) (hY τ hτ x) (hdBloc k)
        (fun r _ => (memLp_gradY hE1 hΛ hG hm hY x hτ).restrict _) (hVm k)
        ((hwk k).mono' ((continuous_abs.comp euclideanNorm_continuous).comp_aestronglyMeasurable
          (hVm k) |>.mul (hng k)) (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
              (zero_le_euclideanNorm _)), abs_of_nonneg (zero_le_euclideanNorm _)]
            exact hVb k z))
        ((hwk k).mono' (((continuous_abs.comp ((hBd k).continuous.mul
          hGc)).aestronglyMeasurable).mul (hng k))
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (zero_le_euclideanNorm _),
              abs_mul, abs_of_nonneg (hG0 z)]
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((hgr' t' hr z).2.2 k).1 (hG0 z)) (zero_le_euclideanNorm (unitVector k + Dφ k z))
            nlinarith [mul_nonneg (mul_nonneg (hP0 z) (zero_le_euclideanNorm
              (unitVector k + Dφ k z))) (zero_le_euclideanNorm (D τ x z))]))
    -- the pointwise bound and its integral
    have hdBK : ∀ k z, χ z * euclideanNorm (gradient (B k t') z) ≤ χ z * K := fun k z => by
      by_cases hz : z ∈ U
      · exact mul_le_mul_of_nonneg_left (((hgr' t' hr z).2.2 k).2.1.trans (hPr _ z hz))
          (cutoff_nonneg_cr R hR z)
      · have h0 : χ z = 0 := cutoff_eq_zero_of_notMem hR hz
        rw [h0, zero_mul, zero_mul]
    have hEz : ∀ k, Integrable (fun z => χ z * G τ x z *
        dot ((a z).mulVec (unitVector k + Dφ k z)) (unitVector k + Dφ k z)) := fun k =>
      (integrable_dot_coeff_cutoff a (hL2g k) (memLp_smul_ball_of_continuous (hχc.mul hGc)
        (hL2g k)) fun z hz => by
          have h0 : χ z = 0 := cutoff_eq_zero_of_notMem hR hz
          rw [Pi.mul_apply, h0, zero_mul, zero_smul]).congr
        (Eventually.of_forall fun z => by simp only [dot_smul_right_vec, Pi.mul_apply])
    have hEs : Integrable (fun z => Λ * K / 2 * ∑ k, χ z * G τ x z *
        dot ((a z).mulVec (unitVector k + Dφ k z)) (unitVector k + Dφ k z)) :=
      (integrable_finsetSum _ fun k _ => hEz k).const_mul _
    obtain ⟨hDi, hDle⟩ := integral_abs_mul_gradY_le hβ hτ hτs hC.le hJD0 x
      hfDc.aestronglyMeasurable hDm (fun z hz => hK₁ z hz) hJDi le_rfl
      (hD1 a G DxG D hG hm hY τ hτ x) (hL₂ τ hτ hτs)
    obtain ⟨hGi, hGle⟩ := integral_abs_mul_green_le hGa hCG hα hτ hτs hK₂0 x hGc hfGm hfGn hJGi
      le_rfl (hL₁ τ hτ hτs)
    have hb1 : Integrable (fun z => |fD z| * euclideanNorm (D τ x z) + |fG z| * |G τ x z|) :=
      hDi.add hGi
    have hTti : Integrable (fun z => ∑ k, dot ((a z).mulVec (unitVector k + Dφ k z)) (V k z)) :=
      integrable_finsetSum _ fun k _ => hTi k
    have hFi : Integrable (fun z => twoScaleClassTime A' B' φ t' z * G τ x z +
        dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ t' z)) (D τ x z)) := hF1.add hF2
    have hpt : ∀ z, |(twoScaleClassTime A' B' φ t' z * G τ x z +
        dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ t' z)) (D τ x z)) -
        ∑ k, dot ((a z).mulVec (unitVector k + Dφ k z)) (V k z)| ≤
        (|fD z| * euclideanNorm (D τ x z) + |fG z| * |G τ x z|) + Λ * K / 2 * ∑ k, χ z *
          G τ x z * dot ((a z).mulVec (unitVector k + Dφ k z)) (unitVector k + Dφ k z) :=
      fun z => (abs_integrand_sub_tests_le a hΛ0 z (D τ x z) (gradient (A t') z) (hG0 z)
        (cutoff_nonneg_cr R hR z) (cutoff_le_one_cr R hR z) hK0 (fun k => B k t' z)
        (fun k => B' k t' z) (fun k => φ k z) (fun k => gradient (B k t') z) (fun k => Dφ k z)
        (hgr' t' hr z).1 (hgr' t' hr z).2.1 (fun k => ((hgr' t' hr z).2.2 k).1)
        (fun k => ((hgr' t' hr z).2.2 k).2.2) (fun k => ((hgr' t' hr z).2.2 k).2.1)
        (fun k => hdBK k z)).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
          (le_abs_self _) (zero_le_euclideanNorm _)) (mul_le_mul (le_abs_self _)
          (le_abs_self _) (hG0 z) (abs_nonneg _))) le_rfl)
    have hle : |∫ z, (twoScaleClassTime A' B' φ t' z * G τ x z +
        dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ t' z)) (D τ x z))| ≤
        (∫ z, |fD z| * euclideanNorm (D τ x z)) + (∫ z, |fG z| * |G τ x z|) +
          Λ * K / 2 * ∑ k, E k τ := by
      have e : (∫ z, (twoScaleClassTime A' B' φ t' z * G τ x z +
          dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ t' z)) (D τ x z))) =
          ∫ z, ((twoScaleClassTime A' B' φ t' z * G τ x z +
          dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ t' z)) (D τ x z)) -
          ∑ k, dot ((a z).mulVec (unitVector k + Dφ k z)) (V k z)) := by
        rw [integral_sub hFi hTti, integral_finsetSum _ fun k _ => hTi k,
          Finset.sum_eq_zero fun k _ => hT0 k, sub_zero]
      rw [e]
      refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun z => abs_nonneg _) (hb1.add hEs)
        (Eventually.of_forall hpt)).trans_eq ?_)
      rw [integral_add' hb1 hEs, integral_add hDi hGi, integral_const_mul,
        integral_finsetSum _ fun k _ => hEz k]
    have e1 : c₁ * τ ^ (-(1 / 2 : ℝ)) = (K₁ ^ 2 * (Real.pi / β) ^ ((d : ℝ) / 2) + C) *
        τ ^ (-(1 / 2 : ℝ)) / 2 := by rw [hc₁]; ring
    linarith
  -- assembly: the bound is integrable, and so is the integrand on each `[t₀, T - s/(n+2)]`
  set bf : ℝ → ℝ := fun t' => c₁ * (T - t') ^ (-(1 / 2 : ℝ)) + c₀ +
    Λ * K / 2 * ∑ k, E k (T - t') with hbf
  have hbτ : IntervalIntegrable (fun τ => c₁ * τ ^ (-(1 / 2 : ℝ)) + c₀ +
      Λ * K / 2 * ∑ k, E k τ) volume 0 s :=
    (((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul c₁).add
      intervalIntegrable_const).add (((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).2
        (integrable_finsetSum _ fun k _ => hEi k)).const_mul _)
  have hbi : IntegrableOn bf (Ioc t₀ T) := by
    have h := (hbτ.comp_sub_left T).symm
    rw [sub_zero, hsdef, sub_sub_cancel] at h
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h0T.le).1 h
  set bn : ℕ → ℝ := fun n => T - s / (n + 2) with hbn
  have hbnT : ∀ n, bn n < T := fun n => by
    have := div_pos hs (by positivity : (0 : ℝ) < n + 2)
    simp only [hbn]; linarith
  have hbn0 : ∀ n, t₀ < bn n := fun n => by
    have : s / (n + 2) < s := div_lt_self hs (by linarith [n.cast_nonneg (α := ℝ)])
    simp only [hbn]; linarith
  have hpart : ∀ n, IntegrableOn (fun t' => ∫ z, (twoScaleClassTime A' B' φ t' z *
      G (T - t') x z + dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ t' z)) (D (T - t') x z)))
      (Ioc t₀ (bn n)) := fun n => by
    obtain ⟨h1, h2, -⟩ := class_green_sub_eq_integral hE1 hΛ a hG hm hY hφ hW x le_rfl (hbn0 n)
      (hbnT n)
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hbn0 n).le).1 (h1.add h2)).congr ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t' ht' => ?_
    obtain ⟨hF1, hF2⟩ := integrable_duhamel_space hE1 hΛ a hG hm hY hφ hW x
      ⟨ht'.1.le, ht'.2.trans_lt (hbnT n)⟩
    exact (integral_add hF1 hF2).symm
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le h0T.le).2
    (integrableOn_Ioc_of_intervalIntegral_norm_bounded (l := atTop) (a := fun _ => t₀) (b := bn)
      (I := ∫ t' in Ioc t₀ T, ‖bf t'‖) hpart tendsto_const_nhds ?_ (Eventually.of_forall
      fun n => ?_))
  · have h := (tendsto_const_div_atTop_nhds_zero_nat s).comp (tendsto_add_atTop_nat 2)
    have h' := tendsto_const_nhds (x := T) |>.sub h
    rw [sub_zero] at h'
    exact h'.congr fun n => by simp [hbn, Function.comp]
  · refine (setIntegral_mono_on (hpart n).norm (IntegrableOn.mono_set hbi.norm (Ioc_subset_Ioc_right
      (hbnT n).le)) measurableSet_Ioc fun t' ht' => ?_).trans (setIntegral_mono_set hbi.norm
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall
      (Ioc_subset_Ioc_right (hbnT n).le)))
    exact (hbound t' ⟨ht'.1.le, ht'.2.trans_lt (hbnT n)⟩).trans (le_abs_self _)

end Duhamel

end QSH
