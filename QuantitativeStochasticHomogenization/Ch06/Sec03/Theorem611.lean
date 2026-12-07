import QuantitativeStochasticHomogenization.Ch06.Sec03.Estimate652
import QuantitativeStochasticHomogenization.Ch06.Sec03.Estimate656
import QuantitativeStochasticHomogenization.Ch06.Sec03.BoundaryLayerSolution
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Section 6.3: Theorem 6.11 from Lemma 6.13

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, the proof of Theorem 6.11.

`theorem_6_11_of_lemma_6_13` is `theorem_6_11_statement`, assuming `lemma_6_13_statement`. With
`v^ε` the boundary layer solution of (6.40) (`exists_boundaryLayerSolution`), `T_ε` the test
function of (6.41) and `z^ε = u^ε + v^ε - w^ε ∈ H¹₀(U)`:

* Step 1, (6.52): `‖∇v^ε‖_{L²(U)} ≤ C Z_ε ‖u‖` (`estimate_6_52_of_lemma_6_13`);
* Step 2, (6.56): `‖∇z^ε‖_{L²(U)} ≤ C ε^α (1 + X_{ε,p}(U)) ‖u‖` (`estimate_6_56`);
* Step 3: `u^ε - w^ε = z^ε - (v^ε - T_ε) - T_ε`; the Poincaré inequality in `H¹₀(U)` bounds
  `‖z^ε‖` and `‖v^ε - T_ε‖` by `C‖∇z^ε‖` and `C(‖∇v^ε‖ + ‖∇T_ε‖)`, and Lemma 6.13 gives
  `‖T_ε‖_{L²(U)} = R(ε) · R(ε)⁻¹ ‖T_ε‖ ≤ C Z_ε ‖u‖` since `R(ε) ≤ 1`
  (`boundaryLayerWidth_le_one`). The norm `w1pNorm U 2` of `u^ε - w^ε` is the `L²` norm plus
  the sum over the coordinates of the `L²` norms of the gradient.

Every inequality is in `[0, ∞]`; no step divides by `Z_ε` or by `‖u‖_{W^{1+α,p}}`, so the case
`Z_ε = 0` with `‖u‖_{W^{1+α,p}} = ∞` needs no separate argument.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The width `R(ε) ≤ 1` -/

/-- The width `R(ε)` of (6.42) is at most `1` for `ε ∈ (0, 1/2]`. -/
theorem boundaryLayerWidth_le_one {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    boundaryLayerWidth d ε ≤ 1 := by
  unfold boundaryLayerWidth
  split_ifs
  · have hlt : ε < 1 := by linarith
    have hL : |Real.log ε| ≤ ε⁻¹ := by
      rw [abs_of_neg (Real.log_neg hε hlt), ← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.2 hε)).trans (by linarith)
    calc ε * Real.sqrt |Real.log ε| = Real.sqrt (ε ^ 2 * |Real.log ε|) := by
          rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
      _ ≤ Real.sqrt 1 := by
          refine Real.sqrt_le_sqrt ?_
          calc ε ^ 2 * |Real.log ε| ≤ ε ^ 2 * ε⁻¹ := mul_le_mul_of_nonneg_left hL (sq_nonneg ε)
            _ = ε := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hε.ne', mul_one]
            _ ≤ 1 := by linarith
      _ = 1 := Real.sqrt_one
  · linarith

/-! ## Norm inequalities -/

/-- **The Poincaré inequality in `H¹₀(U)`** for a bounded `U`, in the form
`‖f‖_{L²(U)} ≤ K ‖∇f‖_{L²(U)}`, with `K` depending on `U` and `d` only. -/
private theorem exists_eLpNorm_le_of_H01 [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Vec d → ℝ) (g : Vec d → Vec d), H01 U f g →
      eLpNorm f 2 (volume.restrict U) ≤
        ENNReal.ofReal K * eLpNorm (fun x => euclideanNorm (g x)) 2 (volume.restrict U) := by
  obtain ⟨R₀, hR₀, hUR⟩ := exists_subset_cube_of_isBounded hUb
  have hT0 : 0 ≤ testPoincareConstant d * R₀ ^ 2 :=
    mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg _)
  refine ⟨Real.sqrt (testPoincareConstant d * R₀ ^ 2), Real.sqrt_nonneg _, fun f g hf => ?_⟩
  have hP := setIntegral_sq_le_of_H01 0 hR₀ hUR hf
  have hsq : ∫ x in U, euclideanNorm (g x) ^ 2 = ∫ x in U, euclideanSq (g x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => Real.sq_sqrt (euclideanSq_nonneg _))
  have hfinal : ∫ x in U, f x ^ 2 ≤
      Real.sqrt (testPoincareConstant d * R₀ ^ 2) ^ 2 * ∫ x in U, euclideanNorm (g x) ^ 2 := by
    rw [Real.sq_sqrt hT0, hsq]
    exact hP
  exact eLpNorm_le_mul_of_integral_sq_le hf.1 (memLp_euclideanNorm_of_memLp_two hf.2.1)
    (Real.sqrt_nonneg _) hfinal

/-- The triangle inequality for `euclideanNorm`, for a difference. -/
private theorem euclideanNorm_sub_le_add_norm (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  have h := euclideanNorm_add_le x ((-1 : ℝ) • y)
  rw [euclideanNorm_smul_abs, abs_neg, abs_one, one_mul] at h
  have e : x + (-1 : ℝ) • y = x - y := by
    funext l
    simp [sub_eq_add_neg]
  rwa [e] at h

/-- The triangle inequality for the `L²` norm of the length of a vector field. -/
private theorem eLpNorm_euclideanNorm_sub_le {μ : Measure (Vec d)} {a b : Vec d → Vec d}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    eLpNorm (fun x => euclideanNorm (a x - b x)) 2 μ ≤
      eLpNorm (fun x => euclideanNorm (a x)) 2 μ + eLpNorm (fun x => euclideanNorm (b x)) 2 μ := by
  have h1 := memLp_euclideanNorm_of_memLp_two (ha.sub hb)
  calc eLpNorm (fun x => euclideanNorm (a x - b x)) 2 μ
      ≤ eLpNorm (fun x => euclideanNorm (a x) + euclideanNorm (b x)) 2 μ := by
        refine eLpNorm_mono h1.aestronglyMeasurable fun x => ?_
        have hn1 : 0 ≤ euclideanNorm (a x - b x) := Real.sqrt_nonneg _
        have hn2 : 0 ≤ euclideanNorm (a x) + euclideanNorm (b x) :=
          add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [Real.norm_of_nonneg hn1, Real.norm_of_nonneg hn2]
        exact euclideanNorm_sub_le_add_norm _ _
    _ ≤ _ := eLpNorm_add_le one_le_two

/-- The `L²` norm of a coordinate is at most that of the length. -/
private theorem eLpNorm_coord_le {μ : Measure (Vec d)} {F : Vec d → Vec d} (hF : MemLp F 2 μ)
    (i : Fin d) :
    eLpNorm (fun x => F x i) 2 μ ≤ eLpNorm (fun x => euclideanNorm (F x)) 2 μ := by
  refine eLpNorm_mono (hF.eval i).aestronglyMeasurable fun x => ?_
  have hn : 0 ≤ euclideanNorm (F x) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hn]
  exact abs_coord_le_euclideanNorm _ i

/-- `f = a - b - c` gives `‖f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖` in `L²`. -/
private theorem eLpNorm_le_of_sub_sub {μ : Measure (Vec d)} {f a b c : Vec d → ℝ}
    (h : ∀ x, f x = a x - b x - c x) :
    eLpNorm f 2 μ ≤ eLpNorm a 2 μ + eLpNorm b 2 μ + eLpNorm c 2 μ := by
  have e : f = fun x => a x - b x - c x := funext h
  rw [e]
  exact (eLpNorm_sub_le one_le_two).trans
    (add_le_add (eLpNorm_sub_le one_le_two) le_rfl)

/-- The bookkeeping of Step 3: the four pieces are bounded by the common quantity
`E + A + B`, with a constant `2K + 1 + d`. -/
private theorem total_le_of_bounds {K : ℝ} (hK : 0 ≤ K) (d : ℕ)
    {zN vN tN g nz nv nT E A B : ℝ≥0∞}
    (hzN : zN ≤ ENNReal.ofReal K * nz) (hvN : vN ≤ ENNReal.ofReal K * (nv + nT))
    (htN : tN ≤ A) (hg : g ≤ d * (nz + nv)) (hnz : nz ≤ E) (hnv : nv ≤ B) (hnT : nT ≤ A) :
    zN + vN + tN + g ≤ ENNReal.ofReal (2 * K + 1 + d) * (E + A + B) := by
  have hEW : E ≤ E + A + B := le_trans le_self_add le_self_add
  have hAW : A ≤ E + A + B := le_trans le_add_self le_self_add
  have hBAW : B + A ≤ E + A + B := by
    calc B + A = A + B := add_comm _ _
      _ ≤ E + A + B := add_le_add le_add_self le_rfl
  have hEBW : E + B ≤ E + A + B := add_le_add le_self_add le_rfl
  have h1 : zN ≤ ENNReal.ofReal K * (E + A + B) :=
    hzN.trans (mul_le_mul' le_rfl (hnz.trans hEW))
  have h2 : vN ≤ ENNReal.ofReal K * (E + A + B) :=
    hvN.trans (mul_le_mul' le_rfl ((add_le_add hnv hnT).trans hBAW))
  have h3 : tN ≤ 1 * (E + A + B) := by
    rw [one_mul]
    exact htN.trans hAW
  have h4 : g ≤ (d : ℝ≥0∞) * (E + A + B) :=
    hg.trans (mul_le_mul' le_rfl ((add_le_add hnz hnv).trans hEBW))
  calc zN + vN + tN + g
      ≤ ENNReal.ofReal K * (E + A + B) + ENNReal.ofReal K * (E + A + B) + 1 * (E + A + B) +
        (d : ℝ≥0∞) * (E + A + B) := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = ENNReal.ofReal (2 * K + 1 + d) * (E + A + B) := by
        have e : 2 * K + 1 + (d : ℝ) = K + K + 1 + d := by ring
        rw [e, ENNReal.ofReal_add (by linarith : 0 ≤ K + K + 1) (Nat.cast_nonneg d),
          ENNReal.ofReal_add (by linarith : 0 ≤ K + K) zero_le_one,
          ENNReal.ofReal_add hK hK, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
        simp only [add_mul]

/-! ## Theorem 6.11 -/

/-- **Theorem 6.11** (6.39) from Lemma 6.13: the estimate (6.52) of `v^ε` and the estimate (6.56)
of `z^ε`, then the Poincaré inequality in `H¹₀(U)`. -/
theorem theorem_6_11_of_lemma_6_13 (h13 : lemma_6_13_statement) : theorem_6_11_statement := by
  intro d Λ α γ p hd hα hα1 hp hγ0 hγp hγα U hUl hUb
  have hUo : IsOpen U := hUl.1
  obtain ⟨C₀, hC₀, h⟩ := h13 d p α γ hd hp hα hα1 hγ0 hγp hγα U hUl hUb
  obtain ⟨C₁, hC₁, h52⟩ :=
    estimate_6_52_of_lemma_6_13 h13 d Λ α γ p hd hα hα1 hp hγ0 hγp hγα U hUl hUb
  obtain ⟨C₂, hC₂, h56⟩ := estimate_6_56 d Λ α p hd hα hα1 hp U hUo hUb
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK0, hP⟩ := exists_eLpNorm_le_of_H01 hUb
  have hdK : (0 : ℝ) < 2 * K + 1 + d := by
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hC₃ : 0 < max C₂ (C₀ + C₁) := lt_max_of_lt_left hC₂
  refine ⟨(2 * K + 1 + d) * max C₂ (C₀ + C₁), mul_pos hdK hC₃, ?_⟩
  intro a aBar hsym hell D ε hε hε2 u Du D2u hW hW2 uε gε hH1 hdiv1 Dw hDw
  unfold dirichletTwoScaleX
  have hu : IsH1Loc u Du := hW.isH1Loc hp.le
  have hΛ : 1 ≤ Λ := a.one_le (by omega)
  have hu1 : HasWeakGradient U u Du := hW.2.2.mono (Set.subset_univ U)
  -- the boundary layer solution
  obtain ⟨hwu2, hDw2⟩ := memLp_twoScaleExpansion_sub_of_isBounded D hε hu hUo hUb hDw
  have hDw2' : MemLp (fun x => Dw x - Du x) 2 (volume.restrict U) := memLp_pi_iff.mpr hDw2
  have hG : H1 U (fun x => twoScaleExpansion ε u Du D.φ x - u x) (fun x => Dw x - Du x) :=
    ⟨hwu2, hDw2', hasWeakGradient_sub hDw hu1⟩
  obtain ⟨vε, gv, hH, hH1v, hdivv⟩ := exists_boundaryLayerSolution hΛ a hε hUo hUb hG
  -- Steps 1 and 2
  have hV1 := h52 a aBar D ε hε hε2 u Du D2u hW hW2 Dw hDw vε gv hH hdivv
  have hV2 := h56 a aBar hsym hell D ε hε hε2 u Du D2u hW hW2 uε gε hH1 hdiv1 Dw hDw vε gv hH
    hdivv
  -- Lemma 6.13
  obtain ⟨⟨DT, hDT0⟩, hbound⟩ := h Λ a aBar D ε hε hε2 u Du D2u hW hW2
  have hDT : HasWeakGradient U (boundaryLayerTest U ε u Du D.φ) DT :=
    hDT0.mono (Set.subset_univ U)
  have hB := hbound DT hDT
  have hR : 0 < boundaryLayerWidth d ε := boundaryLayerWidth_pos hε hε2
  have hR1 : boundaryLayerWidth d ε ≤ 1 := boundaryLayerWidth_le_one hε hε2
  -- `‖T_ε‖ ≤ R (R⁻¹ ‖T_ε‖) ≤ (6.45)`
  have hTn : eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) ≤
      ENNReal.ofReal C₀ * boundaryLayerZ U ε p α γ D.φ D.Dφ * sobolevOnePlusNorm α p u Du D2u := by
    have h1 : ENNReal.ofReal (boundaryLayerWidth d ε)⁻¹ *
        eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) ≤
        ENNReal.ofReal C₀ * boundaryLayerZ U ε p α γ D.φ D.Dφ *
          sobolevOnePlusNorm α p u Du D2u := le_trans le_self_add hB
    have e : eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) =
        ENNReal.ofReal (boundaryLayerWidth d ε) * (ENNReal.ofReal (boundaryLayerWidth d ε)⁻¹ *
          eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne', ENNReal.ofReal_one,
        one_mul]
    rw [e]
    calc ENNReal.ofReal (boundaryLayerWidth d ε) * (ENNReal.ofReal (boundaryLayerWidth d ε)⁻¹ *
          eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U))
        ≤ 1 * (ENNReal.ofReal C₀ * boundaryLayerZ U ε p α γ D.φ D.Dφ *
          sobolevOnePlusNorm α p u Du D2u) :=
          mul_le_mul' (ENNReal.ofReal_le_one.2 hR1) h1
      _ = _ := one_mul _
  have hDTn : eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal C₀ * boundaryLayerZ U ε p α γ D.φ D.Dφ *
        sobolevOnePlusNorm α p u Du D2u := le_trans le_add_self hB
  -- the abstract quantities
  generalize sobolevOnePlusNorm α p u Du D2u = N at hV1 hV2 hTn hDTn ⊢
  generalize boundaryLayerZ U ε p α γ D.φ D.Dφ = Z at hV1 hTn hDTn ⊢
  generalize twoScaleXOn U ε p D.φ D.S = Xs at hV2 ⊢
  -- the two sides of the final inequality
  have hεα : 0 ≤ ε ^ α := Real.rpow_nonneg hε.le α
  have hE : ENNReal.ofReal (C₂ * ε ^ α) * (1 + Xs) * N ≤
      ENNReal.ofReal (max C₂ (C₀ + C₁)) * (ENNReal.ofReal (ε ^ α) * (1 + Xs)) * N := by
    rw [ENNReal.ofReal_mul hC₂.le, mul_assoc (ENNReal.ofReal C₂)]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl) le_rfl
  have hAB : ENNReal.ofReal C₀ * Z * N + ENNReal.ofReal C₁ * Z * N ≤
      ENNReal.ofReal (max C₂ (C₀ + C₁)) * Z * N := by
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hC₀.le hC₁.le]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl) le_rfl
  have hW : ENNReal.ofReal (C₂ * ε ^ α) * (1 + Xs) * N + ENNReal.ofReal C₀ * Z * N +
      ENNReal.ofReal C₁ * Z * N ≤
      ENNReal.ofReal (max C₂ (C₀ + C₁)) * (ENNReal.ofReal (ε ^ α) * (1 + Xs) + Z) * N := by
    calc ENNReal.ofReal (C₂ * ε ^ α) * (1 + Xs) * N + ENNReal.ofReal C₀ * Z * N +
          ENNReal.ofReal C₁ * Z * N
        = ENNReal.ofReal (C₂ * ε ^ α) * (1 + Xs) * N +
          (ENNReal.ofReal C₀ * Z * N + ENNReal.ofReal C₁ * Z * N) := add_assoc _ _ _
      _ ≤ ENNReal.ofReal (max C₂ (C₀ + C₁)) * (ENNReal.ofReal (ε ^ α) * (1 + Xs)) * N +
          ENNReal.ofReal (max C₂ (C₀ + C₁)) * Z * N := add_le_add hE hAB
      _ = _ := by ring
  have hc0 : ENNReal.ofReal (2 * K + 1 + d) ≠ 0 := (ENNReal.ofReal_pos.2 hdK).ne'
  have hRHS : ENNReal.ofReal ((2 * K + 1 + d) * max C₂ (C₀ + C₁)) *
      (ENNReal.ofReal (ε ^ α) * (1 + Xs) + Z) * N =
      ENNReal.ofReal (2 * K + 1 + d) * (ENNReal.ofReal (max C₂ (C₀ + C₁)) *
        (ENNReal.ofReal (ε ^ α) * (1 + Xs) + Z) * N) := by
    rw [ENNReal.ofReal_mul hdK.le]
    ring
  refine le_of_le_of_eq ?_ hRHS.symm
  by_cases hA : ENNReal.ofReal C₀ * Z * N = ⊤
  · have hV : ENNReal.ofReal (max C₂ (C₀ + C₁)) *
        (ENNReal.ofReal (ε ^ α) * (1 + Xs) + Z) * N = ⊤ :=
      top_le_iff.1 (hA.symm.le.trans (le_trans (le_trans le_add_self le_self_add) hW))
    rw [hV, ENNReal.mul_top hc0]
    exact le_top
  -- the main case: `‖T_ε‖` and `‖∇T_ε‖` are finite
  have hDT2 : MemLp DT 2 (volume.restrict U) :=
    memLp_two_of_eLpNorm_euclideanNorm_lt_top (fun i => (hDT i).2.1.aestronglyMeasurable)
      (lt_of_le_of_lt hDTn (lt_top_iff_ne_top.2 hA))
  have hgv : MemLp gv 2 (volume.restrict U) := hH1v.2.1
  -- `T_ε - (w^ε - u) ∈ H¹₀(U)`, `v^ε - T_ε ∈ H¹₀(U)`, `z^ε ∈ H¹₀(U)`
  have hTH := h01_boundaryLayerTest_sub hUo hUb hε hε2 hu1 hDw hwu2 hDw2 hDT
  have hvT : H01 U (fun x => vε x - boundaryLayerTest U ε u Du D.φ x) (fun x => gv x - DT x) :=
    (hH.sub hTH).congr (fun x => by ring) fun x => by
      funext i
      simp only [Pi.sub_apply]
      ring
  have hz : H01 U (fun x => (uε x - u x) + 1 * (vε x - (twoScaleExpansion ε u Du D.φ x - u x)))
      (fun x => gε x + gv x - Dw x) :=
    (hH1.add_smul hH 1).congr (fun _ => rfl) fun x => by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      ring
  have hPz := hP _ _ hz
  have hPv := hP _ _ hvT
  -- the `L²` norm of `u^ε - w^ε`
  have hnorm : eLpNorm (fun x => uε x - twoScaleExpansion ε u Du D.φ x) 2 (volume.restrict U) ≤
      eLpNorm (fun x => (uε x - u x) + 1 * (vε x - (twoScaleExpansion ε u Du D.φ x - u x))) 2
        (volume.restrict U) +
      eLpNorm (fun x => vε x - boundaryLayerTest U ε u Du D.φ x) 2 (volume.restrict U) +
      eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) :=
    eLpNorm_le_of_sub_sub (fun x => by ring)
  -- the gradient: `∇u^ε - ∇w^ε = ∇z^ε - ∇v^ε`
  have hgz : MemLp (fun x => gε x + gv x - Dw x) 2 (volume.restrict U) := hz.2.1
  have hgrad : MemLp (fun x => gε x - Dw x) 2 (volume.restrict U) := by
    have e : (fun x => gε x - Dw x) = fun x => (gε x + gv x - Dw x) - gv x := by
      funext x
      funext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [e]
    exact hgz.sub hgv
  have hgradn : eLpNorm (fun x => euclideanNorm (gε x - Dw x)) 2 (volume.restrict U) ≤
      eLpNorm (fun x => euclideanNorm (gε x + gv x - Dw x)) 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U) := by
    have e : (fun x => euclideanNorm (gε x - Dw x)) =
        fun x => euclideanNorm ((gε x + gv x - Dw x) - gv x) := by
      funext x
      congr 1
      funext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [e]
    exact eLpNorm_euclideanNorm_sub_le hgz hgv
  have hsum : ∑ i : Fin d, eLpNorm (fun x => (gε x - Dw x) i) 2 (volume.restrict U) ≤
      (d : ℝ≥0∞) * (eLpNorm (fun x => euclideanNorm (gε x + gv x - Dw x)) 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U)) := by
    calc ∑ i : Fin d, eLpNorm (fun x => (gε x - Dw x) i) 2 (volume.restrict U)
        ≤ ∑ _i : Fin d, eLpNorm (fun x => euclideanNorm (gε x - Dw x)) 2 (volume.restrict U) :=
          Finset.sum_le_sum fun i _ => eLpNorm_coord_le hgrad i
      _ = (d : ℝ≥0∞) * eLpNorm (fun x => euclideanNorm (gε x - Dw x)) 2 (volume.restrict U) := by
          simp
      _ ≤ _ := mul_le_mul' le_rfl hgradn
  -- the `L²` norm of `∇v^ε - ∇T_ε`
  have hvTn : eLpNorm (fun x => euclideanNorm (gv x - DT x)) 2 (volume.restrict U) ≤
      eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) :=
    eLpNorm_euclideanNorm_sub_le hgv hDT2
  have htotal := total_le_of_bounds hK0 d hPz (hPv.trans (mul_le_mul' le_rfl hvTn)) hTn hsum hV2
    hV1 hDTn
  refine le_trans ?_ (mul_le_mul' le_rfl hW)
  refine le_trans ?_ htotal
  exact add_le_add hnorm le_rfl

end QSH
