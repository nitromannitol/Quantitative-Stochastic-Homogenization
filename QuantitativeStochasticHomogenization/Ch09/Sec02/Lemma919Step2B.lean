import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Step2A

/-!
# Lemma 9.19, Step 2: the terms `B`, `B̄` and the bound at one time

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 2, AKM.txt 24080-24099:

"On the other hand, by (9.90) and (9.94), we have, for all t′ ∈ (t + s − 2, t + s], that
|∑_k (φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)) ∂_{x_k}Q(t′, z, y)|
⩽ O_{2+δ}(C(t′)^{−1/2}Φ(t′/β, z − y)) if d > 2, O_σ(C log^{1/2}(1 + t′)(t′)^{−1/2}Φ(t′/β, z − y)) if d = 2.
Using the semigroup property, together with Lemma A.4, we obtain (9.102) after integration in time."

* `integral_one_add_div_greenGauss_le`: `∫(1 + |z − y|/√T)Γ(r/α)(z) dz ≤ C(1 + |x − y|/√T)` for
  `r ≤ 2 ≤ 2T`, from `|z − y| ≤ |x − y| + |z − x|`.
* `integral_step2_le`: at one coefficient field and one time, the decomposition
  `K − K̄ = A + B − B̄` (`twoScale_sub_terminal_eq`) gives
  `∫|K(t′, z, y) − K̄(z)||P(r, x, z)| dz ≤ ∫|A||P| + c_B ∑_k ∫|φ_{e_k} − (φ_{e_k} ∗ Φ(t′, ·))(y)|w_B
  + c_{B̄} ∑_k ∫|φ_{e_k} − (φ_{e_k} ∗ Φ(T, ·))(y)|w_{B̄}` (deterministic).
* N8 `integral_B_le` (erratum L919-S2, R4): the printed second display integrated against the
  Nash–Aronson bound with the semigroup property and Lemma A.4 in `z` (`integral_9_95`).
* N9 `integral_Bbar_le` (erratum L919-S2, R5, FILL F1): the third term `B̄`, which no printed display
  covers, by (9.94) at time `T` and Lemma A.4 in `z` (`display_9_94`, `aeOsBound_integral_abs_sub_mul`).
* N10 `step2_pointwise` (erratum L919-S2, R6, the bound (S2-P) at one time): for `1 ≤ t′`,
  `0 < r ≤ 2`, `T = t′ + r`, almost surely
  `∫|K(t′, z, y) − K̄(z)||P(r, x, z)| dz ≤ X` with `X ≤ O_σ(C dimLog(1 + T)T^{−1/2}Φ(T/α, x − y))`.
  The `s < 2` branch of L919-tau uses its variant `step2_pointwise_short` (`Lemma919Short.lean`).
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

open Estimate970

variable {d : ℕ}

/-! ## The weight of `B̄` -/

/-- `∫(1 + |z − y|/√T)Γ(r/α)(z) dz ≤ (1 + |x − y|/√T) · 2(1 + 8/(α − α/2))(4π/(α/2))^{d/2}` for
`0 < r ≤ 2`, `T ≥ 1`. -/
theorem integral_one_add_div_greenGauss_le {α r T : ℝ} (hα : 0 < α) (hr : 0 < r) (hr2 : r ≤ 2)
    (hT : 1 ≤ T) (x y : Vec d) :
    Integrable (fun z => (1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α r x z) ∧
      ∫ z, (1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α r x z ≤
        (1 + euclideanNorm (x - y) / Real.sqrt T) *
          (2 * (1 + 8 / (α - α / 2)) * (4 * Real.pi / (α / 2)) ^ ((d : ℝ) / 2)) := by
  have hα2 : 0 < α / 2 := by positivity
  have hsT : 1 ≤ Real.sqrt T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT
  have hsT0 : 0 < Real.sqrt T := by linarith
  set a := euclideanNorm (x - y) / Real.sqrt T with ha
  have ha0 : 0 ≤ a := div_nonneg (Real.sqrt_nonneg _) hsT0.le
  set K2 := 2 * (1 + 8 / (α - α / 2)) with hK2
  have hK20 : 0 ≤ K2 := by rw [hK2]; have : 0 < α - α / 2 := by linarith
                           positivity
  obtain ⟨hg2, hg2I⟩ := integral_greenGauss (d := d) hα2 hr x
  have hpt : ∀ z, (1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α r x z ≤
      ((1 + a) * K2) * greenGauss (α / 2) r x z := by
    intro z
    have hg := greenGauss_pos α hr x z
    have hn : 0 ≤ euclideanNorm (z - x) := Real.sqrt_nonneg _
    have htri : euclideanNorm (z - y) ≤ euclideanNorm (z - x) + euclideanNorm (x - y) := by
      have := euclideanNorm_add_le (z - x) (x - y)
      rwa [show z - x + (x - y) = z - y by abel] at this
    have h1 : euclideanNorm (z - y) / Real.sqrt T ≤ euclideanNorm (z - x) + a := by
      rw [ha, div_le_iff₀ hsT0]
      have : euclideanNorm (z - x) ≤ euclideanNorm (z - x) * Real.sqrt T := by nlinarith
      have e : euclideanNorm (x - y) / Real.sqrt T * Real.sqrt T = euclideanNorm (x - y) := by
        field_simp
      nlinarith
    have h2 : 1 + euclideanNorm (z - y) / Real.sqrt T ≤ (1 + a) * (1 + euclideanNorm (z - x)) := by
      nlinarith [mul_nonneg ha0 hn]
    have h3 := one_add_norm_le_two_mul (z - x)
    have h4 := one_add_sq_mul_greenGauss_le (by linarith : α / 2 < α) hr hr2 x z
    calc (1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α r x z
        ≤ ((1 + a) * (1 + euclideanNorm (z - x))) * greenGauss α r x z :=
          mul_le_mul_of_nonneg_right h2 hg.le
      _ ≤ ((1 + a) * (2 * (1 + euclideanSq (z - x)))) * greenGauss α r x z := by
          gcongr
      _ = (1 + a) * 2 * ((1 + euclideanSq (z - x)) * greenGauss α r x z) := by ring
      _ ≤ (1 + a) * 2 * ((1 + 8 / (α - α / 2)) * greenGauss (α / 2) r x z) := by
          gcongr
      _ = _ := by rw [hK2]; ring
  have hc : Continuous (fun z => (1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α r x z) :=
    (continuous_const.add ((Lemma915.continuous_euclideanNorm_915.comp
      (continuous_id.sub continuous_const)).div_const _)).mul (continuous_greenGauss α r x)
  have hD : Integrable (fun z => ((1 + a) * K2) * greenGauss (α / 2) r x z) := hg2.const_mul _
  have hi : Integrable (fun z => (1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α r x z) :=
    hD.mono' hc.aestronglyMeasurable (Eventually.of_forall fun z => by
      have h0 : 0 ≤ (1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α r x z :=
        mul_nonneg (add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) hsT0.le))
          (greenGauss_pos α hr x z).le
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hpt z)
  refine ⟨hi, (integral_mono hi hD hpt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, hg2I]
  ring

/-! ## The bound at one time and one coefficient field -/

/-- **The decomposition at one time, integrated** (deterministic): with
`|∂_{x_k}Q(t′, z, y)||P(z)| ≤ c_B w_B(z)` and `|∂_{x_k}Q(T, x, y)||P(z)| ≤ c_{B̄} w_{B̄}(z)`,
`∫|(K(t′, z, y) − K̄(z))P(z)| dz ≤ ∫|A||P| + c_B ∑_k ∫|φ_{e_k} − h_k(t′)|w_B + c_{B̄} ∑_k ∫|φ_{e_k} − h_k(T)|w_{B̄}`,
`h_k(τ) = (φ_{e_k} ∗ Φ(τ, ·))(y)`, and `(K − K̄)P` is integrable. -/
theorem integral_step2_le {A : Mat d} {G : ℝ → Vec d → Vec d → ℝ} {φ : Fin d → Vec d → ℝ}
    {t' T : ℝ} {x y : Vec d} {Pf wB wBb : Vec d → ℝ} {cB cBb KA : ℝ}
    (hφc : ∀ k, Continuous (φ k)) (hQc : Continuous (fun z => firstMomentHeatKernel A G t' z y))
    (hBc : ∀ k, Continuous (kernelCoeffB A G y k t')) (hPm : AEStronglyMeasurable Pf)
    (hAi : Integrable (fun z => |firstMomentHeatKernel A G t' z y - firstMomentHeatKernel A G T x y -
        dot (gradient (fun x' => firstMomentHeatKernel A G T x' y) x) (z - x)| * |Pf z|))
    (hA : ∫ z, |firstMomentHeatKernel A G t' z y - firstMomentHeatKernel A G T x y -
        dot (gradient (fun x' => firstMomentHeatKernel A G T x' y) x) (z - x)| * |Pf z| ≤ KA)
    (hBi : ∀ k, Integrable (fun z => |φ k z - correctorHeatAverage (φ k) t' y| * wB z))
    (hBbi : ∀ k, Integrable (fun z => |φ k z - correctorHeatAverage (φ k) T y| * wBb z))
    (hB : ∀ k z, |kernelCoeffB A G y k t' z| * |Pf z| ≤ cB * wB z)
    (hBb : ∀ k z, |terminalCoeffB A G T x y k z| * |Pf z| ≤ cBb * wBb z) :
    Integrable (fun z => (twoScaleFirstMoment A G φ t' z y - terminalExpansion A G φ T x y z) * Pf z) ∧
      ∫ z, |(twoScaleFirstMoment A G φ t' z y - terminalExpansion A G φ T x y z) * Pf z| ≤
        KA + cB * (∑ k : Fin d, ∫ z, |φ k z - correctorHeatAverage (φ k) t' y| * wB z) +
          cBb * ∑ k : Fin d, ∫ z, |φ k z - correctorHeatAverage (φ k) T y| * wBb z := by
  set Af : Vec d → ℝ := fun z => firstMomentHeatKernel A G t' z y - firstMomentHeatKernel A G T x y -
    dot (gradient (fun x' => firstMomentHeatKernel A G T x' y) x) (z - x) with hAf
  set fB : Fin d → Vec d → ℝ := fun k z => |φ k z - correctorHeatAverage (φ k) t' y| * wB z
  set fBb : Fin d → Vec d → ℝ := fun k z => |φ k z - correctorHeatAverage (φ k) T y| * wBb z
  set F : Vec d → ℝ := fun z =>
    (twoScaleFirstMoment A G φ t' z y - terminalExpansion A G φ T x y z) * Pf z with hF
  set R : Vec d → ℝ := fun z => |Af z| * |Pf z| + cB * ∑ k, fB k z + cBb * ∑ k, fBb k z with hR
  have hdec : ∀ z, twoScaleFirstMoment A G φ t' z y - terminalExpansion A G φ T x y z =
      Af z + ∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) t' y) * kernelCoeffB A G y k t' z -
        ∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) T y) * terminalCoeffB A G T x y k z :=
    fun z => twoScale_sub_terminal_eq A G φ t' T x y z
  have hpt : ∀ z, |F z| ≤ R z := by
    intro z
    simp only [hF, hR, hdec z]
    rw [abs_mul]
    have hP0 := abs_nonneg (Pf z)
    have s1 : |∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) t' y) * kernelCoeffB A G y k t' z| *
        |Pf z| ≤ cB * ∑ k, fB k z := by
      rw [Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hP0).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, mul_assoc]
      calc |φ k z - correctorHeatAverage (φ k) t' y| * (|kernelCoeffB A G y k t' z| * |Pf z|)
          ≤ |φ k z - correctorHeatAverage (φ k) t' y| * (cB * wB z) :=
            mul_le_mul_of_nonneg_left (hB k z) (abs_nonneg _)
        _ = cB * fB k z := by simp only [fB]; ring
    have s2 : |∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) T y) * terminalCoeffB A G T x y k z| *
        |Pf z| ≤ cBb * ∑ k, fBb k z := by
      rw [Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hP0).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, mul_assoc]
      calc |φ k z - correctorHeatAverage (φ k) T y| * (|terminalCoeffB A G T x y k z| * |Pf z|)
          ≤ |φ k z - correctorHeatAverage (φ k) T y| * (cBb * wBb z) :=
            mul_le_mul_of_nonneg_left (hBb k z) (abs_nonneg _)
        _ = cBb * fBb k z := by simp only [fBb]; ring
    have t1 := abs_sub (Af z + ∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) t' y) *
      kernelCoeffB A G y k t' z) (∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) T y) *
        terminalCoeffB A G T x y k z)
    have t2 := abs_add_le (Af z) (∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) t' y) *
      kernelCoeffB A G y k t' z)
    have t3 := mul_le_mul_of_nonneg_right (t1.trans (add_le_add t2 le_rfl)) hP0
    nlinarith
  -- integrability
  have hfB : ∀ k, Integrable (fB k) := hBi
  have hfBb : ∀ k, Integrable (fBb k) := hBbi
  have hRi : Integrable R :=
    (hAi.add ((integrable_finsetSum _ fun k _ => hfB k).const_mul cB)).add
      ((integrable_finsetSum _ fun k _ => hfBb k).const_mul cBb)
  have hTc : ∀ k, Continuous (terminalCoeffB A G T x y k) := fun k => continuous_const
  have hKc : Continuous (fun z => twoScaleFirstMoment A G φ t' z y - terminalExpansion A G φ T x y z) := by
    have e : (fun z => twoScaleFirstMoment A G φ t' z y - terminalExpansion A G φ T x y z) =
        fun z => Af z + ∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) t' y) *
            kernelCoeffB A G y k t' z -
          ∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) T y) * terminalCoeffB A G T x y k z :=
      funext hdec
    rw [e]
    refine ((((hQc.sub continuous_const).sub (continuous_dot_sub_s2 _ x)).add
      (continuous_finsetSum _ fun k _ => ((hφc k).sub continuous_const).mul (hBc k))).sub
      (continuous_finsetSum _ fun k _ => ((hφc k).sub continuous_const).mul (hTc k)))
  have hFm : AEStronglyMeasurable F := hKc.aestronglyMeasurable.mul hPm
  have hFi : Integrable F :=
    hRi.mono' hFm (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hpt z)
  refine ⟨hFi, ?_⟩
  have hle : ∫ z, |F z| ≤ ∫ z, R z := integral_mono hFi.abs hRi hpt
  have i1 : Integrable (fun z => |Af z| * |Pf z|) := hAi
  have i2 : Integrable (fun z => cB * ∑ k, fB k z) :=
    (integrable_finsetSum _ fun k _ => hfB k).const_mul cB
  have i3 : Integrable (fun z => cBb * ∑ k, fBb k z) :=
    (integrable_finsetSum _ fun k _ => hfBb k).const_mul cBb
  have e1 : ∫ z, R z = (∫ z, (|Af z| * |Pf z| + cB * ∑ k, fB k z)) +
      ∫ z, cBb * ∑ k, fBb k z := integral_add (i1.add i2) i3
  have e2 : ∫ z, (|Af z| * |Pf z| + cB * ∑ k, fB k z) =
      (∫ z, |Af z| * |Pf z|) + ∫ z, cB * ∑ k, fB k z := integral_add i1 i2
  have e3 : ∫ z, cB * ∑ k, fB k z = cB * ∑ k, ∫ z, fB k z := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hfB k]
  have e4 : ∫ z, cBb * ∑ k, fBb k z = cBb * ∑ k, ∫ z, fBb k z := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hfBb k]
  rw [e1, e2, e3, e4] at hle
  have hA' : ∫ z, |Af z| * |Pf z| ≤ KA := hA
  calc ∫ z, |F z| ≤ (∫ z, |Af z| * |Pf z|) + cB * (∑ k, ∫ z, fB k z) +
        cBb * ∑ k, ∫ z, fBb k z := hle
    _ ≤ KA + cB * (∑ k, ∫ z, fB k z) + cBb * ∑ k, ∫ z, fBb k z := by linarith

/-! ## N8: the term `B` -/

/-- **N8, the term `B`** (AKM.txt 24080-24099; erratum L919-S2, R4: the printed second display with
"the semigroup property, together with Lemma A.4"): for `t′ ≥ 1`, `r > 0`, almost surely the
corrector factors of `B` against `Φ(t′/β, z − y)Γ(r/α)(z)` are integrable and
`∑_k ∫|φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)|Φ(t′/β, z − y)Γ(r/α)(z) dz ≤
O_s(C dimLog(1 + t′)Φ((r + t′)/α, x − y))`, `s = max σ 1` (`integral_9_95`, with `∂_{x_k}Q` in place of
`∂ₜ∂_{x_k}Q`; the factor `√t′|∂_{x_k}Q| ≤ CΦ(t′/β, z − y)` is applied in `step2_pointwise`). -/
theorem integral_B_le
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ (φ : (k : Fin d) → Corrector P (unitVector k)),
      (∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (x y : Vec d) (r t : ℝ), 0 < r → 1 ≤ t →
        (∀ᵐ a ∂P, ∀ k, Integrable (fun z => |(φ k).potential a z -
            correctorHeatAverage ((φ k).potential a) t y| *
              (phiShort β t (z - y) * greenGauss α r x z))) ∧
        AEOsBound P (fun a => ∑ k : Fin d, ∫ z, |(φ k).potential a z -
            correctorHeatAverage ((φ k).potential a) t y| *
              (phiShort β t (z - y) * greenGauss α r x z)) (max σ 1)
          (C * dimLog d (1 + t) * phiShort α (r + t) (x - y)) := by
  obtain ⟨C95, hC95, h95⟩ := integral_9_95 h427 hd hΛ hσ hα hαβ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨(d : ℝ) * C95, by positivity, fun P hP φ hφm hφc x y r t hr ht => ?_⟩
  have := hP.1
  have hk := fun k => h95 P hP φ hφm hφc k x y r t hr ht
  refine ⟨ae_all_iff.2 fun k => (hk k).1, ?_⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h := aeOsBound_finset_sum Finset.univ hne (le_max_right σ 1) fun k _ => (hk k).2
  refine h.mono_scale (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold phiShort
  rw [euclideanSq_sub_comm_93 y x]
  ring_nf

/-! ## N9: the term `B̄` (FILL F1) -/

/-- **N9, the term `B̄`** (erratum L919-S2, R5, FILL F1: no printed display covers `B̄`, whose factor is
`∂_{x_k}Q(T, x, y)`): for `0 < r ≤ 2`, `T ≥ 1`, almost surely the corrector factors of `B̄` against
`Γ(r/α)` are integrable and
`∑_k ∫|φ_{e_k}(z) − (φ_{e_k} ∗ Φ(T, ·))(y)|Γ(r/α)(z) dz ≤ O_s(C dimLog(1 + T)(1 + |x − y|/√T))`,
`s = max σ 1`: (9.94) at time `T` (`display_9_94`), Lemma A.4 in `z` (`aeOsBound_integral_abs_sub_mul`)
and `integral_one_add_div_greenGauss_le`. -/
theorem integral_Bbar_le
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ (φ : (k : Fin d) → Corrector P (unitVector k)),
      (∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (x y : Vec d) (r T : ℝ), 0 < r → r ≤ 2 → 1 ≤ T →
        (∀ᵐ a ∂P, ∀ k, Integrable (fun z => |(φ k).potential a z -
            correctorHeatAverage ((φ k).potential a) T y| * greenGauss α r x z)) ∧
        AEOsBound P (fun a => ∑ k : Fin d, ∫ z, |(φ k).potential a z -
            correctorHeatAverage ((φ k).potential a) T y| * greenGauss α r x z) (max σ 1)
          (C * dimLog d (1 + T) * (1 + euclideanNorm (x - y) / Real.sqrt T)) := by
  obtain ⟨M, hM, hb⟩ := display_9_94 h427 hd hΛ (le_max_right σ 1) (max_lt hσ.2 (by norm_num))
  set K2 := 2 * (1 + 8 / (α - α / 2)) * (4 * Real.pi / (α / 2)) ^ ((d : ℝ) / 2) with hK2
  have hαα : 0 < α - α / 2 := by linarith
  have hK20 : 0 < K2 := by rw [hK2]; positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨(d : ℝ) * (M * K2), by positivity, fun P hP φ hφm hφc x y r T hr hr2 hT => ?_⟩
  have := hP.1
  have hL := dimLog_one_add_pos (d := d) hT
  obtain ⟨hwi, hwle⟩ := integral_one_add_div_greenGauss_le (d := d) hα hr hr2 hT x y
  have hθw : Integrable (fun z => (M * dimLog d (1 + T) *
      (1 + euclideanNorm (z - y) / Real.sqrt T)) * greenGauss α r x z) :=
    (hwi.const_mul (M * dimLog d (1 + T))).congr (Eventually.of_forall fun z => by ring)
  have hk := fun k => aeOsBound_integral_abs_sub_mul (P := P)
    (f := fun a z => (φ k).potential a z) (hφm k)
    (h := fun a => correctorHeatAverage ((φ k).potential a) T y)
    (measurable_correctorHeatAverage (hφm k) T y)
    (w := greenGauss α r x)
    (θ := fun z => M * dimLog d (1 + T) * (1 + euclideanNorm (z - y) / Real.sqrt T))
    (continuous_greenGauss α r x).measurable (fun z => greenGauss_pos α hr x z)
    (measurable_const.mul (measurable_const.add
      ((Lemma915.continuous_euclideanNorm_915.comp
        (continuous_id.sub continuous_const)).measurable.div_const _)))
    (fun z => mul_pos (mul_pos hM hL) (add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
    hθw (le_max_right σ 1) (fun z => hb P hP φ hφm hφc k z y T hT)
  refine ⟨ae_all_iff.2 fun k => (hk k).1, ?_⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h := aeOsBound_finset_sum Finset.univ hne (le_max_right σ 1) fun k _ => (hk k).2
  refine h.mono_scale ?_
  have e : ∫ z, (M * dimLog d (1 + T) * (1 + euclideanNorm (z - y) / Real.sqrt T)) *
      greenGauss α r x z = M * dimLog d (1 + T) *
        ∫ z, (1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α r x z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e]
  calc (d : ℝ) * (M * dimLog d (1 + T) *
        ∫ z, (1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α r x z)
      ≤ (d : ℝ) * (M * dimLog d (1 + T) *
          ((1 + euclideanNorm (x - y) / Real.sqrt T) * K2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwle (by positivity)) hd0.le
    _ = _ := by ring

/-! ## The bound at one time and one coefficient field (deterministic) -/

/-- **The bound at one time, deterministic part** (erratum L919-S2, R2-R5): with
`β = (α + Λ⁻¹)/2`, there are `K_A, c₀` such that for every Green function datum, every coefficient
field `a` (with `m(·, y)` differentiable), continuous `f_k`, `1 ≤ t′`, `0 < r ≤ 2`, `T = t′ + r`, if the
corrector factors of `B` and `B̄` are integrable, then `(K(t′, ·, y) − K̄)P(r, x, ·)` is integrable and
`∫|(K − K̄)P(r, x, ·)| ≤ K_A T^{−1/2}Φ(T/α, x − y)
  + c₀(t′)^{−1/2} ∑_k ∫|f_k − (f_k ∗ Φ(t′, ·))(y)|Φ(t′/β, · − y)Γ(r/α)
  + c₀T^{−1/2}Φ(T/β, x − y) ∑_k ∫|f_k − (f_k ∗ Φ(T, ·))(y)|Γ(r/α)`:
`integral_step2_le` with `integral_A_le` ((9.90), (9.70) at `β`, Nash–Aronson at `β′ = (β + Λ⁻¹)/2`),
and (9.70) for `∂_{x_k}Q(t′, z, y)` and `∂_{x_k}Q(T, x, y)`. -/
theorem step2_det (h914 : lemma_9_14_statement) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hE1 : propositionE1_statement d Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ KAp c₀ : ℝ, 0 < KAp ∧ 0 < c₀ ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ (a : CoefficientField d Λ) (f : Fin d → Vec d → ℝ) (x y : Vec d) (t' r : ℝ),
        (∀ τ, 0 < τ → DifferentiableAt ℝ (fun τ' => greenFirstMoment (G a) τ' y) τ) →
        (∀ k, Continuous (f k)) → 1 ≤ t' → 0 < r → r ≤ 2 →
        (∀ k, Integrable (fun z => |f k z - correctorHeatAverage (f k) t' y| *
          (phiShort ((α + Λ⁻¹) / 2) t' (z - y) * greenGauss α r x z))) →
        (∀ k, Integrable (fun z => |f k z - correctorHeatAverage (f k) (t' + r) y| *
          greenGauss α r x z)) →
        Integrable (fun z => (twoScaleFirstMoment (homogenizedMatrix P) (G a) f t' z y -
            terminalExpansion (homogenizedMatrix P) (G a) f (t' + r) x y z) * G a r x z) ∧
          ∫ z, |(twoScaleFirstMoment (homogenizedMatrix P) (G a) f t' z y -
            terminalExpansion (homogenizedMatrix P) (G a) f (t' + r) x y z) * G a r x z| ≤
          KAp * ((Real.sqrt (t' + r))⁻¹ * phiShort α (t' + r) (x - y)) +
            c₀ * (Real.sqrt t')⁻¹ * (∑ k : Fin d, ∫ z, |f k z - correctorHeatAverage (f k) t' y| *
              (phiShort ((α + Λ⁻¹) / 2) t' (z - y) * greenGauss α r x z)) +
            c₀ * (Real.sqrt (t' + r))⁻¹ * phiShort ((α + Λ⁻¹) / 2) (t' + r) (x - y) *
              ∑ k : Fin d, ∫ z, |f k z - correctorHeatAverage (f k) (t' + r) y| *
                greenGauss α r x z := by
  set β := (α + Λ⁻¹) / 2 with hβdef
  set β' := (β + Λ⁻¹) / 2 with hβ'def
  have hα0 : 0 < α := hα.1
  have hαβ : α < β := by rw [hβdef]; linarith [hα.2]
  have hβΛ : β < Λ⁻¹ := by rw [hβdef]; linarith [hα.2]
  have hββ' : β < β' := by rw [hβ'def]; linarith
  have hβ'Λ : β' < Λ⁻¹ := by rw [hβ'def]; linarith
  have hβ0 : 0 < β := hα0.trans hαβ
  have hβ'0 : 0 < β' := hβ0.trans hββ'
  obtain ⟨C9, hC90, hC9⟩ := display_9_90_Q h914 hd hΛ ⟨hβ0, hβΛ⟩
  obtain ⟨C7, hC7⟩ := estimate_9_70_of_lemma_9_14 h914 d hd Λ hΛ β ⟨hβ0, hβΛ⟩
  obtain ⟨CNa, hCNa0, hCNa⟩ := abs_green_le_greenGauss hE1 hα
  obtain ⟨CNb, hCNb0, hCNb⟩ := abs_green_le_greenGauss hE1 ⟨hβ'0, hβ'Λ⟩
  set C₀ := C9 + |C7| + 1 with hC₀
  have hC₀0 : 0 < C₀ := by rw [hC₀]; positivity
  have hC9C₀ : C9 ≤ C₀ := by rw [hC₀]; linarith [abs_nonneg C7]
  have hC7C₀ : C7 ≤ C₀ := by rw [hC₀]; linarith [le_abs_self C7]
  set CA' := CNa + 1 with hCA'
  have hCA'0 : 0 < CA' := by rw [hCA']; linarith
  set KAp := max (constA d α β β' C₀ CNb) 0 + 1 with hKAp
  have hKAp0 : 0 < KAp := by rw [hKAp]; linarith [le_max_right (constA d α β β' C₀ CNb) 0]
  have hKAc : constA d α β β' C₀ CNb ≤ KAp := by
    rw [hKAp]; linarith [le_max_left (constA d α β β' C₀ CNb) 0]
  refine ⟨KAp, C₀ * CA', hKAp0, by positivity,
    fun P G DxG DyG hG a f x y t' r hm hc ht' hr hr2 h8 h9 => ?_⟩
  have := hG.law.1
  set A := homogenizedMatrix P with hAdef
  set T := t' + r with hTdef
  have ht'0 : 0 < t' := by linarith
  have hT0 : 0 < T := by rw [hTdef]; linarith
  have hst : 0 < Real.sqrt t' := Real.sqrt_pos.2 ht'0
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  set iT := (Real.sqrt T)⁻¹ with hiT
  have hiT0 : 0 < iT := inv_pos.2 hsT
  set Φα := phiShort α T (x - y) with hΦα
  set Φβ := phiShort β T (x - y) with hΦβ
  have hΦα0 : 0 < Φα := phiShort_pos α hT0 _
  have hΦβ0 : 0 < Φβ := phiShort_pos β hT0 _
  set cB := C₀ * CA' * (Real.sqrt t')⁻¹ with hcB
  set cBb := C₀ * CA' * iT * Φβ with hcBb
  set KA := KAp * (iT * Φα) with hKA
  set Qf : ℝ → Vec d → ℝ := fun τ w => firstMomentHeatKernel A (G a) τ w y with hQf
  have hQcd : ∀ τ, 0 < τ → ContDiff ℝ (⊤ : ℕ∞) (Qf τ) := fun τ hτ => by
    have e : Qf τ = combFun (qCoeff (G a) y) (qFun A) y τ :=
      funext fun x' => firstMomentHeatKernel_eq_combFun A (G a) τ x' y
    rw [e]
    exact contDiff_combFun (contDiffOn_qFun A) hτ y
  have hdiff : ∀ τ ∈ Icc t' T, ∀ w, DifferentiableAt ℝ (fun τ' => Qf τ' w) τ := by
    intro τ hτ w
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have e : (fun τ' => Qf τ' w) = fun τ' => combFun (qCoeff (G a) y) (qFun A) y τ' w :=
      funext fun τ' => firstMomentHeatKernel_eq_combFun A (G a) τ' w y
    rw [e]
    exact (hasDerivAt_combFun_time (c' := qCoeffTime (G a) y) (contDiffOn_qFun A) hτ0
      (fun l => hasDerivAt_qCoeff hm hτ0 l) y w).differentiableAt
  have hsmooth : ContDiff ℝ 2 (Qf T) := (hQcd T hT0).of_le
    (WithTop.coe_le_coe.2 le_top)
  have hcont : Continuous (Qf t') := (hQcd t' ht'0).continuous
  have h90 : ∀ τ ∈ Icc t' T, ∀ w, τ * |deriv (fun τ' => Qf τ' w) τ| +
      τ * hessianNorm (Qf τ) w ≤ C₀ * phiShort β τ (w - y) := by
    intro τ hτ w
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have h : τ * |deriv (fun τ' => Qf τ' w) τ| + τ * hessianNorm (Qf τ) w ≤
        C9 * phiShort β τ (w - y) := (hC9 P G DxG DyG hG a τ hτ0 y w).1
    exact h.trans (mul_le_mul_of_nonneg_right hC9C₀ (phiShort_nonneg β hτ0 _))
  have h70 : ∀ τ ∈ Icc t' T, ∀ w, |Qf τ w| + Real.sqrt τ * euclideanNorm (gradient (Qf τ) w) ≤
      C₀ * phiShort β τ (w - y) := by
    intro τ hτ w
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have h : τ * |deriv (fun τ' => Qf τ' w) τ| + τ * hessianNorm (Qf τ) w +
        Real.sqrt τ * euclideanNorm (gradient (Qf τ) w) + |Qf τ w| ≤
        C7 * τ ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (w - y) / (4 * τ)) :=
      hC7 P G DxG DyG hG a τ hτ0 w y
    have e : C7 * τ ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (w - y) / (4 * τ)) =
        C7 * phiShort β τ (w - y) := by unfold phiShort; ring
    have h2 : C7 * phiShort β τ (w - y) ≤ C₀ * phiShort β τ (w - y) :=
      mul_le_mul_of_nonneg_right hC7C₀ (phiShort_nonneg β hτ0 _)
    have hh0 : 0 ≤ hessianNorm (Qf τ) w := Real.sqrt_nonneg _
    have h3 := mul_nonneg hτ0.le hh0
    have h4 := mul_nonneg hτ0.le (abs_nonneg (deriv (fun τ' => Qf τ' w) τ))
    linarith
  have hPm : AEStronglyMeasurable (G a r x) :=
    (SemigroupRegularity.integrable_green_snd (hG.family.green a) hr x).aestronglyMeasurable
  have hPb : ∀ z, |G a r x z| ≤ CNb * greenGauss β' r x z :=
    fun z => hCNb a (G a) (DxG a) (DyG a) (hG.family.green a) r hr x z
  have hGa : ∀ z, |G a r x z| ≤ CA' * greenGauss α r x z := fun z =>
    (hCNa a (G a) (DxG a) (DyG a) (hG.family.green a) r hr x z).trans
      (mul_le_mul_of_nonneg_right (by rw [hCA']; linarith) (greenGauss_pos α hr x z).le)
  obtain ⟨hAi, hA⟩ := integral_A_le hα0 hαβ hββ' hC₀0.le hCNb0 Qf (G a r x) x y ht' hr hr2
    hdiff hsmooth hcont h90 h70 hPm hPb
  have hA' : ∫ z, |Qf t' z - Qf T x - dot (gradient (Qf T) x) (z - x)| * |G a r x z| ≤ KA :=
    hA.trans (mul_le_mul_of_nonneg_right hKAc (by positivity))
  have hBc : ∀ k, Continuous (kernelCoeffB A (G a) y k t') := fun k => by
    rw [funext (kernelCoeffB_eq_combFun A (G a) y k ht'0)]
    exact (contDiff_combFun (fun l => contDiffOn_sliceD (contDiffOn_qFun A l) k) ht'0 y).continuous
  have hB : ∀ k z, |kernelCoeffB A (G a) y k t' z| * |G a r x z| ≤
      cB * (phiShort β t' (z - y) * greenGauss α r x z) := by
    intro k z
    have h1 : Real.sqrt t' * |kernelCoeffB A (G a) y k t' z| ≤ C9 * phiShort β t' (z - y) :=
      ((hC9 P G DxG DyG hG a t' ht'0 y z).2 k).1
    have hφ := phiShort_nonneg β ht'0 (z - y)
    have h2 : |kernelCoeffB A (G a) y k t' z| ≤ (Real.sqrt t')⁻¹ * (C₀ * phiShort β t' (z - y)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hst, mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_right hC9C₀ hφ)
    calc |kernelCoeffB A (G a) y k t' z| * |G a r x z|
        ≤ ((Real.sqrt t')⁻¹ * (C₀ * phiShort β t' (z - y))) * (CA' * greenGauss α r x z) :=
          mul_le_mul h2 (hGa z) (abs_nonneg _) (by positivity)
      _ = cB * (phiShort β t' (z - y) * greenGauss α r x z) := by rw [hcB]; ring
  have hBb : ∀ k z, |terminalCoeffB A (G a) T x y k z| * |G a r x z| ≤
      cBb * greenGauss α r x z := by
    intro k z
    have h1 : Real.sqrt T * |kernelCoeffB A (G a) y k T x| ≤ C9 * phiShort β T (x - y) :=
      ((hC9 P G DxG DyG hG a T hT0 y x).2 k).1
    have h2 : |kernelCoeffB A (G a) y k T x| ≤ iT * (C₀ * Φβ) := by
      rw [hiT, ← div_eq_inv_mul, le_div_iff₀ hsT, mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_right hC9C₀ hΦβ0.le)
    show |kernelCoeffB A (G a) y k T x| * |G a r x z| ≤ cBb * greenGauss α r x z
    calc |kernelCoeffB A (G a) y k T x| * |G a r x z|
        ≤ (iT * (C₀ * Φβ)) * (CA' * greenGauss α r x z) :=
          mul_le_mul h2 (hGa z) (abs_nonneg _) (by positivity)
      _ = cBb * greenGauss α r x z := by rw [hcBb]; ring
  exact integral_step2_le (A := A) (G := G a) (φ := f)
    (wB := fun z => phiShort β t' (z - y) * greenGauss α r x z) (wBb := greenGauss α r x)
    hc hcont hBc hPm hAi hA' h8 h9 hB hBb

/-! ## N10: the bound at one time -/

/-- **N10, the bound (S2-P) at one time** (ROUTE DEVIATION (erratum L919-S2), R6): for `1 ≤ t′`,
`0 < r ≤ 2`, `T = t′ + r`, there is `X` with, almost surely (where `m(·, y)` is differentiable),
`(K(t′, ·, y) − K̄)P(r, x, ·)` integrable and
`∫|(K(t′, z, y) − K̄(z))P(r, x, z)| dz ≤ X`, and `X ≤ O_σ(C dimLog(1 + T)T^{−1/2}Φ(T/α, x − y))`:
the decomposition `K − K̄ = A + B − B̄` (`integral_step2_le`), `A` by the near/far split
(`integral_A_le`, deterministic, with (9.90) and (9.70) at `β = (α + Λ⁻¹)/2` and the Nash–Aronson
bound at `β′ = (β + Λ⁻¹)/2`), `B` by (9.70) and N8, `B̄` by (9.70) at `(T, x)` and N9. The `s < 2`
branch of L919-tau uses the variant `step2_pointwise_short` (`Lemma919Short.lean`). -/
theorem step2_pointwise (h914 : lemma_9_14_statement)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (x y : Vec d) (t' r : ℝ), 1 ≤ t' → 0 < r → r ≤ 2 →
        ∃ X : CoefficientField d Λ → ℝ,
          (∀ᵐ a ∂P, (∀ τ, 0 < τ → DifferentiableAt ℝ (fun τ' => greenFirstMoment (G a) τ' y) τ) →
            Integrable (fun z => (twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) t' z y -
              terminalExpansion (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
                (t' + r) x y z) * G a r x z) ∧
            ∫ z, |(twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) t' z y -
              terminalExpansion (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
                (t' + r) x y z) * G a r x z| ≤ X a) ∧
          AEOsBound P X σ (C * dimLog d (1 + (t' + r)) * (t' + r) ^ (-(1 / 2 : ℝ)) *
            (t' + r) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t' + r)))) := by
  -- the exponents
  set s := max σ 1 with hsdef
  have hs1 : 1 ≤ s := le_max_right _ _
  have hs0 : 0 < s := by linarith
  set β := (α + Λ⁻¹) / 2 with hβdef
  have hα0 : 0 < α := hα.1
  have hαβ : α < β := by rw [hβdef]; linarith [hα.2]
  -- the inputs
  obtain ⟨KAp, c₀, hKAp0, hc₀, hdet⟩ := step2_det h914 hd hΛ hE1 hα
  obtain ⟨CB, hCB0, hB8⟩ := integral_B_le h427 hd hΛ hσ hα0 hαβ
  obtain ⟨CBb, hCBb0, hB9⟩ := integral_Bbar_le h427 hd hΛ hσ hα0
  -- the constants
  set lg := Real.log 2 ^ s⁻¹ with hlg
  have hlg0 : 0 < lg := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set l₀ := Real.sqrt (Real.log 2) with hl₀
  have hl₀0 : 0 < l₀ := Real.sqrt_pos.2 (Real.log_pos one_lt_two)
  set mx := max 2 (β - α)⁻¹ with hmx
  have hmx0 : 0 < mx := lt_max_of_lt_left two_pos
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  set κ := (2 * Real.exp 1 - 1) ^ σ⁻¹ with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  set Ctot := KAp / lg / l₀ + c₀ * Real.sqrt 3 * CB + c₀ * CBb * mx with hCtot
  refine ⟨κ * Ctot, fun P G DxG DyG φ hG hφm hφc x y t' r ht' hr hr2 => ?_⟩
  have := hG.law.1
  set A := homogenizedMatrix P with hAdef
  set T := t' + r with hTdef
  have ht'0 : 0 < t' := by linarith
  have hT1 : 1 ≤ T := by rw [hTdef]; linarith
  have hT0 : 0 < T := by linarith
  have hrt : r + t' = T := by rw [hTdef]; ring
  set L := dimLog d (1 + T) with hLdef
  have hL : 0 < L := dimLog_one_add_pos hT1
  have hlL : l₀ ≤ L := sqrt_log_two_le_dimLog hT1
  have hLt : dimLog d (1 + t') ≤ L :=
    Induction973.dimLog_mono (by linarith) (by rw [hTdef]; linarith)
  have hLt0 : 0 < dimLog d (1 + t') := dimLog_one_add_pos ht'
  have hst : 0 < Real.sqrt t' := Real.sqrt_pos.2 ht'0
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  set iT := (Real.sqrt T)⁻¹ with hiT
  have hiT0 : 0 < iT := inv_pos.2 hsT
  have hsq : (Real.sqrt t')⁻¹ ≤ Real.sqrt 3 * iT := by
    have h1 : Real.sqrt T ≤ Real.sqrt 3 * Real.sqrt t' := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by rw [hTdef]; linarith)
    rw [hiT, ← div_eq_mul_inv, le_div_iff₀ hsT, inv_mul_le_iff₀ hst]
    linarith
  set Φα := phiShort α T (x - y) with hΦα
  set Φβ := phiShort β T (x - y) with hΦβ
  have hΦα0 : 0 < Φα := phiShort_pos α hT0 _
  have hΦβ0 : 0 < Φβ := phiShort_pos β hT0 _
  set cB := c₀ * (Real.sqrt t')⁻¹ with hcB
  have hcB0 : 0 < cB := by rw [hcB]; positivity
  set cBb := c₀ * iT * Φβ with hcBb
  have hcBb0 : 0 < cBb := by rw [hcBb]; positivity
  set KA := KAp * (iT * Φα) with hKA
  have hKA0 : 0 < KA := by rw [hKA]; positivity
  obtain ⟨hB8ae, hB8os⟩ := hB8 P hG.law φ hφm hφc x y r t' hr ht'
  obtain ⟨hB9ae, hB9os⟩ := hB9 P hG.law φ hφm hφc x y r T hr hr2 hT1
  rw [hrt] at hB8os
  refine ⟨fun a => KA + cB * (∑ k : Fin d, ∫ z, |(φ k).potential a z -
      correctorHeatAverage ((φ k).potential a) t' y| *
        (phiShort β t' (z - y) * greenGauss α r x z)) +
    cBb * ∑ k : Fin d, ∫ z, |(φ k).potential a z -
      correctorHeatAverage ((φ k).potential a) T y| * greenGauss α r x z, ?_, ?_⟩
  · -- the pathwise bound
    filter_upwards [hB8ae, hB9ae, ae_all_iff.2 hφc] with a h8 h9 hc hm
    exact hdet P G DxG DyG hG a (fun k => (φ k).potential a) x y t' r hm hc ht' hr hr2 h8 h9
  · -- the stochastic bound
    have bA : AEOsBound P (fun _ => KA) s (KA / lg) :=
      (osBound_of_le_const measurable_const hs0 hKA0
        (Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq
        (Eventually.of_forall fun _ => rfl)
    have bB := hB8os.const_mul hcB0
    have bBb := hB9os.const_mul hcBb0
    have htot := ((bA.add bB hs1).add bBb hs1).mono_exponent hσ.1 (le_max_left σ 1)
    refine htot.mono_scale ?_
    have t1 : KA / lg ≤ KAp / lg / l₀ * L * iT * Φα := by
      have h1 : 1 ≤ L / l₀ := (one_le_div hl₀0).2 hlL
      have h0 : 0 ≤ KAp / lg * iT * Φα := by positivity
      calc KA / lg = KAp / lg * iT * Φα * 1 := by rw [hKA]; ring
        _ ≤ KAp / lg * iT * Φα * (L / l₀) := mul_le_mul_of_nonneg_left h1 h0
        _ = _ := by field_simp
    have t2 : cB * (CB * dimLog d (1 + t') * Φα) ≤ c₀ * Real.sqrt 3 * CB * L * iT * Φα := by
      calc cB * (CB * dimLog d (1 + t') * Φα)
          = c₀ * CB * Φα * ((Real.sqrt t')⁻¹ * dimLog d (1 + t')) := by rw [hcB]; ring
        _ ≤ c₀ * CB * Φα * ((Real.sqrt 3 * iT) * L) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq hLt hLt0.le (by positivity)) (by positivity)
        _ = _ := by ring
    have t3 : cBb * (CBb * L * (1 + euclideanNorm (x - y) / Real.sqrt T)) ≤
        c₀ * CBb * mx * L * iT * Φα := by
      have h := one_add_mul_phiShort_le (d := d) hαβ hT0 (x - y)
      calc cBb * (CBb * L * (1 + euclideanNorm (x - y) / Real.sqrt T))
          = c₀ * CBb * L * iT *
              ((1 + euclideanNorm (x - y) / Real.sqrt T) * Φβ) := by rw [hcBb]; ring
        _ ≤ c₀ * CBb * L * iT * (mx * Φα) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    have hθ : KA / lg + cB * (CB * dimLog d (1 + t') * Φα) +
        cBb * (CBb * L * (1 + euclideanNorm (x - y) / Real.sqrt T)) ≤ Ctot * L * iT * Φα := by
      have t5 : Ctot * L * iT * Φα = KAp / lg / l₀ * L * iT * Φα +
          c₀ * Real.sqrt 3 * CB * L * iT * Φα + c₀ * CBb * mx * L * iT * Φα := by
        rw [hCtot]; ring
      linarith
    have eT : T ^ (-(1 / 2 : ℝ)) = iT := by
      rw [hiT, Real.rpow_neg hT0.le, ← Real.sqrt_eq_rpow]
    calc κ * (KA / lg + cB * (CB * dimLog d (1 + t') * Φα) +
          cBb * (CBb * L * (1 + euclideanNorm (x - y) / Real.sqrt T)))
        ≤ κ * (Ctot * L * iT * Φα) := mul_le_mul_of_nonneg_left hθ hκ0.le
      _ = κ * Ctot * L * T ^ (-(1 / 2 : ℝ)) * T ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by
          rw [eT, hΦα]; unfold phiShort; ring

end Lemma919

end QSH
