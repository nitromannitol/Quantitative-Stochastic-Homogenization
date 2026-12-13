import QuantitativeStochasticHomogenization.AppD.LaplacianLiftStatement
import QuantitativeStochasticHomogenization.AppD.HeatFlowRepresentation
import QuantitativeStochasticHomogenization.AppD.LaplacianExpansion
import QuantitativeStochasticHomogenization.AppD.HeatFlowLp
import QuantitativeStochasticHomogenization.AppD.LiftingObservationInteger
import QuantitativeStochasticHomogenization.AppD.MarcinkiewiczInterpolation
import QuantitativeStochasticHomogenization.AppC.GehringIntegration

/-!
# Appendix D: Proposition D.1 (`α ∉ ℕ`), the second inequality of (D.2), from (D.25) corrected

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, proof of Proposition D.1, Step 2 (AKM.txt 29967-29991), with (D.25) in the form
corrected by ERRATUM E-D.25 (lc-chk2): `u = (1 − Δ)^M F`, `‖F‖_{W^{2M−α,p}} ≤ C ‖u‖_{W^{−α,p}}`
(the named input `besselLift_statement`).

* `distribHeatFlow_eq_of_besselLift`: the heat flow of the lift (Filled gap d2u F1).
* `exists_lintegral_kconv_top_le`: the term `j = M`, the printed display ((D.4)).
* `exists_lintegral_kconv_low_le`: the terms `j < M` added by ERRATUM E-D.25.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `K ∗ (c F) = c (K ∗ F)`. -/
theorem kconv_const_mul (K F : Vec d → ℝ) (c : ℝ) (x : Vec d) :
    kconv K (fun y => c * F y) x = c * kconv K F x := by
  rw [kconv_apply, kconv_apply, ← integral_const_mul]
  congr 1
  funext y
  ring

/-- **The heat flow of the lift.**
Filled gap (d2u F1, as d1u F2; FILL ROUTE check lc-chk2 d2u: SOUND): the print identifies
`u ∗ Φ(t, ·)` with the heat flow of the lift without proof (AKM.txt 29980-29982). With the
corrected lift of ERRATUM E-D.25, `u = (1 − Δ)^M F`, we prove
`u ∗ Φ(t, ·) = Σ_{j ≤ M} (M choose j)(−1)^j Δ^jΦ(t, ·) ∗ F`: `Δ^j` is expanded into words
`∂_{w₁}∂_{w₁}⋯∂_{w_j}∂_{w_j}` (`iterLaplacian_eq_sum`), and the pairing with `Φ(t, x − ·)` is
extended from `C_c^∞` by cutoffs (`distribHeatFlow_eq_of_representation`). -/
theorem distribHeatFlow_eq_of_besselLift {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    (M : ℕ) {F : Vec d → ℝ} (hF : MemLp F (ENNReal.ofReal p) volume)
    (hlift : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, F x * ∑ j ∈ Finset.range (M + 1),
          (M.choose j : ℝ) * (-1) ^ j * iterLaplacian j g x =
        distribPairing S f g)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    distribHeatFlow S f t x = ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * (-1) ^ j *
      ∑ w : Fin j → Fin d, kconv (heatKernelDeriv t (doubledList w)) F x := by
  set ι := Σ j : Fin (M + 1), (Fin j → Fin d)
  set e := Fintype.equivFin ι
  set c : ℕ → ℝ := fun j => (M.choose j : ℝ) * (-1) ^ j with hc
  set ℓ : Fin (Fintype.card ι) → List (Fin d) := fun i => doubledList (e.symm i).2
  set Fi : Fin (Fintype.card ι) → Vec d → ℝ := fun i y => c (e.symm i).1 * F y
  have hFi : ∀ i, MemLp (Fi i) (ENNReal.ofReal p) volume := fun i => hF.const_mul _
  have hrep : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      distribPairing S f g = ∑ i, ∫ y, Fi i y * (ℓ i).foldr coordinateDerivative g y := by
    intro g hg hcg
    have hint : ∀ (j : ℕ) (w : Fin j → Fin d), Integrable fun y =>
        c j * F y * (doubledList w).foldr coordinateDerivative g y := fun j w => by
      obtain ⟨hs, hcs⟩ := foldr_coordinateDerivative_smooth hg hcg (doubledList w)
      simp_rw [mul_assoc]
      exact (integrable_mul_of_memLp_of_test hp.le hF hs.continuous hcs).const_mul _
    rw [← hlift g hg hcg]
    have hpt : ∀ y, F y * ∑ j ∈ Finset.range (M + 1),
          (M.choose j : ℝ) * (-1) ^ j * iterLaplacian j g y =
        ∑ j : Fin (M + 1), ∑ w : Fin j → Fin d,
          c j * F y * (doubledList w).foldr coordinateDerivative g y := by
      intro y
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iterLaplacian_eq_sum hg, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hc]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun (j : Fin (M + 1)) _ =>
      integrable_finsetSum Finset.univ fun w _ => hint (j : ℕ) w]
    refine (Finset.sum_congr rfl fun (j : Fin (M + 1)) _ =>
      integral_finsetSum Finset.univ fun w _ => hint (j : ℕ) w).trans ?_
    rw [← Fintype.sum_sigma (fun σ : ι =>
      ∫ y, c σ.1 * F y * (doubledList σ.2).foldr coordinateDerivative g y)]
    exact (e.symm.sum_comp _).symm
  rw [distribHeatFlow_eq_of_representation hp hf ℓ hFi hrep ht x]
  have hterm : ∀ σ : ι, (-1) ^ (doubledList σ.2).length *
      kconv (heatKernelDeriv t (doubledList σ.2)) (fun y => c σ.1 * F y) x =
        c σ.1 * kconv (heatKernelDeriv t (doubledList σ.2)) F x := by
    intro σ
    rw [kconv_const_mul, length_doubledList, pow_mul, neg_one_sq, one_pow, one_mul]
  calc ∑ i, (-1) ^ (ℓ i).length * kconv (heatKernelDeriv t (ℓ i)) (Fi i) x
      = ∑ σ : ι, (-1) ^ (doubledList σ.2).length *
          kconv (heatKernelDeriv t (doubledList σ.2)) (fun y => c σ.1 * F y) x :=
        e.symm.sum_comp (fun σ : ι => (-1) ^ (doubledList σ.2).length *
          kconv (heatKernelDeriv t (doubledList σ.2)) (fun y => c σ.1 * F y) x)
    _ = ∑ j : Fin (M + 1), c j *
          ∑ w : Fin j → Fin d, kconv (heatKernelDeriv t (doubledList w)) F x := by
        simp_rw [hterm]
        rw [Fintype.sum_sigma]
        simp_rw [Finset.mul_sum]
    _ = _ := Fin.sum_univ_eq_sum_range (fun j => c j *
          ∑ w : Fin j → Fin d, kconv (heatKernelDeriv t (doubledList w)) F x) (M + 1)

/-- The bound `|u ∗ Φ(t, ·)| ≤ Σ_{j ≤ M} (M choose j) Σ_{|w| = j} |∂_{ww}Φ(t, ·) ∗ F|` from
`distribHeatFlow_eq_of_besselLift`. -/
theorem abs_distribHeatFlow_le_of_besselLift {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    (M : ℕ) {F : Vec d → ℝ} (hF : MemLp F (ENNReal.ofReal p) volume)
    (hlift : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, F x * ∑ j ∈ Finset.range (M + 1),
          (M.choose j : ℝ) * (-1) ^ j * iterLaplacian j g x =
        distribPairing S f g)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    |distribHeatFlow S f t x| ≤ ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) *
      ∑ w : Fin j → Fin d, |kconv (heatKernelDeriv t (doubledList w)) F x| := by
  rw [distribHeatFlow_eq_of_besselLift hp hf M hF hlift ht x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- **The term `j = M`** (AKM.txt 29980-29991, (D.4) with `k > n + γ`, `propositionD2_fractional`):
for `F ∈ W^{n+γ,p}(ℝ^d)` and `|l| = k`,
`∫_0^1 t^{p(k − (n+γ))/2} ‖∂_l Φ(t, ·) ∗ F‖_{L^p}^p dt/t ≤ (C ‖F‖_{W^{n+γ,p}})^p`. -/
theorem exists_lintegral_kconv_top_le (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {k : ℕ}
    (hk : n < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 1 < p → ∀ (F : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp p n F G → ∀ l : List (Fin d), l.length = k →
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * (k - (n + γ)) / 2) / t) *
            ∫⁻ x, ‖kconv (heatKernelDeriv t l) F x‖ₑ ^ p ≤
          (ENNReal.ofReal C * fractionalSobolevFamilyNorm n γ p G) ^ p := by
  obtain ⟨C, hC, hD2⟩ := propositionD2_fractional (d := d) n hγ hγ1 hk
  refine ⟨C, hC, fun p hp F G hS l hl => ?_⟩
  have hp0 : 0 < p := by linarith
  set X := ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * (k - (n + γ)) / 2) / t) *
    ∫⁻ x, ‖kconv (heatKernelDeriv t l) F x‖ₑ ^ p
  have hX : X ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p * (k - (n + γ)) / 2) / t) *
      ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq k t F x)) ^ p := by
    refine (setLIntegral_mono' measurableSet_Ioc fun t _ => mul_le_mul' le_rfl
      (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hp0.le)).trans
      (lintegral_mono_set Ioc_subset_Ioi_self)
    rw [Real.enorm_eq_ofReal_abs, ← Real.sqrt_sq_eq_abs, ← hl]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (sq_kconv_heatKernelDeriv_le_heatGradSq t F l x))
  have hroot : X ^ (1 / p) ≤ ENNReal.ofReal C * fractionalSobolevFamilyNorm n γ p G :=
    (ENNReal.rpow_le_rpow hX (by positivity)).trans ((hD2 p hp F G hS).trans
      (mul_le_mul' le_rfl le_add_self))
  calc X = (X ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow hroot hp0.le

/-- `∫_0^1 t^{ε − 1} dt = 1/ε`. -/
theorem lintegral_Ioc_zero_one_rpow {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (ε - 1)) = ENNReal.ofReal (1 / ε) := by
  have h := ofReal_mul_lintegral_Ioc_rpow hε zero_le_one
  rw [Real.one_rpow, ENNReal.ofReal_one] at h
  rw [ENNReal.ofReal_div_of_pos hε, ENNReal.ofReal_one,
    ENNReal.eq_div_iff (by simpa using hε) ENNReal.ofReal_ne_top]
  exact h

/-- **The terms `j < M`.** Lower terms `j < M` of ERRATUM E-D.25 (lc-chk2; not in the print): for
`|w| = j` with `2j < α`, `(∫_0^1 (t^{α/2}‖∂_{ww}Φ(t, ·) ∗ F‖_{L^p})^p dt/t)^{1/p} ≤ C ‖F‖_{L^p}`.
Stated for a word `l` with `|l| < a`: Young's inequality and `‖∂_l Φ(t, ·)‖_{L¹} = c t^{−|l|/2}`
give the integrand `c^p t^{p(a − |l|)/2 − 1} ‖F‖_{L^p}^p`, integrable on `(0, 1]`. -/
theorem exists_lintegral_kconv_low_le {p a : ℝ} (hp : 1 < p) (l : List (Fin d))
    (hl : (l.length : ℝ) < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → ℝ, MemLp F (ENNReal.ofReal p) volume →
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * a / 2) / t) *
          ∫⁻ x, ‖kconv (heatKernelDeriv t l) F x‖ₑ ^ p ≤
        (ENNReal.ofReal C * eLpNorm F (ENNReal.ofReal p) volume) ^ p := by
  have hp0 : 0 < p := by linarith
  set L : ℝ := (l.length : ℝ)
  set c : ℝ := ∏ i, heatDerivConst (countIndex l.get i).val
  set ε : ℝ := p * (a - L) / 2
  have hε : 0 < ε := by
    have : 0 < a - L := by linarith
    positivity
  refine ⟨|c| * (1 / ε) ^ (1 / p), by positivity, fun F hF => ?_⟩
  have hK1 : ∀ t : ℝ, 0 < t → ∫⁻ z, ‖heatKernelDeriv t l z‖ₑ = ENNReal.ofReal (c * t ^ (-L / 2)) :=
    fun t ht => by
      have h := lintegral_enorm_heatKernelDeriv (d := d) ht l.get
      rwa [List.ofFn_get] at h
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * a / 2) / t) *
      ∫⁻ x, ‖kconv (heatKernelDeriv t l) F x‖ₑ ^ p ≤
        ENNReal.ofReal (|c| ^ p) * eLpNorm F (ENNReal.ofReal p) volume ^ p *
          ENNReal.ofReal (t ^ (ε - 1)) := by
    intro t ht
    have ht0 := ht.1
    obtain ⟨hm, hY⟩ := memLp_kconv_of_memLp hp (integrable_heatKernelDeriv ht0 l)
      (continuous_heatKernelDeriv t l).measurable hF
    rw [← eLpNorm_ofReal_rpow_eq hm.aestronglyMeasurable hp0]
    calc ENNReal.ofReal (t ^ (p * a / 2) / t) *
          eLpNorm (kconv (heatKernelDeriv t l) F) (ENNReal.ofReal p) volume ^ p
        ≤ ENNReal.ofReal (t ^ (p * a / 2) / t) *
            (ENNReal.ofReal (|c| * t ^ (-L / 2)) * eLpNorm F (ENNReal.ofReal p) volume) ^ p := by
          refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hY.trans ?_) hp0.le)
          rw [hK1 t ht0]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (le_abs_self c) (by positivity))) le_rfl
      _ = ENNReal.ofReal (|c| ^ p) * eLpNorm F (ENNReal.ofReal p) volume ^ p *
            ENNReal.ofReal (t ^ (ε - 1)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), mul_comm _ (eLpNorm F _ _ ^ p),
            mul_comm (ENNReal.ofReal (|c| ^ p)), mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.mul_rpow (abs_nonneg c) (by positivity), ← Real.rpow_mul ht0.le,
            div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0, mul_left_comm,
            ← Real.rpow_add ht0]
          congr 2
          rw [show ε = p * (a - L) / 2 from rfl]
          ring
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * a / 2) / t) *
        ∫⁻ x, ‖kconv (heatKernelDeriv t l) F x‖ₑ ^ p
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (|c| ^ p) *
          eLpNorm F (ENNReal.ofReal p) volume ^ p * ENNReal.ofReal (t ^ (ε - 1)) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (|c| ^ p) * eLpNorm F (ENNReal.ofReal p) volume ^ p *
          ENNReal.ofReal (1 / ε) := by
        rw [lintegral_const_mul _ (f := fun t : ℝ => ENNReal.ofReal (t ^ (ε - 1)))
          (measurable_id.pow_const _).ennreal_ofReal,
          lintegral_Ioc_zero_one_rpow hε]
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg
          (by positivity) hp0.le, Real.mul_rpow (abs_nonneg c) (by positivity),
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one,
          ENNReal.ofReal_mul (by positivity)]
        ring

end QSH
