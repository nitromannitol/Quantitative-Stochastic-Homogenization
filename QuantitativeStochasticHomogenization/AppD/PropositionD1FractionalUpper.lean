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
* `propositionD1_fractional_upper_of_besselLift`: the second inequality of (D.2) from
  `besselLift_statement`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `K ∗ (c F) = c (K ∗ F)`. -/
private theorem kconv_const_mul (K F : Vec d → ℝ) (c : ℝ) (x : Vec d) :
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

/-- **Proposition D.1, the second inequality of (D.2)** (AKM.txt 29086-29106; proof, Step 2,
AKM.txt 29967-29991), from the named input `besselLift_statement`.

ERRATUM E-D.25 (lc-chk2): (D.25) is used in the corrected form `(1 − Δ)^M F = u`,
`‖F‖_{W^{2M−α,p}(ℝ^d)} ≤ C ‖u‖_{W^{−α,p}(ℝ^d)}` (`M` is the book's `m`; named input
`besselLift_statement`, the lifting property of `W^{s,p} = B^s_{p,p}`, `s ∉ ℕ`). Then
`u ∗ Φ(t, ·) = Σ_{j ≤ M} (M choose j)(−1)^j Δ^jΦ(t, ·) ∗ F` (Filled gap d2u F1). The term `j = M`
is the printed display (AKM.txt 29980-29991: (D.4) with `k = 2M > 2M − α`,
`propositionD2_fractional`). The terms `j < M` are added by the erratum: with the book's free
`k > α` taken as `k = m + 1` and `M = ⌊(m + 2)/2⌋`, `2j ≤ m < α`, so
`t^{α/2}‖Δ^jΦ(t, ·) ∗ F‖_{L^p} ≤ C t^{α/2 − j}‖F‖_{L^p}` (Young, `‖∂^{2j}Φ(t, ·)‖_{L¹} = c t^{−j}`),
which is integrable against `dt/t` on `(0, 1]`. -/
theorem propositionD1_fractional_upper_of_besselLift (hB : besselLift_statement d) :
    propositionD1_fractional_upper_statement d := by
  intro p hp m β hβ hβ1
  have hp0 : 0 < p := by linarith
  set M := (m + 2) / 2 with hM
  have hM1 : m + 1 ≤ 2 * M := by omega
  obtain ⟨CB, hCB, hlift⟩ := hB p hp m β hβ hβ1 (m + 1) (by omega) M hM1 (by omega)
  set n := 2 * M - m - 1 with hn
  obtain ⟨CT, hCT, hT⟩ := exists_lintegral_kconv_top_le (d := d) n (sub_pos.mpr hβ1)
    (by linarith : 1 - β < 1) (by omega : n < 2 * M)
  have hexp : (((2 * M : ℕ) : ℝ) - (n + (1 - β))) = m + β := by
    have h1 : ((n : ℕ) : ℝ) = (2 * M : ℕ) - (m : ℝ) - 1 := by
      rw [hn, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [h1]
    ring
  have hlow : ∀ l : List (Fin d), (l.length : ℝ) < m + β → ∃ C : ℝ, 0 ≤ C ∧
      ∀ F : Vec d → ℝ, MemLp F (ENNReal.ofReal p) volume →
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * (m + β) / 2) / t) *
            ∫⁻ x, ‖kconv (heatKernelDeriv t l) F x‖ₑ ^ p ≤
          (ENNReal.ofReal C * eLpNorm F (ENNReal.ofReal p) volume) ^ p :=
    fun l hl => exists_lintegral_kconv_low_le hp l hl
  choose! CL hCL0 hCL using hlow
  set ι := Σ j : Fin (M + 1), (Fin j → Fin d)
  set e := Fintype.equivFin ι
  set N := Fintype.card ι
  set dl : ι → List (Fin d) := fun σ => doubledList σ.2 with hdl
  set K : ℝ := CT + ∑ σ : ι, max (CL (dl σ)) 0 with hK
  have hK0 : 0 ≤ K := add_nonneg hCT (Finset.sum_nonneg fun σ _ => le_max_right _ _)
  set C0 : ℝ := 2 ^ M * N * N * K * CB with hC0
  refine ⟨C0 + 1, by positivity, fun S f hf => ?_⟩
  set U := negativeFractionalSobolevNormDistrib m β p S f with hU
  by_cases hu : U = ⊤
  · rw [hu, ENNReal.mul_top (by simp; positivity)]
    exact le_top
  obtain ⟨F, G, hS, hrep, hnorm⟩ := hlift S f hf (lt_top_iff_ne_top.mpr hu)
  have hF : MemLp F (ENNReal.ofReal p) volume := by
    have h := hS.memLp [] (Nat.zero_le _)
    rwa [hS.nil] at h
  set Nrm := fractionalSobolevFamilyNorm n (1 - β) p G with hNrm
  have hFN : eLpNorm F (ENNReal.ofReal p) volume ≤ Nrm := by
    refine le_trans ?_ le_self_add
    rw [← hS.nil]
    have h0 := Finset.single_le_sum (f := fun j => ∑ w : Fin j → Fin d,
        eLpNorm (G (List.ofFn w)) (ENNReal.ofReal p) volume) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (Nat.succ_pos n))
    refine le_trans ?_ h0
    simp
  set W : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p * (m + β) / 2) / t) with hW
  have hWm : Measurable W :=
    ((measurable_id.pow_const _).div measurable_id).ennreal_ofReal
  -- each term
  have hE : ∀ σ : ι, ∫⁻ t in Ioc (0 : ℝ) 1, W t *
      ∫⁻ x, ‖kconv (heatKernelDeriv t (dl σ)) F x‖ₑ ^ p ≤ (ENNReal.ofReal K * Nrm) ^ p := by
    intro σ
    have hlen : (dl σ).length = 2 * (σ.1 : ℕ) := length_doubledList σ.2
    by_cases hj : (σ.1 : ℕ) = M
    · have h := hT p hp F G hS (dl σ) (by rw [hlen, hj])
      rw [hexp] at h
      refine h.trans (ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        hp0.le)
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun σ _ => le_max_right _ _)
    · have hlt : ((dl σ).length : ℝ) < m + β := by
        have : 2 * (σ.1 : ℕ) ≤ m := by have := σ.1.isLt; omega
        rw [hlen]
        exact_mod_cast (show ((2 * (σ.1 : ℕ) : ℕ) : ℝ) < m + β by
          have h2 : ((2 * (σ.1 : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast this
          linarith)
      refine (hCL (dl σ) hlt F hF).trans (ENNReal.rpow_le_rpow
        (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hFN) hp0.le)
      refine (le_max_left _ 0).trans (le_add_of_nonneg_of_le hCT ?_)
      exact Finset.single_le_sum (f := fun σ => max (CL (dl σ)) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ σ)
  -- jointly measurable versions
  have hHex : ∀ σ : ι, ∃ H : ℝ × Vec d → ℝ, Measurable H ∧
      ∀ t, 0 < t → ∀ x, kconv (heatKernelDeriv t (dl σ)) F x = H (t, x) := fun σ =>
    exists_measurable_kconv_heatKernelDeriv (dl σ) hF.aestronglyMeasurable
  choose H hHm hH using hHex
  set J : ι → ℝ → ℝ≥0∞ := fun σ t => ∫⁻ x, ‖H σ (t, x)‖ₑ ^ p with hJ
  have hJm : ∀ σ, Measurable (J σ) := fun σ =>
    (((hHm σ).enorm).pow_const p).lintegral_prod_right'
  have hJeq : ∀ σ, ∀ t, 0 < t →
      J σ t = ∫⁻ x, ‖kconv (heatKernelDeriv t (dl σ)) F x‖ₑ ^ p := fun σ t ht => by
    simp only [hJ, hH σ t ht]
  -- the power mean over `ι`
  have hpow : ∀ b : ι → ℝ≥0∞, (∑ σ, b σ) ^ p ≤ (N : ℝ≥0∞) ^ p * ∑ σ, b σ ^ p := by
    intro b
    have h := finset_sum_rpow_le_card_rpow_mul (fun i => b (e.symm i)) hp0
    rwa [e.symm.sum_comp b, e.symm.sum_comp (fun σ => b σ ^ p)] at h
  set A : ℝ≥0∞ := ENNReal.ofReal (2 ^ M) ^ p * (N : ℝ≥0∞) ^ p with hA
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
    ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top N))
  -- the pointwise bound in `x`
  have hx : ∀ t : ℝ, 0 < t → ∀ x, ‖distribHeatFlow S f t x‖ₑ ^ p ≤
      A * ∑ σ, ‖H σ (t, x)‖ₑ ^ p := by
    intro t ht x
    have hb := abs_distribHeatFlow_le_of_besselLift hp hf M hF hrep ht x
    have hb2 : |distribHeatFlow S f t x| ≤
        2 ^ M * ∑ σ : ι, |kconv (heatKernelDeriv t (dl σ)) F x| := by
      refine hb.trans ?_
      rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      exact_mod_cast Nat.choose_le_two_pow M j
    have he : ‖distribHeatFlow S f t x‖ₑ ≤
        ENNReal.ofReal (2 ^ M) * ∑ σ : ι, ‖H σ (t, x)‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal hb2).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
        fun _ _ => abs_nonneg _]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hH σ t ht x, Real.enorm_eq_ofReal_abs]
    calc ‖distribHeatFlow S f t x‖ₑ ^ p
        ≤ (ENNReal.ofReal (2 ^ M) * ∑ σ : ι, ‖H σ (t, x)‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow he hp0.le
      _ ≤ ENNReal.ofReal (2 ^ M) ^ p * ((N : ℝ≥0∞) ^ p * ∑ σ, ‖H σ (t, x)‖ₑ ^ p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          exact mul_le_mul' le_rfl (hpow _)
      _ = _ := by rw [hA, mul_assoc]
  -- integrating
  have hint : ∫⁻ t in Ioc (0 : ℝ) 1, W t * ∫⁻ x, ‖distribHeatFlow S f t x‖ₑ ^ p ≤
      A * ((N : ℝ≥0∞) * (ENNReal.ofReal K * Nrm) ^ p) := by
    calc ∫⁻ t in Ioc (0 : ℝ) 1, W t * ∫⁻ x, ‖distribHeatFlow S f t x‖ₑ ^ p
        ≤ ∫⁻ t in Ioc (0 : ℝ) 1, A * ∑ σ, W t * J σ t := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          calc W t * ∫⁻ x, ‖distribHeatFlow S f t x‖ₑ ^ p
              ≤ W t * ∫⁻ x, A * ∑ σ, ‖H σ (t, x)‖ₑ ^ p :=
                mul_le_mul' le_rfl (lintegral_mono fun x => hx t ht.1 x)
            _ = A * ∑ σ, W t * J σ t := by
                rw [lintegral_const_mul' _ _ hAt,
                  lintegral_finsetSum (f := fun σ (x : Vec d) => ‖H σ (t, x)‖ₑ ^ p) Finset.univ
                    fun σ _ => (((hHm σ).comp
                      (measurable_const.prodMk measurable_id)).enorm).pow_const p,
                  Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun σ _ => ?_
                ring
      _ = A * ∑ σ, ∫⁻ t in Ioc (0 : ℝ) 1, W t * J σ t := by
          rw [lintegral_const_mul' _ _ hAt,
            lintegral_finsetSum (f := fun σ t => W t * J σ t) Finset.univ
              fun σ _ => hWm.mul (hJm σ)]
      _ ≤ A * ∑ _σ : ι, (ENNReal.ofReal K * Nrm) ^ p := by
          refine mul_le_mul' le_rfl (Finset.sum_le_sum fun σ _ => ?_)
          refine le_trans (le_of_eq ?_) (hE σ)
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          rw [hJeq σ t ht.1]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the `1/p` root
  have hN1 : (1 : ℝ≥0∞) ≤ N := by
    have : 0 < N := Fintype.card_pos_iff.mpr ⟨⟨0, Fin.elim0⟩⟩
    exact_mod_cast this
  calc (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * (m + β) / 2) / t) *
          ∫⁻ x, ‖distribHeatFlow S f t x‖ₑ ^ p) ^ (1 / p)
      ≤ (A * ((N : ℝ≥0∞) ^ p * (ENNReal.ofReal K * Nrm) ^ p)) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (hint.trans (mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)))
          (by positivity)
        calc (N : ℝ≥0∞) = (N : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
          _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le hN1 hp.le
    _ = ENNReal.ofReal (2 ^ M) * N * N * (ENNReal.ofReal K * Nrm) := by
        rw [hA, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
          ENNReal.rpow_one]
        ring
    _ ≤ ENNReal.ofReal (2 ^ M) * N * N * (ENNReal.ofReal K * (ENNReal.ofReal CB * U)) := by
        gcongr
    _ = ENNReal.ofReal C0 * U := by
        rw [hC0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal (C0 + 1) * U := by gcongr; linarith

end QSH
