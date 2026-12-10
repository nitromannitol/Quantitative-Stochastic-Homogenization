import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Pointwise

/-!
# Section 8.6, Theorem 8.20, Step 2: term 1 of the fill (c) of erratum 8.20-x

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 2 (AKM.txt 21228–21265).

ROUTE DEVIATION (erratum 8.20-x, gap; ruled fill (c), coord-check 8.20-s-x): the print writes
(8.91) at the times `(t/2, t/2)` and bounds the second integral "similarly"; that needs (8.90)
with the pole `x`, which (8.70) does not assume. The fill uses the same semigroup identity with
the pairing swapped and the times `T = t − τ`, `τ = t^{1−2η}`:
`P(t, x, y) − P̄(t, x − y) = ∫ P(τ, x, z)(P − P̄)(T, z, y) dz`
`  + ∫ (P − P̄)(τ, x, z) P̄(T, z − y) dz`.
Term 1 is the printed first integral (Hölder with (8.90) at the pole `y`); this module bounds it
(`theorem_8_20_first_term_of_scale`). Term 2 (Nash–Aronson moments and mass conservation) is
the next module.

Filled gap (the print's "Observe that", 21250–21255): the `L²` norm of the second factor
(`memLp_and_eLpNorm_gaussianDecay_mul_exp_neg_le`), from the Gaussian bound and
`p|u|² + q|v|² ⩾ pq/(p + q)|u + v|²`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## An inequality for squares -/

/-- `pq/(p + q) (a + b)² ⩽ p a² + q b²` for `p, q > 0`. -/
theorem mul_div_add_mul_sq_add_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    p * q / (p + q) * ((a + b) * (a + b)) ≤ p * (a * a) + q * (b * b) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (p * a - q * b)]

/-- `pq/(p + q) |u + v|² ⩽ p|u|² + q|v|²` for `p, q > 0`. -/
theorem mul_div_add_euclideanSq_add_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (u v : Vec d) :
    p * q / (p + q) * euclideanSq (u + v) ≤ p * euclideanSq u + q * euclideanSq v := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [Pi.add_apply] using mul_div_add_mul_sq_add_le hp hq (u i) (v i)

/-! ## The Gaussian factor -/

private theorem euclideanSq_sub_comm_g9 (x z : Vec d) :
    euclideanSq (x - z) = euclideanSq (z - x) := by
  unfold euclideanSq dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

private theorem euclideanSq_nonneg_g9' (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- **The `L²` norm of the second factor** (filled gap of 8.20-x (c), as in AKM 21250–21255):
for `0 < η < β`, `a > 0`, `τ, T > 0`, with `M = 2(β − η)a/((β − η)T + aτ)`,
`‖gaussianDecay β τ (x − ·) exp(−a|· − y|²/(4T))‖_{L²} ⩽ c(d, η) τ^{−d/4} exp(−M|x − y|²/8)`.
The part `2η|x − z|²/(4τ)` of the exponent is kept for the integral in `z`, the rest is
combined by `p|u|² + q|v|² ⩾ pq/(p + q)|u + v|²`. -/
theorem memLp_and_eLpNorm_gaussianDecay_mul_exp_neg_le {a β η τ T : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hηβ : η < β) (hτ : 0 < τ) (hT : 0 < T) (x y : Vec d) :
    MemLp (fun z => gaussianDecay β τ (x - z) * Real.exp (-(a * euclideanSq (z - y)) / (4 * T)))
      2 volume ∧
    eLpNorm (fun z => gaussianDecay β τ (x - z) * Real.exp (-(a * euclideanSq (z - y)) / (4 * T)))
      2 volume ≤ ENNReal.ofReal (weightedGaussianConst d (2 * η) * τ ^ (-(d : ℝ) / 4) *
        Real.exp (-(2 * (β - η) * a / ((β - η) * T + a * τ) * euclideanSq (x - y)) / 8)) := by
  set M := 2 * (β - η) * a / ((β - η) * T + a * τ) with hM
  set E := Real.exp (-(M * euclideanSq (x - y)) / 4) with hE
  set g : Vec d → ℝ := fun z => gaussianDecay β τ (x - z) *
    Real.exp (-(a * euclideanSq (z - y)) / (4 * T)) with hg
  have hcont : Continuous g := by
    refine ((continuous_gaussianDecay_g9 β τ).comp (continuous_const.sub continuous_id)).mul ?_
    exact Real.continuous_exp.comp (((continuous_const.mul
      (continuous_euclideanSq_g9.comp (continuous_id.sub continuous_const))).neg).div_const _)
  have hτd : 0 ≤ τ ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hτ.le _
  have hbη : 0 < β - η := by linarith
  -- the pointwise bound of `g²`
  have key : ∀ z, g z ^ 2 ≤ τ ^ (-(d : ℝ) / 2) * E * gaussianDecay (2 * η) τ (z - x) := by
    intro z
    have hp : 0 < 2 * (β - η) / τ := by positivity
    have hq : 0 < 2 * a / T := by positivity
    have hvec := mul_div_add_euclideanSq_add_le (d := d) hp hq (x - z) (z - y)
    rw [show x - z + (z - y) = x - y by abel] at hvec
    have hMe : 2 * (β - η) / τ * (2 * a / T) / (2 * (β - η) / τ + 2 * a / T) = M := by
      rw [hM]
      have h1 : (β - η) * T + a * τ ≠ 0 := by positivity
      field_simp
    rw [hMe] at hvec
    have hS := euclideanSq_sub_comm_g9 x z
    have hexp : -(2 * β * euclideanSq (x - z)) / (4 * τ) + -(2 * a * euclideanSq (z - y)) / (4 * T)
        ≤ -(M * euclideanSq (x - y)) / 4 + -(2 * η * euclideanSq (z - x)) / (4 * τ) := by
      have e1 : -(2 * β * euclideanSq (x - z)) / (4 * τ) + -(2 * a * euclideanSq (z - y)) / (4 * T)
          = -(2 * (β - η) / τ * euclideanSq (x - z) + 2 * a / T * euclideanSq (z - y)) / 4 +
            -(2 * η * euclideanSq (x - z)) / (4 * τ) := by
        field_simp
        ring
      rw [e1, hS]
      have : -(2 * (β - η) / τ * euclideanSq (z - x) + 2 * a / T * euclideanSq (z - y)) / 4 ≤
          -(M * euclideanSq (x - y)) / 4 := by
        rw [← hS]
        linarith
      linarith
    calc g z ^ 2 = τ ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) *
          Real.exp (-(2 * β * euclideanSq (x - z)) / (4 * τ) +
            -(2 * a * euclideanSq (z - y)) / (4 * T)) := by
          simp only [hg, gaussianDecay]
          rw [show ∀ A B C : ℝ, (A * B * C) ^ 2 = A * A * (B * B * (C * C)) from
            fun A B C => by ring, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
      _ ≤ τ ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) *
          Real.exp (-(M * euclideanSq (x - y)) / 4 + -(2 * η * euclideanSq (z - x)) / (4 * τ)) := by
          gcongr
      _ = τ ^ (-(d : ℝ) / 2) * E * gaussianDecay (2 * η) τ (z - x) := by
          rw [hE, gaussianDecay, Real.exp_add]
          ring
  have hh : Integrable (fun z => τ ^ (-(d : ℝ) / 2) * E * gaussianDecay (2 * η) τ (z - x)) :=
    ((integrable_gaussianDecay_g9 (by linarith) hτ).comp_sub_right x).const_mul _
  have hint : Integrable (fun z => g z ^ 2) := by
    refine hh.mono' (hcont.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact key z
  have hmem : MemLp g 2 volume := (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hint
  refine ⟨hmem, ?_⟩
  rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have e0 : ∀ z, ‖g z‖ ^ ((2 : ℝ≥0∞).toReal) = g z ^ 2 := fun z => by
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  simp_rw [e0]
  have hI : ∫ z, g z ^ 2 ≤ τ ^ (-(d : ℝ) / 2) * E * (4 * Real.pi / (2 * η)) ^ ((d : ℝ) / 2) := by
    refine (integral_mono hint hh key).trans (le_of_eq ?_)
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun z => gaussianDecay (2 * η) τ z) x,
      integral_gaussianDecay_g9 (by linarith) hτ]
  rw [ENNReal.toReal_ofNat]
  refine (Real.rpow_le_rpow (integral_nonneg fun z => sq_nonneg _) hI (by norm_num)).trans
    (le_of_eq ?_)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hτd hE0,
    ← Real.rpow_mul hτ.le, hE, ← Real.exp_mul, weightedGaussianConst, Real.sqrt_eq_rpow]
  have e1 : -(M * euclideanSq (x - y)) / 4 * (2 : ℝ)⁻¹ = -(M * euclideanSq (x - y)) / 8 := by
    ring
  rw [e1, show -(d : ℝ) / 2 * (2 : ℝ)⁻¹ = -(d : ℝ) / 4 by ring, one_div]
  ring

/-! ## Hölder's inequality in `L²` -/

/-- `|∫ f g| ⩽ ‖f‖_{L²} ‖g‖_{L²}`. -/
theorem abs_integral_mul_le_toReal_eLpNorm {f g : Vec d → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    |∫ z, f z * g z| ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hf' : MemLp f (ENNReal.ofReal 2) volume := by rwa [ENNReal.ofReal_ofNat]
  have hg' : MemLp g (ENNReal.ofReal 2) volume := by rwa [ENNReal.ofReal_ofNat]
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have ef : (eLpNorm f 2 volume).toReal = (∫ z, ‖f z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun z => by positivity) _),
      one_div]
  have eg : (eLpNorm g 2 volume).toReal = (∫ z, ‖g z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun z => by positivity) _),
      one_div]
  rw [ef, eg]
  refine (abs_integral_le_integral_abs).trans (le_of_eq_of_le ?_ h)
  congr 1
  funext z
  rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- **Term 1, abstractly**: if `D exp(a|· − y|²/(4T))` has `L²` norm at most `B` and
`|g(z)| ⩽ Cb gaussianDecay β τ (x − z)`, then
`|∫ D g| ⩽ B Cb c(d, η) τ^{−d/4} exp(−M|x − y|²/8)`, `M = 2(β − η)a/((β − η)T + aτ)`. -/
theorem abs_integral_mul_le_of_weighted {a β η τ T B Cb : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hηβ : η < β) (hτ : 0 < τ) (hT : 0 < T) (hB : 0 ≤ B) (hCb : 0 ≤ Cb) (x y : Vec d)
    {D g : Vec d → ℝ}
    (hD : MemLp (fun z => D z * Real.exp (a * euclideanSq (z - y) / (4 * T))) 2 volume)
    (hDB : eLpNorm (fun z => D z * Real.exp (a * euclideanSq (z - y) / (4 * T))) 2 volume ≤
      ENNReal.ofReal B)
    (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ z, |g z| ≤ Cb * gaussianDecay β τ (x - z)) :
    |∫ z, D z * g z| ≤ B * (Cb * (weightedGaussianConst d (2 * η) * τ ^ (-(d : ℝ) / 4) *
      Real.exp (-(2 * (β - η) * a / ((β - η) * T + a * τ) * euclideanSq (x - y)) / 8))) := by
  set W : Vec d → ℝ := fun z => Real.exp (a * euclideanSq (z - y) / (4 * T)) with hW
  set V : Vec d → ℝ := fun z => Real.exp (-(a * euclideanSq (z - y)) / (4 * T)) with hV
  set R := weightedGaussianConst d (2 * η) * τ ^ (-(d : ℝ) / 4) *
    Real.exp (-(2 * (β - η) * a / ((β - η) * T + a * τ) * euclideanSq (x - y)) / 8) with hR
  have hR0 : 0 ≤ R := by
    have := weightedGaussianConst_nonneg (d := d) (2 * η)
    have := Real.rpow_nonneg hτ.le (-(d : ℝ) / 4)
    positivity
  obtain ⟨-, hGn⟩ := memLp_and_eLpNorm_gaussianDecay_mul_exp_neg_le (d := d) ha hη hηβ hτ hT x y
  have hVc : Continuous V := Real.continuous_exp.comp (((continuous_const.mul
    (continuous_euclideanSq_g9.comp (continuous_id.sub continuous_const))).neg).div_const _)
  have hGVm : AEStronglyMeasurable (fun z => g z * V z) volume :=
    hgm.mul hVc.aestronglyMeasurable
  -- the `L²` norm of `g V`
  have hGV : eLpNorm (fun z => g z * V z) 2 volume ≤ ENNReal.ofReal (Cb * R) := by
    have hfun : (fun z => Cb * (gaussianDecay β τ (x - z) * V z)) =
        Cb • (fun z => gaussianDecay β τ (x - z) * V z) := rfl
    calc eLpNorm (fun z => g z * V z) 2 volume
        ≤ eLpNorm (fun z => Cb * (gaussianDecay β τ (x - z) * V z)) 2 volume := by
          refine eLpNorm_mono_ae hGVm (Eventually.of_forall fun z => ?_)
          have hV0 : 0 < V z := Real.exp_pos _
          have hgz := gaussianDecay_nonneg (α := β) hτ (x - z)
          have h0 : 0 ≤ Cb * (gaussianDecay β τ (x - z) * V z) := by positivity
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_mul, abs_of_pos hV0,
            ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hg z) hV0.le
      _ = ENNReal.ofReal Cb * eLpNorm (fun z => gaussianDecay β τ (x - z) * V z) 2 volume := by
          rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal hCb]
      _ ≤ ENNReal.ofReal Cb * ENNReal.ofReal R := mul_le_mul_of_nonneg_left hGn (zero_le)
      _ = ENNReal.ofReal (Cb * R) := (ENNReal.ofReal_mul hCb).symm
  have hGVmem : MemLp (fun z => g z * V z) 2 volume := lt_of_le_of_lt hGV ENNReal.ofReal_lt_top
  have hprod : (fun z => D z * g z) = fun z => (D z * W z) * (g z * V z) := by
    funext z
    have : W z * V z = 1 := by
      rw [hW, hV, ← Real.exp_add, show a * euclideanSq (z - y) / (4 * T) +
        -(a * euclideanSq (z - y)) / (4 * T) = 0 by ring, Real.exp_zero]
    calc D z * g z = D z * g z * (W z * V z) := by rw [this, mul_one]
      _ = _ := by ring
  rw [hprod]
  refine (abs_integral_mul_le_toReal_eLpNorm hD hGVmem).trans ?_
  refine mul_le_mul (ENNReal.toReal_le_of_le_ofReal hB hDB)
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hGV) ENNReal.toReal_nonneg hB

/-! ## Term 1 of the fill (c) of 8.20-x -/

/-- **Theorem 8.20, Step 2, term 1** (erratum 8.20-x, fill (c); the printed first integral of
(8.91), AKM 21236–21255, with the pairing swapped and the times `T = t − τ`, `τ ⩽ t/2`),
deterministic form, with the hypotheses of `theorem_8_20_L2_of_scale` at the time `T`
(`X² ⩽ T^{1−κ}`, `κ = θ/(2(d + 2))`):
`|∫ (P(T, z, y) − P̄(T, z − y)) P(τ, x, z) dz| ⩽ C τ^{−d/4} T^{−d/4 − κ/2} exp(−α|x − y|²/(4t))`.
As printed: Hölder, (8.90) at `(T, y)` with the weight exponent `a = (α + Λ⁻¹)/2`; the second factor
by (8.47) for `P(τ, x, ·)` and `memLp_and_eLpNorm_gaussianDecay_mul_exp_neg_le`, whose exponent
`2αa/(αT + aτ) ⩾ 2α/t` (filled gap, the print's "Observe that", 21250–21255). -/
theorem theorem_8_20_first_term_of_scale (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (d : ℕ) (Λ : ℝ) (hd : 2 ≤ d) (θ : ℝ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (α : ℝ) (hα : 0 < α) (hαΛ : α < Λ⁻¹) (CA CG CE : ℝ → ℝ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
      HomogenizedMatrixBounds aBar Λ →
      ∀ (cd : CorrectorData a aBar) (P : ℝ → Vec d → Vec d → ℝ)
        (DP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DP DyP →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d,
        HasWeakGradient univ (fun w => P t w x) (fun w => DP t w x)) →
      HasGreenSemigroupProperty P → IsNashAronsonBounded Λ P CA →
      (∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound DP DyP α' (CE α')) →
      ∀ Xf : Vec d → ℝ, (∀ z w : Vec d, Xf z ≤ Xf w + euclideanNorm (z - w)) →
      GreenGradientDecayAbove Λ DP Xf CG →
      ∀ (y : Vec d) (X : ℝ), 1 ≤ X → 0 ≤ Xf y → Xf y ≤ X →
      CorrectorOscillationAbove cd.φ y X θ K → CorrectorL2Above cd.φ y X θ K →
      FluxCorrectorL2Above cd.S y X θ K →
      ∀ τ T : ℝ, 0 < τ → τ ≤ T → X ^ 2 ≤ T ^ (1 - theorem820SplitExponent d θ) → ∀ x : Vec d,
        |∫ z, (P T z y - homogenizedHeatKernel aBar T (z - y)) * P τ x z| ≤
          C * τ ^ (-(d : ℝ) / 4) * T ^ (-(d : ℝ) / 4 - theorem820SplitExponent d θ / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (τ + T))) := by
  set κ := theorem820SplitExponent d θ with hκ
  set a₀ := (α + Λ⁻¹) / 2 with ha₀
  have hαa : α < a₀ := by linarith
  have ha₀Λ : a₀ < Λ⁻¹ := by linarith
  obtain ⟨C₀, hC₀, hL2⟩ := theorem_8_20_L2_of_scale h822 h825 d Λ hd θ hθ hθ1 a₀ (by linarith)
    ha₀Λ CA CG CE K
  set Cb := max (CA a₀) 0 with hCb
  have hCb0 : 0 ≤ Cb := le_max_right _ _
  set c := weightedGaussianConst d (2 * (a₀ - α)) with hc
  have hc0 : 0 ≤ c := weightedGaussianConst_nonneg _
  refine ⟨C₀ * Cb * c + 1, by positivity, ?_⟩
  intro a aBar hsymm hbd cd P DP DyP hP hDP hsg hNA hGE Xf hXf hGG y X hX1 hXf0 hXfX hosc hL2' hflux
    τ T hτ hτT hXT x
  have hT : 0 < T := hτ.trans_le hτT
  obtain ⟨hDm, hDB⟩ := hL2 a aBar hsymm hbd cd P DP DyP hP hDP hsg hNA hGE Xf hXf hGG y X hX1 hXf0
    hXfX hosc hL2' hflux T hT hXT
  have hgm : AEStronglyMeasurable (fun z => P τ x z) volume := by
    have h := hP.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun z : Vec d =>
        (⟨hτ, mem_univ _⟩ : (τ, x, z) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d × Vec d))))
    exact h.aestronglyMeasurable
  have hg : ∀ z, |P τ x z| ≤ Cb * gaussianDecay a₀ τ (x - z) := fun z =>
    (hNA a₀ (by linarith) ha₀Λ τ hτ x z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (gaussianDecay_nonneg hτ _))
  have hB0 : 0 ≤ C₀ * T ^ (-(d : ℝ) / 4 - κ / 2) := by
    have := Real.rpow_nonneg hT.le (-(d : ℝ) / 4 - κ / 2)
    positivity
  have h := abs_integral_mul_le_of_weighted (d := d) (a := a₀) (β := a₀) (η := a₀ - α)
    (by linarith) (by linarith) (by linarith) hτ hT hB0 hCb0 x y hDm hDB hgm hg
  refine h.trans ?_
  -- the exponent: `2αa₀/(αT + a₀τ) / 8 ⩾ α/(4(τ + T))`
  have hS := euclideanSq_nonneg_g9' (x - y)
  have hexp : Real.exp (-(2 * (a₀ - (a₀ - α)) * a₀ / ((a₀ - (a₀ - α)) * T + a₀ * τ) *
      euclideanSq (x - y)) / 8) ≤ Real.exp (-(α * euclideanSq (x - y)) / (4 * (τ + T))) := by
    refine Real.exp_le_exp.2 ?_
    rw [show a₀ - (a₀ - α) = α by ring]
    have ha₀0 : 0 < a₀ := by linarith
    have hden : 0 < α * T + a₀ * τ := by positivity
    have hM : α / (4 * (τ + T)) ≤ 2 * α * a₀ / (α * T + a₀ * τ) / 8 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hα hT, mul_pos hα hτ]
    have := mul_le_mul_of_nonneg_right hM hS
    have e1 : -(α * euclideanSq (x - y)) / (4 * (τ + T)) =
        -(α / (4 * (τ + T)) * euclideanSq (x - y)) := by ring
    have e2 : -(2 * α * a₀ / (α * T + a₀ * τ) * euclideanSq (x - y)) / 8 =
        -(2 * α * a₀ / (α * T + a₀ * τ) / 8 * euclideanSq (x - y)) := by ring
    rw [e1, e2]
    linarith
  have hτd := Real.rpow_nonneg hτ.le (-(d : ℝ) / 4)
  have hTd := Real.rpow_nonneg hT.le (-(d : ℝ) / 4 - κ / 2)
  have hE0 := (Real.exp_pos (-(α * euclideanSq (x - y)) / (4 * (τ + T)))).le
  calc C₀ * T ^ (-(d : ℝ) / 4 - κ / 2) * (Cb * (c * τ ^ (-(d : ℝ) / 4) *
        Real.exp (-(2 * (a₀ - (a₀ - α)) * a₀ / ((a₀ - (a₀ - α)) * T + a₀ * τ) *
          euclideanSq (x - y)) / 8)))
      ≤ C₀ * T ^ (-(d : ℝ) / 4 - κ / 2) * (Cb * (c * τ ^ (-(d : ℝ) / 4) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (τ + T))))) := by gcongr
    _ = C₀ * Cb * c * τ ^ (-(d : ℝ) / 4) * T ^ (-(d : ℝ) / 4 - κ / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (τ + T))) := by ring
    _ ≤ (C₀ * Cb * c + 1) * τ ^ (-(d : ℝ) / 4) * T ^ (-(d : ℝ) / 4 - κ / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (τ + T))) := by
        gcongr
        linarith

end QSH
