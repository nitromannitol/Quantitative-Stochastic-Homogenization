import QuantitativeStochasticHomogenization.AppB.DifferenceQuotientH1
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch11.Sec04.TranslatedLemma1111
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlIdentity
import QuantitativeStochasticHomogenization.AppC.InteriorCaccioppoli

/-!
# The interior `H²` estimate for Lipschitz coefficients

Armstrong–Kuusi–Mourrat, Appendix B, Lemma B.17 (interior `H²` estimate), for the operator
`-∇·(B∇u)` with a coefficient field `B` that is elliptic with constants `[1, Λ]` and Lipschitz with
constant `L`. This is the interior step of Proposition B.18 on `C^{1,1}` domains (Grisvard 2.4.2.5),
where the flattened operator has Lipschitz coefficients.

The book's proof differentiates the equation and applies the Caccioppoli inequality to `∂_j u`.
Here `∂_j u` is replaced by the difference quotient `D_s^k u` of `AppB/DifferenceQuotientH1`:

* `HasWeakDivergence.comp_add_sub_smul`: if `∇·F = f` weakly in `W`, then
  `∇·(s⁻¹ (F(· + a) - F)) = s⁻¹ (f(· + a) - f)` weakly where both points stay in `W`;
* `HasWeakDivergence.setIntegral_dot_eq_neg_of_H01`: the weak equation `∇·F = f` with `F, f ∈ L²`
  may be tested with `χ ∈ H¹₀`, `∫ F·∇χ = -∫ f χ`;
* `exists_isW2p_of_hasWeakDivergence_of_cutoff`: the differenced equation is tested with
  `ζ² D_s^k u ∈ H¹₀` for a cutoff `ζ`; the product rule `D_s^k(B∇u) = B(· + s e_k) D_s^k ∇u +
  (D_s^k B)∇u` brings the Lipschitz constant of `B`, the source term is moved onto the test by the
  discrete integration by parts and bounded with `‖D_{-s}^k(ζ² D_s^k u)‖ ≤ ‖∂_k(ζ² D_s^k u)‖`, and
  the gradient term is absorbed. The bound on `‖D_s^k ∂_j u‖` where `ζ = 1` gives `u ∈ H²` there
  (`exists_isW2p_of_eLpNorm_differenceQuotient_le`), with
  `‖∂_k ∂_j u‖²_{L²(U)} ≤ C (‖∇u‖²_{L²(W)} + ‖h‖²_{L²(W)})` and `C` depending on `Λ`, `L` and the
  bound `K` of `|∇ζ|`;
* `exists_isW2p_of_hasWeakDivergence_of_isCompact_closure`: the same for `V` with compact closure
  in `W` (the constant depends on `V`, `W`, `Λ`, `L`);
* `exists_isW2p_ball_of_hasWeakDivergence`: Lemma B.17 on balls, `B_{R/2}(z)` in `B_R(z)`, with a
  constant depending on `Λ`, `L` and `R`.

The equation `-∇·(B∇u) = h` is `HasWeakDivergence W (B∇u) (-h)`. The hypotheses on `B` are asked
only in `W`: `|ξ|² ≤ ξ·B(x)ξ`, `|B(x)ξ| ≤ Λ|ξ|` and `|(B(x) - B(y))ξ| ≤ L|x - y||ξ|`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Pointwise facts -/

private theorem ih2_euclideanSq_nonneg (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem ih2_sq_le_euclideanSq (x : Vec d) (i : Fin d) : x i ^ 2 ≤ euclideanSq x := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

private theorem ih2_euclideanNorm_sq (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (ih2_euclideanSq_nonneg x)

private theorem ih2_euclideanSq_le_of_le {x : Vec d} {c : ℝ} (h : euclideanNorm x ≤ c) :
    euclideanSq x ≤ c ^ 2 := by
  rw [← ih2_euclideanNorm_sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

private theorem ih2_euclideanSq_le_mul {x y : Vec d} {c : ℝ}
    (h : euclideanNorm x ≤ c * euclideanNorm y) : euclideanSq x ≤ c ^ 2 * euclideanSq y := by
  rw [← ih2_euclideanNorm_sq y, ← mul_pow]
  exact ih2_euclideanSq_le_of_le h

private theorem ih2_euclideanSq_smul (c : ℝ) (v : Vec d) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem ih2_euclideanNorm_smul_unitVector (s : ℝ) (k : Fin d) :
    euclideanNorm (s • unitVector k) = |s| := by
  have h : euclideanSq (s • unitVector k) = s ^ 2 := by
    rw [ih2_euclideanSq_smul]
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, h, Real.sqrt_sq_eq_abs]

private theorem ih2_norm_unitVector (k : Fin d) : ‖unitVector k‖ = 1 := by
  simp [unitVector, Pi.norm_single]

/-- Young's inequality for the scalar product. -/
private theorem ih2_abs_dot_le {t : ℝ} (ht : 0 < t) (x y : Vec d) :
    |dot x y| ≤ t / 2 * euclideanSq x + t⁻¹ / 2 * euclideanSq y := by
  have key : ∀ a b : ℝ, |a * b| ≤ t / 2 * (a * a) + t⁻¹ / 2 * (b * b) := by
    intro a b
    have h1 : t / 2 * (a * a) + t⁻¹ / 2 * (b * b) - |a * b| =
        t⁻¹ / 2 * (t * |a| - |b|) ^ 2 := by
      rw [abs_mul, ← abs_mul_abs_self a, ← abs_mul_abs_self b]
      field_simp
      ring
    nlinarith [mul_nonneg (inv_nonneg.2 ht.le) (sq_nonneg (t * |a| - |b|))]
  calc |dot x y| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (t / 2 * (x i * x i) + t⁻¹ / 2 * (y i * y i)) :=
        Finset.sum_le_sum fun i _ => key _ _
    _ = _ := by simp only [euclideanSq, dot, Finset.sum_add_distrib, Finset.mul_sum]

/-- **The pointwise energy inequality.** With `G = M V + E` (the product rule for the difference
quotient of the flux) and `∇χ = z² V + 2 z w g` (the gradient of `ζ² D_s^k u`),
`z² |V|² / 2 ≤ G · ∇χ + (4Λ² + 6) K² w² + 3 L² |p|²`. -/
private theorem ih2_energy_pointwise {Λ L K z w : ℝ} {M : Mat d} {V E p g : Vec d}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hcoer : euclideanSq V ≤ dot V (M *ᵥ V))
    (hbd : euclideanSq (M *ᵥ V) ≤ Λ ^ 2 * euclideanSq V)
    (hE : euclideanSq E ≤ L ^ 2 * euclideanSq p) (hg : euclideanSq g ≤ K ^ 2) :
    z ^ 2 * euclideanSq V / 2 ≤ dot (M *ᵥ V + E) (z ^ 2 • V + (2 * z * w) • g) +
      (4 * Λ ^ 2 + 6) * K ^ 2 * w ^ 2 + 3 * L ^ 2 * euclideanSq p := by
  have hexp : dot (M *ᵥ V + E) (z ^ 2 • V + (2 * z * w) • g) =
      z ^ 2 * dot V (M *ᵥ V) + dot (z • (M *ᵥ V)) ((2 * w) • g) + dot (z • E) (z • V) +
        dot (z • E) ((2 * w) • g) := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hz2 : z ^ 2 ≤ 1 := pow_le_one₀ hz0 hz1
  have hS := ih2_euclideanSq_nonneg V
  have hES := ih2_euclideanSq_nonneg E
  have hG := ih2_euclideanSq_nonneg g
  have ht : (0 : ℝ) < 1 / (2 * (Λ ^ 2 + 1)) := by positivity
  have h1 := ih2_abs_dot_le ht (z • (M *ᵥ V)) ((2 * w) • g)
  have h2 := ih2_abs_dot_le (by norm_num : (0 : ℝ) < 4) (z • E) (z • V)
  have h3 := ih2_abs_dot_le one_pos (z • E) ((2 * w) • g)
  simp only [ih2_euclideanSq_smul] at h1 h2 h3
  have e1 : 1 / (2 * (Λ ^ 2 + 1)) / 2 * (z ^ 2 * euclideanSq (M *ᵥ V)) ≤
      z ^ 2 * euclideanSq V / 4 := by
    have hzM : z ^ 2 * euclideanSq (M *ᵥ V) ≤ z ^ 2 * (Λ ^ 2 * euclideanSq V) :=
      mul_le_mul_of_nonneg_left hbd (sq_nonneg z)
    have hq : Λ ^ 2 / (Λ ^ 2 + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc 1 / (2 * (Λ ^ 2 + 1)) / 2 * (z ^ 2 * euclideanSq (M *ᵥ V))
        ≤ 1 / (2 * (Λ ^ 2 + 1)) / 2 * (z ^ 2 * (Λ ^ 2 * euclideanSq V)) :=
          mul_le_mul_of_nonneg_left hzM (by positivity)
      _ = z ^ 2 * euclideanSq V / 4 * (Λ ^ 2 / (Λ ^ 2 + 1)) := by field_simp; ring
      _ ≤ z ^ 2 * euclideanSq V / 4 := mul_le_of_le_one_right (by positivity) hq
  have hwg : (2 * w) ^ 2 * euclideanSq g ≤ 4 * K ^ 2 * w ^ 2 := by
    calc (2 * w) ^ 2 * euclideanSq g ≤ (2 * w) ^ 2 * K ^ 2 :=
          mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = 4 * K ^ 2 * w ^ 2 := by ring
  have e2 : (1 / (2 * (Λ ^ 2 + 1)))⁻¹ / 2 * ((2 * w) ^ 2 * euclideanSq g) ≤
      4 * (Λ ^ 2 + 1) * K ^ 2 * w ^ 2 := by
    rw [one_div, inv_inv]
    calc 2 * (Λ ^ 2 + 1) / 2 * ((2 * w) ^ 2 * euclideanSq g) ≤
        2 * (Λ ^ 2 + 1) / 2 * (4 * K ^ 2 * w ^ 2) :=
          mul_le_mul_of_nonneg_left hwg (by positivity)
      _ = 4 * (Λ ^ 2 + 1) * K ^ 2 * w ^ 2 := by ring
  have hzE : z ^ 2 * euclideanSq E ≤ L ^ 2 * euclideanSq p :=
    (mul_le_of_le_one_left hES hz2).trans hE
  have hc : z ^ 2 * euclideanSq V ≤ z ^ 2 * dot V (M *ᵥ V) :=
    mul_le_mul_of_nonneg_left hcoer (sq_nonneg z)
  rw [hexp]
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  nlinarith [a1.1, a2.1, a3.1, e1, e2, hzE, hc, hwg, sq_nonneg w, sq_nonneg K]

/-! ### `L²` facts -/

private theorem ih2_eLpNorm_two {μ : Measure (Vec d)} {f : Vec d → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (√(∫ x, f x ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Real.sqrt_eq_rpow, one_div]

private theorem ih2_memLp_shift {E : Type*} [NormedAddCommGroup E] {W W' : Set (Vec d)}
    {g : Vec d → E} (hg : MemLp g 2 (volume.restrict W)) {a : Vec d}
    (ha : ∀ x ∈ W', x + a ∈ W) : MemLp (fun x => g (x + a)) 2 (volume.restrict W') := by
  have h := memLp_comp_sub_restrict (U := W) (-a) hg
  simp only [sub_neg_eq_add] at h
  exact h.mono_measure (Measure.restrict_mono (fun x hx => ha x hx) le_rfl)

/-- The flux `B∇u` of an equation in `W` is in `L²(W)`. -/
private theorem ih2_memLp_flux {Λ : ℝ} {W : Set (Vec d)} (hWm : MeasurableSet W)
    {B : Vec d → Mat d} {Du : Vec d → Vec d}
    (hbdd : ∀ x ∈ W, ∀ ξ, euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ)
    (hDu : MemLp Du 2 (volume.restrict W))
    (hloc : ∀ i, LocallyIntegrableOn (fun x => (B x *ᵥ Du x) i) W volume) :
    MemLp (fun x => B x *ᵥ Du x) 2 (volume.restrict W) := by
  refine MemLp.of_eval fun i => ?_
  have hm : AEStronglyMeasurable (fun x => (B x *ᵥ Du x) i) (volume.restrict W) :=
    (hloc i).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  refine ((integrable_dot_of_memLp_two hDu hDu).const_mul (Λ ^ 2)).mono' (hm.pow 2) ?_
  filter_upwards [ae_restrict_mem hWm] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (ih2_sq_le_euclideanSq _ i).trans (ih2_euclideanSq_le_mul (hbdd x hx (Du x)))

private theorem ih2_gradient_eq_zero {φ : Vec d → ℝ} {x : Vec d} (hx : x ∉ tsupport φ) :
    gradient φ x = 0 := by
  funext i
  simp [gradient, coordinateDerivative, fderiv_of_notMem_tsupport ℝ hx]

private theorem ih2_memLp_gradient {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (V : Set (Vec d)) :
    MemLp (gradient φ) 2 (volume.restrict V) :=
  MemLp.of_eval fun i => (((hφ.continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (unitVector i))).restrict V

private theorem ih2_mem_tsupport_of_shift {φ : Vec d → ℝ} {c y : Vec d}
    (hy : y ∈ tsupport fun z => φ (z + c)) : y + c ∈ tsupport φ :=
  closure_minimal (t := (fun z => z + c) ⁻¹' tsupport φ) (fun _ hz => subset_tsupport φ hz)
    ((isClosed_tsupport φ).preimage (continuous_id.add continuous_const)) hy

/-- A translation of the variable in a set integral of a function vanishing off `T`. -/
private theorem ih2_setIntegral_comp_add {W W' T : Set (Vec d)} {a : Vec d}
    (hT : ∀ x ∈ T, x + a ∈ W) (hTW' : T ⊆ W') (P : Vec d → Vec d → ℝ)
    (hP : ∀ y z, z ∉ T → P y z = 0) :
    ∫ x in W, P x (x + -a) = ∫ x in W', P (x + a) x := by
  have e := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
    (fun x => P x (x + -a)) a
  simp only [add_neg_cancel_right] at e
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hP x _ fun h => hx (by
      simpa using hT _ h),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hP _ x fun h => hx (hTW' h), e]

private theorem ih2_tendsto_setIntegral_mul {U : Set (Vec d)} {f χ : Vec d → ℝ}
    {v : ℕ → Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) (hχ : MemLp χ 2 (volume.restrict U))
    (hv : ∀ n, MemLp (v n) 2 (volume.restrict U))
    (hlim : Tendsto (fun n => ∫ x in U, (v n x - χ x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in U, f x * v n x) atTop (𝓝 (∫ x in U, f x * χ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbd : ∀ n, ‖(∫ x in U, f x * v n x) - ∫ x in U, f x * χ x‖ ≤
      √(∫ x in U, f x ^ 2) * √(∫ x in U, (v n x - χ x) ^ 2) := by
    intro n
    have i1 : Integrable (fun x => f x * v n x) (volume.restrict U) := hf.integrable_mul (hv n)
    have i2 : Integrable (fun x => f x * χ x) (volume.restrict U) := hf.integrable_mul hχ
    rw [← integral_sub i1 i2, Real.norm_eq_abs]
    have h := abs_setIntegral_mul_le hf ((hv n).sub hχ)
    simp only [Pi.sub_apply, mul_sub] at h
    exact h
  have hlim2 : Tendsto (fun n => √(∫ x in U, f x ^ 2) * √(∫ x in U, (v n x - χ x) ^ 2))
      atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp hlim).const_mul (√(∫ x in U, f x ^ 2))
    simpa using h
  exact squeeze_zero (fun n => norm_nonneg _) hbd hlim2

/-! ### The weak equation: tests in `H¹₀` and difference quotients -/

/-- **Testing the weak equation with `H¹₀`.** If `∇·F = f` weakly in `U` with `F, f ∈ L²(U)`, then
`∫_U F · g = -∫_U f χ` for every `χ ∈ H¹₀(U)` with gradient `g`. -/
theorem HasWeakDivergence.setIntegral_dot_eq_neg_of_H01 {U : Set (Vec d)} {F : Vec d → Vec d}
    {f : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U)) (hf : MemLp f 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U F f) {χ : Vec d → ℝ} {g : Vec d → Vec d} (hχ : H01 U χ g) :
    ∫ x in U, dot (F x) (g x) = -∫ x in U, f x * χ x := by
  obtain ⟨hχ2, hg2, -, v, hv, hvl, hvg⟩ := hχ
  have hgv : ∀ n, MemLp (gradient (v n)) 2 (volume.restrict U) := fun n =>
    ih2_memLp_gradient (hv n).1 (hv n).2.1 U
  have hvL : ∀ n, MemLp (v n) 2 (volume.restrict U) := fun n =>
    ((hv n).1.continuous.memLp_of_hasCompactSupport (hv n).2.1).restrict U
  have hsplit : ∀ G : Vec d → Vec d, MemLp G 2 (volume.restrict U) →
      ∫ x in U, dot (F x) (G x) = ∑ i, ∫ x in U, F x i * G x i := fun G hG => by
    simp only [dot]
    exact integral_finsetSum _ fun i _ => (hF.eval i).integrable_mul (hG.eval i)
  have h1 : Tendsto (fun n => ∫ x in U, dot (F x) (gradient (v n) x)) atTop
      (𝓝 (∫ x in U, dot (F x) (g x))) := by
    rw [hsplit g hg2]
    refine (tendsto_finsetSum _ fun i _ => ?_).congr'
      (Eventually.of_forall fun n => (hsplit _ (hgv n)).symm)
    refine ih2_tendsto_setIntegral_mul (hF.eval i) (hg2.eval i) (fun n => (hgv n).eval i) ?_
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hvg
    exact integral_mono (((hgv n).eval i).sub (hg2.eval i)).integrable_sq
      (integrable_dot_of_memLp_two ((hgv n).sub hg2) ((hgv n).sub hg2))
      fun x => ih2_sq_le_euclideanSq (gradient (v n) x - g x) i
  have h3 : Tendsto (fun n => ∫ x in U, dot (F x) (gradient (v n) x)) atTop
      (𝓝 (-∫ x in U, f x * χ x)) :=
    (ih2_tendsto_setIntegral_mul hf hχ2 hvL hvl).neg.congr fun n => (hdiv.2.2 _ (hv n)).symm
  exact tendsto_nhds_unique h1 h3

/-- **The equation of a difference quotient.** If `∇·F = f` weakly in `W` with `F, f ∈ L²(W)`, and
`x, x + a ∈ W` for `x ∈ W'`, then `∇·(s⁻¹ (F(· + a) - F)) = s⁻¹ (f(· + a) - f)` weakly in `W'`. -/
theorem HasWeakDivergence.comp_add_sub_smul {W W' : Set (Vec d)} {F : Vec d → Vec d}
    {f : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict W)) (hf : MemLp f 2 (volume.restrict W))
    (hdiv : HasWeakDivergence W F f) {a : Vec d} (s : ℝ) (hW' : ∀ x ∈ W', x ∈ W ∧ x + a ∈ W) :
    HasWeakDivergence W' (fun x => s⁻¹ • (F (x + a) - F x)) fun x => s⁻¹ * (f (x + a) - f x) := by
  have hFa := ih2_memLp_shift hF fun x hx => (hW' x hx).2
  have hfa := ih2_memLp_shift hf fun x hx => (hW' x hx).2
  have hF' : MemLp F 2 (volume.restrict W') :=
    hF.mono_measure (Measure.restrict_mono (fun x hx => (hW' x hx).1) le_rfl)
  have hf' : MemLp f 2 (volume.restrict W') :=
    hf.mono_measure (Measure.restrict_mono (fun x hx => (hW' x hx).1) le_rfl)
  have hG : MemLp (fun x => s⁻¹ • (F (x + a) - F x)) 2 (volume.restrict W') :=
    (hFa.sub hF').const_smul s⁻¹
  have hDf : MemLp (fun x => s⁻¹ * (f (x + a) - f x)) 2 (volume.restrict W') :=
    (hfa.sub hf').const_mul s⁻¹
  refine ⟨fun i => locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hG.eval i).locallyIntegrable one_le_two),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hDf.locallyIntegrable one_le_two),
    fun φ hφ => ?_⟩
  have hφW : tsupport φ ⊆ W := fun x hx => (hW' x (hφ.2.2 hx)).1
  have hψ : IsSpatialTest W fun y => φ (y + -a) := by
    refine ⟨hφ.1.comp (contDiff_id.add contDiff_const),
      hφ.2.1.comp_homeomorph (Homeomorph.addRight (-a)), fun y hy => ?_⟩
    have h1 := (hW' _ (hφ.2.2 (ih2_mem_tsupport_of_shift hy))).2
    rwa [neg_add_cancel_right] at h1
  have hgψ : ∀ y, gradient (fun y => φ (y + -a)) y = gradient φ (y + -a) := fun y =>
    funext fun i => coordinateDerivative_comp_add i φ (-a) y
  have hgL : MemLp (gradient φ) 2 (volume.restrict W') := ih2_memLp_gradient hφ.1 hφ.2.1 W'
  have hφL : MemLp φ 2 (volume.restrict W') :=
    (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict W'
  have hT : ∀ x ∈ tsupport φ, x + a ∈ W := fun x hx => (hW' x (hφ.2.2 hx)).2
  -- the equation tested with the translated test function
  have e1 := hdiv.2.2 _ hψ
  simp only [hgψ] at e1
  have s1 : ∫ x in W, dot (F x) (gradient φ (x + -a)) =
      ∫ x in W', dot (F (x + a)) (gradient φ x) :=
    ih2_setIntegral_comp_add hT hφ.2.2 (fun y z => dot (F y) (gradient φ z)) fun y z hz => by
      simp [ih2_gradient_eq_zero hz, dot]
  have s2 : ∫ x in W, f x * φ (x + -a) = ∫ x in W', f (x + a) * φ x :=
    ih2_setIntegral_comp_add hT hφ.2.2 (fun y z => f y * φ z) fun y z hz => by
      simp [image_eq_zero_of_notMem_tsupport hz]
  rw [s1, s2] at e1
  -- the equation tested with `φ`
  have e0 := hdiv.2.2 φ ⟨hφ.1, hφ.2.1, hφW⟩
  have hvan : ∀ (S : Set (Vec d)) (q : Vec d → ℝ), tsupport φ ⊆ S →
      (∀ x, x ∉ tsupport φ → q x = 0) → ∫ x in S, q x = ∫ x, q x :=
    fun S q hS hq => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hq x fun h => hx (hS h)
  have z1 : ∀ x, x ∉ tsupport φ → dot (F x) (gradient φ x) = 0 := fun x hx => by
    simp [ih2_gradient_eq_zero hx, dot]
  have z2 : ∀ x, x ∉ tsupport φ → f x * φ x = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [hvan W _ hφW z1, hvan W _ hφW z2, ← hvan W' _ hφ.2.2 z1, ← hvan W' _ hφ.2.2 z2] at e0
  have l1 : ∫ x in W', dot (s⁻¹ • (F (x + a) - F x)) (gradient φ x) =
      s⁻¹ * ((∫ x in W', dot (F (x + a)) (gradient φ x)) -
        ∫ x in W', dot (F x) (gradient φ x)) := by
    rw [← integral_sub (integrable_dot_of_memLp_two hFa hgL) (integrable_dot_of_memLp_two hF' hgL),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have l2 : ∫ x in W', s⁻¹ * (f (x + a) - f x) * φ x =
      s⁻¹ * ((∫ x in W', f (x + a) * φ x) - ∫ x in W', f x * φ x) := by
    have i1 : Integrable (fun x => f (x + a) * φ x) (volume.restrict W') := hfa.integrable_mul hφL
    have i2 : Integrable (fun x => f x * φ x) (volume.restrict W') := hf'.integrable_mul hφL
    rw [← integral_sub i1 i2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  rw [l1, l2, e1, e0]
  ring

/-- The source term after the discrete integration by parts:
`|∫_{W'} D_s^k f χ| ≤ ‖f‖_{L²(W)} ‖∂_k χ‖_{L²(W')}` for `χ ∈ H¹₀(W')` vanishing off `W'`. -/
private theorem ih2_abs_integral_dq_mul_le {W W' : Set (Vec d)} (hWm : MeasurableSet W)
    (hW'o : IsOpen W') (hW'b : Bornology.IsBounded W') {k : Fin d} {s : ℝ}
    (hW' : ∀ x ∈ W', x ∈ W ∧ x + s • unitVector k ∈ W) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict W)) {χ : Vec d → ℝ} {Dχ : Vec d → Vec d}
    (hχ : H01 W' χ Dχ) (hχ0 : ∀ x ∉ W', χ x = 0) :
    |∫ x in W', differenceQuotient k s f x * χ x| ≤
      √(∫ x in W, f x ^ 2) * √(∫ x in W', Dχ x k ^ 2) := by
  obtain ⟨g, hgdef⟩ : ∃ g : Vec d → ℝ, g = W.indicator f := ⟨_, rfl⟩
  have hgL : MemLp g 2 volume := hgdef ▸ (memLp_indicator_iff_restrict hWm).2 hf
  have hχi : W'.indicator χ = χ := by
    refine indicator_eq_self.2 fun x hx => ?_
    by_contra hx'
    exact hx (hχ0 x hx')
  have hχL : MemLp χ 2 volume := by
    rw [← hχi]
    exact (memLp_indicator_iff_restrict hW'o.measurableSet).2 hχ.1
  have e1 : ∫ x in W', differenceQuotient k s f x * χ x =
      ∫ x, differenceQuotient k s g x * χ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := W')
      (f := fun x => differenceQuotient k s g x * χ x) fun x hx => by
        simp only [hχ0 x hx, mul_zero]]
    refine setIntegral_congr_fun hW'o.measurableSet fun x hx => ?_
    simp only [differenceQuotient, hgdef, indicator_of_mem (hW' x hx).1,
      indicator_of_mem (hW' x hx).2]
  have hχs : MemLp (fun x => χ (x - s • unitVector k)) 2 volume :=
    hχL.comp_measurePreserving (measurePreserving_sub_right volume _)
  rw [e1, integral_differenceQuotient_mul_eq_neg (hgL.integrable_mul hχL)
    (hgL.integrable_mul hχs), abs_neg]
  have hDχ : MemLp (differenceQuotient k (-s) χ) 2 volume := by
    have h1 : MemLp (fun x => χ (x + (-s) • unitVector k)) 2 volume :=
      hχL.comp_measurePreserving (measurePreserving_add_right volume _)
    convert (h1.sub hχL).mul_const (-s)⁻¹ using 1
    funext x
    simp only [differenceQuotient, div_eq_mul_inv, Pi.sub_apply]
  have hcs := abs_setIntegral_mul_le (U := univ) (hgL.restrict univ) (hDχ.restrict univ)
  simp only [Measure.restrict_univ] at hcs
  have hgsq : ∫ x, g x ^ 2 = ∫ x in W, f x ^ 2 := by
    rw [← integral_indicator hWm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ W <;> simp [hgdef, hx]
  have hb := eLpNorm_differenceQuotient_indicator_le hW'o hW'b hχ k (-s)
  rw [hχi, ih2_eLpNorm_two hDχ, ih2_eLpNorm_two (hχ.2.1.eval k)] at hb
  have hb' := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 hb
  rw [hgsq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _))

/-! ### The energy estimate for the difference quotients -/

/-- **The difference quotient estimate.** For `0 < |s|` with `W' + t e_k ⊆ W` for `|t| ≤ |s|`, and a
cutoff `ζ` supported in `W'`, equal to one on `U`, with `|∇ζ| ≤ K`:
`‖D_s^k ∂_j u‖²_{L²(U)} ≤ C (‖∇u‖²_{L²(W)} + ‖h‖²_{L²(W)})`. -/
private theorem ih2_energy {Λ L K : ℝ} {W W' U : Set (Vec d)} (hW : IsOpen W) (hW'o : IsOpen W')
    (hW'b : Bornology.IsBounded W') (hU : IsOpen U) {B : Vec d → Mat d}
    (hcoer : ∀ x ∈ W, ∀ ξ, euclideanSq ξ ≤ dot ξ (B x *ᵥ ξ))
    (hbdd : ∀ x ∈ W, ∀ ξ, euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ)
    (hLip : ∀ x ∈ W, ∀ y ∈ W, ∀ ξ,
      euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζW' : tsupport ζ ⊆ W') (hζ01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζK : ∀ x, euclideanNorm (gradient ζ x) ≤ K) (hζU : ∀ x ∈ U, ζ x = 1)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} {h : Vec d → ℝ} (hu : H1 W u Du)
    (hh : MemLp h 2 (volume.restrict W))
    (heq : HasWeakDivergence W (fun x => B x *ᵥ Du x) (fun x => -h x))
    {k : Fin d} {s : ℝ} (hs : s ≠ 0)
    (hshift : ∀ t, |t| ≤ |s| → ∀ x ∈ W', x + t • unitVector k ∈ W) (j : Fin d) :
    eLpNorm (differenceQuotient k s fun x => Du x j) 2 (volume.restrict U) ≤
      ENNReal.ofReal √((8 + 4 * ((4 * Λ ^ 2 + 7) * K ^ 2 + 3 * L ^ 2)) *
        ((∫ x in W, euclideanSq (Du x)) + ∫ x in W, h x ^ 2)) := by
  obtain ⟨a, ha⟩ : ∃ a : Vec d, a = s • unitVector k := ⟨_, rfl⟩
  have hxW : ∀ x ∈ W', x ∈ W := fun x hx => by simpa using hshift 0 (by simp) x hx
  have hxaW : ∀ x ∈ W', x + a ∈ W := fun x hx => by rw [ha]; exact hshift s le_rfl x hx
  have hW'm := hW'o.measurableSet
  have hWm := hW.measurableSet
  have hUW' : U ⊆ W' := fun x hx =>
    hζW' (subset_tsupport ζ (Function.mem_support.2 (by rw [hζU x hx]; exact one_ne_zero)))
  have hζ0 : ∀ x ∉ W', ζ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hζW' h')
  have hζ2 : ∀ x, ζ x ^ 2 ≤ 1 := fun x => pow_le_one₀ (hζ01 x).1 (hζ01 x).2
  have hζd : Differentiable ℝ ζ := hζ.differentiable (by simp)
  -- the flux and the differenced equation
  have hF := ih2_memLp_flux hWm hbdd hu.2.1 heq.1
  obtain ⟨G, hGdef⟩ : ∃ G : Vec d → Vec d,
      G = fun x => s⁻¹ • (B (x + a) *ᵥ Du (x + a) - B x *ᵥ Du x) := ⟨_, rfl⟩
  have hdiv := heq.comp_add_sub_smul hF (hh.neg : MemLp (fun x => -h x) 2 _) s
    fun x hx => ⟨hxW x hx, hxaW x hx⟩
  rw [← hGdef] at hdiv
  have hGm : MemLp G 2 (volume.restrict W') := by
    rw [hGdef]
    exact ((ih2_memLp_shift hF hxaW).sub
      (hF.mono_measure (Measure.restrict_mono hxW le_rfl))).const_smul s⁻¹
  have hfm : MemLp (fun x => s⁻¹ * (-h (x + a) - -h x)) 2 (volume.restrict W') :=
    ((ih2_memLp_shift hh.neg hxaW).sub
      (hh.neg.mono_measure (Measure.restrict_mono hxW le_rfl))).const_mul s⁻¹
  -- the difference quotient `w = D_s^k u` and the test `χ = ζ² w`
  obtain ⟨w, hwdef⟩ : ∃ w : Vec d → ℝ, w = fun x => s⁻¹ * (u (x + a) - u x) := ⟨_, rfl⟩
  obtain ⟨Dw, hDwdef⟩ : ∃ Dw : Vec d → Vec d, Dw = fun x => s⁻¹ • (Du (x + a) - Du x) :=
    ⟨_, rfl⟩
  have hw : H1 W' w Dw := by
    have h1 : H1 W' (fun x => u (x + a)) (fun x => Du (x + a)) :=
      H1.comp_add_of_isOpen hW'o a (hu.mono fun x hx => by simpa using hxaW _ hx)
    rw [hwdef, hDwdef]
    exact (h1.sub (hu.mono hxW)).const_mul s⁻¹
  have hχ := h01_cutoff_mul_of_isOpen hW'o hw.1 (fun i => hw.2.1.eval i) hw.2.2 (hζ.mul hζ)
    (show HasCompactSupport fun x => ζ x * ζ x from hζc.mul_right)
    ((tsupport_mul_subset_left (f := ζ) (g := ζ)).trans hζW')
  obtain ⟨Dχ, hDχdef⟩ : ∃ Dχ : Vec d → Vec d,
      Dχ = fun x => (ζ x * ζ x) • Dw x + w x • gradient (fun y => ζ y * ζ y) x := ⟨_, rfl⟩
  rw [← hDχdef] at hχ
  have hgη : ∀ x, gradient (fun y => ζ y * ζ y) x = (2 * ζ x) • gradient ζ x := fun x => by
    rw [TwoScale.gradient_mul_of_differentiable hζd hζd x]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hDχx : ∀ x, Dχ x = ζ x ^ 2 • Dw x + (2 * ζ x * w x) • gradient ζ x := fun x => by
    rw [hDχdef]
    simp only [hgη]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- the tested equation
  have hpair := HasWeakDivergence.setIntegral_dot_eq_neg_of_H01 hGm hfm hdiv hχ
  have hR0 : -∫ x in W', s⁻¹ * (-h (x + a) - -h x) * (ζ x * ζ x * w x) =
      ∫ x in W', differenceQuotient k s h x * (ζ x * ζ x * w x) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [differenceQuotient, ← ha]
    field_simp
    ring
  have hRb := ih2_abs_integral_dq_mul_le hWm hW'o hW'b
    (fun x hx => ⟨hxW x hx, by rw [← ha]; exact hxaW x hx⟩) hh hχ
    fun x hx => by rw [hζ0 x hx, zero_mul, zero_mul]
  rw [← hR0, ← hpair] at hRb
  -- integrability
  have hDuW' : MemLp Du 2 (volume.restrict W') :=
    hu.2.1.mono_measure (Measure.restrict_mono hxW le_rfl)
  have iX : Integrable (fun x => ζ x ^ 2 * euclideanSq (Dw x)) (volume.restrict W') :=
    (integrable_dot_of_memLp_two hw.2.1 hw.2.1).bdd_mul (c := 1)
      (hζ.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hζ2 x)
  have iP : Integrable (fun x => dot (G x) (Dχ x)) (volume.restrict W') :=
    integrable_dot_of_memLp_two hGm hχ.2.1
  have iw : Integrable (fun x => w x ^ 2) (volume.restrict W') := hw.1.integrable_sq
  have iu : Integrable (fun x => euclideanSq (Du x)) (volume.restrict W') :=
    integrable_dot_of_memLp_two hDuW' hDuW'
  -- the pointwise energy inequality
  have hpt : ∀ x ∈ W', ζ x ^ 2 * euclideanSq (Dw x) / 2 ≤ dot (G x) (Dχ x) +
      (4 * Λ ^ 2 + 6) * K ^ 2 * w x ^ 2 + 3 * L ^ 2 * euclideanSq (Du x) := by
    intro x hx
    have hGx : G x = B (x + a) *ᵥ Dw x + s⁻¹ • ((B (x + a) - B x) *ᵥ Du x) := by
      rw [hGdef, hDwdef]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec_smul,
        Matrix.mulVec_sub, Matrix.sub_mulVec]
      ring
    have hE : euclideanSq (s⁻¹ • ((B (x + a) - B x) *ᵥ Du x)) ≤ L ^ 2 * euclideanSq (Du x) := by
      rw [ih2_euclideanSq_smul]
      have h1 := hLip (x + a) (hxaW x hx) x (hxW x hx) (Du x)
      have hn : euclideanNorm a = |s| := by rw [ha, ih2_euclideanNorm_smul_unitVector]
      rw [add_sub_cancel_left, hn] at h1
      have h2 := ih2_euclideanSq_le_mul (c := L * |s|) h1
      calc s⁻¹ ^ 2 * euclideanSq ((B (x + a) - B x) *ᵥ Du x) ≤
          s⁻¹ ^ 2 * ((L * |s|) ^ 2 * euclideanSq (Du x)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = L ^ 2 * euclideanSq (Du x) := by
            rw [mul_pow, sq_abs]
            field_simp
    rw [hGx, hDχx x]
    exact ih2_energy_pointwise (hζ01 x).1 (hζ01 x).2 (hcoer (x + a) (hxaW x hx) _)
      (ih2_euclideanSq_le_mul (hbdd (x + a) (hxaW x hx) _)) hE
      (ih2_euclideanSq_le_of_le (hζK x))
  have iw' : Integrable (fun x => (4 * Λ ^ 2 + 6) * K ^ 2 * w x ^ 2) (volume.restrict W') :=
    iw.const_mul _
  have iu' : Integrable (fun x => 3 * L ^ 2 * euclideanSq (Du x)) (volume.restrict W') :=
    iu.const_mul _
  have iPw : Integrable (fun x => dot (G x) (Dχ x) + (4 * Λ ^ 2 + 6) * K ^ 2 * w x ^ 2)
      (volume.restrict W') := iP.add iw'
  have iall : Integrable (fun x => dot (G x) (Dχ x) + (4 * Λ ^ 2 + 6) * K ^ 2 * w x ^ 2 +
      3 * L ^ 2 * euclideanSq (Du x)) (volume.restrict W') := iPw.add iu'
  have iX2 : Integrable (fun x => ζ x ^ 2 * euclideanSq (Dw x) / 2) (volume.restrict W') :=
    iX.div_const 2
  have hmain : ∫ x in W', ζ x ^ 2 * euclideanSq (Dw x) / 2 ≤ ∫ x in W',
      (dot (G x) (Dχ x) + (4 * Λ ^ 2 + 6) * K ^ 2 * w x ^ 2 + 3 * L ^ 2 * euclideanSq (Du x)) :=
    integral_mono_ae iX2 iall
      (by filter_upwards [ae_restrict_mem hW'm] with x hx using hpt x hx)
  rw [integral_div, integral_add iPw iu', integral_add iP iw', integral_const_mul,
    integral_const_mul] at hmain
  -- the bound of `∂_k χ`
  have hZ : ∫ x in W', Dχ x k ^ 2 ≤
      2 * (∫ x in W', ζ x ^ 2 * euclideanSq (Dw x)) + 8 * K ^ 2 * ∫ x in W', w x ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iX.const_mul _)
      (iw.const_mul _)]
    refine integral_mono (hχ.2.1.eval k).integrable_sq ((iX.const_mul _).add (iw.const_mul _))
      fun x => ?_
    have e : Dχ x k = ζ x ^ 2 * Dw x k + 2 * ζ x * w x * gradient ζ x k := by
      rw [hDχx x]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have a1 : (ζ x ^ 2 * Dw x k) ^ 2 ≤ ζ x ^ 2 * euclideanSq (Dw x) := by
      calc (ζ x ^ 2 * Dw x k) ^ 2 = ζ x ^ 2 * (ζ x ^ 2 * Dw x k ^ 2) := by ring
        _ ≤ ζ x ^ 2 * (1 * euclideanSq (Dw x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hζ2 x) (ih2_sq_le_euclideanSq _ k)
              (sq_nonneg _) zero_le_one) (sq_nonneg _)
        _ = ζ x ^ 2 * euclideanSq (Dw x) := by ring
    have a2 : (2 * ζ x * w x * gradient ζ x k) ^ 2 ≤ 4 * K ^ 2 * w x ^ 2 := by
      have hg := (ih2_sq_le_euclideanSq (gradient ζ x) k).trans
        (ih2_euclideanSq_le_of_le (hζK x))
      calc (2 * ζ x * w x * gradient ζ x k) ^ 2 =
          4 * w x ^ 2 * (ζ x ^ 2 * gradient ζ x k ^ 2) := by ring
        _ ≤ 4 * w x ^ 2 * (1 * K ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hζ2 x) hg (sq_nonneg _) zero_le_one)
              (by positivity)
        _ = 4 * K ^ 2 * w x ^ 2 := by ring
    change Dχ x k ^ 2 ≤ 2 * (ζ x ^ 2 * euclideanSq (Dw x)) + 8 * K ^ 2 * w x ^ 2
    rw [e]
    nlinarith [sq_nonneg (ζ x ^ 2 * Dw x k - 2 * ζ x * w x * gradient ζ x k)]
  -- the bound of `w` by `∂_k u`
  have hYw : ∫ x in W', w x ^ 2 ≤ ∫ x in W, euclideanSq (Du x) := by
    have hb := IsW1p.eLpNorm_differenceQuotient_le hW (hu : IsW1p W 2 u Du) k hshift
    have hdq : differenceQuotient k s u = w := by
      funext x
      simp only [hwdef, ha, differenceQuotient, div_eq_inv_mul]
    rw [hdq, ih2_eLpNorm_two hw.1, ih2_eLpNorm_two (hu.2.1.eval k)] at hb
    have hb' := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 hb
    refine ((Real.sqrt_le_sqrt_iff (integral_nonneg fun x => sq_nonneg _)).1 hb').trans ?_
    exact integral_mono (hu.2.1.eval k).integrable_sq (integrable_dot_of_memLp_two hu.2.1 hu.2.1)
      fun x => ih2_sq_le_euclideanSq (Du x) k
  have hYu : ∫ x in W', euclideanSq (Du x) ≤ ∫ x in W, euclideanSq (Du x) :=
    setIntegral_mono_set (integrable_dot_of_memLp_two hu.2.1 hu.2.1)
      (Eventually.of_forall fun x => ih2_euclideanSq_nonneg _)
      (show W' ⊆ W from hxW).eventuallyLE
  -- the absorption
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ x in W', ζ x ^ 2 * euclideanSq (Dw x) := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = ∫ x in W', Dχ x k ^ 2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ∫ x in W, h x ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ x in W, euclideanSq (Du x) := ⟨_, rfl⟩
  obtain ⟨Yw, hYwd⟩ : ∃ Yw, Yw = ∫ x in W', w x ^ 2 := ⟨_, rfl⟩
  obtain ⟨Yu, hYud⟩ : ∃ Yu, Yu = ∫ x in W', euclideanSq (Du x) := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = ∫ x in W', dot (G x) (Dχ x) := ⟨_, rfl⟩
  rw [← hX, ← hPd, ← hYwd, ← hYud] at hmain
  rw [← hZd, ← hX, ← hYwd] at hZ
  rw [← hYwd, ← hY] at hYw
  rw [← hYud, ← hY] at hYu
  rw [← hPd, ← hH, ← hZd] at hRb
  have hH0 : 0 ≤ H := hH ▸ integral_nonneg fun x => sq_nonneg _
  have hZ0 : 0 ≤ Z := hZd ▸ integral_nonneg fun x => sq_nonneg _
  have hY0 : 0 ≤ Y := hY ▸ integral_nonneg fun x => ih2_euclideanSq_nonneg _
  have hYw0 : 0 ≤ Yw := hYwd ▸ integral_nonneg fun x => sq_nonneg _
  have hsq : √H * √Z ≤ 2 * H + Z / 8 := by
    have h1 := Real.sq_sqrt hH0
    have h2 := Real.sq_sqrt hZ0
    nlinarith [sq_nonneg (4 * √H - √Z)]
  have hP : P ≤ 2 * H + Z / 8 := ((le_abs_self P).trans hRb).trans hsq
  have f1 : (K ^ 2 + (4 * Λ ^ 2 + 6) * K ^ 2) * Yw ≤ (K ^ 2 + (4 * Λ ^ 2 + 6) * K ^ 2) * Y :=
    mul_le_mul_of_nonneg_left hYw (by positivity)
  have f2 : 3 * L ^ 2 * Yu ≤ 3 * L ^ 2 * Y := mul_le_mul_of_nonneg_left hYu (by positivity)
  have f3 : 0 ≤ ((4 * Λ ^ 2 + 7) * K ^ 2 + 3 * L ^ 2) * H := by positivity
  have hXb : X ≤ (8 + 4 * ((4 * Λ ^ 2 + 7) * K ^ 2 + 3 * L ^ 2)) * (Y + H) := by
    nlinarith [f1, f2, f3, hY0, hH0, hmain, hP, hZ]
  -- the bound on `U`
  have hmemU : MemLp (differenceQuotient k s fun x => Du x j) 2 (volume.restrict U) := by
    have h1 := (hw.2.1.eval j).mono_measure (Measure.restrict_mono hUW' le_rfl)
    convert h1 using 1
    funext x
    simp only [hDwdef, ha, differenceQuotient, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      div_eq_inv_mul]
  rw [ih2_eLpNorm_two hmemU, ← hY, ← hH]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  calc ∫ x in U, differenceQuotient k s (fun x => Du x j) x ^ 2
      ≤ ∫ x in U, ζ x ^ 2 * euclideanSq (Dw x) := by
        refine setIntegral_mono_on hmemU.integrable_sq (IntegrableOn.mono_set iX hUW') hU.measurableSet
          fun x hx => ?_
        have e : differenceQuotient k s (fun x => Du x j) x = Dw x j := by
          simp only [hDwdef, ha, differenceQuotient, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            div_eq_inv_mul]
        rw [e, hζU x hx, one_pow, one_mul]
        exact ih2_sq_le_euclideanSq _ j
    _ ≤ X := hX ▸ setIntegral_mono_set iX
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (ih2_euclideanSq_nonneg _))
        hUW'.eventuallyLE
    _ ≤ _ := hXb

/-! ### Lemma B.17 for Lipschitz coefficients -/

/-- **The interior `H²` estimate with a cutoff** (Lemma B.17 for `-∇·(B∇u) = h` with Lipschitz `B`).
Let `B` satisfy `|ξ|² ≤ ξ·B(x)ξ`, `|B(x)ξ| ≤ Λ|ξ|` and `|(B(x) - B(y))ξ| ≤ L|x - y||ξ|` in the
open set `W`, let `u ∈ H¹(W)` solve `-∇·(B∇u) = h` with `h ∈ L²(W)`, and let `ζ` be smooth with compact
support in `W`, `0 ≤ ζ ≤ 1`, `|∇ζ| ≤ K` and `ζ = 1` on the open set `U`. Then `u ∈ H²(U)` and
`‖∂_k ∂_j u‖²_{L²(U)} ≤ C (‖∇u‖²_{L²(W)} + ‖h‖²_{L²(W)})` with
`C = 8 + 4 ((4Λ² + 7) K² + 3 L²)`. -/
theorem exists_isW2p_of_hasWeakDivergence_of_cutoff {Λ L K : ℝ} {W U : Set (Vec d)}
    (hW : IsOpen W) (hU : IsOpen U) {B : Vec d → Mat d}
    (hcoer : ∀ x ∈ W, ∀ ξ, euclideanSq ξ ≤ dot ξ (B x *ᵥ ξ))
    (hbdd : ∀ x ∈ W, ∀ ξ, euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ)
    (hLip : ∀ x ∈ W, ∀ y ∈ W, ∀ ξ,
      euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζW : tsupport ζ ⊆ W) (hζ01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζK : ∀ x, euclideanNorm (gradient ζ x) ≤ K) (hζU : ∀ x ∈ U, ζ x = 1)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} {h : Vec d → ℝ} (hu : H1 W u Du)
    (hh : MemLp h 2 (volume.restrict W))
    (heq : HasWeakDivergence W (fun x => B x *ᵥ Du x) (fun x => -h x)) :
    ∃ D2u : Fin d → Vec d → Vec d, IsW2p U 2 u Du D2u ∧ ∀ j k : Fin d,
      ∫ x in U, D2u j x k ^ 2 ≤ (8 + 4 * ((4 * Λ ^ 2 + 7) * K ^ 2 + 3 * L ^ 2)) *
        ((∫ x in W, euclideanSq (Du x)) + ∫ x in W, h x ^ 2) := by
  obtain ⟨ε, hε, hεW⟩ := IsCompact.exists_cthickening_subset_open hζc hW hζW
  have hW'o : IsOpen (Metric.thickening (ε / 2) (tsupport ζ)) := Metric.isOpen_thickening
  have hW'b : Bornology.IsBounded (Metric.thickening (ε / 2) (tsupport ζ)) :=
    (IsCompact.isBounded hζc).thickening
  have hζW' : tsupport ζ ⊆ Metric.thickening (ε / 2) (tsupport ζ) :=
    Metric.self_subset_thickening (half_pos hε) _
  have hUW : U ⊆ W := fun x hx =>
    hζW (subset_tsupport ζ (Function.mem_support.2 (by rw [hζU x hx]; exact one_ne_zero)))
  have hshift : ∀ k : Fin d, ∀ s : ℝ, |s| < ε / 2 → ∀ t, |t| ≤ |s| →
      ∀ x ∈ Metric.thickening (ε / 2) (tsupport ζ), x + t • unitVector k ∈ W := by
    intro k s hs t ht x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx
    refine hεW (Metric.mem_cthickening_of_dist_le _ y ε _ hy ?_)
    calc dist (x + t • unitVector k) y ≤ dist (x + t • unitVector k) x + dist x y :=
          dist_triangle _ _ _
      _ = ‖t • unitVector k‖ + dist x y := by rw [dist_self_add_left]
      _ ≤ ε := by
          rw [norm_smul, ih2_norm_unitVector, mul_one, Real.norm_eq_abs]
          linarith
  obtain ⟨D2u, hD, hDb⟩ := exists_isW2p_of_eLpNorm_differenceQuotient_le hU
    (hu.mono hUW : H1 U u Du)
    (M := fun _ _ => ENNReal.ofReal √((8 + 4 * ((4 * Λ ^ 2 + 7) * K ^ 2 + 3 * L ^ 2)) *
      ((∫ x in W, euclideanSq (Du x)) + ∫ x in W, h x ^ 2)))
    (fun _ _ => ENNReal.ofReal_ne_top) (half_pos hε) fun j k s hs0 hs V hV =>
      (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => by
        simpa using hV 0 (by simp) x hx) le_rfl)).trans
      (ih2_energy hW hW'o hW'b hU hcoer hbdd hLip hζ hζc hζW' hζ01 hζK hζU hu hh heq hs0
        (hshift k s hs) j)
  refine ⟨D2u, hD, fun j k => ?_⟩
  have hb := hDb j k
  rw [ih2_eLpNorm_two ((hD.2 j).2.1.eval k)] at hb
  have hC : 0 ≤ (8 + 4 * ((4 * Λ ^ 2 + 7) * K ^ 2 + 3 * L ^ 2)) *
      ((∫ x in W, euclideanSq (Du x)) + ∫ x in W, h x ^ 2) := by
    have hY0 : 0 ≤ ∫ x in W, euclideanSq (Du x) :=
      integral_nonneg fun x => ih2_euclideanSq_nonneg _
    have hH0 : 0 ≤ ∫ x in W, h x ^ 2 := integral_nonneg fun x => sq_nonneg _
    exact mul_nonneg (by positivity) (add_nonneg hY0 hH0)
  exact (Real.sqrt_le_sqrt_iff hC).1 ((ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 hb)

/-- **The interior `H²` estimate on `V ⋐ W`**: for `V` with compact closure in the open set `W`,
there is `C(V, W, Λ, L)` such that every solution `u ∈ H¹(W)` of `-∇·(B∇u) = h` with `h ∈ L²(W)`,
for `B` elliptic and `L`-Lipschitz in `W` as in `exists_isW2p_of_hasWeakDivergence_of_cutoff`, is in
`H²(V)` with `‖∂_k ∂_j u‖²_{L²(V)} ≤ C (‖∇u‖²_{L²(W)} + ‖h‖²_{L²(W)})`. -/
theorem exists_isW2p_of_hasWeakDivergence_of_isCompact_closure {W V : Set (Vec d)}
    (hW : IsOpen W) (hVc : IsCompact (closure V)) (hVW : closure V ⊆ W) (Λ L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Vec d → Mat d) (u : Vec d → ℝ) (Du : Vec d → Vec d)
      (h : Vec d → ℝ),
      (∀ x ∈ W, ∀ ξ, euclideanSq ξ ≤ dot ξ (B x *ᵥ ξ)) →
      (∀ x ∈ W, ∀ ξ, euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ) →
      (∀ x ∈ W, ∀ y ∈ W, ∀ ξ,
        euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ) →
      H1 W u Du → MemLp h 2 (volume.restrict W) →
      HasWeakDivergence W (fun x => B x *ᵥ Du x) (fun x => -h x) →
      ∃ D2u : Fin d → Vec d → Vec d, IsW2p V 2 u Du D2u ∧ ∀ j k : Fin d,
        ∫ x in V, D2u j x k ^ 2 ≤ C * ((∫ x in W, euclideanSq (Du x)) + ∫ x in W, h x ^ 2) := by
  obtain ⟨ζ, hζ, hζc, hζW, hζ01, hζ1⟩ := exists_cutoff_of_isCompact hW hVc hVW
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, euclideanNorm (gradient ζ x) ≤ K := by
    have hcont : Continuous fun x => euclideanNorm (gradient ζ x) := by
      unfold euclideanNorm euclideanSq dot
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        ((hζ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
          ((hζ.continuous_fderiv (by simp)).clm_apply continuous_const))
    have hcs : HasCompactSupport fun x => euclideanNorm (gradient ζ x) :=
      hζc.mono' fun x hx => by
        by_contra hx'
        exact hx (by simp [ih2_gradient_eq_zero hx', euclideanNorm, euclideanSq, dot])
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
    exact ⟨C, fun x => (Real.le_norm_self _).trans (hC x)⟩
  have hVU : V ⊆ interior {x | ζ x = 1} := fun x hx =>
    mem_interior_iff_mem_nhds.2 ((hζ1 x (subset_closure hx)).mono fun y hy => hy)
  refine ⟨8 + 4 * ((4 * Λ ^ 2 + 7) * K ^ 2 + 3 * L ^ 2), by positivity,
    fun B u Du h hcoer hbdd hLip hu hh heq => ?_⟩
  obtain ⟨D2u, hD, hb⟩ := exists_isW2p_of_hasWeakDivergence_of_cutoff hW isOpen_interior hcoer
    hbdd hLip hζ hζc hζW hζ01 hK
    (fun x hx => (interior_subset hx : x ∈ {y | ζ y = 1})) hu hh heq
  refine ⟨D2u, ⟨hD.1.mono hVU, fun j => (hD.2 j).mono hVU⟩, fun j k => le_trans ?_ (hb j k)⟩
  exact setIntegral_mono_set ((hD.2 j).2.1.eval k).integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _) hVU.eventuallyLE

/-- **Lemma B.17 for Lipschitz coefficients** on balls: if `u ∈ H¹(B_R(z))` solves
`-∇·(B∇u) = h` in `B_R(z)` with `h ∈ L²(B_R(z))`, for `B` elliptic with constants `[1, Λ]` and
`L`-Lipschitz in `B_R(z)`, then `u ∈ H²(B_{R/2}(z))` and
`‖∂_k ∂_j u‖²_{L²(B_{R/2}(z))} ≤ C(Λ, L, R) (‖∇u‖²_{L²(B_R(z))} + ‖h‖²_{L²(B_R(z))})`. -/
theorem exists_isW2p_ball_of_hasWeakDivergence {Λ L : ℝ} {z : Vec d} {R : ℝ} (hR : 0 < R)
    {B : Vec d → Mat d}
    (hcoer : ∀ x ∈ ball z R, ∀ ξ, euclideanSq ξ ≤ dot ξ (B x *ᵥ ξ))
    (hbdd : ∀ x ∈ ball z R, ∀ ξ, euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ)
    (hLip : ∀ x ∈ ball z R, ∀ y ∈ ball z R, ∀ ξ,
      euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} {h : Vec d → ℝ} (hu : H1 (ball z R) u Du)
    (hh : MemLp h 2 (volume.restrict (ball z R)))
    (heq : HasWeakDivergence (ball z R) (fun x => B x *ᵥ Du x) (fun x => -h x)) :
    ∃ D2u : Fin d → Vec d → Vec d, IsW2p (ball z (R / 2)) 2 u Du D2u ∧ ∀ j k : Fin d,
      ∫ x in ball z (R / 2), D2u j x k ^ 2 ≤
        (8 + 4 * ((4 * Λ ^ 2 + 7) * (64 / R) ^ 2 + 3 * L ^ 2)) *
          ((∫ x in ball z R, euclideanSq (Du x)) + ∫ x in ball z R, h x ^ 2) := by
  have hR2 : 0 < R / 2 := half_pos hR
  let φ := PDE.quantitativeBallCutoff z hR2.le (half_lt_self hR)
  have hK : (32 / (R - R / 2) : ℝ) = 64 / R := by
    field_simp
    ring
  refine exists_isW2p_of_hasWeakDivergence_of_cutoff (isOpenBoundedConvexDomain_ball z hR).1
    (isOpenBoundedConvexDomain_ball z hR2).1 hcoer hbdd hLip φ.smooth φ.hasCompactSupport ?_
    (fun x => ⟨φ.nonneg x, φ.le_one x⟩) (fun x => ?_) (fun x hx => ?_) hu hh heq
  · rw [ball_eq_euclideanBall z hR]
    exact φ.tsupport_subset
  · rw [← hK]
    exact φ.gradient_bound x
  · rw [ball_eq_euclideanBall z hR2] at hx
    exact φ.eq_one_on_inner x hx

end QSH
