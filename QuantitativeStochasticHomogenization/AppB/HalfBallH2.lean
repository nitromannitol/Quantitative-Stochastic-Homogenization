import QuantitativeStochasticHomogenization.AppB.InteriorH2
import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.Ch04.Sec05.CubeDecomposition

/-!
# The `H²` estimate at a flat boundary

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.18 on `C^{1,1}` domains, the boundary step of
Grisvard 2.4.2.5: after flattening, the solution `w` of `-∇·(B∇w) = h` in the half-ball
`W = B_R(z) ∩ {y_i > 0}`, with zero boundary values on the flat part `{y_i = 0}`, is in `H²` of
the smaller half-ball `V = B_{R/2}(z) ∩ {y_i > 0}`. The coefficient field `B` is elliptic with
constants `[1, Λ]` and Lipschitz with constant `L` in `W`; `i` is any coordinate.

The boundary condition on the flat part is stated through cutoffs: `ηw ∈ H¹₀(W)` with gradient
`η∇w + w∇η` for every smooth `η` with compact support in `B_R(z)` (this is what the localization
`H01.smooth_mul_of_subset` gives in a chart).

* `h01_halfBall_cutoff_sq_differenceQuotient`: tangential difference quotients keep the flat zero
  boundary condition: for `k ≠ i` and a cutoff `ζ`, `ζ² D_s^k w ∈ H¹₀(B_ρ(z) ∩ {y_i > 0})`. The
  proof extends `ηw` by zero, translates it along `e_k` (which preserves `{y_i > 0}`) and localizes
  with `ζ²`.
* `exists_hasWeakPartialDerivative_halfBall_tangential`: testing the differenced equation with
  `ζ² D_s^k w` as in the interior estimate (`AppB/InteriorH2`) bounds `D_s^k ∇w` in `L²(V)`, so
  `∂_k ∂_j w ∈ L²(V)` for `k ≠ i` and every `j`.
The normal derivative `∂_i ∂_i w`, from the equation, is the next step of Grisvard 2.4.2.5
(`AppB/HalfBallH2Normal`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Pointwise facts -/

private theorem hb2_sq_le_euclideanSq (x : Vec d) (i : Fin d) : x i ^ 2 ≤ euclideanSq x := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

private theorem hb2_euclideanNorm_sq (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg x)

private theorem hb2_euclideanSq_le_of_le {x : Vec d} {c : ℝ} (h : euclideanNorm x ≤ c) :
    euclideanSq x ≤ c ^ 2 := by
  rw [← hb2_euclideanNorm_sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- `|x| ≤ c |y|` gives `|x|² ≤ c² |y|²`. -/
theorem euclideanSq_le_of_euclideanNorm_le_mul {x y : Vec d} {c : ℝ}
    (h : euclideanNorm x ≤ c * euclideanNorm y) : euclideanSq x ≤ c ^ 2 * euclideanSq y := by
  rw [← hb2_euclideanNorm_sq y, ← mul_pow]
  exact hb2_euclideanSq_le_of_le h

private theorem hb2_euclideanSq_smul (c : ℝ) (v : Vec d) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `|s e_k| = |s|`. -/
theorem euclideanNorm_smul_unitVector_eq_abs (s : ℝ) (k : Fin d) :
    euclideanNorm (s • unitVector k) = |s| := by
  have h : euclideanSq (s • unitVector k) = s ^ 2 := by
    rw [hb2_euclideanSq_smul]
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, h, Real.sqrt_sq_eq_abs]

private theorem hb2_euclideanNorm_neg (x : Vec d) : euclideanNorm (-x) = euclideanNorm x := by
  simp [euclideanNorm, euclideanSq, dot]

private theorem hb2_smul_unitVector_apply {k i : Fin d} (hki : k ≠ i) (s : ℝ) :
    (s • unitVector k) i = 0 := by
  simp [unitVector, hki.symm]

private theorem hb2_isOpen_ball (z : Vec d) (r : ℝ) : IsOpen (ball z r) := by
  have hc : Continuous fun v : Vec d => Real.sqrt (∑ i, (v - z) i * (v - z) i) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_id.sub continuous_const)).mul
        ((continuous_apply i).comp (continuous_id.sub continuous_const)))
  exact isOpen_lt hc continuous_const

private theorem hb2_isBounded_ball (z : Vec d) (r : ℝ) : Bornology.IsBounded (ball z r) := by
  refine (Metric.isBounded_closedBall (x := z) (r := r)).subset fun y hy => ?_
  have hy' : euclideanNorm (y - z) < r := hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg ((euclideanNorm_nonneg' _).trans hy'.le)).2 fun m => ?_
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_euclideanNorm' (y - z) m).trans hy'.le

private theorem hb2_ball_mono {z : Vec d} {r r' : ℝ} (h : r ≤ r') : ball z r ⊆ ball z r' :=
  fun _ hx => lt_of_lt_of_le (show euclideanNorm _ < r from hx) h

private theorem hb2_mem_ball_add {z x a : Vec d} {r : ℝ} (hx : x ∈ ball z r) :
    x + a ∈ ball z (r + euclideanNorm a) := by
  show euclideanNorm (x + a - z) < r + euclideanNorm a
  have h := euclideanNorm_sub_le_add (x + a) x z
  rw [add_sub_cancel_left] at h
  have hx' : euclideanNorm (x - z) < r := hx
  linarith

/-- Young's inequality for the scalar product. -/
private theorem hb2_abs_dot_le {t : ℝ} (ht : 0 < t) (x y : Vec d) :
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

/-- The pointwise energy inequality of the interior estimate (`AppB/InteriorH2`):
`z² |V|² / 2 ≤ (M V + E) · (z² V + 2 z w g) + (4Λ² + 6) K² w² + 3 L² |p|²`. -/
private theorem hb2_energy_pointwise {Λ L K z w : ℝ} {M : Mat d} {V E p g : Vec d}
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
  have hS := euclideanSq_nonneg V
  have hES := euclideanSq_nonneg E
  have hG := euclideanSq_nonneg g
  have ht : (0 : ℝ) < 1 / (2 * (Λ ^ 2 + 1)) := by positivity
  have h1 := hb2_abs_dot_le ht (z • (M *ᵥ V)) ((2 * w) • g)
  have h2 := hb2_abs_dot_le (by norm_num : (0 : ℝ) < 4) (z • E) (z • V)
  have h3 := hb2_abs_dot_le one_pos (z • E) ((2 * w) • g)
  simp only [hb2_euclideanSq_smul] at h1 h2 h3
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

/-- The `L²` norm of a real function in `L²` is `(∫ f²)^{1/2}`. -/
theorem eLpNorm_two_eq_ofReal_sqrt_integral_sq {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (√(∫ x, f x ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Real.sqrt_eq_rpow, one_div]

/-- `∫ f² ≤ c` gives `‖f‖_{L²} ≤ √c`. -/
theorem eLpNorm_two_le_of_integral_sq_le {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 μ) {c : ℝ} (h : ∫ x, f x ^ 2 ∂μ ≤ c) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal √c := by
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hf]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h)

/-- `‖f‖_{L²} ≤ √c` with `c ≥ 0` gives `∫ f² ≤ c`. -/
theorem integral_sq_le_of_eLpNorm_two_le {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 μ) {c : ℝ} (hc : 0 ≤ c) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal √c) :
    ∫ x, f x ^ 2 ∂μ ≤ c := by
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hf] at h
  exact (Real.sqrt_le_sqrt_iff hc).1 ((ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 h)

/-- If `g ∈ L²(W)` and `W' + a ⊆ W`, then `g(· + a) ∈ L²(W')`. -/
theorem memLp_comp_add_restrict_of_add_mem {E : Type*} [NormedAddCommGroup E]
    {W W' : Set (Vec d)}
    {g : Vec d → E} (hg : MemLp g 2 (volume.restrict W)) {a : Vec d}
    (ha : ∀ x ∈ W', x + a ∈ W) : MemLp (fun x => g (x + a)) 2 (volume.restrict W') := by
  have h := memLp_comp_sub_restrict (U := W) (-a) hg
  simp only [sub_neg_eq_add] at h
  exact h.mono_measure (Measure.restrict_mono (fun x hx => ha x hx) le_rfl)

/-- The flux `B∇u` of an equation in `W` is in `L²(W)`. -/
theorem memLp_mulVec_of_euclideanNorm_le {Λ : ℝ} {W : Set (Vec d)} (hWm : MeasurableSet W)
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
  exact (hb2_sq_le_euclideanSq _ i).trans
    (euclideanSq_le_of_euclideanNorm_le_mul (hbdd x hx (Du x)))

/-- `H¹₀(U)` is unchanged when the function and the gradient change on null subsets of `U`. -/
private theorem hb2_H01_congr_ae {U : Set (Vec d)} {u u' : Vec d → ℝ} {g g' : Vec d → Vec d}
    (h : H01 U u g) (hu : u =ᵐ[volume.restrict U] u') (hg : g =ᵐ[volume.restrict U] g') :
    H01 U u' g' := by
  obtain ⟨hu2, hg2, hw, v, hv, hvu, hvg⟩ := h
  refine ⟨hu2.ae_eq hu, hg2.ae_eq hg, hw.congr_ae hu hg, v, hv,
    hvu.congr fun n => integral_congr_ae ?_, hvg.congr fun n => integral_congr_ae ?_⟩
  · filter_upwards [hu] with x hx
    rw [hx]
  · filter_upwards [hg] with x hx
    rw [hx]

/-- The source term after the discrete integration by parts:
`|∫_{W'} D_s^k f χ| ≤ ‖f‖_{L²(W)} ‖∂_k χ‖_{L²(W')}` for `χ ∈ H¹₀(W')`. -/
private theorem hb2_abs_integral_dq_mul_le {W W' : Set (Vec d)} (hWm : MeasurableSet W)
    (hW'o : IsOpen W') (hW'b : Bornology.IsBounded W') {k : Fin d} {s : ℝ}
    (hW' : ∀ x ∈ W', x ∈ W ∧ x + s • unitVector k ∈ W) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict W)) {χ₀ : Vec d → ℝ} {Dχ : Vec d → Vec d}
    (hχ₀ : H01 W' χ₀ Dχ) :
    |∫ x in W', differenceQuotient k s f x * χ₀ x| ≤
      √(∫ x in W, f x ^ 2) * √(∫ x in W', Dχ x k ^ 2) := by
  obtain ⟨χ, hχdef⟩ : ∃ χ : Vec d → ℝ, χ = W'.indicator χ₀ := ⟨_, rfl⟩
  have hχ0 : ∀ x ∉ W', χ x = 0 := fun x hx => by rw [hχdef, indicator_of_notMem hx]
  have hχ : H01 W' χ Dχ := hb2_H01_congr_ae hχ₀
    (by filter_upwards [ae_restrict_mem hW'o.measurableSet] with x hx
        rw [hχdef, indicator_of_mem hx]) (ae_eq_refl _)
  have e0 : ∫ x in W', differenceQuotient k s f x * χ₀ x =
      ∫ x in W', differenceQuotient k s f x * χ x :=
    setIntegral_congr_fun hW'o.measurableSet fun x hx => by rw [hχdef, indicator_of_mem hx]
  rw [e0]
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
  rw [hχi, eLpNorm_two_eq_ofReal_sqrt_integral_sq hDχ,
    eLpNorm_two_eq_ofReal_sqrt_integral_sq (hχ.2.1.eval k)] at hb
  have hb' := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 hb
  rw [hgsq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _))

/-! ### Tangential difference quotients and the flat boundary condition -/

/-- **Tangential difference quotients keep the zero boundary condition on the flat part.** Let
`W = B_R(z) ∩ {y_i > 0}` and let `w` vanish on the flat part in the sense that `ηw ∈ H¹₀(W)`, with
gradient `η∇w + w∇η`, for every smooth `η` with compact support in `B_R(z)`. Let `k ≠ i`, `ρ ≤ R`,
and `ζ` smooth with compact support in `B_ρ(z)` with `supp ζ + s e_k ⊆ B_R(z)`. Then
`ζ² D_s^k w ∈ H¹₀(B_ρ(z) ∩ {y_i > 0})`, with gradient `ζ² D_s^k ∇w + 2ζ D_s^k w ∇ζ`. -/
theorem h01_halfBall_cutoff_sq_differenceQuotient {i k : Fin d} (hki : k ≠ i) {z : Vec d}
    {R ρ s : ℝ} (hρR : ρ ≤ R) {w : Vec d → ℝ} {Dw : Vec d → Vec d}
    (hbc : ∀ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ ball z R →
      H01 (ball z R ∩ {y | 0 < y i}) (fun x => η x * w x)
        (fun x => η x • Dw x + w x • gradient η x))
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζρ : tsupport ζ ⊆ ball z ρ) (hζs : ∀ x ∈ tsupport ζ, x + s • unitVector k ∈ ball z R) :
    H01 (ball z ρ ∩ {y | 0 < y i})
      (fun x => ζ x * ζ x * (s⁻¹ * (w (x + s • unitVector k) - w x)))
      (fun x => ζ x ^ 2 • (s⁻¹ • (Dw (x + s • unitVector k) - Dw x)) +
        (2 * ζ x * (s⁻¹ * (w (x + s • unitVector k) - w x))) • gradient ζ x) := by
  obtain ⟨a, ha⟩ : ∃ a : Vec d, a = s • unitVector k := ⟨_, rfl⟩
  rw [← ha] at hζs ⊢
  have hai : a i = 0 := by rw [ha]; exact hb2_smul_unitVector_apply hki s
  have hna : euclideanNorm a = |s| := by rw [ha, euclideanNorm_smul_unitVector_eq_abs]
  have hHo : IsOpen {y : Vec d | 0 < y i} := isOpen_lt continuous_const (continuous_apply i)
  have hWo : IsOpen (ball z R ∩ {y | 0 < y i}) := (hb2_isOpen_ball z R).inter hHo
  have hWbo : IsOpen (ball z (R + |s|) ∩ {y | 0 < y i}) := (hb2_isOpen_ball z _).inter hHo
  have hWbb : Bornology.IsBounded (ball z (R + |s|) ∩ {y | 0 < y i}) :=
    (hb2_isBounded_ball z _).subset inter_subset_left
  have hWWb : ball z R ∩ {y | 0 < y i} ⊆ ball z (R + |s|) ∩ {y | 0 < y i} :=
    fun x hx => ⟨hb2_ball_mono (by linarith [abs_nonneg s]) hx.1, hx.2⟩
  -- the cutoff `η`, equal to one near `supp ζ ∪ (supp ζ + a)`
  have hK : IsCompact (tsupport ζ ∪ (fun x => x + a) '' tsupport ζ) :=
    hζc.isCompact.union (hζc.isCompact.image (continuous_id.add continuous_const))
  have hKR : tsupport ζ ∪ (fun x => x + a) '' tsupport ζ ⊆ ball z R := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hb2_ball_mono hρR (hζρ hx)
    · exact hζs y hy
  obtain ⟨η, hη, hηc, hηR, -, hη1⟩ := exists_cutoff_of_isCompact (hb2_isOpen_ball z R) hK hKR
  have hηK : ∀ y ∈ tsupport ζ ∪ (fun x => x + a) '' tsupport ζ, η y = 1 ∧ gradient η y = 0 :=
    fun y hy => ⟨(hη1 y hy).eq_of_nhds, by
      funext m
      simp [gradient, coordinateDerivative, (hη1 y hy).fderiv_eq]⟩
  have hv := hbc η hη hηc hηR
  -- zero extension, translation and the difference quotient
  have h1 := hv.zero_extend hWo hWbo hWbb hWWb
  have h2 := hv.zero_extend hWo (hWbo.preimage (continuous_id.sub continuous_const))
    ((hb2_isBounded_ball z (R + |s| + |s|)).subset
      fun x hx => by
        have h := hb2_mem_ball_add (a := a) (show x - a ∈ ball z (R + |s|) from hx.1)
        rwa [sub_add_cancel, hna] at h)
    (fun x hx => by
      refine ⟨?_, ?_⟩
      · have h := hb2_mem_ball_add (a := -a) hx.1
        rwa [hb2_euclideanNorm_neg, hna, ← sub_eq_add_neg] at h
      · show 0 < (x - a) i
        rw [Pi.sub_apply, hai, sub_zero]
        exact hx.2)
  have h3 := H01.comp_add_of_isOpen hWbo a h2
  have h4 := h3.linearCombination h1 s⁻¹ (-s⁻¹)
  have h5 := h4.smooth_mul_of_subset (V := ball z ρ ∩ {y | 0 < y i}) (hζ.mul hζ)
    (show HasCompactSupport fun x => ζ x * ζ x from hζc.mul_right)
    (fun x hx => ⟨hb2_ball_mono (by linarith [abs_nonneg s]) hx.1, hx.2⟩)
    (fun x hx => ⟨hζρ (tsupport_mul_subset_left hx.1), hx.2.2⟩)
  have hgη : ∀ x, gradient (fun y => ζ y * ζ y) x = (2 * ζ x) • gradient ζ x := fun x => by
    have hζd : Differentiable ℝ ζ := hζ.differentiable (by simp)
    rw [TwoScale.gradient_mul_of_differentiable hζd hζd x]
    ext m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- on the support of `ζ`, the extended function is `w`
  have hsupp : ∀ x ∈ ball z ρ ∩ {y | 0 < y i}, ζ x ≠ 0 →
      x ∈ ball z R ∩ {y | 0 < y i} ∧ x + a ∈ ball z R ∩ {y | 0 < y i} ∧
        η x = 1 ∧ gradient η x = 0 ∧ η (x + a) = 1 ∧ gradient η (x + a) = 0 := by
    intro x hx hx0
    have hxt : x ∈ tsupport ζ := subset_tsupport _ hx0
    have hxa : (x + a) i = x i := by rw [Pi.add_apply, hai, add_zero]
    exact ⟨⟨hb2_ball_mono hρR hx.1, hx.2⟩, ⟨hζs x hxt, by
      show 0 < (x + a) i
      rw [hxa]
      exact hx.2⟩, (hηK x (Or.inl hxt)).1, (hηK x (Or.inl hxt)).2,
      (hηK _ (Or.inr ⟨x, hxt, rfl⟩)).1, (hηK _ (Or.inr ⟨x, hxt, rfl⟩)).2⟩
  have hW'm : MeasurableSet (ball z ρ ∩ {y | 0 < y i}) :=
    ((hb2_isOpen_ball z ρ).inter hHo).measurableSet
  refine hb2_H01_congr_ae h5 ?_ ?_
  · filter_upwards [ae_restrict_mem hW'm] with x hx
    by_cases hx0 : ζ x = 0
    · simp [hx0]
    obtain ⟨hxW, hxaW, e1, -, e3, -⟩ := hsupp x hx hx0
    simp only [indicator_of_mem hxW, indicator_of_mem hxaW, e1, e3]
    ring
  · filter_upwards [ae_restrict_mem hW'm] with x hx
    rw [hgη x]
    by_cases hx0 : ζ x = 0
    · simp [hx0]
    obtain ⟨hxW, hxaW, e1, e2, e3, e4⟩ := hsupp x hx hx0
    simp only [indicator_of_mem hxW, indicator_of_mem hxaW, e1, e2, e3, e4]
    ext m
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
    ring

/-! ### The energy estimate for tangential difference quotients -/

/-- The difference quotient estimate of the interior proof (`AppB/InteriorH2`), with the test
function `ζ² D_s^k u ∈ H¹₀(W')` given as a hypothesis (at a flat boundary it comes from
`h01_halfBall_cutoff_sq_differenceQuotient`). -/
private theorem hb2_energy {Λ L K : ℝ} {W W' U : Set (Vec d)} (hW : IsOpen W) (hW'o : IsOpen W')
    (hW'b : Bornology.IsBounded W') (hU : IsOpen U) (hUW' : U ⊆ W') {B : Vec d → Mat d}
    (hcoer : ∀ x ∈ W, ∀ ξ, euclideanSq ξ ≤ dot ξ (B x *ᵥ ξ))
    (hbdd : ∀ x ∈ W, ∀ ξ, euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ)
    (hLip : ∀ x ∈ W, ∀ y ∈ W, ∀ ξ,
      euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζ01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζK : ∀ x, euclideanNorm (gradient ζ x) ≤ K) (hζU : ∀ x ∈ U, ζ x = 1)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} {h : Vec d → ℝ} (hu : H1 W u Du)
    (hh : MemLp h 2 (volume.restrict W))
    (heq : HasWeakDivergence W (fun x => B x *ᵥ Du x) (fun x => -h x))
    {k : Fin d} {s : ℝ} (hs : s ≠ 0)
    (hshift : ∀ t, |t| ≤ |s| → ∀ x ∈ W', x + t • unitVector k ∈ W)
    {w : Vec d → ℝ} (hwdef : w = fun x => s⁻¹ * (u (x + s • unitVector k) - u x))
    {Dw : Vec d → Vec d} (hDwdef : Dw = fun x => s⁻¹ • (Du (x + s • unitVector k) - Du x))
    (hχ : H01 W' (fun x => ζ x * ζ x * w x)
      (fun x => ζ x ^ 2 • Dw x + (2 * ζ x * w x) • gradient ζ x)) :
    ∫ x in U, euclideanSq (Dw x) ≤ (8 + 4 * ((4 * Λ ^ 2 + 7) * K ^ 2 + 3 * L ^ 2)) *
      ((∫ x in W, euclideanSq (Du x)) + ∫ x in W, h x ^ 2) := by
  obtain ⟨a, ha⟩ : ∃ a : Vec d, a = s • unitVector k := ⟨_, rfl⟩
  rw [← ha] at hwdef hDwdef
  have hxW : ∀ x ∈ W', x ∈ W := fun x hx => by simpa using hshift 0 (by simp) x hx
  have hxaW : ∀ x ∈ W', x + a ∈ W := fun x hx => by rw [ha]; exact hshift s le_rfl x hx
  have hW'm := hW'o.measurableSet
  have hWm := hW.measurableSet
  have hζ2 : ∀ x, ζ x ^ 2 ≤ 1 := fun x => pow_le_one₀ (hζ01 x).1 (hζ01 x).2
  -- the flux and the differenced equation
  have hF := memLp_mulVec_of_euclideanNorm_le hWm hbdd hu.2.1 heq.1
  obtain ⟨G, hGdef⟩ : ∃ G : Vec d → Vec d,
      G = fun x => s⁻¹ • (B (x + a) *ᵥ Du (x + a) - B x *ᵥ Du x) := ⟨_, rfl⟩
  have hdiv := heq.comp_add_sub_smul hF (hh.neg : MemLp (fun x => -h x) 2 _) s
    fun x hx => ⟨hxW x hx, hxaW x hx⟩
  rw [← hGdef] at hdiv
  have hGm : MemLp G 2 (volume.restrict W') := by
    rw [hGdef]
    exact ((memLp_comp_add_restrict_of_add_mem hF hxaW).sub
      (hF.mono_measure (Measure.restrict_mono hxW le_rfl))).const_smul s⁻¹
  have hfm : MemLp (fun x => s⁻¹ * (-h (x + a) - -h x)) 2 (volume.restrict W') :=
    ((memLp_comp_add_restrict_of_add_mem hh.neg hxaW).sub
      (hh.neg.mono_measure (Measure.restrict_mono hxW le_rfl))).const_mul s⁻¹
  have hw : H1 W' w Dw := by
    have h1 : H1 W' (fun x => u (x + a)) (fun x => Du (x + a)) :=
      H1.comp_add_of_isOpen hW'o a (hu.mono fun x hx => by simpa using hxaW _ hx)
    rw [hwdef, hDwdef]
    exact (h1.sub (hu.mono hxW)).const_mul s⁻¹
  obtain ⟨Dχ, hDχdef⟩ : ∃ Dχ : Vec d → Vec d,
      Dχ = fun x => ζ x ^ 2 • Dw x + (2 * ζ x * w x) • gradient ζ x := ⟨_, rfl⟩
  rw [← hDχdef] at hχ
  have hDχx : ∀ x, Dχ x = ζ x ^ 2 • Dw x + (2 * ζ x * w x) • gradient ζ x := fun x => by
    rw [hDχdef]
  -- the tested equation
  have hpair := HasWeakDivergence.setIntegral_dot_eq_neg_of_H01 hGm hfm hdiv hχ
  have hR0 : -∫ x in W', s⁻¹ * (-h (x + a) - -h x) * (ζ x * ζ x * w x) =
      ∫ x in W', differenceQuotient k s h x * (ζ x * ζ x * w x) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [differenceQuotient, ← ha]
    field_simp
    ring
  have hRb := hb2_abs_integral_dq_mul_le hWm hW'o hW'b
    (fun x hx => ⟨hxW x hx, by rw [← ha]; exact hxaW x hx⟩) hh hχ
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
      rw [hb2_euclideanSq_smul]
      have h1 := hLip (x + a) (hxaW x hx) x (hxW x hx) (Du x)
      have hn : euclideanNorm a = |s| := by rw [ha, euclideanNorm_smul_unitVector_eq_abs]
      rw [add_sub_cancel_left, hn] at h1
      have h2 := euclideanSq_le_of_euclideanNorm_le_mul (c := L * |s|) h1
      calc s⁻¹ ^ 2 * euclideanSq ((B (x + a) - B x) *ᵥ Du x) ≤
          s⁻¹ ^ 2 * ((L * |s|) ^ 2 * euclideanSq (Du x)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = L ^ 2 * euclideanSq (Du x) := by
            rw [mul_pow, sq_abs]
            field_simp
    rw [hGx, hDχx x]
    exact hb2_energy_pointwise (hζ01 x).1 (hζ01 x).2 (hcoer (x + a) (hxaW x hx) _)
      (euclideanSq_le_of_euclideanNorm_le_mul (hbdd (x + a) (hxaW x hx) _)) hE
      (hb2_euclideanSq_le_of_le (hζK x))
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
            mul_le_mul_of_nonneg_left (mul_le_mul (hζ2 x) (hb2_sq_le_euclideanSq _ k)
              (sq_nonneg _) zero_le_one) (sq_nonneg _)
        _ = ζ x ^ 2 * euclideanSq (Dw x) := by ring
    have a2 : (2 * ζ x * w x * gradient ζ x k) ^ 2 ≤ 4 * K ^ 2 * w x ^ 2 := by
      have hg := (hb2_sq_le_euclideanSq (gradient ζ x) k).trans
        (hb2_euclideanSq_le_of_le (hζK x))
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
    rw [hdq, eLpNorm_two_eq_ofReal_sqrt_integral_sq hw.1,
      eLpNorm_two_eq_ofReal_sqrt_integral_sq (hu.2.1.eval k)] at hb
    have hb' := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 hb
    refine ((Real.sqrt_le_sqrt_iff (integral_nonneg fun x => sq_nonneg _)).1 hb').trans ?_
    exact integral_mono (hu.2.1.eval k).integrable_sq (integrable_dot_of_memLp_two hu.2.1 hu.2.1)
      fun x => hb2_sq_le_euclideanSq (Du x) k
  have hYu : ∫ x in W', euclideanSq (Du x) ≤ ∫ x in W, euclideanSq (Du x) :=
    setIntegral_mono_set (integrable_dot_of_memLp_two hu.2.1 hu.2.1)
      (Eventually.of_forall fun x => euclideanSq_nonneg _)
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
  have hY0 : 0 ≤ Y := hY ▸ integral_nonneg fun x => euclideanSq_nonneg _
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
  calc ∫ x in U, euclideanSq (Dw x) = ∫ x in U, ζ x ^ 2 * euclideanSq (Dw x) :=
        setIntegral_congr_fun hU.measurableSet fun x hx => by rw [hζU x hx, one_pow, one_mul]
    _ ≤ X := hX ▸ setIntegral_mono_set iX
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (euclideanSq_nonneg _))
        hUW'.eventuallyLE
    _ ≤ _ := by rw [← hY, ← hH]; exact hXb

/-- Shifts along a tangential direction `e_k`, `k ≠ i`, keep the half-ball
`B_r(z) ∩ {y_i > 0}` inside `B_R(z) ∩ {y_i > 0}` when `r + |t| ≤ R`. -/
theorem add_smul_unitVector_mem_halfBall {i k : Fin d} (hki : k ≠ i) {z x : Vec d} {r R t : ℝ}
    (hx : x ∈ ball z r ∩ {y | 0 < y i}) (h : r + |t| ≤ R) :
    x + t • unitVector k ∈ ball z R ∩ {y | 0 < y i} := by
  refine ⟨hb2_ball_mono (by rw [euclideanNorm_smul_unitVector_eq_abs]; exact h)
    (hb2_mem_ball_add hx.1), ?_⟩
  show 0 < (x + t • unitVector k) i
  rw [Pi.add_apply, hb2_smul_unitVector_apply hki, add_zero]
  exact hx.2

/-- The tangential estimate on the half-ball: for `k ≠ i` and `0 < |s| < R/8`,
`‖D_s^k ∇w‖²_{L²(V)} ≤ C₁ (‖∇w‖²_{L²(W)} + ‖h‖²_{L²(W)})`. -/
theorem integral_euclideanSq_differenceQuotient_gradient_halfBall_le {Λ L : ℝ} {i k : Fin d}
    (hki : k ≠ i) {z : Vec d} {R : ℝ} (hR : 0 < R) {B : Vec d → Mat d}
    (hcoer : ∀ x ∈ ball z R ∩ {y | 0 < y i}, ∀ ξ, euclideanSq ξ ≤ dot ξ (B x *ᵥ ξ))
    (hbdd : ∀ x ∈ ball z R ∩ {y | 0 < y i}, ∀ ξ,
      euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ)
    (hLip : ∀ x ∈ ball z R ∩ {y | 0 < y i}, ∀ y ∈ ball z R ∩ {y | 0 < y i}, ∀ ξ,
      euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ)
    {w : Vec d → ℝ} {Dw : Vec d → Vec d} {h : Vec d → ℝ}
    (hw : H1 (ball z R ∩ {y | 0 < y i}) w Dw)
    (hbc : ∀ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ ball z R →
      H01 (ball z R ∩ {y | 0 < y i}) (fun x => η x * w x)
        (fun x => η x • Dw x + w x • gradient η x))
    (hh : MemLp h 2 (volume.restrict (ball z R ∩ {y | 0 < y i})))
    (heq : HasWeakDivergence (ball z R ∩ {y | 0 < y i}) (fun x => B x *ᵥ Dw x) (fun x => -h x))
    {s : ℝ} (hs : s ≠ 0) (hsR : |s| < R / 8) :
    ∫ x in ball z (R / 2) ∩ {y | 0 < y i},
        euclideanSq (s⁻¹ • (Dw (x + s • unitVector k) - Dw x)) ≤
      (8 + 4 * ((4 * Λ ^ 2 + 7) * (32 / (5 * R / 8 - R / 2)) ^ 2 + 3 * L ^ 2)) *
        ((∫ x in ball z R ∩ {y | 0 < y i}, euclideanSq (Dw x)) +
          ∫ x in ball z R ∩ {y | 0 < y i}, h x ^ 2) := by
  have hHo : IsOpen {y : Vec d | 0 < y i} := isOpen_lt continuous_const (continuous_apply i)
  have hR2 : (0 : ℝ) ≤ R / 2 := by positivity
  have hR58 : R / 2 < 5 * R / 8 := by linarith
  let φ := PDE.quantitativeBallCutoff z hR2 hR58
  have hφt : tsupport φ.toFun ⊆ ball z (5 * R / 8) := by
    rw [ball_eq_euclideanBall z (by positivity)]
    exact φ.tsupport_subset
  have hW'b : Bornology.IsBounded (ball z (3 * R / 4) ∩ {y | 0 < y i}) :=
    (hb2_isBounded_ball z _).subset inter_subset_left
  have hχ := h01_halfBall_cutoff_sq_differenceQuotient hki (ρ := 3 * R / 4) (s := s)
    (by linarith) hbc φ.smooth φ.hasCompactSupport (hφt.trans (hb2_ball_mono (by linarith)))
    (fun x hx => hb2_ball_mono (by rw [euclideanNorm_smul_unitVector_eq_abs]; linarith)
      (hb2_mem_ball_add (hφt hx)))
  exact hb2_energy (K := 32 / (5 * R / 8 - R / 2)) ((hb2_isOpen_ball z R).inter hHo)
    ((hb2_isOpen_ball z _).inter hHo) hW'b ((hb2_isOpen_ball z _).inter hHo)
    (fun x hx => ⟨hb2_ball_mono (by linarith) hx.1, hx.2⟩) hcoer hbdd hLip φ.smooth
    (fun x => ⟨φ.nonneg x, φ.le_one x⟩) (fun x => φ.gradient_bound x)
    (fun x hx => φ.eq_one_on_inner x (by rw [← ball_eq_euclideanBall z (by positivity)]; exact hx.1))
    hw hh heq hs (fun t ht x hx => add_smul_unitVector_mem_halfBall hki hx (by linarith)) rfl rfl hχ

/-- **Tangential second derivatives at a flat boundary.** Let `W = B_R(z) ∩ {y_i > 0}` and
`V = B_{R/2}(z) ∩ {y_i > 0}`. Let `B` satisfy `|ξ|² ≤ ξ·B(x)ξ`, `|B(x)ξ| ≤ Λ|ξ|` and
`|(B(x) - B(y))ξ| ≤ L|x - y||ξ|` in `W`, let `w ∈ H¹(W)` vanish on the flat part (`ηw ∈ H¹₀(W)` for
every smooth `η` with compact support in `B_R(z)`), and let `-∇·(B∇w) = h` in `W` with `h ∈ L²(W)`.
Then for `k ≠ i` and every `j`, `∂_k ∂_j w ∈ L²(V)` with
`‖∂_k ∂_j w‖²_{L²(V)} ≤ C₁ (‖∇w‖²_{L²(W)} + ‖h‖²_{L²(W)})`, `C₁ = 8 + 4((4Λ² + 7)K² + 3L²)`,
`K = 32/(5R/8 - R/2)`. -/
theorem exists_hasWeakPartialDerivative_halfBall_tangential {Λ L : ℝ} {i k : Fin d} (hki : k ≠ i)
    {z : Vec d} {R : ℝ} (hR : 0 < R) {B : Vec d → Mat d}
    (hcoer : ∀ x ∈ ball z R ∩ {y | 0 < y i}, ∀ ξ, euclideanSq ξ ≤ dot ξ (B x *ᵥ ξ))
    (hbdd : ∀ x ∈ ball z R ∩ {y | 0 < y i}, ∀ ξ,
      euclideanNorm (B x *ᵥ ξ) ≤ Λ * euclideanNorm ξ)
    (hLip : ∀ x ∈ ball z R ∩ {y | 0 < y i}, ∀ y ∈ ball z R ∩ {y | 0 < y i}, ∀ ξ,
      euclideanNorm ((B x - B y) *ᵥ ξ) ≤ L * euclideanNorm (x - y) * euclideanNorm ξ)
    {w : Vec d → ℝ} {Dw : Vec d → Vec d} {h : Vec d → ℝ}
    (hw : H1 (ball z R ∩ {y | 0 < y i}) w Dw)
    (hbc : ∀ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ ball z R →
      H01 (ball z R ∩ {y | 0 < y i}) (fun x => η x * w x)
        (fun x => η x • Dw x + w x • gradient η x))
    (hh : MemLp h 2 (volume.restrict (ball z R ∩ {y | 0 < y i})))
    (heq : HasWeakDivergence (ball z R ∩ {y | 0 < y i}) (fun x => B x *ᵥ Dw x) (fun x => -h x))
    (j : Fin d) :
    ∃ g : Vec d → ℝ, MemLp g 2 (volume.restrict (ball z (R / 2) ∩ {y | 0 < y i})) ∧
      ∫ x in ball z (R / 2) ∩ {y | 0 < y i}, g x ^ 2 ≤
        (8 + 4 * ((4 * Λ ^ 2 + 7) * (32 / (5 * R / 8 - R / 2)) ^ 2 + 3 * L ^ 2)) *
          ((∫ x in ball z R ∩ {y | 0 < y i}, euclideanSq (Dw x)) +
            ∫ x in ball z R ∩ {y | 0 < y i}, h x ^ 2) ∧
      HasWeakPartialDerivative (ball z (R / 2) ∩ {y | 0 < y i}) k (fun x => Dw x j) g := by
  have hHo : IsOpen {y : Vec d | 0 < y i} := isOpen_lt continuous_const (continuous_apply i)
  have hVo : IsOpen (ball z (R / 2) ∩ {y | 0 < y i}) := (hb2_isOpen_ball z _).inter hHo
  have hVW : ball z (R / 2) ∩ {y | 0 < y i} ⊆ ball z R ∩ {y | 0 < y i} :=
    fun x hx => ⟨hb2_ball_mono (by linarith) hx.1, hx.2⟩
  have hC : 0 ≤ (8 + 4 * ((4 * Λ ^ 2 + 7) * (32 / (5 * R / 8 - R / 2)) ^ 2 + 3 * L ^ 2)) *
      ((∫ x in ball z R ∩ {y | 0 < y i}, euclideanSq (Dw x)) +
        ∫ x in ball z R ∩ {y | 0 < y i}, h x ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun _ => euclideanSq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))
  have key : ∀ s : ℝ, s ≠ 0 → |s| < R / 8 → ∀ V' : Set (Vec d),
      (∀ t, |t| ≤ |s| → ∀ x ∈ V', x + t • unitVector k ∈ ball z (R / 2) ∩ {y | 0 < y i}) →
      eLpNorm (differenceQuotient k s fun x => Dw x j) 2 (volume.restrict V') ≤
        ENNReal.ofReal √((8 + 4 * ((4 * Λ ^ 2 + 7) * (32 / (5 * R / 8 - R / 2)) ^ 2 +
          3 * L ^ 2)) * ((∫ x in ball z R ∩ {y | 0 < y i}, euclideanSq (Dw x)) +
            ∫ x in ball z R ∩ {y | 0 < y i}, h x ^ 2)) := by
    intro s hs0 hs V' hV'
    have hV'V : V' ⊆ ball z (R / 2) ∩ {y | 0 < y i} := fun x hx => by
      simpa using hV' 0 (by simp) x hx
    have hsh : ∀ x ∈ ball z (R / 2) ∩ {y | 0 < y i},
        x + s • unitVector k ∈ ball z R ∩ {y | 0 < y i} :=
      fun x hx => add_smul_unitVector_mem_halfBall hki hx (by linarith)
    have hDwV := hw.2.1.mono_measure (Measure.restrict_mono hVW le_rfl)
    have hmem : MemLp (differenceQuotient k s fun x => Dw x j) 2
        (volume.restrict (ball z (R / 2) ∩ {y | 0 < y i})) := by
      have h1 := memLp_comp_add_restrict_of_add_mem (hw.2.1.eval j) hsh
      convert (h1.sub (hDwV.eval j)).mul_const s⁻¹ using 1
      funext x
      simp only [differenceQuotient, div_eq_mul_inv, Pi.sub_apply]
    have hG : MemLp (fun x => s⁻¹ • (Dw (x + s • unitVector k) - Dw x)) 2
        (volume.restrict (ball z (R / 2) ∩ {y | 0 < y i})) :=
      ((memLp_comp_add_restrict_of_add_mem hw.2.1 hsh).sub hDwV).const_smul s⁻¹
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hV'V le_rfl)).trans
      (eLpNorm_two_le_of_integral_sq_le hmem ?_)
    refine le_trans ?_ (integral_euclideanSq_differenceQuotient_gradient_halfBall_le hki hR hcoer
      hbdd hLip hw hbc hh heq hs0 hs)
    refine integral_mono hmem.integrable_sq (integrable_dot_of_memLp_two hG hG) fun x => ?_
    have e : differenceQuotient k s (fun x => Dw x j) x =
        (s⁻¹ • (Dw (x + s • unitVector k) - Dw x)) j := by
      simp only [differenceQuotient, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    show differenceQuotient k s (fun x => Dw x j) x ^ 2 ≤
      euclideanSq (s⁻¹ • (Dw (x + s • unitVector k) - Dw x))
    rw [e]
    exact hb2_sq_le_euclideanSq _ j
  obtain ⟨g, hg, hgM, hgd⟩ := exists_hasWeakPartialDerivative_of_eLpNorm_differenceQuotient_le
    hVo ((hw.2.1.eval j).mono_measure (Measure.restrict_mono hVW le_rfl)) ENNReal.ofReal_ne_top
    (by positivity : (0 : ℝ) < R / 8) key
  exact ⟨g, hg, integral_sq_le_of_eLpNorm_two_le hg hC hgM, hgd⟩

end QSH
