import QuantitativeStochasticHomogenization.AppE.GaussianDirac
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData

/-!
# Appendix E: Lemma E.8, Step 4 — the mass (E.29)

Armstrong–Kuusi–Mourrat, proof of Lemma E.8, AKM.txt 30716-30729: "We test the equation for u with
ζ_R and use (E.28) and (E.31) to get that, for every t > 0,
∫ u(t, x) dx − 1 = lim_{δ→0} ∫ (u_δ(t, x) − u_δ(0, x)) ζ_{1/δ}(x − y) dx
⩽ C lim sup_{δ→0} ∫_0^t ∫_{B_{1/δ}(y)} |∇u_δ(x, z)| |∇ζ_{1/δ}(x − y)| dx dt = 0".

* `uDelta_mass_identity`: the test of the equation for `u_δ` with the time-independent function
  `ζ²`, `ζ` a cutoff of `B_R` at distance `h` (`MaximumPrinciple.layerCutoff`):
  `1 − ∫ ζ² u_δ(t) = ∫_0^t ∫ a∇u_δ · ∇ζ²`.
* `uDelta_mass_le`: the right side is at most `K(t)/R` with `h = R/4`, uniformly in `δ ⩽ 1/2`,
  from the weighted gradient bound of (E.35) (`|∇u_δ| ⩽ ½(ψ²|∇u_δ|² + ψ⁻²)`, and `ψ⁻²` is bounded
  on the layer `R/2 ⩽ |x| < R`).

ROUTE: book Step 4 | the same test (with `ζ_R²`, `R` fixed while `δ → 0`, then `R → ∞`; the book
takes `R = 1/δ`), the gradient term bounded by (E.35) instead of (E.31) for `u_δ` | same idea.
Filled gap: the book's interchange of the limit `δ → 0` with the test at `R = 1/δ`; here `R` is
fixed while `δ → 0`, then `R → ∞`, and the flux is bounded by (E.35).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

open MaximumPrinciple in
/-- **The test with `ζ²`** (AKM.txt 30716-30729): for the solution `u_δ` of (E.34) with initial
value `γ_δ`, and `ζ = layerCutoff R h` with `ζ = 1` on `B_δ`,
`1 − ∫ ζ² u_δ(t) = ∫_0^t ∫ a∇u_δ · ∇(ζ²)`. -/
theorem uDelta_mass_identity {Λ : ℝ} (hΛ : 1 ≤ Λ) {δ : ℝ} (hδ : 0 < δ)
    (a : CoefficientField d Λ) {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (hu : IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0))
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
      u.toFun (x, 0) = gammaDelta hδ x)
    {R h : ℝ} (hh : 0 < h) (h4 : 4 * h ≤ R) (hR : R ≤ 1 / δ) (hδR : δ ≤ R - 2 * h)
    {t : ℝ} (ht : 0 < t) :
    1 - ∫ x in ball (0 : Vec d) (1 / δ), layerCutoff R h x ^ 2 * u.toFun (x, t) =
      ∫ τ in Ioo 0 t, ∫ x in ball (0 : Vec d) (1 / δ),
        PDE.vecDot (PDE.matVecMul (a x) (u.grad (x, τ)))
          (PDE.spaceGradC1 (fun y => layerCutoff R h y ^ 2) x) := by
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := Icc_subset_Ici_self
  set v := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hsub u with hv
  have hvs : IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Icc 0 t) v (fun _ => 0) :=
    E7.isParabolicSolution_restrict subset_rfl hsub hu
  have hR0 : 0 < 1 / δ := one_div_pos.2 hδ
  have hζU : tsupport (layerCutoff (d := d) R h) ⊆ ball (0 : Vec d) (1 / δ) :=
    (tsupport_layerCutoff_subset hh h4).trans fun x hx => by
      have hx' : euclideanNorm (x - 0) < R := hx
      show euclideanNorm (x - 0) < 1 / δ
      linarith
  have hid := moment_slab_identity hΛ a (isOpen_ball_zero _) (volume_ball_zero_lt_top _) v hvs
    (F := id) contDiff_id LipschitzWith.id rfl ⟨1, fun s => by simp⟩ ⟨0, fun s => by simp⟩
    (layerCutoff_contDiff hh h4) (layerCutoff_hasCompactSupport hh h4) hζU
    ⟨ht.le, le_rfl⟩ ht
  have h0 : moment v id (fun x => layerCutoff R h x ^ 2) 0 = 1 := by
    show ∫ x in ball (0 : Vec d) (1 / δ), layerCutoff R h x ^ 2 * id (u.toFun (x, 0)) = 1
    refine Eq.trans ?_ (integral_gammaDelta (d := d) hδ)
    have hγU : ∀ x, x ∉ ball (0 : Vec d) (1 / δ) → gammaDelta hδ x = 0 := fun x hx =>
      gammaDelta_eq_zero hδ fun hx' => hx (by
        have h1 : euclideanNorm (x - 0) < δ := hx'
        show euclideanNorm (x - 0) < 1 / δ
        linarith)
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero hγU)
    refine setIntegral_congr_ae (isOpen_ball_zero _).measurableSet ?_
    filter_upwards [ae_restrict_iff' (isOpen_ball_zero (1 / δ)).measurableSet |>.1 hinit]
      with x hx hxU
    rw [hx hxU]
    show layerCutoff R h x ^ 2 * gammaDelta hδ x = gammaDelta hδ x
    by_cases hxδ : x ∈ ball (0 : Vec d) δ
    · have hsq : euclideanSq x < (R - 2 * h) ^ 2 := by
        have h1 := (mem_ball_zero_iff hδ x).1 hxδ
        nlinarith [euclideanSq_nonneg_mp x]
      rw [layerCutoff_eq_one hh h4 hsq]
      ring
    · rw [gammaDelta_eq_zero hδ hxδ, mul_zero]
  have hrem : ∀ τ, (∫ x in ball (0 : Vec d) (1 / δ),
      remainder a v id (fun x => layerCutoff R h x ^ 2) (x, τ)) =
      ∫ x in ball (0 : Vec d) (1 / δ), PDE.vecDot (PDE.matVecMul (a x) (u.grad (x, τ)))
        (PDE.spaceGradC1 (fun y => layerCutoff R h y ^ 2) x) := fun τ => by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [remainder, hv]
  have ht' : moment v id (fun x => layerCutoff R h x ^ 2) t =
      ∫ x in ball (0 : Vec d) (1 / δ), layerCutoff R h x ^ 2 * u.toFun (x, t) := rfl
  rw [h0, ht'] at hid
  exact hid.trans (setIntegral_congr_fun measurableSet_Ioo fun τ _ => hrem τ)

/-- The layer `{R - 2h ⩽ |x| < R}` (squared norms) where `∇ζ` lives. -/
def massLayer (R h : ℝ) : Set (Vec d) :=
  {x | (R - 2 * h) ^ 2 ≤ euclideanSq x ∧ euclideanSq x < R ^ 2}

theorem measurableSet_massLayer (R h : ℝ) : MeasurableSet (massLayer (d := d) R h) :=
  (measurableSet_le measurable_const MaximumPrinciple.continuous_euclideanSq.measurable).inter
    (measurableSet_lt MaximumPrinciple.continuous_euclideanSq.measurable measurable_const)

open MaximumPrinciple in
/-- **Pointwise bound of the flux term**: for every weight `w > 0`,
`|a∇u · ∇ζ²| ⩽ (32 d/h)(dΛ² w²|∇u|² + 1_{layer} w⁻²)` (from `2|f| ⩽ w² f² + w⁻²`). -/
theorem abs_vecDot_cutoff_le {Λ : ℝ} (a : CoefficientField d Λ) {R h : ℝ} (hh : 0 < h)
    (h4 : 4 * h ≤ R) (x g : Vec d) {w : ℝ} (hw : 0 < w) :
    |PDE.vecDot (PDE.matVecMul (a x) g) (PDE.spaceGradC1 (fun y => layerCutoff R h y ^ 2) x)| ≤
      32 * d / h * (d * Λ ^ 2 * (w ^ 2 * euclideanSq g) +
        (massLayer R h).indicator (fun _ => (w ^ 2)⁻¹) x) := by
  have hζd : Differentiable ℝ (layerCutoff (d := d) R h) :=
    (layerCutoff_contDiff hh h4).differentiable one_ne_zero
  have hg0 : 0 ≤ euclideanSq g := euclideanSq_nonneg_mp g
  have hind0 : 0 ≤ (massLayer R h).indicator (fun _ => (w ^ 2)⁻¹) x :=
    indicator_nonneg (fun _ _ => by positivity) x
  have hRHS : 0 ≤ 32 * d / h * (d * Λ ^ 2 * (w ^ 2 * euclideanSq g) +
      (massLayer R h).indicator (fun _ => (w ^ 2)⁻¹) x) := by positivity
  rw [spaceGradC1_sq hζd x]
  by_cases hx : x ∈ massLayer R h
  · rw [indicator_of_mem hx]
    have hζ0 : 0 ≤ layerCutoff (d := d) R h x := PDE.canonicalBallCutoff_nonneg _ _ _ _
    have hζ1 : layerCutoff (d := d) R h x ≤ 1 := PDE.canonicalBallCutoff_le_one _ _ _ _
    have hq : ∀ j, |((2 * layerCutoff R h x) • PDE.spaceGradC1 (layerCutoff R h) x) j| ≤
        64 / h := fun j => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * _)]
      have := abs_spaceGradC1_layerCutoff_le hh h4 x j
      calc 2 * layerCutoff R h x * |PDE.spaceGradC1 (layerCutoff R h) x j|
          ≤ 2 * 1 * (32 / h) := by gcongr
        _ = 64 / h := by ring
    have hterm : ∀ j : Fin d,
        |PDE.matVecMul (a x) g j *
            ((2 * layerCutoff R h x) • PDE.spaceGradC1 (layerCutoff R h) x) j| ≤
          32 / h * (d * Λ ^ 2 * (w ^ 2 * euclideanSq g) + (w ^ 2)⁻¹) := fun j => by
      have hf2 : PDE.matVecMul (a x) g j ^ 2 ≤ d * Λ ^ 2 * euclideanSq g :=
        sq_coefficient_mulVec_le a x g j
      set f := PDE.matVecMul (a x) g j
      have hamgm : 2 * |f| ≤ w ^ 2 * f ^ 2 + (w ^ 2)⁻¹ := by
        have hab := two_mul_le_add_sq (w * |f|) w⁻¹
        have e1 : w * |f| * w⁻¹ = |f| := by field_simp
        have e2 : (w * |f|) ^ 2 = w ^ 2 * f ^ 2 := by rw [mul_pow, sq_abs]
        calc 2 * |f| = 2 * (w * |f|) * w⁻¹ := by rw [mul_assoc, e1]
          _ ≤ (w * |f|) ^ 2 + w⁻¹ ^ 2 := hab
          _ = w ^ 2 * f ^ 2 + (w ^ 2)⁻¹ := by rw [e2, inv_pow]
      rw [abs_mul]
      calc |f| * |((2 * layerCutoff R h x) • PDE.spaceGradC1 (layerCutoff R h) x) j|
          ≤ |f| * (64 / h) := mul_le_mul_of_nonneg_left (hq j) (abs_nonneg _)
        _ = 32 / h * (2 * |f|) := by ring
        _ ≤ 32 / h * (w ^ 2 * f ^ 2 + (w ^ 2)⁻¹) := by gcongr
        _ ≤ 32 / h * (w ^ 2 * (d * Λ ^ 2 * euclideanSq g) + (w ^ 2)⁻¹) := by gcongr
        _ = 32 / h * (d * Λ ^ 2 * (w ^ 2 * euclideanSq g) + (w ^ 2)⁻¹) := by ring
    calc |PDE.vecDot (PDE.matVecMul (a x) g)
          ((2 * layerCutoff R h x) • PDE.spaceGradC1 (layerCutoff R h) x)|
        ≤ ∑ j : Fin d, |PDE.matVecMul (a x) g j *
            ((2 * layerCutoff R h x) • PDE.spaceGradC1 (layerCutoff R h) x) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, 32 / h * (d * Λ ^ 2 * (w ^ 2 * euclideanSq g) + (w ^ 2)⁻¹) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 32 * d / h * (d * Λ ^ 2 * (w ^ 2 * euclideanSq g) + (w ^ 2)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · have hzero : PDE.spaceGradC1 (layerCutoff (d := d) R h) x = 0 := by
      simp only [massLayer, mem_ofPred_eq, not_and_or, not_le, not_lt] at hx
      rcases hx with hx | hx
      · exact spaceGradC1_layerCutoff_eq_zero hh h4 hx
      · have hxt : x ∉ tsupport (layerCutoff (d := d) R h) := fun hxt => by
          have h1 := (mem_ball_zero_iff (by linarith) x).1 (tsupport_layerCutoff_subset hh h4 hxt)
          linarith
        have hfd : fderiv ℝ (layerCutoff (d := d) R h) x = 0 := by
          by_contra hne
          exact hxt (support_fderiv_subset ℝ hne)
        funext j
        simp [PDE.spaceGradC1, hfd]
    rw [hzero, smul_zero]
    simpa [PDE.vecDot] using hRHS

/-- `ψ_{α,δ}⁻² ⩽ d! (8/(αR²))ᵈ` where `|x|² ⩾ R²/4` (from `e^y ⩾ yᵈ/d!`). -/
theorem inv_greenWeight_sq_le {α δ τ R : ℝ} (hα : 0 < α) (hR : 0 < R) (hs : 0 < τ + δ ^ 2)
    {x : Vec d} (hx : R ^ 2 / 4 ≤ euclideanSq x) :
    (greenWeight d α δ τ x ^ 2)⁻¹ ≤ d.factorial * (8 / (α * R ^ 2)) ^ d := by
  set s : ℝ := τ + δ ^ 2 with hsdef
  set c : ℝ := α * R ^ 2 / 8 with hcdef
  have hc : 0 < c := by positivity
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have h1 : (s ^ ((d : ℝ) / 2)) ^ 2 = s ^ d := by
    rw [E7.rpow_half_sq hs.le, Real.rpow_natCast]
  have h2 : Real.exp (α * euclideanSq x / (4 * s)) ^ 2 = Real.exp (α * euclideanSq x / (2 * s)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  have h3 : c / s ≤ α * euclideanSq x / (2 * s) := by
    rw [div_le_div_iff₀ hs (by positivity)]
    simp only [hcdef]
    have := mul_le_mul_of_nonneg_left hx (mul_pos hα hs).le
    nlinarith [this]
  have h4 : (c / s) ^ d / d.factorial ≤ Real.exp (α * euclideanSq x / (2 * s)) :=
    (Real.pow_div_factorial_le_exp _ (by positivity) d).trans (Real.exp_le_exp.2 h3)
  have hsd : 0 < s ^ d := pow_pos hs d
  have h5 : c ^ d / d.factorial ≤ greenWeight d α δ τ x ^ 2 := by
    unfold greenWeight
    rw [mul_pow, ← hsdef, h1, h2]
    have hsc : s * (c / s) = c := by field_simp
    calc c ^ d / d.factorial = (s * (c / s)) ^ d / d.factorial := by rw [hsc]
      _ = s ^ d * ((c / s) ^ d / d.factorial) := by rw [mul_pow, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hsd.le
  have h6 := inv_anti₀ (by positivity) h5
  calc (greenWeight d α δ τ x ^ 2)⁻¹ ≤ (c ^ d / d.factorial)⁻¹ := h6
    _ = d.factorial * (8 / (α * R ^ 2)) ^ d := by
        rw [inv_div, hcdef, div_eq_mul_inv, ← inv_pow, inv_div]

/-- The constant of `uDelta_mass_le`. -/
def massBound (d : ℕ) (Λ α C t : ℝ) : ℝ :=
  128 * d * (d * Λ ^ 2 * ((C * 2) ^ 2 * (t + 1) ^ ((d : ℝ) / 2)) +
    d.factorial * (8 / α) ^ d * ((volume (ball (0 : Vec d) 1)).toReal * t))

theorem continuous_massBound (Λ α C : ℝ) : Continuous (massBound d Λ α C) := by
  unfold massBound
  have : Continuous fun t : ℝ => (t + 1) ^ ((d : ℝ) / 2) :=
    (Real.continuous_rpow_const (by positivity)).comp (continuous_id.add continuous_const)
  fun_prop

theorem massBound_nonneg {Λ α C t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) : 0 ≤ massBound d Λ α C t := by
  unfold massBound
  have : 0 ≤ (t + 1) ^ ((d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  positivity

open MaximumPrinciple in
/-- **The flux term is `O(1/R)`** (AKM.txt 30716-30729, the `lim sup` of the book): with
`ζ = layerCutoff R (R/4)`, `|1 − ∫ ζ² u_δ(t)| ⩽ massBound(t)/R`, uniformly in `δ ⩽ 1/2`
(`R ⩽ 1/δ`), from (E.35). -/
theorem uDelta_mass_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {α C δ : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (a : CoefficientField d Λ)
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)} (hU : IsUDelta Λ α C hδ a u)
    {R : ℝ} (hR1 : 1 ≤ R) (hR : R ≤ 1 / δ) {t : ℝ} (ht : 0 < t) :
    |1 - ∫ x in ball (0 : Vec d) (1 / δ), layerCutoff R (R / 4) x ^ 2 * u.toFun (x, t)| ≤
      massBound d Λ α C t / R := by
  obtain ⟨hsol, -, hinit, hE⟩ := hU
  have hR0 : 0 < R := by linarith
  have hh : 0 < R / 4 := by positivity
  have h4 : 4 * (R / 4) ≤ R := by linarith
  have hδR : δ ≤ R - 2 * (R / 4) := by linarith
  rw [uDelta_mass_identity hΛ hδ a hsol hinit hh h4 hR hδR ht]
  have hUm : MeasurableSet (ball (0 : Vec d) (1 / δ)) := (isOpen_ball_zero _).measurableSet
  set ψ : Vec d × ℝ → ℝ := fun z => greenWeight d α δ z.2 z.1 with hψdef
  set g : Vec d × ℝ → ℝ := fun z => ψ z * euclideanNorm (u.grad z) with hgdef
  set M : ℝ := d.factorial * (8 / (α * R ^ 2)) ^ d with hMdef
  have hM : 0 ≤ M := by positivity
  set G : Vec d × ℝ → ℝ := fun z => 32 * d / (R / 4) *
    (d * Λ ^ 2 * g z ^ 2 + (massLayer R (R / 4)).indicator (fun _ => M) z.1) with hGdef
  -- the pointwise bound
  have hpt : ∀ z ∈ (ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t), ‖PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z))
      (PDE.spaceGradC1 (fun y => layerCutoff R (R / 4) y ^ 2) z.1)‖ₑ ≤ ENNReal.ofReal (G z) := by
    rintro ⟨x, τ⟩ ⟨-, hτ⟩
    have hs : 0 < τ + δ ^ 2 := by have := hτ.1; positivity
    have hw : 0 < ψ (x, τ) := by
      simp only [hψdef, greenWeight]
      exact mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_vecDot_cutoff_le a hh h4 x (u.grad (x, τ)) hw).trans ?_)
    simp only [hGdef, hgdef]
    have hn : euclideanNorm (u.grad (x, τ)) ^ 2 = euclideanSq (u.grad (x, τ)) :=
      Real.sq_sqrt (euclideanSq_nonneg' _)
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (le_of_eq ?_)
      (by positivity)) ?_) (by positivity)
    · rw [mul_pow, hn]
    · by_cases hx : x ∈ massLayer R (R / 4)
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        refine inv_greenWeight_sq_le hα hR0 hs ?_
        have := hx.1
        nlinarith
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  -- measurability
  have hμ : volume.restrict ((ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t)) = (volume.restrict (ball (0 : Vec d) (1 / δ))).prod (volume.restrict (Ioo (0 : ℝ) t)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hg2 : eLpNorm g 2 (volume.restrict ((ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t))) ≤
      ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4)) := le_self_add.trans (hE t ht)
  have hgm : AEStronglyMeasurable g (volume.restrict ((ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t))) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg2)
  have hindm : Measurable fun z : Vec d × ℝ => (massLayer R (R / 4)).indicator (fun _ => M) z.1 :=
    (measurable_const.indicator (measurableSet_massLayer R (R / 4))).comp measurable_fst
  have hGm : AEMeasurable (fun z => ENNReal.ofReal (G z)) (volume.restrict ((ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((hgm.aemeasurable.pow_const 2).const_mul _).add hindm.aemeasurable).const_mul _)
  -- the two pieces
  have hP1 : ∫⁻ z in (ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t), ENNReal.ofReal (g z ^ 2) ≤
      ENNReal.ofReal ((C * 2) ^ 2 * (t + 1) ^ ((d : ℝ) / 2)) := by
    rw [lintegral_ofReal_sq_eq _ hgm]
    have hb0 : 0 ≤ C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4) := by positivity
    calc eLpNorm g 2 (volume.restrict ((ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t))) ^ 2
        ≤ ENNReal.ofReal (C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4)) ^ 2 := by gcongr
      _ = ENNReal.ofReal ((C * 2 * (t + δ ^ 2) ^ ((d : ℝ) / 4)) ^ 2) :=
          (ENNReal.ofReal_pow hb0 2).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hq : ((t + δ ^ 2) ^ ((d : ℝ) / 4)) ^ 2 = (t + δ ^ 2) ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
            ring_nf
          have hmono : (t + δ ^ 2) ^ ((d : ℝ) / 2) ≤ (t + 1) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
          rw [mul_pow, hq]
          gcongr
  have hP2 : ∫⁻ z in (ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t), ENNReal.ofReal ((massLayer R (R / 4)).indicator (fun _ => M) z.1) ≤
      ENNReal.ofReal (d.factorial * (8 / α) ^ d * ((volume (ball (0 : Vec d) 1)).toReal * t)) := by
    have hle : ∀ z : Vec d × ℝ, ENNReal.ofReal ((massLayer R (R / 4)).indicator (fun _ => M) z.1) ≤
        (ball (0 : Vec d) R ×ˢ univ).indicator (fun _ => ENNReal.ofReal M) z := by
      rintro ⟨x, τ⟩
      by_cases hx : x ∈ massLayer R (R / 4)
      · have hxB : (x, τ) ∈ ball (0 : Vec d) R ×ˢ (univ : Set ℝ) :=
          ⟨(mem_ball_zero_iff hR0 x).2 hx.2, mem_univ _⟩
        rw [indicator_of_mem hx, indicator_of_mem hxB]
      · rw [indicator_of_notMem hx, ENNReal.ofReal_zero]
        exact bot_le
    have hBm : MeasurableSet (ball (0 : Vec d) R ×ˢ (univ : Set ℝ)) :=
      (isOpen_ball_zero R).measurableSet.prod MeasurableSet.univ
    calc ∫⁻ z in (ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t), ENNReal.ofReal ((massLayer R (R / 4)).indicator (fun _ => M) z.1)
        ≤ ∫⁻ z in (ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t), (ball (0 : Vec d) R ×ˢ univ).indicator (fun _ => ENNReal.ofReal M) z :=
          lintegral_mono hle
      _ = ENNReal.ofReal M * volume ((ball (0 : Vec d) R ×ˢ univ) ∩ ((ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t))) := by
          rw [lintegral_indicator_const hBm, Measure.restrict_apply hBm]
      _ ≤ ENNReal.ofReal M * volume (ball (0 : Vec d) R ×ˢ (Ioo (0 : ℝ) t)) := by
          gcongr
          rintro ⟨x, τ⟩ ⟨⟨hx, -⟩, -, hτ⟩
          exact ⟨hx, hτ⟩
      _ = ENNReal.ofReal M * (ENNReal.ofReal (R ^ d) * volume (ball (0 : Vec d) 1) *
            ENNReal.ofReal t) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, volume_ball_eq_pow 0 hR0,
            Real.volume_Ioo, sub_zero]
      _ = ENNReal.ofReal (M * (R ^ d * (volume (ball (0 : Vec d) 1)).toReal * t)) := by
          have hRd0 : 0 ≤ R ^ d := by positivity
          have hv : 0 ≤ (volume (ball (0 : Vec d) 1)).toReal := ENNReal.toReal_nonneg
          rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (mul_nonneg hRd0 hv),
            ENNReal.ofReal_mul hRd0, ENNReal.ofReal_toReal (volume_ball_zero_lt_top 1).ne]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hRd : 1 ≤ R ^ d := one_le_pow₀ hR1
          have hv : 0 ≤ (volume (ball (0 : Vec d) 1)).toReal := ENNReal.toReal_nonneg
          have hMR : M * R ^ d ≤ d.factorial * (8 / α) ^ d := by
            have hRd0 : 0 < R ^ d := by positivity
            have he : M * R ^ d = d.factorial * (8 / α) ^ d / R ^ d := by
              simp only [hMdef]
              field_simp
              have h1 : R ^ (d * 2) * R⁻¹ ^ (d * 2) = 1 := by
                rw [← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow]
              linear_combination (α⁻¹ ^ d * 8 ^ d) * h1
            rw [he]
            exact div_le_self (by positivity) hRd
          calc M * (R ^ d * (volume (ball (0 : Vec d) 1)).toReal * t)
              = M * R ^ d * ((volume (ball (0 : Vec d) 1)).toReal * t) := by ring
            _ ≤ _ := by gcongr
  -- assembly
  have hint : ∫⁻ z in (ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t), ENNReal.ofReal (G z) ≤ ENNReal.ofReal (massBound d Λ α C t / R) := by
    have hsplit : ∀ z, ENNReal.ofReal (G z) = ENNReal.ofReal (32 * d / (R / 4)) *
        (ENNReal.ofReal (d * Λ ^ 2) * ENNReal.ofReal (g z ^ 2) +
          ENNReal.ofReal ((massLayer R (R / 4)).indicator (fun _ => M) z.1)) := fun z => by
      simp only [hGdef]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
        (indicator_nonneg (fun _ _ => hM) _), ENNReal.ofReal_mul (by positivity)]
    simp_rw [hsplit]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' ((hgm.aemeasurable.pow_const 2).ennreal_ofReal.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (32 * d / (R / 4)) *
          (ENNReal.ofReal (d * Λ ^ 2) * (∫⁻ z in (ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t), ENNReal.ofReal (g z ^ 2)) +
            ∫⁻ z in (ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t), ENNReal.ofReal ((massLayer R (R / 4)).indicator (fun _ => M) z.1))
        ≤ ENNReal.ofReal (32 * d / (R / 4)) *
          (ENNReal.ofReal (d * Λ ^ 2) * ENNReal.ofReal ((C * 2) ^ 2 * (t + 1) ^ ((d : ℝ) / 2)) +
            ENNReal.ofReal (d.factorial * (8 / α) ^ d *
              ((volume (ball (0 : Vec d) 1)).toReal * t))) :=
          by gcongr
      _ = ENNReal.ofReal (massBound d Λ α C t / R) := by
          have h1 : 0 ≤ (t + 1) ^ ((d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
          have hv : 0 ≤ (volume (ball (0 : Vec d) 1)).toReal := ENNReal.toReal_nonneg
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [massBound]
          field_simp
          ring
  have hiter : ∫⁻ z in (ball (0 : Vec d) (1 / δ)) ×ˢ (Ioo (0 : ℝ) t), ENNReal.ofReal (G z) =
      ∫⁻ τ in (Ioo (0 : ℝ) t), ∫⁻ x in (ball (0 : Vec d) (1 / δ)), ENNReal.ofReal (G (x, τ)) := by
    rw [hμ] at hGm ⊢
    exact lintegral_prod_symm _ hGm
  have key : ‖∫ τ in (Ioo (0 : ℝ) t), ∫ x in (ball (0 : Vec d) (1 / δ)), PDE.vecDot (PDE.matVecMul (a x) (u.grad (x, τ)))
      (PDE.spaceGradC1 (fun y => layerCutoff R (R / 4) y ^ 2) x)‖ₑ ≤
      ENNReal.ofReal (massBound d Λ α C t / R) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (lintegral_mono fun τ => enorm_integral_le_lintegral_enorm _).trans ?_
    refine le_trans ?_ (hiter ▸ hint)
    refine setLIntegral_mono' measurableSet_Ioo fun τ hτ => ?_
    exact setLIntegral_mono' hUm fun x hx => hpt (x, τ) ⟨hx, hτ⟩
  rw [Real.enorm_eq_ofReal_abs] at key
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (massBound_nonneg hα ht.le) hR0.le)).1 key

end E8

end QSH
