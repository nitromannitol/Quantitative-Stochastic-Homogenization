import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyers
import QuantitativeStochasticHomogenization.AppC.LipschitzKappa
import EllipticRegularity.Parabolic.Chain.Integral

/-!
# Section 8.2: the global parabolic Meyers estimate (8.17), local pieces

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the global Meyers estimate (8.17) for the constant symmetric matrix `ā`.

Filled gap: the book cites [7, Proposition B.2] (AKM 19158-19163) and gives no proof. No printed
step is replaced. This file contains three local pieces of the standard proof (see
`GlobalMeyers.lean` for the route):

* `exists_exterior_density_all_scales` and `exists_exterior_density_of_not_subset`: a bounded
  Lipschitz domain has exterior density at every scale, `a |B_r(z)| ≤ |B_r(z) \ U|` for `z ∈ ∂U`
  and every `r > 0` (the bound used inside the proof of `exterior_kappa_lt_top`, restated), and
  hence `a 2^{-d} |B_{2r}(x)| ≤ |B_{2r}(x) \ U|` whenever `B_r(x) ⊄ U`. This is the density
  hypothesis of the lateral slice Sobolev–Poincaré inequality
  (`exists_parabolicSobolevPoincare_slice_lateral`) at every scale.
* `setAverage_sq_le_of_slice_bound`: the interpolation of Giaquinta and Struwe. If on almost
  every time slice `a(τ) ≤ A (b(τ) + g)` and `a(τ)² ≤ S`, then for `1 ≤ p < 2`
  `⨍_J a² ≤ θ S + C_θ A² ((⨍_J b^p)^{2/p} + g²)`. With `a(τ) = ‖v(τ) - c‖_{L̲²(B_r)}`,
  `b(τ) = ‖∇v(τ)‖_{L̲^p(B_r)}`, `p = 2d/(d+2)`, `A = C r` (the slice Sobolev–Poincaré inequality)
  and `S` the energy term of the Caccioppoli inequality, this is the step that turns the mixed
  norm `L²_t L^p_x` of the Sobolev–Poincaré inequality into `L^p` in space-time.
-/

open MeasureTheory Filter Topology Set
open PDE.Parabolic.WeakSlice
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Exterior density at every scale -/

/-- **Exterior density of a bounded Lipschitz domain at every scale**: there is `a ∈ (0, 1/2]`
with `a |B_r(z)| ≤ |B_r(z) \ U|` for every `z ∈ ∂U` and every `r > 0`. For `r ≤ R` this is the
boundary density of Lipschitz domains (`hasBoundaryDensity_of_isLipschitzDomain`); for `r > R`,
with `R` so large that `|B_R| ≥ 2|U|`, it holds with `a = 1/2`. (This is the bound proved inside
`exterior_kappa_lt_top`.) -/
theorem exists_exterior_density_all_scales {U : Set (Vec d)} (hd : 0 < d)
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r →
      a * volume.real (ball z r) ≤ volume.real (ball z r \ U) := by
  set ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  set R : ℝ := max 1 (2 * volume.real U / ω) with hRdef
  obtain ⟨c, hc, _, hden⟩ := hasBoundaryDensity_of_isLipschitzDomain hU hUb R
  refine ⟨min c (1 / 2 : ℝ), lt_min hc (by norm_num), min_le_right _ _, ?_⟩
  have hac : min c (1 / 2 : ℝ) ≤ c := min_le_left _ _
  have ha2 : min c (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  intro z hz r hr
  by_cases hrR : r ≤ R
  · exact (mul_le_mul_of_nonneg_right hac measureReal_nonneg).trans (hden z hz r hr hrR).2
  · have hr1 : 1 ≤ r := (le_max_left _ _).trans (le_of_not_ge hrR)
    have hpow : r ≤ r ^ d := le_self_pow₀ hr1 hd.ne'
    have hvol : 2 * volume.real U ≤ volume.real (ball z r) := by
      have hvol' : 2 * volume.real U ≤ r * ω := by
        have h := (le_max_right (1 : ℝ) (2 * volume.real U / ω)).trans (le_of_not_ge hrR)
        exact (div_le_iff₀ hω).mp h
      rw [volume_real_ball_eq_unit z hr]
      exact hvol'.trans (mul_le_mul_of_nonneg_right hpow hω.le)
    have hdiff := le_measureReal_sdiff (μ := volume) (s₁ := ball z r) (s₂ := U) hUt
    have hfac := mul_le_mul_of_nonneg_right ha2 (measureReal_nonneg (μ := volume) (s := ball z r))
    linarith

/-- **Exterior density on the balls that leave `U`**: there is `a > 0` such that
`a |B_{2r}(x)| ≤ |B_{2r}(x) \ U|` whenever `B_r(x) ⊄ U`. If `B_r(x)` meets `U`, it meets `∂U` at
some `z` (a ball is connected), and `B_r(z) ⊆ B_{2r}(x)` with `|B_r(z)| = 2^{-d} |B_{2r}(x)|`;
otherwise `B_r(x) ⊆ B_{2r}(x) \ U`. -/
theorem exists_exterior_density_of_not_subset {U : Set (Vec d)} (hd : 0 < d)
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ a : ℝ, 0 < a ∧ ∀ (x : Vec d) (r : ℝ), 0 < r → ¬ ball x r ⊆ U →
      a * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) \ U) := by
  obtain ⟨a, ha, ha2, hden⟩ := exists_exterior_density_all_scales hd hU hUb
  refine ⟨a * (2 ^ d)⁻¹, by positivity, fun x r hr hnot => ?_⟩
  have hr2 : 0 < 2 * r := by linarith
  have hω0 : 0 ≤ (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ENNReal.toReal_nonneg
  -- `|B_r(y)| = 2^{-d} |B_{2r}(x)|`
  have hratio : ∀ y : Vec d, (2 ^ d)⁻¹ * volume.real (ball x (2 * r)) = volume.real (ball y r) := by
    intro y
    rw [volume_real_ball_eq_unit x hr2, volume_real_ball_eq_unit y hr, mul_pow, ← mul_assoc,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hBt : volume (ball x (2 * r)) ≠ ⊤ := volume_ball_ne_top' x (2 * r)
  have hsub_t : volume (ball x (2 * r) \ U) ≠ ⊤ :=
    ne_top_of_le_ne_top hBt (measure_mono sdiff_subset)
  by_cases hmeet : (ball x r ∩ U).Nonempty
  · obtain ⟨z, hz, hzB⟩ :=
      exists_mem_frontier_of_not_subset hU.1 (isPreconnected_ball x hr) hmeet hnot
    have hzx : euclideanNorm (z - x) < r := hzB
    have hsub : ball z r ⊆ ball x (2 * r) := ball_subset_ball_of_norm (by linarith)
    have h1 := hden z hz r hr
    have h2 : volume.real (ball z r \ U) ≤ volume.real (ball x (2 * r) \ U) :=
      measureReal_mono (sdiff_subset_sdiff_left hsub) hsub_t
    calc a * (2 ^ d)⁻¹ * volume.real (ball x (2 * r))
        = a * volume.real (ball z r) := by rw [mul_assoc, hratio z]
      _ ≤ _ := h1.trans h2
  · have hsub : ball x r ⊆ ball x (2 * r) \ U := by
      intro y hy
      refine ⟨ball_subset_ball_of_norm (by
        have : euclideanNorm (x - x) = 0 := by simp [euclideanNorm, euclideanSq, dot]
        linarith) hy, fun hyU => hmeet ⟨y, hy, hyU⟩⟩
    have h2 : volume.real (ball x r) ≤ volume.real (ball x (2 * r) \ U) :=
      measureReal_mono hsub hsub_t
    have hB0 : 0 ≤ volume.real (ball x r) := measureReal_nonneg
    calc a * (2 ^ d)⁻¹ * volume.real (ball x (2 * r))
        = a * volume.real (ball x r) := by rw [mul_assoc, hratio x]
      _ ≤ 1 * volume.real (ball x r) :=
          mul_le_mul_of_nonneg_right (by linarith) hB0
      _ ≤ _ := by rw [one_mul]; exact h2

/-! ## The interpolation of Giaquinta and Struwe -/

/-- `(x + y)^q ≤ 4 (x^q + y^q)` for `x, y ≥ 0` and `0 ≤ q ≤ 2`. -/
theorem add_rpow_le_four_mul {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq0 : 0 ≤ q) (hq : q ≤ 2) :
    (x + y) ^ q ≤ 4 * (x ^ q + y ^ q) := by
  have hxq := Real.rpow_nonneg hx q
  have hyq := Real.rpow_nonneg hy q
  have hm0 : 0 ≤ max x y := le_max_of_le_left hx
  have hm : x + y ≤ 2 * max x y := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax : max x y ^ q ≤ x ^ q + y ^ q := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : (2 : ℝ) ^ q ≤ 4 := by
    calc (2 : ℝ) ^ q ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq
      _ = 4 := by norm_num
  calc (x + y) ^ q ≤ (2 * max x y) ^ q := Real.rpow_le_rpow (add_nonneg hx hy) hm hq0
    _ = 2 ^ q * max x y ^ q := Real.mul_rpow (by norm_num) hm0
    _ ≤ 4 * (x ^ q + y ^ q) :=
        mul_le_mul h2 hmax (Real.rpow_nonneg hm0 q) (by norm_num)

/-- **Young's inequality with a small parameter**: for `S, Z ≥ 0`, `θ > 0` and `0 < α < 1`,
`S^α Z^{1-α} ≤ θ S + θ^{-α/(1-α)} Z`. -/
theorem rpow_mul_rpow_le_young {S Z θ α : ℝ} (hS : 0 ≤ S) (hZ : 0 ≤ Z) (hθ : 0 < θ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    S ^ α * Z ^ (1 - α) ≤ θ * S + θ ^ (-(α / (1 - α))) * Z := by
  have h1α : 0 < 1 - α := by linarith
  have hθS : 0 ≤ θ * S := mul_nonneg hθ.le hS
  have hb : 0 ≤ θ ^ (-(α / (1 - α))) * Z := mul_nonneg (Real.rpow_nonneg hθ.le _) hZ
  have key := Real.geom_mean_le_arith_mean2_weighted hα0.le h1α.le hθS hb (by ring)
  have hθα : θ ^ α ≠ 0 := (Real.rpow_pos_of_pos hθ α).ne'
  have e : (θ * S) ^ α * (θ ^ (-(α / (1 - α))) * Z) ^ (1 - α) = S ^ α * Z ^ (1 - α) := by
    rw [Real.mul_rpow hθ.le hS, Real.mul_rpow (Real.rpow_nonneg hθ.le _) hZ,
      ← Real.rpow_mul hθ.le, neg_mul, div_mul_cancel₀ α h1α.ne', Real.rpow_neg hθ.le]
    have h : θ ^ α * S ^ α * ((θ ^ α)⁻¹ * Z ^ (1 - α)) =
        (θ ^ α * (θ ^ α)⁻¹) * (S ^ α * Z ^ (1 - α)) := by ring
    rw [h, mul_inv_cancel₀ hθα, one_mul]
  rw [e] at key
  nlinarith [mul_nonneg h1α.le hθS, mul_nonneg hα0.le hb]

/-- **The interpolation of Giaquinta and Struwe.** Let `1 ≤ p < 2`, `θ > 0` and `J` a set of
finite positive measure. If on almost every `τ ∈ J`, `0 ≤ a(τ) ≤ A (b(τ) + g)`, `b(τ) ≥ 0` and
`a(τ)² ≤ S`, then
`⨍_J a² ≤ θ S + 64 θ^{-(2-p)/p} A² ((⨍_J b^p)^{2/p} + g²)`.
Proof: `a² = (a²)^{(2-p)/2} a^p ≤ S^{(2-p)/2} (A (b + g))^p`, average over `J`, and Young's
inequality with the exponents `2/(2-p)` and `2/p`. -/
theorem setAverage_sq_le_of_slice_bound {p θ : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (hθ : 0 < θ)
    {J : Set ℝ} (hJ0 : volume J ≠ 0) (hJt : volume J ≠ ⊤) (a b : ℝ → ℝ) {A g S : ℝ}
    (hA : 0 ≤ A) (hg : 0 ≤ g) (hS : 0 ≤ S)
    (h : ∀ᵐ τ ∂(volume.restrict J), 0 ≤ a τ ∧ a τ ^ 2 ≤ S ∧ 0 ≤ b τ ∧ a τ ≤ A * (b τ + g))
    (hb : IntegrableOn (fun τ => b τ ^ p) J) :
    ⨍ τ in J, a τ ^ 2 ≤
      θ * S + 64 * θ ^ (-((2 - p) / p)) * A ^ 2 * ((⨍ τ in J, b τ ^ p) ^ (2 / p) + g ^ 2) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = (2 - p) / 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hαdef]; linarith
  have hα1 : α < 1 := by rw [hαdef]; linarith
  have h1α : 1 - α = p / 2 := by rw [hαdef]; ring
  have hαr : α / (1 - α) = (2 - p) / p := by
    rw [h1α, hαdef]; field_simp
  set V := volume.real J with hVdef
  have hV : 0 < V := ENNReal.toReal_pos hJ0 hJt
  have hgp : 0 ≤ g ^ p := Real.rpow_nonneg hg p
  have hAp : 0 ≤ A ^ p := Real.rpow_nonneg hA p
  set c : ℝ := S ^ α * (4 * A ^ p) with hcdef
  have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg hS α) (by positivity)
  -- the pointwise bound `a² ≤ c (b^p + g^p)`
  have hpt : ∀ᵐ τ ∂(volume.restrict J), a τ ^ 2 ≤ c * (b τ ^ p + g ^ p) := by
    filter_upwards [h] with τ ⟨ha, haS, hbτ, hab⟩
    have e1 : a τ ^ 2 = (a τ ^ 2) ^ α * a τ ^ p := by
      rw [← Real.rpow_natCast (a τ) 2, ← Real.rpow_mul ha,
        ← Real.rpow_add' ha (by rw [hαdef]; push_cast; linarith)]
      congr 1
      rw [hαdef]; push_cast; ring
    have h1 : (a τ ^ 2) ^ α ≤ S ^ α := Real.rpow_le_rpow (sq_nonneg _) haS hα0.le
    have h2 : a τ ^ p ≤ A ^ p * (4 * (b τ ^ p + g ^ p)) := by
      calc a τ ^ p ≤ (A * (b τ + g)) ^ p := Real.rpow_le_rpow ha hab hp0.le
        _ = A ^ p * (b τ + g) ^ p := Real.mul_rpow hA (add_nonneg hbτ hg)
        _ ≤ A ^ p * (4 * (b τ ^ p + g ^ p)) :=
            mul_le_mul_of_nonneg_left (add_rpow_le_four_mul hbτ hg hp0.le hp2.le) hAp
    rw [e1]
    calc (a τ ^ 2) ^ α * a τ ^ p ≤ S ^ α * (A ^ p * (4 * (b τ ^ p + g ^ p))) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg ha p) (Real.rpow_nonneg hS α)
      _ = c * (b τ ^ p + g ^ p) := by rw [hcdef]; ring
  -- the average
  set x := ⨍ τ in J, b τ ^ p with hxdef
  have hx0 : 0 ≤ x := by
    rw [hxdef, setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 hV.le) (integral_nonneg_of_ae ?_)
    filter_upwards [h] with τ hτ
    exact Real.rpow_nonneg hτ.2.2.1 p
  have hint : IntegrableOn (fun τ => c * (b τ ^ p + g ^ p)) J :=
    (hb.add (integrableOn_const hJt)).const_mul c
  have havg : ⨍ τ in J, a τ ^ 2 ≤ c * (x + g ^ p) := by
    rw [setAverage_eq, smul_eq_mul]
    have hI : ∫ τ in J, a τ ^ 2 ≤ ∫ τ in J, c * (b τ ^ p + g ^ p) :=
      integral_mono_of_nonneg (Eventually.of_forall fun τ => sq_nonneg _) hint hpt
    have hE : ∫ τ in J, c * (b τ ^ p + g ^ p) = c * (V * x + V * g ^ p) := by
      rw [integral_const_mul, integral_add hb (integrableOn_const hJt), setIntegral_const,
        smul_eq_mul, hxdef, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV.ne',
        one_mul]
    calc V⁻¹ * ∫ τ in J, a τ ^ 2 ≤ V⁻¹ * (c * (V * x + V * g ^ p)) :=
          mul_le_mul_of_nonneg_left (hI.trans_eq hE) (inv_nonneg.2 hV.le)
      _ = c * (x + g ^ p) := by field_simp
  -- Young's inequality
  set T : ℝ := 4 * A ^ p * (x + g ^ p) with hTdef
  have hT : 0 ≤ T := by positivity
  set Z : ℝ := T ^ (2 / p) with hZdef
  have hZ : 0 ≤ Z := Real.rpow_nonneg hT _
  have hZT : Z ^ (1 - α) = T := by
    rw [hZdef, ← Real.rpow_mul hT, h1α, show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]
  have hY := rpow_mul_rpow_le_young hS hZ hθ hα0 hα1
  rw [hZT, hαr] at hY
  -- `Z ≤ 64 A² (x^{2/p} + g²)`
  have hq0 : 0 ≤ 2 / p := by positivity
  have hq2 : 2 / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
  have hApq : (A ^ p) ^ (2 / p) = A ^ 2 := by
    rw [← Real.rpow_mul hA, show p * (2 / p) = (2 : ℕ) by field_simp; norm_num, Real.rpow_natCast]
  have hgpq : (g ^ p) ^ (2 / p) = g ^ 2 := by
    rw [← Real.rpow_mul hg, show p * (2 / p) = (2 : ℕ) by field_simp; norm_num, Real.rpow_natCast]
  have h4 : (4 : ℝ) ^ (2 / p) ≤ 16 := by
    calc (4 : ℝ) ^ (2 / p) ≤ 4 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq2
      _ = 16 := by norm_num
  have hZb : Z ≤ 64 * A ^ 2 * (x ^ (2 / p) + g ^ 2) := by
    have hsum := add_rpow_le_four_mul hx0 hgp hq0 hq2
    rw [hgpq] at hsum
    have hx2 : 0 ≤ x ^ (2 / p) + g ^ 2 := add_nonneg (Real.rpow_nonneg hx0 _) (sq_nonneg _)
    calc Z = (4 : ℝ) ^ (2 / p) * A ^ 2 * (x + g ^ p) ^ (2 / p) := by
          rw [hZdef, hTdef, Real.mul_rpow (by positivity) (add_nonneg hx0 hgp),
            Real.mul_rpow (by norm_num) hAp, hApq]
      _ ≤ 16 * A ^ 2 * (4 * (x ^ (2 / p) + g ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)) hsum
            (Real.rpow_nonneg (add_nonneg hx0 hgp) _) (by positivity)
      _ = 64 * A ^ 2 * (x ^ (2 / p) + g ^ 2) := by ring
  have hθp : 0 ≤ θ ^ (-((2 - p) / p)) := Real.rpow_nonneg hθ.le _
  calc ⨍ τ in J, a τ ^ 2 ≤ c * (x + g ^ p) := havg
    _ = S ^ α * T := by rw [hcdef, hTdef]; ring
    _ ≤ θ * S + θ ^ (-((2 - p) / p)) * Z := hY
    _ ≤ θ * S + θ ^ (-((2 - p) / p)) * (64 * A ^ 2 * (x ^ (2 / p) + g ^ 2)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hZb hθp)
    _ = _ := by ring


/-! ## The interior Caccioppoli inequality with the energy term -/

/-- **`v - c` as an energy function** on `U × I` with `|U|, |I| < ∞`, with the gradient of `v`. -/
def subConstParH1 {U : Set (Vec d)} {I : Set ℝ} (hU : MeasurableSet U) (hUt : volume U ≠ ⊤)
    (hIt : volume I ≠ ⊤) (v : PDE.ParH1Function U I) (c : ℝ) : PDE.ParH1Function U I where
  toFun z := v.toFun z - c
  grad := v.grad
  memL2 := by
    have hfin : volume (U ×ˢ I) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top hUt hIt
    have : IsFiniteMeasure (volume.restrict (U ×ˢ I)) := isFiniteMeasure_restrict.mpr hfin
    exact v.memL2.sub (memLp_const c)
  gradMemL2 := v.gradMemL2
  sliceWeakGradient := by
    have h1 := PDE.Parabolic.Energy.ae_slice_memLp hU v.memL2
    have h3 := ae_all_iff.2 fun i => PDE.Parabolic.Energy.ae_slice_memLp hU (v.gradMemL2 i)
    filter_upwards [h1, h3, v.sliceWeakGradient] with t ht1 ht3 ht4
    have m1 := (memLp_indicator_iff_restrict hU).1 ht1
    have m3 := fun i => (memLp_indicator_iff_restrict hU).1 (ht3 i)
    have hl := PDE.HasWeakGradientOn.of_contDiff (U := U) (contDiff_const (c := c))
    have hg : (fun (x : Vec d) (i : Fin d) =>
        fderiv ℝ (fun _ : Vec d => c) x (PDE.basisVec i)) = fun _ _ => 0 := by
      funext x i
      simp
    rw [hg] at hl
    have h := ht4.sub hl (m1.locallyIntegrable (by norm_num)) continuous_const.locallyIntegrable
      (fun i => (m3 i).locallyIntegrable (by norm_num)) (fun i => continuous_const.locallyIntegrable)
    convert h using 1
    · funext x
      simp [PDE.parSlice]
    · funext x i
      simp
  sliceL2loc t ht K hK hKU := by
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (v.sliceL2loc t ht K hK hKU).sub (memLp_const c)
  weakCont ψ hψ := by
    obtain ⟨hψL2, K, hK, hKU, hψ0⟩ := hψ
    have hψK : MemLp ψ 2 (volume.restrict K) :=
      hψL2.mono_measure (Measure.restrict_mono hKU le_rfl)
    have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
    have hψi : IntegrableOn ψ U := hψL2.integrable one_le_two
    refine ((v.weakCont ψ ⟨hψL2, K, hK, hKU, hψ0⟩).sub
      (continuousOn_const (c := c * ∫ x in U, ψ x))).congr fun t ht => ?_
    have hwK : IntegrableOn (fun x : Vec d => v.toFun (x, t) * ψ x) K :=
      PDE.integrableOn_mul_of_memL2On (v.sliceL2loc t ht K hK hKU) hψK
    have hw : IntegrableOn (fun x : Vec d => v.toFun (x, t) * ψ x) U :=
      hwK.of_forall_sdiff_eq_zero hU (by
        intro x hx
        simp [hψ0 x hx.2])
    show (∫ x in U, (v.toFun (x, t) - c) * ψ x) =
      (∫ x in U, v.toFun (x, t) * ψ x) - c * ∫ x in U, ψ x
    rw [← integral_const_mul, ← integral_sub hw (hψi.const_mul c)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)

@[simp] theorem subConstParH1_toFun {U : Set (Vec d)} {I : Set ℝ} (hU : MeasurableSet U)
    (hUt : volume U ≠ ⊤) (hIt : volume I ≠ ⊤) (v : PDE.ParH1Function U I) (c : ℝ)
    (z : Vec d × ℝ) : (subConstParH1 hU hUt hIt v c).toFun z = v.toFun z - c := rfl

@[simp] theorem subConstParH1_grad {U : Set (Vec d)} {I : Set ℝ} (hU : MeasurableSet U)
    (hUt : volume U ≠ ⊤) (hIt : volume I ≠ ⊤) (v : PDE.ParH1Function U I) (c : ℝ) :
    (subConstParH1 hU hUt hIt v c).grad = v.grad := rfl

/-- `v - c` solves `∂ₜ(v - c) = ∇·G` when `v` does: `∫ ∂ₜφ = 0` for a test function `φ`. -/
theorem isParabolicFluxSolution_subConstParH1 {U : Set (Vec d)} {I : Set ℝ}
    (hU : MeasurableSet U) (hUt : volume U ≠ ⊤) (hIt : volume I ≠ ⊤)
    {v : PDE.ParH1Function U I} {G : Vec d × ℝ → Vec d} (hv : IsParabolicFluxSolution U I v G)
    (c : ℝ) : IsParabolicFluxSolution U I (subConstParH1 hU hUt hIt v c) G := by
  intro φ
  obtain ⟨hi, he⟩ := hv φ
  have hti : Integrable (PDE.parTimeDeriv φ.toFun) :=
    PDE.Parabolic.Chain.integrable_parTimeDeriv φ.toFun φ.contDiff φ.hasCompactSupport
  have hti' : IntegrableOn (fun z => c * PDE.parTimeDeriv φ.toFun z) (U ×ˢ I) :=
    (hti.const_mul c).integrableOn
  have hzero : ∫ z in U ×ˢ I, PDE.parTimeDeriv φ.toFun z = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact PDE.Parabolic.Chain.integral_parTimeDeriv_eq_zero φ.toFun φ.contDiff
        φ.hasCompactSupport
    · intro z hz
      have hns : z ∉ tsupport φ.toFun := fun h =>
        hz (prod_mono subset_rfl interior_subset (φ.tsupport_subset h))
      simp [PDE.parTimeDeriv, fderiv_of_notMem_tsupport ℝ hns]
  have heq : (fun z => -((subConstParH1 hU hUt hIt v c).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot (G z) (PDE.parSpaceGrad φ.toFun z)) = fun z =>
      (-(v.toFun z * PDE.parTimeDeriv φ.toFun z) + dot (G z) (PDE.parSpaceGrad φ.toFun z)) +
        c * PDE.parTimeDeriv φ.toFun z := by
    funext z
    simp only [subConstParH1_toFun]
    ring
  rw [heq]
  refine ⟨hi.add hti', ?_⟩
  rw [integral_add hi hti', integral_const_mul, he, hzero]
  ring

/-- The pointwise lower bound of the flux term (`flux_cutoff_lower` of
`GlobalMeyersCaccioppoli.lean`, private there; the same copy as in `GlobalMeyers.lean`). -/
private theorem flux_cutoff_lower_local {aBar : Mat d} (hsym : aBar.transpose = aBar) {L : ℝ}
    (hlow : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ))
    (hup : ∀ ξ : Vec d, dot ξ (aBar.mulVec ξ) ≤ L * euclideanSq ξ) (g e f : Vec d) (η w : ℝ) :
    η ^ 2 * euclideanSq g / 4 - (2 * L + 1) * w ^ 2 * euclideanSq e -
        2 * η ^ 2 * euclideanSq f ≤
      ∑ i, (aBar.mulVec g + f) i * (η ^ 2 * g i + 2 * η * w * e i) := by
  have hdot : ∀ x y : Vec d, dot x y = x ⬝ᵥ y := fun _ _ => rfl
  have hsq : ∀ x : Vec d, euclideanSq x = x ⬝ᵥ x := fun _ => rfl
  have hnn : ∀ x : Vec d, 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hsymm : (aBar.mulVec g) ⬝ᵥ e = g ⬝ᵥ (aBar.mulVec e) := by
    calc (aBar.mulVec g) ⬝ᵥ e = (Matrix.vecMul g aBar.transpose) ⬝ᵥ e := by
          rw [Matrix.vecMul_transpose]
      _ = g ⬝ᵥ (aBar.transpose.mulVec e) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = g ⬝ᵥ (aBar.mulVec e) := by rw [hsym]
  have hsymm' : e ⬝ᵥ (aBar.mulVec g) = g ⬝ᵥ (aBar.mulVec e) := by
    rw [dotProduct_comm, hsymm]
  have h1 : 0 ≤ (η • g + (2 * w) • e) ⬝ᵥ (aBar.mulVec (η • g + (2 * w) • e)) :=
    (hnn _).trans (by rw [← hsq, ← hdot]; exact hlow _)
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm'] at h1
  have hY1 := hnn (η • f + (η / 2) • g)
  have hY2 := hnn (η • f + w • e)
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_comm g f, dotProduct_comm e f] at hY1 hY2
  have ha := hlow g
  have hc := hup e
  rw [hdot, hsq] at ha
  rw [hdot, hsq] at hc
  have hp1 := mul_nonneg (sq_nonneg η) (sub_nonneg.2 ha)
  have hp2 := mul_nonneg (sq_nonneg w) (sub_nonneg.2 hc)
  have hT : ∑ i, (aBar.mulVec g + f) i * (η ^ 2 * g i + 2 * η * w * e i) =
      (aBar.mulVec g + f) ⬝ᵥ (η ^ 2 • g + (2 * η * w) • e) := rfl
  rw [hT, hsq, hsq, hsq]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul, hsymm,
    dotProduct_comm (aBar.mulVec g) g]
  nlinarith [hnn g, hnn e, hnn f]

/-- **The interior Caccioppoli inequality with the energy term** for `∂ₜv = ∇·(ā∇v + F)` with a
constant symmetric `ā`, `Id ≤ ā ≤ Λ Id`. For every constant `c` and every cylinder
`Q_{2r}(x, t) = B_{2r}(x) × (t - 4r², t]` inside `U × (t₀, t₁)`:
`∫_{B_r(x)} (v(τ) - c)² ≤ C r⁻² ∫_{Q_{2r}} (v - c)² + C ∫_{Q_{2r}} |F|²` for every
`τ ∈ (t - r², t]`, and `∫_{Q_r} |∇v|² ≤` the same right side; `C = C(Λ)`.
Proof: the energy identity (`fluxEnergyIdentity`) for `v - c` (`subConstParH1`) with the cutoff
`θ(τ) χ(τ) ζ(y)`, where `θ` is the time cutoff of Lemma 8.1 at `t`, `χ = 1` up to `t` and `0`
before `t₁`, and `ζ` the cutoff of `B_r(x)` in `B_{3r/2}(x)`, from `t - 3r²` (where the cutoff
vanishes) to `τ`; then the lower bound of the flux term. -/
theorem interiorCaccioppoli_energy (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → volume U ≠ ⊤ → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ aBar : Mat d, aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (v : PDE.ParH1Function U (Ioo t₀ t₁)) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) v (fun z => aBar.mulVec (v.grad z) + F z) →
    ∀ (x : Vec d) (t r c : ℝ), 0 < r → ball x (2 * r) ⊆ U → t₀ ≤ t - 4 * r ^ 2 → t < t₁ →
      IntegrableOn (fun z => (v.toFun z - c) ^ 2) (parabolicCylinderAt x t (2 * r)) ∧
      IntegrableOn (fun z => euclideanSq (F z)) (parabolicCylinderAt x t (2 * r)) ∧
      IntegrableOn (fun z => euclideanSq (v.grad z)) (parabolicCylinderAt x t r) ∧
      (∀ τ ∈ Ioc (t - r ^ 2) t,
        IntegrableOn (fun y => (v.toFun (y, τ) - c) ^ 2) (ball x r) ∧
        ∫ y in ball x r, (v.toFun (y, τ) - c) ^ 2 ≤
          C / r ^ 2 * (∫ z in parabolicCylinderAt x t (2 * r), (v.toFun z - c) ^ 2) +
            C * ∫ z in parabolicCylinderAt x t (2 * r), euclideanSq (F z)) ∧
      ∫ z in parabolicCylinderAt x t r, euclideanSq (v.grad z) ≤
        C / r ^ 2 * (∫ z in parabolicCylinderAt x t (2 * r), (v.toFun z - c) ^ 2) +
          C * ∫ z in parabolicCylinderAt x t (2 * r), euclideanSq (F z) := by
  obtain ⟨M, hM0, hM⟩ := exists_rampDeriv_bound
  set L := max Λ 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set K := (2 * L + 1) * 4096 + M / 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨4 * K + 8, by positivity, ?_⟩
  intro U hU hUt t₀ t₁ ht aBar hsym hā v F hF hsol x t r c hr hBU ht0 ht1
  have hr2 : 0 < r ^ 2 := by positivity
  have hIt : volume (Ioo t₀ t₁) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hΩ : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.measurableSet.prod measurableSet_Ioo
  -- the function `w = v - c` and the flux
  obtain ⟨w, hwdef⟩ : ∃ w : PDE.ParH1Function U (Ioo t₀ t₁),
      w = subConstParH1 hU.measurableSet hUt hIt v c := ⟨_, rfl⟩
  have hwv : ∀ z, w.toFun z = v.toFun z - c := fun z => by rw [hwdef]; rfl
  have hwg : ∀ z, w.grad z = v.grad z := fun z => by rw [hwdef]; rfl
  obtain ⟨G, hGdef⟩ : ∃ G : Vec d × ℝ → Vec d, G = fun z => aBar.mulVec (v.grad z) + F z :=
    ⟨_, rfl⟩
  have hsolw : IsParabolicFluxSolution U (Ioo t₀ t₁) w G := by
    rw [hwdef, hGdef]; exact isParabolicFluxSolution_subConstParH1 hU.measurableSet hUt hIt hsol c
  have hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) := by
    intro i
    rw [hGdef]
    refine MemLp.add ?_ (hF i)
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (v.gradMemL2 j).const_mul (aBar i j)
  have hsqsum : ∀ g : Vec d, euclideanSq g = ∑ i, g i ^ 2 := fun g => by
    simp only [euclideanSq, dot, sq]
  have hw2 : IntegrableOn (fun z => (v.toFun z - c) ^ 2) (U ×ˢ Ioo t₀ t₁) := by
    have h := w.memL2.integrable_sq
    simp only [hwv] at h
    exact h
  have hF2 : IntegrableOn (fun z => euclideanSq (F z)) (U ×ˢ Ioo t₀ t₁) := by
    simp only [hsqsum]
    exact integrable_finsetSum _ fun i _ => (hF i).integrable_sq
  have hg2 : IntegrableOn (fun z => euclideanSq (v.grad z)) (U ×ˢ Ioo t₀ t₁) := by
    simp only [hsqsum]
    exact integrable_finsetSum _ fun i _ => (v.gradMemL2 i).integrable_sq
  -- the cylinders
  have hQ : ∀ ρ, MeasurableSet (parabolicCylinderAt x t ρ) :=
    measurableSet_parabolicCylinderAt x t
  have hQ2Ω : parabolicCylinderAt x t (2 * r) ⊆ U ×ˢ Ioo t₀ t₁ := by
    rintro ⟨y, σ⟩ ⟨hy, hσ1, hσ2⟩
    exact ⟨hBU hy, by nlinarith [hσ1], by linarith⟩
  have hball : ball x r ⊆ ball x (2 * r) := ball_subset_ball_of_norm (by
    have : euclideanNorm (x - x) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    linarith)
  have hw2Q := hw2.mono_set hQ2Ω
  have hF2Q := hF2.mono_set hQ2Ω
  set X := ∫ z in parabolicCylinderAt x t (2 * r), (v.toFun z - c) ^ 2 with hX
  set Y := ∫ z in parabolicCylinderAt x t (2 * r), euclideanSq (F z) with hY
  have hX0 : 0 ≤ X := setIntegral_nonneg (hQ _) fun z _ => sq_nonneg _
  have hY0 : 0 ≤ Y := setIntegral_nonneg (hQ _) fun z _ => euclideanSq_nonneg_coords _
  -- the spatial cutoff `ζ` of `B_r(x)` in `B_{3r/2}(x)`
  set ζc := PDE.quantitativeBallCutoff x hr.le (by linarith : r < 3 * r / 2) with hζc
  set ζ : Vec d → ℝ := ζc.toFun with hζdef
  have hζC : ContDiff ℝ 1 ζ := ζc.smooth.of_le (by exact_mod_cast le_top)
  have hζ01 : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1 := fun y => ⟨ζc.nonneg y, ζc.le_one y⟩
  have hζ1 : ∀ y ∈ ball x r, ζ y = 1 := fun y hy =>
    ζc.eq_one_on_inner y (by rwa [← ball_eq_euclideanBall x hr])
  have hζg : ∀ y, PDE.vecNormSq (PDE.spaceGradC1 ζ y) ≤ (64 / r) ^ 2 := by
    intro y
    have h1 : PDE.vecEuclideanNorm (PDE.spaceGradC1 ζ y) ≤ 64 / r :=
      (ζc.gradient_bound y).trans_eq
        (by rw [div_eq_div_iff (ne_of_gt (by linarith)) hr.ne']; ring)
    have h2 : PDE.vecEuclideanNorm (PDE.spaceGradC1 ζ y) ^ 2 =
        PDE.vecNormSq (PDE.spaceGradC1 ζ y) := Real.sq_sqrt (PDE.vecNormSq_nonneg _)
    rw [← h2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hζts : tsupport ζ ⊆ ball x (2 * r) := by
    intro y hy
    have h2 := ζc.tsupport_subset hy
    rw [ball_eq_euclideanBall x (by linarith : (0 : ℝ) < 2 * r)]
    exact PDE.euclideanBall_mono (by linarith) (by linarith) h2
  have hζK : IsCompact (tsupport ζ) := ζc.hasCompactSupport.isCompact
  have hζ0 : ∀ y, y ∉ ball x (2 * r) → ζ y = 0 ∧ PDE.spaceGradC1 ζ y = 0 := by
    intro y hy
    have hns : y ∉ tsupport ζ := fun h' => hy (hζts h')
    refine ⟨image_eq_zero_of_notMem_tsupport hns, ?_⟩
    funext i
    simp [PDE.spaceGradC1, fderiv_of_notMem_tsupport ℝ hns]
  have hballts : ball x r ⊆ tsupport ζ := fun y hy =>
    subset_tsupport ζ (by rw [Function.mem_support, hζ1 y hy]; norm_num)
  -- the time cutoff `θ` of Lemma 8.1 at `t`
  set θ : ℝ → ℝ := fun τ => timeCutoff r (τ - t) with hθdef
  set θ' : ℝ → ℝ := fun τ => rampDeriv ((τ - t + 3 * r ^ 2) / (2 * r ^ 2)) / (2 * r ^ 2)
    with hθ'def
  have hθd : ∀ τ, HasDerivAt θ (θ' τ) τ := fun τ =>
    (hasDerivAt_timeCutoff r (τ - t)).comp_sub_const τ t
  have hθC : ContDiff ℝ 1 θ := (timeCutoff_contDiff r).comp (contDiff_id.sub contDiff_const)
  have hθ01 : ∀ τ, 0 ≤ θ τ ∧ θ τ ≤ 1 := fun τ => ⟨timeCutoff_nonneg r _, timeCutoff_le_one r _⟩
  have hθ'b : ∀ τ, |θ' τ| ≤ M / (2 * r ^ 2) := fun τ => by
    simp only [hθ'def]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * r ^ 2)]
    exact div_le_div_of_nonneg_right (hM _) (by positivity)
  have hθ1 : ∀ τ, t - r ^ 2 ≤ τ → θ τ = 1 := fun τ hτ => timeCutoff_eq_one hr (by linarith)
  have hθ0 : ∀ τ, τ ≤ t - 3 * r ^ 2 → θ τ = 0 := fun τ hτ =>
    timeCutoff_eq_zero hr (by linarith)
  -- the cutoff `χ`: `1` up to `t`, `0` from `t + 3ρ₀²`, `ρ₀² = (t₁ - t)/4`
  set ρ₀ := Real.sqrt ((t₁ - t) / 4) with hρ₀def
  have hρ₀ : 0 < ρ₀ := Real.sqrt_pos.2 (by linarith)
  have hρ₀sq : ρ₀ ^ 2 = (t₁ - t) / 4 := Real.sq_sqrt (by linarith)
  have hρ₀2 : 0 < ρ₀ ^ 2 := pow_pos hρ₀ 2
  set χ : ℝ → ℝ := fun τ => timeCutoff ρ₀ (t - τ) with hχdef
  set χ' : ℝ → ℝ := fun τ =>
    -(rampDeriv ((t - τ + 3 * ρ₀ ^ 2) / (2 * ρ₀ ^ 2)) / (2 * ρ₀ ^ 2)) with hχ'def
  have hχd : ∀ τ, HasDerivAt χ (χ' τ) τ := fun τ =>
    (hasDerivAt_timeCutoff ρ₀ (t - τ)).comp_const_sub t τ
  have hχC : ContDiff ℝ 1 χ := (timeCutoff_contDiff ρ₀).comp (contDiff_const.sub contDiff_id)
  have hχ01 : ∀ τ, 0 ≤ χ τ ∧ χ τ ≤ 1 := fun τ =>
    ⟨timeCutoff_nonneg ρ₀ _, timeCutoff_le_one ρ₀ _⟩
  have hχ1 : ∀ τ, τ ≤ t → χ τ = 1 ∧ χ' τ = 0 := fun τ hτ => by
    refine ⟨timeCutoff_eq_one hρ₀ (by linarith), ?_⟩
    simp only [hχ'def]
    rw [rampDeriv_eq_zero_of_notMem, zero_div, neg_zero]
    intro hm
    have h1 : 1 < (t - τ + 3 * ρ₀ ^ 2) / (2 * ρ₀ ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith [hm.2]
  have hχ0 : ∀ τ, t + 3 * ρ₀ ^ 2 ≤ τ → χ τ = 0 := fun τ hτ =>
    timeCutoff_eq_zero hρ₀ (by linarith)
  -- the cutoff `ψ = θ χ ζ`
  have hTd : ∀ τ, HasDerivAt (fun τ => θ τ * χ τ) (θ' τ * χ τ + θ τ * χ' τ) τ := fun τ =>
    (hθd τ).mul (hχd τ)
  have hTC : ContDiff ℝ 1 (fun τ => θ τ * χ τ) := hθC.mul hχC
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Vec d × ℝ → ℝ, ψ = fun z => θ z.2 * χ z.2 * ζ z.1 := ⟨_, rfl⟩
  have hψv : ∀ z, ψ z = θ z.2 * χ z.2 * ζ z.1 := fun z => by rw [hψdef]
  have hψC : ContDiff ℝ 1 ψ := by rw [hψdef]; exact contDiff_prod hTC hζC
  have hψt : ∀ z, PDE.parTimeDeriv ψ z = (θ' z.2 * χ z.2 + θ z.2 * χ' z.2) * ζ z.1 :=
    fun z => by rw [hψdef, parTimeDeriv_prod hTC hζC z, (hTd z.2).deriv]
  have hψx : ∀ z, PDE.parSpaceGrad ψ z = (θ z.2 * χ z.2) • PDE.spaceGradC1 ζ z.1 :=
    fun z => by rw [hψdef]; exact parSpaceGrad_prod hTC hζC z
  have hvsq : ∀ (a : ℝ) (g : Vec d), PDE.vecNormSq (a • g) = a ^ 2 * PDE.vecNormSq g :=
    fun a g => by
      simp only [PDE.vecNormSq, PDE.vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hT01 : ∀ τ, 0 ≤ θ τ * χ τ ∧ θ τ * χ τ ≤ 1 := fun τ =>
    ⟨mul_nonneg (hθ01 τ).1 (hχ01 τ).1,
      (mul_le_of_le_one_left (hχ01 τ).1 (hθ01 τ).2).trans (hχ01 τ).2⟩
  have hψ01 : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z => by
    rw [hψv]
    exact ⟨mul_nonneg (hT01 _).1 (hζ01 _).1,
      (mul_le_of_le_one_left (hζ01 _).1 (hT01 _).2).trans (hζ01 _).2⟩
  have hψg : ∀ z, PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ (64 / r) ^ 2 := fun z => by
    rw [hψx, hvsq]
    exact (mul_le_of_le_one_left (PDE.vecNormSq_nonneg _)
      (pow_le_one₀ (hT01 _).1 (hT01 _).2)).trans (hζg _)
  have hψ1 : ∀ y ∈ ball x r, ∀ σ, t - r ^ 2 ≤ σ → σ ≤ t → ψ (y, σ) = 1 := by
    intro y hy σ hσ1 hσ2
    rw [hψv]
    dsimp only
    rw [hθ1 σ hσ1, (hχ1 σ hσ2).1, hζ1 y hy]
    ring
  have hψ2m : Measurable fun z => ψ z ^ 2 := (hψC.continuous.pow 2).measurable
  have hψ2b : ∀ z, ‖ψ z ^ 2‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hψ01 z).1 (hψ01 z).2
  -- `ψ` as a cutoff of `U × (t₀, t₁)`
  have htop : t + 3 * ρ₀ ^ 2 < t₁ := by rw [hρ₀sq]; linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : PDE.ParCutoff U (Ioo t₀ t₁), φ.toFun = ψ := by
    refine ⟨⟨ψ, hψC, tsupport ζ ×ˢ Icc (t - 3 * r ^ 2) (t + 3 * ρ₀ ^ 2),
      hζK.prod isCompact_Icc,
      prod_mono (hζts.trans hBU) fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩,
      rfl⟩
    rintro ⟨y, σ⟩ _ hn
    rw [hψv]
    dsimp only
    by_cases hy : y ∈ tsupport ζ
    · rcases lt_or_ge σ (t - 3 * r ^ 2) with h1 | h1
      · rw [hθ0 σ h1.le]; ring
      · rcases lt_or_ge (t + 3 * ρ₀ ^ 2) σ with h2 | h2
        · rw [hχ0 σ h2.le]; ring
        · exact absurd ⟨hy, h1, h2⟩ hn
    · rw [image_eq_zero_of_notMem_tsupport hy]; ring
  have hs₀I : t - 3 * r ^ 2 ∈ Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
  -- the energy inequality on `U × (t - 3r², τ]`
  have henergy : ∀ τ ∈ Ioc (t - r ^ 2) t,
      IntegrableOn (fun z => ψ z ^ 2 * euclideanSq (v.grad z))
        (U ×ˢ Ioc (t - 3 * r ^ 2) τ) ∧
      (1 / 2 : ℝ) * (∫ y in U, ψ (y, τ) ^ 2 * w.toFun (y, τ) ^ 2) +
        (1 / 4 : ℝ) * (∫ z in U ×ˢ Ioc (t - 3 * r ^ 2) τ, ψ z ^ 2 * euclideanSq (v.grad z)) ≤
      K / r ^ 2 * X + 2 * Y := by
    intro τ hτ
    have hτI : τ ∈ Ioo t₀ t₁ := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hsτ : t - 3 * r ^ 2 < τ := by linarith [hτ.1]
    obtain ⟨hBi, hAi, hid⟩ :=
      fluxEnergyIdentity hU ordConnected_Ioo w hG hsolw φ hs₀I hτI hsτ
    rw [hφ] at hBi hAi hid
    have hzero0 : ∫ y in U, ψ (y, t - 3 * r ^ 2) ^ 2 * w.toFun (y, t - 3 * r ^ 2) ^ 2 = 0 := by
      have h0 : ∀ y, ψ (y, t - 3 * r ^ 2) = 0 := fun y => by
        rw [hψv]; dsimp only; rw [hθ0 _ le_rfl]; ring
      simp [h0]
    rw [hzero0, mul_zero, sub_zero] at hid
    have hS : MeasurableSet (U ×ˢ Ioc (t - 3 * r ^ 2) τ) :=
      hU.measurableSet.prod measurableSet_Ioc
    have hSΩ : U ×ˢ Ioc (t - 3 * r ^ 2) τ ⊆ U ×ˢ Ioo t₀ t₁ :=
      prod_mono subset_rfl fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2, hτ.2]⟩
    have hgS : IntegrableOn (fun z => ψ z ^ 2 * euclideanSq (v.grad z))
        (U ×ˢ Ioc (t - 3 * r ^ 2) τ) :=
      Integrable.bdd_mul (hg2.mono_set hSΩ) hψ2m.aestronglyMeasurable
        (Eventually.of_forall hψ2b)
    refine ⟨hgS, ?_⟩
    -- the pointwise inequality
    have hpt : ∀ z ∈ U ×ˢ Ioc (t - 3 * r ^ 2) τ,
        w.toFun z ^ 2 * ψ z * PDE.parTimeDeriv ψ z -
          (∑ i, G z i * (ψ z ^ 2 * w.grad z i + 2 * ψ z * w.toFun z * PDE.parSpaceGrad ψ z i)) +
          ψ z ^ 2 * euclideanSq (v.grad z) / 4 ≤
        K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
          (fun z => (v.toFun z - c) ^ 2) z +
        2 * (parabolicCylinderAt x t (2 * r)).indicator (fun z => euclideanSq (F z)) z := by
      rintro ⟨y, σ⟩ ⟨_, hσ1, hσ2⟩
      have hσt : σ ≤ t := hσ2.trans hτ.2
      obtain ⟨hχσ, hχ'σ⟩ := hχ1 σ hσt
      rw [hwv, hwg]
      have hnn : 0 ≤ K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
            (fun z => (v.toFun z - c) ^ 2) (y, σ) +
          2 * (parabolicCylinderAt x t (2 * r)).indicator (fun z => euclideanSq (F z)) (y, σ) :=
        add_nonneg (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => sq_nonneg _) _))
          (mul_nonneg (by norm_num)
            (indicator_nonneg (fun _ _ => euclideanSq_nonneg_coords _) _))
      by_cases hy : y ∈ ball x (2 * r)
      · have hz2 : (y, σ) ∈ parabolicCylinderAt x t (2 * r) := ⟨hy, by nlinarith [hσ1], hσt⟩
        rw [indicator_of_mem hz2, indicator_of_mem hz2]
        have hlow := flux_cutoff_lower_local hsym (fun ξ => (hā ξ).1)
          (fun ξ => (hā ξ).2.trans (mul_le_mul_of_nonneg_right (le_max_left Λ 0)
            (euclideanSq_nonneg_coords ξ))) (v.grad (y, σ)) (PDE.parSpaceGrad ψ (y, σ))
          (F (y, σ)) (ψ (y, σ)) (v.toFun (y, σ) - c)
        have hAz : ∑ i, G (y, σ) i * (ψ (y, σ) ^ 2 * v.grad (y, σ) i +
              2 * ψ (y, σ) * (v.toFun (y, σ) - c) * PDE.parSpaceGrad ψ (y, σ) i) =
            ∑ i, (aBar.mulVec (v.grad (y, σ)) + F (y, σ)) i * (ψ (y, σ) ^ 2 * v.grad (y, σ) i +
              2 * ψ (y, σ) * (v.toFun (y, σ) - c) * PDE.parSpaceGrad ψ (y, σ) i) := by
          rw [hGdef]
        rw [hAz]
        have hBz : (v.toFun (y, σ) - c) ^ 2 * ψ (y, σ) * PDE.parTimeDeriv ψ (y, σ) =
            (v.toFun (y, σ) - c) ^ 2 * ((θ σ * ζ y ^ 2) * θ' σ) := by
          rw [hψv, hψt]
          dsimp only
          rw [hχσ, hχ'σ]
          ring
        rw [hBz]
        have hθζ : 0 ≤ θ σ * ζ y ^ 2 := mul_nonneg (hθ01 σ).1 (sq_nonneg _)
        have hθζ1 : θ σ * ζ y ^ 2 ≤ 1 :=
          (mul_le_of_le_one_left (sq_nonneg _) (hθ01 σ).2).trans
            (pow_le_one₀ (hζ01 y).1 (hζ01 y).2)
        have hcθ : θ σ * ζ y ^ 2 * θ' σ ≤ M / (2 * r ^ 2) :=
          calc θ σ * ζ y ^ 2 * θ' σ ≤ θ σ * ζ y ^ 2 * |θ' σ| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hθζ
            _ ≤ 1 * |θ' σ| := mul_le_mul_of_nonneg_right hθζ1 (abs_nonneg _)
            _ ≤ M / (2 * r ^ 2) := by rw [one_mul]; exact hθ'b σ
        have hB : (v.toFun (y, σ) - c) ^ 2 * ((θ σ * ζ y ^ 2) * θ' σ) ≤
            (v.toFun (y, σ) - c) ^ 2 * (M / (2 * r ^ 2)) :=
          mul_le_mul_of_nonneg_left hcθ (sq_nonneg _)
        have hg : euclideanSq (PDE.parSpaceGrad ψ (y, σ)) ≤ (64 / r) ^ 2 := hψg (y, σ)
        have hgr : (2 * L + 1) * (v.toFun (y, σ) - c) ^ 2 *
            euclideanSq (PDE.parSpaceGrad ψ (y, σ)) ≤
            (2 * L + 1) * (v.toFun (y, σ) - c) ^ 2 * (64 / r) ^ 2 :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg (by linarith) (sq_nonneg _))
        have hFF : ψ (y, σ) ^ 2 * euclideanSq (F (y, σ)) ≤ euclideanSq (F (y, σ)) :=
          mul_le_of_le_one_left (euclideanSq_nonneg_coords _)
            (pow_le_one₀ (hψ01 _).1 (hψ01 _).2)
        have hKr : K / r ^ 2 = (2 * L + 1) * (64 / r) ^ 2 + M / (2 * r ^ 2) := by
          rw [hK]; field_simp; ring
        rw [hKr]
        linarith
      · obtain ⟨h0, hg0⟩ := hζ0 y hy
        have hψ0 : ψ (y, σ) = 0 := by rw [hψv]; dsimp only; rw [h0]; ring
        have hgψ0 : PDE.parSpaceGrad ψ (y, σ) = 0 := by rw [hψx]; dsimp only; rw [hg0, smul_zero]
        have hB0 : (v.toFun (y, σ) - c) ^ 2 * ψ (y, σ) * PDE.parTimeDeriv ψ (y, σ) = 0 := by
          rw [hψ0]; ring
        have hA0 : ∑ i, G (y, σ) i * (ψ (y, σ) ^ 2 * v.grad (y, σ) i +
            2 * ψ (y, σ) * (v.toFun (y, σ) - c) * PDE.parSpaceGrad ψ (y, σ) i) = 0 := by
          rw [hψ0, hgψ0]
          simp
        rw [hB0, hA0, hψ0]
        have e : (0 : ℝ) - 0 + 0 ^ 2 * euclideanSq (v.grad (y, σ)) / 4 = 0 := by ring
        rw [e]
        exact hnn
    -- integrate over `U × (t - 3r², τ]`
    have i1 : IntegrableOn (fun z => w.toFun z ^ 2 * ψ z * PDE.parTimeDeriv ψ z -
        (∑ i, G z i * (ψ z ^ 2 * w.grad z i + 2 * ψ z * w.toFun z * PDE.parSpaceGrad ψ z i)))
        (U ×ˢ Ioc (t - 3 * r ^ 2) τ) := hBi.sub hAi
    have i1' : IntegrableOn (fun z => ψ z ^ 2 * euclideanSq (v.grad z) / 4)
        (U ×ˢ Ioc (t - 3 * r ^ 2) τ) := hgS.div_const 4
    have i11 : IntegrableOn (fun z => w.toFun z ^ 2 * ψ z * PDE.parTimeDeriv ψ z -
        (∑ i, G z i * (ψ z ^ 2 * w.grad z i + 2 * ψ z * w.toFun z * PDE.parSpaceGrad ψ z i)) +
        ψ z ^ 2 * euclideanSq (v.grad z) / 4) (U ×ˢ Ioc (t - 3 * r ^ 2) τ) := i1.add i1'
    have i2 : IntegrableOn (fun z => K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
        (fun z => (v.toFun z - c) ^ 2) z) (U ×ˢ Ioc (t - 3 * r ^ 2) τ) :=
      ((hw2.mono_set hSΩ).indicator (hQ _)).const_mul _
    have i3 : IntegrableOn (fun z => 2 * (parabolicCylinderAt x t (2 * r)).indicator
        (fun z => euclideanSq (F z)) z) (U ×ˢ Ioc (t - 3 * r ^ 2) τ) :=
      ((hF2.mono_set hSΩ).indicator (hQ _)).const_mul _
    have i23 : IntegrableOn (fun z => K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
        (fun z => (v.toFun z - c) ^ 2) z +
        2 * (parabolicCylinderAt x t (2 * r)).indicator (fun z => euclideanSq (F z)) z)
        (U ×ˢ Ioc (t - 3 * r ^ 2) τ) := i2.add i3
    have hmono := setIntegral_mono_on i11 i23 hS hpt
    rw [integral_add i1 i1', integral_sub hBi hAi, integral_div, integral_add i2 i3,
      integral_const_mul, integral_const_mul, setIntegral_indicator (hQ _),
      setIntegral_indicator (hQ _)] at hmono
    have hXS : ∫ z in U ×ˢ Ioc (t - 3 * r ^ 2) τ ∩ parabolicCylinderAt x t (2 * r),
        (v.toFun z - c) ^ 2 ≤ X :=
      setIntegral_mono_set hw2Q (Eventually.of_forall fun _ => sq_nonneg _)
        inter_subset_right.eventuallyLE
    have hYS : ∫ z in U ×ˢ Ioc (t - 3 * r ^ 2) τ ∩ parabolicCylinderAt x t (2 * r),
        euclideanSq (F z) ≤ Y :=
      setIntegral_mono_set hF2Q (Eventually.of_forall fun _ => euclideanSq_nonneg_coords _)
        inter_subset_right.eventuallyLE
    have hK' : 0 ≤ K / r ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hXS hK']
  -- the conclusions
  have hQ1 : parabolicCylinderAt x t r ⊆ U ×ˢ Ioc (t - 3 * r ^ 2) t := by
    rintro ⟨y, σ⟩ ⟨hy, hσ1, hσ2⟩
    exact ⟨hBU (hball hy), by linarith, hσ2⟩
  have htt : t ∈ Ioc (t - r ^ 2) t := ⟨by linarith, le_rfl⟩
  refine ⟨hw2Q, hF2Q, hg2.mono_set (hQ1.trans (prod_mono subset_rfl fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)), fun τ hτ => ?_, ?_⟩
  · -- the energy term at `τ`
    have hτI : τ ∈ Ioo t₀ t₁ := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨hgS, hE⟩ := henergy τ hτ
    have hsl := w.sliceL2loc τ hτI (tsupport ζ) hζK (hζts.trans hBU)
    have hslK : IntegrableOn (fun y => w.toFun (y, τ) ^ 2) (tsupport ζ) := hsl.integrable_sq
    have hsl2 : IntegrableOn (fun y => (v.toFun (y, τ) - c) ^ 2) (ball x r) := by
      have h := hslK.mono_set hballts
      simp only [hwv] at h
      exact h
    have hψ2y : Measurable fun y : Vec d => ψ (y, τ) ^ 2 :=
      hψ2m.comp (measurable_id.prodMk measurable_const)
    have hsU : IntegrableOn (fun y => ψ (y, τ) ^ 2 * w.toFun (y, τ) ^ 2) U := by
      have hK1 : IntegrableOn (fun y => ψ (y, τ) ^ 2 * w.toFun (y, τ) ^ 2) (tsupport ζ) :=
        Integrable.bdd_mul hslK hψ2y.aestronglyMeasurable (Eventually.of_forall fun y => hψ2b _)
      refine hK1.of_forall_sdiff_eq_zero hU.measurableSet fun y hy => ?_
      have h0 : ψ (y, τ) = 0 := by
        rw [hψv]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hy.2]; ring
      rw [h0]; ring
    refine ⟨hsl2, ?_⟩
    have hgnn : 0 ≤ ∫ z in U ×ˢ Ioc (t - 3 * r ^ 2) τ, ψ z ^ 2 * euclideanSq (v.grad z) :=
      setIntegral_nonneg (hU.measurableSet.prod measurableSet_Ioc) fun z _ =>
        mul_nonneg (sq_nonneg _) (euclideanSq_nonneg_coords _)
    have hle : ∫ y in ball x r, (v.toFun (y, τ) - c) ^ 2 ≤
        ∫ y in U, ψ (y, τ) ^ 2 * w.toFun (y, τ) ^ 2 := by
      calc ∫ y in ball x r, (v.toFun (y, τ) - c) ^ 2
          = ∫ y in ball x r, ψ (y, τ) ^ 2 * w.toFun (y, τ) ^ 2 := by
            refine setIntegral_congr_fun (measurableSet_ball' x r) fun y hy => ?_
            rw [hψ1 y hy τ hτ.1.le hτ.2, hwv]; ring
        _ ≤ _ := setIntegral_mono_set hsU (Eventually.of_forall fun y =>
            mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hball.trans hBU).eventuallyLE
    have h4 : (4 * K + 8) / r ^ 2 * X = 2 * (K / r ^ 2 * X) + (2 * K + 8) / r ^ 2 * X := by
      ring
    have h5 : 0 ≤ (2 * K + 8) / r ^ 2 * X := mul_nonneg (by positivity) hX0
    rw [h4]
    nlinarith [mul_nonneg hK0.le hY0]
  · -- the gradient term
    obtain ⟨hgS, hE⟩ := henergy t htt
    have hP0 : 0 ≤ ∫ y in U, ψ (y, t) ^ 2 * w.toFun (y, t) ^ 2 :=
      setIntegral_nonneg hU.measurableSet fun y _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hle : ∫ z in parabolicCylinderAt x t r, euclideanSq (v.grad z) ≤
        ∫ z in U ×ˢ Ioc (t - 3 * r ^ 2) t, ψ z ^ 2 * euclideanSq (v.grad z) := by
      calc ∫ z in parabolicCylinderAt x t r, euclideanSq (v.grad z)
          = ∫ z in parabolicCylinderAt x t r, ψ z ^ 2 * euclideanSq (v.grad z) := by
            refine setIntegral_congr_fun (hQ _) fun z hz => ?_
            obtain ⟨hy, hσ1, hσ2⟩ := hz
            rw [hψ1 z.1 hy z.2 hσ1.le hσ2]; ring
        _ ≤ _ := setIntegral_mono_set hgS (Eventually.of_forall fun z =>
            mul_nonneg (sq_nonneg _) (euclideanSq_nonneg_coords _)) hQ1.eventuallyLE
    have h4 : (4 * K + 8) / r ^ 2 * X = 4 * (K / r ^ 2 * X) + 8 / r ^ 2 * X := by ring
    have h5 : 0 ≤ 8 / r ^ 2 * X := mul_nonneg (by positivity) hX0
    rw [h4]
    nlinarith [mul_nonneg hK0.le hY0]

end QSH
