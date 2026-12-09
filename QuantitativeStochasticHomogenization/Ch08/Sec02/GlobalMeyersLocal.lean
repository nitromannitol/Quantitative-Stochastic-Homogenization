import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyers
import QuantitativeStochasticHomogenization.AppC.LipschitzKappa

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

end QSH
