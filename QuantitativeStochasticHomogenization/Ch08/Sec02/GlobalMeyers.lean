import QuantitativeStochasticHomogenization.Ch08.Sec02.ParabolicGehring
import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersCaccioppoli
import QuantitativeStochasticHomogenization.Ch08.Sec02.ParabolicSobolevPoincare

/-!
# Section 8.2: the global parabolic Meyers estimate (8.17), assembly

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the global Meyers estimate (8.17) for the constant symmetric matrix `ā`.

Filled gap: the book cites [7, Proposition B.2] (AKM 19158-19163) and gives no proof. No printed
step is replaced. The proof here is the standard one: the Caccioppoli inequality with the energy
term `sup_t ⨍ |v(t) - c|²` and the slice Sobolev–Poincaré inequality give, through the
interpolation of Giaquinta and Struwe, a reverse Hölder inequality for the zero extension of `∇v`
on every parabolic cylinder, with a small multiple `θ` of `‖∇v‖_{L̲²}` on a larger cylinder;
Gehring's lemma on parabolic cylinders, in the form that absorbs such a term, gives the higher
integrability.

This file contains:

* `parabolicLevelSet_estimate_of_absorb` and `parabolicGehring_of_absorb`: Gehring's lemma on
  centered parabolic cylinders (`ParabolicGehring.lean`) when the reverse Hölder inequality carries
  the term `θ₀ ‖g‖_{L̲²(C_{Lr})}`, for a `θ₀ > 0` depending only on `L` and `d`. At the stopping
  radius of the level set estimate the average of `g²` over the enlarged cylinder is at most
  `2^{N(d+2)} λ²`, so this term is at most `λ / 2` and is absorbed; the integration of the level
  set estimate (`lintegral_rpow_le_of_levelSet`) is the one of `parabolicGehring`.
* `globalMeyersEnergy_of_cutoffEnergy`: the energy term of the Caccioppoli inequality on the
  cylinders `Q_r(x, t)` meeting the lateral boundary or the initial time, derived from the cutoff
  energy inequality `parabolicDirichletZeroCutoffEnergy_statement` (taken as a hypothesis): for
  almost every `s ∈ (t - r², t)`,
  `∫_{U ∩ B_r} v(s)² ≤ C r⁻² ∫_{Ω ∩ Q_{2r}} v² + C ∫_{Ω ∩ Q_{2r}} |F|²`.
  The cutoff falls from `1` to `0` on `[s, s + h]`, and `ae_le_of_weighted_integral_le` passes to
  the limit `h → 0` at the Lebesgue points of `s ↦ ∫ θ² ζ² v(s)²`.
-/

open MeasureTheory Filter Topology Set
open PDE.Parabolic.WeakSlice
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Gehring's lemma with an absorbed term -/

/-- If `∫_V |g|² ≤ a² |V|`, then `‖g‖_{L̲²(V)} ≤ a`, in the form `(|V|⁻¹ ∫_V |g|²)^{1/2} ≤ a`. -/
theorem meanPow_two_le_of_lintegral_le {V : ℝ≥0∞} (hV0 : V ≠ 0) (hVt : V ≠ ⊤) {I : ℝ≥0∞}
    {a : ℝ} (ha : 0 ≤ a) (h : I ≤ ENNReal.ofReal (a ^ 2) * V) :
    (V⁻¹ * I) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal a := by
  by_contra hcon
  rw [not_le, ofReal_lt_meanPow_iff two_pos ha hV0 hVt, Real.rpow_two] at hcon
  exact absurd (hcon.trans_le h) (lt_irrefl _)

/-- **The level set estimate with an absorbed term.** For `L ≥ 1` there is `θ₀ > 0`, depending
only on `L` and `d`, such that for `1 ≤ q < 2`, `K ≥ 1`, measurable `f, g` with `g ∈ L²` and the
reverse Hölder inequality
`‖g‖_{L̲²(C_r(z))} ≤ θ₀ ‖g‖_{L̲²(C_{Lr}(z))} + K (‖g‖_{L̲^q(C_{Lr}(z))} + ‖f‖_{L̲²(C_{Lr}(z))})`
on every centered parabolic cylinder, the level set estimate of `parabolicLevelSet_estimate`
holds with `2K` in place of `K`. The proof is that of `parabolicLevelSet_estimate`; at the stopping
radius `r` the average of `g²` over `C_{5Lr}(z)` is at most `2^{N(d+2)} λ²` relative to `|C_{Lr}|`,
so the absorbed term is at most `λ / 2` for `θ₀ = 1 / (2 · 2^{N(d+2)})`. -/
theorem parabolicLevelSet_estimate_of_absorb {L : ℝ} (hL : 1 ≤ L) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ {q K : ℝ}, 1 ≤ q → q < 2 → 1 ≤ K →
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ f g : Vec d × ℝ → ℝ, Measurable f → Measurable g → MemLp g 2 volume →
      (∀ (z : Vec d × ℝ) (r : ℝ), 0 < r →
        spaceTimeMeanLpNorm (centeredCylinder z r) 2 g ≤
          ENNReal.ofReal θ₀ * spaceTimeMeanLpNorm (centeredCylinder z (L * r)) 2 g +
          ENNReal.ofReal K *
            (spaceTimeMeanLpNorm (centeredCylinder z (L * r)) (ENNReal.ofReal q) g +
              spaceTimeMeanLpNorm (centeredCylinder z (L * r)) 2 f)) →
      ∀ l : ℝ, 0 < l →
        ∫⁻ x in {x | l < |g x|}, ‖g x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (c₁ * l ^ (2 - q)) *
              (∫⁻ x in {x | l < 8 * (2 * K) * |g x|}, ‖g x‖ₑ ^ q) +
            ENNReal.ofReal c₁ * ∫⁻ x in {x | l < 8 * (2 * K) * |f x|}, ‖f x‖ₑ ^ (2 : ℝ) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (5 * L) (by norm_num : (1 : ℝ) < 2)
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N * (d + 2)) := one_le_pow₀ (by norm_num)
  refine ⟨1 / (2 * (2 : ℝ) ^ (N * (d + 2))), by positivity, fun {q K} hq1 hq2 hK => ?_⟩
  set c₁ : ℝ := (2 : ℝ) ^ (N * (d + 2)) * 2 * (4 * K) ^ 2 with hc₁
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  refine ⟨c₁, by positivity, fun f g hfm hgm hg hRH l hl => ?_⟩
  have hint2 : Integrable (fun x => g x ^ 2) := hg.integrable_sq
  set I₂ := ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) with hI₂
  have hI₂t : I₂ ≠ ⊤ := by
    have h := hint2.lintegral_lt_top
    rw [hI₂]
    refine ne_top_of_le_ne_top h.ne (lintegral_mono fun x => ?_)
    rw [enorm_rpow_two_eq, abs_of_nonneg (sq_nonneg _)]
  -- the radius bound: `λ² |C_{2^k}| ≥ I₂` for `k ≥ k₀`
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (I₂.toReal / (l ^ 2 * (cylinderUnitVolume d).toReal))
    (by norm_num : (1 : ℝ) < 2)
  have hcU : 0 < (cylinderUnitVolume d).toReal :=
    ENNReal.toReal_pos cylinderUnitVolume_ne_zero cylinderUnitVolume_ne_top
  have hbig : ∀ k : ℤ, (k₀ : ℤ) ≤ k →
      I₂ ≤ ENNReal.ofReal (l ^ 2) * volume (centeredCylinder (0 : Vec d × ℝ) ((2 : ℝ) ^ k)) := by
    intro k hk
    rw [volume_centeredCylinder _ (zpow_pos (by norm_num) k),
      ← ENNReal.ofReal_toReal cylinderUnitVolume_ne_top, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hI₂t]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ k := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hk
    have h2 : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ (d + 2) :=
      le_self_pow₀ (one_le_zpow₀ (by norm_num) (le_trans (Nat.cast_nonneg _) hk)) (by omega)
    have h3 := (div_lt_iff₀ (by positivity)).mp (hk₀.trans_le (h1.trans h2))
    nlinarith
  -- the stopping radius at a good point
  have hstop : ∀ z : Vec d × ℝ, l < |g z| →
      (∀ m : ℝ, m < |g z ^ 2| → ∀ᶠ ρ in 𝓝[>] 0, m < ⨍ y in centeredCylinder z ρ, |g y ^ 2|) →
      ∃ r : ℝ, 0 < r ∧ L * r ≤ L * (2 : ℝ) ^ k₀ ∧
        ∫⁻ x in centeredCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (c₁ * l ^ (2 - q)) *
              (∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * (2 * K) * |g x|}, ‖g x‖ₑ ^ q) +
            ENNReal.ofReal c₁ *
              ∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * (2 * K) * |f x|}, ‖f x‖ₑ ^ (2 : ℝ) := by
    intro z hz hLeb
    set P : ℤ → Prop := fun k => ENNReal.ofReal (l ^ 2) *
      volume (centeredCylinder z ((2 : ℝ) ^ k)) < ∫⁻ x in centeredCylinder z ((2 : ℝ) ^ k),
        ‖g x‖ₑ ^ (2 : ℝ) with hP
    have hvol_z : ∀ k : ℤ, volume (centeredCylinder z ((2 : ℝ) ^ k)) =
        volume (centeredCylinder (0 : Vec d × ℝ) ((2 : ℝ) ^ k)) := by
      intro k
      rw [volume_centeredCylinder _ (zpow_pos (by norm_num) k),
        volume_centeredCylinder _ (zpow_pos (by norm_num) k)]
    have hPbdd : ∀ k, P k → k < k₀ := by
      intro k hk
      by_contra hcon
      have h1 := hbig k (not_lt.mp hcon)
      rw [← hvol_z] at h1
      exact absurd (hk.trans_le (setLIntegral_le_lintegral _ _)) (not_lt.mpr h1)
    -- small radii
    have hl2 : l ^ 2 < |g z ^ 2| := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (g z)]
      exact pow_lt_pow_left₀ hz hl.le (by norm_num)
    have hev := (hLeb (l ^ 2) hl2).and self_mem_nhdsWithin
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhdsWithin_zero_of_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).eventually hev).exists
    have hPn : P (-(n : ℤ)) := by
      have hρ : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2) ^ n := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      change _ < _
      rw [hρ]
      have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
      have h := ofReal_mul_volume_lt_of_lt_setAverage (volume_centeredCylinder_ne_top z hpos)
        (hint2.abs.integrableOn) (fun x => abs_nonneg _) (sq_nonneg l) hn.1
      simpa only [enorm_rpow_two_eq] using h
    have hne : {k | P k}.Nonempty := ⟨_, hPn⟩
    have hbdd : BddAbove {k | P k} := ⟨k₀, fun k hk => (hPbdd k hk).le⟩
    set k := sSup {k | P k} with hkdef
    have hk : P k := Int.csSup_mem hne hbdd
    have hkN : ¬ P (k + N) := by
      intro h
      have := le_csSup hbdd h
      have hN0 : (0 : ℤ) < N := by
        have : (1 : ℝ) < 2 ^ N := by linarith
        exact_mod_cast (Nat.pos_of_ne_zero (by rintro rfl; simp at this))
      omega
    set r : ℝ := (2 : ℝ) ^ k with hr
    have hr0 : 0 < r := zpow_pos (by norm_num) k
    have hLr0 : 0 < L * r := mul_pos hL0 hr0
    refine ⟨r, hr0, ?_, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ hL0.le
      rw [hr, ← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (hPbdd k hk).le
    -- the bound on the enlarged cylinder
    have h2N : (2 : ℝ) ^ (k + N) = 2 ^ N * r := by
      rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]
    have hA : ∫⁻ x in centeredCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2))) *
          volume (centeredCylinder z (L * r)) := by
      have hsub : centeredCylinder z (5 * (L * r)) ⊆ centeredCylinder z ((2 : ℝ) ^ (k + N)) := by
        refine centeredCylinder_mono z (by positivity) ?_
        rw [h2N, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hN.le hr0.le
      have h1 := not_lt.mp hkN
      have hvol : volume (centeredCylinder z ((2 : ℝ) ^ (k + N))) =
          ENNReal.ofReal ((2 : ℝ) ^ (N * (d + 2))) * volume (centeredCylinder z r) := by
        rw [h2N, volume_centeredCylinder z (by positivity), volume_centeredCylinder z hr0,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_pow, ← pow_mul]
      calc ∫⁻ x in centeredCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x in centeredCylinder z ((2 : ℝ) ^ (k + N)), ‖g x‖ₑ ^ (2 : ℝ) :=
            lintegral_mono_set hsub
        _ ≤ ENNReal.ofReal (l ^ 2) * volume (centeredCylinder z ((2 : ℝ) ^ (k + N))) := h1
        _ = ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2))) * volume (centeredCylinder z r) := by
            rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2))) *
              volume (centeredCylinder z (L * r)) := by
            gcongr
            exact centeredCylinder_mono z hr0.le (le_mul_of_one_le_left hr0.le hL)
    -- the reverse Hölder inequality at the stopping radius
    have hW0 := volume_centeredCylinder_ne_zero z hLr0
    have hWt := volume_centeredCylinder_ne_top z hLr0
    have hlam : ENNReal.ofReal l < spaceTimeMeanLpNorm (centeredCylinder z r) 2 g := by
      rw [← ENNReal.ofReal_ofNat 2, spaceTimeMeanLpNorm_eq two_pos hgm,
        ofReal_lt_meanPow_iff two_pos hl.le (volume_centeredCylinder_ne_zero z hr0)
          (volume_centeredCylinder_ne_top z hr0), Real.rpow_two]
      exact hk
    have hRH' := hRH z r hr0
    rw [← ENNReal.ofReal_ofNat 2, spaceTimeMeanLpNorm_eq two_pos hgm,
      spaceTimeMeanLpNorm_eq two_pos hgm, spaceTimeMeanLpNorm_eq two_pos hfm,
      spaceTimeMeanLpNorm_eq (by linarith : (0 : ℝ) < q) hgm] at hRH'
    rw [← ENNReal.ofReal_ofNat 2, spaceTimeMeanLpNorm_eq two_pos hgm] at hlam
    set c : ℝ := l / (4 * K) with hcdef
    have hc0 : 0 < c := by positivity
    -- the absorbed term is at most `l / 2`, by the stopping condition at the radius `2^(k+N)`
    have hθ : ENNReal.ofReal (1 / (2 * (2 : ℝ) ^ (N * (d + 2)))) *
        ((volume (centeredCylinder z (L * r)))⁻¹ *
          ∫⁻ x in centeredCylinder z (L * r), ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal (l / 2) := by
      have hsub : ∫⁻ x in centeredCylinder z (L * r), ‖g x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal ((l * (2 : ℝ) ^ (N * (d + 2))) ^ 2) *
            volume (centeredCylinder z (L * r)) := by
        refine (lintegral_mono_set (centeredCylinder_mono z hLr0.le (by linarith))).trans
          (hA.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
        have hsq : (l * (2 : ℝ) ^ (N * (d + 2))) ^ 2 =
            l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 : ℝ) ^ (N * (d + 2)) := by ring
        rw [hsq]
        exact le_mul_of_one_le_right (by positivity) hP1
      have hm := meanPow_two_le_of_lintegral_le hW0 hWt (by positivity) hsub
      calc _ ≤ ENNReal.ofReal (1 / (2 * (2 : ℝ) ^ (N * (d + 2)))) *
            ENNReal.ofReal (l * (2 : ℝ) ^ (N * (d + 2))) := mul_le_mul_right hm _
        _ = ENNReal.ofReal (l / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hP0 : (2 : ℝ) ^ (N * (d + 2)) ≠ 0 := by positivity
          field_simp
    have hcases : ENNReal.ofReal c < ((volume (centeredCylinder z (L * r)))⁻¹ *
          ∫⁻ x in centeredCylinder z (L * r), ‖g x‖ₑ ^ q) ^ (1 / q) ∨
        ENNReal.ofReal c < ((volume (centeredCylinder z (L * r)))⁻¹ *
          ∫⁻ x in centeredCylinder z (L * r), ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      have h1 := hlam.trans_le hRH'
      have h2 : ENNReal.ofReal (l / 2) + ENNReal.ofReal K * (ENNReal.ofReal c + ENNReal.ofReal c) =
          ENNReal.ofReal l := by
        rw [← ENNReal.ofReal_add hc0.le hc0.le, ← ENNReal.ofReal_mul hK0.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity), hcdef]
        congr 1
        field_simp
        ring
      exact absurd (h1.trans_le ((add_le_add hθ (mul_le_mul_right
        (add_le_add hcon.1 hcon.2) _)).trans h2.le)) (lt_irrefl _)
    have hset : ∀ h : Vec d × ℝ → ℝ, {x | c < 4 * |h x|} = {x | l < 8 * (2 * K) * |h x|} := by
      intro h
      ext x
      simp only [mem_ofPred_eq, hcdef, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * K)]
      constructor <;> intro hx <;> linarith
    have hV : volume (centeredCylinder z (L * r)) ≤
        ENNReal.ofReal (2 * c ^ (-q)) *
            (∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * (2 * K) * |g x|}, ‖g x‖ₑ ^ q) +
          ENNReal.ofReal (2 * c ^ (-(2 : ℝ))) *
            ∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * (2 * K) * |f x|}, ‖f x‖ₑ ^ (2 : ℝ) := by
      rcases hcases with h | h
      · have := volume_le_of_lt_meanPow hq1 hc0 hW0 hWt hgm h
        rw [hset] at this
        exact le_add_right this
      · have := volume_le_of_lt_meanPow (by norm_num : (1 : ℝ) ≤ 2) hc0 hW0 hWt hfm h
        rw [hset] at this
        exact le_add_left this
    -- the coefficients
    have hcoef_g : l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 * c ^ (-q)) ≤ c₁ * l ^ (2 - q) := by
      have h1 : c ^ (-q) = (4 * K) ^ q * l ^ (-q) := by
        rw [hcdef, Real.div_rpow hl.le (by positivity), Real.rpow_neg hl.le,
          Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
      have h2 : l ^ 2 * l ^ (-q) = l ^ (2 - q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hl]; norm_num [sub_eq_add_neg]
      have h3 : (4 * K) ^ q ≤ (4 * K) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hq2.le
      rw [Real.rpow_two] at h3
      have hlq : 0 ≤ l ^ (2 - q) := Real.rpow_nonneg hl.le _
      calc l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 * c ^ (-q))
          = (2 : ℝ) ^ (N * (d + 2)) * 2 * (4 * K) ^ q * (l ^ 2 * l ^ (-q)) := by rw [h1]; ring
        _ = (2 : ℝ) ^ (N * (d + 2)) * 2 * (4 * K) ^ q * l ^ (2 - q) := by rw [h2]
        _ ≤ (2 : ℝ) ^ (N * (d + 2)) * 2 * (4 * K) ^ 2 * l ^ (2 - q) := by gcongr
        _ = c₁ * l ^ (2 - q) := by rw [hc₁]
    have hcoef_f : l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 * c ^ (-(2 : ℝ))) = c₁ := by
      rw [hc₁, hcdef, Real.rpow_neg (by positivity), Real.rpow_two]
      field_simp
    calc ∫⁻ x in centeredCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2))) *
            volume (centeredCylinder z (L * r)) := hA
      _ ≤ ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2))) *
            (ENNReal.ofReal (2 * c ^ (-q)) *
                (∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * (2 * K) * |g x|}, ‖g x‖ₑ ^ q) +
              ENNReal.ofReal (2 * c ^ (-(2 : ℝ))) *
                ∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * (2 * K) * |f x|},
                  ‖f x‖ₑ ^ (2 : ℝ)) := mul_le_mul_right hV _
      _ = ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 * c ^ (-q))) *
                (∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * (2 * K) * |g x|}, ‖g x‖ₑ ^ q) +
              ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 * c ^ (-(2 : ℝ)))) *
                ∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * (2 * K) * |f x|},
                  ‖f x‖ₑ ^ (2 : ℝ) := by
          have hA0 : 0 ≤ l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) := by positivity
          rw [ENNReal.ofReal_mul hA0, ENNReal.ofReal_mul hA0]
          ring
      _ ≤ _ := by
          rw [hcoef_f]
          gcongr
  -- the good points and the Vitali covering
  have hLebAll := ae_eventually_lt_cylinderAverage_abs hint2
  set T : Set (Vec d × ℝ) := {z | l < |g z| ∧
    ∀ m : ℝ, m < |g z ^ 2| → ∀ᶠ ρ in 𝓝[>] 0, m < ⨍ y in centeredCylinder z ρ, |g y ^ 2|} with hT
  choose! rr hrr0 hrrR hrrA using fun z (hz : z ∈ T) => hstop z hz.1 hz.2
  obtain ⟨u, huT, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun z => centeredCylinder z (L * rr z)) T (fun z => L * rr z) 2 (by norm_num)
    (fun z hz => (mul_pos hL0 (hrr0 z hz)).le) (L * (2 : ℝ) ^ k₀) (fun z hz => hrrR z hz)
    (fun z hz => ⟨z, mem_centeredCylinder_self z (mul_pos hL0 (hrr0 z hz))⟩)
  have hucount : u.Countable :=
    hudisj.countable_of_isOpen (fun z _ => isOpen_centeredCylinder z _)
      (fun z hz => ⟨z, mem_centeredCylinder_self z (mul_pos hL0 (hrr0 z (huT hz)))⟩)
  have hcover : T ⊆ ⋃ b ∈ u, centeredCylinder b (5 * (L * rr b)) := by
    intro a ha
    obtain ⟨b, hbu, hinter, hab⟩ := hucov a ha
    exact mem_biUnion hbu (centeredCylinder_subset_of_inter hab hinter
      (mem_centeredCylinder_self a (mul_pos hL0 (hrr0 a ha))))
  have hae : {x | l < |g x|} ≤ᵐ[volume] ⋃ b ∈ u, centeredCylinder b (5 * (L * rr b)) := by
    filter_upwards [hLebAll] with x hx hxS
    exact hcover ⟨hxS, hx⟩
  have := hucount.to_subtype
  set Sg : Set (Vec d × ℝ) := {x | l < 8 * (2 * K) * |g x|}
  set Sf : Set (Vec d × ℝ) := {x | l < 8 * (2 * K) * |f x|}
  have hSg : MeasurableSet Sg := measurableSet_lt measurable_const (measurable_const.mul hgm.abs)
  have hSf : MeasurableSet Sf := measurableSet_lt measurable_const (measurable_const.mul hfm.abs)
  have hdisj : ∀ S : Set (Vec d × ℝ), u.PairwiseDisjoint fun b => centeredCylinder b (L * rr b) ∩ S :=
    fun S => hudisj.mono fun b => inter_subset_left
  have hsum : ∀ (S : Set (Vec d × ℝ)), MeasurableSet S → ∀ (w : Vec d × ℝ → ℝ≥0∞),
      ∑' b : u, ∫⁻ x in centeredCylinder b (L * rr b) ∩ S, w x ≤ ∫⁻ x in S, w x := by
    intro S hS w
    rw [← lintegral_biUnion hucount (fun b _ => (measurableSet_centeredCylinder b _).inter hS)
      (hdisj S)]
    exact lintegral_mono_set (iUnion₂_subset fun b _ => inter_subset_right)
  calc ∫⁻ x in {x | l < |g x|}, ‖g x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in ⋃ b ∈ u, centeredCylinder b (5 * (L * rr b)), ‖g x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set' hae
    _ ≤ ∑' b : u, ∫⁻ x in centeredCylinder b (5 * (L * rr b)), ‖g x‖ₑ ^ (2 : ℝ) := by
        rw [biUnion_eq_iUnion]
        exact lintegral_iUnion_le _ _
    _ ≤ ∑' b : u, (ENNReal.ofReal (c₁ * l ^ (2 - q)) *
            (∫⁻ x in centeredCylinder b (L * rr b) ∩ Sg, ‖g x‖ₑ ^ q) +
          ENNReal.ofReal c₁ * ∫⁻ x in centeredCylinder b (L * rr b) ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ)) :=
        ENNReal.tsum_le_tsum fun b => hrrA b (huT b.2)
    _ = ENNReal.ofReal (c₁ * l ^ (2 - q)) *
            (∑' b : u, ∫⁻ x in centeredCylinder b (L * rr b) ∩ Sg, ‖g x‖ₑ ^ q) +
          ENNReal.ofReal c₁ *
            ∑' b : u, ∫⁻ x in centeredCylinder b (L * rr b) ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        gcongr
        · exact hsum Sg hSg _
        · exact hsum Sf hSf _

/-! ## Integration of the level set estimate -/


/-- **The integration of the level set estimate** (the second half of the proof of
`parabolicGehring`). For `1 ≤ q < 2`, `K ≥ 1` and `c₁ > 0` there are `δ ∈ (0, 1]` and `C > 0`
such that, for measurable `f, g` with `g ∈ L²` satisfying the level set estimate
`∫_{|g| > λ} |g|² ≤ c₁ λ^{2-q} ∫_{8K|g| > λ} |g|^q + c₁ ∫_{8K|f| > λ} |f|²` for every `λ > 0`,
`∫ |g|^{2+ε} ≤ C ∫ |f|^{2+ε}` for every `ε ∈ (0, δ]`: the layer cake formula with the truncation
`|g| ∧ m`, the absorption, and monotone convergence in `m`. -/
theorem lintegral_rpow_le_of_levelSet {q K c₁ : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ f g : Vec d × ℝ → ℝ, Measurable f → Measurable g →
      MemLp g 2 volume →
      (∀ l : ℝ, 0 < l →
        ∫⁻ x in {x | l < |g x|}, ‖g x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (c₁ * l ^ (2 - q)) * (∫⁻ x in {x | l < 8 * K * |g x|}, ‖g x‖ₑ ^ q) +
            ENNReal.ofReal c₁ * ∫⁻ x in {x | l < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) →
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        ∫⁻ x, ‖g x‖ₑ ^ (2 + ε) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ (2 + ε) := by
  have h8K : 1 ≤ 8 * K := by linarith
  set δ : ℝ := min 1 ((2 - q) / (2 * c₁ * (8 * K) ^ (2 : ℝ))) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (div_pos (by linarith) (by positivity))
  refine ⟨δ, 2 * (c₁ * (8 * K)), hδ0, min_le_left _ _, by positivity,
    fun f g hfm hgm hg hLS ε hε hεδ => ?_⟩
  have hε1 : ε ≤ 1 := hεδ.trans (min_le_left _ _)
  have hp : 0 < 2 + ε - q := by linarith
  set b := ENNReal.ofReal (c₁ * (8 * K) ^ ε) * ∫⁻ x, ‖f x‖ₑ ^ (2 + ε) with hb
  -- the truncated estimate
  have htrunc : ∀ m : ℝ, 0 < m →
      ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε) ≤ 2 * b := by
    intro m hm
    set Ψ := ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε) with hΨ
    have hΨt : Ψ ≠ ⊤ := by
      have hI : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
        refine ne_top_of_le_ne_top hg.integrable_sq.lintegral_lt_top.ne (lintegral_mono fun x => ?_)
        rw [enorm_rpow_two_eq, abs_of_nonneg (sq_nonneg _)]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hI (ENNReal.ofReal_ne_top (r := m ^ ε))) ?_
      rw [← lintegral_mul_const _ (hgm.enorm.pow_const _)]
      exact lintegral_mono fun x => mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (abs_nonneg _) hm.le)
          (min_le_right _ _) hε.le)) _
    have hφm : Measurable fun x => min |g x| m := hgm.abs.min measurable_const
    have hlc := lintegral_mul_ofReal_rpow_eq_spaceTime (hgm.enorm.pow_const (2 : ℝ)) hφm
      (fun x => le_min (abs_nonneg _) hm.le) hε
    -- pointwise in `t`, the level set estimate
    have hpt : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ x in {x | t < min |g x| m}, ‖g x‖ₑ ^ (2 : ℝ)) *
          ENNReal.ofReal (t ^ (ε - 1)) ≤
        ENNReal.ofReal c₁ * ((∫⁻ x in univ ∩ {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
            ENNReal.ofReal (t ^ (2 + ε - q - 1))) +
          ENNReal.ofReal c₁ * ((∫⁻ x in univ ∩ {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (t ^ (ε - 1))) := by
      intro t (ht : 0 < t)
      by_cases htm : t < m
      · have hset1 : {x | t < min |g x| m} = {x | t < |g x|} := by
          ext x; simp [lt_min_iff, htm]
        have hset2 : univ ∩ {x | t < min (8 * K * |g x|) m} = {x | t < 8 * K * |g x|} := by
          ext x; simp [lt_min_iff, htm]
        rw [hset1, hset2, univ_inter]
        have hpow : t ^ (2 - q) * t ^ (ε - 1) = t ^ (2 + ε - q - 1) := by
          rw [← Real.rpow_add ht]; ring_nf
        calc (∫⁻ x in {x | t < |g x|}, ‖g x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (t ^ (ε - 1))
            ≤ (ENNReal.ofReal (c₁ * t ^ (2 - q)) *
                  (∫⁻ x in {x | t < 8 * K * |g x|}, ‖g x‖ₑ ^ q) +
                ENNReal.ofReal c₁ * ∫⁻ x in {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
                ENNReal.ofReal (t ^ (ε - 1)) :=
              mul_le_mul_left (hLS t ht) _
          _ = _ := by
              rw [add_mul, ENNReal.ofReal_mul hc₁.le, ← hpow,
                ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
              ring
      · have hset1 : {x | t < min |g x| m} = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun x hx => htm ?_
          exact lt_of_lt_of_le hx (min_le_right _ _)
        rw [hset1, Measure.restrict_empty, lintegral_zero_measure, zero_mul]
        exact bot_le
    have hmeasF : Measurable fun t : ℝ => ENNReal.ofReal c₁ *
        ((∫⁻ x in univ ∩ {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
          ENNReal.ofReal (t ^ (2 + ε - q - 1))) := by
      refine measurable_const.mul (Measurable.mul ?_ (ENNReal.measurable_ofReal.comp
        (measurable_id.pow_const _)))
      simp only [univ_inter]
      exact measurable_lintegral_levelSet_spaceTime
    have hfterm : ENNReal.ofReal ε * ∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
        ((∫⁻ x in univ ∩ {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
          ENNReal.ofReal (t ^ (2 + ε - q - 1))) ≤
        ENNReal.ofReal (ε / (2 + ε - q) * (c₁ * (8 * K) ^ (2 + ε - q))) * Ψ := by
      have hφ2 : Measurable fun x => min (8 * K * |g x|) m :=
        (measurable_const.mul hgm.abs).min measurable_const
      have hlc2 := lintegral_mul_ofReal_rpow_eq_spaceTime (hgm.enorm.pow_const q) hφ2
        (fun x => le_min (by have := abs_nonneg (g x); positivity) hm.le) hp
      have hmeasT : Measurable fun t : ℝ =>
          (∫⁻ x in {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
            ENNReal.ofReal (t ^ (2 + ε - q - 1)) :=
        measurable_lintegral_levelSet_spaceTime.mul
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
      simp only [univ_inter]
      rw [lintegral_const_mul _ hmeasT]
      have hcoef : ENNReal.ofReal ε * ENNReal.ofReal c₁ =
          ENNReal.ofReal (ε / (2 + ε - q) * c₁) * ENNReal.ofReal (2 + ε - q) := by
        rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      rw [← mul_assoc, hcoef, mul_assoc, ← hlc2]
      have hpt2 : ∀ x, ‖g x‖ₑ ^ q * ENNReal.ofReal (min (8 * K * |g x|) m ^ (2 + ε - q)) ≤
          ENNReal.ofReal ((8 * K) ^ (2 + ε - q)) *
            (‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε)) := by
        intro x
        rw [enorm_rpow_eq_ofReal _ (by linarith : (0 : ℝ) ≤ q), enorm_rpow_eq_ofReal _ (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (rpow_mul_min_rpow_le (abs_nonneg _) h8K hm.le hq2 hε)
      have hmeasΨ : Measurable fun x => ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε) :=
        (hgm.enorm.pow_const _).mul
          (ENNReal.measurable_ofReal.comp ((hgm.abs.min measurable_const).pow_const _))
      calc ENNReal.ofReal (ε / (2 + ε - q) * c₁) *
            ∫⁻ x, ‖g x‖ₑ ^ q * ENNReal.ofReal (min (8 * K * |g x|) m ^ (2 + ε - q))
          ≤ ENNReal.ofReal (ε / (2 + ε - q) * c₁) * ∫⁻ x, ENNReal.ofReal ((8 * K) ^ (2 + ε - q)) *
              (‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε)) :=
            mul_le_mul_right (lintegral_mono fun x => hpt2 x) _
        _ = ENNReal.ofReal (ε / (2 + ε - q) * (c₁ * (8 * K) ^ (2 + ε - q))) * Ψ := by
            rw [lintegral_const_mul _ hmeasΨ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            ring
    have hgterm : ENNReal.ofReal ε * ∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
        ((∫⁻ x in univ ∩ {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
          ENNReal.ofReal (t ^ (ε - 1))) ≤ b := by
      have hφ3 : Measurable fun x => 8 * K * |f x| := measurable_const.mul hfm.abs
      have hlc3 := lintegral_mul_ofReal_rpow_eq_spaceTime (hfm.enorm.pow_const (2 : ℝ)) hφ3
        (fun x => by have := abs_nonneg (f x); positivity) hε
      have hmeasT : Measurable fun t : ℝ =>
          (∫⁻ x in {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (t ^ (ε - 1)) :=
        measurable_lintegral_levelSet_spaceTime.mul
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
      simp only [univ_inter]
      rw [lintegral_const_mul _ hmeasT, mul_left_comm, ← hlc3]
      have hpt3 : ∀ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((8 * K * |f x|) ^ ε) ≤
          ENNReal.ofReal ((8 * K) ^ ε) * ‖f x‖ₑ ^ (2 + ε) := by
        intro x
        rw [enorm_rpow_eq_ofReal _ (by norm_num : (0 : ℝ) ≤ 2), enorm_rpow_eq_ofReal _ (by linarith : (0 : ℝ) ≤ 2 + ε),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [Real.mul_rpow (by linarith) (abs_nonneg _), Real.rpow_add' (abs_nonneg _) (by linarith : (0 : ℝ) < 2 + ε).ne']
        ring
      calc ENNReal.ofReal c₁ * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((8 * K * |f x|) ^ ε)
          ≤ ENNReal.ofReal c₁ * ∫⁻ x, ENNReal.ofReal ((8 * K) ^ ε) * ‖f x‖ₑ ^ (2 + ε) :=
            mul_le_mul_right (lintegral_mono fun x => hpt3 x) _
        _ = b := by
            rw [lintegral_const_mul _ (hfm.enorm.pow_const _), ← mul_assoc,
              ← ENNReal.ofReal_mul hc₁.le, hb]
    -- the absorption
    have hstep : Ψ ≤ ENNReal.ofReal (ε / (2 + ε - q) * (c₁ * (8 * K) ^ (2 + ε - q))) * Ψ + b := by
      calc Ψ = ENNReal.ofReal ε * ∫⁻ t in Ioi 0,
            (∫⁻ x in {x | t < min |g x| m}, ‖g x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (t ^ (ε - 1)) := hlc
        _ ≤ ENNReal.ofReal ε * ∫⁻ t in Ioi 0, (ENNReal.ofReal c₁ *
              ((∫⁻ x in univ ∩ {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
                ENNReal.ofReal (t ^ (2 + ε - q - 1))) +
            ENNReal.ofReal c₁ * ((∫⁻ x in univ ∩ {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
              ENNReal.ofReal (t ^ (ε - 1)))) :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hpt) _
        _ = ENNReal.ofReal ε * (∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
              ((∫⁻ x in univ ∩ {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
                ENNReal.ofReal (t ^ (2 + ε - q - 1)))) +
            ENNReal.ofReal ε * ∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
              ((∫⁻ x in univ ∩ {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
                ENNReal.ofReal (t ^ (ε - 1))) := by
            rw [lintegral_add_left hmeasF, mul_add]
        _ ≤ _ := add_le_add hfterm hgterm
    set a := ε / (2 + ε - q) * (c₁ * (8 * K) ^ (2 + ε - q)) with ha
    have ha2 : a ≤ 1 / 2 := by
      have h1 : (8 * K) ^ (2 + ε - q) ≤ (8 * K) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h8K (by linarith)
      have h2 : ε ≤ (2 - q) / (2 * c₁ * (8 * K) ^ (2 : ℝ)) := hεδ.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h2
      rw [ha, div_mul_eq_mul_div, div_le_iff₀ hp]
      have h3 : 0 ≤ (8 * K) ^ (2 + ε - q) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε * c₁)]
    by_cases hbt : b = ⊤
    · rw [hbt, ENNReal.mul_top two_ne_zero]; exact le_top
    have hΨ' : Ψ = ENNReal.ofReal Ψ.toReal := (ENNReal.ofReal_toReal hΨt).symm
    have hb' : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hbt).symm
    rw [hΨ', hb', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      ENNReal.toReal_nonneg] at hstep
    have hstep' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hstep
    rw [hΨ', hb', ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hΨ0 : 0 ≤ Ψ.toReal := ENNReal.toReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_right ha2 hΨ0]
  -- the truncation is removed by monotone convergence
  have hmono : Monotone fun n : ℕ => fun x =>
      ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ ε) := by
    intro n n' hnn' x
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (abs_nonneg _)
      (by positivity)) (min_le_min le_rfl (by have := (Nat.cast_le (α := ℝ)).mpr hnn'; linarith)) hε.le)) _
  have hsup : ∀ x, ‖g x‖ₑ ^ (2 + ε) =
      ⨆ n : ℕ, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ ε) := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge |g x|
    refine le_antisymm (le_iSup_of_le n (le_of_eq ?_)) (iSup_le fun n' => ?_)
    · rw [min_eq_left (by linarith), enorm_rpow_eq_ofReal _ (by linarith : (0 : ℝ) ≤ 2 + ε),
        enorm_rpow_eq_ofReal _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add' (abs_nonneg _) (by linarith : (0 : ℝ) < 2 + ε).ne']
    · rw [enorm_rpow_eq_ofReal _ (by linarith : (0 : ℝ) ≤ 2 + ε), enorm_rpow_eq_ofReal _ (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_add' (abs_nonneg _) (by linarith : (0 : ℝ) < 2 + ε).ne']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min (abs_nonneg _) (by positivity))
        (min_le_left _ _) hε.le) (by positivity)
  have hmeasn : ∀ n : ℕ, Measurable fun x =>
      ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ ε) := fun n =>
    (hgm.enorm.pow_const _).mul
      (ENNReal.measurable_ofReal.comp ((hgm.abs.min measurable_const).pow_const _))
  calc ∫⁻ x, ‖g x‖ₑ ^ (2 + ε)
      = ∫⁻ x, ⨆ n : ℕ, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ ε) :=
        lintegral_congr fun x => hsup x
    _ = ⨆ n : ℕ, ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ ε) :=
        lintegral_iSup hmeasn hmono
    _ ≤ 2 * b := iSup_le fun n => htrunc _ (by positivity)
    _ ≤ ENNReal.ofReal (2 * (c₁ * (8 * K))) * ∫⁻ x, ‖f x‖ₑ ^ (2 + ε) := by
        rw [hb, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        gcongr
        exact Real.rpow_le_self_of_one_le h8K hε1

/-- **Gehring's lemma on parabolic cylinders with an absorbed term**, global form. For `L ≥ 1`
there is `θ₀ > 0`, depending only on `L` and `d`, such that for `1 ≤ q < 2` and `K ≥ 1` there are
`δ ∈ (0, 1]` and `C > 0` (depending on `q, K, L, d`) with the following property: for measurable
`f, g` on `ℝ^d × ℝ` with `g ∈ L²` and
`‖g‖_{L̲²(C_r(z))} ≤ θ₀ ‖g‖_{L̲²(C_{Lr}(z))} + K (‖g‖_{L̲^q(C_{Lr}(z))} + ‖f‖_{L̲²(C_{Lr}(z))})`
on every centered parabolic cylinder, `∫ |g|^{2+ε} ≤ C ∫ |f|^{2+ε}` for every `ε ∈ (0, δ]`. -/
theorem parabolicGehring_of_absorb {L : ℝ} (hL : 1 ≤ L) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ {q K : ℝ}, 1 ≤ q → q < 2 → 1 ≤ K →
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ f g : Vec d × ℝ → ℝ, Measurable f → Measurable g →
      MemLp g 2 volume →
      (∀ (z : Vec d × ℝ) (r : ℝ), 0 < r →
        spaceTimeMeanLpNorm (centeredCylinder z r) 2 g ≤
          ENNReal.ofReal θ₀ * spaceTimeMeanLpNorm (centeredCylinder z (L * r)) 2 g +
          ENNReal.ofReal K *
            (spaceTimeMeanLpNorm (centeredCylinder z (L * r)) (ENNReal.ofReal q) g +
              spaceTimeMeanLpNorm (centeredCylinder z (L * r)) 2 f)) →
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        ∫⁻ x, ‖g x‖ₑ ^ (2 + ε) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ (2 + ε) := by
  obtain ⟨θ₀, hθ₀, hLS⟩ := parabolicLevelSet_estimate_of_absorb (d := d) hL
  refine ⟨θ₀, hθ₀, fun {q K} hq1 hq2 hK => ?_⟩
  obtain ⟨c₁, hc₁, hLS'⟩ := hLS hq1 hq2 hK
  obtain ⟨δ, C, hδ, hδ1, hC, hG⟩ :=
    lintegral_rpow_le_of_levelSet (d := d) hq1 hq2 (by linarith : (1 : ℝ) ≤ 2 * K) hc₁
  exact ⟨δ, C, hδ, hδ1, hC, fun f g hfm hgm hg hRH =>
    hG f g hfm hgm hg (hLS' f g hfm hgm hg hRH)⟩

/-! ## The energy term of the Caccioppoli inequality -/

/-- **Weighted averages at Lebesgue points.** Let `W` be locally integrable on `ℝ`. For almost
every `s` the following holds: if for every small `h > 0` there is a continuous weight `ρ` with
`|ρ| ≤ M / h`, `∫_{[s, s+h]} ρ = 1/2` and `∫_{[s, s+h]} ρ W ≤ R`, then `W(s) ≤ 2R`. -/
theorem ae_le_of_weighted_integral_le {W : ℝ → ℝ} (hW : LocallyIntegrable W volume) :
    ∀ᵐ s, ∀ M R : ℝ, 0 ≤ M →
      (∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∀ τ, |ρ τ| ≤ M / h) ∧
        ∫ τ in Icc s (s + h), ρ τ = 1 / 2 ∧ ∫ τ in Icc s (s + h), ρ τ * W τ ≤ R) →
      W s ≤ 2 * R := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hW 1] with s hs
  intro M R hM hev
  by_contra hlt
  rw [not_le] at hlt
  have hε₀ : 0 < W s / 2 - R := by linarith
  have hlim := hs (fun _ : ℝ => s) id tendsto_id
    (eventually_nhdsWithin_of_forall fun h (hh : (0 : ℝ) < h) =>
      Metric.mem_closedBall_self (by simp [hh.le]))
  have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ⨍ y in Metric.closedBall s h, ‖W y - W s‖ < (W s / 2 - R) / (2 * M + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨h, ⟨ρ, hρc, hρb, hρ1, hρW⟩, havg, hh⟩ :=
    (hev.and (hev2.and self_mem_nhdsWithin)).exists
  have hh0 : 0 < h := hh
  have hsub : Icc s (s + h) ⊆ Metric.closedBall s h := by
    rw [Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hIcc : IntegrableOn W (Icc s (s + h)) := hW.integrableOn_isCompact isCompact_Icc
  have hBall : IntegrableOn W (Metric.closedBall s h) :=
    hW.integrableOn_isCompact (isCompact_closedBall s h)
  have hρi : IntegrableOn ρ (Icc s (s + h)) := hρc.continuousOn.integrableOn_compact isCompact_Icc
  have hρWi : IntegrableOn (fun τ => ρ τ * W τ) (Icc s (s + h)) :=
    hIcc.continuousOn_mul hρc.continuousOn isCompact_Icc
  have hci : ∀ K : Set ℝ, IsCompact K → IntegrableOn (fun _ : ℝ => W s) K := fun K hK =>
    continuousOn_const.integrableOn_compact hK
  have hdi : IntegrableOn (fun τ => |W τ - W s|) (Metric.closedBall s h) :=
    (hBall.sub (hci _ (isCompact_closedBall s h))).abs
  have hdi' : IntegrableOn (fun τ => |W τ - W s|) (Icc s (s + h)) :=
    (hIcc.sub (hci _ isCompact_Icc)).abs
  -- the split `∫ ρ W = W(s)/2 + ∫ ρ (W - W(s))`
  have hsplit : ∫ τ in Icc s (s + h), ρ τ * W τ =
      W s * (1 / 2) + ∫ τ in Icc s (s + h), ρ τ * (W τ - W s) := by
    have h1 : ∫ τ in Icc s (s + h), ρ τ * (W τ - W s) =
        (∫ τ in Icc s (s + h), ρ τ * W τ) - ∫ τ in Icc s (s + h), ρ τ * W s := by
      rw [← integral_sub hρWi (hρi.mul_const _)]
      exact setIntegral_congr_fun measurableSet_Icc fun τ _ => by ring
    rw [h1, integral_mul_const, hρ1]
    ring
  -- the error term
  have hvol : volume.real (Metric.closedBall s h) = 2 * h := by
    rw [measureReal_def, Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)]
  have havg' : ∫ y in Metric.closedBall s h, |W y - W s| =
      2 * h * ⨍ y in Metric.closedBall s h, ‖W y - W s‖ := by
    rw [setAverage_eq, smul_eq_mul, hvol, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    simp_rw [Real.norm_eq_abs]
  have hE : |∫ τ in Icc s (s + h), ρ τ * (W τ - W s)| ≤
      M / h * ∫ y in Metric.closedBall s h, |W y - W s| := by
    calc |∫ τ in Icc s (s + h), ρ τ * (W τ - W s)|
        ≤ ∫ τ in Icc s (s + h), |ρ τ * (W τ - W s)| := abs_integral_le_integral_abs
      _ ≤ ∫ τ in Icc s (s + h), M / h * |W τ - W s| := by
          refine setIntegral_mono_on ?_ (hdi'.const_mul _) measurableSet_Icc fun τ _ => ?_
          · have hdiff : IntegrableOn (fun τ => ρ τ * (W τ - W s)) (Icc s (s + h)) := by
              simp_rw [mul_sub]
              exact hρWi.sub (hρi.mul_const _)
            exact hdiff.abs
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hρb τ) (abs_nonneg _)
      _ = M / h * ∫ τ in Icc s (s + h), |W τ - W s| := integral_const_mul _ _
      _ ≤ M / h * ∫ y in Metric.closedBall s h, |W y - W s| :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hdi
            (Eventually.of_forall fun _ => abs_nonneg _) hsub.eventuallyLE) (by positivity)
  have hA0 : 0 ≤ ⨍ y in Metric.closedBall s h, ‖W y - W s‖ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg measurableSet_closedBall fun _ _ => norm_nonneg _)
  have hE' : |∫ τ in Icc s (s + h), ρ τ * (W τ - W s)| < W s / 2 - R := by
    refine hE.trans_lt ?_
    rw [havg']
    have h1 : M / h * (2 * h * ⨍ y in Metric.closedBall s h, ‖W y - W s‖) =
        2 * M * ⨍ y in Metric.closedBall s h, ‖W y - W s‖ := by
      rw [div_mul_eq_mul_div, div_eq_iff hh0.ne']
      ring
    rw [h1]
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M + 1)).mp havg
    nlinarith
  have := neg_abs_le (∫ τ in Icc s (s + h), ρ τ * (W τ - W s))
  linarith

/-- The pointwise lower bound of the flux term for `∂ₜv = ∇·(ā∇v + F)` with constant symmetric
`ā`, `Id ≤ ā ≤ L Id`: `(āg + f) · (η² g + 2ηw e) ≥ ¼ η² |g|² - (2L + 1) w² |e|² - 2 η² |f|²`
(the bound of `GlobalMeyersCaccioppoli.lean`, private there). -/
private theorem flux_cutoff_lower_energy {aBar : Mat d} (hsym : aBar.transpose = aBar) {L : ℝ}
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

/-- **The energy term of the global Caccioppoli inequality** for the Meyers estimate (8.17),
constant symmetric `ā` with `Id ≤ ā ≤ Λ Id`, from the energy inequality of `H¹_par,⊔`
(`parabolicDirichletZeroCutoffEnergy_statement`). For `v ∈ H¹_par,⊔(I × U)`, `I = (t₀, t₁)`,
solving `∂ₜv - ∇·ā∇v = ∇·F` with `F ∈ L²`, every parabolic cylinder
`Q_r(x, t) = B_r(x) × (t - r², t]` and almost every `s ∈ I ∩ (t - r², t)`, the slice `v(·, s)²` is
integrable on `U ∩ B_r(x)` and
`∫_{U ∩ B_r(x)} v(·, s)² ≤ C r⁻² ∫_{(I × U) ∩ Q_{2r}} v² + C ∫_{(I × U) ∩ Q_{2r}} |F|²`,
with `C` depending only on `Λ`.

Filled gap: the book cites (8.17) from [7, Proposition B.2] (AKM 19158-19163). The proof tests the
energy inequality with `ψ = θ(τ) χ(τ) ζ(y)`: `ζ` the cutoff of `B_r(x)` in `B_{3r/2}(x)`, `θ` the
time cutoff of Lemma 8.1 at `t`, and `χ` a time cutoff that falls from `1` to `0` on `[s, s + h]`.
The term `-χχ'θ²ζ²v²` of `v² ψ ∂ₜψ` is moved to the left; the flux term is bounded below as in the
Caccioppoli inequality (`globalMeyersCaccioppoli_of_cutoffEnergy`). This gives
`∫_{[s, s+h]} ρ_h W ≤ C r⁻² ∫ v² + C ∫ |F|²` with `W(τ) = ∫_U θ(τ)² ζ² v(·, τ)²`,
`ρ_h = -χχ'`, `|ρ_h| ≤ M / h` and `∫ ρ_h = 1/2`; at a Lebesgue point `s` of `W` the left side
tends to `W(s) / 2` (`ae_le_of_weighted_integral_le`). -/
theorem globalMeyersEnergy_of_cutoffEnergy
    (h : parabolicDirichletZeroCutoffEnergy_statement) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ aBar : Mat d, aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (v : PDE.ParH1Function U (Ioo t₀ t₁)) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad →
    IsParabolicFluxSolution U (Ioo t₀ t₁) v (fun z => aBar.mulVec (v.grad z) + F z) →
    ∀ (x : Vec d) (t r : ℝ), 0 < r →
      ∀ᵐ s ∂(volume.restrict (Ioo t₀ t₁ ∩ Ioo (t - r ^ 2) t)),
        IntegrableOn (fun y => v.toFun (y, s) ^ 2) (U ∩ ball x r) ∧
        ∫ y in U ∩ ball x r, v.toFun (y, s) ^ 2 ≤
          C / r ^ 2 * (∫ z in U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * r), v.toFun z ^ 2) +
            C * ∫ z in U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * r), euclideanSq (F z) := by
  obtain ⟨M, hM0, hM⟩ := exists_rampDeriv_bound
  set L := max Λ 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set K := (2 * L + 1) * 4096 + M / 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2 * K + 4, by positivity, ?_⟩
  intro U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x t r hr
  have hr2 : 0 < r ^ 2 := by positivity
  set Ω := U ×ˢ Ioo t₀ t₁ with hΩdef
  have hΩ : MeasurableSet Ω := hU.measurableSet.prod measurableSet_Ioo
  have hsqsum : ∀ w : Vec d, euclideanSq w = ∑ i, w i ^ 2 := fun w => by
    simp only [euclideanSq, dot, sq]
  have hv2 : IntegrableOn (fun z => v.toFun z ^ 2) Ω := v.memL2.integrable_sq
  have hF2 : IntegrableOn (fun z => euclideanSq (F z)) Ω := by
    simp only [hsqsum]
    exact integrable_finsetSum _ fun i _ => (hF i).integrable_sq
  have hQ : ∀ ρ, MeasurableSet (parabolicCylinderAt x t ρ) :=
    measurableSet_parabolicCylinderAt x t
  set X := ∫ z in Ω ∩ parabolicCylinderAt x t (2 * r), v.toFun z ^ 2 with hX
  set Y := ∫ z in Ω ∩ parabolicCylinderAt x t (2 * r), euclideanSq (F z) with hY
  have hX0 : 0 ≤ X := setIntegral_nonneg (hΩ.inter (hQ _)) fun z _ => sq_nonneg _
  have hY0 : 0 ≤ Y :=
    setIntegral_nonneg (hΩ.inter (hQ _)) fun z _ => euclideanSq_nonneg_coords _
  -- the flux
  set G : Vec d × ℝ → Vec d := fun z => aBar.mulVec (v.grad z) + F z with hGdef
  have hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict Ω) := by
    intro i
    refine MemLp.add ?_ (hF i)
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (v.gradMemL2 j).const_mul (aBar i j)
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
  have hζ0 : ∀ y, y ∉ ball x (2 * r) → ζ y = 0 ∧ PDE.spaceGradC1 ζ y = 0 := by
    intro y hy
    have hns : y ∉ tsupport ζ := fun h' => hy (by
      have h2 := ζc.tsupport_subset h'
      rw [ball_eq_euclideanBall x (by linarith : (0 : ℝ) < 2 * r)]
      exact PDE.euclideanBall_mono (by linarith) (by linarith) h2)
    refine ⟨image_eq_zero_of_notMem_tsupport hns, ?_⟩
    funext i
    simp [PDE.spaceGradC1, fderiv_of_notMem_tsupport ℝ hns]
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
  have hθ0 : ∀ τ, τ ≤ t - 4 * r ^ 2 → θ τ = 0 ∧ θ' τ = 0 := fun τ hτ => by
    refine ⟨timeCutoff_eq_zero hr (by linarith), ?_⟩
    simp only [hθ'def]
    rw [rampDeriv_eq_zero_of_notMem, zero_div]
    intro hm
    have hneg : (τ - t + 3 * r ^ 2) / (2 * r ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith [hm.1]
  -- the slices and the function `W`
  have hbm : MeasurableSet (ball x r) := by
    have hc : Continuous fun y : Vec d => euclideanNorm (y - x) := by
      unfold euclideanNorm euclideanSq dot
      exact Real.continuous_sqrt.comp (by fun_prop)
    exact (isOpen_lt hc continuous_const).measurableSet
  have hcutm : Measurable fun z : Vec d × ℝ => θ z.2 ^ 2 * ζ z.1 ^ 2 :=
    ((hθC.continuous.comp continuous_snd).pow 2 |>.mul
      ((hζC.continuous.comp continuous_fst).pow 2)).measurable
  have hcut1 : ∀ z : Vec d × ℝ, ‖θ z.2 ^ 2 * ζ z.1 ^ 2‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hθ01 _).1 (hθ01 _).2)).trans
      (pow_le_one₀ (hζ01 _).1 (hζ01 _).2)
  have hWf : IntegrableOn (fun z : Vec d × ℝ => θ z.2 ^ 2 * ζ z.1 ^ 2 * v.toFun z ^ 2) Ω :=
    Integrable.bdd_mul hv2 hcutm.aestronglyMeasurable (Eventually.of_forall hcut1)
  set W : ℝ → ℝ := fun τ => ∫ y in U, θ τ ^ 2 * ζ y ^ 2 * v.toFun (y, τ) ^ 2 with hWdef
  have hWI : IntegrableOn W (Ioo t₀ t₁) := (integral_prod_slices hWf).1
  have hWloc : LocallyIntegrable ((Ioo t₀ t₁).indicator W) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).2 hWI).locallyIntegrable
  have hslice : ∀ᵐ τ ∂(volume.restrict (Ioo t₀ t₁)), IntegrableOn (fun y => v.toFun (y, τ) ^ 2) U := by
    have h' : Integrable (fun z => v.toFun z ^ 2) ((volume.restrict U).prod (volume.restrict (Ioo t₀ t₁))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hv2
    exact h'.prod_left_ae
  filter_upwards [ae_restrict_of_ae (ae_le_of_weighted_integral_le hWloc),
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hslice,
    ae_restrict_mem (measurableSet_Ioo.inter measurableSet_Ioo)] with s hsW hsl hsI
  obtain ⟨⟨hs0, hs1⟩, hst1, hst2⟩ := hsI
  refine ⟨hsl.mono_set inter_subset_left, ?_⟩
  -- the bound `W(s) ≤ 2 (K r⁻² X + 2 Y)`
  have hWs : W s ≤ 2 * (K / r ^ 2 * X + 2 * Y) := by
    have key := hsW M (K / r ^ 2 * X + 2 * Y) hM0 ?_
    · rwa [indicator_of_mem (show s ∈ Ioo t₀ t₁ from ⟨hs0, hs1⟩)] at key
    have hc : 0 < min (t - s) (t₁ - s) := lt_min (by linarith) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hc] with hh hhI
    obtain ⟨hh0, hhc⟩ := hhI
    have hht : hh < t - s := hhc.trans_le (min_le_left _ _)
    have hht₁ : hh < t₁ - s := hhc.trans_le (min_le_right _ _)
    -- the falling time cutoff `χ` on `[s, s + h]`
    set ρ₀ := Real.sqrt (hh / 2) with hρ₀def
    have hρ₀ : 0 < ρ₀ := Real.sqrt_pos.2 (by linarith)
    have hρ₀sq : ρ₀ ^ 2 = hh / 2 := Real.sq_sqrt (by linarith)
    set χ : ℝ → ℝ := fun τ => timeCutoff ρ₀ (s - ρ₀ ^ 2 - τ) with hχdef
    set χ' : ℝ → ℝ := fun τ =>
      -(rampDeriv ((s - ρ₀ ^ 2 - τ + 3 * ρ₀ ^ 2) / (2 * ρ₀ ^ 2)) / (2 * ρ₀ ^ 2)) with hχ'def
    have hχd : ∀ τ, HasDerivAt χ (χ' τ) τ := fun τ =>
      (hasDerivAt_timeCutoff ρ₀ (s - ρ₀ ^ 2 - τ)).comp_const_sub (s - ρ₀ ^ 2) τ
    have hχC : ContDiff ℝ 1 χ :=
      (timeCutoff_contDiff ρ₀).comp (contDiff_const.sub contDiff_id)
    have hχ'C : Continuous χ' := by
      simp only [hχ'def]
      exact ((rampDeriv_continuous.comp (by fun_prop)).div_const _).neg
    have hχ01 : ∀ τ, 0 ≤ χ τ ∧ χ τ ≤ 1 := fun τ =>
      ⟨timeCutoff_nonneg ρ₀ _, timeCutoff_le_one ρ₀ _⟩
    have hχ'b : ∀ τ, |χ' τ| ≤ M / hh := fun τ => by
      simp only [hχ'def]
      rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ρ₀ ^ 2), hρ₀sq,
        show 2 * (hh / 2) = hh by ring]
      exact div_le_div_of_nonneg_right (hM _) hh0.le
    have hχs : χ s = 1 := timeCutoff_eq_one hρ₀ (by linarith)
    have hχsh : χ (s + hh) = 0 := timeCutoff_eq_zero hρ₀ (by linarith)
    have hχ'0 : ∀ τ, τ < s → χ' τ = 0 := fun τ hτ => by
      simp only [hχ'def]
      rw [rampDeriv_eq_zero_of_notMem, zero_div, neg_zero]
      intro hm
      have h1 : 1 < (s - ρ₀ ^ 2 - τ + 3 * ρ₀ ^ 2) / (2 * ρ₀ ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith [hm.2]
    have hϱc : Continuous fun τ => -(χ τ * χ' τ) := (hχC.continuous.mul hχ'C).neg
    have hϱb : ∀ τ, |-(χ τ * χ' τ)| ≤ M / hh := fun τ => by
      rw [abs_neg, abs_mul, abs_of_nonneg (hχ01 τ).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 τ).2).trans (hχ'b τ)
    refine ⟨fun τ => -(χ τ * χ' τ), hϱc, fun τ => hϱb τ, ?_, ?_⟩
    · -- `∫_{[s, s+h]} -χχ' = 1/2`
      have hFd : ∀ τ, HasDerivAt (fun τ => -(χ τ * χ τ / 2)) (-(χ τ * χ' τ)) τ := fun τ => by
        have := (((hχd τ).mul (hχd τ)).div_const 2).neg
        convert this using 1
        ring
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : s ≤ s + hh),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hFd τ)
          (hϱc.intervalIntegrable _ _)]
      norm_num [hχs, hχsh]
    · -- the energy inequality with the cutoff `ψ = θ χ ζ` on the slab `U × (I ∩ (-∞, s + h])`
      have hIccI : Icc s (s + hh) ⊆ Ioo t₀ t₁ := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hJm : MeasurableSet (Ioo t₀ t₁ ∩ Iic (s + hh)) := measurableSet_Ioo.inter measurableSet_Iic
      have hIccJ : Icc s (s + hh) ⊆ Ioo t₀ t₁ ∩ Iic (s + hh) := fun τ hτ => ⟨hIccI hτ, hτ.2⟩
      set S := U ×ˢ (Ioo t₀ t₁ ∩ Iic (s + hh)) with hSdef
      have hS : MeasurableSet S := hU.measurableSet.prod hJm
      have hSΩ : S ⊆ Ω := prod_mono subset_rfl inter_subset_left
      have hLf : IntegrableOn (fun z : Vec d × ℝ =>
          -(χ z.2 * χ' z.2) * (θ z.2 ^ 2 * ζ z.1 ^ 2 * v.toFun z ^ 2)) S :=
        Integrable.bdd_mul (hWf.mono_set hSΩ)
          (hϱc.comp continuous_snd).measurable.aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hϱb z.2)
      -- the left side is `∫_S -χχ' θ² ζ² v²`
      have hleft : ∫ τ in Icc s (s + hh), -(χ τ * χ' τ) * (Ioo t₀ t₁).indicator W τ =
          ∫ z in S, -(χ z.2 * χ' z.2) * (θ z.2 ^ 2 * ζ z.1 ^ 2 * v.toFun z ^ 2) := by
        calc ∫ τ in Icc s (s + hh), -(χ τ * χ' τ) * (Ioo t₀ t₁).indicator W τ
            = ∫ τ in Icc s (s + hh), -(χ τ * χ' τ) * W τ :=
              setIntegral_congr_fun measurableSet_Icc fun τ hτ => by
                simp only [indicator_of_mem (hIccI hτ)]
          _ = ∫ τ in Ioo t₀ t₁ ∩ Iic (s + hh), -(χ τ * χ' τ) * W τ := by
              refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hJm hIccJ ?_).symm
              rintro τ ⟨hτJ, hτn⟩
              have hτs : τ < s := by
                by_contra hc
                exact hτn ⟨not_lt.mp hc, hτJ.2⟩
              simp only [hχ'0 τ hτs, mul_zero, neg_zero, zero_mul]
          _ = ∫ τ in Ioo t₀ t₁ ∩ Iic (s + hh), ∫ y in U,
                -(χ τ * χ' τ) * (θ τ ^ 2 * ζ y ^ 2 * v.toFun (y, τ) ^ 2) :=
              setIntegral_congr_fun hJm fun τ _ => (integral_const_mul _ _).symm
          _ = _ := ((integral_prod_slices hLf).2).symm
      rw [hleft]
      -- the cutoff `ψ = θ χ ζ` and its derivatives
      have hTd : ∀ τ, HasDerivAt (fun τ => θ τ * χ τ) (θ' τ * χ τ + θ τ * χ' τ) τ := fun τ =>
        (hθd τ).mul (hχd τ)
      have hTC : ContDiff ℝ 1 (fun τ => θ τ * χ τ) := hθC.mul hχC
      obtain ⟨ψ, hψdef⟩ : ∃ ψ : Vec d × ℝ → ℝ, ψ = fun w => θ w.2 * χ w.2 * ζ w.1 := ⟨_, rfl⟩
      have hψv : ∀ z, ψ z = θ z.2 * χ z.2 * ζ z.1 := fun z => by rw [hψdef]
      have hψC : ContDiff ℝ 1 ψ := by rw [hψdef]; exact contDiff_prod hTC hζC
      have hψt : ∀ z, PDE.parTimeDeriv ψ z = (θ' z.2 * χ z.2 + θ z.2 * χ' z.2) * ζ z.1 :=
        fun z => by rw [hψdef, parTimeDeriv_prod hTC hζC z, (hTd z.2).deriv]
      have hψx : ∀ z, PDE.parSpaceGrad ψ z = (θ z.2 * χ z.2) • PDE.spaceGradC1 ζ z.1 :=
        fun z => by rw [hψdef]; exact parSpaceGrad_prod hTC hζC z
      have hvsq : ∀ (c : ℝ) (g : Vec d), PDE.vecNormSq (c • g) = c ^ 2 * PDE.vecNormSq g :=
        fun c g => by
          simp only [PDE.vecNormSq, PDE.vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      have hT01 : ∀ τ, 0 ≤ θ τ * χ τ ∧ θ τ * χ τ ≤ 1 := fun τ =>
        ⟨mul_nonneg (hθ01 τ).1 (hχ01 τ).1, (mul_le_of_le_one_left (hχ01 τ).1 (hθ01 τ).2).trans (hχ01 τ).2⟩
      have hψ01 : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z => by
        rw [hψv]
        exact ⟨mul_nonneg (hT01 _).1 (hζ01 _).1, (mul_le_of_le_one_left (hζ01 _).1 (hT01 _).2).trans (hζ01 _).2⟩
      have hψg : ∀ z, PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ (64 / r) ^ 2 := fun z => by
        rw [hψx, hvsq]
        exact (mul_le_of_le_one_left (PDE.vecNormSq_nonneg _)
          (pow_le_one₀ (hT01 _).1 (hT01 _).2)).trans (hζg _)
      have hψtb : ∀ z, |PDE.parTimeDeriv ψ z| ≤ M / (2 * r ^ 2) + M / hh := fun z => by
        rw [hψt, abs_mul, abs_of_nonneg (hζ01 _).1]
        refine (mul_le_of_le_one_right (abs_nonneg _) (hζ01 _).2).trans
          ((abs_add_le _ _).trans (add_le_add ?_ ?_))
        · rw [abs_mul, abs_of_nonneg (hχ01 _).1]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hχ01 _).2).trans (hθ'b _)
        · rw [abs_mul, abs_of_nonneg (hθ01 _).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hθ01 _).2).trans (hχ'b _)
      have hMb : 0 ≤ M / (2 * r ^ 2) + M / hh := by positivity
      have hbdd : ∃ Kψ : ℝ, ∀ z, |ψ z| ≤ Kψ ∧ |PDE.parTimeDeriv ψ z| ≤ Kψ ∧
          PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ Kψ := by
        refine ⟨1 + (M / (2 * r ^ 2) + M / hh) + (64 / r) ^ 2, fun z => ⟨?_, ?_, ?_⟩⟩
        · rw [abs_of_nonneg (hψ01 z).1]
          linarith [(hψ01 z).2, sq_nonneg (64 / r)]
        · linarith [hψtb z, sq_nonneg (64 / r)]
        · linarith [hψg z]
      obtain ⟨hAi, hBi, hAB⟩ := h d U t₀ t₁ hU ht v G hG hv hsol ψ hψC hbdd (s + hh)
      set A : Vec d × ℝ → ℝ := fun z => ∑ i, G z i * (ψ z ^ 2 * v.grad z i +
        2 * ψ z * v.toFun z * PDE.parSpaceGrad ψ z i) with hAdef
      set B : Vec d × ℝ → ℝ := fun z => v.toFun z ^ 2 * ψ z * PDE.parTimeDeriv ψ z with hBdef
      -- the pointwise inequality on `S`
      have hpt : ∀ z ∈ S, -(χ z.2 * χ' z.2) * (θ z.2 ^ 2 * ζ z.1 ^ 2 * v.toFun z ^ 2) ≤
          A z - B z + (K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
            (fun z => v.toFun z ^ 2) z +
            2 * (parabolicCylinderAt x t (2 * r)).indicator (fun z => euclideanSq (F z)) z) := by
        rintro ⟨y, τ⟩ hz
        show -(χ τ * χ' τ) * (θ τ ^ 2 * ζ y ^ 2 * v.toFun (y, τ) ^ 2) ≤ _
        have hτt : τ ≤ t := by
          have h1 : τ ≤ s + hh := hz.2.2
          linarith
        have hlow := flux_cutoff_lower_energy hsym (fun ξ => (hā ξ).1)
          (fun ξ => (hā ξ).2.trans (mul_le_mul_of_nonneg_right (le_max_left Λ 0)
            (euclideanSq_nonneg_coords ξ))) (v.grad (y, τ)) (PDE.parSpaceGrad ψ (y, τ))
          (F (y, τ)) (ψ (y, τ)) (v.toFun (y, τ))
        have hAz : A (y, τ) = ∑ i, (aBar.mulVec (v.grad (y, τ)) + F (y, τ)) i *
            (ψ (y, τ) ^ 2 * v.grad (y, τ) i +
              2 * ψ (y, τ) * v.toFun (y, τ) * PDE.parSpaceGrad ψ (y, τ) i) := rfl
        rw [← hAz] at hlow
        have hnng : 0 ≤ ψ (y, τ) ^ 2 * euclideanSq (v.grad (y, τ)) / 4 :=
          div_nonneg (mul_nonneg (sq_nonneg _) (euclideanSq_nonneg_coords _)) (by norm_num)
        set P := v.toFun (y, τ) ^ 2 * ζ y ^ 2 * θ τ * θ' τ * χ τ ^ 2 with hPdef
        have hLfz : -(χ τ * χ' τ) * (θ τ ^ 2 * ζ y ^ 2 * v.toFun (y, τ) ^ 2) = P - B (y, τ) := by
          simp only [hBdef, hψv, hψt, hPdef]
          ring
        have hkey : P + (2 * L + 1) * v.toFun (y, τ) ^ 2 * euclideanSq (PDE.parSpaceGrad ψ (y, τ)) +
            2 * ψ (y, τ) ^ 2 * euclideanSq (F (y, τ)) ≤
            K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
              (fun z => v.toFun z ^ 2) (y, τ) +
            2 * (parabolicCylinderAt x t (2 * r)).indicator (fun z => euclideanSq (F z)) (y, τ) := by
          by_cases h2 : (y, τ) ∈ parabolicCylinderAt x t (2 * r)
          · rw [indicator_of_mem h2, indicator_of_mem h2]
            have hc0 : 0 ≤ ζ y ^ 2 * θ τ * χ τ ^ 2 :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (hθ01 τ).1) (sq_nonneg _)
            have hc1 : ζ y ^ 2 * θ τ * χ τ ^ 2 ≤ 1 :=
              (mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left (hθ01 τ).1
                (pow_le_one₀ (hζ01 y).1 (hζ01 y).2)).trans (hθ01 τ).2)).trans
                (pow_le_one₀ (hχ01 τ).1 (hχ01 τ).2)
            have hcθ : ζ y ^ 2 * θ τ * χ τ ^ 2 * θ' τ ≤ M / (2 * r ^ 2) :=
              calc ζ y ^ 2 * θ τ * χ τ ^ 2 * θ' τ ≤ ζ y ^ 2 * θ τ * χ τ ^ 2 * |θ' τ| :=
                    mul_le_mul_of_nonneg_left (le_abs_self _) hc0
                _ ≤ 1 * |θ' τ| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
                _ ≤ M / (2 * r ^ 2) := by rw [one_mul]; exact hθ'b τ
            have hP : P ≤ v.toFun (y, τ) ^ 2 * (M / (2 * r ^ 2)) := by
              have hPe : P = v.toFun (y, τ) ^ 2 * (ζ y ^ 2 * θ τ * χ τ ^ 2 * θ' τ) := by
                rw [hPdef]; ring
              rw [hPe]
              exact mul_le_mul_of_nonneg_left hcθ (sq_nonneg _)
            have hg : euclideanSq (PDE.parSpaceGrad ψ (y, τ)) ≤ (64 / r) ^ 2 := hψg (y, τ)
            have hgr : (2 * L + 1) * v.toFun (y, τ) ^ 2 *
                euclideanSq (PDE.parSpaceGrad ψ (y, τ)) ≤
                (2 * L + 1) * v.toFun (y, τ) ^ 2 * (64 / r) ^ 2 :=
              mul_le_mul_of_nonneg_left hg (mul_nonneg (by linarith) (sq_nonneg _))
            have hFF : ψ (y, τ) ^ 2 * euclideanSq (F (y, τ)) ≤ euclideanSq (F (y, τ)) := by
              have h1 : ψ (y, τ) ^ 2 ≤ 1 := pow_le_one₀ (hψ01 _).1 (hψ01 _).2
              exact mul_le_of_le_one_left (euclideanSq_nonneg_coords _) h1
            have hKr : K / r ^ 2 = (2 * L + 1) * (64 / r) ^ 2 + M / (2 * r ^ 2) := by
              rw [hK]; field_simp; ring
            rw [hKr]
            linarith
          · have hor : y ∉ ball x (2 * r) ∨ τ ≤ t - 4 * r ^ 2 := by
              by_contra hc
              obtain ⟨hc1, hc2⟩ := not_or.1 hc
              refine h2 ⟨not_not.1 hc1, ?_, hτt⟩
              have : t - (2 * r) ^ 2 = t - 4 * r ^ 2 := by ring
              rw [this]; exact not_le.1 hc2
            have hzero : P = 0 ∧ ψ (y, τ) = 0 ∧ PDE.parSpaceGrad ψ (y, τ) = 0 := by
              rcases hor with hy | hτ
              · obtain ⟨h0, hg0⟩ := hζ0 y hy
                refine ⟨by rw [hPdef, h0]; ring, by rw [hψv]; simp [h0], ?_⟩
                rw [hψx]; simp [hg0]
              · obtain ⟨h0, h0'⟩ := hθ0 τ hτ
                refine ⟨by rw [hPdef, h0]; ring, by rw [hψv]; simp [h0], ?_⟩
                rw [hψx]; simp [h0]
            obtain ⟨hP0, hψ0, hg0⟩ := hzero
            rw [indicator_of_notMem h2, indicator_of_notMem h2, hP0, hψ0, hg0]
            simp [euclideanSq, dot]
        rw [hLfz]
        linarith
      -- integrate over `S`
      have hv2S : IntegrableOn (fun z => v.toFun z ^ 2) S := hv2.mono_set hSΩ
      have hF2S : IntegrableOn (fun z => euclideanSq (F z)) S := hF2.mono_set hSΩ
      have i1 : IntegrableOn (fun z => A z - B z) S := hAi.sub hBi
      have i2 : IntegrableOn (fun z => K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
          (fun z => v.toFun z ^ 2) z) S := (hv2S.indicator (hQ _)).const_mul _
      have i3 : IntegrableOn (fun z => 2 * (parabolicCylinderAt x t (2 * r)).indicator
          (fun z => euclideanSq (F z)) z) S := (hF2S.indicator (hQ _)).const_mul _
      have i23 : IntegrableOn (fun z => K / r ^ 2 * (parabolicCylinderAt x t (2 * r)).indicator
          (fun z => v.toFun z ^ 2) z +
          2 * (parabolicCylinderAt x t (2 * r)).indicator (fun z => euclideanSq (F z)) z) S :=
        i2.add i3
      have i123 : IntegrableOn (fun z => A z - B z + (K / r ^ 2 *
          (parabolicCylinderAt x t (2 * r)).indicator (fun z => v.toFun z ^ 2) z +
          2 * (parabolicCylinderAt x t (2 * r)).indicator (fun z => euclideanSq (F z)) z)) S :=
        i1.add i23
      have hmono := setIntegral_mono_on hLf i123 hS hpt
      rw [integral_add i1 i23, integral_add i2 i3, integral_sub hAi hBi, integral_const_mul,
        integral_const_mul, setIntegral_indicator (hQ _), setIntegral_indicator (hQ _)] at hmono
      have hAB' : ∫ z in S, A z ≤ ∫ z in S, B z := hAB
      have hXS : ∫ z in S ∩ parabolicCylinderAt x t (2 * r), v.toFun z ^ 2 ≤ X :=
        setIntegral_mono_set (hv2.mono_set inter_subset_left)
          (Eventually.of_forall fun _ => sq_nonneg _)
          (inter_subset_inter_left _ hSΩ).eventuallyLE
      have hYS : ∫ z in S ∩ parabolicCylinderAt x t (2 * r), euclideanSq (F z) ≤ Y :=
        setIntegral_mono_set (hF2.mono_set inter_subset_left)
          (Eventually.of_forall fun _ => euclideanSq_nonneg_coords _)
          (inter_subset_inter_left _ hSΩ).eventuallyLE
      have hK' : 0 ≤ K / r ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hXS hK']
  -- `∫_{U ∩ B_r} v(s)² ≤ W(s)`
  have hθs : θ s = 1 := hθ1 s hst1.le
  have hints : IntegrableOn (fun y => θ s ^ 2 * ζ y ^ 2 * v.toFun (y, s) ^ 2) U :=
    Integrable.bdd_mul hsl
      ((continuous_const.mul (hζC.continuous.pow 2)).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hθ01 _).1 (hθ01 _).2)).trans
          (pow_le_one₀ (hζ01 _).1 (hζ01 _).2))
  calc ∫ y in U ∩ ball x r, v.toFun (y, s) ^ 2
      = ∫ y in U ∩ ball x r, θ s ^ 2 * ζ y ^ 2 * v.toFun (y, s) ^ 2 :=
        setIntegral_congr_fun (hU.measurableSet.inter hbm) fun y hy => by
          rw [hθs, hζ1 y hy.2]; ring
    _ ≤ ∫ y in U, θ s ^ 2 * ζ y ^ 2 * v.toFun (y, s) ^ 2 :=
        setIntegral_mono_set hints (Eventually.of_forall fun y =>
          mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          inter_subset_left.eventuallyLE
    _ = W s := rfl
    _ ≤ 2 * (K / r ^ 2 * X + 2 * Y) := hWs
    _ ≤ (2 * K + 4) / r ^ 2 * X + (2 * K + 4) * Y := by
        rw [show (2 * K + 4) / r ^ 2 * X = 2 * (K / r ^ 2 * X) + 4 / r ^ 2 * X by ring]
        have h4 : 0 ≤ 4 / r ^ 2 * X := mul_nonneg (by positivity) hX0
        linarith [mul_nonneg hK0.le hY0]

end QSH
