import QuantitativeStochasticHomogenization.AppC.GehringIntegration
import QuantitativeStochasticHomogenization.AppC.ReverseHolder

/-!
# The good-λ inequality in the proof of Lemma 7.2

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 7.2, the good-λ inequality (7.10). The function `G` stands for `ε⁻¹ g`, and `E` is
the `ℓ²` combination `E(z, ρ) = (‖f‖²_{L̲²(B_ρ(z))} + ‖G‖²_{L̲²(B_ρ(z))})^{1/2}` (erratum E-b:
the printed equality of (7.12) holds for this `E`). The hypotheses are (7.6) and (7.7) in the
form the proof uses (AKM 17446-17447, 17451-17452), on every ball `B_{2ρ}(z) ⊆ B_R`:
`‖h‖_{L̲^q(B_ρ(z))} ≤ A (1 + ε) E(z, 2ρ)` and `‖f - h‖_{L̲²(B_ρ(z))} ≤ η E(z, 2ρ)` for some `h`,
with `η = εA + δ`; at the call site they follow from (7.6) and (7.7) by
`‖f‖_{L̲²}, ‖G‖_{L̲²} ≤ E` (`le_rpow_half_sq_add_sq_left`, `le_rpow_half_sq_add_sq_right`).
With the printed `λ₀ = 8^d (t - s)^{-d/2} (‖f‖_{L̲²(B_{tR})} + ‖G‖_{L̲²(B_{tR})})`, every
`λ > λ₀`, `M ≥ 1` and `ε ≤ 1` give
`∫_{B_{sR} ∩ {|f| > Mλ}} f² ≤ 2 · 8^d (2 (M/2)^{2-q} (2A)^q + 6 η²)
  (∫_{B_{tR} ∩ {|f| > λ/2}} f² + ∫_{B_{tR} ∩ {|G| > λ/2}} G²)`.

The proof is the book's, with this `E`. The map `ρ ↦ E(z, ρ)²` is continuous on `(0, ∞)`
(`continuousAt_scalarRms_ball`: the spheres are null), and at almost every point
`E(z, ρ)² → f(z)² + G(z)²` as `ρ → 0` (`ae_tendsto_scalarRms_ball`, the set `G` of the book).
Step 1: at such a point `z ∈ B_{sR}` with `|f(z)| > Mλ`, since
`E(z, ·) ≤ ‖f‖_{L̲²} + ‖G‖_{L̲²} ≤ λ₀ < λ` on `[(t - s)R/64, (t - s)R)`, the exit radius
`r_z = sup{ρ : E(z, ρ) > λ}` (`exists_exit_radius`) has `E(z, r_z) = λ` and `E(z, ρ) ≤ λ` for
`ρ ∈ (r_z, (t - s)R)` (7.11) (`exists_cz_stopping_radius`). Step 2: `E(z, r_z) = λ` bounds
`λ² |B_{r_z}(z)|` by the level set integrals (7.12) with the printed factor `2` and thresholds
`λ/2` (`volume_mul_sq_le_levelSets`); the hypotheses at the radius `5r_z` and `E(z, 10r_z) ≤ λ`
give (7.13) `‖h‖_{L̲^q(B_{5r_z}(z))} ≤ A (1 + ε) λ ≤ 2Aλ` and (7.14)
`‖f - h‖_{L̲²(B_{5r_z}(z))} ≤ ηλ`. Step 3: they bound the level set of `f` on `B_{5r_z}(z)`
(7.15) (`setLIntegral_levelSet_le_of_approx`). Step 4: the Vitali covering lemma (Lemma C.5) on
`{B_{r_z}(z)}` sums these bounds over a countable disjoint subfamily; the constant `2 · 5^d` is
bounded by `2 · 8^d`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

theorem enorm_sq_le_of_sq_le {a b c α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : a ^ 2 ≤ α * b ^ 2 + β * c ^ 2) :
    ‖a‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal α * ‖b‖ₑ ^ (2 : ℝ) + ENNReal.ofReal β * ‖c‖ₑ ^ (2 : ℝ) := by
  rw [enorm_rpow_eq_ofReal _ zero_le_two, enorm_rpow_eq_ofReal _ zero_le_two,
    enorm_rpow_eq_ofReal _ zero_le_two, ← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [Real.rpow_two, sq_abs] using h

theorem setLIntegral_enorm_rpow_eq {B : Set (Vec d)} (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤)
    {h : Vec d → ℝ} (hhm : Measurable h) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in B, ‖h x‖ₑ ^ s = volume B * PDE.eLpMeanNormOn B (ENNReal.ofReal s) h ^ s := by
  rw [eLpMeanNormOn_rpow_eq hs hhm.aestronglyMeasurable.restrict, ← mul_assoc,
    ENNReal.mul_inv_cancel hB0 hBt, one_mul]

/-- **The estimate (7.15) on one ball.** If `‖h‖_{L̲^q(B)} ≤ Aλ` and `‖f - h‖_{L̲²(B)} ≤ ηλ`, then
`∫_{B ∩ {|f| > Mλ}} f² ≤ (2 (M/2)^{2-q} A^q + 6 η²) λ² |B|`. -/
theorem setLIntegral_levelSet_le_of_approx {B : Set (Vec d)} (hBm : MeasurableSet B)
    (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤) {f h : Vec d → ℝ} (hfm : Measurable f)
    (hhm : Measurable h) {q A η M l : ℝ} (hq : 2 < q) (hA : 0 ≤ A) (hη : 0 ≤ η) (hM : 0 < M)
    (hl : 0 < l) (hhq : PDE.eLpMeanNormOn B (ENNReal.ofReal q) h ≤ ENNReal.ofReal (A * l))
    (hfh : PDE.eLpMeanNormOn B 2 (f - h) ≤ ENNReal.ofReal (η * l)) :
    ∫⁻ x in B ∩ {x | M * l < |f x|}, ‖f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 * (M / 2) ^ (2 - q) * A ^ q + 6 * η ^ 2) * l ^ 2) * volume B := by
  set T := {x | M * l / 2 < |h x|} with hT
  set S := B ∩ {x | M * l < |f x|} with hS
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hhm.abs
  have hfhm : Measurable (f - h) := hfm.sub hhm
  have hc : 0 < M * l / 2 := by positivity
  have hIh : ∫⁻ x in B, ‖h x‖ₑ ^ q ≤ volume B * ENNReal.ofReal ((A * l) ^ q) := by
    rw [setLIntegral_enorm_rpow_eq hB0 hBt hhm (by linarith),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    gcongr
  have hIfh : ∫⁻ x in B, ‖(f - h) x‖ₑ ^ (2 : ℝ) ≤
      volume B * ENNReal.ofReal ((η * l) ^ (2 : ℝ)) := by
    have e := setLIntegral_enorm_rpow_eq hB0 hBt hfhm two_pos
    rw [ENNReal.ofReal_ofNat] at e
    rw [e, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two]
    gcongr
  have hcheb : ∫⁻ x in B ∩ T, ‖h x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((M * l / 2) ^ (2 - q)) * ∫⁻ x in B, ‖h x‖ₑ ^ q := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ x in B ∩ T, ‖h x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in B ∩ T, ENNReal.ofReal ((M * l / 2) ^ (2 - q)) * ‖h x‖ₑ ^ q := by
          refine setLIntegral_mono' (hBm.inter hTm) fun x hx => ?_
          have hx' : M * l / 2 < |h x| := hx.2
          rw [enorm_rpow_eq_ofReal _ zero_le_two, enorm_rpow_eq_ofReal _ (by linarith),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos : 0 < |h x| := hc.trans hx'
          calc |h x| ^ (2 : ℝ) = |h x| ^ (2 - q) * |h x| ^ q := by
                rw [← Real.rpow_add hpos, sub_add_cancel]
            _ ≤ (M * l / 2) ^ (2 - q) * |h x| ^ q :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hc hx'.le (by linarith))
                  (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ ∫⁻ x in B, ENNReal.ofReal ((M * l / 2) ^ (2 - q)) * ‖h x‖ₑ ^ q :=
          lintegral_mono_set inter_subset_left
  have h1 : ∫⁻ x in S ∩ T, ‖f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal 2 * (∫⁻ x in B ∩ T, ‖h x‖ₑ ^ (2 : ℝ)) +
        ENNReal.ofReal 2 * ∫⁻ x in B, ‖(f - h) x‖ₑ ^ (2 : ℝ) := by
    calc ∫⁻ x in S ∩ T, ‖f x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in S ∩ T, (ENNReal.ofReal 2 * ‖h x‖ₑ ^ (2 : ℝ) +
            ENNReal.ofReal 2 * ‖(f - h) x‖ₑ ^ (2 : ℝ)) := by
          refine lintegral_mono fun x => enorm_sq_le_of_sq_le zero_le_two zero_le_two ?_
          simp only [Pi.sub_apply]
          nlinarith [sq_nonneg (h x - (f x - h x))]
      _ = ENNReal.ofReal 2 * (∫⁻ x in S ∩ T, ‖h x‖ₑ ^ (2 : ℝ)) +
            ENNReal.ofReal 2 * ∫⁻ x in S ∩ T, ‖(f - h) x‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_add_left ((hhm.enorm.pow_const _).const_mul _),
            lintegral_const_mul _ (hhm.enorm.pow_const _),
            lintegral_const_mul _ (hfhm.enorm.pow_const _)]
      _ ≤ _ := by
          gcongr
          · exact inter_subset_left
          · exact inter_subset_left.trans inter_subset_left
  have h2 : ∫⁻ x in S \ T, ‖f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal 4 * ∫⁻ x in B, ‖(f - h) x‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul _ (hfhm.enorm.pow_const _)]
    calc ∫⁻ x in S \ T, ‖f x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in S \ T, ENNReal.ofReal 4 * ‖(f - h) x‖ₑ ^ (2 : ℝ) := by
          refine setLIntegral_mono' ((hBm.inter (measurableSet_lt measurable_const
            hfm.abs)).diff hTm) fun x hx => ?_
          have hxf : M * l < |f x| := hx.1.2
          have hxh : |h x| ≤ M * l / 2 := not_lt.mp hx.2
          have htri : |f x| ≤ |h x| + |f x - h x| := by
            have := abs_add_le (h x) (f x - h x)
            rwa [add_sub_cancel] at this
          have hlt : |f x| ≤ 2 * |f x - h x| := by linarith
          have h0 := enorm_sq_le_of_sq_le (a := f x) (b := 0) (c := (f - h) x) (le_refl 0)
            (by norm_num : (0 : ℝ) ≤ 4) (by
              simp only [Pi.sub_apply]
              nlinarith [abs_nonneg (f x), sq_abs (f x), sq_abs (f x - h x)])
          simpa using h0
      _ ≤ ∫⁻ x in B, ENNReal.ofReal 4 * ‖(f - h) x‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_set fun x hx => hx.1.1
  have e1 : (M * l / 2) ^ (2 - q) * (A * l) ^ q = (M / 2) ^ (2 - q) * A ^ q * l ^ 2 := by
    rw [show M * l / 2 = M / 2 * l by ring, Real.mul_rpow (by positivity) hl.le,
      Real.mul_rpow hA hl.le]
    have : l ^ (2 - q) * l ^ q = l ^ 2 := by
      rw [← Real.rpow_add hl, sub_add_cancel, Real.rpow_two]
    calc (M / 2) ^ (2 - q) * l ^ (2 - q) * (A ^ q * l ^ q) =
        (M / 2) ^ (2 - q) * A ^ q * (l ^ (2 - q) * l ^ q) := by ring
      _ = _ := by rw [this]
  have e2 : (η * l) ^ (2 : ℝ) = η ^ 2 * l ^ 2 := by rw [Real.rpow_two, mul_pow]
  have e3 : (2 * (M / 2) ^ (2 - q) * A ^ q + 6 * η ^ 2) * l ^ 2 =
      2 * ((M * l / 2) ^ (2 - q) * (A * l) ^ q) + 6 * (η * l) ^ (2 : ℝ) := by
    rw [e1, e2]
    ring
  calc ∫⁻ x in S, ‖f x‖ₑ ^ (2 : ℝ)
      = (∫⁻ x in S ∩ T, ‖f x‖ₑ ^ (2 : ℝ)) + ∫⁻ x in S \ T, ‖f x‖ₑ ^ (2 : ℝ) :=
        (lintegral_inter_add_sdiff _ S hTm).symm
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal ((M * l / 2) ^ (2 - q)) *
          (volume B * ENNReal.ofReal ((A * l) ^ q))) +
        (ENNReal.ofReal 2 + ENNReal.ofReal 4) *
          (volume B * ENNReal.ofReal ((η * l) ^ (2 : ℝ))) := by
        refine (add_le_add h1 h2).trans ?_
        rw [add_mul, ← add_assoc]
        gcongr
        exact hcheb.trans (by gcongr)
    _ = ENNReal.ofReal ((2 * (M / 2) ^ (2 - q) * A ^ q + 6 * η ^ 2) * l ^ 2) * volume B := by
        rw [e3, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
        ring

/-- `a² + b² ≤ (a + b)²` in `ℝ≥0∞`. -/
theorem sq_add_sq_le_add_sq_ennreal (a b : ℝ≥0∞) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  rw [add_sq]
  have h : a ^ 2 ≤ a ^ 2 + 2 * a * b := le_self_add
  exact add_le_add h le_rfl

/-- `ofReal (a² + b²) = (ofReal a)² + (ofReal b)²` for `a, b ≥ 0`. -/
theorem ofReal_sq_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (a ^ 2 + b ^ 2) = ENNReal.ofReal a ^ 2 + ENNReal.ofReal b ^ 2 := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow ha,
    ENNReal.ofReal_pow hb]

/-- `a ≤ (a² + b²)^{1/2}`: the first of the two norms is at most the `ℓ²` combination `E`. -/
theorem le_rpow_half_sq_add_sq_left (a b : ℝ≥0∞) : a ≤ (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) := by
  calc a = (a ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
        norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow le_self_add (by norm_num)

/-- `b ≤ (a² + b²)^{1/2}`: the second of the two norms is at most the `ℓ²` combination `E`. -/
theorem le_rpow_half_sq_add_sq_right (a b : ℝ≥0∞) : b ≤ (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) := by
  rw [add_comm]
  exact le_rpow_half_sq_add_sq_left b a

/-- **(7.13) from (7.6)** (AKM 17446-17447): if `X ≤ A (ε ‖G‖ + ‖f‖)`, that is `X ≤ A (‖g‖ + ‖f‖)`
with `g = εG`, then `X ≤ A (1 + ε) E`, since `‖f‖, ‖G‖ ≤ E = (‖f‖² + ‖G‖²)^{1/2}`. -/
theorem le_ofReal_mul_one_add_mul_rpow_half {X nf nG : ℝ≥0∞} {A ε : ℝ} (hA : 0 ≤ A)
    (hε : 0 ≤ ε) (h : X ≤ ENNReal.ofReal A * (ENNReal.ofReal ε * nG + nf)) :
    X ≤ ENNReal.ofReal (A * (1 + ε)) * (nf ^ 2 + nG ^ 2) ^ (1 / 2 : ℝ) := by
  have hf := le_rpow_half_sq_add_sq_left nf nG
  have hG := le_rpow_half_sq_add_sq_right nf nG
  calc X ≤ ENNReal.ofReal A * (ENNReal.ofReal ε * (nf ^ 2 + nG ^ 2) ^ (1 / 2 : ℝ) +
        (nf ^ 2 + nG ^ 2) ^ (1 / 2 : ℝ)) := h.trans (by gcongr)
    _ = _ := by
        rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_add zero_le_one hε, ENNReal.ofReal_one]
        ring

/-- **(7.14) from (7.7)** (AKM 17451-17452): if `Y ≤ A ε ‖G‖ + δ ‖f‖`, that is
`Y ≤ A ‖g‖ + δ ‖f‖` with `g = εG`, then `Y ≤ (εA + δ) E`, since
`‖f‖, ‖G‖ ≤ E = (‖f‖² + ‖G‖²)^{1/2}`. -/
theorem le_ofReal_add_mul_rpow_half {Y nf nG : ℝ≥0∞} {A ε δ : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ)
    (h : Y ≤ ENNReal.ofReal A * (ENNReal.ofReal ε * nG) + ENNReal.ofReal δ * nf) :
    Y ≤ ENNReal.ofReal (ε * A + δ) * (nf ^ 2 + nG ^ 2) ^ (1 / 2 : ℝ) := by
  have hf := le_rpow_half_sq_add_sq_left nf nG
  have hG := le_rpow_half_sq_add_sq_right nf nG
  calc Y ≤ ENNReal.ofReal A * (ENNReal.ofReal ε * (nf ^ 2 + nG ^ 2) ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal δ * (nf ^ 2 + nG ^ 2) ^ (1 / 2 : ℝ) := h.trans (by gcongr)
    _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hε hA) hδ, ENNReal.ofReal_mul hε]
        ring

/-- `E = s^{1/2} ≤ λ` when `E² = s ≤ λ²`. -/
theorem rpow_half_le_ofReal_of_le_sq {s : ℝ≥0∞} {l : ℝ} (hl : 0 ≤ l)
    (h : s ≤ ENNReal.ofReal (l ^ 2)) : s ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal l := by
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hl]

/-- ROUTE DEVIATION (erratum E-b): AKM 17436-17441 prints
`λ²|B_{r_x}| = μ_f(B_{r_x}(x)) + ε⁻²μ_g(B_{r_x}(x))
  ⩽ μ_f({|f| > λ/2} ∩ B) + ε⁻²μ_g({|g| > ελ/2} ∩ B) + ½λ²|B|`
with `E` the sum of the two normalized norms; the printed equality of (7.12) holds for the `ℓ²`
combination `E = (‖f‖²_{L̲²} + ‖G‖²_{L̲²})^{1/2}`; `E` is defined as such (minimal fix), with the
printed thresholds `λ/2` and factor `2`. Since `‖f‖_{L̲²}, ‖G‖_{L̲²} ≤ E`, the bound
`E(x, 10r_x) ≤ λ` gives (7.13) and (7.14) as printed, and since `E ≤ ‖f‖_{L̲²} + ‖G‖_{L̲²}`, the
printed `λ₀` still bounds `E`.

**The stopping-time bound (7.12).** If `λ² ≤ ‖f‖²_{L̲²(B)} + ‖G‖²_{L̲²(B)}` (at the stopping
radius `E(x, r_x) = λ`), then `λ² |B| ≤ 2 (∫_{B ∩ {|f| > λ/2}} f² + ∫_{B ∩ {|G| > λ/2}} G²)`. -/
theorem volume_mul_sq_le_levelSets {B : Set (Vec d)} (hBt : volume B ≠ ⊤) {f G : Vec d → ℝ}
    (hfm : Measurable f) (hGm : Measurable G) {l : ℝ} (hl : 0 < l)
    (hE : ENNReal.ofReal (l ^ 2) ≤
      PDE.eLpMeanNormOn B 2 f ^ 2 + PDE.eLpMeanNormOn B 2 G ^ 2) :
    ENNReal.ofReal (l ^ 2) * volume B ≤
      ENNReal.ofReal 2 * ((∫⁻ x in B ∩ {x | l / 2 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
        ∫⁻ x in B ∩ {x | l / 2 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ)) := by
  by_cases hB0 : volume B = 0
  · rw [hB0, mul_zero]
    exact zero_le
  -- `∫_B w² ≤ ∫_{B ∩ {|w| > λ/2}} w² + (λ/2)² |B|`
  have hsplit : ∀ w : Vec d → ℝ, Measurable w →
      volume B * PDE.eLpMeanNormOn B 2 w ^ 2 ≤
        (∫⁻ x in B ∩ {x | l / 2 < |w x|}, ‖w x‖ₑ ^ (2 : ℝ)) +
          ENNReal.ofReal ((l / 2) ^ 2) * volume B := by
    intro w hw
    have e := setLIntegral_enorm_rpow_eq hB0 hBt hw two_pos
    rw [ENNReal.ofReal_ofNat, ENNReal.rpow_two] at e
    rw [← e, ← lintegral_inter_add_sdiff _ B (measurableSet_lt measurable_const hw.abs)]
    gcongr
    calc ∫⁻ x in B \ {x | l / 2 < |w x|}, ‖w x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in B \ {x | l / 2 < |w x|}, ENNReal.ofReal ((l / 2) ^ 2) :=
          setLIntegral_mono measurable_const fun x hx => by
            have hx' : |w x| ≤ l / 2 := not_lt.mp hx.2
            rw [enorm_rpow_eq_ofReal _ zero_le_two, Real.rpow_two]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hx' 2)
      _ ≤ ENNReal.ofReal ((l / 2) ^ 2) * volume B := by
          rw [setLIntegral_const]
          gcongr
          exact sdiff_subset
  set S := (∫⁻ x in B ∩ {x | l / 2 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
    ∫⁻ x in B ∩ {x | l / 2 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ) with hS
  set b := ENNReal.ofReal (l ^ 2 / 2) * volume B with hb
  have hbne : b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt
  have hab : ENNReal.ofReal ((l / 2) ^ 2) * volume B +
      ENNReal.ofReal ((l / 2) ^ 2) * volume B = b := by
    rw [hb, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  have hbb : ENNReal.ofReal (l ^ 2) * volume B = b + b := by
    rw [hb, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  have h1 : b + b ≤ S + b := by
    rw [← hbb, ← hab]
    calc ENNReal.ofReal (l ^ 2) * volume B
        ≤ (PDE.eLpMeanNormOn B 2 f ^ 2 + PDE.eLpMeanNormOn B 2 G ^ 2) * volume B := by gcongr
      _ = volume B * PDE.eLpMeanNormOn B 2 f ^ 2 + volume B * PDE.eLpMeanNormOn B 2 G ^ 2 := by
          ring
      _ ≤ _ := add_le_add (hsplit f hfm) (hsplit G hGm)
      _ = _ := by rw [hS]; ring
  have h2 : b ≤ S := ENNReal.le_of_add_le_add_right hbne h1
  rw [hbb, ENNReal.ofReal_ofNat, two_mul]
  exact add_le_add h2 h2

/-! ### Continuity of `r ↦ E(x, r)` and the set `G` of the proof -/

/-- A Euclidean sphere is a null set: it lies in `B_{cr}(z) \ B_r(z)` for every `c > 1`. -/
private theorem volume_sphere_eq_zero_gl (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume {y : Vec d | euclideanNorm (y - z) = r} = 0 := by
  set S := {y : Vec d | euclideanNorm (y - z) = r} with hS
  set V := volume.real (ball z r) with hV
  have hsubc : ∀ c : ℝ, 1 < c → S ⊆ ball z (c * r) \ ball z r := by
    intro c hc y hy
    have hy' : euclideanNorm (y - z) = r := hy
    refine ⟨?_, ?_⟩
    · show euclideanNorm (y - z) < c * r
      rw [hy']
      nlinarith
    · intro hb
      have : euclideanNorm (y - z) < r := hb
      linarith
  have hfin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' z (2 * r))
      (measure_mono ((hsubc 2 (by norm_num)).trans Set.sdiff_subset))
  have hbound : ∀ c : ℝ, 1 < c → volume.real S ≤ (c ^ d - 1) * V := by
    intro c hc
    have hball : ball z r ⊆ ball z (c * r) := ball_subset_ball_of_norm (by
      rw [sub_self, show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
      nlinarith)
    have hcr : volume.real (ball z (c * r)) = c ^ d * V := by
      rw [hV, measureReal_def, measureReal_def, volume_ball_mul z (by linarith) hr,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    calc volume.real S ≤ volume.real (ball z (c * r) \ ball z r) :=
          measureReal_mono (hsubc c hc)
            (ne_top_of_le_ne_top (volume_ball_ne_top' z _) (measure_mono Set.sdiff_subset))
      _ = volume.real (ball z (c * r)) - V :=
          measureReal_sdiff hball (isOpen_ball z r).measurableSet (volume_ball_ne_top' z _)
      _ = (c ^ d - 1) * V := by rw [hcr]; ring
  have hlim : Tendsto (fun c : ℝ => (c ^ d - 1) * V) (𝓝[>] 1) (𝓝 0) := by
    have h : Tendsto (fun c : ℝ => (c ^ d - 1) * V) (𝓝 1) (𝓝 (((1 : ℝ) ^ d - 1) * V)) :=
      (((continuous_pow d).sub continuous_const).mul continuous_const).tendsto 1
    rw [one_pow, sub_self, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h0 : volume.real S ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun c hc => hbound c hc)
  exact (measureReal_eq_zero_iff hfin).mp (le_antisymm h0 measureReal_nonneg)

/-- `r ↦ ∫_{B_r(z)} F` is continuous on `(0, ρ)` when `F` is integrable on `B_ρ(z)`: the spheres
are null sets (dominated convergence). -/
theorem continuousAt_setIntegral_ball_of_integrableOn {F : Vec d → ℝ} {z : Vec d} {ρ r₀ : ℝ}
    (hF : IntegrableOn F (ball z ρ)) (hr₀ : 0 < r₀) (hr₀ρ : r₀ < ρ) :
    ContinuousAt (fun r => ∫ y in ball z r, F y) r₀ := by
  have hsub : ∀ r, r ≤ ρ → ball z r ⊆ ball z ρ := fun r hr => ball_subset_ball_of_norm (by
    rw [sub_self, show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
    linarith)
  have heq : (fun r => ∫ y in ball z r, F y) = fun r => ∫ y, (ball z r).indicator F y := by
    funext r
    rw [integral_indicator (isOpen_ball z r).measurableSet]
  rw [heq]
  refine continuousAt_of_dominated (bound := (ball z ρ).indicator fun y => |F y|) ?_ ?_ ?_ ?_
  · filter_upwards [Iio_mem_nhds hr₀ρ] with r hr
    exact ((hF.mono_set (hsub r (le_of_lt hr))).integrable_indicator
      (isOpen_ball z r).measurableSet).aestronglyMeasurable
  · filter_upwards [Iio_mem_nhds hr₀ρ] with r hr
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ ball z r
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hsub r (le_of_lt hr) hy),
        Real.norm_eq_abs]
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact Set.indicator_nonneg (fun y _ => abs_nonneg _) y
  · exact (show IntegrableOn (fun y => |F y|) (ball z ρ) volume from hF.abs).integrable_indicator
      (isOpen_ball z ρ).measurableSet
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_sphere_eq_zero_gl z hr₀)] with y hy
    have hy' : euclideanNorm (y - z) ≠ r₀ := hy
    rcases lt_or_gt_of_ne hy' with h | h
    · refine (continuousAt_const (y := F y)).congr ?_
      filter_upwards [Ioi_mem_nhds h] with r hr
      rw [Set.indicator_of_mem (show y ∈ ball z r from hr)]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds h] with r hr
      have hy2 : y ∉ ball z r := fun hb =>
        lt_irrefl _ ((show euclideanNorm (y - z) < r from hb).trans hr)
      rw [Set.indicator_of_notMem hy2]

/-- `r ↦ ‖w‖_{L̲²(B_r(z))}` is continuous on `(0, ρ)` when `w ∈ L²(B_ρ(z))`. -/
theorem continuousAt_scalarRms_ball {w : Vec d → ℝ} {z : Vec d} {ρ r₀ : ℝ}
    (hw : MemLp w 2 (volume.restrict (ball z ρ))) (hr₀ : 0 < r₀) (hr₀ρ : r₀ < ρ) :
    ContinuousAt (fun r => scalarRms volume (ball z r) w) r₀ := by
  set ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hI := continuousAt_setIntegral_ball_of_integrableOn hw.integrable_sq hr₀ hr₀ρ
  have hg : ContinuousAt (fun r => Real.sqrt ((r ^ d * ω)⁻¹ * ∫ y in ball z r, w y ^ 2)) r₀ :=
    ((((continuous_pow d).continuousAt.mul continuousAt_const).inv₀
      (mul_pos (pow_pos hr₀ d) hω0).ne').mul hI).sqrt
  refine hg.congr ?_
  filter_upwards [Ioi_mem_nhds hr₀] with r (hr : 0 < r)
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul, volume_real_ball_eq_unit z hr]

/-- Averages over small balls converge to the value at a Lebesgue point. -/
theorem tendsto_ballAverage_of_abs_sub {F : Vec d → ℝ} (hF : LocallyIntegrable F volume)
    {x : Vec d} (h : Tendsto (fun ρ => ⨍ y in ball x ρ, |F y - F x| ∂volume) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ => ⨍ y in ball x ρ, F y ∂volume) (𝓝[>] 0) (𝓝 (F x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun ρ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hpos := volume_real_ball_pos x hρ
  have hne := hpos.ne'
  have hfin : volume (ball x ρ) ≠ ⊤ := volume_ball_ne_top' x ρ
  have : IsFiniteMeasure (volume.restrict (ball x ρ)) := isFiniteMeasure_restrict.mpr hfin
  have hint : IntegrableOn F (ball x ρ) :=
    (hF.integrableOn_isCompact (isCompact_closedBall x ρ)).mono_set
      (ball_subset_metric_closedBall x ρ)
  have e : ⨍ y in ball x ρ, F y ∂volume - F x =
      (volume.real (ball x ρ))⁻¹ * ∫ y in ball x ρ, (F y - F x) := by
    rw [setAverage_eq, smul_eq_mul, integral_sub hint (integrable_const _), setIntegral_const,
      smul_eq_mul]
    field_simp
  rw [Real.norm_eq_abs, e, setAverage_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hpos.le)

/-- **The set `G` of the proof**: at almost every point `x` of an open set `U` on which `w ∈ L²`,
`‖w‖_{L̲²(B_r(x))} → |w(x)|` as `r → 0` (the Lebesgue differentiation theorem for `w²`). -/
theorem ae_tendsto_scalarRms_ball {U : Set (Vec d)} (hU : IsOpen U) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict U)) :
    ∀ᵐ x ∂volume, x ∈ U →
      Tendsto (fun r => scalarRms volume (ball x r) w) (𝓝[>] 0) (𝓝 |w x|) := by
  set F := U.indicator fun y => w y ^ 2 with hF
  have hFli : LocallyIntegrable F volume :=
    ((show IntegrableOn (fun y => w y ^ 2) U volume from hw.integrable_sq).integrable_indicator
      hU.measurableSet).locallyIntegrable
  filter_upwards [ae_tendsto_ballAverage_abs_sub hFli] with x hx hxU
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hxU
  have hball : ∀ᶠ r in 𝓝[>] (0 : ℝ), ball x r ⊆ U := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r (hr : r < ε)
    exact (ball_subset_metric_closedBall x r).trans
      ((Metric.closedBall_subset_ball hr).trans hεU)
  have havg := tendsto_ballAverage_of_abs_sub hFli hx
  have hFx : F x = w x ^ 2 := Set.indicator_of_mem hxU _
  rw [hFx] at havg
  have havg' : Tendsto (fun r => ⨍ y in ball x r, w y ^ 2 ∂volume) (𝓝[>] 0) (𝓝 (w x ^ 2)) := by
    refine havg.congr' ?_
    filter_upwards [hball] with r hr
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine setIntegral_congr_fun (isOpen_ball x r).measurableSet fun y hy => ?_
    simp only [hF, Set.indicator_of_mem (hr hy)]
  have h := (Real.continuous_sqrt.tendsto _).comp havg'
  rw [Real.sqrt_sq_eq_abs] at h
  exact h

/-- **The intermediate value step of (7.11).** A function `e`, continuous on `(0, ρ₁)`, below `λ`
on `[ρ₁/64, ρ₁)` and above `λ` somewhere in `(0, ρ₁/64)`, has the exit radius
`r_x = sup {r ∈ (0, ρ₁) : e(r) > λ} ∈ (0, ρ₁/64)`, with `e(r_x) = λ` and `e ≤ λ` on `(r_x, ρ₁)`. -/
theorem exists_exit_radius {e : ℝ → ℝ} {ρ₁ l : ℝ} (hρ₁ : 0 < ρ₁)
    (hcont : ∀ r ∈ Ioo 0 ρ₁, ContinuousAt e r) (hup : ∀ r ∈ Ico (ρ₁ / 64) ρ₁, e r < l)
    (hlow : ∃ r ∈ Ioo 0 (ρ₁ / 64), l < e r) :
    ∃ rx ∈ Ioo 0 (ρ₁ / 64), e rx = l ∧ ∀ r ∈ Ioo rx ρ₁, e r ≤ l := by
  obtain ⟨r₀, hr₀, hr₀l⟩ := hlow
  set S := {r | r ∈ Ioo 0 ρ₁ ∧ l < e r} with hS
  have hSle : ∀ r ∈ S, r ≤ ρ₁ / 64 := fun r hr => by
    by_contra h
    push Not at h
    exact absurd (hup r ⟨h.le, hr.1.2⟩) (not_lt.mpr hr.2.le)
  have hSbdd : BddAbove S := ⟨ρ₁ / 64, hSle⟩
  have hr₀S : r₀ ∈ S := ⟨⟨hr₀.1, hr₀.2.trans (by linarith)⟩, hr₀l⟩
  set rx := sSup S with hrx
  have hr₀rx : r₀ ≤ rx := le_csSup hSbdd hr₀S
  have hrx64 : rx ≤ ρ₁ / 64 := csSup_le ⟨r₀, hr₀S⟩ hSle
  have hrxpos : 0 < rx := hr₀.1.trans_le hr₀rx
  have hrxρ : rx < ρ₁ := by linarith
  have hca := hcont rx ⟨hrxpos, hrxρ⟩
  have habove : ∀ r ∈ Ioo rx ρ₁, e r ≤ l := fun r hr => by
    by_contra h
    push Not at h
    exact absurd (le_csSup hSbdd ⟨⟨hrxpos.trans hr.1, hr.2⟩, h⟩) (not_le.mpr hr.1)
  have hle : e rx ≤ l := by
    by_contra h
    push Not at h
    have hev : ∀ᶠ r in 𝓝[>] rx, l < e r ∧ r < ρ₁ :=
      ((hca.eventually (lt_mem_nhds h)).and (Iio_mem_nhds hrxρ)).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (hev.and self_mem_nhdsWithin).exists
    exact absurd hr1 (not_lt.mpr (habove r ⟨hr3, hr2⟩))
  have hge : l ≤ e rx := by
    by_contra h
    push Not at h
    obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff.mp (hca.eventually (gt_mem_nhds h))
    obtain ⟨r, hrS, hr⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀S⟩ (show rx - δ < rx by linarith)
    have hrle : r ≤ rx := le_csSup hSbdd hrS
    have hdist : dist r rx < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact absurd hrS.2 (not_lt.mpr (hδe hdist).le)
  have hrxlt : rx < ρ₁ / 64 := by
    rcases hrx64.lt_or_eq with h | h
    · exact h
    · exact absurd (hup rx ⟨h.ge, hrxρ⟩) (not_lt.mpr hge)
  exact ⟨rx, ⟨hrxpos, hrxlt⟩, le_antisymm hle hge, habove⟩

/-- `(64/a)^{d/2} = 8^d a^{-d/2}`. -/
theorem sixtyFour_div_rpow_eq {a : ℝ} (ha : 0 < a) :
    (64 / a) ^ ((d : ℝ) / 2) = 8 ^ d * a ^ (-((d : ℝ) / 2)) := by
  rw [Real.div_rpow (by norm_num) ha.le, div_eq_mul_inv, Real.rpow_neg ha.le,
    show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) * ((d : ℝ) / 2) = d by ring, Real.rpow_natCast]

/-- **Step 1 of the proof of Lemma 7.2, (7.11).** Let `ρ₁ = (t - s)R` and
`λ > λ₀ = 8^d (t - s)^{-d/2} (‖f‖_{L̲²(B_{tR})} + ‖G‖_{L̲²(B_{tR})})`. At a point `z ∈ B_{sR}` with
`|f(z)| > λ` where `E(z, r)² = ‖f‖²_{L̲²(B_r(z))} + ‖G‖²_{L̲²(B_r(z))} → f(z)² + G(z)²` as `r → 0`
(the set `G` of the proof; `E` is the `ℓ²` combination of erratum E-b), there is
`r_z ∈ (0, ρ₁/64)` with `E(z, r_z) = λ` and `E(z, r) ≤ λ` for `r ∈ (r_z, ρ₁)`: `r ↦ E(z, r)²` is
continuous, `E(z, r) ≤ ‖f‖_{L̲²(B_r(z))} + ‖G‖_{L̲²(B_r(z))} ≤ λ₀ < λ` for `r ∈ [ρ₁/64, ρ₁)`,
and the intermediate value theorem applies to `E²` and `λ²` (`exists_exit_radius`). -/
theorem exists_cz_stopping_radius {R s t : ℝ} (hR : 0 < R) (hs : 0 < s) (hst : s < t)
    (ht : t ≤ 1) {f G : Vec d → ℝ} (hfm : Measurable f) (hGm : Measurable G)
    (hf2 : MemLp f 2 (volume.restrict (ball 0 (t * R))))
    (hG2 : MemLp G 2 (volume.restrict (ball 0 (t * R)))) {l : ℝ} (hl : 0 < l)
    (hl₀ : ENNReal.ofReal (8 ^ d * (t - s) ^ (-((d : ℝ) / 2))) *
        (PDE.eLpMeanNormOn (ball 0 (t * R)) 2 f + PDE.eLpMeanNormOn (ball 0 (t * R)) 2 G) <
      ENNReal.ofReal l)
    {z : Vec d} (hz : z ∈ ball 0 (s * R)) (hzl : l < |f z|)
    (hlim : Tendsto (fun r =>
        PDE.eLpMeanNormOn (ball z r) 2 f ^ 2 + PDE.eLpMeanNormOn (ball z r) 2 G ^ 2)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (f z ^ 2 + G z ^ 2)))) :
    ∃ r : ℝ, 0 < r ∧ r < (t - s) * R / 64 ∧
      PDE.eLpMeanNormOn (ball z r) 2 f ^ 2 + PDE.eLpMeanNormOn (ball z r) 2 G ^ 2 =
        ENNReal.ofReal (l ^ 2) ∧
      ∀ ρ, r < ρ → ρ < (t - s) * R →
        PDE.eLpMeanNormOn (ball z ρ) 2 f ^ 2 + PDE.eLpMeanNormOn (ball z ρ) 2 G ^ 2 ≤
          ENNReal.ofReal (l ^ 2) := by
  have hts : 0 < t - s := by linarith
  set ρ₁ := (t - s) * R with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  have htR : 0 < t * R := by nlinarith
  have hzn : euclideanNorm (z - 0) < s * R := hz
  have hsub : ∀ r, r ≤ ρ₁ → ball z r ⊆ ball 0 (t * R) := fun r hr =>
    ball_subset_ball_of_norm (by nlinarith)
  have hmemf : ∀ r, r ≤ ρ₁ → MemLp f 2 (volume.restrict (ball z r)) := fun r hr =>
    hf2.mono_measure (Measure.restrict_mono (hsub r hr) le_rfl)
  have hmemG : ∀ r, r ≤ ρ₁ → MemLp G 2 (volume.restrict (ball z r)) := fun r hr =>
    hG2.mono_measure (Measure.restrict_mono (hsub r hr) le_rfl)
  set e : ℝ → ℝ := fun r =>
    scalarRms volume (ball z r) f ^ 2 + scalarRms volume (ball z r) G ^ 2 with he
  have hEe : ∀ r, 0 < r → r ≤ ρ₁ →
      PDE.eLpMeanNormOn (ball z r) 2 f ^ 2 + PDE.eLpMeanNormOn (ball z r) 2 G ^ 2 =
        ENNReal.ofReal (e r) := by
    intro r hr hrρ
    rw [eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero' z hr) (hmemf r hrρ),
      eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero' z hr) (hmemG r hrρ),
      ← ofReal_sq_add_sq (by unfold scalarRms; positivity) (by unfold scalarRms; positivity)]
  have hcont : ∀ r ∈ Ioo 0 ρ₁, ContinuousAt e r := fun r hr =>
    ((continuousAt_scalarRms_ball (hmemf ρ₁ le_rfl) hr.1 hr.2).pow 2).add
      ((continuousAt_scalarRms_ball (hmemG ρ₁ le_rfl) hr.1 hr.2).pow 2)
  -- `E(z, r) ≤ λ₀ < λ` for `r ∈ [ρ₁/64, ρ₁)`
  have hup : ∀ r ∈ Ico (ρ₁ / 64) ρ₁, e r < l ^ 2 := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    have hfac : (t * R / r) ^ ((d : ℝ) / 2) ≤ 8 ^ d * (t - s) ^ (-((d : ℝ) / 2)) := by
      rw [← sixtyFour_div_rpow_eq hts]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [div_le_div_iff₀ hr0 hts]
      have h1 : (t - s) * R ≤ 64 * r := by
        have := hr.1
        rw [hρ₁, div_le_iff₀ (by norm_num)] at this
        linarith
      nlinarith
    have h1 := eLpMeanNormOn_ball_le hr0 htR (hsub r hr.2.le) hfm
    have h2 := eLpMeanNormOn_ball_le hr0 htR (hsub r hr.2.le) hGm
    have hE : PDE.eLpMeanNormOn (ball z r) 2 f + PDE.eLpMeanNormOn (ball z r) 2 G ≤
        ENNReal.ofReal (8 ^ d * (t - s) ^ (-((d : ℝ) / 2))) *
          (PDE.eLpMeanNormOn (ball 0 (t * R)) 2 f + PDE.eLpMeanNormOn (ball 0 (t * R)) 2 G) := by
      rw [mul_add]
      gcongr
      · exact h1.trans (by gcongr)
      · exact h2.trans (by gcongr)
    have h3 := (sq_add_sq_le_add_sq_ennreal _ _).trans_lt
      ((ENNReal.pow_lt_pow_left_iff two_ne_zero).mpr (hE.trans_lt hl₀))
    rw [hEe r hr0 hr.2.le, ← ENNReal.ofReal_pow hl.le] at h3
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos hl 2)).mp h3
  -- `E(z, r) > λ` for small `r`, since `z ∈ G` and `|f(z)| > λ`
  have hlow : ∃ r ∈ Ioo 0 (ρ₁ / 64), l ^ 2 < e r := by
    have hgt : ENNReal.ofReal (l ^ 2) < ENNReal.ofReal (f z ^ 2 + G z ^ 2) := by
      refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_
      have h2 : l ^ 2 < f z ^ 2 := by
        rw [← sq_abs (f z)]
        exact pow_lt_pow_left₀ hzl hl.le two_ne_zero
      nlinarith [sq_nonneg (G z)]
    have hev := hlim.eventually (lt_mem_nhds hgt)
    obtain ⟨r, hrl, hr0, hr64⟩ := (hev.and (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < ρ₁ / 64 by positivity))))).exists
    have hr0' : (0 : ℝ) < r := hr0
    have hr64' : r < ρ₁ / 64 := hr64
    refine ⟨r, ⟨hr0', hr64'⟩, ?_⟩
    rw [hEe r hr0' (by linarith)] at hrl
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hrl
  obtain ⟨rx, ⟨hrx0, hrx64⟩, hex, hexle⟩ := exists_exit_radius hρ₁0 hcont hup hlow
  refine ⟨rx, hrx0, hrx64, ?_, fun ρ hρ hρ₁' => ?_⟩
  · rw [hEe rx hrx0 (by linarith), hex]
  · rw [hEe ρ (hrx0.trans hρ) hρ₁'.le]
    exact ENNReal.ofReal_le_ofReal (hexle ρ ⟨hρ, hρ₁'⟩)

/-- **The good-λ inequality (7.10)**, Steps 1-4 of the proof of Lemma 7.2, with the `ℓ²`
combination `E` of erratum E-b and the hypotheses `‖h‖_{L̲^q(B_ρ(z))} ≤ A (1 + ε) E(z, 2ρ)`,
`‖f - h‖_{L̲²(B_ρ(z))} ≤ η E(z, 2ρ)`. For `ε ≤ 1`, `M ≥ 1` and
`λ > λ₀ = 8^d (t - s)^{-d/2} (‖f‖_{L̲²(B_{tR})} + ‖G‖_{L̲²(B_{tR})})`,
`∫_{B_{sR} ∩ {|f| > Mλ}} f² ≤ 2 · 8^d (2 (M/2)^{2-q} (2A)^q + 6 η²)
  (∫_{B_{tR} ∩ {|f| > λ/2}} f² + ∫_{B_{tR} ∩ {|G| > λ/2}} G²)`.
At every `x ∈ {|f| > Mλ} ∩ G` the stopping radius `r_x` of (7.11) gives (7.12) on `B_{r_x}(x)`;
the hypotheses at the radius `5r_x` and `E(x, 10r_x) ≤ λ` give (7.13)
`‖h‖ ≤ A (1 + ε) λ ≤ 2Aλ` and (7.14) `‖f - h‖ ≤ ηλ`; (7.15) is
`setLIntegral_levelSet_le_of_approx` on `B_{5r_x}(x)` with `2A` and `η`; the Vitali covering
lemma (Lemma C.5) on `{B_{r_x}(x)}` sums (7.15) over a countable disjoint subfamily (Step 4). The
constant `C(d) = 2 · 8^d` bounds the factor `2 · 5^d` of the ball `B_{5r_x}`. -/
theorem cz_goodLambda {R s t q A ε η M l : ℝ} (hR : 0 < R) (hs : 0 < s) (hst : s < t)
    (ht : t ≤ 1) (hq : 2 < q) (hA : 0 ≤ A) (hε : ε ≤ 1) (hη : 0 ≤ η) (hM : 1 ≤ M)
    (hl : 0 < l) {f G : Vec d → ℝ} (hfm : Measurable f) (hGm : Measurable G)
    (hf2 : MemLp f 2 (volume.restrict (ball 0 (t * R))))
    (hG2 : MemLp G 2 (volume.restrict (ball 0 (t * R))))
    (happrox : ∀ (z : Vec d) (ρ : ℝ), 0 < ρ → 2 * ρ < R → ball z (2 * ρ) ⊆ ball 0 R →
      ∃ h : Vec d → ℝ, Measurable h ∧
        PDE.eLpMeanNormOn (ball z ρ) (ENNReal.ofReal q) h ≤ ENNReal.ofReal (A * (1 + ε)) *
          (PDE.eLpMeanNormOn (ball z (2 * ρ)) 2 f ^ 2 +
            PDE.eLpMeanNormOn (ball z (2 * ρ)) 2 G ^ 2) ^ (1 / 2 : ℝ) ∧
        PDE.eLpMeanNormOn (ball z ρ) 2 (f - h) ≤ ENNReal.ofReal η *
          (PDE.eLpMeanNormOn (ball z (2 * ρ)) 2 f ^ 2 +
            PDE.eLpMeanNormOn (ball z (2 * ρ)) 2 G ^ 2) ^ (1 / 2 : ℝ))
    (hl₀ : ENNReal.ofReal (8 ^ d * (t - s) ^ (-((d : ℝ) / 2))) *
        (PDE.eLpMeanNormOn (ball 0 (t * R)) 2 f + PDE.eLpMeanNormOn (ball 0 (t * R)) 2 G) <
      ENNReal.ofReal l) :
    ∫⁻ x in ball 0 (s * R) ∩ {x | M * l < |f x|}, ‖f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * 8 ^ d * (2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * η ^ 2)) *
        ((∫⁻ x in ball 0 (t * R) ∩ {x | l / 2 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
          ∫⁻ x in ball 0 (t * R) ∩ {x | l / 2 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ)) := by
  classical
  have hts : 0 < t - s := by linarith
  set ρ₁ := (t - s) * R with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hρ₁R : ρ₁ ≤ R := by rw [hρ₁]; nlinarith
  set c₀ : ℝ := 2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * η ^ 2 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hsubR : ∀ z ∈ ball (0 : Vec d) (s * R), ∀ ρ, ρ ≤ ρ₁ → ball z ρ ⊆ ball 0 (t * R) := by
    intro z hz ρ hρ
    have hzn : euclideanNorm (z - 0) < s * R := hz
    exact ball_subset_ball_of_norm (by nlinarith)
  have htR : ball (0 : Vec d) (t * R) ⊆ ball 0 R := ball_subset_ball_of_norm (by
    rw [sub_self, show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
    nlinarith)
  set S := {x | M * l < |f x|} with hS
  -- the points of `{|f| > Mλ} ∩ G`
  set Z : Set (Vec d) := {z | z ∈ ball 0 (s * R) ∧ M * l < |f z| ∧
      Tendsto (fun r =>
        PDE.eLpMeanNormOn (ball z r) 2 f ^ 2 + PDE.eLpMeanNormOn (ball z r) 2 G ^ 2)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (f z ^ 2 + G z ^ 2)))} with hZ
  -- `|B_{sR} \ G| = 0` (Lebesgue differentiation)
  have hnull : volume ((ball 0 (s * R) ∩ S) \ Z) = 0 := by
    have hU : IsOpen (ball (0 : Vec d) (t * R)) := isOpen_ball 0 _
    have haf := ae_tendsto_scalarRms_ball hU hf2
    have haG := ae_tendsto_scalarRms_ball hU hG2
    refine measure_mono_null ?_ (ae_iff.mp (haf.and haG))
    rintro x ⟨⟨hxs, hxl⟩, hxZ⟩ hP
    apply hxZ
    have hxt : x ∈ ball (0 : Vec d) (t * R) := hsubR x hxs ρ₁ le_rfl (mem_ball_self x hρ₁0)
    refine ⟨hxs, hxl, ?_⟩
    have h1 := ENNReal.tendsto_ofReal (((hP.1 hxt).pow 2).add ((hP.2 hxt).pow 2))
    rw [sq_abs, sq_abs] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hρ₁0)] with r (hr : 0 < r) (hrρ : r < ρ₁)
    have hsub := hsubR x hxs r hrρ.le
    rw [eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero' x hr)
        (hf2.mono_measure (Measure.restrict_mono hsub le_rfl)),
      eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero' x hr)
        (hG2.mono_measure (Measure.restrict_mono hsub le_rfl)),
      ofReal_sq_add_sq (by unfold scalarRms; positivity) (by unfold scalarRms; positivity)]
  -- Steps 1-3 at every point of `Z`
  have hstop : ∀ z : Z, ∃ r : ℝ, 0 < r ∧ r ≤ ρ₁ ∧
      ∫⁻ x in ball z.1 (5 * r) ∩ S, ‖f x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * 8 ^ d * c₀) *
          ((∫⁻ x in ball z.1 r ∩ {x | l / 2 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
            ∫⁻ x in ball z.1 r ∩ {x | l / 2 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ)) := by
    intro z
    have hzl : l < |f z.1| := lt_of_le_of_lt (le_mul_of_one_le_left hl.le hM) z.2.2.1
    -- Step 1: the stopping radius (7.11)
    obtain ⟨r, hr, hr64, heq, hup⟩ :=
      exists_cz_stopping_radius hR hs hst ht hfm hGm hf2 hG2 hl hl₀ z.2.1 hzl z.2.2.2
    refine ⟨r, hr, by linarith, ?_⟩
    have h5 : 0 < 5 * r := by positivity
    have h10 : 10 * r < ρ₁ := by linarith
    have hsub : ball z.1 (2 * (5 * r)) ⊆ ball 0 R :=
      (hsubR z.1 z.2.1 _ (by linarith)).trans htR
    obtain ⟨h, hhm, hhq, hfh⟩ := happrox z.1 (5 * r) h5 (by linarith) hsub
    have e10 : 2 * (5 * r) = 10 * r := by ring
    rw [e10] at hhq hfh
    -- Step 2: `E(x, 10 r_x) ≤ λ` by (7.11), hence (7.13) and (7.14)
    have hE10 := rpow_half_le_ofReal_of_le_sq hl.le (hup (10 * r) (by linarith) h10)
    have hhq' : PDE.eLpMeanNormOn (ball z.1 (5 * r)) (ENNReal.ofReal q) h ≤
        ENNReal.ofReal (2 * A * l) :=
      calc _ ≤ ENNReal.ofReal (A * (1 + ε)) * ENNReal.ofReal l := hhq.trans (by gcongr)
        _ ≤ ENNReal.ofReal (2 * A) * ENNReal.ofReal l :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal
              (by nlinarith [mul_nonneg hA (sub_nonneg.2 hε)])) _
        _ = ENNReal.ofReal (2 * A * l) := (ENNReal.ofReal_mul (by positivity)).symm
    have hfh' : PDE.eLpMeanNormOn (ball z.1 (5 * r)) 2 (f - h) ≤ ENNReal.ofReal (η * l) :=
      calc _ ≤ ENNReal.ofReal η * ENNReal.ofReal l := hfh.trans (by gcongr)
        _ = ENNReal.ofReal (η * l) := (ENNReal.ofReal_mul hη).symm
    -- Step 3: (7.15) on `B_{5r_x}(x)`, with (7.12) on `B_{r_x}(x)`
    have hball := setLIntegral_levelSet_le_of_approx (isOpen_ball z.1 (5 * r)).measurableSet
      (volume_ball_ne_zero' z.1 h5) (volume_ball_ne_top' z.1 _) hfm hhm (M := M) hq
      (by positivity) (by positivity) (by linarith) hl hhq' hfh'
    have hvol := volume_mul_sq_le_levelSets (volume_ball_ne_top' z.1 r) hfm hGm hl heq.ge
    have h58 : ENNReal.ofReal (c₀ * 5 ^ d) ≤ ENNReal.ofReal (c₀ * 8 ^ d) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) d) hc₀0)
    calc ∫⁻ x in ball z.1 (5 * r) ∩ S, ‖f x‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (c₀ * l ^ 2) * volume (ball z.1 (5 * r)) := hball
      _ = ENNReal.ofReal (c₀ * 5 ^ d) * (ENNReal.ofReal (l ^ 2) * volume (ball z.1 r)) := by
          rw [volume_ball_mul z.1 (by norm_num : (0 : ℝ) < 5) hr,
            ENNReal.ofReal_mul hc₀0, ENNReal.ofReal_mul hc₀0]
          ring
      _ ≤ ENNReal.ofReal (c₀ * 8 ^ d) * (ENNReal.ofReal 2 *
            ((∫⁻ x in ball z.1 r ∩ {x | l / 2 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
              ∫⁻ x in ball z.1 r ∩ {x | l / 2 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ))) :=
          mul_le_mul' h58 hvol
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  -- Step 4: the Vitali covering lemma (Lemma C.5) on `{B_{r_x}(x)}`
  choose r hr using hstop
  obtain ⟨J, hJc, hJd, hJcov⟩ := lemma_C_5 (fun z : Z => z.1) r ρ₁ fun z => (hr z).2.1
  have : Countable J := hJc.to_subtype
  have hZcov : Z ⊆ ⋃ β : J, ball β.1.1 (5 * r β.1) ∩ S := by
    intro z hz
    have h1 : z ∈ ⋃ α : Z, ball α.1 (r α) :=
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self z (hr ⟨z, hz⟩).1⟩
    have h2 := hJcov h1
    rw [Set.biUnion_eq_iUnion] at h2
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.mp h2
    exact Set.mem_iUnion.mpr ⟨β, hβ, hz.2.1⟩
  set Sf := {x | l / 2 < |f x|} with hSf
  set SG := {x | l / 2 < |G x|} with hSG
  have hSfm : MeasurableSet Sf := measurableSet_lt measurable_const hfm.abs
  have hSGm : MeasurableSet SG := measurableSet_lt measurable_const hGm.abs
  have hdisj : ∀ T : Set (Vec d), Pairwise (Function.onFun Disjoint
      fun β : J => ball β.1.1 (r β.1) ∩ T) := by
    intro T β γ hβγ
    have h := hJd β.2 γ.2 (fun h => hβγ (Subtype.ext h))
    exact h.mono Set.inter_subset_left Set.inter_subset_left
  have hsum : ∀ (T : Set (Vec d)), MeasurableSet T → ∀ k : Vec d → ℝ,
      ∑' β : J, ∫⁻ x in ball β.1.1 (r β.1) ∩ T, ‖k x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ x in ball 0 (t * R) ∩ T, ‖k x‖ₑ ^ (2 : ℝ) := by
    intro T hT k
    rw [← lintegral_iUnion (fun β => (isOpen_ball _ _).measurableSet.inter hT) (hdisj T)]
    refine lintegral_mono_set fun x hx => ?_
    obtain ⟨β, hxβ, hxT⟩ := Set.mem_iUnion.mp hx
    exact ⟨hsubR β.1.1 β.1.2.1 (r β.1) (hr β.1).2.1 hxβ, hxT⟩
  calc ∫⁻ x in ball 0 (s * R) ∩ S, ‖f x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in Z ∪ ((ball 0 (s * R) ∩ S) \ Z), ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set fun x hx => by
          by_cases hxZ : x ∈ Z
          · exact Or.inl hxZ
          · exact Or.inr ⟨hx, hxZ⟩
    _ ≤ (∫⁻ x in Z, ‖f x‖ₑ ^ (2 : ℝ)) +
          ∫⁻ x in (ball 0 (s * R) ∩ S) \ Z, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_union_le _ _ _
    _ = ∫⁻ x in Z, ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [setLIntegral_measure_zero _ _ hnull, add_zero]
    _ ≤ ∫⁻ x in ⋃ β : J, ball β.1.1 (5 * r β.1) ∩ S, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set hZcov
    _ ≤ ∑' β : J, ∫⁻ x in ball β.1.1 (5 * r β.1) ∩ S, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' β : J, ENNReal.ofReal (2 * 8 ^ d * c₀) *
          ((∫⁻ x in ball β.1.1 (r β.1) ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ)) +
            ∫⁻ x in ball β.1.1 (r β.1) ∩ SG, ‖G x‖ₑ ^ (2 : ℝ)) :=
        ENNReal.tsum_le_tsum fun β => (hr β.1).2.2
    _ = ENNReal.ofReal (2 * 8 ^ d * c₀) *
          ((∑' β : J, ∫⁻ x in ball β.1.1 (r β.1) ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ)) +
            ∑' β : J, ∫⁻ x in ball β.1.1 (r β.1) ∩ SG, ‖G x‖ₑ ^ (2 : ℝ)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ _ := by
        gcongr
        · exact hsum Sf hSfm f
        · exact hsum SG hSGm G

end QSH
