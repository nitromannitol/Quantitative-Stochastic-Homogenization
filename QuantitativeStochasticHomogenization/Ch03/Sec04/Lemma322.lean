import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialBallVolume

/-!
# Lemma 3.22

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 3.22 and its proof, under the decay hypothesis (3.104).

* `sobolevTestNormK k q U ψ`: the normalized `W^{k,q}(U)` norm of (0.26)/(B.1),
  `∑_{j ≤ k} |U|^{(j-k)/d} ‖ |∇^j ψ| ‖_{L̲^q(U)}`, with the `j`-th Fréchet derivative `∇^j ψ` in
  place of the multi-index derivatives of order `j` (an equivalent norm, up to `C(k, d)`);
* `negativeSobolevNormK k p U f`: the normalized `W^{-k,p}(U)` norm of (0.29)/Definition B.4,
  the supremum of `|⨍_U f φ|` over `φ ∈ C_c^∞(U)` with `‖φ‖_{W̲^{k,p'}(U)} ≤ 1`;
* `lemma_3_22`: `|∫ f r^{-d} ψ(·/r)| ≤ C A r^{-k} ∫₁^∞ t^{d-β-k} ‖f‖_{W̲^{-k,p}(B_{tr})} dt/t`.

Differences from the print: the constant is `C(d, k, β)` (erratum E-3.22-C: the print says
`C(d)`; the proof's constant carries `‖η₀‖_{W^{k,∞}}`, the Leibniz binomials, and the factor
`8^{β+k}` of the dyadic shells); `ψ` is smooth (the print: `W^{k,p'}_loc`); the integral of
`f ψ(·/r)` is assumed to exist; and the sum-to-integral step uses that a test function in
`B_{2^m r}` is one in `B_{tr}`, `t ∈ [2^m, 2^{m+1})`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The normalized `W^{k,q}(U)` norm `∑_{j ≤ k} |U|^{(j-k)/d} ‖ |∇^j ψ| ‖_{L̲^q(U)}`, (0.26)/(B.1)
with the `j`-th Fréchet derivative in place of the multi-index derivatives of order `j`. -/
def sobolevTestNormK (k : ℕ) (q : ℝ≥0∞) (U : Set (Vec d)) (ψ : Vec d → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1),
    volume U ^ (((j : ℝ) - k) / d) * PDE.eLpMeanNormOn U q (fun x => ‖iteratedFDeriv ℝ j ψ x‖)

/-- The normalized `W^{-k,p}(U)` norm, (0.29)/Definition B.4: the supremum of `|⨍_U f φ|` over
`φ ∈ C_c^∞(U)` with `‖φ‖_{W̲^{k,p'}(U)} ≤ 1`, `p'` the Hölder conjugate of `p`. -/
def negativeSobolevNormK (k : ℕ) (p : ℝ≥0∞) (U : Set (Vec d)) (f : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ φ : {φ : Vec d → ℝ // IsSpatialTest U φ ∧ sobolevTestNormK k p.conjExponent U φ ≤ 1},
    ENNReal.ofReal |⨍ x in U, f x * φ.1 x ∂volume|

/-! ### Elementary facts -/

namespace Lemma322

/-- `1 ≤ p'` for the Hölder conjugate `p'` of any `p`. -/
theorem one_le_conjExponent' (p : ℝ≥0∞) : 1 ≤ p.conjExponent := by
  unfold ENNReal.conjExponent
  exact le_self_add

/-- `y^z ≤ x^z` for `x ≤ y` and `z ≤ 0` in `ℝ≥0∞`. -/
theorem rpow_le_rpow_of_nonpos' {x y : ℝ≥0∞} {z : ℝ} (hz : z ≤ 0) (h : x ≤ y) :
    y ^ z ≤ x ^ z := by
  have e : ∀ w : ℝ≥0∞, w ^ z = w⁻¹ ^ (-z) := fun w => by
    rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg]
  rw [e x, e y]
  exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 h) (neg_nonneg.2 hz)

/-- `x^s ≤ 1 + x` for `s ∈ [0, 1]`. -/
theorem rpow_le_one_add {x : ℝ≥0∞} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    x ^ s ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · exact (ENNReal.rpow_le_one h hs0).trans le_self_add
  · calc x ^ s ≤ x ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le h hs1
      _ = x := ENNReal.rpow_one x
      _ ≤ 1 + x := le_add_self

/-- `1/q ≤ 1` for `q ≥ 1`. -/
theorem toReal_one_div_le_one {q : ℝ≥0∞} (hq : 1 ≤ q) : (1 / q).toReal ≤ 1 := by
  have : 1 / q ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.2 hq
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top this

/-- A power of a nonzero finite `x : ℝ≥0∞` is finite. -/
theorem rpow_ne_top' {x : ℝ≥0∞} (h0 : x ≠ 0) (ht : x ≠ ⊤) (y : ℝ) : x ^ y ≠ ⊤ := by
  simp [ENNReal.rpow_eq_top_iff, h0, ht]

/-- A smooth function is `C^j` for every `j`. -/
theorem lemma322_contDiff_nat {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : ℕ) :
    ContDiff ℝ j g :=
  hg.of_le (by exact_mod_cast le_top)

/-- `x ↦ |∇^j g(x)|` is continuous for `g` smooth. -/
theorem continuous_normD {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : ℕ) :
    Continuous fun x => ‖iteratedFDeriv ℝ j g x‖ :=
  (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm

/-- The ball `B_ρ`, `ρ > 0`, has positive finite volume. -/
theorem volume_ball_ne {ρ : ℝ} (hρ : 0 < ρ) :
    volume (ball (0 : Vec d) ρ) ≠ 0 ∧ volume (ball (0 : Vec d) ρ) ≠ ⊤ := by
  have h := ball_volume_pos_finite d ρ hρ
  rw [Measure.real] at h
  exact ⟨fun h0 => by simp [h0] at h, fun ht => by simp [ht] at h⟩

/-- `|cU| = c^d |U|` for `c > 0`. -/
theorem lemma322_volume_smul_set {c : ℝ} (hc : 0 < c) (U : Set (Vec d)) :
    volume (c • U) = ENNReal.ofReal (c ^ d) * volume U := by
  rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hc d)]

/-- `B_ρ ⊆ B_ρ'` for `ρ ≤ ρ'`. -/
theorem lemma322_ball_subset_ball {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    ball (0 : Vec d) ρ ⊆ ball 0 ρ' := fun x hx => by
  rw [mem_ball_zero_iff'] at hx ⊢
  linarith


/-- The shell `B_{2t} ∖ B_t`, `t > 0`, has positive volume. -/
theorem volume_shell_ne (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    volume (ball (0 : Vec d) (2 * t) \ ball 0 t) ≠ 0 := by
  obtain ⟨h0, htop⟩ := volume_ball_ne (d := d) ht
  have h2 : volume (ball (0 : Vec d) (2 * t)) =
      ENNReal.ofReal (2 ^ d) * volume (ball (0 : Vec d) t) := by
    rw [← smul_ball_zero two_pos, lemma322_volume_smul_set two_pos]
  rw [measure_sdiff (lemma322_ball_subset_ball (by linarith))
      (measurableSet_ball' _ _).nullMeasurableSet htop,
    h2]
  intro hz
  have hle := tsub_eq_zero_iff_le.1 hz
  have hlt : volume (ball (0 : Vec d) t) * 1 <
      volume (ball (0 : Vec d) t) * ENNReal.ofReal (2 ^ d) :=
    ENNReal.mul_lt_mul_right h0 htop (ENNReal.one_lt_ofReal.2 (one_lt_pow₀ one_lt_two (by omega)))
  rw [mul_one, mul_comm] at hlt
  exact absurd hle (not_le.2 hlt)

/-- The shell `B_{2t} ∖ B_t` has finite volume. -/
theorem volume_shell_ne_top (t : ℝ) :
    volume (ball (0 : Vec d) (2 * t) \ ball 0 t) ≠ ⊤ := by
  rcases le_or_gt (2 * t) 0 with h | h
  · have : ball (0 : Vec d) (2 * t) = ∅ := by
      ext x
      simp only [mem_ball_zero_iff', mem_empty_iff_false, iff_false, not_lt]
      exact h.trans (Real.sqrt_nonneg _)
    simp [this]
  · exact ne_top_of_le_ne_top (volume_ball_ne h).2 (measure_mono sdiff_subset)

/-- The shell `B_{2t} ∖ B_t` is measurable. -/
theorem measurableSet_shell (t : ℝ) :
    MeasurableSet (ball (0 : Vec d) (2 * t) \ ball 0 t) :=
  (measurableSet_ball' _ _).diff (measurableSet_ball' _ _)

end Lemma322

open Lemma322

/-! ### Scaling and the pairing -/

/-- `‖g(c⁻¹ ·)‖_{W̲^{k,q}(cU)} = c^{-k} ‖g‖_{W̲^{k,q}(U)}`. -/
theorem sobolevTestNormK_comp_inv_smul (hd : 1 ≤ d) {g : Vec d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {c : ℝ} (hc : 0 < c) (k : ℕ) (q : ℝ≥0∞) {U : Set (Vec d)}
    (hU : volume U ≠ 0) :
    sobolevTestNormK k q (c • U) (fun y => g (c⁻¹ • y)) =
      ENNReal.ofReal (c ^ (-(k : ℝ))) * sobolevTestNormK k q U g := by
  unfold sobolevTestNormK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : (fun x => ‖iteratedFDeriv ℝ j (fun y => g (c⁻¹ • y)) x‖) =
      fun x => c⁻¹ ^ j • ‖iteratedFDeriv ℝ j g (c⁻¹ • x)‖ := by
    funext x
    rw [iteratedFDeriv_comp_const_smul c⁻¹ (lemma322_contDiff_nat hg j)]
    simp only [norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.2 hc.le), smul_eq_mul]
  have hmeas : AEStronglyMeasurable (fun y => ‖iteratedFDeriv ℝ j g y‖)
      (PDE.normalizedVolumeOn U) := (continuous_normD hg j).aestronglyMeasurable
  have h2 : PDE.eLpMeanNormOn (c • U) q (fun x => c⁻¹ ^ j • ‖iteratedFDeriv ℝ j g (c⁻¹ • x)‖) =
      ‖c⁻¹ ^ j‖ₑ * PDE.eLpMeanNormOn U q (fun y => ‖iteratedFDeriv ℝ j g y‖) :=
    PDE.eLpMeanNormOn_const_smul_comp_inv_smul_smul_set hc _ U q _ hmeas
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hvol : volume (c • U) ^ (((j : ℝ) - k) / d) =
      ENNReal.ofReal (c ^ ((j : ℝ) - k)) * volume U ^ (((j : ℝ) - k) / d) := by
    rw [lemma322_volume_smul_set hc, ENNReal.mul_rpow_of_ne_zero
      (ENNReal.ofReal_pos.2 (pow_pos hc d)).ne' hU, ENNReal.ofReal_rpow_of_pos (pow_pos hc d),
      ← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_div_cancel₀ _ hd']
  have hreal : c ^ ((j : ℝ) - k) * c⁻¹ ^ j = c ^ (-(k : ℝ)) := by
    have := hc.ne'
    rw [Real.rpow_sub hc, Real.rpow_neg hc.le, Real.rpow_natCast, Real.rpow_natCast, inv_pow]
    field_simp
  rw [hD, h2, hvol, Real.enorm_eq_ofReal (by positivity), ← hreal,
    ENNReal.ofReal_mul (by positivity)]
  ring

private theorem sobolevTestNormK_const_smul (k : ℕ) (q : ℝ≥0∞) (U : Set (Vec d))
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {a : ℝ} (ha : 0 ≤ a) :
    sobolevTestNormK k q U (a • φ) = ENNReal.ofReal a * sobolevTestNormK k q U φ := by
  unfold sobolevTestNormK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : (fun x => ‖iteratedFDeriv ℝ j (a • φ) x‖) = a • fun x => ‖iteratedFDeriv ℝ j φ x‖ := by
    funext x
    rw [iteratedFDeriv_const_smul_apply ((lemma322_contDiff_nat hφ j).contDiffAt), norm_smul,
      Real.norm_of_nonneg ha, Pi.smul_apply, smul_eq_mul]
  rw [hD]
  simp only [PDE.eLpMeanNormOn, eLpNorm_const_smul, Real.enorm_eq_ofReal ha]
  ring

/-- The pairing bound: `|⨍_U f φ| ≤ c ‖f‖_{W̲^{-k,p}(U)}` when `‖φ‖_{W̲^{k,p'}(U)} ≤ c`. -/
theorem ofReal_abs_average_le_of_sobolevTestNormK_le {k : ℕ} {p : ℝ≥0∞} {U : Set (Vec d)}
    {f φ : Vec d → ℝ} (hφ : IsSpatialTest U φ) {c : ℝ} (hc : 0 < c)
    (hN : sobolevTestNormK k p.conjExponent U φ ≤ ENNReal.ofReal c) :
    ENNReal.ofReal |⨍ x in U, f x * φ x| ≤ ENNReal.ofReal c * negativeSobolevNormK k p U f := by
  have htest : IsSpatialTest U (c⁻¹ • φ) :=
    ⟨hφ.1.const_smul c⁻¹, hφ.2.1.mono (Function.support_const_smul_subset c⁻¹ φ),
      (closure_mono (Function.support_const_smul_subset c⁻¹ φ)).trans hφ.2.2⟩
  have hnorm : sobolevTestNormK k p.conjExponent U (c⁻¹ • φ) ≤ 1 := by
    rw [sobolevTestNormK_const_smul _ _ _ hφ.1 (inv_nonneg.2 hc.le)]
    calc ENNReal.ofReal c⁻¹ * sobolevTestNormK k p.conjExponent U φ ≤
          ENNReal.ofReal c⁻¹ * ENNReal.ofReal c := mul_le_mul_right hN _
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne',
            ENNReal.ofReal_one]
  have hle : ENNReal.ofReal |⨍ x in U, f x * (c⁻¹ • φ) x ∂volume| ≤
      negativeSobolevNormK k p U f :=
    le_iSup (fun φ : {φ : Vec d → ℝ // IsSpatialTest U φ ∧
        sobolevTestNormK k p.conjExponent U φ ≤ 1} =>
      ENNReal.ofReal |⨍ x in U, f x * φ.1 x ∂volume|) ⟨c⁻¹ • φ, htest, hnorm⟩
  have hint : ∫ x in U, f x * (c⁻¹ • φ) x = c⁻¹ * ∫ x in U, f x * φ x := by
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have havg : (⨍ x in U, f x * (c⁻¹ • φ) x ∂volume) = c⁻¹ * ⨍ x in U, f x * φ x ∂volume := by
    rw [setAverage_eq, setAverage_eq, hint, smul_eq_mul, smul_eq_mul]
    ring
  rw [havg, abs_mul, abs_of_pos (inv_pos.2 hc), ENNReal.ofReal_mul (inv_nonneg.2 hc.le)] at hle
  calc ENNReal.ofReal |⨍ x in U, f x * φ x| =
        ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal |⨍ x in U, f x * φ x|) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ _ := mul_le_mul_right hle _

/-! ### Localization by a cutoff (the Leibniz step) -/

namespace Lemma322

/-- `|B|^{-1/q} ‖1_R h‖_{L^q(B)} ≤ ‖h‖_{L̲^q(R)}` for `R` of volume at most `|B|`. -/
theorem inv_rpow_mul_eLpNorm_indicator_le {q : ℝ≥0∞} {B R : Set (Vec d)}
    (hR : MeasurableSet R) (hRB : volume R ≤ volume B) (hRt : volume R ≠ ⊤) (h : Vec d → ℝ) :
    (volume B)⁻¹ ^ (1 / q).toReal * eLpNorm (R.indicator h) q (volume.restrict B) ≤
      PDE.eLpMeanNormOn R q h := by
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hRt)]
  refine mul_le_mul' ?_ ?_
  · exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 hRB) ENNReal.toReal_nonneg
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_indicator_eq_eLpNorm_restrict hR).le

end Lemma322

private theorem eLpMeanNormOn_le_sobolevTestNormK {k i : ℕ} (hik : i ≤ k) (q : ℝ≥0∞)
    {R : Set (Vec d)} (hR0 : volume R ≠ 0) (hRt : volume R ≠ ⊤) (g : Vec d → ℝ) :
    PDE.eLpMeanNormOn R q (fun x => ‖iteratedFDeriv ℝ i g x‖) ≤
      volume R ^ (((k : ℝ) - i) / d) * sobolevTestNormK k q R g := by
  have hterm : volume R ^ (((i : ℝ) - k) / d) *
      PDE.eLpMeanNormOn R q (fun x => ‖iteratedFDeriv ℝ i g x‖) ≤ sobolevTestNormK k q R g :=
    Finset.single_le_sum (f := fun j : ℕ => volume R ^ (((j : ℝ) - k) / d) *
      PDE.eLpMeanNormOn R q (fun x => ‖iteratedFDeriv ℝ j g x‖)) (fun _ _ => by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hik))
  calc PDE.eLpMeanNormOn R q (fun x => ‖iteratedFDeriv ℝ i g x‖) =
        volume R ^ (((k : ℝ) - i) / d) * (volume R ^ (((i : ℝ) - k) / d) *
          PDE.eLpMeanNormOn R q (fun x => ‖iteratedFDeriv ℝ i g x‖)) := by
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ hR0 hRt, ← add_div,
          show ((k : ℝ) - i) + ((i : ℝ) - k) = 0 by ring, zero_div, ENNReal.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_right hterm _

/-- The constant of the localization lemma. -/
private def locConst (d k : ℕ) (M : ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1),
    ENNReal.ofReal ((j.choose i : ℝ) * M) * (volume (ball (0 : Vec d) 1) ^ (((j : ℝ) - k) / d) *
      volume (ball (0 : Vec d) 1) ^ (((k : ℝ) - i) / d))

private theorem locConst_ne_top (d k : ℕ) (M : ℝ) : locConst d k M ≠ ⊤ := by
  obtain ⟨h0, ht⟩ := volume_ball_ne (d := d) one_pos
  unfold locConst
  refine ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun i _ => ?_
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (rpow_ne_top' h0 ht _) (rpow_ne_top' h0 ht _))

/-- Leibniz localization: if `χ` lives on `⋃ R_l ⊆ B₁`, then on `B_τ`, `τ ≥ 1`,
`‖g χ‖_{W̲^{k,q}(B_τ)} ≤ C ∑_l ‖g‖_{W̲^{k,q}(R_l)}`. -/
private theorem sobolevTestNormK_mul_le {k : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {χ g : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ M) {n : ℕ} {R : Fin n → Set (Vec d)}
    (hRm : ∀ l, MeasurableSet (R l)) (hR1 : ∀ l, R l ⊆ ball 0 1)
    (hR0 : ∀ l, volume (R l) ≠ 0) (hχR : tsupport χ ⊆ ⋃ l, R l) {τ : ℝ} (hτ : 1 ≤ τ) :
    sobolevTestNormK k q (ball 0 τ) (fun x => g x * χ x) ≤
      locConst d k M * ∑ l, sobolevTestNormK k q (R l) g := by
  set B := ball (0 : Vec d) τ
  set ω := volume (ball (0 : Vec d) 1)
  have hB1 : ball (0 : Vec d) 1 ⊆ B := lemma322_ball_subset_ball hτ
  have hBt : volume B ≠ ⊤ := (volume_ball_ne (by linarith)).2
  have hRt : ∀ l, volume (R l) ≠ ⊤ := fun l =>
    ne_top_of_le_ne_top (volume_ball_ne one_pos).2 (measure_mono (hR1 l))
  have hRB : ∀ l, volume (R l) ≤ volume B := fun l => measure_mono ((hR1 l).trans hB1)
  have hωB : ω ≤ volume B := measure_mono hB1
  have hnn : ∀ (i : ℕ) (l : Fin n) (x : Vec d),
      0 ≤ (R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖) x :=
    fun _ _ _ => indicator_nonneg (fun _ _ => norm_nonneg _) _
  have hpt : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun y => g y * χ y) x‖ ≤
      ∑ i ∈ Finset.range (j + 1), ∑ l, ((j.choose i : ℝ) * M) *
        (R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖) x := by
    intro j hj x
    refine (norm_iteratedFDeriv_mul_le hg hχ x (by exact_mod_cast le_top)).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    have hij : j - i ≤ k := by omega
    by_cases hx : x ∈ ⋃ l, R l
    · obtain ⟨l0, hl0⟩ := mem_iUnion.1 hx
      calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (j - i) χ x‖ ≤
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * M := by
            gcongr
            exact hM _ hij x
        _ = ((j.choose i : ℝ) * M) * (R l0).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖) x := by
            rw [indicator_of_mem hl0]
            ring
        _ ≤ _ := Finset.single_le_sum (f := fun l => ((j.choose i : ℝ) * M) *
              (R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖) x)
            (fun l _ => mul_nonneg (by positivity) (hnn i l x)) (Finset.mem_univ l0)
    · have h0 : iteratedFDeriv ℝ (j - i) χ x = 0 := by
        by_contra hne
        exact hx (hχR (support_iteratedFDeriv_subset (j - i) hne))
      rw [h0, norm_zero, mul_zero]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (hnn i l x)
  -- the bound of each term
  have hterm : ∀ j ∈ Finset.range (k + 1),
      volume B ^ (((j : ℝ) - k) / d) *
          PDE.eLpMeanNormOn B q (fun x => ‖iteratedFDeriv ℝ j (fun y => g y * χ y) x‖) ≤
        (∑ i ∈ Finset.range (j + 1), ENNReal.ofReal ((j.choose i : ℝ) * M) *
          (ω ^ (((j : ℝ) - k) / d) * ω ^ (((k : ℝ) - i) / d))) *
            ∑ l, sobolevTestNormK k q (R l) g := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hmeas : ∀ i l, AEStronglyMeasurable (fun x => ((j.choose i : ℝ) * M) *
        (R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖) x) (volume.restrict B) :=
      fun i l => ((continuous_normD hg i).aestronglyMeasurable.indicator (hRm l)).const_mul _
    have hsum : eLpNorm (fun x => ‖iteratedFDeriv ℝ j (fun y => g y * χ y) x‖) q
        (volume.restrict B) ≤ ∑ i ∈ Finset.range (j + 1), ∑ l,
          ENNReal.ofReal ((j.choose i : ℝ) * M) *
            eLpNorm ((R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖)) q
              (volume.restrict B) := by
      calc _ ≤ eLpNorm (fun x => ∑ i ∈ Finset.range (j + 1), ∑ l, ((j.choose i : ℝ) * M) *
            (R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖) x) q (volume.restrict B) := by
            refine eLpNorm_mono_real ((continuous_normD ?_ j).aestronglyMeasurable) ?_
            · exact hg.mul hχ
            · intro x
              rw [norm_norm]
              exact hpt j hjk x
        _ ≤ ∑ i ∈ Finset.range (j + 1), eLpNorm (fun x => ∑ l, ((j.choose i : ℝ) * M) *
            (R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖) x) q (volume.restrict B) := by
            rw [← Finset.sum_fn]
            exact eLpNorm_sum_le hq
        _ ≤ _ := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc _ ≤ ∑ l, eLpNorm (fun x => ((j.choose i : ℝ) * M) *
                  (R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖) x) q
                    (volume.restrict B) := by
                  rw [← Finset.sum_fn]
                  exact eLpNorm_sum_le hq
              _ = _ := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  have := eLpNorm_const_smul ((j.choose i : ℝ) * M)
                    ((R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖)) q (volume.restrict B)
                  rw [Real.enorm_eq_ofReal (by positivity)] at this
                  exact this
    have hmean := PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hBt) q
      (fun x => ‖iteratedFDeriv ℝ j (fun y => g y * χ y) x‖)
    have hj0 : ((j : ℝ) - k) / d ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by have : (j : ℝ) ≤ k := Nat.cast_le.2 hjk; linarith)
        (Nat.cast_nonneg d)
    calc volume B ^ (((j : ℝ) - k) / d) *
          PDE.eLpMeanNormOn B q (fun x => ‖iteratedFDeriv ℝ j (fun y => g y * χ y) x‖) ≤
        ω ^ (((j : ℝ) - k) / d) * ((volume B)⁻¹ ^ (1 / q).toReal *
          ∑ i ∈ Finset.range (j + 1), ∑ l, ENNReal.ofReal ((j.choose i : ℝ) * M) *
            eLpNorm ((R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖)) q
              (volume.restrict B)) := by
          rw [hmean]
          exact mul_le_mul' (rpow_le_rpow_of_nonpos' hj0 hωB) (mul_le_mul_right hsum _)
      _ = ω ^ (((j : ℝ) - k) / d) * ∑ i ∈ Finset.range (j + 1), ∑ l,
            ENNReal.ofReal ((j.choose i : ℝ) * M) * ((volume B)⁻¹ ^ (1 / q).toReal *
              eLpNorm ((R l).indicator (fun y => ‖iteratedFDeriv ℝ i g y‖)) q
                (volume.restrict B)) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          ring
      _ ≤ ω ^ (((j : ℝ) - k) / d) * ∑ i ∈ Finset.range (j + 1), ∑ l,
            ENNReal.ofReal ((j.choose i : ℝ) * M) *
              (ω ^ (((k : ℝ) - i) / d) * sobolevTestNormK k q (R l) g) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l _ =>
            mul_le_mul_right ?_ _) _
          have hik : i ≤ k := by
            have := Finset.mem_range.1 hi
            omega
          calc _ ≤ PDE.eLpMeanNormOn (R l) q (fun y => ‖iteratedFDeriv ℝ i g y‖) :=
                inv_rpow_mul_eLpNorm_indicator_le (hRm l) (hRB l) (hRt l) _
            _ ≤ volume (R l) ^ (((k : ℝ) - i) / d) * sobolevTestNormK k q (R l) g :=
                eLpMeanNormOn_le_sobolevTestNormK hik q (hR0 l) (hRt l) g
            _ ≤ _ := mul_le_mul_left (ENNReal.rpow_le_rpow (measure_mono (hR1 l))
                (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hik)) (Nat.cast_nonneg d))) _
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
          ring
  calc sobolevTestNormK k q B (fun x => g x * χ x) ≤ ∑ j ∈ Finset.range (k + 1),
        (∑ i ∈ Finset.range (j + 1), ENNReal.ofReal ((j.choose i : ℝ) * M) *
          (ω ^ (((j : ℝ) - k) / d) * ω ^ (((k : ℝ) - i) / d))) *
            ∑ l, sobolevTestNormK k q (R l) g := Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-! ### The unit sphere and the shell `B₂ ∖ B₁` -/

namespace Lemma322

/-- The unit sphere is a null set. -/
theorem volume_unitSphere :
    volume {x : Vec d | euclideanNorm x = 1} = 0 := by
  set S := {x : Vec d | euclideanNorm x = 1}
  obtain ⟨h0, ht⟩ := volume_ball_ne (d := d) one_pos
  set ω := volume (ball (0 : Vec d) 1)
  have hb : ∀ ε : ℝ, 0 < ε → volume S ≤ ENNReal.ofReal ((1 + ε) ^ d - 1) * ω := by
    intro ε hε
    have hsub : S ⊆ ball 0 (1 + ε) \ ball 0 1 := fun x hx => by
      have hx' : euclideanNorm x = 1 := hx
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff', hx']
        linarith
      · rw [mem_ball_zero_iff', hx']
        exact lt_irrefl 1
    have hvol : volume (ball (0 : Vec d) (1 + ε)) = ENNReal.ofReal ((1 + ε) ^ d) * ω := by
      rw [← lemma322_volume_smul_set (by linarith), smul_ball_zero (by linarith), mul_one]
    calc volume S ≤ volume (ball (0 : Vec d) (1 + ε) \ ball 0 1) := measure_mono hsub
      _ = ENNReal.ofReal ((1 + ε) ^ d) * ω - ω := by
          rw [measure_sdiff (lemma322_ball_subset_ball (by linarith))
            (measurableSet_ball' _ _).nullMeasurableSet ht, hvol]
      _ = ENNReal.ofReal ((1 + ε) ^ d - 1) * ω := by
          rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one,
            ENNReal.sub_mul (fun _ _ => ht), one_mul]
  have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ d - 1) * ω) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ d - 1)) (𝓝 0)
        (𝓝 (ENNReal.ofReal ((1 + 0) ^ d - 1))) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop :
        Continuous fun ε : ℝ => (1 + ε) ^ d - 1)).tendsto 0
    have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ d - 1) * ω) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ((1 + 0) ^ d - 1) * ω)) :=
      ENNReal.Tendsto.mul_const (h1.mono_left nhdsWithin_le_nhds) (Or.inr ht)
    simpa using h2
  exact le_antisymm
    (ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => hb ε hε)) (by simp)

end Lemma322

namespace Lemma322

/-- The `j`-th term of the constant of the limit `t ↓ 1` at the shell `B₂ ∖ B₁`. -/
def limTerm (d k j : ℕ) : ℝ≥0∞ :=
  volume (ball (0 : Vec d) (2 * 1) \ ball 0 1) ^ (((j : ℝ) - k) / d) *
    ((1 + (volume (ball (0 : Vec d) (2 * 1) \ ball 0 1))⁻¹ * volume (ball (0 : Vec d) 4)) *
      volume (ball (0 : Vec d) 4) ^ (((k : ℝ) - j) / d))

/-- Each term of the constant of the limit `t ↓ 1` is finite. -/
theorem limTerm_ne_top (hd : 1 ≤ d) (k j : ℕ) : limTerm d k j ≠ ⊤ := by
  have hS0 := volume_shell_ne (d := d) hd one_pos
  have hSt := volume_shell_ne_top (d := d) 1
  have h4 := volume_ball_ne (d := d) (show (0 : ℝ) < 4 by norm_num)
  refine ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top ?_ ?_)
  · exact rpow_ne_top' hS0 hSt _
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hS0) h4.2⟩
  · exact rpow_ne_top' h4.1 h4.2 _

/-- The shell `t = 1` from the shells `t ∈ (1, 2]`, one term (a fill of the printed proof, by
the limit `t ↓ 1`; the hypothesis (3.104) has `t > 1`): if
`‖h‖_{L̲^q(B_{2t} ∖ B_t)} ≤ |B_{2t} ∖ B_t|^{(k-j)/d} L` for `t ∈ (1, 2]`, then
`|B₂ ∖ B₁|^{(j-k)/d} ‖h‖_{L̲^q(B₂ ∖ B₁)} ≤ limTerm d k j L`. -/
theorem eLpMeanNormOn_shell_one_le (hd : 1 ≤ d) {k j : ℕ} (hjk : j ≤ k) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict (ball (0 : Vec d) (2 * 1) \ ball 0 1)))
    {L : ℝ≥0∞} (hL : ∀ t : ℝ, 1 < t → t ≤ 2 → PDE.eLpMeanNormOn (ball 0 (2 * t) \ ball 0 t) q h ≤
      volume (ball (0 : Vec d) (2 * t) \ ball 0 t) ^ (((k : ℝ) - j) / d) * L) :
    volume (ball (0 : Vec d) (2 * 1) \ ball 0 1) ^ (((j : ℝ) - k) / d) *
      PDE.eLpMeanNormOn (ball 0 (2 * 1) \ ball 0 1) q h ≤ limTerm d k j * L := by
  set S1 := ball (0 : Vec d) (2 * 1) \ ball 0 1
  set B4 := ball (0 : Vec d) 4
  have hSt := volume_shell_ne_top (d := d) 1
  set s := (1 / q).toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hs1 : s ≤ 1 := toReal_one_div_le_one hq
  set Y := volume B4 ^ s * (volume B4 ^ (((k : ℝ) - j) / d) * L)
  have hshell : ∀ t : ℝ, 1 < t → t ≤ 2 →
      eLpNorm h q (volume.restrict (ball 0 (2 * t) \ ball 0 t)) ≤ Y := by
    intro t ht1 ht2
    have hsub : ball (0 : Vec d) (2 * t) \ ball 0 t ⊆ B4 :=
      sdiff_subset.trans (lemma322_ball_subset_ball (by linarith))
    have hS0' := volume_shell_ne (d := d) hd (by linarith : (0 : ℝ) < t)
    have hSt' := volume_shell_ne_top (d := d) t
    calc eLpNorm h q (volume.restrict (ball 0 (2 * t) \ ball 0 t)) =
          volume (ball (0 : Vec d) (2 * t) \ ball 0 t) ^ s *
            PDE.eLpMeanNormOn (ball 0 (2 * t) \ ball 0 t) q h :=
          PDE.eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn (pos_iff_ne_zero.2 hS0')
            (lt_top_iff_ne_top.2 hSt') q h
      _ ≤ volume B4 ^ s * (volume (ball (0 : Vec d) (2 * t) \ ball 0 t) ^ (((k : ℝ) - j) / d) *
            L) := mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono hsub) hs0) (hL t ht1 ht2)
      _ ≤ Y := by
          exact mul_le_mul_right (mul_le_mul_left (ENNReal.rpow_le_rpow (measure_mono hsub)
            (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hjk)) (Nat.cast_nonneg d))) _) _
  have hS1 : eLpNorm h q (volume.restrict S1) ≤ Y := by
    set t : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 2)
    have ht1 : ∀ n, 1 < t n := fun n => by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      simp only [t]
      linarith
    have ht2 : ∀ n, t n ≤ 2 := fun n => by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      simp only [t]
      linarith
    set F : ℕ → Vec d → ℝ := fun n => (ball (0 : Vec d) 2 \ ball 0 (t n)).indicator h
    have hmeasF : ∀ n, AEStronglyMeasurable (F n) (volume.restrict S1) := fun n =>
      hh.indicator ((measurableSet_ball' _ _).diff (measurableSet_ball' _ _))
    have hlim : ∀ᵐ x ∂(volume.restrict S1), Tendsto (fun n => F n x) atTop (𝓝 (h x)) := by
      have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ {x : Vec d | euclideanNorm x = 1} :=
        measure_eq_zero_iff_ae_notMem.1 (volume_unitSphere (d := d))
      refine (ae_restrict_iff' (measurableSet_shell 1)).2 (hae.mono fun x hx hxS => ?_)
      have hx2 : euclideanNorm x < 2 := by
        have := hxS.1
        rw [mem_ball_zero_iff'] at this
        linarith
      have hx1 : 1 < euclideanNorm x := by
        have h1 : ¬ euclideanNorm x < 1 := by
          have := hxS.2
          rwa [mem_ball_zero_iff'] at this
        exact lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hx)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (euclideanNorm x - 1))
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
      have hpos : 0 < euclideanNorm x - 1 := by linarith
      rw [div_lt_iff₀ hpos] at hN
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      have hlt : t n < euclideanNorm x := by
        have : 1 / ((n : ℝ) + 2) < euclideanNorm x - 1 := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        simp only [t]
        linarith
      symm
      refine indicator_of_mem (show x ∈ ball (0 : Vec d) 2 \ ball 0 (t n) from ⟨?_, ?_⟩) h
      · rw [mem_ball_zero_iff']
        exact hx2
      · rw [mem_ball_zero_iff']
        exact not_lt.2 hlt.le
    have hbd : ∀ n, eLpNorm (F n) q (volume.restrict S1) ≤ Y := fun n =>
      calc eLpNorm (F n) q (volume.restrict S1) ≤ eLpNorm (F n) q volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm h q (volume.restrict (ball (0 : Vec d) 2 \ ball 0 (t n))) :=
            eLpNorm_indicator_eq_eLpNorm_restrict
              ((measurableSet_ball' _ _).diff (measurableSet_ball' _ _))
        _ ≤ eLpNorm h q (volume.restrict (ball (0 : Vec d) (2 * t n) \ ball 0 (t n))) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono
              (sdiff_subset_sdiff_left (lemma322_ball_subset_ball (by linarith [ht1 n]))) le_rfl)
        _ ≤ Y := hshell _ (ht1 n) (ht2 n)
    calc eLpNorm h q (volume.restrict S1) ≤
          atTop.liminf fun n => eLpNorm (F n) q (volume.restrict S1) :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm hmeasF h hh hlim
      _ ≤ Y := liminf_le_of_frequently_le' (Frequently.of_forall hbd)
  have hmean : PDE.eLpMeanNormOn S1 q h ≤
      (1 + (volume S1)⁻¹ * volume B4) * volume B4 ^ (((k : ℝ) - j) / d) * L := by
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hSt)]
    calc (volume S1)⁻¹ ^ s * PDE.eLpNormOn S1 q h ≤ (volume S1)⁻¹ ^ s * Y := by
          exact mul_le_mul_right hS1 _
      _ = ((volume S1)⁻¹ * volume B4) ^ s * (volume B4 ^ (((k : ℝ) - j) / d) * L) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0]
          ring
      _ ≤ (1 + (volume S1)⁻¹ * volume B4) * (volume B4 ^ (((k : ℝ) - j) / d) * L) := by
          exact mul_le_mul_left (rpow_le_one_add hs0 hs1) _
      _ = _ := by ring
  calc _ ≤ volume S1 ^ (((j : ℝ) - k) / d) * ((1 + (volume S1)⁻¹ * volume B4) *
        volume B4 ^ (((k : ℝ) - j) / d) * L) := mul_le_mul_right hmean _
    _ = _ := by unfold limTerm; ring

end Lemma322

/-- The constant of the limit `t ↓ 1` at the shell `B₂ ∖ B₁`. -/
private def limConst (d k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), limTerm d k j

private theorem limConst_ne_top (hd : 1 ≤ d) (k : ℕ) : limConst d k ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun j _ => limTerm_ne_top hd k j

/-- The shell `t = 1` from the shells `t ∈ (1, 2]` (the hypothesis (3.104) has `t > 1`): a fill
of the printed proof, by the limit `t ↓ 1`. -/
private theorem sobolevTestNormK_shell_one_le (hd : 1 ≤ d) {k : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {L : ℝ≥0∞}
    (hL : ∀ t : ℝ, 1 < t → t ≤ 2 → sobolevTestNormK k q (ball 0 (2 * t) \ ball 0 t) g ≤ L) :
    sobolevTestNormK k q (ball 0 (2 * 1) \ ball 0 1) g ≤ limConst d k * L := by
  unfold sobolevTestNormK
  rw [limConst, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine eLpMeanNormOn_shell_one_le hd hjk hq (continuous_normD hg j).aestronglyMeasurable
    fun t ht1 ht2 => ?_
  have hS0' := volume_shell_ne (d := d) hd (by linarith : (0 : ℝ) < t)
  have hSt' := volume_shell_ne_top (d := d) t
  exact (eLpMeanNormOn_le_sobolevTestNormK hjk q hS0' hSt' g).trans
    (mul_le_mul_right (hL t ht1 ht2) _)


/-! ### The cutoffs `η₀` and `η₀ - η₀(2 ·)` -/

namespace Lemma322

/-- `x ↦ |x|²` is smooth. -/
theorem contDiff_euclideanSq' : ContDiff ℝ (⊤ : ℕ∞) (euclideanSq : Vec d → ℝ) := by
  unfold euclideanSq dot
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

/-- `0 ≤ |x|²`. -/
theorem sq_nonneg_vec (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- `x ∈ B_ρ ↔ |x|² < ρ²` for `ρ > 0`. -/
theorem mem_ball_iff_sq {x : Vec d} {ρ : ℝ} (hρ : 0 < ρ) :
    x ∈ ball (0 : Vec d) ρ ↔ euclideanSq x < ρ ^ 2 := by
  rw [mem_ball_zero_iff', euclideanNorm, Real.sqrt_lt' hρ]

/-- The cutoff `η₀`: `1` on `B_{1/2}`, `0` off `{|x|² < 3/4}`. -/
def cutoff0 (x : Vec d) : ℝ := Real.smoothTransition (3 - 4 * euclideanSq x)

/-- The dyadic difference `η₀ - η₀(2 ·)`, living on `{1/4 ≤ |x| < 1}`. -/
def shellCutoff (x : Vec d) : ℝ := cutoff0 x - cutoff0 ((2 : ℝ) • x)

/-- `η₀` is smooth. -/
theorem contDiff_cutoff0 : ContDiff ℝ (⊤ : ℕ∞) (cutoff0 : Vec d → ℝ) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_euclideanSq'))

/-- `η₀ - η₀(2 ·)` is smooth. -/
theorem contDiff_shellCutoff : ContDiff ℝ (⊤ : ℕ∞) (shellCutoff : Vec d → ℝ) :=
  contDiff_cutoff0.sub (contDiff_cutoff0.comp (contDiff_const_smul _))

/-- `0 ≤ η₀ ≤ 1`. -/
theorem cutoff0_mem (x : Vec d) : 0 ≤ cutoff0 x ∧ cutoff0 x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- `η₀ = 1` on `{|x|² ≤ 1/4}`. -/
theorem cutoff0_eq_one {x : Vec d} (hx : euclideanSq x ≤ 1 / 4) : cutoff0 x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `η₀ = 0` off `{|x|² < 3/4}`. -/
theorem cutoff0_eq_zero {x : Vec d} (hx : 3 / 4 ≤ euclideanSq x) : cutoff0 x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `|η₀ - η₀(2 ·)| ≤ 1`. -/
theorem abs_shellCutoff_le (x : Vec d) : |shellCutoff x| ≤ 1 := by
  have h1 := cutoff0_mem x
  have h2 := cutoff0_mem ((2 : ℝ) • x)
  rw [shellCutoff, abs_sub_le_iff]
  constructor <;> linarith

/-- `η₀ - η₀(2 ·) = 0` off `{|x|² < 3/4}`. -/
theorem shellCutoff_eq_zero_out {x : Vec d} (hx : 3 / 4 ≤ euclideanSq x) :
    shellCutoff x = 0 := by
  have h2 : 3 / 4 ≤ euclideanSq ((2 : ℝ) • x) := by
    rw [euclideanSq_smul]
    nlinarith [sq_nonneg_vec x]
  rw [shellCutoff, cutoff0_eq_zero hx, cutoff0_eq_zero h2, sub_zero]

/-- `η₀ - η₀(2 ·) = 0` on `{|x|² ≤ 1/16}`. -/
theorem shellCutoff_eq_zero_in {x : Vec d} (hx : euclideanSq x ≤ 1 / 16) :
    shellCutoff x = 0 := by
  have h2 : euclideanSq ((2 : ℝ) • x) ≤ 1 / 4 := by
    rw [euclideanSq_smul]
    linarith
  rw [shellCutoff, cutoff0_eq_one (by linarith), cutoff0_eq_one h2, sub_self]

/-- A function vanishing off `{|x|² < 3/4}` has compact support. -/
theorem hasCompactSupport_of_sq {χ : Vec d → ℝ}
    (h : ∀ x, 3 / 4 ≤ euclideanSq x → χ x = 0) : HasCompactSupport χ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) 1) fun x hx => h x ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  rw [Real.norm_eq_abs] at hi
  have h1 : x i * x i ≤ euclideanSq x := Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  nlinarith [abs_mul_abs_self (x i)]

/-- The support of a function vanishing off `{a < |x|² < 3/4}` lies in `{a ≤ |x|² ≤ 3/4}`. -/
theorem tsupport_subset_sq {χ : Vec d → ℝ} {a : ℝ}
    (h0 : ∀ x, 3 / 4 ≤ euclideanSq x → χ x = 0) (h1 : ∀ x, euclideanSq x ≤ a → χ x = 0) :
    tsupport χ ⊆ {x | a ≤ euclideanSq x ∧ euclideanSq x ≤ 3 / 4} := by
  have hcont := contDiff_euclideanSq' (d := d) |>.continuous
  refine closure_minimal (fun x hx => ⟨?_, ?_⟩) ?_
  · by_contra hc
    exact hx (h1 x (not_le.1 hc).le)
  · by_contra hc
    exact hx (h0 x (not_le.1 hc).le)
  · exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- A smooth compactly supported `χ` has `|∇^j χ| ≤ M` for `j ≤ k`. -/
theorem exists_iteratedFDeriv_bound {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ M := by
  have hb : ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ C := fun j =>
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv j)
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := hb 0
    exact ⟨max C 0, le_max_right _ _, fun j hj x => by
      obtain rfl : j = 0 := by omega
      exact (hC x).trans (le_max_left _ _)⟩
  | succ k ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    obtain ⟨C, hC⟩ := hb (k + 1)
    refine ⟨max M C, hM0.trans (le_max_left _ _), fun j hj x => ?_⟩
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact (hM j (by omega) x).trans (le_max_left _ _)
    · obtain rfl : j = k + 1 := by omega
      exact (hC x).trans (le_max_right _ _)

/-! ### One dyadic piece -/

/-- `c⁻¹ B_{cρ} = B_ρ`. -/
theorem inv_smul_ball {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    c⁻¹ • ball (0 : Vec d) (c * ρ) = ball 0 ρ := by
  rw [smul_ball_zero (inv_pos.2 hc), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- `c⁻¹ (B_{2cσ} ∖ B_{cσ}) = B_{2σ} ∖ B_σ`. -/
theorem inv_smul_shell {c : ℝ} (hc : 0 < c) (σ : ℝ) :
    c⁻¹ • (ball (0 : Vec d) (2 * (c * σ)) \ ball 0 (c * σ)) = ball 0 (2 * σ) \ ball 0 σ := by
  rw [Set.smul_set_sdiff₀ (inv_ne_zero hc.ne'), inv_smul_ball hc,
    show 2 * (c * σ) = c * (2 * σ) by ring, inv_smul_ball hc]

end Lemma322

/-- `‖ψ(c ·)‖_{W̲^{k,q}(U)} = c^k ‖ψ‖_{W̲^{k,q}(cU)}` on balls and shells. -/
private theorem sobolevTestNormK_comp_smul (hd : 1 ≤ d) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {c : ℝ} (hc : 0 < c) (k : ℕ) (q : ℝ≥0∞) {U V : Set (Vec d)}
    (hUV : c⁻¹ • V = U) (hV : volume V ≠ 0) :
    sobolevTestNormK k q U (fun y => ψ (c • y)) =
      ENNReal.ofReal (c ^ (k : ℝ)) * sobolevTestNormK k q V ψ := by
  have h := sobolevTestNormK_comp_inv_smul hd hψ (inv_pos.2 hc) k q hV
  rw [hUV, Real.rpow_neg (inv_nonneg.2 hc.le), Real.inv_rpow hc.le, inv_inv] at h
  simpa only [inv_inv] using h

private theorem integrable_mul_cutoff {T η : Vec d → ℝ} (hT : Integrable T)
    (hη : Continuous η) (hb : ∀ x, |η x| ≤ 1) : Integrable (fun x => T x * η x) :=
  hT.mul_bdd hη.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- One piece: `|∫ f r^{-d} ψ(·/r) ζ(·/(cr))| ≤ t^d |B₁| (cr)^{-k} B ‖f‖_{W̲^{-k,p}(B_{tr})}` for
`t ≥ c`, when `‖ψ(c ·) ζ‖_{W̲^{k,p'}(B_{t/c})} ≤ B`. -/
private theorem piece_le (hd : 1 ≤ d) {k : ℕ} {p : ℝ≥0∞} {ζ ψ f : Vec d → ℝ}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hζs : HasCompactSupport ζ)
    (hζ1 : tsupport ζ ⊆ ball 0 1) {c r t Bd : ℝ} (hc : 0 < c) (hr : 0 < r) (hct : c ≤ t)
    (hBd : 0 < Bd) (hN : sobolevTestNormK k p.conjExponent (ball 0 (t / c))
      (fun y => ψ (c • y) * ζ y) ≤ ENNReal.ofReal Bd) :
    ENNReal.ofReal |∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x)) * ζ ((c * r)⁻¹ • x)| ≤
      ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1) * ((c * r) ^ (-(k : ℝ)) * Bd)) *
        negativeSobolevNormK k p (ball 0 (t * r)) f := by
  have hcr : 0 < c * r := mul_pos hc hr
  have ht : 0 < t := hc.trans_le hct
  set g : Vec d → ℝ := fun y => ψ (c • y) * ζ y with hgdef
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := (hψ.comp (contDiff_const_smul c)).mul hζ
  set Φ : Vec d → ℝ := fun x => g ((c * r)⁻¹ • x) with hΦdef
  have hΦ : ∀ x, Φ x = ψ (r⁻¹ • x) * ζ ((c * r)⁻¹ • x) := fun x => by
    have := hc.ne'
    have := hr.ne'
    simp only [Φ, g, smul_smul]
    rw [show c * (c * r)⁻¹ = r⁻¹ by field_simp]
  have hball : ball (0 : Vec d) (t * r) = (c * r) • ball 0 (t / c) := by
    rw [smul_ball_zero hcr]
    congr 1
    field_simp
  have hNΦ : sobolevTestNormK k p.conjExponent (ball 0 (t * r)) Φ ≤
      ENNReal.ofReal ((c * r) ^ (-(k : ℝ)) * Bd) := by
    rw [hball, sobolevTestNormK_comp_inv_smul hd hg hcr k _ (volume_ball_ne (div_pos ht hc)).1,
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hN _
  have hsupp : tsupport Φ ⊆ ball 0 (t * r) := by
    have hK : IsClosed {x : Vec d | (c * r)⁻¹ • x ∈ tsupport ζ} :=
      (isClosed_tsupport ζ).preimage (continuous_const_smul _)
    refine (closure_minimal (fun x hx => ?_) hK).trans fun x hx => ?_
    · by_contra hn
      apply hx
      show Φ x = 0
      rw [hΦ, image_eq_zero_of_notMem_tsupport hn, mul_zero]
    · have h1 := hζ1 hx
      rw [mem_ball_zero_iff', euclideanNorm_smul, abs_of_pos (inv_pos.2 hcr),
        inv_mul_lt_iff₀ hcr, mul_one] at h1
      rw [mem_ball_zero_iff']
      nlinarith
  have htest : IsSpatialTest (ball 0 (t * r)) Φ :=
    ⟨hg.comp (contDiff_const_smul _),
      (hζs.mul_left (f := fun y => ψ (c • y))).comp_smul (inv_ne_zero hcr.ne'), hsupp⟩
  have hpair := ofReal_abs_average_le_of_sobolevTestNormK_le (f := f) htest
    (by positivity) hNΦ
  set B := ball (0 : Vec d) (t * r)
  have hvolr : volume.real B = (t * r) ^ d * volume.real (ball (0 : Vec d) 1) := by
    have hB : B = (t * r) • ball (0 : Vec d) 1 := by
      rw [smul_ball_zero (mul_pos ht hr), mul_one]
    rw [hB, measureReal_def, lemma322_volume_smul_set (mul_pos ht hr), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have hB0 : volume.real B ≠ 0 := (ball_volume_pos_finite d _ (mul_pos ht hr)).ne'
  have hint : ∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x)) * ζ ((c * r)⁻¹ • x) =
      r ^ (-(d : ℝ)) * (volume.real B * ⨍ x in B, f x * Φ x) := by
    have h1 : (fun x => f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x)) * ζ ((c * r)⁻¹ • x)) =
        fun x => r ^ (-(d : ℝ)) * (f x * Φ x) := by
      funext x
      rw [hΦ]
      ring
    have h2 : ∫ x in B, f x * Φ x = ∫ x, f x * Φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h)), mul_zero]
    rw [h1, integral_const_mul, setAverage_eq, smul_eq_mul, h2, ← mul_assoc (volume.real B),
      mul_inv_cancel₀ hB0, one_mul]
  have hrd : r ^ (-(d : ℝ)) * (t * r) ^ d = t ^ d := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, mul_pow]
    field_simp
  rw [hint, hvolr, ← mul_assoc, ← mul_assoc, hrd, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ t ^ d * volume.real (ball (0 : Vec d) 1)),
    ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1)) *
        ENNReal.ofReal |⨍ x in B, f x * Φ x| ≤
      ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1)) *
        (ENNReal.ofReal ((c * r) ^ (-(k : ℝ)) * Bd) * negativeSobolevNormK k p B f) :=
        mul_le_mul_right hpair _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- `P ≤ 2 K ∫_{[a, 2a)} G` from `P/t ≤ K G(t)` on `[a, 2a)`. -/
private theorem le_two_mul_setLIntegral {P K : ℝ≥0∞} (hK : K ≠ ⊤) {a : ℝ} (ha : 0 < a)
    {G : ℝ → ℝ≥0∞} (h : ∀ t ∈ Ico a (2 * a), P * ENNReal.ofReal (1 / t) ≤ K * G t) :
    P ≤ 2 * K * ∫⁻ t in Ico a (2 * a), G t := by
  have hlow : P * ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal a ≤
      ∫⁻ t in Ico a (2 * a), P * ENNReal.ofReal (1 / t) := by
    calc P * ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal a =
          ∫⁻ _ in Ico a (2 * a), P * ENNReal.ofReal (1 / (2 * a)) := by
          rw [setLIntegral_const, Real.volume_Ico, show 2 * a - a = a by ring]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ico fun t ht => by
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
            (one_div_le_one_div_of_le (ha.trans_le ht.1) ht.2.le)) _
  have hup : ∫⁻ t in Ico a (2 * a), P * ENNReal.ofReal (1 / t) ≤
      K * ∫⁻ t in Ico a (2 * a), G t := by
    rw [← lintegral_const_mul' K _ hK]
    exact setLIntegral_mono' measurableSet_Ico h
  have hP : P * ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal a = P * 2⁻¹ := by
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show 1 / (2 * a) * a = 2⁻¹ by field_simp, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  calc P = 2 * (P * 2⁻¹) := by
        rw [mul_comm P, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]
    _ ≤ 2 * (K * ∫⁻ t in Ico a (2 * a), G t) := by
        exact mul_le_mul_right (by rw [← hP]; exact hlow.trans hup) _
    _ = _ := by ring

/-! ### Lemma 3.22 -/

private theorem rpow_neg_le_eight {a t γ : ℝ} (ht : 0 < t) (hta : t ≤ 8 * a) (hγ : 0 ≤ γ) :
    a ^ (-γ) ≤ 8 ^ γ * t ^ (-γ) := by
  have h8 : (t / 8) ^ (-γ) = 8 ^ γ * t ^ (-γ) := by
    rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
      div_inv_eq_mul, mul_comm]
  rw [← h8]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hγ)

private theorem mul_rpow_neg_mul_rpow {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (k : ℕ) :
    (c * r) ^ (-(k : ℝ)) * c ^ (k : ℝ) = r ^ (-(k : ℝ)) := by
  have h : c ^ (-(k : ℝ)) * c ^ (k : ℝ) = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  rw [Real.mul_rpow hc.le hr.le]
  calc c ^ (-(k : ℝ)) * r ^ (-(k : ℝ)) * c ^ (k : ℝ) =
        (c ^ (-(k : ℝ)) * c ^ (k : ℝ)) * r ^ (-(k : ℝ)) := by ring
    _ = _ := by rw [h, one_mul]

private theorem pow_mul_rpow_neg {t β : ℝ} (ht : 0 < t) (k : ℕ) :
    t ^ d * t ^ (-(β + k)) = t ^ ((d : ℝ) - β - k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht]
  congr 1
  ring

private theorem ofReal_mul' {a b : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b) :=
  (ENNReal.ofReal_mul ha).symm

namespace Lemma322

/-- The decomposition (3.105) and the sum over `m` in the proof of Lemma 3.22 (AKM 7230-7262): if
the dyadic pieces `T η₀(·/r)`, `T (η₁ - η₀)(·/r)` and `T (η_{i+2} - η_{i+1})(·/r)` of an
integrable `T` are bounded by `K ∫_{[2^m, 2^{m+1})} G`, then `|∫ T| ≤ K ∫_1^∞ G` (dominated
convergence for `T η_{n+1}(·/r) → T`). -/
theorem ofReal_abs_integral_le_of_dyadic {T : Vec d → ℝ} (hT : Integrable T) {r : ℝ}
    (hr : 0 < r) {K : ℝ≥0∞} {G : ℝ → ℝ≥0∞}
    (h0 : ENNReal.ofReal |∫ x, T x * cutoff0 ((1 * r)⁻¹ • x)| ≤
      K * ∫⁻ t in Ico 1 (2 * 1), G t)
    (h1 : ENNReal.ofReal |∫ x, T x * shellCutoff ((2 * r)⁻¹ • x)| ≤
      K * ∫⁻ t in Ico 2 (2 * 2), G t)
    (hs : ∀ i : ℕ, ENNReal.ofReal |∫ x, T x * shellCutoff ((2 ^ (i + 2) * r)⁻¹ • x)| ≤
      K * ∫⁻ t in Ico (2 ^ (i + 2)) (2 * 2 ^ (i + 2)), G t) :
    ENNReal.ofReal |∫ x, T x| ≤ K * ∫⁻ t in Set.Ioi (1 : ℝ), G t := by
  -- the decomposition (3.105): `η_{n+1} = η₀ + (η₁ - η₀) + ∑_{i<n} (η_{i+2} - η_{i+1})`
  have h21 : (2 : ℝ) * (2 * r)⁻¹ = (1 * r)⁻¹ := by
    rw [one_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  have htel : ∀ n : ℕ, ∀ x : Vec d, cutoff0 ((2 ^ (n + 1) * r)⁻¹ • x) =
      cutoff0 ((1 * r)⁻¹ • x) + shellCutoff ((2 * r)⁻¹ • x) +
        ∑ i ∈ Finset.range n, shellCutoff ((2 ^ (i + 2) * r)⁻¹ • x) := by
    intro n x
    induction n with
    | zero =>
      simp only [zero_add, pow_one, Finset.sum_range_zero, add_zero]
      rw [shellCutoff, smul_smul, h21]
      ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, shellCutoff, smul_smul,
        show (2 : ℝ) * (2 ^ (n + 2) * r)⁻¹ = (2 ^ (n + 1) * r)⁻¹ by
          have := hr.ne'
          rw [pow_succ]
          field_simp,
        show n + 1 + 1 = n + 2 by ring]
      try ring
  have hcont : ∀ a : ℝ, Continuous fun x : Vec d => cutoff0 (a • x) := fun a =>
    contDiff_cutoff0.continuous.comp (continuous_const_smul a)
  have hcontχ : ∀ a : ℝ, Continuous fun x : Vec d => shellCutoff (a • x) := fun a =>
    contDiff_shellCutoff.continuous.comp (continuous_const_smul a)
  have habsη : ∀ y : Vec d, |cutoff0 y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (cutoff0_mem y).1]
    exact (cutoff0_mem y).2
  -- the sum over `m`: the intervals `[2^m, 2^{m+1})` tile `[1, 2^{n+2})`
  have hunion : ∀ n : ℕ, (∫⁻ t in Ico 1 (2 * 1), G t) + (∫⁻ t in Ico 2 (2 * 2), G t) +
      ∑ i ∈ Finset.range n, ∫⁻ t in Ico (2 ^ (i + 2)) (2 * 2 ^ (i + 2)), G t =
        ∫⁻ t in Ico 1 (2 ^ (n + 2)), G t := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, add_zero, show (2 : ℝ) * 1 = 2 by norm_num,
        show (2 : ℝ) * 2 = 2 ^ (0 + 2) by norm_num,
        ← lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,
        Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, ← lintegral_union measurableSet_Ico
        Ico_disjoint_Ico_same, Ico_union_Ico_eq_Ico (one_le_pow₀ one_le_two) (by
          have : (0 : ℝ) < 2 ^ (n + 2) := by positivity
          linarith), show (2 : ℝ) * 2 ^ (n + 2) = 2 ^ (n + 1 + 2) by ring]
  have hbound : ∀ n : ℕ, ENNReal.ofReal |∫ x, T x * cutoff0 ((2 ^ (n + 1) * r)⁻¹ • x)| ≤
      K * ∫⁻ t in Set.Ioi (1 : ℝ), G t := by
    intro n
    have hsplit : (fun x => T x * cutoff0 ((2 ^ (n + 1) * r)⁻¹ • x)) =
        fun x => T x * cutoff0 ((1 * r)⁻¹ • x) + T x * shellCutoff ((2 * r)⁻¹ • x) +
          ∑ i ∈ Finset.range n, T x * shellCutoff ((2 ^ (i + 2) * r)⁻¹ • x) := by
      funext x
      rw [htel n x, mul_add, mul_add, Finset.mul_sum]
    have hi0 : Integrable fun x => T x * cutoff0 ((1 * r)⁻¹ • x) :=
      integrable_mul_cutoff hT (hcont _) fun x => habsη _
    have hi1 : Integrable fun x => T x * shellCutoff ((2 * r)⁻¹ • x) :=
      integrable_mul_cutoff hT (hcontχ _) fun x => abs_shellCutoff_le _
    have hi : ∀ i ∈ Finset.range n,
        Integrable fun x => T x * shellCutoff ((2 ^ (i + 2) * r)⁻¹ • x) :=
      fun i _ => integrable_mul_cutoff hT (hcontχ _) fun x => abs_shellCutoff_le _
    have hi01 : Integrable fun x =>
        T x * cutoff0 ((1 * r)⁻¹ • x) + T x * shellCutoff ((2 * r)⁻¹ • x) := hi0.add hi1
    rw [hsplit, integral_add hi01 (integrable_finsetSum _ hi), integral_add hi0 hi1,
      integral_finsetSum _ hi]
    calc ENNReal.ofReal |(∫ x, T x * cutoff0 ((1 * r)⁻¹ • x)) +
          (∫ x, T x * shellCutoff ((2 * r)⁻¹ • x)) +
          ∑ i ∈ Finset.range n, ∫ x, T x * shellCutoff ((2 ^ (i + 2) * r)⁻¹ • x)| ≤
        ENNReal.ofReal |∫ x, T x * cutoff0 ((1 * r)⁻¹ • x)| +
          ENNReal.ofReal |∫ x, T x * shellCutoff ((2 * r)⁻¹ • x)| +
          ∑ i ∈ Finset.range n,
            ENNReal.ofReal |∫ x, T x * shellCutoff ((2 ^ (i + 2) * r)⁻¹ • x)| := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) (Finset.abs_sum_le_sum_abs _ _)))
      _ ≤ K * (∫⁻ t in Ico 1 (2 * 1), G t) +
          K * (∫⁻ t in Ico 2 (2 * 2), G t) +
          ∑ i ∈ Finset.range n,
            K * ∫⁻ t in Ico (2 ^ (i + 2)) (2 * 2 ^ (i + 2)), G t :=
          add_le_add (add_le_add h0 h1) (Finset.sum_le_sum fun i _ => hs i)
      _ = K * ∫⁻ t in Ico 1 (2 ^ (n + 2)), G t := by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add, hunion n]
      _ ≤ K * ∫⁻ t in Set.Ioi (1 : ℝ), G t := by
          refine mul_le_mul_right ((lintegral_mono_set Ico_subset_Ici_self).trans_eq ?_) _
          exact (setLIntegral_congr Ioi_ae_eq_Ici).symm
  -- the limit `n → ∞` (dominated convergence)
  have hDCT : Tendsto (fun n : ℕ => ∫ x, T x * cutoff0 ((2 ^ (n + 1) * r)⁻¹ • x)) atTop
      (𝓝 (∫ x, T x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖T x‖)
      (fun n => hT.aestronglyMeasurable.mul (hcont _).aestronglyMeasurable) hT.norm
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul]
      calc ‖T x‖ * ‖cutoff0 ((2 ^ (n + 1) * r)⁻¹ • x)‖ ≤ ‖T x‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [Real.norm_eq_abs]
            exact habsη _
        _ = ‖T x‖ := mul_one _
    · obtain ⟨N, hN⟩ := exists_nat_gt ((4 * euclideanSq x + 1) / r)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
      rw [div_lt_iff₀ hr] at hN
      have hn : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      have h2n : (n : ℝ) ≤ 2 ^ (n + 1) := by
        have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
        have h2 : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (by omega)
        linarith
      set a : ℝ := 2 ^ (n + 1) * r
      have ha : 4 * euclideanSq x + 1 ≤ a := by
        simp only [a]
        nlinarith
      have ha0 : 0 < a := by positivity
      have hsq : euclideanSq (a⁻¹ • x) ≤ 1 / 4 := by
        rw [euclideanSq_smul, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg_vec x]
      show T x = T x * cutoff0 ((2 ^ (n + 1) * r)⁻¹ • x)
      rw [show 2 ^ (n + 1) * r = a from rfl, cutoff0_eq_one hsq, mul_one]
  have hT' : Tendsto (fun n : ℕ => ENNReal.ofReal |∫ x, T x * cutoff0 ((2 ^ (n + 1) * r)⁻¹ • x)|)
      atTop (𝓝 (ENNReal.ofReal |∫ x, T x|)) :=
    ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp hDCT
  exact le_of_tendsto' hT' hbound

end Lemma322

/-- One dyadic piece, `t ∈ [a, 2a)`: from `P ≤ X(t) N(t)` and `X(t) ≤ K t^{d-β-k}` to
`P ≤ 2 K ∫_{[a, 2a)} t^{d-β-k} N(t) dt/t`. -/
private theorem le_two_mul_setLIntegral_of_piece {P : ℝ≥0∞} {a Kr β : ℝ} {k : ℕ} (ha : 0 < a)
    (hKr : 0 < Kr) {N : ℝ → ℝ≥0∞} {X : ℝ → ℝ}
    (hP : ∀ t, a ≤ t → t < 2 * a → P ≤ ENNReal.ofReal (X t) * N t)
    (hX : ∀ t, a ≤ t → t < 2 * a → X t ≤ Kr * t ^ ((d : ℝ) - β - k)) :
    P ≤ 2 * ENNReal.ofReal Kr *
      ∫⁻ t in Ico a (2 * a), ENNReal.ofReal (t ^ ((d : ℝ) - β - k) / t) * N t := by
  refine le_two_mul_setLIntegral ENNReal.ofReal_ne_top ha fun t ht => ?_
  have ht0 : 0 < t := ha.trans_le ht.1
  calc P * ENNReal.ofReal (1 / t) ≤ ENNReal.ofReal (Kr * t ^ ((d : ℝ) - β - k)) * N t *
        ENNReal.ofReal (1 / t) := by
        exact mul_le_mul_left ((hP t ht.1 ht.2).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hX t ht.1 ht.2)) _)) _
    _ = ENNReal.ofReal Kr * (ENNReal.ofReal (t ^ ((d : ℝ) - β - k) / t) * N t) := by
        rw [div_eq_mul_one_div (t ^ _), ENNReal.ofReal_mul hKr.le,
          ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
        ring

namespace Lemma322

/-- The assembly of the proof of Lemma 3.22 (AKM 7230-7262): from the bounds (P2)-(P3) on the
dyadic pieces `m = 0`, `m = 1` and `m = i + 2`, each paired against `f` on the balls `B_{tr}`,
`t ∈ [2^m, 2^{m+1})`, to `|∫ T| ≤ C A r^{-k} ∫₁^∞ t^{d-β-k} N(t) dt/t` with
`C = 2 |B₁| 8^{β+k} (K_η + 3 K_χ (1 + L))` (the decomposition (3.105) and the sum over `m`). -/
theorem ofReal_abs_integral_le_of_pieces {k : ℕ} {β : ℝ} (hβ : 0 < β) {Kη Kχ Lc r A : ℝ}
    (hKη : 0 < Kη) (hKχ : 0 < Kχ) (hLc : 0 ≤ Lc) (hr : 0 < r) (hA : 0 < A) {T : Vec d → ℝ}
    (hT : Integrable T) {N : ℝ → ℝ≥0∞}
    (h0 : ∀ t, 1 ≤ t → t < 2 → ENNReal.ofReal |∫ x, T x * cutoff0 ((1 * r)⁻¹ • x)| ≤
      ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1) *
        ((1 * r) ^ (-(k : ℝ)) * (Kη * A))) * N t)
    (h1 : ∀ t, 2 ≤ t → t < 4 → ENNReal.ofReal |∫ x, T x * shellCutoff ((2 * r)⁻¹ • x)| ≤
      ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1) *
        ((2 * r) ^ (-(k : ℝ)) * (Kχ * ((2 : ℝ) ^ (k : ℝ) * (A * (1 + Lc)))))) * N t)
    (hs : ∀ i : ℕ, ∀ t, 2 ^ (i + 2) ≤ t → t < 2 * 2 ^ (i + 2) →
      ENNReal.ofReal |∫ x, T x * shellCutoff ((2 ^ (i + 2) * r)⁻¹ • x)| ≤
        ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1) *
          ((2 ^ (i + 2) * r) ^ (-(k : ℝ)) * (Kχ * ((2 ^ (i + 2) : ℝ) ^ (k : ℝ) *
            (2 * (A * (1 + Lc) * ((2 ^ (i + 2) : ℝ) / 4) ^ (-(β + k)))))))) * N t) :
    ENNReal.ofReal |∫ x, T x| ≤
      ENNReal.ofReal (2 * (volume.real (ball (0 : Vec d) 1) * 8 ^ (β + k) *
        (Kη + 3 * Kχ * (1 + Lc))) * A * r ^ (-(k : ℝ))) *
        ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ ((d : ℝ) - β - k) / t) * N t := by
  set ω : ℝ := volume.real (ball (0 : Vec d) 1)
  have hω : 0 < ω := ball_volume_pos_finite d 1 one_pos
  have hγ : 0 ≤ β + k := by positivity
  set K₁ : ℝ := ω * 8 ^ (β + k) * (Kη + 3 * Kχ * (1 + Lc))
  set Kr : ℝ := K₁ * A * r ^ (-(k : ℝ))
  have hKr : 0 < Kr := by positivity
  have hK : ENNReal.ofReal (2 * K₁ * A * r ^ (-(k : ℝ))) = 2 * ENNReal.ofReal Kr := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    simp only [Kr]
    ring
  rw [hK]
  refine ofReal_abs_integral_le_of_dyadic hT hr ?_ ?_ fun i => ?_
  · refine le_two_mul_setLIntegral_of_piece one_pos hKr
      (fun t ht1 ht2 => h0 t ht1 (by linarith)) fun t ht1 ht2 => ?_
    have ht0 : 0 < t := by linarith
    have h8 := rpow_neg_le_eight (a := 1) ht0 (by linarith) hγ
    rw [Real.one_rpow] at h8
    have he := mul_rpow_neg_mul_rpow one_pos hr k
    have hpt := pow_mul_rpow_neg (d := d) (β := β) ht0 k
    have htd : 0 ≤ t ^ d := by positivity
    calc t ^ d * ω * ((1 * r) ^ (-(k : ℝ)) * (Kη * A)) =
          ω * Kη * A * r ^ (-(k : ℝ)) * t ^ d * 1 := by
          rw [← he, Real.one_rpow]
          ring
      _ ≤ ω * Kη * A * r ^ (-(k : ℝ)) * t ^ d * (8 ^ (β + k) * t ^ (-(β + k))) := by
          gcongr
      _ ≤ ω * (Kη + 3 * Kχ * (1 + Lc)) * A * r ^ (-(k : ℝ)) * t ^ d *
            (8 ^ (β + k) * t ^ (-(β + k))) := by
          gcongr
          nlinarith
      _ = Kr * t ^ ((d : ℝ) - β - k) := by
          rw [← hpt]
          simp only [Kr, K₁]
          ring
  · refine le_two_mul_setLIntegral_of_piece two_pos hKr
      (fun t ht1 ht2 => h1 t ht1 (by linarith)) fun t ht1 ht2 => ?_
    have ht0 : 0 < t := by linarith
    have h8 := rpow_neg_le_eight (a := 1) ht0 (by linarith) hγ
    rw [Real.one_rpow] at h8
    have he := mul_rpow_neg_mul_rpow two_pos hr k
    have hpt := pow_mul_rpow_neg (d := d) (β := β) ht0 k
    have htd : 0 ≤ t ^ d := by positivity
    calc t ^ d * ω * ((2 * r) ^ (-(k : ℝ)) * (Kχ * ((2 : ℝ) ^ (k : ℝ) * (A * (1 + Lc))))) =
          ω * (Kχ * (1 + Lc)) * A * r ^ (-(k : ℝ)) * t ^ d * 1 := by
          rw [← he]
          ring
      _ ≤ ω * (Kχ * (1 + Lc)) * A * r ^ (-(k : ℝ)) * t ^ d * (8 ^ (β + k) * t ^ (-(β + k))) := by
          gcongr
      _ ≤ ω * (Kη + 3 * Kχ * (1 + Lc)) * A * r ^ (-(k : ℝ)) * t ^ d *
            (8 ^ (β + k) * t ^ (-(β + k))) := by
          gcongr
          nlinarith
      _ = Kr * t ^ ((d : ℝ) - β - k) := by
          rw [← hpt]
          simp only [Kr, K₁]
          ring
  · set c : ℝ := 2 ^ (i + 2)
    have hc4 : 4 ≤ c := by
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
      simp only [c, pow_add]
      nlinarith
    have hc : 0 < c := by linarith
    refine le_two_mul_setLIntegral_of_piece hc hKr (fun t ht1 ht2 => hs i t ht1 ht2)
      fun t hct ht2 => ?_
    have ht0 : 0 < t := by linarith
    have h8 := rpow_neg_le_eight (a := c / 4) ht0 (by linarith) hγ
    have he := mul_rpow_neg_mul_rpow hc hr k
    have hpt := pow_mul_rpow_neg (d := d) (β := β) ht0 k
    have htd : 0 ≤ t ^ d := by positivity
    calc t ^ d * ω * ((c * r) ^ (-(k : ℝ)) *
          (Kχ * (c ^ (k : ℝ) * (2 * (A * (1 + Lc) * (c / 4) ^ (-(β + k))))))) =
          ω * (2 * Kχ * (1 + Lc)) * A * r ^ (-(k : ℝ)) * t ^ d * (c / 4) ^ (-(β + k)) := by
          rw [← he]
          ring
      _ ≤ ω * (2 * Kχ * (1 + Lc)) * A * r ^ (-(k : ℝ)) * t ^ d *
            (8 ^ (β + k) * t ^ (-(β + k))) := by
          gcongr
      _ ≤ ω * (Kη + 3 * Kχ * (1 + Lc)) * A * r ^ (-(k : ℝ)) * t ^ d *
            (8 ^ (β + k) * t ^ (-(β + k))) := by
          gcongr
          nlinarith
      _ = Kr * t ^ ((d : ℝ) - β - k) := by
          rw [← hpt]
          simp only [Kr, K₁]
          ring

end Lemma322

/-- The pieces `m = i + 2 ≥ 2` of `lemma_3_22`, `ψ (η_m - η_{m-1})`, paired on `B_{tr}`,
`t ∈ [2^m, 2^{m+1})` (AKM 7236-7250). -/
private theorem smooth_piece_shell_le (hd : 1 ≤ d) {k : ℕ} {p : ℝ≥0∞} {β : ℝ} (hβ : 0 < β)
    {ψ f : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {r A Kχ Mχ Lc : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hKχ : 0 < Kχ) (hLc : 0 ≤ Lc) (hMχ0 : 0 ≤ Mχ)
    (hMχ : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (shellCutoff : Vec d → ℝ) x‖ ≤ Mχ)
    (hlocχ : locConst d k Mχ ≤ ENNReal.ofReal Kχ)
    (hshAll : ∀ s : ℝ, 1 ≤ s → sobolevTestNormK k p.conjExponent (ball 0 (2 * s) \ ball 0 s) ψ ≤
      ENNReal.ofReal (A * (1 + Lc) * s ^ (-(β + k)))) :
    ∀ i : ℕ, ∀ t, 2 ^ (i + 2) ≤ t → t < 2 * 2 ^ (i + 2) →
      ENNReal.ofReal |∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x)) *
          shellCutoff ((2 ^ (i + 2) * r)⁻¹ • x)| ≤
        ENNReal.ofReal (t ^ d * volume.real (ball (0 : Vec d) 1) *
          ((2 ^ (i + 2) * r) ^ (-(k : ℝ)) * (Kχ * ((2 ^ (i + 2) : ℝ) ^ (k : ℝ) *
            (2 * (A * (1 + Lc) * ((2 ^ (i + 2) : ℝ) / 4) ^ (-(β + k)))))))) *
          negativeSobolevNormK k p (ball 0 (t * r)) f := by
  set q := p.conjExponent with hqdef
  have hq : 1 ≤ q := one_le_conjExponent' p
  have hγ : 0 ≤ β + k := by positivity
  have hχ0 : ∀ x : Vec d, 3 / 4 ≤ euclideanSq x → shellCutoff x = 0 :=
    fun _ hx => shellCutoff_eq_zero_out hx
  have hsuppχ : tsupport (shellCutoff : Vec d → ℝ) ⊆
      {x | 1 / 16 ≤ euclideanSq x ∧ euclideanSq x ≤ 3 / 4} :=
    tsupport_subset_sq hχ0 fun _ hy => shellCutoff_eq_zero_in hy
  have hχ1 : tsupport (shellCutoff : Vec d → ℝ) ⊆ ball 0 1 := hsuppχ.trans fun x hx => by
    rw [mem_ball_iff_sq one_pos]
    linarith [hx.2]
  intro i t hct ht2
  set c : ℝ := 2 ^ (i + 2)
  have hc4 : 4 ≤ c := by
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    simp only [c, pow_add]
    nlinarith
  have hc : 0 < c := by linarith
  set R : Fin 2 → Set (Vec d) := ![ball 0 (2 * 4⁻¹) \ ball 0 4⁻¹, ball 0 (2 * 2⁻¹) \ ball 0 2⁻¹]
  have hRm : ∀ l, MeasurableSet (R l) := by
    intro l
    fin_cases l
    · exact measurableSet_shell _
    · exact measurableSet_shell _
  have hR1 : ∀ l, R l ⊆ ball 0 1 := by
    intro l
    fin_cases l
    · exact sdiff_subset.trans (lemma322_ball_subset_ball (by norm_num))
    · exact sdiff_subset.trans (lemma322_ball_subset_ball (by norm_num))
  have hR0 : ∀ l, volume (R l) ≠ 0 := by
    intro l
    fin_cases l
    · exact volume_shell_ne hd (by norm_num)
    · exact volume_shell_ne hd (by norm_num)
  have hsupp : tsupport (shellCutoff : Vec d → ℝ) ⊆ ⋃ l, R l := by
    intro x hx
    have hx' := hsuppχ hx
    have hx1 : euclideanNorm x < 1 := by
      rw [← mem_ball_zero_iff', mem_ball_iff_sq one_pos]
      linarith [hx'.2]
    have hx4 : ¬ euclideanNorm x < 4⁻¹ := by
      rw [← mem_ball_zero_iff', mem_ball_iff_sq (by norm_num)]
      norm_num
      linarith [hx'.1]
    rcases lt_or_ge (euclideanNorm x) 2⁻¹ with h2 | h2
    · refine mem_iUnion.2 ⟨0, show x ∈ ball 0 (2 * 4⁻¹) \ ball 0 4⁻¹ from ⟨?_, ?_⟩⟩
      · rw [mem_ball_zero_iff']
        linarith
      · rw [mem_ball_zero_iff']
        exact hx4
    · refine mem_iUnion.2 ⟨1, show x ∈ ball 0 (2 * 2⁻¹) \ ball 0 2⁻¹ from ⟨?_, ?_⟩⟩
      · rw [mem_ball_zero_iff']
        linarith
      · rw [mem_ball_zero_iff']
        exact not_lt.2 h2
  have hψc : ContDiff ℝ (⊤ : ℕ∞) (fun y => ψ (c • y)) := hψ.comp (contDiff_const_smul _)
  have hLoc := sobolevTestNormK_mul_le hq contDiff_shellCutoff hψc hMχ0 hMχ hRm hR1 hR0 hsupp
    (τ := t / c) (by rw [le_div_iff₀ hc]; linarith)
  have hck : 0 ≤ c ^ (k : ℝ) := by positivity
  have hσ : ∀ σ : ℝ, 4⁻¹ ≤ σ → sobolevTestNormK k q (ball 0 (2 * σ) \ ball 0 σ)
      (fun y => ψ (c • y)) ≤ ENNReal.ofReal (c ^ (k : ℝ)) *
        ENNReal.ofReal (A * (1 + Lc) * (c / 4) ^ (-(β + k))) := by
    intro σ hσ
    have hcσ : 1 ≤ c * σ := by nlinarith
    rw [sobolevTestNormK_comp_smul hd hψ hc k q (inv_smul_shell hc σ)
      (volume_shell_ne hd (by nlinarith))]
    refine mul_le_mul_right ((hshAll _ hcσ).trans (ENNReal.ofReal_le_ofReal ?_)) _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (neg_nonpos.2 hγ)
  set Bd : ℝ := Kχ * (c ^ (k : ℝ) * (2 * (A * (1 + Lc) * (c / 4) ^ (-(β + k)))))
  have hN : sobolevTestNormK k q (ball 0 (t / c)) (fun y => ψ (c • y) * shellCutoff y) ≤
      ENNReal.ofReal Bd := by
    refine hLoc.trans ?_
    rw [Fin.sum_univ_two]
    calc _ ≤ ENNReal.ofReal Kχ * (ENNReal.ofReal (c ^ (k : ℝ)) *
            ENNReal.ofReal (A * (1 + Lc) * (c / 4) ^ (-(β + k))) +
          ENNReal.ofReal (c ^ (k : ℝ)) *
            ENNReal.ofReal (A * (1 + Lc) * (c / 4) ^ (-(β + k)))) :=
        mul_le_mul' hlocχ (add_le_add (hσ _ le_rfl) (hσ _ (by norm_num)))
      _ = ENNReal.ofReal Bd := by
        rw [ofReal_mul' hck, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ofReal_mul' hKχ.le]
        congr 1
        simp only [Bd]
        ring
  exact piece_le (f := f) hd contDiff_shellCutoff hψ (hasCompactSupport_of_sq hχ0) hχ1
    hc hr hct (by positivity) hN

/-- ROUTE DEVIATION (erratum E-3.22-C): the printed C(d) (AKM 7207-7221) depends also on k and
beta (Leibniz step and dyadic sum); the constant is C(d,k,beta).

**Lemma 3.22**, partial form of Lemma 3.22: psi smooth (the printed class W^{k,p'}_loc:
`lemma_3_22_sobolev`). Under (3.104),
`|∫ f r^{-d} ψ(·/r)| ≤ C A r^{-k} ∫₁^∞ t^{d-β-k} ‖f‖_{W̲^{-k,p}(B_{tr})} dt/t`, with
`C(d, k, β)`. Following the printed proof: the decomposition
(3.105) `ψ = ∑_{m ≥ 0} ψ (η_m - η_{m-1})`, each term `m` paired against `f` in `B_{2^m r}` and
bounded by (3.104) and `‖η₀‖_{W^{k,∞}}`, then the sum over `m`, written as an integral over
`t ∈ [2^m, 2^{m+1})`. The shell `B₂ ∖ B₁` (`t = 1`, used by the terms `m = 1, 2`) is a fill: it
is obtained from the shells `t > 1` of (3.104) by the limit `t ↓ 1`. The decomposition and the
sum over `m` are `Lemma322.ofReal_abs_integral_le_of_pieces`, shared with `lemma_3_22_sobolev`. -/
theorem lemma_3_22 (hd : 1 ≤ d) (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (r A : ℝ), 0 < r → 0 < A →
      ∀ (ψ f : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
      sobolevTestNormK k p.conjExponent (ball 0 1) ψ +
          (⨆ t ∈ Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (β + k)) *
            sobolevTestNormK k p.conjExponent (ball 0 (2 * t) \ ball 0 t) ψ) ≤
        ENNReal.ofReal A →
      Integrable (fun x => f x * ψ (r⁻¹ • x)) →
      ENNReal.ofReal |∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x))| ≤
        ENNReal.ofReal (C * A * r ^ (-(k : ℝ))) *
          ∫⁻ t in Set.Ioi (1 : ℝ),
            ENNReal.ofReal (t ^ ((d : ℝ) - β - k) / t) *
              negativeSobolevNormK k p (ball 0 (t * r)) f := by
  set ω : ℝ := volume.real (ball (0 : Vec d) 1)
  have hω : 0 < ω := ball_volume_pos_finite d 1 one_pos
  have hγ : 0 ≤ β + k := by positivity
  have hη0 : ∀ x : Vec d, 3 / 4 ≤ euclideanSq x → cutoff0 x = 0 := fun _ hx => cutoff0_eq_zero hx
  have hχ0 : ∀ x : Vec d, 3 / 4 ≤ euclideanSq x → shellCutoff x = 0 :=
    fun _ hx => shellCutoff_eq_zero_out hx
  obtain ⟨Mη, hMη0, hMη⟩ :=
    exists_iteratedFDeriv_bound contDiff_cutoff0 (hasCompactSupport_of_sq hη0) k
  obtain ⟨Mχ, hMχ0, hMχ⟩ :=
    exists_iteratedFDeriv_bound contDiff_shellCutoff (hasCompactSupport_of_sq hχ0) k
  set Kη : ℝ := (locConst d k Mη).toReal + 1
  set Kχ : ℝ := (locConst d k Mχ).toReal + 1
  set Lc : ℝ := (limConst d k).toReal
  have hKη : 0 < Kη := by have := ENNReal.toReal_nonneg (a := locConst d k Mη); linarith
  have hKχ : 0 < Kχ := by have := ENNReal.toReal_nonneg (a := locConst d k Mχ); linarith
  have hLc : 0 ≤ Lc := ENNReal.toReal_nonneg
  have hlocη : locConst d k Mη ≤ ENNReal.ofReal Kη := by
    rw [← ENNReal.ofReal_toReal (locConst_ne_top d k Mη)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlocχ : locConst d k Mχ ≤ ENNReal.ofReal Kχ := by
    rw [← ENNReal.ofReal_toReal (locConst_ne_top d k Mχ)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlim : limConst d k = ENNReal.ofReal Lc :=
    (ENNReal.ofReal_toReal (limConst_ne_top hd k)).symm
  set K₁ : ℝ := ω * 8 ^ (β + k) * (Kη + 3 * Kχ * (1 + Lc))
  have hK₁ : 0 < K₁ := by positivity
  refine ⟨2 * K₁, by positivity, ?_⟩
  intro p hp r A hr hA ψ f hψ hhyp hfi
  set q := p.conjExponent with hqdef
  have hq : 1 ≤ q := one_le_conjExponent' p
  -- the hypothesis (3.104)
  have hB1 : sobolevTestNormK k q (ball 0 1) ψ ≤ ENNReal.ofReal A := le_self_add.trans hhyp
  have hsh : ∀ s : ℝ, 1 < s → sobolevTestNormK k q (ball 0 (2 * s) \ ball 0 s) ψ ≤
      ENNReal.ofReal (A * s ^ (-(β + k))) := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have h1 : ENNReal.ofReal (s ^ (β + k)) * sobolevTestNormK k q (ball 0 (2 * s) \ ball 0 s) ψ ≤
        ENNReal.ofReal A :=
      (le_iSup₂ (f := fun t (_ : t ∈ Set.Ioi (1 : ℝ)) => ENNReal.ofReal (t ^ (β + k)) *
        sobolevTestNormK k q (ball 0 (2 * t) \ ball 0 t) ψ) s hs).trans (le_add_self.trans hhyp)
    have hone : ENNReal.ofReal (s ^ (-(β + k))) * ENNReal.ofReal (s ^ (β + k)) = 1 := by
      rw [ofReal_mul' (by positivity), ← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero,
        ENNReal.ofReal_one]
    calc _ = ENNReal.ofReal (s ^ (-(β + k))) * (ENNReal.ofReal (s ^ (β + k)) *
          sobolevTestNormK k q (ball 0 (2 * s) \ ball 0 s) ψ) := by rw [← mul_assoc, hone, one_mul]
      _ ≤ ENNReal.ofReal (s ^ (-(β + k))) * ENNReal.ofReal A := mul_le_mul_right h1 _
      _ = _ := by rw [ofReal_mul' (by positivity), mul_comm]
  have hsh1 : ∀ s : ℝ, 1 < s → sobolevTestNormK k q (ball 0 (2 * s) \ ball 0 s) ψ ≤
      ENNReal.ofReal A := fun s hs => (hsh s hs).trans (ENNReal.ofReal_le_ofReal (by
        have := Real.rpow_le_one_of_one_le_of_nonpos hs.le (neg_nonpos.2 hγ)
        nlinarith))
  have hshAll : ∀ s : ℝ, 1 ≤ s → sobolevTestNormK k q (ball 0 (2 * s) \ ball 0 s) ψ ≤
      ENNReal.ofReal (A * (1 + Lc) * s ^ (-(β + k))) := by
    intro s hs
    rcases hs.lt_or_eq with hs | rfl
    · refine (hsh s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ s ^ (-(β + k)) := by positivity
      nlinarith [mul_nonneg (mul_nonneg hA.le hLc) this]
    · -- the shell `t = 1`: a fill of the printed proof, by the limit `t ↓ 1`
      refine (sobolevTestNormK_shell_one_le hd hq hψ fun s hs _ => hsh1 s hs).trans ?_
      rw [hlim, ofReal_mul' hLc, Real.one_rpow, mul_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hη1 : tsupport (cutoff0 : Vec d → ℝ) ⊆ ball 0 1 :=
    (tsupport_subset_sq (a := -1) hη0 (fun y hy => absurd hy
      (by linarith [sq_nonneg_vec y]))).trans fun x hx => by
        rw [mem_ball_iff_sq one_pos]
        linarith [hx.2]
  have hsuppχ : tsupport (shellCutoff : Vec d → ℝ) ⊆
      {x | 1 / 16 ≤ euclideanSq x ∧ euclideanSq x ≤ 3 / 4} :=
    tsupport_subset_sq hχ0 fun _ hy => shellCutoff_eq_zero_in hy
  have hχ1 : tsupport (shellCutoff : Vec d → ℝ) ⊆ ball 0 1 := hsuppχ.trans fun x hx => by
    rw [mem_ball_iff_sq one_pos]
    linarith [hx.2]
  -- notation
  set N : ℝ → ℝ≥0∞ := fun t => negativeSobolevNormK k p (ball 0 (t * r)) f
  set T : Vec d → ℝ := fun x => f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x))
  have hT : Integrable T := (hfi.const_mul (r ^ (-(d : ℝ)))).congr
    (ae_of_all _ fun x => by beta_reduce; ring)
  -- the piece `m = 0`: `ψ η₀`, paired on `B_{tr}`, `t ∈ [1, 2)`
  have hcore : ∀ t, 1 ≤ t → t < 2 → ENNReal.ofReal |∫ x, T x * cutoff0 ((1 * r)⁻¹ • x)| ≤
      ENNReal.ofReal (t ^ d * ω * ((1 * r) ^ (-(k : ℝ)) * (Kη * A))) * N t := by
    intro t ht1 ht2
    set R : Fin 1 → Set (Vec d) := ![ball 0 1]
    have hRm : ∀ l, MeasurableSet (R l) := fun l => by
      fin_cases l
      exact measurableSet_ball' _ _
    have hR1 : ∀ l, R l ⊆ ball 0 1 := fun l => by
      fin_cases l
      exact subset_rfl
    have hR0 : ∀ l, volume (R l) ≠ 0 := fun l => by
      fin_cases l
      exact (volume_ball_ne one_pos).1
    have hsupp : tsupport (cutoff0 : Vec d → ℝ) ⊆ ⋃ l, R l := fun x hx =>
      mem_iUnion.2 ⟨0, show x ∈ ball (0 : Vec d) 1 from hη1 hx⟩
    have hψ1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => ψ ((1 : ℝ) • y)) := hψ.comp (contDiff_const_smul _)
    have hLoc := sobolevTestNormK_mul_le hq contDiff_cutoff0 hψ1 hMη0 hMη hRm hR1 hR0 hsupp
      (τ := t / 1) (by rw [div_one]; exact ht1)
    set Bd : ℝ := Kη * A
    have hN : sobolevTestNormK k q (ball 0 (t / 1)) (fun y => ψ ((1 : ℝ) • y) * cutoff0 y) ≤
        ENNReal.ofReal Bd := by
      refine hLoc.trans ?_
      rw [Fin.sum_univ_one, show ENNReal.ofReal Bd = ENNReal.ofReal Kη * ENNReal.ofReal A from
        (ofReal_mul' hKη.le).symm]
      refine mul_le_mul' hlocη ?_
      exact (show sobolevTestNormK k q (ball 0 1) (fun y => ψ ((1 : ℝ) • y)) ≤ ENNReal.ofReal A by
        simpa only [one_smul] using hB1)
    exact piece_le (f := f) hd contDiff_cutoff0 hψ (hasCompactSupport_of_sq hη0) hη1
      one_pos hr ht1 (by positivity) hN
  -- the piece `m = 1`: `ψ (η₁ - η₀)`, paired on `B_{tr}`, `t ∈ [2, 4)`
  have hone : ∀ t, 2 ≤ t → t < 4 → ENNReal.ofReal |∫ x, T x * shellCutoff ((2 * r)⁻¹ • x)| ≤
      ENNReal.ofReal (t ^ d * ω *
        ((2 * r) ^ (-(k : ℝ)) * (Kχ * ((2 : ℝ) ^ (k : ℝ) * (A * (1 + Lc)))))) * N t := by
    intro t ht2 ht4
    set R : Fin 2 → Set (Vec d) := ![ball 0 2⁻¹, ball 0 (2 * 2⁻¹) \ ball 0 2⁻¹]
    have hRm : ∀ l, MeasurableSet (R l) := by
      intro l
      fin_cases l
      · exact measurableSet_ball' _ _
      · exact measurableSet_shell _
    have hR1 : ∀ l, R l ⊆ ball 0 1 := by
      intro l
      fin_cases l
      · exact lemma322_ball_subset_ball (by norm_num)
      · exact sdiff_subset.trans (lemma322_ball_subset_ball (by norm_num))
    have hR0 : ∀ l, volume (R l) ≠ 0 := by
      intro l
      fin_cases l
      · exact (volume_ball_ne (by norm_num)).1
      · exact volume_shell_ne hd (by norm_num)
    have hsupp : tsupport (shellCutoff : Vec d → ℝ) ⊆ ⋃ l, R l := by
      intro x hx
      have hx1 : euclideanNorm x < 1 := mem_ball_zero_iff'.1 (hχ1 hx)
      rcases lt_or_ge (euclideanNorm x) 2⁻¹ with h2 | h2
      · exact mem_iUnion.2 ⟨0, show x ∈ ball 0 2⁻¹ from mem_ball_zero_iff'.2 h2⟩
      · refine mem_iUnion.2 ⟨1, show x ∈ ball 0 (2 * 2⁻¹) \ ball 0 2⁻¹ from ⟨?_, ?_⟩⟩
        · rw [mem_ball_zero_iff']
          linarith
        · rw [mem_ball_zero_iff']
          exact not_lt.2 h2
    have hψ2 : ContDiff ℝ (⊤ : ℕ∞) (fun y => ψ ((2 : ℝ) • y)) := hψ.comp (contDiff_const_smul _)
    have hLoc := sobolevTestNormK_mul_le hq contDiff_shellCutoff hψ2 hMχ0 hMχ hRm hR1 hR0 hsupp
      (τ := t / 2) (by rw [le_div_iff₀ two_pos]; linarith)
    have h2k : 0 ≤ (2 : ℝ) ^ (k : ℝ) := by positivity
    have hR0b : sobolevTestNormK k q (R 0) (fun y => ψ ((2 : ℝ) • y)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * ENNReal.ofReal A := by
      rw [show R 0 = ball 0 2⁻¹ from rfl, sobolevTestNormK_comp_smul hd hψ two_pos k q
        (V := ball 0 1) (by rw [smul_ball_zero (by norm_num), mul_one])
        (volume_ball_ne one_pos).1]
      exact mul_le_mul_right hB1 _
    have hR1b : sobolevTestNormK k q (R 1) (fun y => ψ ((2 : ℝ) • y)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * (ENNReal.ofReal Lc * ENNReal.ofReal A) := by
      rw [show R 1 = ball 0 (2 * 2⁻¹) \ ball 0 2⁻¹ from rfl, sobolevTestNormK_comp_smul hd hψ
        two_pos k q (V := ball 0 (2 * 1) \ ball 0 1)
        (by rw [Set.smul_set_sdiff₀ (by norm_num), smul_ball_zero (by norm_num),
          smul_ball_zero (by norm_num)]; norm_num)
        (volume_shell_ne hd one_pos), ← hlim]
      exact mul_le_mul_right (sobolevTestNormK_shell_one_le hd hq hψ fun s hs _ => hsh1 s hs) _
    set Bd : ℝ := Kχ * ((2 : ℝ) ^ (k : ℝ) * (A * (1 + Lc)))
    have hN : sobolevTestNormK k q (ball 0 (t / 2)) (fun y => ψ ((2 : ℝ) • y) * shellCutoff y) ≤
        ENNReal.ofReal Bd := by
      refine hLoc.trans ?_
      rw [Fin.sum_univ_two]
      calc _ ≤ ENNReal.ofReal Kχ * (ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * ENNReal.ofReal A +
            ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * (ENNReal.ofReal Lc * ENNReal.ofReal A)) :=
          mul_le_mul' hlocχ (add_le_add hR0b hR1b)
        _ = ENNReal.ofReal Bd := by
          rw [ofReal_mul' hLc, ofReal_mul' h2k, ofReal_mul' h2k, ← ENNReal.ofReal_add
            (by positivity) (by positivity), ofReal_mul' hKχ.le]
          congr 1
          simp only [Bd]
          ring
    exact piece_le (f := f) hd contDiff_shellCutoff hψ (hasCompactSupport_of_sq hχ0) hχ1
      two_pos hr ht2 (by positivity) hN
  -- the decomposition (3.105) and the sum over `m`
  exact ofReal_abs_integral_le_of_pieces hβ hKη hKχ hLc hr hA hT hcore hone
    (smooth_piece_shell_le hd hβ hψ hr hA hKχ hLc hMχ0 hMχ hlocχ hshAll)

end QSH
