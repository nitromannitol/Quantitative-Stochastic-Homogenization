import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68b
import QuantitativeStochasticHomogenization.Ch06.Sec02.SingularIntegrals

/-!
# Section 6.2: the second bound (6.32) of Lemma 6.8, fractional case `0 < α ≤ β < 1`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, proof of Lemma 6.8, second step.

For `0 < α ≤ β < 1`, `1 ≤ p ≤ ∞`, a bounded open set `U`, `ε > 0` and `g ∈ L^p(U + 3ε □₀)`,
`[ζ_ε ∗ g]_{W^{β,p}(U)} ≤ C ε^{α-β} [g]_{W^{α,p}(U + 3ε □₀)}`.

The pairs `(x, y) ∈ U × U` are cut into the near pairs, `|x - y| < ε / 2`, and the far pairs.
For a near pair the difference `(ζ_ε ∗ g)(x) - (ζ_ε ∗ g)(y)` is bounded by the mean value inequality,
the bound of `∇(ζ_ε ∗ g) = (g - (g)_{Q_x}) ∗ ∇ζ_ε` and the Poincaré inequality on the centred cube
`Q_x = x + 3ε □₀` (`exists_enorm_mollifierConv_sub_le_seminorm`); for a far pair it is bounded by
`|g(x) - (ζ_ε ∗ g)(x)| + |g(x) - g(y)| + |g(y) - (ζ_ε ∗ g)(y)|`, which is estimated by the first bound
of Lemma 6.8 and the seminorm of `g`.  For `p < ∞` the near pairs lead to the singular integral
`∫_{|z| < ε/2} |z|^{p(1-β) - d} dz` (`SingularIntegrals.lean`) and to the Fubini step over the
centred cubes (`lintegral_sobolevSeminorm_cube_rpow_le`).
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The case `p = ∞` -/

/-- **Near pairs, `p = ∞`** (AKM 15936-15943 for `p = ∞`): for `x ∈ U` and `|y - x| < ε/2`,
`|(ζ_ε ∗ g)(x) - (ζ_ε ∗ g)(y)| ≤ K ε^{α-1} |x - y| [g]_{W^{α,∞}(U + 3ε □₀)}` (the mean value
inequality, the gradient bound and the Poincaré inequality on the centred cube `x + 3ε □₀`). -/
theorem exists_ae_abs_mollifierConv_sub_le_top {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ g : Vec d → ℝ, MemLp g ⊤ (volume.restrict (cubeThickening U (3 * ε))) →
      fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g ≠ ⊤ →
      ∀ᵐ x ∂(volume.restrict U), ∀ y : Vec d, euclideanNorm (y - x) < ε / 2 →
        |mollifierConv ε g x - mollifierConv ε g y| ≤
          K * ε ^ (α - 1) * euclideanNorm (x - y) *
            (fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g).toReal := by
  obtain ⟨K, hK0, hK⟩ := exists_enorm_mollifierConv_sub_le_seminorm (d := d) (α := α) (p := ⊤)
    le_top hα0.le hα1.le
  refine ⟨K, hK0, fun U hU hUb ε hε g hg hM => ?_⟩
  refine ae_restrict_of_forall_mem hU.measurableSet fun x hx y hxy => ?_
  have h1 := hK U hUb ε hε g (fun _ => 0) hg (fun h => absurd h hα1.ne) x hx y hxy
  rw [ENNReal.toReal_top, div_zero, neg_zero, Real.rpow_zero, mul_one,
    sobolevSeminorm_of_pos_of_lt_one hα0 hα1, euclideanNorm_sub_swap y x] at h1
  have h3 := fractionalSeminormOn_mono (α := α) (p := ⊤)
    (cube_subset_cubeThickening_of_mem hx (3 * ε)) g
  have hMm : fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g =
      ENNReal.ofReal (fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g).toReal :=
    (ENNReal.ofReal_toReal hM).symm
  have hr0 : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
  have hc : 0 ≤ K * ε ^ (α - 1) * euclideanNorm (x - y) := mul_nonneg (by positivity) hr0
  have h4 : ‖mollifierConv ε g x - mollifierConv ε g y‖ₑ ≤
      ENNReal.ofReal (K * ε ^ (α - 1) * euclideanNorm (x - y) *
        (fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g).toReal) := by
    rw [ENNReal.ofReal_mul hc, ← hMm]
    exact h1.trans (mul_le_mul' le_rfl h3)
  rw [← ofReal_norm, Real.norm_eq_abs] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc ENNReal.toReal_nonneg)).1 h4

/-- The real estimate for a pair `(x, y)` with `r = |x - y|`, `p = ∞`. -/
theorem div_rpow_le_of_near_far {α β ε C1 K r m a : ℝ} (hε : 0 < ε) (hαβ : α ≤ β) (hβ1 : β < 1)
    (hr : 0 ≤ r) (hm : 0 ≤ m) (hK : 0 ≤ K) (hC1 : 0 ≤ C1)
    (hnear : r < ε / 2 → a ≤ K * ε ^ (α - 1) * r * m)
    (hfar : ε / 2 ≤ r → a ≤ 2 * C1 * ε ^ α * m + m * r ^ α) (hα0 : 0 < α) :
    a / r ^ β ≤ (K * 2 ^ (β - 1) + 2 * C1 * 2 ^ β + 2 ^ (β - α)) * ε ^ (α - β) * m := by
  have hθ : ∀ s : ℝ, (ε / 2) ^ s = ε ^ s * 2 ^ (-s) := fun s => by
    rw [Real.div_rpow hε.le (by norm_num), Real.rpow_neg (by norm_num)]
    ring
  have h4 : ∀ s : ℝ, 0 < (2 : ℝ) ^ s := fun s => Real.rpow_pos_of_pos (by norm_num) s
  have hε' : ∀ s : ℝ, 0 < ε ^ s := fun s => Real.rpow_pos_of_pos hε s
  rcases lt_or_ge r (ε / 2) with hlt | hge
  · rcases hr.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), div_zero]
      have := h4 (β - 1)
      have := h4 β
      have := h4 (β - α)
      have := hε' (α - β)
      positivity
    · have e1 : r / r ^ β = r ^ (1 - β) := by rw [Real.rpow_sub hpos, Real.rpow_one]
      have e2 : r ^ (1 - β) ≤ (ε / 2) ^ (1 - β) :=
        Real.rpow_le_rpow hr hlt.le (by linarith)
      have e3 : ε ^ (α - 1) * (ε / 2) ^ (1 - β) = 2 ^ (β - 1) * ε ^ (α - β) := by
        rw [hθ, ← mul_assoc, ← Real.rpow_add hε, show -(1 - β) = β - 1 by ring,
          show α - 1 + (1 - β) = α - β by ring]
        ring
      have hrb : 0 < r ^ β := Real.rpow_pos_of_pos hpos β
      calc a / r ^ β ≤ K * ε ^ (α - 1) * r * m / r ^ β := by
            gcongr
            exact hnear hlt
        _ = K * ε ^ (α - 1) * m * (r / r ^ β) := by ring
        _ ≤ K * ε ^ (α - 1) * m * (ε / 2) ^ (1 - β) := by
            rw [e1]
            gcongr
        _ = K * (2 ^ (β - 1) * ε ^ (α - β)) * m := by rw [← e3]; ring
        _ ≤ _ := by
            have h1 := h4 β
            have h2 := h4 (β - α)
            have h3 := hε' (α - β)
            have h5 : 0 ≤ 2 * C1 * 2 ^ β := by positivity
            have h6 : 0 ≤ (2 : ℝ) ^ (β - α) := h2.le
            nlinarith [mul_nonneg (mul_nonneg h5 h3.le) hm, mul_nonneg (mul_nonneg h6 h3.le) hm]
  · have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hge
    have hrb : 0 < r ^ β := Real.rpow_pos_of_pos hrpos β
    have e1 : (ε / 2) ^ β ≤ r ^ β := Real.rpow_le_rpow (by positivity) hge (by linarith)
    have e2 : r ^ (α - β) ≤ (ε / 2) ^ (α - β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
    have e3 : r ^ α / r ^ β = r ^ (α - β) := (Real.rpow_sub hrpos α β).symm
    have e4 : ε ^ α * (ε / 2) ^ (-β) = 2 ^ β * ε ^ (α - β) := by
      rw [hθ, neg_neg, ← mul_assoc, ← Real.rpow_add hε, show α + -β = α - β by ring]
      ring
    have e5 : (ε / 2) ^ (α - β) = 2 ^ (β - α) * ε ^ (α - β) := by
      rw [hθ, show -(α - β) = β - α by ring]
      ring
    have hb : 0 < (ε / 2) ^ β := Real.rpow_pos_of_pos (by positivity) β
    have e6 : ((ε / 2) ^ β)⁻¹ = (ε / 2) ^ (-β) := (Real.rpow_neg (by positivity) β).symm
    calc a / r ^ β ≤ (2 * C1 * ε ^ α * m + m * r ^ α) / r ^ β := by gcongr; exact hfar hge
      _ = 2 * C1 * ε ^ α * m / r ^ β + m * (r ^ α / r ^ β) := by ring
      _ ≤ 2 * C1 * ε ^ α * m / (ε / 2) ^ β + m * (ε / 2) ^ (α - β) := by
          gcongr
          rw [e3]
          exact e2
      _ = 2 * C1 * (ε ^ α * (ε / 2) ^ (-β)) * m + m * (ε / 2) ^ (α - β) := by
          rw [div_eq_mul_inv, e6]; ring
      _ = 2 * C1 * 2 ^ β * ε ^ (α - β) * m + 2 ^ (β - α) * ε ^ (α - β) * m := by
          rw [e4, e5]; ring
      _ ≤ _ := by
          have h1 := h4 (β - 1)
          have h3 := hε' (α - β)
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hK h1.le) h3.le) hm]

/-- **(6.32) for `0 < α ≤ β < 1`, `p = ∞`**:
`[ζ_ε ∗ g]_{W^{β,∞}(U)} ≤ C ε^{α-β} [g]_{W^{α,∞}(U + 3ε □₀)}`. -/
theorem exists_fractionalSeminormOn_top_le {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ g : Vec d → ℝ, MemLp g ⊤ (volume.restrict (cubeThickening U (3 * ε))) →
      fractionalSeminormOn β ⊤ U (mollifierConv ε g) ≤
        ENNReal.ofReal (C * ε ^ (α - β)) *
          fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g := by
  have hα1 : α < 1 := hαβ.trans_lt hβ1
  obtain ⟨K, hK0, hK⟩ := exists_ae_abs_mollifierConv_sub_le_top (d := d) hα0 hα1
  obtain ⟨C1, hC10, hC1⟩ := exists_eLpNorm_sub_mollifierConv_le (d := d) (α := α) (p := ⊤)
    le_top hα0.le hα1.le
  have h4 : ∀ s : ℝ, 0 < (2 : ℝ) ^ s := fun s => Real.rpow_pos_of_pos (by norm_num) s
  refine ⟨K * 2 ^ (β - 1) + 2 * C1 * 2 ^ β + 2 ^ (β - α), by
    have := h4 (β - 1); have := h4 β; have := h4 (β - α); positivity, ?_⟩
  intro U hU hUb ε hε g hg
  have hUV : U ⊆ cubeThickening U (3 * ε) := subset_cubeThickening (by positivity)
  have hCε : 0 < (K * 2 ^ (β - 1) + 2 * C1 * 2 ^ β + 2 ^ (β - α)) * ε ^ (α - β) := by
    have := h4 (β - 1); have := h4 β; have := h4 (β - α)
    have := Real.rpow_pos_of_pos hε (α - β)
    positivity
  rw [fractionalSeminormOn_of_eq_top rfl]
  by_cases hMt : fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g = ⊤
  · rw [hMt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCε).ne']
    exact le_top
  have hMm : fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g =
      ENNReal.ofReal (fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g).toReal :=
    (ENNReal.ofReal_toReal hMt).symm
  have hF3 := hK U hU hUb ε hε g hg hMt
  set m := (fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  -- the far pairs: the bound of the seminorm of `g`
  have hF1 : ∀ᵐ q ∂((volume.restrict U).prod (volume.restrict U)),
      ENNReal.ofReal (|g q.1 - g q.2| / euclideanNorm (q.1 - q.2) ^ α) ≤ ENNReal.ofReal m := by
    have h := ENNReal.ae_le_essSup (μ := (volume.restrict (cubeThickening U (3 * ε))).prod
      (volume.restrict (cubeThickening U (3 * ε))))
      (fun q : Vec d × Vec d => ENNReal.ofReal (|g q.1 - g q.2| / euclideanNorm (q.1 - q.2) ^ α))
    rw [← fractionalSeminormOn_of_eq_top rfl g, hMm] at h
    exact Filter.Eventually.filter_mono (ae_mono (Measure.prod_mono
      (Measure.restrict_mono hUV le_rfl) (Measure.restrict_mono hUV le_rfl))) h
  -- the bound of `g - ζ_ε ∗ g`
  have hF2 : ∀ᵐ x ∂(volume.restrict U), |g x - mollifierConv ε g x| ≤ C1 * ε ^ α * m := by
    have h := hC1 U hU hUb ε hε g (fun _ => 0) hg (fun h => absurd h hα1.ne)
    rw [sobolevSeminorm_of_pos_of_lt_one hα0 hα1, hMm, ← ENNReal.ofReal_mul (by positivity)] at h
    rw [eLpNorm_exponent_top (aestronglyMeasurable_sub_mollifierConv hU hUb hε le_top hg)] at h
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x => g x - mollifierConv ε g x)
      (volume.restrict U)] with x hx
    have h5 := hx.trans h
    rw [← ofReal_norm] at h5
    have h6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
    rwa [Real.norm_eq_abs] at h6
  have A1 := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict U)
    (ν := volume.restrict U)).ae hF2
  have A2 := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict U)
    (ν := volume.restrict U)).ae hF2
  have A3 := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict U)
    (ν := volume.restrict U)).ae hF3
  refine essSup_le_of_ae_le _ ?_
  rw [hMm, ← ENNReal.ofReal_mul hCε.le]
  filter_upwards [hF1, A1, A2, A3] with q hq1 hq2 hq3 hq4
  refine ENNReal.ofReal_le_ofReal ?_
  refine div_rpow_le_of_near_far hε hαβ hβ1 (Real.sqrt_nonneg _) hm0 hK0.le hC10.le ?_ ?_ hα0
  · exact fun hlt => hq4 q.2 (by rwa [euclideanNorm_sub_swap])
  · intro hge
    have hr : 0 < euclideanNorm (q.1 - q.2) ^ α := Real.rpow_pos_of_pos
      (lt_of_lt_of_le (by positivity) hge) α
    have h7 := (ENNReal.ofReal_le_ofReal_iff hm0).1 hq1
    rw [div_le_iff₀ hr] at h7
    have h8 := abs_sub_le (mollifierConv ε g q.1) (g q.1) (mollifierConv ε g q.2)
    have h9 := abs_sub_le (g q.1) (g q.2) (mollifierConv ε g q.2)
    have h10 : |g q.1 - mollifierConv ε g q.1| = |mollifierConv ε g q.1 - g q.1| := abs_sub_comm _ _
    have h11 : |g q.2 - mollifierConv ε g q.2| = |mollifierConv ε g q.2 - g q.2| := abs_sub_comm _ _
    have h12 := abs_sub_le (mollifierConv ε g q.1) (g q.2) (mollifierConv ε g q.2)
    have h13 := abs_sub_le (mollifierConv ε g q.1) (g q.1) (g q.2)
    linarith

/-! ## The case `p < ∞`: the near pairs -/

/-- The kernel `|x - y|^{-(d + βp)}` as a function of the pair. -/
theorem measurable_ofReal_euclideanNorm_rpow (e : ℝ) :
    Measurable (fun q : Vec d × Vec d => ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ e)) :=
  ((measurable_euclideanNorm_vec.comp (measurable_fst.sub measurable_snd)).pow_const e).ennreal_ofReal

/-- **The near estimate at one pair.** If `|F(x) - F(y)| ≤ L |x - y| M` whenever `|x - y| < θ`, then
the near integrand at `(x, y)` is at most `L^p M^p |x - y|^{p(1-β) - d}` if `0 < |x - y| < θ`, and
vanishes otherwise. -/
theorem near_integrand_le {θ L β : ℝ} (hL : 0 ≤ L) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {F : Vec d → ℝ} {M : ℝ≥0∞} {x y : Vec d}
    (hb : euclideanNorm (x - y) < θ →
      ‖F x - F y‖ₑ ≤ ENNReal.ofReal (L * euclideanNorm (x - y)) * M) :
    {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < θ}.indicator
        (fun q => ‖F q.1 - F q.2‖ₑ ^ p.toReal *
          ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) (x, y) ≤
      ENNReal.ofReal (L ^ p.toReal) * (M ^ p.toReal *
        {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < θ}.indicator
          (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (p.toReal * (1 - β) - d))) y) := by
  have hP : 0 < p.toReal := by
    have := ENNReal.toReal_mono hpt hp
    simp only [ENNReal.toReal_one] at this
    linarith
  have hr0 : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
  rcases hr0.eq_or_lt with h0 | hpos
  · have hxy := eq_of_euclideanNorm_sub_eq_zero h0.symm
    subst hxy
    refine (Set.indicator_apply_le' (fun _ => ?_) (fun _ => zero_le)).trans zero_le
    show ‖F x - F x‖ₑ ^ p.toReal * _ ≤ 0
    rw [sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hP, zero_mul]
  by_cases hlt : euclideanNorm (x - y) < θ
  · have hmem : (x, y) ∈ {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < θ} := hlt
    have hmem' : y ∈ {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < θ} :=
      ⟨hpos, hlt⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    have h2 := ENNReal.rpow_le_rpow (hb hlt) hP.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg hL hr0) hP.le] at h2
    have h3 : ENNReal.ofReal (euclideanNorm (x - y) ^ p.toReal) *
        ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + β * p.toReal))) =
        ENNReal.ofReal (euclideanNorm (x - y) ^ (p.toReal * (1 - β) - d)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0 _), ← Real.rpow_add hpos]
      congr 2
      ring
    refine (mul_le_mul' h2 le_rfl).trans (le_of_eq ?_)
    rw [Real.mul_rpow hL hr0, ENNReal.ofReal_mul (Real.rpow_nonneg hL _), ← h3]
    ring
  · rw [Set.indicator_of_notMem (show (x, y) ∉ {q : Vec d × Vec d |
      euclideanNorm (q.1 - q.2) < θ} from hlt)]
    exact zero_le

/-- **The near part, `p < ∞`** (AKM 15948-15958): the integral over the near pairs
`|x - y| < ε/2` is at most `C ε^{p(α-β)} [g]_{W^{α,p}(U + 3ε □₀)}^p`. For `x ∈ U` the integral in
`y` is the singular integral `∫_{|y - x| < ε/2} |x - y|^{p(1-β) - d} dy` times
`C ε^{p(α-1) - d} [g]^p_{W^{α,p}(x + 3ε □₀)}`, and the integral in `x` is the Fubini step. -/
theorem exists_lintegral_near_le {α β : ℝ} {p : ℝ≥0∞} (hd : 0 < d) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ g : Vec d → ℝ, MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      ∫⁻ x in U, ∫⁻ y in U, {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 2}.indicator
          (fun q => ‖mollifierConv ε g q.1 - mollifierConv ε g q.2‖ₑ ^ p.toReal *
            ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) (x, y) ≤
        ENNReal.ofReal (C * ε ^ (p.toReal * (α - β))) *
          fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal := by
  have hα1 : α < 1 := hαβ.trans_lt hβ1
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨CT, hCT0, hCT⟩ := exists_enorm_mollifierConv_sub_le_seminorm (d := d) (α := α) (p := p)
    hp hα0.le hα1.le
  obtain ⟨c1, hc1, hc1'⟩ := exists_lintegral_indicator_near_le hd (γ := p.toReal * (1 - β))
    (mul_pos hP0 (by linarith))
  refine ⟨CT ^ p.toReal * c1 * 2 ^ (-(p.toReal * (1 - β))), by positivity, ?_⟩
  intro U hU hUb ε hε g hg
  have hδ : 0 < ε / 2 := by positivity
  have hX : 0 < (3 * ε) ^ d := by positivity
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = CT * ε ^ (α - 1) * ((3 * ε) ^ d) ^ (-(1 / p.toReal)) :=
    ⟨_, rfl⟩
  have hL : 0 ≤ L := by rw [hL_def]; positivity
  have hUV : ∀ x ∈ U, cube x (3 * ε) ⊆ cubeThickening U (3 * ε) := fun x hx =>
    cube_subset_cubeThickening_of_mem hx _
  have hc0 : 0 ≤ c1 * (ε / 2) ^ (p.toReal * (1 - β)) := by positivity
  have hcell : ∀ x ∈ U, ∫⁻ y in U, {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 2}.indicator
          (fun q => ‖mollifierConv ε g q.1 - mollifierConv ε g q.2‖ₑ ^ p.toReal *
            ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) (x, y) ≤
      ENNReal.ofReal (L ^ p.toReal * (c1 * (ε / 2) ^ (p.toReal * (1 - β)))) *
        fractionalSeminormOn α p (cube x (3 * ε)) g ^ p.toReal := by
    intro x hx
    have hf : Measurable (fun y : Vec d => ENNReal.ofReal (euclideanNorm (x - y) ^
        (p.toReal * (1 - β) - d))) :=
      ((measurable_euclideanNorm_vec.comp (measurable_const.sub measurable_id)).pow_const
        _).ennreal_ofReal
    have hm2 := hf.indicator (measurableSet_near x (ε / 2))
    have hb : ∀ y : Vec d, euclideanNorm (x - y) < ε / 2 →
        ‖mollifierConv ε g x - mollifierConv ε g y‖ₑ ≤ ENNReal.ofReal (L * euclideanNorm (x - y)) *
          fractionalSeminormOn α p (cube x (3 * ε)) g := by
      intro y hxy
      have h := hCT U hUb ε hε g (fun _ => 0) hg (fun h => absurd h hα1.ne) x hx y
        (by rwa [euclideanNorm_sub_swap])
      rw [sobolevSeminorm_of_pos_of_lt_one hα0 hα1, euclideanNorm_sub_swap y x, ← hL_def] at h
      exact h
    calc ∫⁻ y in U, {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 2}.indicator
          (fun q => ‖mollifierConv ε g q.1 - mollifierConv ε g q.2‖ₑ ^ p.toReal *
            ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) (x, y)
        ≤ ∫⁻ y in U, ENNReal.ofReal (L ^ p.toReal) *
          (fractionalSeminormOn α p (cube x (3 * ε)) g ^ p.toReal *
            {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < ε / 2}.indicator
              (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (p.toReal * (1 - β) - d))) y) :=
          lintegral_mono fun y => near_integrand_le (F := mollifierConv ε g) hL hp hpt (hb y)
      _ ≤ ∫⁻ y, ENNReal.ofReal (L ^ p.toReal) *
          (fractionalSeminormOn α p (cube x (3 * ε)) g ^ p.toReal *
            {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < ε / 2}.indicator
              (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (p.toReal * (1 - β) - d))) y) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (L ^ p.toReal) *
          (fractionalSeminormOn α p (cube x (3 * ε)) g ^ p.toReal *
            ∫⁻ y, {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < ε / 2}.indicator
              (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (p.toReal * (1 - β) - d))) y) := by
          rw [lintegral_const_mul _ (hm2.const_mul _), lintegral_const_mul _ hm2]
      _ ≤ ENNReal.ofReal (L ^ p.toReal) *
          (fractionalSeminormOn α p (cube x (3 * ε)) g ^ p.toReal *
            ENNReal.ofReal (c1 * (ε / 2) ^ (p.toReal * (1 - β)))) := by
          gcongr
          exact hc1' _ hδ x
      _ = _ := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hL _)]
          ring
  have hfub := lintegral_sobolevSeminorm_cube_rpow_le (g := g) (Dg := fun _ => 0) hU.measurableSet
    (measurableSet_cubeThickening _ _) (by positivity) hUV hP0 hα0.le hg.aestronglyMeasurable
    (fun h => absurd h (not_le.2 hα1))
  simp only [sobolevSeminorm_of_pos_of_lt_one hα0 hα1] at hfub
  have hreal : L ^ p.toReal * (c1 * (ε / 2) ^ (p.toReal * (1 - β))) * (3 * ε) ^ d =
      CT ^ p.toReal * c1 * 2 ^ (-(p.toReal * (1 - β))) * ε ^ (p.toReal * (α - β)) := by
    have e1 : (((3 * ε) ^ d) ^ (-(1 / p.toReal))) ^ p.toReal = ((3 * ε) ^ d)⁻¹ := by
      rw [← Real.rpow_mul hX.le, neg_mul, one_div_mul_cancel hP0.ne', Real.rpow_neg_one]
    have e2 : (CT * ε ^ (α - 1)) ^ p.toReal = CT ^ p.toReal * ε ^ (p.toReal * (α - 1)) := by
      rw [Real.mul_rpow hCT0.le (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le, mul_comm (α - 1)]
    have e3 : (ε / 2) ^ (p.toReal * (1 - β)) =
        ε ^ (p.toReal * (1 - β)) * 2 ^ (-(p.toReal * (1 - β))) := by
      rw [Real.div_rpow hε.le (by norm_num), Real.rpow_neg (by norm_num)]
      ring
    have e4 : ε ^ (p.toReal * (α - 1)) * ε ^ (p.toReal * (1 - β)) = ε ^ (p.toReal * (α - β)) := by
      rw [← Real.rpow_add hε]
      congr 1
      ring
    rw [hL_def, Real.mul_rpow (by positivity) (Real.rpow_nonneg hX.le _), e1, e2, e3, ← e4]
    calc _ = CT ^ p.toReal * c1 * 2 ^ (-(p.toReal * (1 - β))) *
          (ε ^ (p.toReal * (α - 1)) * ε ^ (p.toReal * (1 - β))) *
            (((3 * ε) ^ d)⁻¹ * (3 * ε) ^ d) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hX.ne', mul_one]
  calc ∫⁻ x in U, ∫⁻ y in U, {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 2}.indicator
          (fun q => ‖mollifierConv ε g q.1 - mollifierConv ε g q.2‖ₑ ^ p.toReal *
            ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) (x, y)
      ≤ ∫⁻ x in U, ENNReal.ofReal (L ^ p.toReal * (c1 * (ε / 2) ^ (p.toReal * (1 - β)))) *
          fractionalSeminormOn α p (cube x (3 * ε)) g ^ p.toReal :=
        setLIntegral_mono' hU.measurableSet hcell
    _ = ENNReal.ofReal (L ^ p.toReal * (c1 * (ε / 2) ^ (p.toReal * (1 - β)))) *
          ∫⁻ x in U, fractionalSeminormOn α p (cube x (3 * ε)) g ^ p.toReal :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (L ^ p.toReal * (c1 * (ε / 2) ^ (p.toReal * (1 - β)))) *
          (ENNReal.ofReal ((3 * ε) ^ d) *
            fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal) :=
        mul_le_mul' le_rfl hfub
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hL _) hc0), hreal]

end QSH
