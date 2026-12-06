import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68b
import QuantitativeStochasticHomogenization.Ch06.Sec02.SingularIntegrals

/-!
# Section 6.2: the second bound (6.32) of Lemma 6.8, fractional case `0 < α ≤ β < 1`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, proof of Lemma 6.8, second step.

For `0 < α ≤ β < 1`, `1 ≤ p ≤ ∞`, a bounded open set `U`, `ε > 0` and `g ∈ L^p(U + 3ε □₀)`,
`[ζ_ε ∗ g]_{W^{β,p}(U)} ≤ C ε^{α-β} [g]_{W^{α,p}(U + 3ε □₀)}`.

The pairs `(x, y) ∈ U × U` are cut into the near pairs, `|x - y| < ε / 4`, and the far pairs.
For a near pair with `x` in a cell `z + (ε/4) □₀` the difference `(ζ_ε ∗ g)(x) - (ζ_ε ∗ g)(y)` is
bounded by the Lipschitz constant of `ζ_ε` times the `L^1` norm of `g - (g)_Q` on the cube
`Q = z + (11 ε / 4) □₀` (`enorm_mollifierConv_sub_le_of_cell`); for a far pair it is bounded by
`|g(x) - (ζ_ε ∗ g)(x)| + |g(x) - g(y)| + |g(y) - (ζ_ε ∗ g)(y)|`, which is estimated by the first bound
of Lemma 6.8 and the seminorm of `g`.  For `p < ∞` the near pairs lead to the singular integral
`∫_{|z| < ε/4} |z|^{p(1-β) - d} dz` (`SingularIntegrals.lean`).
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

/-- The Euclidean norm is measurable. -/
theorem measurable_euclideanNorm_vec : Measurable (fun z : Vec d => euclideanNorm z) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- The Euclidean norm of a difference is symmetric. -/
theorem euclideanNorm_sub_swap (a b : Vec d) : euclideanNorm (a - b) = euclideanNorm (b - a) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

/-- The cube of side `11 ε / 4` around the center of a cell lies in `U + 3 ε □₀`. -/
theorem cube_cell_subset_cubeThickening {U : Set (Vec d)} {ε : ℝ} (n : LatticeIndex d)
    (hn : mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)) :
    cube (mollifierCellCenter ε n) (11 * (ε / 4)) ⊆ cubeThickening U (3 * ε) := by
  have h := cube_subset_cubeThickening_add (z := mollifierCellCenter ε n) (r := ε / 4) hn
    (11 * (ε / 4))
  have e : ε / 4 + 11 * (ε / 4) = 3 * ε := by ring
  rwa [e] at h

/-- **The near estimate for one cell.** If `x` lies in the cell `z + (ε/4) □₀`, `|y - x| < ε/4`
and `ζ_ε` has the Lipschitz constant `L0 ε^{-d-1}`, then
`‖(ζ_ε ∗ g)(x) - (ζ_ε ∗ g)(y)‖ ≤ L0 ε^{-d-1} |x - y| ‖g - (g)_Q‖_{L^p(Q)} |Q|^{1 - 1/p}`. -/
theorem enorm_mollifierConv_sub_le_near {ε L0 : ℝ} (hε : 0 < ε)
    (hL : ∀ a b : Vec d, |scaledMollifier ε a - scaledMollifier ε b| ≤
      L0 * (ε ^ d)⁻¹ * ε⁻¹ * ‖a - b‖) (hL0 : 0 ≤ L0) {p : ℝ≥0∞} (hp : 1 ≤ p) {z x y : Vec d}
    (hx : x ∈ cube z (ε / 4)) (hxy : euclideanNorm (y - x) < ε / 4) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cube z (11 * (ε / 4))))) :
    ‖mollifierConv ε g x - mollifierConv ε g y‖ₑ ≤
      ENNReal.ofReal (L0 * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (x - y)) *
        (eLpNorm (fun w => g w - ⨍ v in cube z (11 * (ε / 4)), g v) p
            (volume.restrict (cube z (11 * (ε / 4)))) *
          volume (cube z (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) := by
  refine (enorm_mollifierConv_sub_le_of_cell hε hL hp hx hxy hg).trans ?_
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mollifier_norm_le_euclideanNorm _) (by positivity))) le_rfl

/-! ## The case `p = ∞` -/

/-- **Near pairs, `p = ∞`**: for almost every `x ∈ U` and every `y` with `|y - x| < ε/4`,
`|(ζ_ε ∗ g)(x) - (ζ_ε ∗ g)(y)| ≤ K ε^{α-1} |x - y| [g]_{W^{α,∞}(U + 3ε □₀)}`. -/
theorem exists_ae_abs_mollifierConv_sub_le_top {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : Set (Vec d)), IsOpen U → ∀ ε : ℝ, 0 < ε → ∀ g : Vec d → ℝ,
      MemLp g ⊤ (volume.restrict (cubeThickening U (3 * ε))) →
      fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g ≠ ⊤ →
      ∀ᵐ x ∂(volume.restrict U), ∀ y : Vec d, euclideanNorm (y - x) < ε / 4 →
        |mollifierConv ε g x - mollifierConv ε g y| ≤
          K * ε ^ (α - 1) * euclideanNorm (x - y) *
            (fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g).toReal := by
  obtain ⟨L0, hL0, hL⟩ := exists_abs_scaledMollifier_sub_le (d := d)
  obtain ⟨CP, hCP0, hCP⟩ := exists_eLpNorm_sub_setAverage_cube_le (d := d) (α := α) (p := ⊤)
    le_top hα0.le hα1.le
  refine ⟨L0 * CP * (11 / 4) ^ d * (11 / 4) ^ α, by positivity, fun U hU ε hε g hg hM => ?_⟩
  have hδ : 0 < ε / 4 := by positivity
  refine Filter.Eventually.filter_mono (ae_mono (volume_restrict_le_sum_cubes hδ U)) ?_
  rw [Measure.ae_sum_eq, Filter.eventually_iSup]
  intro n
  filter_upwards [ae_restrict_mem (hU.measurableSet.inter (measurableSet_cube_eq
    (mollifierCellCenter ε n.1) (ε / 4)))] with x hx y hxy
  have hQV := cube_cell_subset_cubeThickening n.1 n.2
  have hgQ := hg.mono_measure (Measure.restrict_mono hQV le_rfl)
  have h1 := enorm_mollifierConv_sub_le_near hε (hL ε hε) hL0.le le_top hx.2 hxy hgQ
  have h2 := hCP (mollifierCellCenter ε n.1) (11 * (ε / 4)) (by positivity) g (fun _ => 0) hgQ
    (fun h => absurd h hα1.ne)
  rw [sobolevSeminorm_of_pos_of_lt_one hα0 hα1] at h2
  have h3 := fractionalSeminormOn_mono (α := α) (p := ⊤) hQV g
  have hMm : fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g =
      ENNReal.ofReal (fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g).toReal :=
    (ENNReal.ofReal_toReal hM).symm
  set m := (fractionalSeminormOn α ⊤ (cubeThickening U (3 * ε)) g).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hs0 : 0 ≤ 11 * (ε / 4) := by positivity
  have hvol : volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) =
      ENNReal.ofReal ((11 * (ε / 4)) ^ d) := by
    rw [volume_cube_eq_ofReal_pow, ENNReal.ofReal_pow hs0]
  rw [ENNReal.toReal_top, div_zero, sub_zero, ENNReal.rpow_one, hvol] at h1
  have hr0 : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
  have hΛr : 0 ≤ L0 * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (x - y) :=
    mul_nonneg (by positivity) hr0
  have hB : 0 ≤ CP * (11 * (ε / 4)) ^ α := by positivity
  have h4 : ‖mollifierConv ε g x - mollifierConv ε g y‖ₑ ≤
      ENNReal.ofReal (L0 * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (x - y) *
        (CP * (11 * (ε / 4)) ^ α * m * (11 * (ε / 4)) ^ d)) := by
    calc _ ≤ _ := h1
      _ ≤ ENNReal.ofReal (L0 * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (x - y)) *
          ((ENNReal.ofReal (CP * (11 * (ε / 4)) ^ α) * ENNReal.ofReal m) *
            ENNReal.ofReal ((11 * (ε / 4)) ^ d)) := by
        gcongr
        exact h2.trans (mul_le_mul' le_rfl (h3.trans hMm.le))
      _ = _ := by
        rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (mul_nonneg hB hm0),
          ← ENNReal.ofReal_mul hΛr]
  have h5 : ENNReal.ofReal ‖mollifierConv ε g x - mollifierConv ε g y‖ ≤
      ENNReal.ofReal (L0 * (ε ^ d)⁻¹ * ε⁻¹ * euclideanNorm (x - y) *
        (CP * (11 * (ε / 4)) ^ α * m * (11 * (ε / 4)) ^ d)) := by rwa [ofReal_norm]
  have h6 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΛr (by positivity))).1 h5
  rw [Real.norm_eq_abs] at h6
  refine h6.trans (le_of_eq ?_)
  rw [show 11 * (ε / 4) = 11 / 4 * ε by ring, Real.mul_rpow (by norm_num) hε.le, mul_pow,
    Real.rpow_sub_one hε.ne']
  field_simp

/-- The real estimate for a pair `(x, y)` with `r = |x - y|`, `p = ∞`. -/
theorem div_rpow_le_of_near_far {α β ε C1 K r m a : ℝ} (hε : 0 < ε) (hαβ : α ≤ β) (hβ1 : β < 1)
    (hr : 0 ≤ r) (hm : 0 ≤ m) (hK : 0 ≤ K) (hC1 : 0 ≤ C1)
    (hnear : r < ε / 4 → a ≤ K * ε ^ (α - 1) * r * m)
    (hfar : ε / 4 ≤ r → a ≤ 2 * C1 * ε ^ α * m + m * r ^ α) (hα0 : 0 < α) :
    a / r ^ β ≤ (K * 4 ^ (β - 1) + 2 * C1 * 4 ^ β + 4 ^ (β - α)) * ε ^ (α - β) * m := by
  have hθ : ∀ s : ℝ, (ε / 4) ^ s = ε ^ s * 4 ^ (-s) := fun s => by
    rw [Real.div_rpow hε.le (by norm_num), Real.rpow_neg (by norm_num)]
    ring
  have h4 : ∀ s : ℝ, 0 < (4 : ℝ) ^ s := fun s => Real.rpow_pos_of_pos (by norm_num) s
  have hε' : ∀ s : ℝ, 0 < ε ^ s := fun s => Real.rpow_pos_of_pos hε s
  rcases lt_or_ge r (ε / 4) with hlt | hge
  · rcases hr.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), div_zero]
      have := h4 (β - 1)
      have := h4 β
      have := h4 (β - α)
      have := hε' (α - β)
      positivity
    · have e1 : r / r ^ β = r ^ (1 - β) := by rw [Real.rpow_sub hpos, Real.rpow_one]
      have e2 : r ^ (1 - β) ≤ (ε / 4) ^ (1 - β) :=
        Real.rpow_le_rpow hr hlt.le (by linarith)
      have e3 : ε ^ (α - 1) * (ε / 4) ^ (1 - β) = 4 ^ (β - 1) * ε ^ (α - β) := by
        rw [hθ, ← mul_assoc, ← Real.rpow_add hε, show -(1 - β) = β - 1 by ring,
          show α - 1 + (1 - β) = α - β by ring]
        ring
      have hrb : 0 < r ^ β := Real.rpow_pos_of_pos hpos β
      calc a / r ^ β ≤ K * ε ^ (α - 1) * r * m / r ^ β := by
            gcongr
            exact hnear hlt
        _ = K * ε ^ (α - 1) * m * (r / r ^ β) := by ring
        _ ≤ K * ε ^ (α - 1) * m * (ε / 4) ^ (1 - β) := by
            rw [e1]
            gcongr
        _ = K * (4 ^ (β - 1) * ε ^ (α - β)) * m := by rw [← e3]; ring
        _ ≤ _ := by
            have h1 := h4 β
            have h2 := h4 (β - α)
            have h3 := hε' (α - β)
            have h5 : 0 ≤ 2 * C1 * 4 ^ β := by positivity
            have h6 : 0 ≤ (4 : ℝ) ^ (β - α) := h2.le
            nlinarith [mul_nonneg (mul_nonneg h5 h3.le) hm, mul_nonneg (mul_nonneg h6 h3.le) hm]
  · have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hge
    have hrb : 0 < r ^ β := Real.rpow_pos_of_pos hrpos β
    have e1 : (ε / 4) ^ β ≤ r ^ β := Real.rpow_le_rpow (by positivity) hge (by linarith)
    have e2 : r ^ (α - β) ≤ (ε / 4) ^ (α - β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
    have e3 : r ^ α / r ^ β = r ^ (α - β) := (Real.rpow_sub hrpos α β).symm
    have e4 : ε ^ α * (ε / 4) ^ (-β) = 4 ^ β * ε ^ (α - β) := by
      rw [hθ, neg_neg, ← mul_assoc, ← Real.rpow_add hε, show α + -β = α - β by ring]
      ring
    have e5 : (ε / 4) ^ (α - β) = 4 ^ (β - α) * ε ^ (α - β) := by
      rw [hθ, show -(α - β) = β - α by ring]
      ring
    have hb : 0 < (ε / 4) ^ β := Real.rpow_pos_of_pos (by positivity) β
    have e6 : ((ε / 4) ^ β)⁻¹ = (ε / 4) ^ (-β) := (Real.rpow_neg (by positivity) β).symm
    calc a / r ^ β ≤ (2 * C1 * ε ^ α * m + m * r ^ α) / r ^ β := by gcongr; exact hfar hge
      _ = 2 * C1 * ε ^ α * m / r ^ β + m * (r ^ α / r ^ β) := by ring
      _ ≤ 2 * C1 * ε ^ α * m / (ε / 4) ^ β + m * (ε / 4) ^ (α - β) := by
          gcongr
          rw [e3]
          exact e2
      _ = 2 * C1 * (ε ^ α * (ε / 4) ^ (-β)) * m + m * (ε / 4) ^ (α - β) := by
          rw [div_eq_mul_inv, e6]; ring
      _ = 2 * C1 * 4 ^ β * ε ^ (α - β) * m + 4 ^ (β - α) * ε ^ (α - β) * m := by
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
  have h4 : ∀ s : ℝ, 0 < (4 : ℝ) ^ s := fun s => Real.rpow_pos_of_pos (by norm_num) s
  refine ⟨K * 4 ^ (β - 1) + 2 * C1 * 4 ^ β + 4 ^ (β - α), by
    have := h4 (β - 1); have := h4 β; have := h4 (β - α); positivity, ?_⟩
  intro U hU hUb ε hε g hg
  have hUV : U ⊆ cubeThickening U (3 * ε) := subset_cubeThickening (by positivity)
  have hCε : 0 < (K * 4 ^ (β - 1) + 2 * C1 * 4 ^ β + 4 ^ (β - α)) * ε ^ (α - β) := by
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
  have hF3 := hK U hU ε hε g hg hMt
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

/-- **The near estimate at one pair.** For `x` in the cell `z + (ε/4) □₀` the near integrand at
`(x, y)` is at most `Λ^p (‖g - (g)_Q‖_{L^p(Q)} |Q|^{1-1/p})^p |x - y|^{p(1-β) - d}` if
`0 < |x - y| < ε/4`, and vanishes otherwise. -/
theorem near_integrand_le {ε L0 β : ℝ} (hε : 0 < ε)
    (hL : ∀ a b : Vec d, |scaledMollifier ε a - scaledMollifier ε b| ≤
      L0 * (ε ^ d)⁻¹ * ε⁻¹ * ‖a - b‖) (hL0 : 0 ≤ L0) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {z x y : Vec d} (hx : x ∈ cube z (ε / 4)) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cube z (11 * (ε / 4))))) :
    {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 4}.indicator
        (fun q => ‖mollifierConv ε g q.1 - mollifierConv ε g q.2‖ₑ ^ p.toReal *
          ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) (x, y) ≤
      ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal) *
        ((eLpNorm (fun w => g w - ⨍ v in cube z (11 * (ε / 4)), g v) p
            (volume.restrict (cube z (11 * (ε / 4)))) *
          volume (cube z (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) ^ p.toReal *
        {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < ε / 4}.indicator
          (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (p.toReal * (1 - β) - d))) y) := by
  have hP : 0 < p.toReal := by
    have := ENNReal.toReal_mono hpt hp
    simp only [ENNReal.toReal_one] at this
    linarith
  have hr0 : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
  have hΛ0 : 0 ≤ L0 * (ε ^ d)⁻¹ * ε⁻¹ := by positivity
  rcases hr0.eq_or_lt with h0 | hpos
  · have hxy := eq_of_euclideanNorm_sub_eq_zero h0.symm
    subst hxy
    refine (Set.indicator_apply_le' (fun _ => ?_) (fun _ => zero_le)).trans zero_le
    show ‖mollifierConv ε g x - mollifierConv ε g x‖ₑ ^ p.toReal * _ ≤ 0
    rw [sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hP, zero_mul]
  by_cases hlt : euclideanNorm (x - y) < ε / 4
  · have hmem : (x, y) ∈ {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 4} := hlt
    have hmem' : y ∈ {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < ε / 4} :=
      ⟨hpos, hlt⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    have h1 := enorm_mollifierConv_sub_le_near hε hL hL0 hp hx
      (by rwa [euclideanNorm_sub_swap]) hg
    have h2 := ENNReal.rpow_le_rpow h1 hP.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg hΛ0 hr0) hP.le] at h2
    have h3 : ENNReal.ofReal (euclideanNorm (x - y) ^ p.toReal) *
        ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + β * p.toReal))) =
        ENNReal.ofReal (euclideanNorm (x - y) ^ (p.toReal * (1 - β) - d)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0 _), ← Real.rpow_add hpos]
      congr 2
      ring
    refine (mul_le_mul' h2 le_rfl).trans (le_of_eq ?_)
    rw [Real.mul_rpow hΛ0 hr0, ENNReal.ofReal_mul (Real.rpow_nonneg hΛ0 _), ← h3]
    ring
  · rw [Set.indicator_of_notMem (show (x, y) ∉ {q : Vec d × Vec d |
      euclideanNorm (q.1 - q.2) < ε / 4} from hlt)]
    exact zero_le

/-- The constants of the near part combine to `C ε^{p(α-β)}`. -/
theorem near_const_eq {ε L0 CT c1 α β P : ℝ} (hε : 0 < ε) (hL0 : 0 ≤ L0) (hCT : 0 ≤ CT) :
    (L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ P * ((11 * (ε / 4)) ^ d) ^ P * (c1 * (ε / 4) ^ (P * (1 - β))) *
      (CT * (11 * (ε / 4)) ^ α) ^ P * 11 ^ d =
    ((L0 * CT * (11 / 4) ^ d * (11 / 4) ^ α) ^ P * c1 * 4 ^ (-(P * (1 - β))) * 11 ^ d) *
      ε ^ (P * (α - β)) := by
  have hs : 11 * (ε / 4) = 11 / 4 * ε := by ring
  have h1 : (L0 * (ε ^ d)⁻¹ * ε⁻¹) * (11 * (ε / 4)) ^ d * (CT * (11 * (ε / 4)) ^ α) =
      (L0 * CT * (11 / 4) ^ d * (11 / 4) ^ α) * ε ^ (α - 1) := by
    rw [hs, mul_pow, Real.mul_rpow (by norm_num) hε.le, Real.rpow_sub_one hε.ne']
    field_simp
  have h2 : (L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ P * ((11 * (ε / 4)) ^ d) ^ P * (CT * (11 * (ε / 4)) ^ α) ^ P =
      (L0 * CT * (11 / 4) ^ d * (11 / 4) ^ α) ^ P * ε ^ (P * (α - 1)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
      (by positivity), h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hε.le _),
      ← Real.rpow_mul hε.le, mul_comm (α - 1) P]
  have h3 : (ε / 4) ^ (P * (1 - β)) = ε ^ (P * (1 - β)) * 4 ^ (-(P * (1 - β))) := by
    rw [Real.div_rpow hε.le (by norm_num), Real.rpow_neg (by norm_num)]
    ring
  have h4 : ε ^ (P * (α - 1)) * ε ^ (P * (1 - β)) = ε ^ (P * (α - β)) := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  calc _ = ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ P * ((11 * (ε / 4)) ^ d) ^ P *
        (CT * (11 * (ε / 4)) ^ α) ^ P) * (c1 * (ε / 4) ^ (P * (1 - β))) * 11 ^ d := by ring
    _ = _ := by
      rw [h2, h3, ← h4]
      ring

/-- **The near part, `p < ∞`**: the integral over the near pairs is at most
`C ε^{p(α-β)} [g]_{W^{α,p}(U + 3ε □₀)}^p`. -/
theorem exists_lintegral_near_le {α β : ℝ} {p : ℝ≥0∞} (hd : 0 < d) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → ∀ ε : ℝ, 0 < ε → ∀ g : Vec d → ℝ,
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      ∫⁻ x in U, ∫⁻ y in U, {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 4}.indicator
          (fun q => ‖mollifierConv ε g q.1 - mollifierConv ε g q.2‖ₑ ^ p.toReal *
            ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) (x, y) ≤
        ENNReal.ofReal (C * ε ^ (p.toReal * (α - β))) *
          fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal := by
  have hα1 : α < 1 := hαβ.trans_lt hβ1
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨L0, hL0, hL⟩ := exists_abs_scaledMollifier_sub_le (d := d)
  obtain ⟨CT, hCT0, hCT⟩ := tsum_eLpNorm_sub_setAverage_cube_rpow_le (d := d) (α := α) hp hpt
    hα0.le hα1.le
  obtain ⟨c1, hc1, hc1'⟩ := exists_lintegral_indicator_near_le hd (γ := p.toReal * (1 - β))
    (mul_pos hP0 (by linarith))
  refine ⟨(L0 * CT * (11 / 4) ^ d * (11 / 4) ^ α) ^ p.toReal * c1 *
    4 ^ (-(p.toReal * (1 - β))) * 11 ^ d, by positivity, ?_⟩
  intro U hU ε hε g hg
  have hδ : 0 < ε / 4 := by positivity
  have hs0 : 0 < 11 * (ε / 4) := by positivity
  set I := fun (x : Vec d) => ∫⁻ y in U, {q : Vec d × Vec d | euclideanNorm (q.1 - q.2) < ε / 4}.indicator
          (fun q => ‖mollifierConv ε g q.1 - mollifierConv ε g q.2‖ₑ ^ p.toReal *
            ENNReal.ofReal (euclideanNorm (q.1 - q.2) ^ (-((d : ℝ) + β * p.toReal)))) (x, y) with hI
  set e : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)} → ℝ≥0∞ :=
    fun n => eLpNorm (fun x => g x - ⨍ y in cube (mollifierCellCenter ε n.1) (11 * (ε / 4)), g y) p
      (volume.restrict (cube (mollifierCellCenter ε n.1) (11 * (ε / 4)))) with he
  have hvol : ∀ n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
      volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) =
        ENNReal.ofReal ((11 * (ε / 4)) ^ d) := fun n => by
    rw [volume_cube_eq_ofReal_pow, ENNReal.ofReal_pow hs0.le]
  have hcell : ∀ n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
      ∀ x ∈ U ∩ cube (mollifierCellCenter ε n.1) (ε / 4),
      I x ≤ ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal) *
        ((e n * volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) ^
          p.toReal * ENNReal.ofReal (c1 * (ε / 4) ^ (p.toReal * (1 - β)))) := by
    intro n x hx
    have hgQ := hg.mono_measure (Measure.restrict_mono
      (cube_cell_subset_cubeThickening n.1 n.2) le_rfl)
    have hf : Measurable (fun y : Vec d => ENNReal.ofReal (euclideanNorm (x - y) ^
        (p.toReal * (1 - β) - d))) :=
      ((measurable_euclideanNorm_vec.comp (measurable_const.sub measurable_id)).pow_const _).ennreal_ofReal
    have hm2 := hf.indicator (measurableSet_near x (ε / 4))
    calc I x ≤ ∫⁻ y in U, ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal) *
          ((e n * volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) ^
            p.toReal * {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < ε / 4}.indicator
              (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (p.toReal * (1 - β) - d))) y) :=
          lintegral_mono fun y => near_integrand_le hε (hL ε hε) hL0.le hp hpt hx.2 hgQ
      _ ≤ ∫⁻ y, ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal) *
          ((e n * volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) ^
            p.toReal * {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < ε / 4}.indicator
              (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (p.toReal * (1 - β) - d))) y) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal) *
          ((e n * volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) ^
            p.toReal * ∫⁻ y, {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < ε / 4}.indicator
              (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (p.toReal * (1 - β) - d))) y) := by
          rw [lintegral_const_mul _ (hm2.const_mul _), lintegral_const_mul _ hm2]
      _ ≤ _ := by
          gcongr
          exact hc1' _ hδ x
  have h3 := hCT (ε / 4) 11 hδ (by norm_num)
    {n : LatticeIndex d | mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)}
    (cubeThickening U (3 * ε)) (fun n => cube_cell_subset_cubeThickening n.1 n.2) g (fun _ => 0) hg
    (fun h => absurd h hα1.ne)
  have h5 : ⌈(11 : ℝ)⌉₊ = 11 := by norm_num
  rw [h5, sobolevSeminorm_of_pos_of_lt_one hα0 hα1] at h3
  have hA0 : ENNReal.ofReal ((11 * (ε / 4)) ^ d) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hkey : ∀ n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
      ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal) *
        ((e n * volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) ^
          p.toReal * ENNReal.ofReal (c1 * (ε / 4) ^ (p.toReal * (1 - β)))) *
        ENNReal.ofReal ((11 * (ε / 4)) ^ d) =
      ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal * ((11 * (ε / 4)) ^ d) ^ p.toReal *
        (c1 * (ε / 4) ^ (p.toReal * (1 - β)))) * e n ^ p.toReal := by
    intro n
    have h1 : (ENNReal.ofReal ((11 * (ε / 4)) ^ d) ^ (1 - 1 / p.toReal)) ^ p.toReal *
        ENNReal.ofReal ((11 * (ε / 4)) ^ d) = ENNReal.ofReal (((11 * (ε / 4)) ^ d) ^ p.toReal) := by
      have h2 : ENNReal.ofReal ((11 * (ε / 4)) ^ d) ^ (p.toReal - 1) *
          ENNReal.ofReal ((11 * (ε / 4)) ^ d) = ENNReal.ofReal ((11 * (ε / 4)) ^ d) ^ p.toReal := by
        calc _ = ENNReal.ofReal ((11 * (ε / 4)) ^ d) ^ (p.toReal - 1) *
              ENNReal.ofReal ((11 * (ε / 4)) ^ d) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
          _ = ENNReal.ofReal ((11 * (ε / 4)) ^ d) ^ (p.toReal - 1 + 1) :=
              (ENNReal.rpow_add _ _ hA0 ENNReal.ofReal_ne_top).symm
          _ = _ := by rw [sub_add_cancel]
      rw [← ENNReal.rpow_mul, show (1 - 1 / p.toReal) * p.toReal = p.toReal - 1 by field_simp, h2,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hP0.le]
    rw [hvol n, ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
    calc _ = ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal) *
          ENNReal.ofReal (c1 * (ε / 4) ^ (p.toReal * (1 - β))) *
          ((ENNReal.ofReal ((11 * (ε / 4)) ^ d) ^ (1 - 1 / p.toReal)) ^ p.toReal *
            ENNReal.ofReal ((11 * (ε / 4)) ^ d)) * e n ^ p.toReal := by ring
      _ = _ := by
        rw [h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
  have hW : ∀ n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
      MeasurableSet (U ∩ cube (mollifierCellCenter ε n.1) (ε / 4)) := fun n =>
    hU.measurableSet.inter (measurableSet_cube_eq _ _)
  have hNr : ((11 ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((11 : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  calc ∫⁻ x in U, I x
      ≤ ∑' n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
          ∫⁻ x in U ∩ cube (mollifierCellCenter ε n.1) (ε / 4), I x :=
        lintegral_le_tsum_lintegral_cubes hδ U I
    _ ≤ ∑' n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
          ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal) *
            ((e n * volume (cube (mollifierCellCenter ε n.1) (11 * (ε / 4))) ^ (1 - 1 / p.toReal)) ^
              p.toReal * ENNReal.ofReal (c1 * (ε / 4) ^ (p.toReal * (1 - β)))) *
            ENNReal.ofReal ((11 * (ε / 4)) ^ d) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        refine (setLIntegral_mono' (hW n) (hcell n)).trans ?_
        rw [setLIntegral_const]
        gcongr
        rw [← hvol n]
        exact measure_mono (Set.inter_subset_right.trans (cube_subset_cube_of_le _ (by linarith)))
    _ = ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal * ((11 * (ε / 4)) ^ d) ^ p.toReal *
          (c1 * (ε / 4) ^ (p.toReal * (1 - β)))) *
        ∑' n : {n : LatticeIndex d // mollifierCellCenter ε n ∈ cubeThickening U (ε / 4)},
          e n ^ p.toReal := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr hkey
    _ ≤ ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal * ((11 * (ε / 4)) ^ d) ^ p.toReal *
          (c1 * (ε / 4) ^ (p.toReal * (1 - β)))) *
        (ENNReal.ofReal ((CT * (11 * (ε / 4)) ^ α) ^ p.toReal) * ((11 ^ d : ℕ) : ℝ≥0∞) *
          fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal) := by
        gcongr
        exact h3
    _ = ENNReal.ofReal ((L0 * (ε ^ d)⁻¹ * ε⁻¹) ^ p.toReal * ((11 * (ε / 4)) ^ d) ^ p.toReal *
          (c1 * (ε / 4) ^ (p.toReal * (1 - β))) * (CT * (11 * (ε / 4)) ^ α) ^ p.toReal * 11 ^ d) *
        fractionalSeminormOn α p (cubeThickening U (3 * ε)) g ^ p.toReal := by
        rw [hNr, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by rw [near_const_eq hε hL0.le hCT0.le]

end QSH
