import QuantitativeStochasticHomogenization.AppE.PropositionE3Of
import QuantitativeStochasticHomogenization.AppE.PropositionE3Energy
import QuantitativeStochasticHomogenization.AppC.LipschitzKappa

/-!
# Proposition E.3, card E3-8: the inputs

FILL (library; the proof of Proposition E.3, AKM.txt 30267-30288, is "based on the parabolic
De Giorgi–Nash–Moser theory", without details). Plan ref e3plan, steps 3 and 6. This file proves
two of the three inputs collected in `PropositionE3Inputs` (AppE/PropositionE3Of.lean):

* `exteriorDensity_of_isLipschitzDomain`: the exterior density `ExteriorDensity` for
  `Ω = U × (t₀, t₁)`, with `η = 4^{-d}/(2κ)` and `κ` the boundary density constant of `U`
  (`exterior_kappa_lt_top`, AppC). A point of `Q_{ρ/4}(z)` outside `Ω` is either before `t₀`,
  and then the whole lower window `Q⁻_ρ(z)` lies before `t₀`, or outside `U`, and then
  `B_{ρ/2}(z_x) \ U` contains `B_{ρ/8}(p) \ U` for a point `p` with `B_{ρ/8}(p) ∩ U = ∅` or
  `p ∈ ∂U` (a frontier point on a segment).
* `localLinftyBound_of_crossingEnergy`: the local `L^∞` bound `LocalLinftyBound`, from the
  De Giorgi bound (card E3-4, `E3.deGiorgi_essSupNorm_le`) applied to the extensions by zero of
  `(±u - k)₊`, `k = sup_{Q_ρ(z) ∩ Ω} |ψ|`, whose energy inequalities are card E3-3
  (`E3.hasDeGiorgiEnergy_posPart`, `E3.hasDeGiorgiEnergy_negPart`) on cylinders above `t₀`.
  The cylinders that cross `t₀` enter as the named hypothesis `CrossingTruncationEnergy`
  (the energy inequalities there need the initial trace of `u`; card E3-3e).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The exterior density -/

private theorem volume_prod_e38 (A : Set (Vec d)) (B : Set ℝ) :
    volume (A ×ˢ B) = volume A * volume B := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]

private theorem euclideanNorm_sub_le_e38 (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  have := PDE.vecEuclideanNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

/-- The lower window is the product `B_{ρ/2}(z_x) × (z_t - 3ρ²/4, z_t - ρ²/2)`. -/
theorem lowerWindow_eq_prod (z : Vec d × ℝ) (ρ : ℝ) :
    lowerWindow z ρ = ball z.1 (ρ / 2) ×ˢ Ioo (z.2 - 3 * ρ ^ 2 / 4) (z.2 - ρ ^ 2 / 2) :=
  rfl

/-- A point `p ∉ U` near a point of `U` gives a frontier point of `U` near `p`: if
`q ∈ U ∩ B_s(p)` and `p ∉ U`, then some `y ∈ frontier U` has `|y - p| < s` (the segment
`[p, q]` is connected). -/
theorem exists_frontier_near {U : Set (Vec d)} (hU : IsOpen U) {p q : Vec d} {s : ℝ}
    (hp : p ∉ U) (hq : q ∈ U) (hpq : euclideanNorm (q - p) < s) :
    ∃ y ∈ frontier U, euclideanNorm (y - p) < s := by
  by_cases hpf : p ∈ frontier U
  · refine ⟨p, hpf, ?_⟩
    rw [sub_self]
    exact lt_of_le_of_lt (by simp [euclideanNorm, euclideanSq, dot]) hpq
  have hseg : ∀ y ∈ segment ℝ p q, euclideanNorm (y - p) < s := by
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    rw [add_sub_cancel_left, E3Balls.euclideanNorm_smul', abs_of_nonneg hθ.1]
    by_cases h0 : θ = 0
    · rw [h0, zero_mul]
      exact lt_of_le_of_lt (PDE.vecEuclideanNorm_nonneg _) hpq
    · calc θ * euclideanNorm (q - p) ≤ 1 * euclideanNorm (q - p) :=
            mul_le_mul_of_nonneg_right hθ.2 (PDE.vecEuclideanNorm_nonneg _)
        _ < s := by rwa [one_mul]
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  have hpc : p ∈ (closure U)ᶜ := by
    intro hc
    refine hpf ?_
    rw [frontier, hU.interior_eq]
    exact ⟨hc, hp⟩
  have hcov : segment ℝ p q ⊆ U ∪ (closure U)ᶜ := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact Or.inl hyU
    · refine Or.inr fun hc => ?_
      have hyf : y ∈ frontier U := by
        rw [frontier, hU.interior_eq]
        exact ⟨hc, hyU⟩
      exact absurd (hseg y hy) (not_lt.2 (hno y hyf))
  obtain ⟨y, -, hyU, hyc⟩ := (convex_segment p q).isPreconnected U (closure U)ᶜ hU
    isClosed_closure.isOpen_compl hcov ⟨q, right_mem_segment ℝ p q, hq⟩
    ⟨p, left_mem_segment ℝ p q, hpc⟩
  exact hyc (subset_closure hyU)

/-- The boundary density constant `κ(U) = sup_{y ∈ ∂U, r > 0} |B_r(y)| / |B_r(y) \ U|`, as a
real number `≥ 1`. -/
def e3Kappa (U : Set (Vec d)) : ℝ :=
  max 1 (⨆ (z : Vec d) (_ : z ∈ frontier U) (r : ℝ) (_ : 0 < r),
    volume (ball z r) / volume (ball z r \ U)).toReal

theorem one_le_e3Kappa (U : Set (Vec d)) : 1 ≤ e3Kappa U := le_max_left _ _

/-- The exterior density constant `η(U) = 4^{-d} / (2 κ(U))`. -/
def e3Eta (d : ℕ) (U : Set (Vec d)) : ℝ := (1 / 4 : ℝ) ^ d / (2 * e3Kappa U)

theorem e3Eta_pos (U : Set (Vec d)) : 0 < e3Eta d U := by
  have := one_le_e3Kappa U
  unfold e3Eta
  positivity

theorem e3Eta_le_half (U : Set (Vec d)) : e3Eta d U ≤ 1 / 2 := by
  have hk := one_le_e3Kappa U
  unfold e3Eta
  rw [div_le_iff₀ (by positivity)]
  have : (1 / 4 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- **The exterior density in space**: if `p ∉ U` and `|p - x| < ρ/4`, then
`|B_{ρ/2}(x) \ U| ≥ 4^{-d} κ(U)⁻¹ |B_{ρ/2}(x)|`. -/
theorem volume_ball_diff_ge {U : Set (Vec d)} (hUL : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) {x p : Vec d} {ρ : ℝ} (hρ : 0 < ρ) (hp : p ∉ U)
    (hpx : euclideanNorm (p - x) < ρ / 4) :
    ENNReal.ofReal ((1 / 4 : ℝ) ^ d) * volume (ball x (ρ / 2)) ≤
      ENNReal.ofReal (e3Kappa U) * volume (ball x (ρ / 2) \ U) := by
  have hU : IsOpen U := hUL.1
  have hρ8 : 0 < ρ / 8 := by positivity
  have hvol : ∀ y : Vec d, volume (ball y (ρ / 8)) =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ d) * volume (ball x (ρ / 2)) := fun y => by
    rw [← volume_ball_mul_eq x y (by positivity : (0 : ℝ) < ρ / 2) (by norm_num : (0 : ℝ) < 1 / 4)]
    congr 2
    ring
  have hsub : ∀ y : Vec d, euclideanNorm (y - p) < ρ / 8 → ball y (ρ / 8) ⊆ ball x (ρ / 2) := by
    intro y hy w hw
    change euclideanNorm (w - y) < ρ / 8 at hw
    change euclideanNorm (w - x) < ρ / 2
    have h1 := euclideanNorm_sub_le_e38 w y x
    have h2 := euclideanNorm_sub_le_e38 y p x
    linarith
  have hk1 : (1 : ℝ) ≤ e3Kappa U := one_le_e3Kappa U
  by_cases hfar : ∀ q ∈ U, ρ / 8 ≤ euclideanNorm (q - p)
  · -- `B_{ρ/8}(p)` lies outside `U`
    have hS : ball p (ρ / 8) ⊆ ball x (ρ / 2) \ U := by
      intro w hw
      refine ⟨hsub p (by rw [sub_self]; simpa [euclideanNorm, euclideanSq, dot] using hρ8) hw,
        fun hwU => ?_⟩
      have := hfar w hwU
      change euclideanNorm (w - p) < ρ / 8 at hw
      linarith
    rw [← hvol p]
    calc volume (ball p (ρ / 8)) = 1 * volume (ball p (ρ / 8)) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (e3Kappa U) * volume (ball x (ρ / 2) \ U) :=
          mul_le_mul' (ENNReal.one_le_ofReal.2 hk1) (measure_mono hS)
  · simp only [not_forall, not_le, exists_prop] at hfar
    obtain ⟨q, hqU, hqp⟩ := hfar
    obtain ⟨y, hyf, hyp⟩ := exists_frontier_near hU hp hqU hqp
    -- `d > 0`: in `Vec 0` every two points agree
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0
        exact absurd ((Subsingleton.elim (α := Vec 0) q p) ▸ hqU) hp
      · exact h0
    have hlt := exterior_kappa_lt_top hd hUL hUb
    have hratio : volume (ball y (ρ / 8)) / volume (ball y (ρ / 8) \ U) ≤
        ENNReal.ofReal (e3Kappa U) := by
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      rw [ENNReal.ofReal_toReal hlt.ne]
      exact le_iSup₂_of_le (f := fun (z : Vec d) (_ : z ∈ frontier U) => ⨆ (r : ℝ) (_ : 0 < r),
        volume (ball z r) / volume (ball z r \ U)) y hyf (le_iSup₂_of_le (ρ / 8) hρ8 le_rfl)
    rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
      (Or.inr (ENNReal.ofReal_pos.2 (by linarith)).ne')] at hratio
    rw [← hvol y]
    exact hratio.trans (mul_le_mul' le_rfl (measure_mono (sdiff_subset_sdiff_left (hsub y hyp))))

/-- **The exterior density for `Ω = U × (t₀, t₁)`** (input of `PropositionE3Inputs`;
AppC for the lateral boundary): with `η = e3Eta d U`, if `Q_{ρ/4}(z) ⊄ Ω` then
`|Q⁻_ρ(z) \ Ω| ≥ η |Q⁻_ρ(z)|`, for every `z` with `z_t ≤ t₁` and every `ρ > 0`. -/
theorem exteriorDensity_of_isLipschitzDomain {U : Set (Vec d)} (hUL : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (t₀ t₁ ρ₀ : ℝ) :
    ExteriorDensity (U ×ˢ Ioo t₀ t₁) t₁ ρ₀ (e3Eta d U) := by
  intro z hzT ρ hρ hnot
  have hρ0 : 0 < ρ := hρ.1
  obtain ⟨w, hwQ, hwΩ⟩ := not_subset.1 hnot
  obtain ⟨h1, h2, h3⟩ := mem_backwardCylinder_iff.1 hwQ
  have hη1 : ENNReal.ofReal (e3Eta d U) ≤ 1 :=
    ENNReal.ofReal_le_one.2 ((e3Eta_le_half U).trans (by norm_num))
  by_cases hwU : w.1 ∈ U
  · -- a point before `t₀`: the lower window lies before `t₀`
    have ht : w.2 ≤ t₀ := by
      by_contra h
      exact hwΩ ⟨hwU, lt_of_not_ge h, by linarith⟩
    have hdisj : lowerWindow z ρ \ (U ×ˢ Ioo t₀ t₁) = lowerWindow z ρ := by
      refine Subset.antisymm sdiff_subset fun v hv => ⟨hv, ?_⟩
      rintro ⟨-, hv1, -⟩
      have hv2 : v.2 < z.2 - ρ ^ 2 / 2 := hv.2.2
      have : (ρ / 4) ^ 2 < ρ ^ 2 / 2 := by nlinarith
      linarith
    rw [hdisj]
    calc ENNReal.ofReal (e3Eta d U) * volume (lowerWindow z ρ) ≤ 1 * volume (lowerWindow z ρ) :=
          mul_le_mul' hη1 le_rfl
      _ = volume (lowerWindow z ρ) := one_mul _
  · -- a point outside `U`: the exterior density of `U` in `B_{ρ/2}(z_x)`
    have key := volume_ball_diff_ge hUL hUb hρ0 hwU h1
    have hκ : 0 < e3Kappa U := lt_of_lt_of_le one_pos (one_le_e3Kappa U)
    have hsub : (ball z.1 (ρ / 2) \ U) ×ˢ Ioo (z.2 - 3 * ρ ^ 2 / 4) (z.2 - ρ ^ 2 / 2) ⊆
        lowerWindow z ρ \ (U ×ˢ Ioo t₀ t₁) := by
      rintro v ⟨⟨hb, hu⟩, hi⟩
      exact ⟨⟨hb, hi⟩, fun h => hu h.1⟩
    refine le_trans ?_ (measure_mono hsub)
    rw [lowerWindow_eq_prod, volume_prod_e38, volume_prod_e38, ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    have hηle : ENNReal.ofReal (e3Eta d U) ≤
        ENNReal.ofReal (1 / e3Kappa U) * ENNReal.ofReal ((1 / 4 : ℝ) ^ d) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold e3Eta
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left (by positivity) hκ (by linarith)
    calc ENNReal.ofReal (e3Eta d U) * volume (ball z.1 (ρ / 2))
        ≤ ENNReal.ofReal (1 / e3Kappa U) * ENNReal.ofReal ((1 / 4 : ℝ) ^ d) *
            volume (ball z.1 (ρ / 2)) := mul_le_mul' hηle le_rfl
      _ = ENNReal.ofReal (1 / e3Kappa U) *
            (ENNReal.ofReal ((1 / 4 : ℝ) ^ d) * volume (ball z.1 (ρ / 2))) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (1 / e3Kappa U) *
            (ENNReal.ofReal (e3Kappa U) * volume (ball z.1 (ρ / 2) \ U)) := mul_le_mul' le_rfl key
      _ = volume (ball z.1 (ρ / 2) \ U) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hκ.ne',
            ENNReal.ofReal_one, one_mul]

/-! ## The local `L^∞` bound -/

/-- **The local `L^∞` bound on one cylinder** (card E3-4 applied to `(±u - k)₊` extended by
zero off `Ω`): if both extensions satisfy the De Giorgi energy inequalities on `Q_ρ(x, t)` and
`k ≥ 0`, then a.e. on `Q_{ρ/2}(x, t) ∩ Ω`,
`|u| ≤ k + 2C (|Q_ρ|⁻¹ ∫_{Q_ρ ∩ Ω} u²)^{1/2}`, since `(±u - k)₊ ≤ |u|`. -/
theorem ae_abs_le_of_hasDeGiorgiEnergy (hd : 0 < d) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (Vec d × ℝ)), MeasurableSet Ω → ∀ (u : Vec d × ℝ → ℝ),
      AEStronglyMeasurable u (volume.restrict Ω) → ∀ k : ℝ, 0 ≤ k →
      ∀ (x : Vec d) (t ρ : ℝ), 0 < ρ →
      E3.HasDeGiorgiEnergy (Ω.indicator fun z => max (u z - k) 0) x t ρ C₀ →
      E3.HasDeGiorgiEnergy (Ω.indicator fun z => max (-u z - k) 0) x t ρ C₀ →
      ∀ᵐ w ∂(volume.restrict (backwardCylinder x t (ρ / 2) ∩ Ω)),
        ENNReal.ofReal |u w| ≤ ENNReal.ofReal k + ENNReal.ofReal (2 * C) *
          eLpNorm u 2 ((volume (backwardCylinder x t ρ))⁻¹ •
            volume.restrict (backwardCylinder x t ρ ∩ Ω)) := by
  obtain ⟨C, hC, hDG⟩ := E3.deGiorgi_essSupNorm_le hd C₀
  refine ⟨C, hC, fun Ω hΩ u hu k hk x t ρ hρ hEp hEm => ?_⟩
  have one : ∀ f : Vec d × ℝ → ℝ, AEStronglyMeasurable f (volume.restrict Ω) →
      (∀ z, |f z| = |u z|) →
      E3.HasDeGiorgiEnergy (Ω.indicator fun z => max (f z - k) 0) x t ρ C₀ →
      ∀ᵐ w ∂(volume.restrict (backwardCylinder x t (ρ / 2) ∩ Ω)),
        ENNReal.ofReal (max (f w - k) 0) ≤ ENNReal.ofReal C *
          eLpNorm u 2 ((volume (backwardCylinder x t ρ))⁻¹ •
            volume.restrict (backwardCylinder x t ρ ∩ Ω)) := by
    intro f hf hfu hE
    set g := Ω.indicator fun z => max (f z - k) 0 with hg
    have hgm : AEMeasurable g (volume.restrict (backwardCylinder x t ρ)) :=
      ((aemeasurable_indicator_iff hΩ).2
        ((hf.aemeasurable.sub_const k).max aemeasurable_const)).restrict
    have hg0 : ∀ z, 0 ≤ g z := fun z => indicator_nonneg (fun z _ => le_max_right _ _) z
    have hbound := hDG g x t ρ hρ hgm (ae_of_all _ hg0) hE
    have hmean : spaceTimeMeanLpNorm (backwardCylinder x t ρ) 2 g ≤
        eLpNorm u 2 ((volume (backwardCylinder x t ρ))⁻¹ •
          volume.restrict (backwardCylinder x t ρ ∩ Ω)) := by
      rw [spaceTimeMeanLpNorm, hg, eLpNorm_indicator_eq_eLpNorm_restrict hΩ,
        Measure.restrict_smul, Measure.restrict_restrict hΩ, inter_comm Ω]
      have hmax : AEStronglyMeasurable (fun z => max (f z - k) 0) (volume.restrict Ω) :=
        ((hf.aemeasurable.sub_const k).max aemeasurable_const).aestronglyMeasurable
      refine eLpNorm_mono ((hmax.mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)).smul_measure _) fun z => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), ← hfu z]
      exact max_le (by linarith [le_abs_self (f z)]) (abs_nonneg _)
    have hae := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left : backwardCylinder x t (ρ / 2) ∩ Ω ⊆ backwardCylinder x t (ρ / 2))
      (ENNReal.ae_le_essSup (μ := volume.restrict (backwardCylinder x t (ρ / 2)))
        (fun z => ENNReal.ofReal |g z|))
    filter_upwards [hae, ae_restrict_mem ((measurableSet_backwardCylinder_E3 x t (ρ / 2)).inter hΩ)]
      with w hw hwm
    have hgw : g w = max (f w - k) 0 := indicator_of_mem hwm.2 _
    calc ENNReal.ofReal (max (f w - k) 0) = ENNReal.ofReal |g w| := by
          rw [hgw, abs_of_nonneg (le_max_right _ _)]
      _ ≤ essSupNorm (backwardCylinder x t (ρ / 2)) g := hw
      _ ≤ ENNReal.ofReal C * spaceTimeMeanLpNorm (backwardCylinder x t ρ) 2 g := hbound
      _ ≤ _ := mul_le_mul' le_rfl hmean
  filter_upwards [one u hu (fun _ => rfl) hEp, one (fun z => -u z) hu.neg (fun z => abs_neg _) hEm]
    with w h1 h2
  have hreal : |u w| ≤ k + max (u w - k) 0 + max (-u w - k) 0 := by
    rcases le_total 0 (u w) with h | h
    · rw [abs_of_nonneg h]
      linarith [le_max_left (u w - k) 0, le_max_right (-u w - k) 0]
    · rw [abs_of_nonpos h]
      linarith [le_max_right (u w - k) 0, le_max_left (-u w - k) 0]
  calc ENNReal.ofReal |u w| ≤ ENNReal.ofReal (k + max (u w - k) 0 + max (-u w - k) 0) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal k + ENNReal.ofReal (max (u w - k) 0) +
          ENNReal.ofReal (max (-u w - k) 0) := by
        rw [ENNReal.ofReal_add (by positivity) (le_max_right _ _),
          ENNReal.ofReal_add hk (le_max_right _ _)]
    _ ≤ _ := add_le_add (add_le_add le_rfl h1) h2
    _ = _ := by
        rw [add_assoc, ← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          mul_assoc]

/-- `|Q_ρ| ≤ 2^{d+2} |Q_r|` for `ρ/2 ≤ r`. -/
theorem volume_backwardCylinder_le_two_pow (x y : Vec d) (t s : ℝ) {r ρ : ℝ} (hr : 0 < r)
    (hρr : ρ ≤ 2 * r) (hρ : 0 < ρ) :
    volume (backwardCylinder x t ρ) ≤
      ENNReal.ofReal (2 ^ (d + 2)) * volume (backwardCylinder y s r) := by
  rw [volume_backwardCylinder x t hρ, volume_backwardCylinder y s hr, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ.le hρr _)) le_rfl

/-- **The local `L^∞` bound from the energy inequalities** on all cylinders ending before `T`
(the cylinder `Q_ρ(z)` with `z_t ≤ T` is exhausted by the cylinders `Q_{r_n}(z_x, z_t - ε_n)`,
`ρ/2 ≤ r_n ↑ ρ`, `ε_n ↓ 0`, inside it). -/
theorem localLinftyBound_of_energy (hd : 0 < d) (C₀ : ℝ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (Ω : Set (Vec d × ℝ)), MeasurableSet Ω → ∀ (u ψ : Vec d × ℝ → ℝ),
      AEStronglyMeasurable u (volume.restrict Ω) → ∀ T ρ₀ : ℝ,
      (∀ (k : ℝ) (x : Vec d) (t ρ : ℝ), 0 < ρ → t < T →
        (∀ w ∈ backwardCylinder x t ρ ∩ Ω, |ψ w| ≤ k) →
        E3.HasDeGiorgiEnergy (Ω.indicator fun z => max (u z - k) 0) x t ρ C₀ ∧
          E3.HasDeGiorgiEnergy (Ω.indicator fun z => max (-u z - k) 0) x t ρ C₀) →
      LocalLinftyBound Ω u ψ T ρ₀ C₂ := by
  obtain ⟨C, hC, hcyl⟩ := ae_abs_le_of_hasDeGiorgiEnergy hd C₀
  refine ⟨1 + 2 * C * 2 ^ (d + 2), by positivity, ?_⟩
  intro Ω hΩ u ψ hu T ρ₀ hE z hzT ρ hρ
  have hρ0 : 0 < ρ := hρ.1
  have hC₂ : (0 : ℝ) < 1 + 2 * C * 2 ^ (d + 2) := by positivity
  by_cases hK : (⨆ w' ∈ backwardCylinder z.1 z.2 ρ ∩ Ω, ENNReal.ofReal |ψ w'|) = ⊤
  · refine ae_of_all _ fun w => ?_
    rw [hK, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC₂).ne']
    exact le_top
  set K := ⨆ w' ∈ backwardCylinder z.1 z.2 ρ ∩ Ω, ENNReal.ofReal |ψ w'| with hKdef
  set k := K.toReal with hkdef
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hψk : ∀ w ∈ backwardCylinder z.1 z.2 ρ ∩ Ω, |ψ w| ≤ k := fun w hw =>
    (ENNReal.ofReal_le_iff_le_toReal hK).1
      (le_iSup₂ (f := fun w' (_ : w' ∈ backwardCylinder z.1 z.2 ρ ∩ Ω) =>
        ENNReal.ofReal |ψ w'|) w hw)
  set N := eLpNorm u 2 ((volume (backwardCylinder z.1 z.2 ρ))⁻¹ •
    volume.restrict (backwardCylinder z.1 z.2 ρ ∩ Ω)) with hNdef
  -- the approximating cylinders
  set r : ℕ → ℝ := fun n => ρ * (1 - 1 / ((n : ℝ) + 1) / 2) with hrdef
  set ε : ℕ → ℝ := fun n => (ρ ^ 2 - r n ^ 2) / 2 with hεdef
  have hr_lo : ∀ n, ρ / 2 ≤ r n := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hrdef]
    nlinarith
  have hr_hi : ∀ n, r n < ρ := fun n => by
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hrdef]
    nlinarith
  have hr0 : ∀ n, 0 < r n := fun n => lt_of_lt_of_le (by positivity) (hr_lo n)
  have hε0 : ∀ n, 0 < ε n := fun n => by
    have := hr_hi n
    have := hr0 n
    simp only [hεdef]
    nlinarith
  have hεr : ∀ n, ε n + r n ^ 2 ≤ ρ ^ 2 := fun n => by
    have := hr_hi n
    have := hr0 n
    simp only [hεdef]
    nlinarith
  have hsubQ : ∀ n, backwardCylinder z.1 (z.2 - ε n) (r n) ⊆ backwardCylinder z.1 z.2 ρ := by
    intro n w hw
    obtain ⟨h1, h2, h3⟩ := mem_backwardCylinder_iff.1 hw
    exact mem_backwardCylinder_iff.2 ⟨h1.trans (hr_hi n), by linarith [hεr n],
      by linarith [hε0 n]⟩
  -- the bound on each approximating cylinder
  have hcmp : ∀ n, eLpNorm u 2 ((volume (backwardCylinder z.1 (z.2 - ε n) (r n)))⁻¹ •
      volume.restrict (backwardCylinder z.1 (z.2 - ε n) (r n) ∩ Ω)) ≤
      ENNReal.ofReal (2 ^ (d + 2)) * N := by
    intro n
    set c : ℝ≥0∞ := ENNReal.ofReal (2 ^ (d + 2)) with hc
    have hc1 : 1 ≤ c := ENNReal.one_le_ofReal.2 (one_le_pow₀ (by norm_num))
    have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc1).ne'
    have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hvol := volume_backwardCylinder_le_two_pow z.1 z.1 z.2 (z.2 - ε n) (hr0 n)
      (by linarith [hr_lo n]) hρ0
    rw [← hc] at hvol
    have hs : (volume (backwardCylinder z.1 (z.2 - ε n) (r n)))⁻¹ ≤
        c * (volume (backwardCylinder z.1 z.2 ρ))⁻¹ := by
      calc (volume (backwardCylinder z.1 (z.2 - ε n) (r n)))⁻¹
          = c * (c * volume (backwardCylinder z.1 (z.2 - ε n) (r n)))⁻¹ := by
            rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), ← mul_assoc,
              ENNReal.mul_inv_cancel hc0 hctop, one_mul]
        _ ≤ c * (volume (backwardCylinder z.1 z.2 ρ))⁻¹ :=
            mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 hvol)
    have hμ : (volume (backwardCylinder z.1 (z.2 - ε n) (r n)))⁻¹ •
        volume.restrict (backwardCylinder z.1 (z.2 - ε n) (r n) ∩ Ω) ≤
        c • ((volume (backwardCylinder z.1 z.2 ρ))⁻¹ •
          volume.restrict (backwardCylinder z.1 z.2 ρ ∩ Ω)) := by
      refine Measure.le_iff'.2 fun A => ?_
      simp only [Measure.smul_apply, smul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul' hs (Measure.le_iff'.1
        (Measure.restrict_mono (inter_subset_inter_left Ω (hsubQ n)) le_rfl) A)
    have hum : AEStronglyMeasurable u ((volume (backwardCylinder z.1 z.2 ρ))⁻¹ •
        volume.restrict (backwardCylinder z.1 z.2 ρ ∩ Ω)) :=
      (hu.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).smul_measure _
    have hhalf : (1 / (2 : ℝ≥0∞)).toReal ≤ 1 := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    calc _ ≤ eLpNorm u 2 (c • ((volume (backwardCylinder z.1 z.2 ρ))⁻¹ •
            volume.restrict (backwardCylinder z.1 z.2 ρ ∩ Ω))) := eLpNorm_mono_measure u hμ
      _ = c ^ (1 / (2 : ℝ≥0∞)).toReal * N := by
          rw [eLpNorm_smul_measure_of_ne_top (by norm_num) u c hum, smul_eq_mul]
      _ ≤ c ^ (1 : ℝ) * N :=
          mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le hc1 hhalf) le_rfl
      _ = c * N := by rw [ENNReal.rpow_one]
  have hn : ∀ n, ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 (z.2 - ε n) (r n / 2) ∩ Ω)),
      ENNReal.ofReal |u w| ≤ ENNReal.ofReal (1 + 2 * C * 2 ^ (d + 2)) *
        (N + ⨆ w' ∈ backwardCylinder z.1 z.2 ρ ∩ Ω, ENNReal.ofReal |ψ w'|) := by
    intro n
    have hψn : ∀ w ∈ backwardCylinder z.1 (z.2 - ε n) (r n) ∩ Ω, |ψ w| ≤ k := fun w hw =>
      hψk w ⟨hsubQ n hw.1, hw.2⟩
    obtain ⟨hEp, hEm⟩ := hE k z.1 (z.2 - ε n) (r n) (hr0 n) (by linarith [hε0 n]) hψn
    filter_upwards [hcyl Ω hΩ u hu k hk z.1 (z.2 - ε n) (r n) (hr0 n) hEp hEm] with w hw
    refine hw.trans ?_
    have hkK : ENNReal.ofReal k = K := ENNReal.ofReal_toReal hK
    rw [hkK, ← hKdef]
    calc K + ENNReal.ofReal (2 * C) * eLpNorm u 2
          ((volume (backwardCylinder z.1 (z.2 - ε n) (r n)))⁻¹ •
            volume.restrict (backwardCylinder z.1 (z.2 - ε n) (r n) ∩ Ω))
        ≤ K + ENNReal.ofReal (2 * C) * (ENNReal.ofReal (2 ^ (d + 2)) * N) :=
          add_le_add le_rfl (mul_le_mul' le_rfl (hcmp n))
      _ = ENNReal.ofReal (2 * C * 2 ^ (d + 2)) * N + 1 * K := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_mul, add_comm]
      _ ≤ ENNReal.ofReal (1 + 2 * C * 2 ^ (d + 2)) * N +
            ENNReal.ofReal (1 + 2 * C * 2 ^ (d + 2)) * K := by
          refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
            (mul_le_mul' ?_ le_rfl)
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ 2 * C * 2 ^ (d + 2) by positivity])
      _ = _ := (mul_add _ _ _).symm
  -- the approximating cylinders exhaust `Q_{ρ/2}(z)`
  have hr_t : Tendsto r atTop (nhds ρ) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2).const_sub 1).const_mul ρ
    rw [zero_div, sub_zero, mul_one] at h
    exact h
  have hε_t : Tendsto ε atTop (nhds 0) := by
    have h := ((hr_t.pow 2).const_sub (ρ ^ 2)).div_const 2
    rw [sub_self, zero_div] at h
    exact h
  have hcov : backwardCylinder z.1 z.2 (ρ / 2) ∩ Ω ⊆
      ⋃ n, backwardCylinder z.1 (z.2 - ε n) (r n / 2) ∩ Ω := by
    rintro w ⟨hw, hwΩ⟩
    obtain ⟨h1, h2, h3⟩ := mem_backwardCylinder_iff.1 hw
    have e1 : ∀ᶠ n in atTop, euclideanNorm (w.1 - z.1) < r n / 2 :=
      (hr_t.div_const 2).eventually (lt_mem_nhds h1)
    have hlim2 : Tendsto (fun n => z.2 - ε n) atTop (nhds z.2) := by
      have h := (tendsto_const_nhds (x := z.2)).sub hε_t
      rwa [sub_zero] at h
    have e2 : ∀ᶠ n in atTop, w.2 < z.2 - ε n := hlim2.eventually (lt_mem_nhds h3)
    have hlim3 : Tendsto (fun n => z.2 - ε n - (r n / 2) ^ 2) atTop
        (nhds (z.2 - (ρ / 2) ^ 2)) := hlim2.sub ((hr_t.div_const 2).pow 2)
    have e3 : ∀ᶠ n in atTop, z.2 - ε n - (r n / 2) ^ 2 < w.2 :=
      hlim3.eventually (gt_mem_nhds h2)
    obtain ⟨n, hn1, hn2, hn3⟩ := (e1.and (e2.and e3)).exists
    exact mem_iUnion.2 ⟨n, mem_backwardCylinder_iff.2 ⟨hn1, hn3, hn2⟩, hwΩ⟩
  exact ae_restrict_of_ae_restrict_of_subset hcov ((ae_restrict_iUnion_iff _ _).2 hn)

/-- **The energy inequalities on cylinders crossing `t₀`** (the hook for card E3-3e): for every
level `k` with `ψ ≤ k` on `Q_ρ(x, t) ∩ Ω`, `Ω = U × (t₀, t₁)`, the extension by zero of
`(u - k)₊` off `Ω` satisfies the De Giorgi energy inequalities on `Q_ρ(x, t)` when
`t - ρ² ≤ t₀` and `t < t₁`. On the cylinders above `t₀` these are card E3-3
(`E3.hasDeGiorgiEnergy_posPart`). -/
def CrossingTruncationEnergy (U : Set (Vec d)) (t₀ t₁ : ℝ) (u ψ : Vec d × ℝ → ℝ) (C₀ : ℝ) :
    Prop :=
  ∀ (k : ℝ) (x : Vec d) (t ρ : ℝ), 0 < ρ → t - ρ ^ 2 ≤ t₀ → t < t₁ →
    (∀ w ∈ backwardCylinder x t ρ ∩ U ×ˢ Ioo t₀ t₁, ψ w ≤ k) →
    E3.HasDeGiorgiEnergy ((U ×ˢ Ioo t₀ t₁).indicator fun z => max (u z - k) 0) x t ρ C₀

/-- **The local `L^∞` bound for Proposition E.3** (input of `PropositionE3Inputs`), from the
energy inequalities of card E3-3 on the cylinders above `t₀` and the hook
`CrossingTruncationEnergy` for `(u, ψ)` and `(-u, -ψ)` on the cylinders crossing `t₀`. The
constant depends only on `d` and `Λ`. -/
theorem localLinftyBound_of_crossingEnergy (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (a : CoefficientField d Λ) (U : Set (Vec d)), IsLipschitzDomain U →
      Bornology.IsBounded U → ∀ (t₀ t₁ : ℝ) (ψ u : PDE.ParH1Function U (Ioo t₀ t₁)),
      IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0) →
      IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
        (fun z => u.grad z - ψ.grad z) →
      CrossingTruncationEnergy U t₀ t₁ u.toFun ψ.toFun (E3.energyConst d Λ) →
      CrossingTruncationEnergy U t₀ t₁ (-u.toFun) (-ψ.toFun) (E3.energyConst d Λ) →
      ∀ ρ₀ : ℝ, LocalLinftyBound (U ×ˢ Ioo t₀ t₁) u.toFun ψ.toFun t₁ ρ₀ C₂ := by
  obtain ⟨C₂, hC₂, hL⟩ := localLinftyBound_of_energy (d := d) (by omega) (E3.energyConst d Λ)
  refine ⟨C₂, hC₂, fun a U hUL hb t₀ t₁ ψ u hu hD hXp hXm ρ₀ => ?_⟩
  refine hL _ (hUL.1.measurableSet.prod measurableSet_Ioo) u.toFun ψ.toFun
    u.memL2.aestronglyMeasurable t₁ ρ₀ ?_
  intro k x t ρ hρ ht hψ
  have hψp : ∀ w ∈ backwardCylinder x t ρ ∩ U ×ˢ Ioo t₀ t₁, ψ.toFun w ≤ k :=
    fun w hw => (le_abs_self _).trans (hψ w hw)
  have hψm : ∀ w ∈ backwardCylinder x t ρ ∩ U ×ˢ Ioo t₀ t₁, -k ≤ ψ.toFun w :=
    fun w hw => neg_le_of_abs_le (hψ w hw)
  constructor
  · by_cases h : t₀ < t - ρ ^ 2
    · exact E3.hasDeGiorgiEnergy_posPart hd hΛ a hUL hb ψ u hu hD k x h ht hψp
    · exact hXp k x t ρ hρ (le_of_not_gt h) ht hψp
  · by_cases h : t₀ < t - ρ ^ 2
    · exact E3.hasDeGiorgiEnergy_negPart hd hΛ a hUL hb ψ u hu hD k x h ht hψm
    · exact hXm k x t ρ hρ (le_of_not_gt h) ht fun w hw => neg_le.2 (hψm w hw)

/-- In dimension `0` the diameter of erratum E3-r vanishes, so the ranges `0 < ρ ≤ diam U`
of `PropositionE3Inputs` are empty. -/
theorem e3Diam_dim_zero (U : Set (Vec 0)) : e3Diam U = 0 := by
  have h : ∀ y ∈ (fun p : Vec 0 × Vec 0 => euclideanNorm (p.1 - p.2)) '' (U ×ˢ U), y = 0 := by
    rintro _ ⟨p, -, rfl⟩
    simp [euclideanNorm, euclideanSq, dot]
  exact le_antisymm (Real.sSup_nonpos fun y hy => (h y hy).le)
    (Real.sSup_nonneg fun y hy => (h y hy).ge)

end QSH
