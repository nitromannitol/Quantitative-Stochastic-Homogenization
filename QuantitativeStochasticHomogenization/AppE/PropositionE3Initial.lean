import QuantitativeStochasticHomogenization.AppE.PropositionE3Trace

/-!
# Proposition E.3: the energy hypothesis on cylinders reaching the initial time

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: the book
proves E.3 by the De Giorgi–Nash–Moser theory (AKM.txt 30288–30289), whose energy inequality for
`(u - k)₊` with `ψ ≤ k` near the initial time uses the initial condition `u = ψ` on `{t₀} × U` of
(E.12) (AKM.txt 30278). `hasDeGiorgiEnergy_posPart` (PropositionE3Energy) covers the backward
cylinders `Q_ρ(t, x)` with `t - ρ² > t₀`; here `hasDeGiorgiEnergy_posPart_initial` covers every
`t ∈ (t₀, t₁)`, with `v = ζ (u - k - h)₊` for `τ > t₀` and `v = 0` below `t₀`. The slices near
`t₀` are controlled by `exists_small_slice_near_initial` (PropositionE3Trace).

* `caccioppoli_absorbed_Ioo`: the absorbed Caccioppoli inequality between two times of
  `(t₀, t₁)`, in the original time variable.
* `hasDeGiorgiEnergy_posPart_initial`, `hasDeGiorgiEnergy_negPart_initial`: the energy hypothesis
  of `(u - k)₊` (for `ψ ≤ k`) and `(-u - k)₊` (for `-k ≤ ψ`) on `Q_ρ(t, x)` for every
  `t ∈ (t₀, t₁)` and `ρ`.
* `crossingTruncationEnergy_posPart`, `crossingTruncationEnergy_negPart`: the statements of the
  hook `CrossingTruncationEnergy U t₀ t₁ (±u.toFun) (±ψ.toFun) (E3.energyConst d Λ)`
  (AppE/PropositionE3Inputs.lean, card E3-8), for a bounded `ψ`; for `t ≤ t₀` the extension by
  zero vanishes on the cylinder (`hasDeGiorgiEnergy_of_vanish`).

CORRESPONDENCE: no line of AKM states these lemmas; they are the energy (Caccioppoli) hypothesis
of the De Giorgi iteration behind AKM.txt 30288–30289, up to the initial time.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

namespace E3

open MaximumPrinciple E7

variable {d : ℕ} {Λ : ℝ}

/-- **The absorbed Caccioppoli inequality between two times of `(t₀, t₁)`**, for `|η| ≤ 1` and
`η² (u - k)₊ ≤ |u - ψ|` on `U × (σ, τ)`. -/
theorem caccioppoli_absorbed_Ioo (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ}
    (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (k : ℝ) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη1 : ∀ x, |η x| ≤ 1) {σ τ : ℝ}
    (hσ : t₀ < σ) (hστ : σ < τ) (hτ : τ < t₁)
    (hdom : ∀ z ∈ U ×ˢ Ioo σ τ, η z.1 ^ 2 * max (u.toFun z - k) 0 ≤ |u.toFun z - ψ.toFun z|) :
    (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, τ) - k) 0 ^ 2)) +
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal ((if 0 < u.toFun z - k then 1 else 0) *
        η z.1 ^ 2 * energyDensity a u z) ≤
    (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, σ) - k) 0 ^ 2)) +
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal
        (8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := by
  have hUm : MeasurableSet U := hUL.1.measurableSet
  obtain ⟨b, hbdef⟩ : ∃ b, b = (t₀ + σ) / 2 := ⟨_, rfl⟩
  have hJI : Icc 0 (τ - b) ⊆ (fun r => r + b) ⁻¹' Ioo t₀ t₁ := fun r hr =>
    show t₀ < r + b ∧ r + b < t₁ from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let uS := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hJI (shiftParH1 b u)
  let ψS := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hJI (shiftParH1 b ψ)
  have huS : IsParabolicSolution a U (Icc 0 (τ - b)) uS (fun _ => 0) :=
    isParabolicSolution_restrict subset_rfl hJI (isParabolicSolution_shift a b hu)
  have hsub : Ioo (σ - b + b) (τ - b + b) ⊆ Ioo t₀ t₁ :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hFH : ∀ᵐ r ∂(volume.restrict (Ioo (σ - b) (τ - b))),
      H01 U (fun y => u.toFun (y, r + b) - ψ.toFun (y, r + b))
        (fun y => u.grad (y, r + b) - ψ.grad (y, r + b)) := by
    have := ae_restrict_Ioo_shift (a := σ - b) (b := τ - b) (e := b)
      (ae_mono (Measure.restrict_mono hsub le_rfl) hD.1)
    filter_upwards [this] with r hr
    exact hr
  have hIcc : Ioo (σ - b) (τ - b) ⊆ Icc 0 (τ - b) := fun r hr =>
    ⟨by linarith [hr.1], hr.2.le⟩
  have hG : ∫⁻ r in Ioo (σ - b) (τ - b), ∫⁻ y in U,
      ENNReal.ofReal (euclideanSq (u.grad (y, r + b) - ψ.grad (y, r + b))) ≠ ⊤ :=
    iterated_euclideanSq_ne_top (G := fun z => uS.grad z - ψS.grad z) fun i =>
      ((uS.gradMemL2 i).sub (ψS.gradMemL2 i)).mono_measure
        (Measure.restrict_mono (prod_mono subset_rfl hIcc) le_rfl)
  have hFdom : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo (σ - b) (τ - b))),
      η z.1 ^ 2 * max (uS.toFun z - k) 0 ≤
        |u.toFun (z.1, z.2 + b) - ψ.toFun (z.1, z.2 + b)| :=
    ae_restrict_of_forall_mem (hUm.prod measurableSet_Ioo) fun z hz =>
      hdom (z.1, z.2 + b) ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have h := caccioppoli_absorbed hd hΛ a hUL hb uS huS k hη hη1 (σ := σ - b) (τ := τ - b)
    (by linarith) (by linarith) le_rfl
    (F := fun z => u.toFun (z.1, z.2 + b) - ψ.toFun (z.1, z.2 + b))
    (G := fun z => u.grad (z.1, z.2 + b) - ψ.grad (z.1, z.2 + b)) hFH hG hFdom
  have e1 : ∀ θ : ℝ, (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (uS.toFun (x, θ - b) - k) 0 ^ 2)) =
      ∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, θ) - k) 0 ^ 2) := fun θ =>
    lintegral_congr fun x => by
      show ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, θ - b + b) - k) 0 ^ 2) = _
      rw [sub_add_cancel]
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · congr 1
    · exact (e1 τ).symm
    · exact (lintegral_shift_Ioo U b σ τ (fun z => ENNReal.ofReal
        ((if 0 < u.toFun z - k then 1 else 0) * η z.1 ^ 2 * energyDensity a u z))).symm
  · congr 1
    · exact e1 σ
    · exact lintegral_shift_Ioo U b σ τ (fun z => ENNReal.ofReal
        (8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2))

theorem ennreal_le_of_forall_three {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + 3 * ENNReal.ofReal ε) : a ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h1 := h (ε / 3) (by positivity)
  have h3 : 3 * ENNReal.ofReal ((ε : ℝ) / 3) = (ε : ℝ≥0∞) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
      mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ENNReal.ofReal_coe_nnreal]
  rwa [h3] at h1

/-! ## The energy hypothesis up to the initial time -/

/-- **The energy hypothesis for `(u - k)₊` on every backward cylinder with top time in
`(t₀, t₁)`**, for `ψ ≤ k` on the cylinder and `ψ` bounded. The cylinders `Q_r` above `t₀` are
`hasDeGiorgiEnergy_posPart`; for `t - r² ≤ t₀` the witness is `v = ζ (u - k - h)₊` after `t₀`
and `0` before, and the Caccioppoli inequality runs from a time `σ ↓ t₀` with a small slice. -/
theorem hasDeGiorgiEnergy_posPart_initial (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ}
    (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {M : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ M)
    (k : ℝ) (x : Vec d) {t ρ : ℝ} (ht₀ : t₀ < t) (ht₁ : t < t₁)
    (hψ : ∀ z ∈ backwardCylinder x t ρ ∩ U ×ˢ Ioo t₀ t₁, ψ.toFun z ≤ k) :
    HasDeGiorgiEnergy ((U ×ˢ Ioo t₀ t₁).indicator fun z => max (u.toFun z - k) 0) x t ρ
      (energyConst d Λ) := by
  intro h hh s r hs hsr hr
  have hρ : 0 < ρ := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hr0 : 0 < r := by linarith
  have hrρ2 : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr0.le hr 2
  have hcyl : ∀ z ∈ backwardCylinder x t r, z ∈ backwardCylinder x t ρ := fun z hz =>
    ⟨show euclideanNorm (z.1 - x) < ρ from
      lt_of_lt_of_le (show euclideanNorm (z.1 - x) < r from hz.1) hr,
      by linarith [hz.2.1], hz.2.2⟩
  by_cases hcase : t₀ < t - r ^ 2
  · exact hasDeGiorgiEnergy_posPart hd hΛ a hUL hb ψ u hu hD k x hcase ht₁
      (fun z hz => hψ z ⟨hcyl z hz.1, hz.2⟩) h hh s r (by linarith) hsr le_rfl
  rw [not_lt] at hcase
  -- the crossing case `t - r² ≤ t₀`
  have hΛ0 : 0 ≤ Λ := by linarith
  have hU : IsOpen U := hUL.1
  have hUm : MeasurableSet U := hU.measurableSet
  have hUt : volume U ≠ ⊤ := hb.measure_lt_top.ne
  obtain ⟨K, hKdef⟩ : ∃ K, K = ballCutoffConst d := ⟨_, rfl⟩
  obtain ⟨η, hη, hηc, hηsupp, hη01, hη1, hgradη⟩ := exists_ball_cutoff' x hs0 hsr
  rw [← hKdef] at hgradη
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + h := ⟨_, rfl⟩
  have hη1' : ∀ y, |η y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hη01 y).1], (hη01 y).2⟩
  have hηball : ∀ y, y ∉ ball x r → η y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (hηsupp h')
  have hgrad0 : ∀ y, y ∉ ball x r → PDE.spaceGradC1 η y = 0 := fun y hy =>
    spaceGradC1_eq_zero_of_notMem fun h' => hy (hηsupp h')
  have hηsq : ∀ y, η y ^ 2 ≤ 1 := fun y => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hη1' y)
  have hψk : ∀ y ∈ U, y ∈ ball x r → ∀ τ ∈ Ioo t₀ t, ψ.toFun (y, τ) ≤ k' :=
    fun y hy hyr τ hτ => by
      have := hψ (y, τ) ⟨hcyl (y, τ) ⟨hyr, by linarith [hτ.1], hτ.2⟩, hy, hτ.1, hτ.2.trans ht₁⟩
      rw [hk']; linarith
  have hdomI : ∀ σ τ, t₀ < σ → τ ≤ t → ∀ z ∈ U ×ˢ Ioo σ τ,
      η z.1 ^ 2 * max (u.toFun z - k') 0 ≤ |u.toFun z - ψ.toFun z| := by
    intro σ τ hσ hτ z hz
    by_cases hzr : z.1 ∈ ball x r
    · have hk : ψ.toFun z ≤ k' :=
        hψk z.1 hz.1 hzr z.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      calc η z.1 ^ 2 * max (u.toFun z - k') 0 ≤ 1 * max (u.toFun z - ψ.toFun z) 0 :=
            mul_le_mul (hηsq _) (max_le_max (by linarith) le_rfl) (le_max_right _ _) zero_le_one
        _ ≤ |u.toFun z - ψ.toFun z| := by
            rw [one_mul]; exact max_le (le_abs_self _) (abs_nonneg _)
    · rw [hηball _ hzr]; simp
  -- the right side
  obtain ⟨w, hwdef⟩ : ∃ w : Vec d × ℝ → ℝ,
      w = (U ×ˢ Ioo t₀ t₁).indicator fun z => max (u.toFun z - k) 0 := ⟨_, rfl⟩
  rw [← hwdef]
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫⁻ z in backwardCylinder x t r,
      ENNReal.ofReal (w z - h) ^ (2 : ℝ) := ⟨_, rfl⟩
  rw [← hIdef]
  have hpt : ∀ z ∈ U ×ˢ Ioo t₀ t₁, ENNReal.ofReal (w z - h) ^ (2 : ℝ) =
      ENNReal.ofReal (max (u.toFun z - k') 0 ^ 2) := fun z hz => by
    rw [hwdef, indicator_of_mem hz, ofReal_rpow_two, max_max_sub _ _ hh, hk', sub_sub]
  have hmemB : ∀ z : Vec d × ℝ, z.1 ∈ ball x r → z ∈ ball x r ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨hz, trivial⟩
  have hcK : 0 ≤ K ^ 2 / (r - s) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgrad2 : ∀ y, euclideanNorm (PDE.spaceGradC1 η y) ^ 2 ≤ K ^ 2 / (r - s) ^ 2 := fun y => by
    rw [← div_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hgradη y) 2
  have hJ : ∀ σ τ, t₀ ≤ σ → τ ≤ t → Ioo σ τ ⊆ Ioo (t - r ^ 2) t := fun σ τ hσ hτ =>
    Ioo_subset_Ioo (hcase.trans hσ) hτ
  have hIn : ∀ σ τ, t₀ ≤ σ → τ ≤ t → ∀ z ∈ U ×ˢ Ioo σ τ, z ∈ U ×ˢ Ioo t₀ t₁ :=
    fun σ τ hσ hτ z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hY : ∀ σ τ, t₀ ≤ σ → τ ≤ t → ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal
      (8 * Λ * max (u.toFun z - k') 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) ≤
        ENNReal.ofReal (8 * Λ * (K ^ 2 / (r - s) ^ 2)) * I := by
    intro σ τ hσ hτ
    rw [hIdef]
    refine setLIntegral_le_cylinder hUm measurableSet_Ioo (t := t) (r := r) (x := x)
      (hJ σ τ hσ hτ) ENNReal.ofReal_ne_top fun z hz => ?_
    by_cases hzr : z.1 ∈ ball x r
    · rw [indicator_of_mem (hmemB z hzr), hpt z (hIn σ τ hσ hτ z hz),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hΛ0) hcK)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : 0 ≤ 8 * Λ * max (u.toFun z - k') 0 ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hΛ0) (sq_nonneg _)
      calc 8 * Λ * max (u.toFun z - k') 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2
          ≤ 8 * Λ * max (u.toFun z - k') 0 ^ 2 * (K ^ 2 / (r - s) ^ 2) :=
            mul_le_mul_of_nonneg_left (hgrad2 _) h8
        _ = 8 * Λ * (K ^ 2 / (r - s) ^ 2) * max (u.toFun z - k') 0 ^ 2 := by ring
    · rw [hgrad0 _ hzr]; simp [euclideanNorm, euclideanSq, dot]
  have hZ : ∀ σ τ, t₀ ≤ σ → τ ≤ t → ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal
      (max (u.toFun z - k') 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) ≤
        ENNReal.ofReal (K ^ 2 / (r - s) ^ 2) * I := by
    intro σ τ hσ hτ
    rw [hIdef]
    refine setLIntegral_le_cylinder hUm measurableSet_Ioo (t := t) (r := r) (x := x)
      (hJ σ τ hσ hτ) ENNReal.ofReal_ne_top fun z hz => ?_
    by_cases hzr : z.1 ∈ ball x r
    · rw [indicator_of_mem (hmemB z hzr), hpt z (hIn σ τ hσ hτ z hz), ← ENNReal.ofReal_mul hcK]
      refine ENNReal.ofReal_le_ofReal ?_
      calc max (u.toFun z - k') 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2
          ≤ max (u.toFun z - k') 0 ^ 2 * (K ^ 2 / (r - s) ^ 2) :=
            mul_le_mul_of_nonneg_left (hgrad2 _) (sq_nonneg _)
        _ = K ^ 2 / (r - s) ^ 2 * max (u.toFun z - k') 0 ^ 2 := by ring
    · rw [hgrad0 _ hzr]; simp [euclideanNorm, euclideanSq, dot]
  -- the constants
  have hrs : 0 < (r - s) ^ 2 := pow_pos (by linarith) 2
  have hC1 : 2 * (8 * Λ * (K ^ 2 / (r - s) ^ 2)) + 2 * (K ^ 2 / (r - s) ^ 2) ≤
      energyConst d Λ / (r - s) ^ 2 := by
    rw [energyConst, ← hKdef,
      show 2 * (8 * Λ * (K ^ 2 / (r - s) ^ 2)) + 2 * (K ^ 2 / (r - s) ^ 2) =
        (16 * Λ * K ^ 2 + 2 * K ^ 2) / (r - s) ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg K]) hrs.le
  have hC8 : 8 * Λ * (K ^ 2 / (r - s) ^ 2) ≤ energyConst d Λ / (r - s) ^ 2 := by
    have := mul_nonneg hΛ0 hcK
    linarith
  -- small slices near `t₀`
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ τ ∈ Ioc t₀ t, ∃ σ ∈ Ioo t₀ τ,
      ∫⁻ y in U, ENNReal.ofReal (η y ^ 2 * max (u.toFun (y, σ) - k') 0 ^ 2) ≤
        ENNReal.ofReal ε := fun ε hε τ hτ =>
    exists_small_slice_near_initial hΛ a hU hb.measure_lt_top ψ u hu hD hM (k := k')
      (w := fun y => η y ^ 2) (hη.pow 2) (hηc.comp_left (g := fun y : ℝ => y ^ 2) (by simp))
      (fun y => ⟨sq_nonneg _, hηsq y⟩) ht₁.le
      (fun y hy hw σ hσ => hψk y hy (by
        by_contra hyr
        exact hw (by simp [hηball y hyr])) σ hσ) hε hτ
  -- the slices after `t₀`
  have hsup : ∀ τ ∈ Ioo t₀ t,
      ∫⁻ y in U, ENNReal.ofReal (η y ^ 2 * max (u.toFun (y, τ) - k') 0 ^ 2) ≤
        ENNReal.ofReal (8 * Λ * (K ^ 2 / (r - s) ^ 2)) * I := by
    intro τ hτ
    refine ennreal_le_of_forall_three fun ε hε => ?_
    obtain ⟨σ, hσ, hXσ⟩ := hsmall ε hε τ ⟨hτ.1, hτ.2.le⟩
    have hc := caccioppoli_absorbed_Ioo hd hΛ a hUL hb ψ u hu hD k' hη hη1' hσ.1 hσ.2
      (hτ.2.trans ht₁) (hdomI σ τ hσ.1 hτ.2.le)
    refine le_self_add.trans (hc.trans ?_)
    rw [add_comm]
    exact add_le_add (hY σ τ hσ.1.le hτ.2.le)
      (hXσ.trans (le_mul_of_one_le_left zero_le (by norm_num)))
  -- the witnesses: zero up to `t₀`
  obtain ⟨v, hv⟩ : ∃ v : Vec d × ℝ → ℝ,
      v = ((univ : Set (Vec d)) ×ˢ Ioi t₀).indicator (cutExt U η u.toFun k') := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Vec d × ℝ → Vec d,
      g = ((univ : Set (Vec d)) ×ˢ Ioi t₀).indicator (cutExtGrad U η u.toFun u.grad k') :=
    ⟨_, rfl⟩
  have hS1 : MeasurableSet ((univ : Set (Vec d)) ×ˢ Ioi t₀) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have hS2 : MeasurableSet (U ×ˢ (univ : Set ℝ)) := hUm.prod MeasurableSet.univ
  have hμ : ((volume.restrict ((univ : Set (Vec d)) ×ˢ Ioo (t - s ^ 2) t)).restrict
      ((univ : Set (Vec d)) ×ˢ Ioi t₀)).restrict (U ×ˢ (univ : Set ℝ)) ≤
        volume.restrict (U ×ˢ Ioo t₀ t₁) := by
    rw [Measure.restrict_restrict hS2, Measure.restrict_restrict (hS2.inter hS1)]
    refine Measure.restrict_mono ?_ le_rfl
    intro z hz
    exact ⟨hz.1.1.1, hz.1.2.2, hz.2.2.2.trans ht₁⟩
  have hum : AEMeasurable u.toFun (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    u.memL2.aestronglyMeasurable.aemeasurable
  have hgm : AEMeasurable u.grad (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    aemeasurable_pi_iff.2 fun i => (u.gradMemL2 i).aestronglyMeasurable.aemeasurable
  have hvm : AEMeasurable v (volume.restrict ((univ : Set (Vec d)) ×ˢ Ioo (t - s ^ 2) t)) := by
    rw [hv, aemeasurable_indicator_iff hS1, cutExt_eq, aemeasurable_indicator_iff hS2]
    exact (hη.continuous.comp continuous_fst).aemeasurable.mul
      (((hum.mono_measure hμ).sub_const k').max aemeasurable_const)
  have hgmm : AEMeasurable g (volume.restrict ((univ : Set (Vec d)) ×ˢ Ioo (t - s ^ 2) t)) := by
    rw [hg, aemeasurable_indicator_iff hS1, cutExtGrad_eq, aemeasurable_indicator_iff hS2]
    exact ((hη.continuous.comp continuous_fst).aemeasurable.smul
      ((measurable_ind_pos.comp_aemeasurable ((hum.mono_measure hμ).sub_const k')).smul
        (hgm.mono_measure hμ))).add
      ((((hum.mono_measure hμ).sub_const k').max aemeasurable_const).smul
        ((continuous_classicalGradient hη).comp continuous_fst).aemeasurable)
  have hv0 : ∀ z : Vec d × ℝ, ¬ t₀ < z.2 → v z = 0 := fun z hz => by
    rw [hv, indicator_of_notMem fun h' => hz h'.2]
  have hv1 : ∀ z : Vec d × ℝ, t₀ < z.2 → v z = cutExt U η u.toFun k' z := fun z hz => by
    rw [hv, indicator_of_mem (show z ∈ (univ : Set (Vec d)) ×ˢ Ioi t₀ from ⟨trivial, hz⟩)]
  have hg0 : ∀ z : Vec d × ℝ, ¬ t₀ < z.2 → g z = 0 := fun z hz => by
    rw [hg, indicator_of_notMem fun h' => hz h'.2]
  have hg1 : ∀ z : Vec d × ℝ, t₀ < z.2 → g z = cutExtGrad U η u.toFun u.grad k' z :=
    fun z hz => by
      rw [hg, indicator_of_mem (show z ∈ (univ : Set (Vec d)) ×ˢ Ioi t₀ from ⟨trivial, hz⟩)]
  obtain ⟨L, hL0, hLip⟩ := exists_eucLip_of_contDiff hη hηc
  refine ⟨v, g, hvm, hgmm, ?_, ?_, ?_, ?_⟩
  · -- the slices are in `H¹(ℝ^d)`
    have hsl := PDE.Parabolic.Energy.ae_slice_memLp hUm u.memL2
    have hslg1 (i : Fin d) := PDE.Parabolic.Energy.ae_slice_memLp hUm (u.gradMemL2 i)
    have hslg := ae_all_iff.2 hslg1
    have a1 : ∀ᵐ τ ∂(volume.restrict (Ioo (t - s ^ 2) t)), τ ∈ Ioo t₀ t₁ →
        MemLp (U.indicator fun y => u.toFun (y, τ)) 2 volume :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 hsl)
    have a2 := ae_restrict_of_ae (s := Ioo (t - s ^ 2) t)
      ((ae_restrict_iff' measurableSet_Ioo).1 hslg)
    have a3 : ∀ᵐ τ ∂(volume.restrict (Ioo (t - s ^ 2) t)), τ ∈ Ioo t₀ t₁ →
        PDE.HasWeakGradientOn U (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ) :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 u.sliceWeakGradient)
    have a4 : ∀ᵐ τ ∂(volume.restrict (Ioo (t - s ^ 2) t)), τ ∈ Ioo t₀ t₁ →
        H01 U (PDE.parSlice (fun z => u.toFun z - ψ.toFun z) τ)
          (PDE.parSlice (fun z => u.grad z - ψ.grad z) τ) :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 hD.1)
    filter_upwards [a1, a2, a3, a4, ae_restrict_mem measurableSet_Ioo] with τ h1 h2 h3 h4 hτ
    by_cases hτ0 : t₀ < τ
    · have hτI : τ ∈ Ioo t₀ t₁ := ⟨hτ0, hτ.2.trans ht₁⟩
      let ut : PDE.H1Function U :=
        ⟨PDE.parSlice u.toFun τ, PDE.parSlice u.grad τ,
          (memLp_indicator_iff_restrict hUm).1 (h1 hτI),
          fun i => (memLp_indicator_iff_restrict hUm).1 (h2 hτI i), h3 hτI⟩
      let up := PDE.Ch4Infra.positivePartOpen hU ut k'
        (PDE.Ch4Infra.memL2On_positivePart_of_finite ut hUt k')
      let um := PDE.Ch4Infra.mulLip hU up hLip hL0 hη1'
      have hH : H01 U um.toFun um.grad := H01_of_nonneg_of_le hU hUt um (H01_abs hU hUt (h4 hτI))
        (ae_of_all _ fun y => mul_nonneg (hη01 y).1 (le_max_right _ _))
        (ae_restrict_of_forall_mem hUm fun y hy => by
          show η y * max (u.toFun (y, τ) - k') 0 ≤ |u.toFun (y, τ) - ψ.toFun (y, τ)|
          by_cases hyr : y ∈ ball x r
          · have hk := hψk y hy hyr τ ⟨hτ0, hτ.2⟩
            calc η y * max (u.toFun (y, τ) - k') 0 ≤ 1 * max (u.toFun (y, τ) - k') 0 :=
                  mul_le_mul_of_nonneg_right (hη01 y).2 (le_max_right _ _)
              _ ≤ |u.toFun (y, τ) - ψ.toFun (y, τ)| := by
                  rw [one_mul]
                  exact max_le (by linarith [le_abs_self (u.toFun (y, τ) - ψ.toFun (y, τ))])
                    (abs_nonneg _)
          · rw [hηball y hyr, zero_mul]; exact abs_nonneg _)
      refine ⟨PDE.H10Function.zeroExtendToH1 isOpen_univ hU (subset_univ U) hH.toH10Function,
        ?_, ?_⟩
      · funext y
        rw [hv1 (y, τ) hτ0]
        rfl
      · funext y
        rw [hg1 (y, τ) hτ0]
        rfl
    · refine ⟨0, ?_, ?_⟩
      · funext y
        rw [hv0 (y, τ) hτ0]
        rfl
      · funext y
        rw [hg0 (y, τ) hτ0]
        rfl
  · -- `v = (w - h)₊` on `Q_s`
    refine ae_restrict_of_forall_mem ((isOpen_eball x s).measurableSet.prod measurableSet_Ioo)
      fun z hz => ?_
    obtain ⟨hz1, hz2⟩ : z.1 ∈ ball x s ∧ z.2 ∈ Ioo (t - s ^ 2) t := hz
    by_cases hzI : z ∈ U ×ˢ Ioo t₀ t₁
    · rw [hv1 z hzI.2.1, hwdef, indicator_of_mem hzI]
      simp only [cutExt, indicator_of_mem hzI.1]
      rw [hη1 z.1 hz1, one_mul, max_max_sub _ _ hh, hk', sub_sub]
    · rw [hwdef, indicator_of_notMem hzI, zero_sub, max_eq_right (by linarith)]
      by_cases hτ0 : t₀ < z.2
      · have hzU : z.1 ∉ U := fun h' => hzI ⟨h', hτ0, hz2.2.trans ht₁⟩
        rw [hv1 z hτ0]
        simp only [cutExt, indicator_of_notMem hzU]
      · exact hv0 z hτ0
  · -- the bound at each time
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    by_cases hτ0 : t₀ < τ
    · have e : (∫⁻ y, ‖v (y, τ)‖ₑ ^ (2 : ℝ)) =
          ∫⁻ y in U, ENNReal.ofReal (η y ^ 2 * max (u.toFun (y, τ) - k') 0 ^ 2) := by
        rw [← lintegral_indicator hUm]
        refine lintegral_congr fun y => ?_
        rw [hv1 (y, τ) hτ0]
        by_cases hy : y ∈ U
        · simp only [cutExt, indicator_of_mem hy]
          rw [enorm_rpow_two, mul_pow]
        · simp only [cutExt, indicator_of_notMem hy]
          simp
      rw [e]
      exact (hsup τ ⟨hτ0, hτ.2⟩).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC8) zero_le)
    · have e : (∫⁻ y, ‖v (y, τ)‖ₑ ^ (2 : ℝ)) = 0 := by
        rw [← lintegral_zero]
        refine lintegral_congr fun y => ?_
        rw [hv0 (y, τ) hτ0]
        simp
      rw [e]
      exact zero_le
  · -- the gradient bound
    have hqI : Integrable (energyDensity a u) (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
      integrable_vecDot (fun i => MaximumPrinciple.memLp_flux hΛ a u i) u.gradMemL2
    have hq0 : ∀ z, 0 ≤ energyDensity a u z := fun z => vecDot_flux_grad_nonneg a u z
    obtain ⟨F2, hF2⟩ : ∃ F2 : Vec d × ℝ → ℝ, F2 = fun z => 2 * energyDensity a u z +
        2 * ((u.toFun z - k') ^ 2 * (K ^ 2 / (r - s) ^ 2)) := ⟨_, rfl⟩
    have hfinU : IsFiniteMeasure (volume.restrict (U ×ˢ Ioo t₀ t₁)) := ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top hb.measure_lt_top (by simp)⟩
    have hF2int : Integrable F2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) := by
      rw [hF2]
      exact (hqI.const_mul 2).add
        ((((u.memL2.sub (memLp_const k')).integrable_sq).mul_const _).const_mul 2)
    have hptg : ∀ z, ENNReal.ofReal (euclideanSq (cutExtGrad U η u.toFun u.grad k' z)) ≤
        2 * ENNReal.ofReal ((if 0 < u.toFun z - k' then 1 else 0) * η z.1 ^ 2 *
          energyDensity a u z) +
        2 * ENNReal.ofReal (max (u.toFun z - k') 0 ^ 2 *
          euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := fun z => by
      have h1 := euclideanSq_grad_le_energyDensity a u z
      have h2 := mul_nonneg (ind_pos_nonneg (u.toFun z - k')) (sq_nonneg (η z.1))
      have h3 := hq0 z
      have h4 : 0 ≤ max (u.toFun z - k') 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h5 := mul_le_mul_of_nonneg_left h1 h2
      calc ENNReal.ofReal (euclideanSq (cutExtGrad U η u.toFun u.grad k' z))
          ≤ ENNReal.ofReal (2 * ((if 0 < u.toFun z - k' then 1 else 0) * η z.1 ^ 2 *
              energyDensity a u z) + 2 * (max (u.toFun z - k') 0 ^ 2 *
              euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2)) :=
            ENNReal.ofReal_le_ofReal ((euclideanSq_cutExtGrad_le z).trans (by linarith))
        _ = _ := by
            rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg h2 h3))
              (mul_nonneg (by norm_num) h4), ENNReal.ofReal_mul (p := 2) (by norm_num),
              ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
    have hptF : ∀ z, ENNReal.ofReal (euclideanSq (cutExtGrad U η u.toFun u.grad k' z)) ≤
        ENNReal.ofReal (F2 z) := fun z => by
      refine ENNReal.ofReal_le_ofReal ((euclideanSq_cutExtGrad_le z).trans ?_)
      rw [hF2]
      have h1 := euclideanSq_grad_le_energyDensity a u z
      have hi1 : (if 0 < u.toFun z - k' then (1 : ℝ) else 0) * η z.1 ^ 2 ≤ 1 := by
        have := hηsq z.1
        have := sq_nonneg (η z.1)
        split_ifs <;> nlinarith
      have hE := euclideanSq_nonneg' (u.grad z)
      have i1 := mul_le_mul hi1 h1 hE zero_le_one
      have hm : max (u.toFun z - k') 0 ^ 2 ≤ (u.toFun z - k') ^ 2 := by
        rcases le_total (u.toFun z - k') 0 with hn | hn
        · rw [max_eq_right hn, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [max_eq_left hn]
      have i2 := mul_le_mul hm (hgrad2 z.1) (sq_nonneg _) (sq_nonneg _)
      show _ ≤ 2 * energyDensity a u z + 2 * ((u.toFun z - k') ^ 2 * (K ^ 2 / (r - s) ^ 2))
      linarith
    -- the choice of `δ` and of `σ`
    have hl : Tendsto ((volume.restrict (U ×ˢ Ioo t₀ t₁)) ∘ fun δ => U ×ˢ Ioc t₀ (t₀ + δ))
        (𝓝[>] 0) (𝓝 0) := by
      have hlim : Tendsto (fun δ : ℝ => volume U * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0)))
          (Or.inr hUt)
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => zero_le) fun δ => ?_
      refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
      simp only
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, add_sub_cancel_left]
    have hT := tendsto_setLIntegral_zero hF2int.lintegral_lt_top.ne hl
    refine ennreal_le_of_forall_three fun ε hε => ?_
    obtain ⟨δ, hδε, hδ⟩ := ((hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < t - t₀ by linarith))).exists
    have hδt : t₀ + δ < t := by linarith [hδ.2]
    have hR : ∫⁻ z in U ×ˢ Ioc t₀ (t₀ + δ), ENNReal.ofReal (F2 z)
        ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)) =
          ∫⁻ z in U ×ˢ Ioc t₀ (t₀ + δ), ENNReal.ofReal (F2 z) := by
      rw [Measure.restrict_restrict (hUm.prod measurableSet_Ioc),
        inter_eq_left.2 (prod_mono subset_rfl (Ioc_subset_Ioo_right (by linarith)))]
    simp only [hR] at hδε
    obtain ⟨σ, hσ, hXσ⟩ := hsmall ε hε (t₀ + δ) ⟨by linarith [hδ.1], hδt.le⟩
    have hσt : σ < t := hσ.2.trans hδt
    have hc := caccioppoli_absorbed_Ioo hd hΛ a hUL hb ψ u hu hD k' hη hη1' hσ.1 hσt ht₁
      (hdomI σ t hσ.1 le_rfl)
    have hsubσ : U ×ˢ Ioo σ t ⊆ U ×ˢ Ioo t₀ t₁ :=
      prod_mono subset_rfl (Ioo_subset_Ioo hσ.1.le ht₁.le)
    have hμσ : volume.restrict (U ×ˢ Ioo σ t) ≤ volume.restrict (U ×ˢ Ioo t₀ t₁) :=
      Measure.restrict_mono hsubσ le_rfl
    have hQm : AEMeasurable (fun z => 2 * ENNReal.ofReal
        ((if 0 < u.toFun z - k' then 1 else 0) * η z.1 ^ 2 * energyDensity a u z))
        (volume.restrict (U ×ˢ Ioo σ t)) :=
      ((((measurable_ind_pos.comp_aemeasurable ((hum.mono_measure hμσ).sub_const k')).mul
        ((hη.continuous.comp continuous_fst).aemeasurable.pow_const 2)).mul
          (hqI.aemeasurable.mono_measure hμσ)).ennreal_ofReal).const_mul 2
    have hA : ∀ z, ‖PDE.vecEuclideanNorm (g z)‖ₑ ^ (2 : ℝ) = (U ×ˢ Ioi t₀).indicator
        (fun z => ENNReal.ofReal (euclideanSq (cutExtGrad U η u.toFun u.grad k' z))) z :=
      fun z => by
        by_cases h1 : z ∈ U ×ˢ Ioi t₀
        · rw [indicator_of_mem h1, hg1 z h1.2, enorm_rpow_two, vecEuclideanNorm_sq]
        · rw [indicator_of_notMem h1]
          have hgz : g z = 0 := by
            by_cases hτ0 : t₀ < z.2
            · rw [hg1 z hτ0, cutExtGrad_eq, indicator_of_notMem fun h' => h1 ⟨h'.1, hτ0⟩]
            · exact hg0 z hτ0
          rw [hgz, enorm_rpow_two, vecEuclideanNorm_sq]
          simp [euclideanSq, dot]
    have hUI : MeasurableSet (U ×ˢ Ioi t₀) := hUm.prod measurableSet_Ioi
    have h2Λ : 0 ≤ 2 * (8 * Λ * (K ^ 2 / (r - s) ^ 2)) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hΛ0) hcK)
    calc ∫⁻ z in (univ : Set (Vec d)) ×ˢ Ioo (t - s ^ 2) t, ‖PDE.vecEuclideanNorm (g z)‖ₑ ^ (2 : ℝ)
        = ∫⁻ z in (U ×ˢ Ioi t₀) ∩ ((univ : Set (Vec d)) ×ˢ Ioo (t - s ^ 2) t),
            ENNReal.ofReal (euclideanSq (cutExtGrad U η u.toFun u.grad k' z)) := by
          rw [← Measure.restrict_restrict hUI, ← lintegral_indicator hUI]
          exact lintegral_congr hA
      _ ≤ ∫⁻ z in U ×ˢ Ioo t₀ t,
            ENNReal.ofReal (euclideanSq (cutExtGrad U η u.toFun u.grad k' z)) :=
          lintegral_mono_set fun z hz => ⟨hz.1.1, hz.1.2, hz.2.2.2⟩
      _ ≤ (∫⁻ z in U ×ˢ Ioc t₀ σ,
            ENNReal.ofReal (euclideanSq (cutExtGrad U η u.toFun u.grad k' z))) +
          ∫⁻ z in U ×ˢ Ioo σ t,
            ENNReal.ofReal (euclideanSq (cutExtGrad U η u.toFun u.grad k' z)) := by
          refine (lintegral_mono_set ?_).trans (lintegral_union_le _ _ _)
          intro z hz
          rcases le_or_gt z.2 σ with h' | h'
          · exact Or.inl ⟨hz.1, hz.2.1, h'⟩
          · exact Or.inr ⟨hz.1, h', hz.2.2⟩
      _ ≤ ENNReal.ofReal ε + (2 * (ENNReal.ofReal ε +
            ENNReal.ofReal (8 * Λ * (K ^ 2 / (r - s) ^ 2)) * I) +
            2 * (ENNReal.ofReal (K ^ 2 / (r - s) ^ 2) * I)) := by
          refine add_le_add ?_ ?_
          · calc _ ≤ ∫⁻ z in U ×ˢ Ioc t₀ σ, ENNReal.ofReal (F2 z) :=
                  lintegral_mono fun z => hptF z
              _ ≤ ∫⁻ z in U ×ˢ Ioc t₀ (t₀ + δ), ENNReal.ofReal (F2 z) :=
                  lintegral_mono_set (prod_mono subset_rfl (Ioc_subset_Ioc_right hσ.2.le))
              _ ≤ _ := hδε.le
          · refine (lintegral_mono fun z => hptg z).trans ?_
            rw [lintegral_add_left' hQm, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le)
              (mul_le_mul_of_nonneg_left (hZ σ t hσ.1.le le_rfl) zero_le)
            exact le_add_self.trans (hc.trans (add_le_add hXσ (hY σ t hσ.1.le le_rfl)))
      _ = 3 * ENNReal.ofReal ε + ENNReal.ofReal (2 * (8 * Λ * (K ^ 2 / (r - s) ^ 2)) +
            2 * (K ^ 2 / (r - s) ^ 2)) * I := by
          rw [ENNReal.ofReal_add h2Λ (mul_nonneg (by norm_num) hcK),
            ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_ofNat]
          ring
      _ ≤ _ := by
          rw [add_comm]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC1) zero_le) le_rfl

/-- **The energy hypothesis for `(-u - k)₊` on every backward cylinder with top time in
`(t₀, t₁)`**, for `ψ ≥ -k` on the cylinder and `ψ` bounded. -/
theorem hasDeGiorgiEnergy_negPart_initial (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ}
    (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {M : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ M)
    (k : ℝ) (x : Vec d) {t ρ : ℝ} (ht₀ : t₀ < t) (ht₁ : t < t₁)
    (hψ : ∀ z ∈ backwardCylinder x t ρ ∩ U ×ˢ Ioo t₀ t₁, -k ≤ ψ.toFun z) :
    HasDeGiorgiEnergy ((U ×ˢ Ioo t₀ t₁).indicator fun z => max (-u.toFun z - k) 0) x t ρ
      (energyConst d Λ) := by
  have hD' : IsParabolicDirichletZero U t₀ t₁
      (fun z => (negParH1 u).toFun z - (negParH1 ψ).toFun z)
      (fun z => (negParH1 u).grad z - (negParH1 ψ).grad z) := by
    have e1 : (fun z => (negParH1 u).toFun z - (negParH1 ψ).toFun z) =
        fun z => -(u.toFun z - ψ.toFun z) := funext fun z => by
      simp only [negParH1]; ring
    have e2 : (fun z => (negParH1 u).grad z - (negParH1 ψ).grad z) =
        fun z => -(u.grad z - ψ.grad z) := funext fun z => by
      simp only [negParH1]; rw [neg_sub_neg, neg_sub]
    rw [e1, e2]
    exact isParabolicDirichletZero_neg hD
  exact hasDeGiorgiEnergy_posPart_initial hd hΛ a hUL hb (negParH1 ψ) (negParH1 u)
    (isParabolicSolution_negParH1 a hu) hD' (M := M)
    (fun z hz => by rw [show (negParH1 ψ).toFun z = -ψ.toFun z from rfl, abs_neg]; exact hM z hz)
    k x ht₀ ht₁ fun z hz => by
      have := hψ z hz
      show -ψ.toFun z ≤ k
      linarith

/-- The energy hypothesis holds trivially, with `v = 0`, for a `w` vanishing before `t`. -/
theorem hasDeGiorgiEnergy_of_vanish {w : Vec d × ℝ → ℝ} {x : Vec d} {t ρ C₀ : ℝ}
    (hw : ∀ z : Vec d × ℝ, z.2 < t → w z = 0) : HasDeGiorgiEnergy w x t ρ C₀ := by
  intro h hh s r hs hsr hr
  have hg : ∀ z : Vec d × ℝ,
      ‖PDE.vecEuclideanNorm ((0 : Vec d × ℝ → Vec d) z)‖ₑ ^ (2 : ℝ) = 0 := fun z => by
    rw [enorm_rpow_two, vecEuclideanNorm_sq]
    simp [euclideanSq, dot]
  refine ⟨0, 0, aemeasurable_const, aemeasurable_const,
    ae_of_all _ fun τ => ⟨0, by funext y; rfl, by funext y; rfl⟩, ?_,
    ae_of_all _ fun τ => by simp, ?_⟩
  · refine ae_restrict_of_forall_mem ((isOpen_eball x s).measurableSet.prod measurableSet_Ioo)
      fun z hz => ?_
    rw [hw z hz.2.2, zero_sub, max_eq_right (by linarith)]
    rfl
  · simp only [hg, lintegral_zero]
    exact zero_le

/-- **The energy hypothesis on the cylinders reaching `t₀`, for `(u - k)₊`**: the statement of
`CrossingTruncationEnergy U t₀ t₁ u.toFun ψ.toFun (E3.energyConst d Λ)`
(AppE/PropositionE3Inputs.lean), for a bounded `ψ`. -/
theorem crossingTruncationEnergy_posPart (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ}
    (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {M : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ M) :
    ∀ (k : ℝ) (x : Vec d) (t ρ : ℝ), 0 < ρ → t - ρ ^ 2 ≤ t₀ → t < t₁ →
      (∀ w ∈ backwardCylinder x t ρ ∩ U ×ˢ Ioo t₀ t₁, ψ.toFun w ≤ k) →
      HasDeGiorgiEnergy ((U ×ˢ Ioo t₀ t₁).indicator fun z => max (u.toFun z - k) 0) x t ρ
        (energyConst d Λ) := by
  intro k x t ρ _ _ ht₁ hψ
  by_cases ht : t₀ < t
  · exact hasDeGiorgiEnergy_posPart_initial hd hΛ a hUL hb ψ u hu hD hM k x ht ht₁ hψ
  · exact hasDeGiorgiEnergy_of_vanish fun z hz =>
      indicator_of_notMem (fun h' => ht (h'.2.1.trans hz)) _

/-- **The energy hypothesis on the cylinders reaching `t₀`, for `(-u - k)₊`**: the statement of
`CrossingTruncationEnergy U t₀ t₁ (-u.toFun) (-ψ.toFun) (E3.energyConst d Λ)`
(AppE/PropositionE3Inputs.lean), for a bounded `ψ`. -/
theorem crossingTruncationEnergy_negPart (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ}
    (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {M : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ M) :
    ∀ (k : ℝ) (x : Vec d) (t ρ : ℝ), 0 < ρ → t - ρ ^ 2 ≤ t₀ → t < t₁ →
      (∀ w ∈ backwardCylinder x t ρ ∩ U ×ˢ Ioo t₀ t₁, (-ψ.toFun) w ≤ k) →
      HasDeGiorgiEnergy ((U ×ˢ Ioo t₀ t₁).indicator fun z => max ((-u.toFun) z - k) 0) x t ρ
        (energyConst d Λ) := by
  intro k x t ρ _ _ ht₁ hψ
  by_cases ht : t₀ < t
  · refine hasDeGiorgiEnergy_negPart_initial hd hΛ a hUL hb ψ u hu hD hM k x ht ht₁
      fun w hw => ?_
    have := hψ w hw
    simp only [Pi.neg_apply] at this
    linarith
  · exact hasDeGiorgiEnergy_of_vanish fun z hz =>
      indicator_of_notMem (fun h' => ht (h'.2.1.trans hz)) _

end E3

end QSH
