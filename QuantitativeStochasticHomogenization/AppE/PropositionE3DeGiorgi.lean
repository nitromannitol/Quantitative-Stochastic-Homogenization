import QuantitativeStochasticHomogenization.AppE.Statements
import EllipticRegularity.Parabolic.Sobolev.ParabolicSlices

/-!
# Proposition E.3: the De Giorgi `L^∞` bound on backward cylinders

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: the book
proves it by "the parabolic De Giorgi–Nash–Moser theory, see Nash [110] and Moser [100, 101]"
(AKM.txt 30288–30289). This file gives the `L^∞` half of that theory in De Giorgi's form: a function
whose truncations `(w - h)₊` obey the parabolic energy (Caccioppoli) inequality on every pair of
concentric backward cylinders inside `Q_ρ(t, x)` is bounded on `Q_{ρ/2}(t, x)` by a multiple of its
normalized `L²` norm on `Q_ρ(t, x)`: `ess sup_{Q_{ρ/2}} w ≤ C ‖w‖_{L̲²(Q_ρ)}`.

The energy inequality is the hypothesis `E3.HasDeGiorgiEnergy`: for every level `h ≥ 0` and
radii `ρ/2 ≤ s < r ≤ ρ` there is a function `v` on `ℝ^d × (t - s², t)` with `H¹(ℝ^d)` slices
(a cutoff of `(w - h)₊`) that equals `(w - h)₊` on `Q_s` and whose `L^∞(L²)` and gradient
energies are at most `C₀ (r - s)⁻² ∫_{Q_r} (w - h)₊²`. For a nonnegative weak subsolution this
is the Caccioppoli inequality for `(w - h)₊` with a cutoff between `Q_s` and `Q_r`.

* `E3.levelEnergy_step`: one De Giorgi step, from the parabolic Gagliardo–Nirenberg inequality
  (`PDE.Parabolic.exists_spatial_gagliardo_nirenberg_energy_constant`, integrated in time),
  Hölder's inequality on the level set and Chebyshev's inequality;
* `E3.deGiorgi_numeric`: the numerical lemma `Y_{n+1} ≤ A Bⁿ Y_n^{1+α}`;
* `E3.ae_le_of_hasDeGiorgiEnergy`: the iteration over the levels `K(1 - 2⁻ⁿ)` and the radii
  `ρ/2 + ρ 2^{-n-1}`;
* `E3.deGiorgi_essSup_le`, `E3.deGiorgi_essSupNorm_le`: the normalized bound.

CORRESPONDENCE: no line of AKM states these lemmas; they are the De Giorgi `L^∞` step of the De
Giorgi–Nash–Moser theory behind AKM.txt 30288–30289.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E3

variable {d : ℕ}

/-! ## The energy hypothesis -/

/-- **The De Giorgi energy inequalities on `Q_ρ(t, x)`** with constant `C₀`: for every level
`h ≥ 0` and radii `ρ/2 ≤ s < r ≤ ρ` there are `v`, `g` on `ℝ^d × (t - s², t)` with
`H¹(ℝ^d)` slices (`g` the weak gradient of almost every slice of `v`), `v = (w - h)₊` almost
everywhere on `Q_s(t, x)`, and
`ess sup_τ ∫ v(·, τ)² + ∫∫ |g|² ≤ C₀ (r - s)⁻² ∫_{Q_r(t, x)} (w - h)₊²` (each term separately).
For a nonnegative weak subsolution `w` this is the Caccioppoli inequality for `(w - h)₊`, with
`v = ζ (w - h)₊` for a cutoff `ζ` equal to `1` on `Q_s` and vanishing near the parabolic boundary
of `Q_r`. -/
def HasDeGiorgiEnergy (w : Vec d × ℝ → ℝ) (x : Vec d) (t ρ C₀ : ℝ) : Prop :=
  ∀ h : ℝ, 0 ≤ h → ∀ s r : ℝ, ρ / 2 ≤ s → s < r → r ≤ ρ →
    ∃ (v : Vec d × ℝ → ℝ) (g : Vec d × ℝ → Vec d),
      AEMeasurable v (volume.restrict (univ ×ˢ Ioo (t - s ^ 2) t)) ∧
      AEMeasurable g (volume.restrict (univ ×ˢ Ioo (t - s ^ 2) t)) ∧
      (∀ᵐ τ ∂(volume.restrict (Ioo (t - s ^ 2) t)), ∃ f : PDE.H1Function (univ : Set (Vec d)),
        f.toFun = (fun y => v (y, τ)) ∧ f.grad = (fun y => g (y, τ))) ∧
      (∀ᵐ z ∂(volume.restrict (backwardCylinder x t s)), v z = max (w z - h) 0) ∧
      (∀ᵐ τ ∂(volume.restrict (Ioo (t - s ^ 2) t)),
        ∫⁻ y, ‖v (y, τ)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C₀ / (r - s) ^ 2) *
          ∫⁻ z in backwardCylinder x t r, ENNReal.ofReal (w z - h) ^ (2 : ℝ)) ∧
      ∫⁻ z in univ ×ˢ Ioo (t - s ^ 2) t, ‖PDE.vecEuclideanNorm (g z)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (C₀ / (r - s) ^ 2) *
          ∫⁻ z in backwardCylinder x t r, ENNReal.ofReal (w z - h) ^ (2 : ℝ)

/-- The energy hypothesis is monotone in the constant. -/
theorem HasDeGiorgiEnergy.mono {w : Vec d × ℝ → ℝ} {x : Vec d} {t ρ C₀ C₁ : ℝ}
    (hE : HasDeGiorgiEnergy w x t ρ C₀) (hC : C₀ ≤ C₁) : HasDeGiorgiEnergy w x t ρ C₁ := by
  intro h hh s r hs hsr hr
  obtain ⟨v, g, hv, hg, hsl, heq, hL2, hgr⟩ := hE h hh s r hs hsr hr
  have hle : ENNReal.ofReal (C₀ / (r - s) ^ 2) ≤ ENNReal.ofReal (C₁ / (r - s) ^ 2) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC (sq_nonneg _))
  refine ⟨v, g, hv, hg, hsl, heq, ?_, hgr.trans (mul_le_mul_of_nonneg_right hle zero_le)⟩
  filter_upwards [hL2] with τ hτ
  exact hτ.trans (mul_le_mul_of_nonneg_right hle zero_le)

/-- The level energy `∫_{Q_r(t, x)} (w - h)₊²`. -/
def levelEnergy (w : Vec d × ℝ → ℝ) (x : Vec d) (t h r : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in backwardCylinder x t r, ENNReal.ofReal (w z - h) ^ (2 : ℝ)

/-! ## Elementary facts -/

/-- Concentric backward cylinders with the same top time are nested. -/
theorem backwardCylinder_mono (x : Vec d) (t : ℝ) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    backwardCylinder x t s ⊆ backwardCylinder x t r :=
  prod_mono (fun _ hy => lt_of_lt_of_le hy hsr)
    (Ioo_subset_Ioo_left (by
      nlinarith [mul_nonneg (sub_nonneg.2 hsr) (add_nonneg hs (hs.trans hsr))]))

/-- Lebesgue measure on `ℝ^d × J` is the product of Lebesgue measure on `ℝ^d` and on `J`. -/
theorem volume_restrict_univ_prod (J : Set ℝ) :
    (volume : Measure (Vec d × ℝ)).restrict (univ ×ˢ J) =
      (volume : Measure (Vec d)).prod (volume.restrict J) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- `|Q_ρ(t, x)| = |B₁| ρ^{d+2}`. -/
theorem volume_backwardCylinder (x : Vec d) (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (backwardCylinder x t ρ) =
      ENNReal.ofReal ((volume (PDE.euclideanBall (0 : Vec d) 1)).toReal * ρ ^ (d + 2)) := by
  rw [backwardCylinder, Measure.volume_eq_prod, Measure.prod_prod, ball_eq_euclideanBall x hρ,
    PDE.volume_euclideanBall_eq_unit_mul_of_pos x hρ, Real.volume_Ioo, sub_sub_cancel,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (PDE.volume_euclideanBall_ne_top 0 zero_le_one), pow_add,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- `levelEnergy` is antitone in the level and monotone in the radius. -/
theorem levelEnergy_mono (w : Vec d × ℝ → ℝ) (x : Vec d) (t : ℝ) {h h' s r : ℝ}
    (hh : h ≤ h') (hs : 0 ≤ s) (hsr : s ≤ r) :
    levelEnergy w x t h' s ≤ levelEnergy w x t h r := by
  unfold levelEnergy
  refine (lintegral_mono_set (backwardCylinder_mono x t hs hsr)).trans
    (lintegral_mono fun z => ?_)
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) (by norm_num)

/-! ## One De Giorgi step -/

/-- The exponents of the step: `q = 2(d+2)/d`, `p = (d+2)/d`, `p' = (d+2)/2`. -/
theorem holderConjugate_exponents (hd : 0 < d) :
    (((d : ℝ) + 2) / d).HolderConjugate (((d : ℝ) + 2) / 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Real.holderConjugate_iff]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hd']; linarith
  · field_simp

/-- **One De Giorgi step**: for `0 ≤ h < h'` and `ρ/2 ≤ s < r ≤ ρ`,
`∫_{Q_s} (w - h')₊² ≤ G · (C₀ (r - s)⁻² ∫_{Q_r} (w - h)₊²) ·
((h' - h)⁻² ∫_{Q_r} (w - h)₊²)^{2/(d+2)}`,
by Hölder's inequality on `{w > h'}`, the parabolic Gagliardo–Nirenberg inequality for the
function `v` of the energy hypothesis, and Chebyshev's inequality. `G` depends only on `d`. -/
theorem levelEnergy_step (hd : 0 < d) :
    ∃ G : ℝ≥0∞, G ≠ ⊤ ∧ ∀ (w : Vec d × ℝ → ℝ) (x : Vec d) (t ρ C₀ : ℝ),
      AEMeasurable w (volume.restrict (backwardCylinder x t ρ)) →
      HasDeGiorgiEnergy w x t ρ C₀ →
      ∀ h h' s r : ℝ, 0 ≤ h → h < h' → ρ / 2 ≤ s → s < r → r ≤ ρ →
        levelEnergy w x t h' s ≤
          G * (ENNReal.ofReal (C₀ / (r - s) ^ 2) * levelEnergy w x t h r) *
            (ENNReal.ofReal (1 / (h' - h) ^ 2) * levelEnergy w x t h r) ^ (2 / ((d : ℝ) + 2)) := by
  have hd1 : 1 ≤ d := hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨Cg, hCg, hGN⟩ := PDE.Parabolic.exists_spatial_gagliardo_nirenberg_energy_constant d hd1
  set e : ℝ := (d : ℝ) / ((d : ℝ) + 2) with he
  set α : ℝ := 2 / ((d : ℝ) + 2) with hα
  set q : ℝ := 2 * ((d : ℝ) + 2) / d with hq
  have he0 : 0 ≤ e := by positivity
  have hα0 : 0 ≤ α := by positivity
  have hq0 : 0 < q := by positivity
  refine ⟨Cg ^ e, ENNReal.rpow_ne_top_of_nonneg he0 hCg, ?_⟩
  intro w x t ρ C₀ hw hE h h' s r hh hhh' hs hsr hr
  have hs0 : 0 < s := by linarith
  set J : Set ℝ := Ioo (t - s ^ 2) t with hJ
  obtain ⟨v, g, hv, hg, hsl, heq, hL2, hgr⟩ := hE h' (hh.trans hhh'.le) s r hs hsr hr
  set E : ℝ≥0∞ := ENNReal.ofReal (C₀ / (r - s) ^ 2) *
    ∫⁻ z in backwardCylinder x t r, ENNReal.ofReal (w z - h') ^ (2 : ℝ) with hEdef
  have hprod := volume_restrict_univ_prod (d := d) J
  rw [hprod] at hv hg hgr
  -- the gradient energy, as an iterated integral
  have hgP : AEMeasurable (fun z => ‖PDE.vecEuclideanNorm (g z)‖ₑ ^ (2 : ℝ))
      ((volume : Measure (Vec d)).prod (volume.restrict J)) :=
    (PDE.continuous_vecEuclideanNorm.measurable.comp_aemeasurable hg).enorm.pow_const _
  have hvP : AEMeasurable (fun z => ‖v z‖ₑ ^ q)
      ((volume : Measure (Vec d)).prod (volume.restrict J)) :=
    hv.enorm.pow_const _
  have hgrI : ∫⁻ τ in J, ∫⁻ y, ‖PDE.vecEuclideanNorm (g (y, τ))‖ₑ ^ (2 : ℝ) ≤ E := by
    rw [← lintegral_prod_symm _ hgP]; exact hgr
  -- Gagliardo–Nirenberg on almost every slice, integrated in time
  have hGNt : ∫⁻ τ in J, ∫⁻ y, ‖v (y, τ)‖ₑ ^ q ≤
      Cg * E ^ (2 / (d : ℝ)) * ∫⁻ τ in J, ∫⁻ y, ‖PDE.vecEuclideanNorm (g (y, τ))‖ₑ ^ (2 : ℝ) := by
    refine PDE.Parabolic.lintegral_le_of_ae_gagliardo_nirenberg_aemeasurable _ d hd1 Cg E
      hgP.lintegral_prod_left' hL2 ?_
    filter_upwards [hsl] with τ hτ
    obtain ⟨f, hf1, hf2⟩ := hτ
    have hfm : MemLp f.toFun 2 volume := by
      simpa only [PDE.MemL2On, PDE.MemLpOn, PDE.volumeOn, Measure.restrict_univ] using f.memL2
    have hgm : MemLp (fun y => PDE.vecEuclideanNorm (f.grad y)) 2 volume := by
      simpa only [PDE.volumeOn, Measure.restrict_univ] using f.gradMemL2.memLp_vecEuclideanNorm
    have h1 := hGN f
    rw [PDE.Parabolic.eLpNorm_rpow_eq_lintegral_enorm_rpow q hq0 hfm.aestronglyMeasurable] at h1
    have h2 : (eLpNorm f.toFun 2 volume) ^ (4 / (d : ℝ)) =
        (∫⁻ y, ‖f.toFun y‖ₑ ^ (2 : ℝ)) ^ (2 / (d : ℝ)) := by
      rw [← PDE.Parabolic.eLpNorm_rpow_eq_lintegral_enorm_rpow 2 two_pos
        hfm.aestronglyMeasurable, ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul]
      congr 1; ring
    have h3 : (eLpNorm (fun y => PDE.vecEuclideanNorm (f.grad y)) 2 volume) ^ (2 : ℝ) =
        ∫⁻ y, ‖PDE.vecEuclideanNorm (f.grad y)‖ₑ ^ (2 : ℝ) := by
      rw [← PDE.Parabolic.eLpNorm_rpow_eq_lintegral_enorm_rpow 2 two_pos
        hgm.aestronglyMeasurable, ENNReal.ofReal_ofNat]
    rw [h2, h3, hf1, hf2] at h1
    exact h1
  have hGNE : ∫⁻ z in backwardCylinder x t s, ‖v z‖ₑ ^ q ≤ Cg * E ^ (2 / (d : ℝ)) * E := by
    calc ∫⁻ z in backwardCylinder x t s, ‖v z‖ₑ ^ q
        ≤ ∫⁻ z in univ ×ˢ J, ‖v z‖ₑ ^ q :=
          lintegral_mono_set (prod_mono (subset_univ _) subset_rfl)
      _ = ∫⁻ τ in J, ∫⁻ y, ‖v (y, τ)‖ₑ ^ q := by
          rw [hprod, lintegral_prod_symm _ hvP]
      _ ≤ _ := hGNt.trans (mul_le_mul_of_nonneg_left hgrI zero_le)
  -- Hölder's inequality on the level set `{w > h'}`
  have hwS : AEMeasurable w (volume.restrict (backwardCylinder x t s)) :=
    hw.mono_measure (Measure.restrict_mono (backwardCylinder_mono x t hs0.le (hsr.le.trans hr))
      le_rfl)
  set F : Vec d × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z - h') ^ (2 : ℝ) with hF
  set gI : Vec d × ℝ → ℝ≥0∞ := {z | h' < w z}.indicator 1 with hgI
  have hFm : AEMeasurable F (volume.restrict (backwardCylinder x t s)) :=
    (hwS.sub_const h').ennreal_ofReal.pow_const _
  have hgIm : AEMeasurable gI (volume.restrict (backwardCylinder x t s)) :=
    aemeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const hwS)
  have hFg : ∀ z, F z = (F * gI) z := by
    intro z
    by_cases hz : h' < w z
    · simp [hF, hgI, hz]
    · have : ENNReal.ofReal (w z - h') = 0 := ENNReal.ofReal_eq_zero.2 (by linarith [not_lt.1 hz])
      simp [hF, hgI, hz, this]
  have hpq := holderConjugate_exponents hd
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (backwardCylinder x t s))
    hpq hFm hgIm
  have hFp : ∫⁻ z in backwardCylinder x t s, F z ^ (((d : ℝ) + 2) / d) =
      ∫⁻ z in backwardCylinder x t s, ‖v z‖ₑ ^ q := by
    refine lintegral_congr_ae ?_
    filter_upwards [heq] with z hz
    rw [hz, hF, ← ENNReal.rpow_mul, Real.enorm_eq_ofReal (le_max_right _ _)]
    have : ENNReal.ofReal (max (w z - h') 0) = ENNReal.ofReal (w z - h') := by
      rcases le_total (w z - h') 0 with h0 | h0
      · rw [max_eq_right h0, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.2 h0]
      · rw [max_eq_left h0]
    rw [this, hq]
    congr 1; ring
  have hgp : ∀ z, gI z ^ (((d : ℝ) + 2) / 2) = gI z := by
    intro z
    by_cases hz : h' < w z
    · simp [hgI, hz]
    · simp only [hgI, indicator_of_notMem (show z ∉ {z | h' < w z} from hz)]
      exact ENNReal.zero_rpow_of_pos (by positivity)
  -- Chebyshev: `|{w > h'} ∩ Q_s| ≤ (h' - h)⁻² ∫_{Q_r} (w - h)₊²`
  have hcheb : ∫⁻ z in backwardCylinder x t s, gI z ≤
      ENNReal.ofReal (1 / (h' - h) ^ 2) * levelEnergy w x t h r := by
    unfold levelEnergy
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono fun z => ?_).trans
      (lintegral_mono_set (backwardCylinder_mono x t hs0.le hsr.le))
    by_cases hz : h' < w z
    · simp only [hgI, indicator_of_mem (show z ∈ {z | h' < w z} from hz), Pi.one_apply]
      have hpos : 0 < w z - h := by linarith
      rw [ENNReal.ofReal_rpow_of_nonneg hpos.le (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by nlinarith)]
      nlinarith
    · simp [hgI, hz]
  -- the energy bound in terms of the lower level
  have hEle : E ≤ ENNReal.ofReal (C₀ / (r - s) ^ 2) * levelEnergy w x t h r := by
    refine mul_le_mul_of_nonneg_left (lintegral_mono fun z => ?_) zero_le
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) (by norm_num)
  -- the exponent algebra `(Cg E^{2/d} E)^{d/(d+2)} = Cg^{d/(d+2)} E`
  have hpow : (Cg * E ^ (2 / (d : ℝ)) * E) ^ e = Cg ^ e * E := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ he0, ENNReal.mul_rpow_of_nonneg _ _ he0,
      ← ENNReal.rpow_mul, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) he0]
    have : 2 / (d : ℝ) * e + e = 1 := by rw [he]; field_simp; ring
    rw [this, ENNReal.rpow_one]
  have h1p : 1 / (((d : ℝ) + 2) / d) = e := by rw [he]; field_simp
  have h1p' : 1 / (((d : ℝ) + 2) / 2) = α := by rw [hα]; field_simp
  calc levelEnergy w x t h' s
      = ∫⁻ z in backwardCylinder x t s, (F * gI) z := by
        unfold levelEnergy; exact lintegral_congr fun z => hFg z
    _ ≤ (∫⁻ z in backwardCylinder x t s, F z ^ (((d : ℝ) + 2) / d)) ^ (1 / (((d : ℝ) + 2) / d)) *
          (∫⁻ z in backwardCylinder x t s, gI z ^ (((d : ℝ) + 2) / 2)) ^
            (1 / (((d : ℝ) + 2) / 2)) := hHolder
    _ = (∫⁻ z in backwardCylinder x t s, ‖v z‖ₑ ^ q) ^ e *
          (∫⁻ z in backwardCylinder x t s, gI z) ^ α := by
        rw [hFp, h1p, h1p']; simp only [hgp]
    _ ≤ (Cg * E ^ (2 / (d : ℝ)) * E) ^ e *
          (ENNReal.ofReal (1 / (h' - h) ^ 2) * levelEnergy w x t h r) ^ α := by
        gcongr
    _ = Cg ^ e * E * (ENNReal.ofReal (1 / (h' - h) ^ 2) * levelEnergy w x t h r) ^ α := by
        rw [hpow]
    _ ≤ _ := by gcongr

/-! ## The numerical lemma -/

/-- **The De Giorgi numerical lemma**: if `Y_{n+1} ≤ A Bⁿ Y_n Y_n^α`, `A Y₀^α ≤ δ` and
`B δ^α ≤ 1`, then `Y_n ≤ Y₀ δⁿ`. -/
theorem deGiorgi_numeric {Y : ℕ → ℝ≥0∞} {A B δ : ℝ≥0∞} {α : ℝ} (hα : 0 ≤ α)
    (hY : ∀ n, Y (n + 1) ≤ A * B ^ n * Y n * Y n ^ α) (hA : A * Y 0 ^ α ≤ δ)
    (hB : B * δ ^ α ≤ 1) (n : ℕ) : Y n ≤ Y 0 * δ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (Y 0 * δ ^ n) ^ α = Y 0 ^ α * (δ ^ α) ^ n := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hα, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        mul_comm (n : ℝ) α, ENNReal.rpow_mul, ENNReal.rpow_natCast]
    calc Y (n + 1) ≤ A * B ^ n * Y n * Y n ^ α := hY n
      _ ≤ A * B ^ n * (Y 0 * δ ^ n) * (Y 0 * δ ^ n) ^ α := by gcongr
      _ = (A * Y 0 ^ α) * (B * δ ^ α) ^ n * (Y 0 * δ ^ n) := by rw [hpow, mul_pow]; ring
      _ ≤ δ * 1 * (Y 0 * δ ^ n) := by gcongr; exact pow_le_one₀ zero_le hB
      _ = Y 0 * δ ^ (n + 1) := by ring

/-! ## The iteration -/

/-- **De Giorgi iteration**: there is `c(d, C₀) > 0` such that, under the energy hypothesis,
`c ∫_{Q_ρ} w₊² ≤ K² ρ^{d+2}` with `K > 0` gives `w ≤ K` almost everywhere on `Q_{ρ/2}`. The levels
are `K(1 - 2⁻ⁿ)` and the radii `ρ/2 + ρ 2^{-n-1}`. -/
theorem ae_le_of_hasDeGiorgiEnergy (hd : 0 < d) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (w : Vec d × ℝ → ℝ) (x : Vec d) (t ρ : ℝ), 0 < ρ →
      AEMeasurable w (volume.restrict (backwardCylinder x t ρ)) →
      HasDeGiorgiEnergy w x t ρ C₀ →
      ∀ K : ℝ, 0 < K →
        ENNReal.ofReal c * levelEnergy w x t 0 ρ ≤ ENNReal.ofReal (K ^ 2 * ρ ^ (d + 2)) →
        ∀ᵐ z ∂(volume.restrict (backwardCylinder x t (ρ / 2))), w z ≤ K := by
  obtain ⟨G, hG, hstep⟩ := levelEnergy_step (d := d) hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set α : ℝ := 2 / ((d : ℝ) + 2) with hα
  have hα0 : 0 < α := by positivity
  set δr : ℝ := (1 / 2) ^ (d + 4) with hδr
  set X : ℝ := (16 * G.toReal * C₀ + 1) * 2 ^ (d + 4) with hX
  have hX0 : 0 < X := by positivity
  refine ⟨4 * X ^ (((d : ℝ) + 2) / 2), by positivity, ?_⟩
  intro w x t ρ hρ hw hE K hK hY0
  set hs : ℕ → ℝ := fun n => K - K / 2 ^ n with hhs
  set rs : ℕ → ℝ := fun n => ρ / 2 + ρ / 2 ^ (n + 1) with hrs
  set Y : ℕ → ℝ≥0∞ := fun n => levelEnergy w x t (hs n) (rs n) with hYdef
  have hY00 : Y 0 = levelEnergy w x t 0 ρ := by
    simp only [hYdef, hhs, hrs]; norm_num
  have h4 : ∀ n : ℕ, (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := fun n => by rw [← mul_pow]; norm_num
  -- the recursion `Y_{n+1} ≤ A Bⁿ Y_n^{1+α}`
  have hrec : ∀ n, Y (n + 1) ≤
      (G * ENNReal.ofReal (16 * C₀ / ρ ^ 2) * ENNReal.ofReal (4 / K ^ 2) ^ α) *
        (4 * 4 ^ α) ^ n * Y n * Y n ^ α := by
    intro n
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have key := hstep w x t ρ C₀ hw hE (hs n) (hs (n + 1)) (rs (n + 1)) (rs n)
      (by simp only [hhs]
          have : K / 2 ^ n ≤ K := div_le_self hK.le (one_le_pow₀ (by norm_num))
          linarith)
      (by simp only [hhs]
          have : K / 2 ^ (n + 1) < K / 2 ^ n :=
            div_lt_div_of_pos_left hK h2n (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n))
          linarith)
      (by simp only [hrs]
          have : 0 ≤ ρ / 2 ^ (n + 1 + 1) := by positivity
          linarith)
      (by simp only [hrs]
          have : ρ / 2 ^ (n + 1 + 1) < ρ / 2 ^ (n + 1) :=
            div_lt_div_of_pos_left hρ (by positivity)
              (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))
          linarith)
      (by simp only [hrs]
          have h2 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have : ρ / 2 ^ (n + 1) ≤ ρ / 2 := div_le_div_of_nonneg_left hρ.le (by norm_num) h2
          linarith)
    have e1 : C₀ / (rs n - rs (n + 1)) ^ 2 = 16 * C₀ / ρ ^ 2 * 4 ^ n := by
      simp only [hrs, pow_succ, h4]
      field_simp
      ring
    have e2 : 1 / (hs (n + 1) - hs n) ^ 2 = 4 / K ^ 2 * 4 ^ n := by
      simp only [hhs, pow_succ, h4]
      field_simp
      ring
    rw [e1, e2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at key
    refine key.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
      ← ENNReal.rpow_natCast (4 : ℝ≥0∞), ← ENNReal.rpow_mul, mul_comm (n : ℝ) α,
      ENNReal.rpow_mul, ENNReal.rpow_natCast, ENNReal.rpow_natCast, mul_pow]
    simp only [hYdef]
    ring
  -- the smallness condition `A Y₀^α ≤ δ`
  have hY0le : Y 0 ≤ ENNReal.ofReal (K ^ 2 * ρ ^ (d + 2) / (4 * X ^ (((d : ℝ) + 2) / 2))) := by
    rw [hY00, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact hY0
  have hY0top : Y 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hY0le
  have hρα : (ρ ^ (d + 2)) ^ α = ρ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, hα]
    push_cast
    rw [show ((d : ℝ) + 2) * (2 / ((d : ℝ) + 2)) = (2 : ℕ) by push_cast; field_simp,
      Real.rpow_natCast]
  have hXα : (X ^ (((d : ℝ) + 2) / 2)) ^ α = X := by
    rw [← Real.rpow_mul hX0.le, hα,
      show ((d : ℝ) + 2) / 2 * (2 / ((d : ℝ) + 2)) = 1 by field_simp, Real.rpow_one]
  have hA : (G * ENNReal.ofReal (16 * C₀ / ρ ^ 2) * ENNReal.ofReal (4 / K ^ 2) ^ α) * Y 0 ^ α ≤
      ENNReal.ofReal δr := by
    have hGr0 : 0 ≤ G.toReal := ENNReal.toReal_nonneg
    calc (G * ENNReal.ofReal (16 * C₀ / ρ ^ 2) * ENNReal.ofReal (4 / K ^ 2) ^ α) * Y 0 ^ α
        ≤ (G * ENNReal.ofReal (16 * C₀ / ρ ^ 2) * ENNReal.ofReal (4 / K ^ 2) ^ α) *
            ENNReal.ofReal (K ^ 2 * ρ ^ (d + 2) / (4 * X ^ (((d : ℝ) + 2) / 2))) ^ α := by
          gcongr
      _ = ENNReal.ofReal (G.toReal * (16 * C₀ / ρ ^ 2) *
            ((4 / K ^ 2) ^ α * (K ^ 2 * ρ ^ (d + 2) / (4 * X ^ (((d : ℝ) + 2) / 2))) ^ α)) := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ G.toReal * (16 * C₀ / ρ ^ 2)),
            ENNReal.ofReal_mul hGr0,
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (4 / K ^ 2) ^ α),
            ENNReal.ofReal_toReal hG,
            ← ENNReal.ofReal_rpow_of_nonneg (x := 4 / K ^ 2) (by positivity) hα0.le,
            ← ENNReal.ofReal_rpow_of_nonneg
              (x := K ^ 2 * ρ ^ (d + 2) / (4 * X ^ (((d : ℝ) + 2) / 2))) (by positivity) hα0.le]
          ring
      _ ≤ ENNReal.ofReal δr := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsimp : 4 / K ^ 2 * (K ^ 2 * ρ ^ (d + 2) / (4 * X ^ (((d : ℝ) + 2) / 2))) =
              ρ ^ (d + 2) / X ^ (((d : ℝ) + 2) / 2) := by
            field_simp
          rw [← Real.mul_rpow (by positivity) (by positivity), hsimp,
            Real.div_rpow (by positivity) (by positivity), hρα, hXα]
          have hval : G.toReal * (16 * C₀ / ρ ^ 2) * (ρ ^ 2 / X) =
              16 * G.toReal * C₀ / X := by
            field_simp
          rw [hval, div_le_iff₀ hX0, hX, hδr]
          have h2 : (1 / 2 : ℝ) ^ (d + 4) * 2 ^ (d + 4) = 1 := by
            rw [← mul_pow]; norm_num
          nlinarith [h2, mul_nonneg hGr0 hC₀.le]
  have hB : (4 * 4 ^ α) * ENNReal.ofReal δr ^ α ≤ 1 := by
    have hδ0 : 0 ≤ δr := by positivity
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) hα0.le,
      ENNReal.ofReal_rpow_of_nonneg hδ0 hα0.le, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h4δ : (4 : ℝ) * δr = (1 / 2) ^ (d + 2) := by
      rw [hδr, show d + 4 = (d + 2) + 2 by omega, pow_add]; ring
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hδ0, h4δ, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), hα]
    push_cast
    rw [show ((d : ℝ) + 2) * (2 / ((d : ℝ) + 2)) = (2 : ℕ) by push_cast; field_simp,
      Real.rpow_natCast]
    norm_num
  have hdecay := deGiorgi_numeric hα0.le hrec hA hB
  -- passing to the limit
  have hδ1 : ENNReal.ofReal δr < 1 :=
    ENNReal.ofReal_lt_one.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have htend : Tendsto (fun n => Y 0 * ENNReal.ofReal δr ^ n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hδ1)
      (Or.inr hY0top)
  have hbound : ∀ n, levelEnergy w x t K (ρ / 2) ≤ Y 0 * ENNReal.ofReal δr ^ n := by
    intro n
    refine le_trans ?_ (hdecay n)
    refine levelEnergy_mono w x t ?_ (by positivity) ?_
    · simp only [hhs]
      have : 0 ≤ K / 2 ^ n := by positivity
      linarith
    · simp only [hrs]
      have : 0 ≤ ρ / 2 ^ (n + 1) := by positivity
      linarith
  have hzero : levelEnergy w x t K (ρ / 2) = 0 :=
    le_antisymm (ge_of_tendsto' htend hbound) zero_le
  have hwh : AEMeasurable w (volume.restrict (backwardCylinder x t (ρ / 2))) :=
    hw.mono_measure (Measure.restrict_mono
      (backwardCylinder_mono x t (by positivity) (by linarith)) le_rfl)
  rw [levelEnergy, lintegral_eq_zero_iff' ((hwh.sub_const K).ennreal_ofReal.pow_const _)] at hzero
  filter_upwards [hzero] with z hz
  have hz' : ENNReal.ofReal (w z - K) ^ (2 : ℝ) = 0 := hz
  rw [ENNReal.rpow_eq_zero_iff] at hz'
  rcases hz' with ⟨h0, -⟩ | ⟨h0, -⟩
  · linarith [ENNReal.ofReal_eq_zero.1 h0]
  · exact absurd h0 ENNReal.ofReal_ne_top

/-! ## The normalized bound -/

/-- **The De Giorgi `L^∞` bound** (the `L^∞` half of the De Giorgi–Nash–Moser theory behind
Proposition E.3, AKM.txt 30288–30289): for every `C₀` there is `C(d, C₀)` such that every `w`
satisfying the De Giorgi energy inequalities on `Q_ρ(t, x)` with constant `C₀`
(`HasDeGiorgiEnergy`, e.g. a nonnegative weak subsolution through its Caccioppoli inequality)
obeys `ess sup_{Q_{ρ/2}(t, x)} w₊ ≤ C ‖w‖_{L̲²(Q_ρ(t, x))}`. -/
theorem deGiorgi_essSup_le (hd : 0 < d) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d × ℝ → ℝ) (x : Vec d) (t ρ : ℝ), 0 < ρ →
      AEMeasurable w (volume.restrict (backwardCylinder x t ρ)) →
      HasDeGiorgiEnergy w x t ρ C₀ →
      essSup (fun z => ENNReal.ofReal (w z)) (volume.restrict (backwardCylinder x t (ρ / 2))) ≤
        ENNReal.ofReal C * spaceTimeMeanLpNorm (backwardCylinder x t ρ) 2 w := by
  obtain ⟨c, hc, hit⟩ := ae_le_of_hasDeGiorgiEnergy hd (max C₀ 1) (by positivity)
  set ω : ℝ := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hCpos : 0 < Real.sqrt (c * ω) := Real.sqrt_pos.2 (by positivity)
  refine ⟨Real.sqrt (c * ω), hCpos, ?_⟩
  intro w x t ρ hρ hw hE
  have hE' := hE.mono (le_max_left C₀ 1)
  set N := spaceTimeMeanLpNorm (backwardCylinder x t ρ) 2 w with hN
  set C := Real.sqrt (c * ω) with hC
  by_cases hNtop : N = ⊤
  · rw [hNtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']
    exact le_top
  have hvol : volume (backwardCylinder x t ρ) = ENNReal.ofReal (ω * ρ ^ (d + 2)) :=
    volume_backwardCylinder x t hρ
  have hvol0 : volume (backwardCylinder x t ρ) ≠ 0 := by
    rw [hvol]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hvoltop : volume (backwardCylinder x t ρ) ≠ ⊤ := by
    rw [hvol]; exact ENNReal.ofReal_ne_top
  have hN2 : N ^ (2 : ℝ) = (volume (backwardCylinder x t ρ))⁻¹ *
      ∫⁻ z in backwardCylinder x t ρ, ‖w z‖ₑ ^ (2 : ℝ) := by
    rw [hN, spaceTimeMeanLpNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
      ENNReal.ofNat_ne_top (hw.aestronglyMeasurable.smul_measure _),
      ← ENNReal.rpow_mul, lintegral_smul_measure]
    norm_num
  have hNr : N ^ (2 : ℝ) = ENNReal.ofReal (N.toReal ^ 2) := by
    rw [← ENNReal.ofReal_toReal hNtop, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by norm_num), Real.rpow_two, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have hY0 : levelEnergy w x t 0 ρ ≤
      ENNReal.ofReal (ω * ρ ^ (d + 2)) * ENNReal.ofReal (N.toReal ^ 2) := by
    rw [← hvol, ← hNr, hN2, ← mul_assoc, ENNReal.mul_inv_cancel hvol0 hvoltop, one_mul]
    refine lintegral_mono fun z => ?_
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [sub_zero, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  set K := C * N.toReal + ε with hK
  have hK0 : 0 < K := by positivity
  have hcond : ENNReal.ofReal c * levelEnergy w x t 0 ρ ≤ ENNReal.ofReal (K ^ 2 * ρ ^ (d + 2)) := by
    calc ENNReal.ofReal c * levelEnergy w x t 0 ρ
        ≤ ENNReal.ofReal c *
            (ENNReal.ofReal (ω * ρ ^ (d + 2)) * ENNReal.ofReal (N.toReal ^ 2)) :=
          mul_le_mul_of_nonneg_left hY0 zero_le
      _ = ENNReal.ofReal ((C * N.toReal) ^ 2 * ρ ^ (d + 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc.le, mul_pow, hC,
            Real.sq_sqrt (by positivity)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (K ^ 2 * ρ ^ (d + 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : C * N.toReal ≤ K := by linarith
          have h0 : 0 ≤ C * N.toReal := by positivity
          gcongr
  have hae := hit w x t ρ hρ hw hE' K hK0 hcond
  calc essSup (fun z => ENNReal.ofReal (w z)) (volume.restrict (backwardCylinder x t (ρ / 2)))
      ≤ ENNReal.ofReal K :=
        essSup_le_of_ae_le _ (hae.mono fun z hz => ENNReal.ofReal_le_ofReal hz)
    _ = ENNReal.ofReal C * N + ε := by
        rw [hK, ENNReal.ofReal_add (by positivity) hε'.le, ENNReal.ofReal_mul hCpos.le,
          ENNReal.ofReal_toReal hNtop, ENNReal.ofReal_coe_nnreal]

/-- **The De Giorgi `L^∞` bound for nonnegative functions**, in the norms of Proposition E.3:
`‖w‖_{L^∞(Q_{ρ/2}(t, x))} ≤ C(d, C₀) ‖w‖_{L̲²(Q_ρ(t, x))}` (`essSupNorm`, `spaceTimeMeanLpNorm`)
for `w ≥ 0` satisfying the De Giorgi energy inequalities on `Q_ρ(t, x)` with constant `C₀`. -/
theorem deGiorgi_essSupNorm_le (hd : 0 < d) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d × ℝ → ℝ) (x : Vec d) (t ρ : ℝ), 0 < ρ →
      AEMeasurable w (volume.restrict (backwardCylinder x t ρ)) →
      (∀ᵐ z ∂(volume.restrict (backwardCylinder x t ρ)), 0 ≤ w z) →
      HasDeGiorgiEnergy w x t ρ C₀ →
      essSupNorm (backwardCylinder x t (ρ / 2)) w ≤
        ENNReal.ofReal C * spaceTimeMeanLpNorm (backwardCylinder x t ρ) 2 w := by
  obtain ⟨C, hC, hmain⟩ := deGiorgi_essSup_le hd C₀
  refine ⟨C, hC, fun w x t ρ hρ hw hnn hE => ?_⟩
  have hnn' : ∀ᵐ z ∂(volume.restrict (backwardCylinder x t (ρ / 2))), 0 ≤ w z :=
    ae_restrict_of_ae_restrict_of_subset
      (backwardCylinder_mono x t (by positivity) (by linarith)) hnn
  rw [essSupNorm, essSup_congr_ae (hnn'.mono fun z hz => by
    show ENNReal.ofReal |w z| = ENNReal.ofReal (w z)
    rw [abs_of_nonneg hz])]
  exact hmain w x t ρ hρ hw hE

end E3

end QSH
