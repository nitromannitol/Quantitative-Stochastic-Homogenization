import QuantitativeStochasticHomogenization.AppE.PropositionE3Holder

/-!
# Proposition E.3, card E3-5: oscillation decay at interior and boundary points

FILL (library; the proof of Proposition E.3, AKM.txt 30286-30300, is "based on the parabolic
De Giorgi–Nash–Moser theory", without details). Plan ref e3plan, steps 3-4: the oscillation decay
`essOsc (Q_{ρ/8}(z) ∩ Ω) u ≤ (1 - θ) essOsc (Q_ρ(z) ∩ Ω) u + osc_{Q_ρ(z) ∩ Ω} ψ`
(`parEssOsc_decay_of_truncationWeakHarnack`), with `θ = 1/(2C)`, from the weak Harnack
inequality applied to the truncations `M - max(u, k)` and `min(u, k') - m` (extended by constants
off `Ω`), at interior and at boundary points. With card E3-6 this gives the Hölder bound
(`essParabolicHolderSeminorm_le_of_truncationWeakHarnack`).

The inputs of the other cards are hypotheses here (named `Prop`s):
* `TruncationWeakHarnack Ω u ψ T ρ₀ η C` (cards E3-1, E3-2, E3-3, and the library weak Harnack
  inequality `PDE.Ch5NashWeakHarnackProof.result` rescaled to `Q_ρ(z)`, with the windows
  `Q⁻ = B_{ρ/2}(x) × (t - 3ρ²/4, t - ρ²/2)` (`lowerWindow`) and `Q⁺ = Q_{ρ/2}(z)`): for a level
  `k ≤ M`, `M` an essential upper bound of `u` on `Q_ρ(z) ∩ Ω`, which is either arbitrary (if
  `Q_ρ(z) ⊆ Ω`) or above `ψ` on `Q_ρ(z) ∩ Ω`, the function `v = M - max(u, k)` on `Ω`,
  `v = M - k` off `Ω`, is a nonnegative supersolution on `Q_ρ(z)`; if `v = M - k` on a fraction
  `η` of `Q⁻`, then `essinf_{Q⁺} v ≥ (M - k)/C`, i.e. `u ≤ M - (M - k)/C` a.e. on `Q⁺ ∩ Ω`.
  It is assumed for `(u, ψ)` and for `(-u, -ψ)`.
* `ExteriorDensity Ω T ρ₀ η` (the exterior density of a Lipschitz domain, AppC, and the initial
  time): if `Q_{ρ/4}(z) ⊄ Ω`, a fraction `η` of `Q⁻_ρ(z)` lies outside `Ω`. For
  `Ω = U × (t₀, t₁)`: a point of `Q_{ρ/4}(z)` outside `U` gives `B_{ρ/4}(y) ⊆ B_{ρ/2}(x)` with
  `y ∉ U`, and a point before `t₀` puts the whole time window of `Q⁻` before `t₀`.

The ratio `1/8` comes from the windows: at an interior point (`Q_{ρ/4}(z) ⊆ Ω`) the weak
Harnack inequality on `Q_{ρ/4}(z)` controls `Q⁺_{ρ/4} = Q_{ρ/8}(z)`; at a boundary point it is
applied on `Q_ρ(z)`, whose `Q⁺ = Q_{ρ/2}(z)` contains `Q_{ρ/8}(z)`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Definitions: the windows and the inputs of the other cards -/

/-- The lower window of the weak Harnack inequality on `Q_ρ(x, t)`, the image of
`B_{1/2} × (-3/4, -1/2)` (library, `PDE.Ch5NashWeakHarnackProof.result`):
`B_{ρ/2}(x) × (t - 3ρ²/4, t - ρ²/2)`. -/
def lowerWindow (z : Vec d × ℝ) (ρ : ℝ) : Set (Vec d × ℝ) :=
  {w | euclideanNorm (w.1 - z.1) < ρ / 2 ∧ z.2 - 3 * ρ ^ 2 / 4 < w.2 ∧ w.2 < z.2 - ρ ^ 2 / 2}

/-- **The weak Harnack inequality for the truncations** (input of cards E3-1, E3-2, E3-3 and of
the library weak Harnack inequality): for centers `z` with `z_t ≤ T`, radii `ρ ≤ ρ₀`, and levels
`k ≤ M` with `u ≤ M` a.e. on `Q_ρ(z) ∩ Ω` and either `Q_ρ(z) ⊆ Ω` or `ψ ≤ k` on `Q_ρ(z) ∩ Ω`:
if the set of `w ∈ Q⁻` with `w ∉ Ω` or `u(w) ≤ k` has measure at least `η |Q⁻|`, then
`u ≤ M - (M - k)/C` a.e. on `Q_{ρ/2}(z) ∩ Ω`. -/
def TruncationWeakHarnack (Ω : Set (Vec d × ℝ)) (u ψ : Vec d × ℝ → ℝ) (T ρ₀ η C : ℝ) : Prop :=
  ∀ z : Vec d × ℝ, z.2 ≤ T → ∀ ρ ∈ Ioc (0 : ℝ) ρ₀, ∀ k M : ℝ,
    (backwardCylinder z.1 z.2 ρ ⊆ Ω ∨ ∀ w ∈ backwardCylinder z.1 z.2 ρ ∩ Ω, ψ w ≤ k) →
    k ≤ M →
    (∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 ρ ∩ Ω)), u w ≤ M) →
    ENNReal.ofReal η * volume (lowerWindow z ρ) ≤
      volume {w | w ∈ lowerWindow z ρ ∧ (w ∈ Ω → u w ≤ k)} →
    ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 2) ∩ Ω)), u w ≤ M - (M - k) / C

/-- **The exterior density** (input of AppC for a Lipschitz domain, and of the initial time):
for centers `z` with `z_t ≤ T` and radii `ρ ≤ ρ₀`, if `Q_{ρ/4}(z) ⊄ Ω`, then
`|Q⁻_ρ(z) \ Ω| ≥ η |Q⁻_ρ(z)|`. -/
def ExteriorDensity (Ω : Set (Vec d × ℝ)) (T ρ₀ η : ℝ) : Prop :=
  ∀ z : Vec d × ℝ, z.2 ≤ T → ∀ ρ ∈ Ioc (0 : ℝ) ρ₀, ¬backwardCylinder z.1 z.2 (ρ / 4) ⊆ Ω →
    ENNReal.ofReal η * volume (lowerWindow z ρ) ≤ volume (lowerWindow z ρ \ Ω)

/-! ## Cylinders -/

/-- Q_R(x, t) ⊆ Q_R'(x, t) for 0 ≤ R ≤ R'. -/
theorem backwardCylinder_mono {x : Vec d} {t R R' : ℝ} (hR : 0 ≤ R) (h : R ≤ R') :
    backwardCylinder x t R ⊆ backwardCylinder x t R' := by
  intro w hw
  obtain ⟨h1, h2, h3⟩ := mem_backwardCylinder_iff.1 hw
  exact mem_backwardCylinder_iff.2 ⟨by linarith, by nlinarith, h3⟩

private theorem cyl_inter_mono {Ω : Set (Vec d × ℝ)} {z : Vec d × ℝ} {R R' : ℝ} (hR : 0 ≤ R)
    (h : R ≤ R') : backwardCylinder z.1 z.2 R ∩ Ω ⊆ backwardCylinder z.1 z.2 R' ∩ Ω :=
  inter_subset_inter_left Ω (backwardCylinder_mono hR h)

/-! ## Essential bounds and the essential oscillation -/

/-- An a.e. statement on `V` holds for a.e. pair of `V × V` in each coordinate. -/
private theorem ae_prod_of_ae {μ : Measure (Vec d × ℝ)} [SFinite μ] {P : Vec d × ℝ → Prop}
    (h : ∀ᵐ w ∂μ, P w) : (∀ᵐ p ∂(μ.prod μ), P p.1) ∧ ∀ᵐ p ∂(μ.prod μ), P p.2 := by
  rw [ae_iff] at h
  constructor
  · rw [ae_iff]
    refine measure_mono_null (t := toMeasurable μ {w | ¬P w} ×ˢ univ) (fun p hp =>
      ⟨subset_toMeasurable μ _ hp, mem_univ _⟩) ?_
    rw [Measure.prod_prod, measure_toMeasurable, h, zero_mul]
  · rw [ae_iff]
    refine measure_mono_null (t := univ ×ˢ toMeasurable μ {w | ¬P w}) (fun p hp =>
      ⟨mem_univ _, subset_toMeasurable μ _ hp⟩) ?_
    rw [Measure.prod_prod, measure_toMeasurable, h, mul_zero]

/-- Essential bounds `m ≤ u ≤ M` on `V` bound the essential oscillation by `M - m`. -/
theorem parEssOsc_le_ofReal {V : Set (Vec d × ℝ)} {u : Vec d × ℝ → ℝ} {m M : ℝ}
    (h : ∀ᵐ w ∂(volume.restrict V), m ≤ u w ∧ u w ≤ M) :
    parEssOsc V u ≤ ENNReal.ofReal (M - m) := by
  obtain ⟨h1, h2⟩ := ae_prod_of_ae h
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h1, h2] with p a b
  exact ENNReal.ofReal_le_ofReal
    (abs_sub_le_iff.2 ⟨by linarith [a.2, b.1], by linarith [a.1, b.2]⟩)

/-- **Essential bounds from a finite essential oscillation**: for `ε > 0` there are essential
bounds `m ≤ u ≤ M` on `V` with `M - m ≤ essOsc_V u + ε` (the essential supremum and infimum,
up to `ε`; a pair of sets of positive measure where `u` is near them has positive product
measure). -/
theorem exists_bounds_of_parEssOsc_ne_top {V : Set (Vec d × ℝ)} {u : Vec d × ℝ → ℝ}
    (hO : parEssOsc V u ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ m M : ℝ, m ≤ M ∧ (∀ᵐ w ∂(volume.restrict V), m ≤ u w ∧ u w ≤ M) ∧
      ENNReal.ofReal (M - m) ≤ parEssOsc V u + ENNReal.ofReal ε := by
  set μ := volume.restrict V with hμ
  set o := (parEssOsc V u).toReal with ho
  have hpair : ∀ᵐ p ∂(μ.prod μ), |u p.1 - u p.2| ≤ o := by
    filter_upwards [ENNReal.ae_le_essSup (μ := μ.prod μ)
      (fun p : (Vec d × ℝ) × (Vec d × ℝ) => ENNReal.ofReal |u p.1 - u p.2|)] with p hp
    exact (ENNReal.ofReal_le_iff_le_toReal hO).1 hp
  by_cases hμ0 : μ = 0
  · refine ⟨0, 0, le_rfl, ?_, by simp⟩
    rw [hμ0]
    simp
  have : (ae μ).NeBot := ae_neBot.2 hμ0
  obtain ⟨q₀, hq₀⟩ := (Measure.ae_ae_of_ae_prod hpair).exists
  set S := {c : ℝ | ∀ᵐ w ∂μ, u w ≤ c} with hSdef
  set L := {c : ℝ | ∀ᵐ w ∂μ, c ≤ u w} with hLdef
  have hS : u q₀ + o ∈ S := by
    show ∀ᵐ w ∂μ, u w ≤ u q₀ + o
    filter_upwards [hq₀] with y hy
    have hy' : |u q₀ - u y| ≤ o := hy
    linarith [(abs_sub_le_iff.1 hy').2]
  have hL : u q₀ - o ∈ L := by
    show ∀ᵐ w ∂μ, u q₀ - o ≤ u w
    filter_upwards [hq₀] with y hy
    have hy' : |u q₀ - u y| ≤ o := hy
    linarith [(abs_sub_le_iff.1 hy').1]
  have hS' : ∀ᵐ w ∂μ, u w ≤ u q₀ + o := hS
  have hL' : ∀ᵐ w ∂μ, u q₀ - o ≤ u w := hL
  have hSb : BddBelow S := ⟨u q₀ - o, fun c hc => by
    have hc' : ∀ᵐ w ∂μ, u w ≤ c := hc
    obtain ⟨w, hw1, hw2⟩ := (hc'.and hL').exists
    linarith⟩
  have hLb : BddAbove L := ⟨u q₀ + o, fun c hc => by
    have hc' : ∀ᵐ w ∂μ, c ≤ u w := hc
    obtain ⟨w, hw1, hw2⟩ := (hc'.and hS').exists
    linarith⟩
  set M₀ := sInf S with hM₀
  set m₀ := sSup L with hm₀
  have hgap : M₀ - m₀ ≤ o := by
    by_contra hlt
    rw [not_le] at hlt
    set δ := (M₀ - m₀ - o) / 2 with hδ
    have hA : μ {w | M₀ - δ < u w} ≠ 0 := by
      intro h0
      have hmem : M₀ - δ ∈ S := by
        show ∀ᵐ w ∂μ, u w ≤ M₀ - δ
        rw [ae_iff]
        simpa only [not_le] using h0
      have := csInf_le hSb hmem
      linarith
    have hB : μ {w | u w < m₀ + δ} ≠ 0 := by
      intro h0
      have hmem : m₀ + δ ∈ L := by
        show ∀ᵐ w ∂μ, m₀ + δ ≤ u w
        rw [ae_iff]
        simpa only [not_le] using h0
      have := le_csSup hLb hmem
      linarith
    have hprod : μ.prod μ ({w | M₀ - δ < u w} ×ˢ {w | u w < m₀ + δ}) ≠ 0 := by
      rw [Measure.prod_prod]
      exact mul_ne_zero hA hB
    obtain ⟨p, hp, hpo⟩ : ∃ p ∈ {w | M₀ - δ < u w} ×ˢ {w | u w < m₀ + δ},
        |u p.1 - u p.2| ≤ o := by
      by_contra hne
      simp only [not_exists, not_and, not_le] at hne
      apply hprod
      rw [ae_iff] at hpair
      exact measure_mono_null (fun p hp => not_le.2 (hne p hp)) hpair
    have h1 : M₀ - δ < u p.1 := hp.1
    have h2 : u p.2 < m₀ + δ := hp.2
    have := le_abs_self (u p.1 - u p.2)
    linarith
  obtain ⟨M, hMS, hMlt⟩ := exists_lt_of_csInf_lt ⟨_, hS⟩ (show sInf S < sInf S + ε / 2 by linarith)
  obtain ⟨m, hmL, hmgt⟩ := exists_lt_of_lt_csSup ⟨_, hL⟩ (show sSup L - ε / 2 < sSup L by linarith)
  have hmL' : ∀ᵐ w ∂μ, m ≤ u w := hmL
  have hMS' : ∀ᵐ w ∂μ, u w ≤ M := hMS
  have hmM : m ≤ M := by
    obtain ⟨w, hw1, hw2⟩ := (hmL'.and hMS').exists
    linarith
  refine ⟨m, M, hmM, hmL'.and hMS', ?_⟩
  calc ENNReal.ofReal (M - m) ≤ ENNReal.ofReal (o + ε) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal o + ENNReal.ofReal ε := ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le
    _ = parEssOsc V u + ENNReal.ofReal ε := by rw [ho, ENNReal.ofReal_toReal hO]

/-- A finite oscillation of `ψ` on `V` bounds `|ψ(w) - ψ(w₀)|` for `w, w₀ ∈ V`. -/
theorem abs_sub_le_of_parOsc_ne_top {V : Set (Vec d × ℝ)} {ψ : Vec d × ℝ → ℝ}
    (hP : parOsc V ψ ≠ ⊤) {w w₀ : Vec d × ℝ} (hw : w ∈ V) (hw₀ : w₀ ∈ V) :
    |ψ w - ψ w₀| ≤ (parOsc V ψ).toReal := by
  have h : ENNReal.ofReal |ψ w - ψ w₀| ≤ parOsc V ψ := by
    unfold parOsc
    exact le_iSup₂_of_le w hw (le_iSup₂_of_le w₀ hw₀ le_rfl)
  exact (ENNReal.ofReal_le_iff_le_toReal hP).1 h

/-! ## The decay of the essential bounds -/

/-- **One step of the oscillation decay, for essential bounds** (plan steps 3-4): from
`m ≤ u ≤ M` a.e. on `Q_ρ(z) ∩ Ω` and `a ≤ ψ ≤ b` on `Q_ρ(z) ∩ Ω`, there are essential bounds
`m' ≤ u ≤ M'` on `Q_{ρ/8}(z) ∩ Ω` with `M' - m' ≤ (1 - 1/(2C)) (M - m) + (b - a)/C`.
* Interior point, `Q_{ρ/4}(z) ⊆ Ω`: with `μ = (M + m)/2`, one of `{u ≤ μ}`, `{u ≥ μ}` fills half
  of `Q⁻_{ρ/4}`; the weak Harnack inequality for `M - max(u, μ)` or for `min(u, μ) - m` on
  `Q_{ρ/4}(z)` lowers `M` or raises `m` by `(M - m)/(2C)` on `Q_{ρ/8}(z)`.
* Boundary point: the exterior fraction `η` of `Q⁻_ρ` gives, with the levels `b` and `a`,
  `u ≤ M - (M - b)/C` and `u ≥ m + (a - m)/C` on `Q_{ρ/2}(z) ∩ Ω`. -/
theorem exists_bounds_decay {Ω : Set (Vec d × ℝ)} {u ψ : Vec d × ℝ → ℝ} {T ρ₀ η C : ℝ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hC : 1 ≤ C) (hG : ExteriorDensity Ω T ρ₀ η)
    (hW : TruncationWeakHarnack Ω u ψ T ρ₀ η C)
    (hW' : TruncationWeakHarnack Ω (-u) (-ψ) T ρ₀ η C)
    {z : Vec d × ℝ} (hz : z.2 ≤ T) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) ρ₀)
    {m M a b : ℝ} (hmM : m ≤ M) (hab : a ≤ b)
    (hu : ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 ρ ∩ Ω)), m ≤ u w ∧ u w ≤ M)
    (hψ : ∀ w ∈ backwardCylinder z.1 z.2 ρ ∩ Ω, a ≤ ψ w ∧ ψ w ≤ b) :
    ∃ m' M' : ℝ,
      (∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 8) ∩ Ω)), m' ≤ u w ∧ u w ≤ M') ∧
      M' - m' ≤ (1 - 1 / (2 * C)) * (M - m) + (b - a) / C := by
  have hC0 : 0 < C := by linarith
  have hρ0 : 0 < ρ := hρ.1
  have hba : 0 ≤ (b - a) / C := div_nonneg (by linarith) hC0.le
  have hu8 := ae_restrict_of_ae_restrict_of_subset
    (cyl_inter_mono (Ω := Ω) (z := z) (by positivity : (0 : ℝ) ≤ ρ / 8)
      (by linarith : ρ / 8 ≤ ρ)) hu
  by_cases hint : backwardCylinder z.1 z.2 (ρ / 4) ⊆ Ω
  · -- interior point
    have hρ' : ρ / 4 ∈ Ioc (0 : ℝ) ρ₀ := ⟨by positivity, by linarith [hρ.2]⟩
    have hu' := ae_restrict_of_ae_restrict_of_subset
      (cyl_inter_mono (Ω := Ω) (z := z) (by positivity : (0 : ℝ) ≤ ρ / 4)
        (by linarith : ρ / 4 ≤ ρ)) hu
    have hsub8 : backwardCylinder z.1 z.2 (ρ / 8) ∩ Ω ⊆
        backwardCylinder z.1 z.2 (ρ / 4 / 2) ∩ Ω :=
      cyl_inter_mono (by positivity) (by linarith)
    set μ₀ := (M + m) / 2 with hμ₀
    set A := {w | w ∈ lowerWindow z (ρ / 4) ∧ (w ∈ Ω → u w ≤ μ₀)} with hA
    set B := {w | w ∈ lowerWindow z (ρ / 4) ∧ (w ∈ Ω → (-u) w ≤ -μ₀)} with hB
    have hsplit : ENNReal.ofReal η * volume (lowerWindow z (ρ / 4)) ≤ volume A ∨
        ENNReal.ofReal η * volume (lowerWindow z (ρ / 4)) ≤ volume B := by
      by_contra hne
      simp only [not_or, not_le] at hne
      obtain ⟨h1, h2⟩ := hne
      have hcover : lowerWindow z (ρ / 4) ⊆ A ∪ B := fun w hw => by
        rcases le_total (u w) μ₀ with h | h
        · exact Or.inl ⟨hw, fun _ => h⟩
        · exact Or.inr ⟨hw, fun _ => show -u w ≤ -μ₀ by linarith⟩
      have h3 : volume (lowerWindow z (ρ / 4)) ≤ volume A + volume B :=
        (measure_mono (μ := volume) hcover).trans (measure_union_le (μ := volume) A B)
      have h4 : ENNReal.ofReal η * volume (lowerWindow z (ρ / 4)) +
          ENNReal.ofReal η * volume (lowerWindow z (ρ / 4)) ≤ volume (lowerWindow z (ρ / 4)) := by
        rw [← add_mul, ← ENNReal.ofReal_add hη0.le hη0.le]
        calc ENNReal.ofReal (η + η) * volume (lowerWindow z (ρ / 4))
            ≤ 1 * volume (lowerWindow z (ρ / 4)) :=
              mul_le_mul' (ENNReal.ofReal_le_one.2 (by linarith)) le_rfl
          _ = volume (lowerWindow z (ρ / 4)) := one_mul _
      exact lt_irrefl _ ((h3.trans_lt (ENNReal.add_lt_add h1 h2)).trans_le h4)
    have hwidth : M - (M - m) / (2 * C) - m ≤ (1 - 1 / (2 * C)) * (M - m) + (b - a) / C := by
      have e : (1 - 1 / (2 * C)) * (M - m) = M - (M - m) / (2 * C) - m := by ring
      linarith
    have he : (M - μ₀) / C = (M - m) / (2 * C) := by
      rw [hμ₀, show M - (M + m) / 2 = (M - m) / 2 by ring, div_div]
    rcases hsplit with hAη | hBη
    · have h := hW z hz (ρ / 4) hρ' μ₀ M (Or.inl hint) (by linarith)
        (hu'.mono fun w hw => hw.2) hAη
      refine ⟨m, M - (M - m) / (2 * C), ?_, hwidth⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub8 h, hu8] with w hw1 hw2
      exact ⟨hw2.1, by linarith⟩
    · have h := hW' z hz (ρ / 4) hρ' (-μ₀) (-m) (Or.inl hint) (by linarith)
        (hu'.mono fun w hw => show -u w ≤ -m by linarith [hw.1]) hBη
      refine ⟨m + (M - m) / (2 * C), M, ?_, by linarith⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub8 h, hu8] with w hw1 hw2
      have hw1' : -u w ≤ -m - (-m - -μ₀) / C := hw1
      have e : (-m - -μ₀) / C = (M - μ₀) / C := by rw [hμ₀]; ring
      exact ⟨by linarith, hw2.2⟩
  · -- boundary point
    have hext := hG z hz ρ hρ hint
    have hmeas : ∀ (k : ℝ) (v : Vec d × ℝ → ℝ), ENNReal.ofReal η * volume (lowerWindow z ρ) ≤
        volume {w | w ∈ lowerWindow z ρ ∧ (w ∈ Ω → v w ≤ k)} := fun k v =>
      hext.trans (measure_mono fun w hw => ⟨hw.1, fun h => absurd h hw.2⟩)
    have hsub2 : backwardCylinder z.1 z.2 (ρ / 8) ∩ Ω ⊆ backwardCylinder z.1 z.2 (ρ / 2) ∩ Ω :=
      cyl_inter_mono (by positivity) (by linarith)
    have hup : ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 8) ∩ Ω)),
        u w ≤ M - (M - b) / C := by
      by_cases hbM : b ≤ M
      · exact ae_restrict_of_ae_restrict_of_subset hsub2
          (hW z hz ρ hρ b M (Or.inr fun w hw => (hψ w hw).2) hbM (hu.mono fun w hw => hw.2)
            (hmeas b u))
      · filter_upwards [hu8] with w hw
        have h1 : 0 ≤ (b - M) / C := div_nonneg (by linarith) hC0.le
        have h2 : (M - b) / C = -((b - M) / C) := by ring
        linarith [hw.2]
    have hlo : ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 8) ∩ Ω)),
        m + (a - m) / C ≤ u w := by
      by_cases ham : m ≤ a
      · have h := hW' z hz ρ hρ (-a) (-m)
          (Or.inr fun w hw => show -ψ w ≤ -a by linarith [(hψ w hw).1]) (by linarith)
          (hu.mono fun w hw => show -u w ≤ -m by linarith [hw.1]) (hmeas (-a) (-u))
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub2 h] with w hw
        have hw' : -u w ≤ -m - (-m - -a) / C := hw
        have e : (-m - -a) / C = (a - m) / C := by ring
        linarith
      · filter_upwards [hu8] with w hw
        have h1 : 0 ≤ (m - a) / C := div_nonneg (by linarith) hC0.le
        have h2 : (a - m) / C = -((m - a) / C) := by ring
        linarith [hw.1]
    refine ⟨m + (a - m) / C, M - (M - b) / C, ?_, ?_⟩
    · filter_upwards [hup, hlo] with w h1 h2
      exact ⟨h2, h1⟩
    · have e : M - (M - b) / C - (m + (a - m) / C) = (M - m) - (M - m) / C + (b - a) / C := by
        ring
      have e2 : (1 - 1 / (2 * C)) * (M - m) = (M - m) - (M - m) / C / 2 := by ring
      have h4 : 0 ≤ (M - m) / C := div_nonneg (by linarith) hC0.le
      linarith

/-! ## The oscillation decay -/

/-- **Oscillation decay at interior and boundary points** (Proposition E.3, card E3-5; library
FILL for the De Giorgi–Nash–Moser step of AKM.txt 30298-30300): under the weak Harnack
inequality for the truncations of `u` and of `-u` and the exterior density, for centers `z`
with `z_t ≤ T` and `ρ ≤ ρ₀`,
`essOsc (Q_{ρ/8}(z) ∩ Ω) u ≤ (1 - 1/(2C)) essOsc (Q_ρ(z) ∩ Ω) u + osc_{Q_ρ(z) ∩ Ω} ψ`. -/
theorem parEssOsc_decay_of_truncationWeakHarnack {Ω : Set (Vec d × ℝ)} {u ψ : Vec d × ℝ → ℝ}
    {T ρ₀ η C : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hC : 2 ≤ C)
    (hG : ExteriorDensity Ω T ρ₀ η) (hW : TruncationWeakHarnack Ω u ψ T ρ₀ η C)
    (hW' : TruncationWeakHarnack Ω (-u) (-ψ) T ρ₀ η C) :
    ∀ z : Vec d × ℝ, z.2 ≤ T → ∀ ρ ∈ Ioc (0 : ℝ) ρ₀,
      parEssOsc (backwardCylinder z.1 z.2 (ρ / 8) ∩ Ω) u ≤
        ENNReal.ofReal (1 - 1 / (2 * C)) * parEssOsc (backwardCylinder z.1 z.2 ρ ∩ Ω) u +
          parOsc (backwardCylinder z.1 z.2 ρ ∩ Ω) ψ := by
  intro z hz ρ hρ
  have hρ0 : 0 < ρ := hρ.1
  have hC0 : 0 < C := by linarith
  set V := backwardCylinder z.1 z.2 ρ ∩ Ω with hV
  set V' := backwardCylinder z.1 z.2 (ρ / 8) ∩ Ω with hV'
  have hc0 : 0 ≤ 1 / (2 * C) := by positivity
  have hθ : 0 < 1 - 1 / (2 * C) := by
    have : 1 / (2 * C) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  by_cases hO : parEssOsc V u = ⊤
  · rw [hO, ENNReal.mul_top (ENNReal.ofReal_pos.2 hθ).ne', top_add]
    exact le_top
  by_cases hP : parOsc V ψ = ⊤
  · rw [hP, add_top]
    exact le_top
  by_cases hV0 : volume V = 0
  · have hV'0 : volume.restrict V' = 0 :=
      Measure.restrict_eq_zero.2 (measure_mono_null (cyl_inter_mono (by positivity)
        (by linarith)) hV0)
    have h0 : parEssOsc V' u = ⊥ := by
      rw [parEssOsc, hV'0, Measure.prod_zero]
      exact essSup_measure_zero
    rw [h0]
    exact bot_le
  obtain ⟨w₀, hw₀⟩ : V.Nonempty := nonempty_of_measure_ne_zero hV0
  set P := (parOsc V ψ).toReal with hPdef
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hψ : ∀ w ∈ V, ψ w₀ - P ≤ ψ w ∧ ψ w ≤ ψ w₀ + P := fun w hw => by
    have h := abs_le.1 (abs_sub_le_of_parOsc_ne_top hP hw hw₀)
    constructor <;> linarith [h.1, h.2]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨m, M, hmM, hu, hMm⟩ :=
    exists_bounds_of_parEssOsc_ne_top hO (ε := (ε : ℝ)) (NNReal.coe_pos.2 hε)
  rw [ENNReal.ofReal_coe_nnreal] at hMm
  obtain ⟨m', M', hu', hw⟩ := exists_bounds_decay hη0 hη (by linarith) hG hW hW' hz hρ hmM
    (by linarith) hu hψ
  have hPC : (ψ w₀ + P - (ψ w₀ - P)) / C ≤ P := by
    rw [div_le_iff₀ hC0]
    nlinarith
  have hθ1 : ENNReal.ofReal (1 - 1 / (2 * C)) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  calc parEssOsc V' u ≤ ENNReal.ofReal (M' - m') := parEssOsc_le_ofReal hu'
    _ ≤ ENNReal.ofReal ((1 - 1 / (2 * C)) * (M - m) + P) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (1 - 1 / (2 * C)) * ENNReal.ofReal (M - m) + parOsc V ψ := by
        rw [ENNReal.ofReal_add (mul_nonneg hθ.le (by linarith)) hP0,
          ENNReal.ofReal_mul hθ.le, hPdef, ENNReal.ofReal_toReal hP]
    _ ≤ ENNReal.ofReal (1 - 1 / (2 * C)) * (parEssOsc V u + ε) + parOsc V ψ := by
        gcongr
    _ = ENNReal.ofReal (1 - 1 / (2 * C)) * parEssOsc V u + parOsc V ψ +
          ENNReal.ofReal (1 - 1 / (2 * C)) * ε := by ring
    _ ≤ ENNReal.ofReal (1 - 1 / (2 * C)) * parEssOsc V u + parOsc V ψ + ε := by
        gcongr
        calc ENNReal.ofReal (1 - 1 / (2 * C)) * (ε : ℝ≥0∞) ≤ 1 * ε := mul_le_mul' hθ1 le_rfl
          _ = ε := one_mul _

/-- **The Hölder bound from the weak Harnack inequality for the truncations** (cards E3-5 and
E3-6 together; library FILL for Proposition E.3, AKM.txt 30286-30300): with
`θ = 1/(2C)`, `γ = decayExponent θ` and `α = γ ∧ β`, if the inputs hold up to the time `T ≥ t₀`
and the radius `ρ₀ ≥ r/4`, then
`r^α [u]_{C^{0,α}_par(Q_r(x₀, t₀) ∩ Ω)}`
`≤ C' (‖u‖_{L^∞(Q_{3r/2} ∩ Ω)} + r^β [ψ]_{C^{0,β}_par(Q_{3r/2} ∩ Ω)})`,
with `C'` depending only on `C`. -/
theorem essParabolicHolderSeminorm_le_of_truncationWeakHarnack {η C : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / 2) (hC : 2 ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ β ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set (Vec d × ℝ), MeasurableSet Ω →
      ∀ (u ψ : Vec d × ℝ → ℝ) (x₀ : Vec d) (t₀ r T ρ₀ : ℝ), 0 < r → t₀ ≤ T → r / 4 ≤ ρ₀ →
      ExteriorDensity Ω T ρ₀ η → TruncationWeakHarnack Ω u ψ T ρ₀ η C →
      TruncationWeakHarnack Ω (-u) (-ψ) T ρ₀ η C →
      ENNReal.ofReal (r ^ min (decayExponent (1 / (2 * C))) β) *
          essParabolicHolderSeminorm (min (decayExponent (1 / (2 * C))) β)
            (backwardCylinder x₀ t₀ r ∩ Ω) u ≤
        ENNReal.ofReal C' * (essSupNorm (backwardCylinder x₀ t₀ (3 * r / 2) ∩ Ω) u +
          ENNReal.ofReal (r ^ β) *
            parabolicHolderSeminorm β (backwardCylinder x₀ t₀ (3 * r / 2) ∩ Ω) ψ) := by
  have hC0 : 0 < C := by linarith
  have hθ0 : 0 < 1 / (2 * C) := by positivity
  have hθ1 : 1 / (2 * C) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨C', hC', hb⟩ := essParabolicHolderSeminorm_le_of_decay (d := d) hθ0 hθ1
  refine ⟨C', hC', fun β hβ Ω hΩ u ψ x₀ t₀ r T ρ₀ hr hT hρ₀ hG hW hW' => ?_⟩
  exact hb β hβ Ω hΩ u ψ x₀ t₀ r hr fun z hz ρ hρ =>
    parEssOsc_decay_of_truncationWeakHarnack hη0 hη hC hG hW hW' z (hz.trans hT) ρ
      ⟨hρ.1, hρ.2.trans hρ₀⟩

end QSH
