import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicCutoff
import QuantitativeStochasticHomogenization.Ch11.Sec04.BoundaryCutoff
import QuantitativeStochasticHomogenization.Ch11.Sec04.BoundaryLayer

/-!
# Section 8.2: the cutoff `η` of (8.15)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.2, the cutoff `η` of (8.15) used in the two-scale expansion (8.14).

For a bounded `U`, an interval `(t₀, t₁)` and `r > 0`, the cutoff is the product
`η(x, t) = θ(t) ζ(x)` of

* the boundary cutoff `ζ` of `exists_boundaryCutoff` at the radius `3r/5`: `ζ = 1` where
  `dist(·, Uᶜ) > 9r/5` (so on `U_{2r}`) and `ζ = 0` where `dist(·, Uᶜ) < 6r/5` (so on `U \ U_r`),
  with `|∇ζ| ≤ C/r` and `|∇²ζ| ≤ C/r²`;
* the time transition `θ(t) = ψ((t - t₀ - r²)/(3r²))` (`cauchyDirichletTimeCutoff`), with `ψ` the
  smooth transition function: `θ = 0` for `t ≤ t₀ + r²`, `θ = 1` for `t ≥ t₀ + 4r²`, and
  `|θ'| ≤ M/(3r²)`.

So every `K ≥ K₀(d)` is a cutoff constant (`exists_cauchyDirichletCutoff`). The set where a
cutoff (8.15) differs from `1` in `U × (t₀, t₁)` lies in the boundary layer
`{dist(·, Uᶜ) ≤ 2r} × (t₀, t₁)` together with `U × (t₀, t₀ + 4r²]`
(`IsCauchyDirichletCutoff.setOf_ne_one_subset`); for a bounded Lipschitz domain its measure is at
most `C r` (`exists_volume_cauchyDirichletCutoff_ne_one_le`), the bound
`|{η ≠ 1}| ≤ |I \ I_{2r}| |U| + |I| |U \ U_{2r}| ≤ C r` of the Hölder steps of Lemmas 8.4 and 8.6.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

open PDE.Parabolic.WeakSlice

variable {d : ℕ}

/-- The time transition of the cutoff (8.15): `θ(t) = ψ((t - t₀ - r²)/(3r²))`, with `ψ` the
smooth transition function; `θ = 0` for `t ≤ t₀ + r²` and `θ = 1` for `t ≥ t₀ + 4r²`. -/
def cauchyDirichletTimeCutoff (t₀ r t : ℝ) : ℝ :=
  Real.smoothTransition ((t - t₀ - r ^ 2) / (3 * r ^ 2))

theorem cauchyDirichletTimeCutoff_contDiff (t₀ r : ℝ) :
    ContDiff ℝ 2 (cauchyDirichletTimeCutoff t₀ r) :=
  (Real.smoothTransition.contDiff (n := 2)).comp
    (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const _)

theorem cauchyDirichletTimeCutoff_nonneg (t₀ r t : ℝ) : 0 ≤ cauchyDirichletTimeCutoff t₀ r t :=
  Real.smoothTransition.nonneg _

theorem cauchyDirichletTimeCutoff_le_one (t₀ r t : ℝ) : cauchyDirichletTimeCutoff t₀ r t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem cauchyDirichletTimeCutoff_eq_zero {t₀ r t : ℝ} (hr : 0 < r) (ht : t ≤ t₀ + r ^ 2) :
    cauchyDirichletTimeCutoff t₀ r t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem cauchyDirichletTimeCutoff_eq_one {t₀ r t : ℝ} (hr : 0 < r) (ht : t₀ + 4 * r ^ 2 ≤ t) :
    cauchyDirichletTimeCutoff t₀ r t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)

theorem deriv_cauchyDirichletTimeCutoff (t₀ r t : ℝ) :
    deriv (cauchyDirichletTimeCutoff t₀ r) t =
      rampDeriv ((t - t₀ - r ^ 2) / (3 * r ^ 2)) / (3 * r ^ 2) := by
  have h1 : HasDerivAt (fun t : ℝ => (t - t₀ - r ^ 2) / (3 * r ^ 2)) (1 / (3 * r ^ 2)) t :=
    (((hasDerivAt_id t).sub_const _).sub_const _).div_const _
  have h2 := (rampDeriv_hasDerivAt ((t - t₀ - r ^ 2) / (3 * r ^ 2))).comp t h1
  exact (h2.congr_deriv (by ring)).deriv

theorem abs_deriv_cauchyDirichletTimeCutoff_le {M : ℝ} (hM : ∀ y, |rampDeriv y| ≤ M)
    {r : ℝ} (hr : 0 < r) (t₀ t : ℝ) :
    |deriv (cauchyDirichletTimeCutoff t₀ r) t| ≤ M / (3 * r ^ 2) := by
  rw [deriv_cauchyDirichletTimeCutoff, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 3 * r ^ 2)]
  exact div_le_div_of_nonneg_right (hM _) (by positivity)

/-- **Existence of the cutoff (8.15)**: there is `K₀(d)` such that for every bounded `U`, every
interval `(t₀, t₁)`, every `r > 0` and every `K ≥ K₀` there is a cutoff `η` with
`IsCauchyDirichletCutoff U t₀ t₁ r K η`, namely `η(x, t) = θ(t) ζ(x)` with the boundary cutoff `ζ`
of `exists_boundaryCutoff` at the radius `3r/5` and the time transition
`θ = cauchyDirichletTimeCutoff t₀ r`. -/
theorem exists_cauchyDirichletCutoff (d : ℕ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ U : Set (Vec d), Bornology.IsBounded U →
      ∀ t₀ t₁ r K : ℝ, 0 < r → K₀ ≤ K → ∃ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η := by
  obtain ⟨C, hC, hcut⟩ := exists_boundaryCutoff d
  obtain ⟨M, hM0, hM⟩ := exists_rampDeriv_bound
  refine ⟨M + 3 * C + 1, by positivity, fun U hUb t₀ t₁ r K hr hK => ?_⟩
  have hs : 0 < 3 * r / 5 := by positivity
  obtain ⟨ζ, hζ, -, hζ01, hζ1, hζsupp, hζd1, hζd2⟩ := hcut U hUb (3 * r / 5) hs
  set θ := cauchyDirichletTimeCutoff t₀ r with hθdef
  have hθ : ContDiff ℝ 2 θ := cauchyDirichletTimeCutoff_contDiff t₀ r
  have hζ2 : ContDiff ℝ 2 ζ := hζ.of_le (by simp)
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by norm_num)
  have hζ1' : ContDiff ℝ 1 ζ := hζ2.of_le (by norm_num)
  have hθ01 : ∀ t, |θ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (cauchyDirichletTimeCutoff_nonneg t₀ r t)]
    exact cauchyDirichletTimeCutoff_le_one t₀ r t
  -- the constants
  have hKC1 : C / (3 * r / 5) ≤ K / r := by
    rw [div_le_div_iff₀ hs hr]
    nlinarith
  have hKC2 : C / (3 * r / 5) ^ 2 ≤ K / r ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    have e : (3 * r / 5) ^ 2 = 9 / 25 * r ^ 2 := by ring
    rw [e]
    nlinarith
  have hKM : M / (3 * r ^ 2) ≤ K / r ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hr2 : 0 < r ^ 2 := by positivity
    nlinarith
  refine ⟨fun w => θ w.2 * ζ w.1, (hθ.comp contDiff_snd).mul (hζ2.comp contDiff_fst),
    fun z => ⟨mul_nonneg (cauchyDirichletTimeCutoff_nonneg t₀ r z.2) (hζ01 z.1).1,
      (mul_le_of_le_one_left (hζ01 z.1).1 (cauchyDirichletTimeCutoff_le_one t₀ r z.2)).trans
        (hζ01 z.1).2⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- `η = 1` on `U_{2r} × (t₀ + (2r)², t₁)`
    rintro ⟨x, t⟩ ⟨⟨-, hx⟩, ht⟩
    show θ t * ζ x = 1
    have e : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
    rw [hθdef, cauchyDirichletTimeCutoff_eq_one hr (by rw [e] at ht; exact ht.1.le), one_mul]
    exact hζ1 x (by linarith)
  · -- `η = 0` on `U × (t₀, t₁)` outside `U_r × (t₀ + r², t₁)`
    rintro ⟨x, t⟩ ⟨hxU, ht⟩ hn
    show θ t * ζ x = 0
    by_cases hxr : x ∈ innerParallelSet U r
    · have htr : t ≤ t₀ + r ^ 2 := by
        by_contra h
        exact hn ⟨hxr, not_le.mp h, ht.2⟩
      rw [hθdef, cauchyDirichletTimeCutoff_eq_zero hr htr, zero_mul]
    · have hxd : Metric.infDist x Uᶜ ≤ r := by
        by_contra h
        exact hxr ⟨hxU, not_le.mp h⟩
      have hxs : x ∉ tsupport ζ := fun hx => by
        have := hζsupp x hx
        linarith
      rw [image_eq_zero_of_notMem_tsupport hxs, mul_zero]
  · -- `|∂ₜη| ≤ K / r²`
    intro z
    rw [parTimeDeriv_prod hθ1 hζ1' z, abs_mul]
    have h1 : |ζ z.1| ≤ 1 := by rw [abs_of_nonneg (hζ01 z.1).1]; exact (hζ01 z.1).2
    calc |deriv θ z.2| * |ζ z.1| ≤ |deriv θ z.2| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ K / r ^ 2 := by
          rw [mul_one]
          exact (abs_deriv_cauchyDirichletTimeCutoff_le hM hr t₀ z.2).trans hKM
  · -- `|∇η| ≤ K / r`
    intro z i
    rw [parSpaceGrad_prod hθ1 hζ1' z, Pi.smul_apply, smul_eq_mul, abs_mul]
    have h1 : |PDE.spaceGradC1 ζ z.1 i| ≤ C / (3 * r / 5) := hζd1 i z.1
    calc |θ z.2| * |PDE.spaceGradC1 ζ z.1 i| ≤ 1 * (C / (3 * r / 5)) :=
          mul_le_mul (hθ01 _) h1 (abs_nonneg _) zero_le_one
      _ ≤ K / r := by rw [one_mul]; exact hKC1
  · -- `|∇²η| ≤ K / r²`
    intro z i j
    set g : Vec d → ℝ := fun x => fderiv ℝ ζ x (PDE.basisVec i) with hgdef
    have hg : ContDiff ℝ 1 g :=
      (hζ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hfun : (fun w : Vec d × ℝ => PDE.parSpaceGrad (fun w : Vec d × ℝ => θ w.2 * ζ w.1) w i) =
        fun w => θ w.2 * g w.1 := funext fun w => by
      rw [parSpaceGrad_prod hθ1 hζ1' w]
      rfl
    rw [hfun, parSpaceGrad_prod hθ1 hg z, Pi.smul_apply, smul_eq_mul, abs_mul]
    have h1 : |PDE.spaceGradC1 g z.1 j| ≤ C / (3 * r / 5) ^ 2 := hζd2 i j z.1
    calc |θ z.2| * |PDE.spaceGradC1 g z.1 j| ≤ 1 * (C / (3 * r / 5) ^ 2) :=
          mul_le_mul (hθ01 _) h1 (abs_nonneg _) zero_le_one
      _ ≤ K / r ^ 2 := by rw [one_mul]; exact hKC2

/-- Where a cutoff (8.15) differs from `1` in `U × (t₀, t₁)`: in the boundary layer
`{dist(·, Uᶜ) ≤ 2r} × (t₀, t₁)` or in the initial layer `U × (t₀, t₀ + (2r)²]`. -/
theorem IsCauchyDirichletCutoff.setOf_ne_one_subset {U : Set (Vec d)} {t₀ t₁ r K : ℝ}
    {η : Vec d × ℝ → ℝ} (h : IsCauchyDirichletCutoff U t₀ t₁ r K η) :
    {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} ⊆
      {x ∈ U | Metric.infDist x Uᶜ ≤ 2 * r} ×ˢ Ioo t₀ t₁ ∪ U ×ˢ Ioc t₀ (t₀ + (2 * r) ^ 2) := by
  rintro ⟨x, t⟩ ⟨⟨hxU, ht⟩, hne⟩
  by_cases hx : Metric.infDist x Uᶜ ≤ 2 * r
  · exact Or.inl ⟨⟨hxU, hx⟩, ht⟩
  · refine Or.inr ⟨hxU, ht.1, ?_⟩
    by_contra htt
    exact hne (h.2.2.1 (x, t) ⟨⟨hxU, not_le.mp hx⟩, not_le.mp htt, ht.2⟩)

private theorem measure_prod_ne_top_cutoff {A : Set (Vec d)} {B : Set ℝ} (hA : volume A ≠ ⊤)
    (hB : volume B ≠ ⊤) : volume (A ×ˢ B) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top hA hB

private theorem measureReal_prod_cutoff (A : Set (Vec d)) (B : Set ℝ) :
    volume.real (A ×ˢ B) = volume.real A * volume.real B := by
  simp only [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]

/-- **The measure of `{η ≠ 1}`** (the Hölder steps of Lemmas 8.4 and 8.6, with the set `η ≠ 1`):
for a bounded Lipschitz domain `U` and `t₀ ≤ t₁` there is `C` such that every cutoff (8.15) with
`0 < r ≤ 1` differs from `1` on a subset of `U × (t₀, t₁)` of measure at most `C r`.

Difference of form (lc-chk3, 8 Dec, ra04 F9): `|{η ≠ 1}|^{δ/(4+2δ)} ≤ Cr^{δ/(4+2δ)}` inside Lemmas 8.4 and 8.6
with `C(δ, d, Λ)`, `r ∈ [ε, 1)`; `|{η ≠ 1}| ≤ |I||U \ U_{2r}| + 4r²|U|` depends on `U` and `I`, so here
`|{η ≠ 1}| ≤ C(U, I) r` for `r ≤ 1`. -/
theorem exists_volume_cauchyDirichletCutoff_ne_one_le [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r K : ℝ) (η : Vec d × ℝ → ℝ), 0 < r → r ≤ 1 →
      IsCauchyDirichletCutoff U t₀ t₁ r K η →
        volume.real {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} ≤ C * r := by
  obtain ⟨CL, hCL, hlayer⟩ := exists_volume_boundaryLayer_le hU hUb
  have hUf : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : 0 ≤ volume.real U := measureReal_nonneg
  refine ⟨2 * CL * (t₁ - t₀) + 4 * volume.real U + 1, by nlinarith, fun r K η hr hr1 hη => ?_⟩
  set A : Set (Vec d) := {x ∈ U | Metric.infDist x Uᶜ ≤ 2 * r} with hA
  have hAf : volume A ≠ ⊤ := (measure_mono fun x hx => hx.1).trans_lt hUb.measure_lt_top |>.ne
  have h1f : volume (A ×ˢ Ioo t₀ t₁) ≠ ⊤ := measure_prod_ne_top_cutoff hAf measure_Ioo_lt_top.ne
  have h2f : volume (U ×ˢ Ioc t₀ (t₀ + (2 * r) ^ 2)) ≠ ⊤ :=
    measure_prod_ne_top_cutoff hUf measure_Ioc_lt_top.ne
  have hunion : volume (A ×ˢ Ioo t₀ t₁ ∪ U ×ˢ Ioc t₀ (t₀ + (2 * r) ^ 2)) ≠ ⊤ :=
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h1f.lt_top, h2f.lt_top⟩) |>.ne
  have hA2 : volume.real A ≤ CL * (2 * r) := hlayer (2 * r) (by positivity)
  have htr : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht
  have hr2 : r ^ 2 ≤ r := by nlinarith
  calc volume.real {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1}
      ≤ volume.real (A ×ˢ Ioo t₀ t₁ ∪ U ×ˢ Ioc t₀ (t₀ + (2 * r) ^ 2)) :=
        measureReal_mono hη.setOf_ne_one_subset hunion
    _ ≤ volume.real (A ×ˢ Ioo t₀ t₁) + volume.real (U ×ˢ Ioc t₀ (t₀ + (2 * r) ^ 2)) :=
        measureReal_union_le _ _
    _ = volume.real A * (t₁ - t₀) + volume.real U * (2 * r) ^ 2 := by
        rw [measureReal_prod_cutoff, measureReal_prod_cutoff, Real.volume_real_Ioo_of_le ht,
          Real.volume_real_Ioc_of_le (by nlinarith)]
        ring
    _ ≤ CL * (2 * r) * (t₁ - t₀) + volume.real U * (4 * r) := by
        have e : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
        rw [e]
        gcongr
    _ ≤ (2 * CL * (t₁ - t₀) + 4 * volume.real U + 1) * r := by nlinarith

end QSH
