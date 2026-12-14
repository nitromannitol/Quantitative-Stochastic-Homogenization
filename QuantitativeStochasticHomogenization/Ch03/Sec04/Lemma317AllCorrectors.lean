import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317

/-!
# Lemma 3.17, (3.85)-(3.86), for every corrector

Armstrong–Kuusi–Mourrat, Lemma 3.17 (AKM 6974-7056): for `r ≥ X_s` and `e ∈ ∂B₁`, the
oscillation term of (3.85) is at most `C r^{1-β(d-s)}`, and (3.86) `‖∇φ_e‖_{L̲²(B_r)} ≤ C`.

`lemma_3_17` states these for the correctors `S.linearize.corrector e` of one homogenization
data `S`. `exists_corrector_bounds` states them for every corrector `φ : Corrector P e`.
The passage is the uniqueness of Lemma 3.16 (AKM 6939-6948): the corrector is determined, up to
an additive constant, by membership of `ℓ_e + φ_e` in `A₁` and sublinearity. The oscillation and
`∇φ` do not see the constant.

* `Corrector.ae_eq_add_const_printed`: two correctors of the same slope differ almost surely by
  a constant, with almost everywhere equal gradients, by (i)₀ of Theorem 3.8
  (`IsSlopeCorrected.ae_eq_add_const`).
* `ballOscillation_eq_of_ae_eq_add_const`: the oscillation does not see an additive constant.
* `exists_corrector_bounds`: the statement of `exists_corrector_bounds_highContrast`
  (Ch06/Sec01/HighContrastEnergyBounds.lean), verbatim, from `lemma_3_17` with one `S` fixed by
  `homogenizationDataExists` before the scale.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Lemma 3.16, uniqueness** (AKM 6939-6948): two first-order correctors of the same slope
differ, almost surely, by an additive constant, and their gradients agree almost everywhere.
Printed route: `ℓ_e + φ` and `ℓ_e + ψ` are elements of `A₁` (`exists_harmonicA1_of_corrector`)
sublinear from `e`, hence differ by a constant by (i)₀ of Theorem 3.8
(`IsSlopeCorrected.ae_eq_add_const`); then the uniqueness of weak gradients. -/
theorem Corrector.ae_eq_add_const_printed (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) {e : Vec d}
    (φ ψ : Corrector P e) :
    ∀ᵐ a ∂P, (∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)),
      φ.potential a x = ψ.potential a x + c) ∧ φ.grad a =ᵐ[volume] ψ.grad a := by
  have hs : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨C, -, h0⟩ := theorem_3_8_zero hd hΛ one_pos hs
  obtain ⟨X, -, -, hX⟩ := h0 P hP
  have hsc : ∀ χ : Corrector P e, ∀ᵐ a ∂P, ∃ w : HarmonicA1 a,
      w.potential = (fun x => dot e x + χ.potential a x) ∧
      IsSlopeCorrected a e w.potential := by
    intro χ
    filter_upwards [χ.weak_gradient, χ.locally_square_integrable, χ.harmonic, χ.sublinear]
      with a h1 h2 h3 h4
    obtain ⟨w, hwp, -⟩ := exists_harmonicA1_of_corrector a e h1 h2 h3 h4
    refine ⟨w, hwp, w.potential_mem_solutionGrowthSpace, ?_⟩
    have he : (fun x => w.potential x - dot e x) = χ.potential a := by
      funext x
      rw [hwp]
      ring
    rw [he]
    exact sublinear_uncentered_of_centered _ (fun R hR => (h2 R hR).1) h4
  filter_upwards [hX, hsc φ, hsc ψ, φ.weak_gradient, ψ.weak_gradient]
    with a ha hφ hψ hφg hψg
  obtain ⟨wφ, hwφ, hφs⟩ := hφ
  obtain ⟨wψ, hwψ, hψs⟩ := hψ
  obtain ⟨c, hc⟩ := hφs.ae_eq_add_const ha.1 hψs
  have hpot : ∀ᵐ x ∂(volume : Measure (Vec d)), φ.potential a x = ψ.potential a x + c := by
    filter_upwards [hc] with x hx
    rw [hwφ, hwψ] at hx
    linarith
  refine ⟨⟨c, hpot⟩, ?_⟩
  have h1 : HasWeakGradient Set.univ (φ.potential a) (ψ.grad a) := by
    refine hasWeakGradient_congr_ae isOpen_univ (hψg.sub_const (-c)) ?_ (ae_eq_refl _)
    rw [Measure.restrict_univ]
    filter_upwards [hpot] with x hx
    show ψ.potential a x - -c = φ.potential a x
    rw [hx]
    ring
  filter_upwards [HasWeakGradient.ae_eq isOpen_univ hφg h1] with x hx
  exact hx (Set.mem_univ x)

/-- The oscillation `⨍_{B_r} |f - (f)_{B_r}|²` does not see an additive constant. -/
theorem ballOscillation_eq_of_ae_eq_add_const {f g : Vec d → ℝ} {c r : ℝ} (hr : 0 < r)
    (hfg : ∀ᵐ x ∂(volume : Measure (Vec d)), f x = g x + c)
    (hg : Integrable g (volume.restrict (ball 0 r))) :
    ballOscillation f r = ballOscillation g r := by
  have hfg' : f =ᵐ[volume.restrict (ball 0 r)] fun x => g x + c := ae_restrict_of_ae hfg
  have hV : volume.real (ball (0 : Vec d) r) ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨volume_ball_ne_zero' 0 hr, volume_ball_ne_top' 0 r⟩
  have hmean : (⨍ y in ball 0 r, f y ∂volume) = (⨍ y in ball 0 r, g y ∂volume) + c := by
    rw [average_congr hfg', setAverage_eq, setAverage_eq, integral_add hg (integrable_const c),
      setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hV, one_mul]
  unfold ballOscillation
  rw [hmean]
  refine average_congr ?_
  filter_upwards [hfg'] with x hx
  rw [hx]
  ring

/-- **`exists_corrector_bounds` from the printed Lemma 3.17** (AKM 6974-6991, proof 6993-7056),
with the statement of `exists_corrector_bounds_highContrast` (HighContrastEnergyBounds.lean)
verbatim. One `S` is fixed by `homogenizationDataExists` before the scale, so `X` does not
depend on `S`; `Measurable X` is the first field of `OsBound`. The oscillation term of (3.85)
is the first of the four summands of `lemma_3_17`; (3.86) is `lemma_3_17`'s. They pass from
`S.linearize.corrector e` to `φ` by `Corrector.ae_eq_add_const_printed`. -/
theorem exists_corrector_bounds (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < d → ∃ Cs : ℝ, 0 < Cs ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ X : CoefficientField d K → ℝ, Measurable X ∧ OsBound P X s Cs ∧ (∀ a, 1 ≤ X a) ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ φ : Corrector P e,
            ∀ᵐ a ∂P, ∀ r : ℝ, X a ≤ r →
              Real.sqrt (⨍ x in ball 0 r,
                |φ.potential a x - (⨍ y in ball 0 r, φ.potential a y)| ^ 2) ≤
                  C * r ^ (1 - β * ((d : ℝ) - s)) ∧
              Real.sqrt (⨍ x in ball 0 r, euclideanSq (φ.grad a x)) ≤ C := by
  obtain ⟨β, C, _, _, _, hβ, hC, -, -, -, h317⟩ := lemma_3_17 d hd K hK
  refine ⟨β, C, hβ, hC, fun s hs hsd => ?_⟩
  obtain ⟨_, _, _, Cs, -, -, -, -, hCs, h317⟩ := h317 s hs hsd
  refine ⟨Cs, hCs, fun P hP => ?_⟩
  obtain ⟨S⟩ := homogenizationDataExists d hd K hK P hP
  obtain ⟨X, _, hXos, hX1, -, hev⟩ := h317 P hP S
  refine ⟨X, hXos.1, hXos, hX1, fun e he φ => ?_⟩
  set ψ := S.linearize.corrector e with hψ
  filter_upwards [hev, Corrector.ae_eq_add_const_printed hd hK hP φ ψ,
    ψ.locally_square_integrable] with a ha hu hloc
  obtain ⟨⟨c, hc⟩, hg⟩ := hu
  intro r hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((hX1 a).trans hr)
  obtain ⟨h385, h386⟩ := ha.2.2.1 r hr e he
  refine ⟨?_, ?_⟩
  · -- (3.85): the first of the four summands
    have h1 : ENNReal.ofReal (Real.sqrt (ballOscillation (ψ.potential a) r)) ≤
        ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) :=
      (le_self_add.trans le_self_add).trans le_self_add |>.trans h385
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity),
      ← ballOscillation_eq_of_ae_eq_add_const hr0 hc ((hloc r hr0).1.integrable one_le_two)]
      at h1
    simp only [sq_abs]
    exact h1
  · -- (3.86)
    have hav : (⨍ x in ball 0 r, euclideanSq (φ.grad a x)) =
        ⨍ x in ball 0 r, euclideanSq (ψ.grad a x) := by
      refine average_congr (ae_restrict_of_ae ?_)
      filter_upwards [hg] with x hx
      rw [hx]
    rw [hav]
    exact h386

end QSH
