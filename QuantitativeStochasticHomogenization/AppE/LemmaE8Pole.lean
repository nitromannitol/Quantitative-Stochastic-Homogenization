import QuantitativeStochasticHomogenization.AppE.LemmaE8Assembly
import QuantitativeStochasticHomogenization.AppE.LemmaE8Zero
import QuantitativeStochasticHomogenization.AppE.GreenTranslation
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyTranslation
import QuantitativeStochasticHomogenization.AppE.CauchyDirichletBall

/-!
# Appendix E: Lemma E.8

Armstrong–Kuusi–Mourrat, Lemma E.8 (AKM.txt 30603-30660) and its proof (AKM.txt 30661-30752).
The printed proof is written at a general pole `y` ("Extend u_δ to be zero on
(0, ∞) × (Rd \ B1/δ(y))", AKM.txt 30665); `E8.exists_limit_with_column` carries it out at the pole
`0`, with constants chosen before the coefficient field. Here the pole `y`: the limit for the
translated field `T_y a = a(y + ·)` (0.9) at the pole `0`, shifted by `y`, `u(t, x) = v(t, x - y)`.
Every clause of the statement is invariant under this shift (the equation by
`isHalfSpaceParabolicSolution_translate`, the initial trace by `hasInitialDirac_translate`, the
weak gradients, the `H¹_par` memberships by `parH1SpaceShift`, the Hölder norm, the mass, the
bounds (E.30)-(E.31) and (E.33) by the translation invariance of the Lebesgue measure).

* `lemma_E_8_pos`: `lemmaE8_statement d Λ` for `d ⩾ 1` from the Cauchy–Dirichlet problem on balls
  and the ball case of Proposition E.3 (with one exponent and one constant).
* `lemma_E_8_of`: `lemmaE8_statement d Λ` for every `d`, from
  `cauchyDirichletBall_existence_statement d Λ` and `propositionE3_balls_statement d Λ`
  (`d = 0`: `lemma_E_8_zero`; for `d ⩾ 1` and `Λ < 1` there is no coefficient field,
  `one_le_of_coefficientField`).
* `lemma_E_8_of_E3`: the same with the Cauchy–Dirichlet input discharged
  (`CauchyDirichlet.cauchyDirichletBall_existence`); the one input left is the ball case of Proposition E.3.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

theorem translate_neg_translate' {Λ : ℝ} (y : Vec d) (a : CoefficientField d Λ) :
    translate (-y) (translate y a) = a := by
  rcases a with ⟨f, h1, h2, h3⟩
  simp only [translate, add_neg_cancel_left]

/-- The preimage of a ball under `x ↦ z + x`. -/
theorem preimage_add_ball (z c : Vec d) (r : ℝ) :
    (fun x => z + x) ⁻¹' ball c r = ball (c - z) r := by
  ext x
  show euclideanNorm (z + x - c) < r ↔ euclideanNorm (x - (c - z)) < r
  rw [show z + x - c = x - (c - z) by abel]

/-- The preimage of a closed ball (as a sublevel set) under `x ↦ z + x`. -/
theorem preimage_add_closedBall (z c : Vec d) (ε : ℝ) :
    (fun x => z + x) ⁻¹' {x : Vec d | euclideanNorm (x - c) ≤ ε} =
      {x : Vec d | euclideanNorm (x - (c - z)) ≤ ε} := by
  ext x
  show euclideanNorm (z + x - c) ≤ ε ↔ euclideanNorm (x - (c - z)) ≤ ε
  rw [show z + x - c = x - (c - z) by abel]

/-- The normalized `L̲²` norm on a ball is invariant under the translation of the ball and of the
function. -/
theorem normalizedLqNorm_translate (z x : Vec d) (r q : ℝ) (F : Vec d → ℝ≥0∞) :
    normalizedLqNorm (ball x r) q (fun w => F (z + w)) = normalizedLqNorm (ball (z + x) r) q F := by
  have hpre : (fun w => z + w) ⁻¹' ball (z + x) r = ball x r := by
    rw [preimage_add_ball, add_sub_cancel_left]
  have hmp := measurePreserving_add_left (volume : Measure (Vec d)) z
  have hvol : volume (ball x r) = volume (ball (z + x) r) := by
    rw [← hpre]
    exact hmp.measure_preimage (measurableSet_ball _ _).nullMeasurableSet
  have hint : ∫⁻ w in ball x r, F (z + w) ^ q = ∫⁻ w in ball (z + x) r, F w ^ q := by
    rw [← hpre]
    exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addLeft z).measurableEmbedding
      (fun w => F w ^ q) _
  unfold normalizedLqNorm
  rw [hvol, hint]

/-- The parabolic Hölder norm does not increase under a spatial translation mapping `V` into `W`. -/
theorem parabolicHolderNorm_translate_le (z : Vec d) (β : ℝ) {V W : Set (Vec d × ℝ)}
    (hVW : ∀ p ∈ V, ((z + p.1, p.2) : Vec d × ℝ) ∈ W) (v : Vec d × ℝ → ℝ) :
    parabolicHolderNorm β V (fun p => v (z + p.1, p.2)) ≤ parabolicHolderNorm β W v := by
  unfold parabolicHolderNorm parabolicHolderSeminorm
  refine add_le_add (iSup₂_le fun p hp => ?_) (iSup₂_le fun p hp => iSup₂_le fun q hq => ?_)
  · exact le_iSup₂_of_le ((z + p.1, p.2) : Vec d × ℝ) (hVW p hp) le_rfl
  · refine le_iSup₂_of_le ((z + p.1, p.2) : Vec d × ℝ) (hVW p hp)
      (le_iSup₂_of_le ((z + q.1, q.2) : Vec d × ℝ) (hVW q hq) (le_of_eq ?_))
    have hd : parabolicDist ((z + p.1, p.2) : Vec d × ℝ) (z + q.1, q.2) = parabolicDist p q := by
      unfold parabolicDist
      simp only [add_sub_add_left_eq_sub]
    rw [hd]

/-- The ball average of `|f(y + ·) - f(y)|` on `B_h` is that of `|f - f(y)|` on `B_h(y)`. -/
theorem setAverage_translate (y : Vec d) (h : ℝ) (f : Vec d → ℝ) :
    ⨍ x in ball (0 : Vec d) h, |f (y + x) - f (y + 0)| = ⨍ x in ball y h, |f x - f y| := by
  have hpre : (fun w => y + w) ⁻¹' ball y h = ball (0 : Vec d) h := by
    rw [preimage_add_ball, sub_self]
  have hmp := measurePreserving_add_left (volume : Measure (Vec d)) y
  have hvol : volume.real (ball (0 : Vec d) h) = volume.real (ball y h) := by
    rw [← hpre]
    simp only [measureReal_def]
    rw [hmp.measure_preimage (measurableSet_ball _ _).nullMeasurableSet]
  have hint : ∫ x in ball (0 : Vec d) h, |f (y + x) - f y| = ∫ x in ball y h, |f x - f y| := by
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb (MeasurableEquiv.addLeft y).measurableEmbedding
      (fun x => |f x - f y|) _
  rw [setAverage_eq, setAverage_eq, add_zero, hvol, hint]

/-- **Lemma E.8 for `d ⩾ 1`** at every pole `y`: `E8.exists_limit_with_column` for the translated
field `T_y a` at the pole `0`, shifted by `y`. -/
theorem lemma_E_8_pos (hd : 1 ≤ d) {Λ γ₃ CE : ℝ} (hΛ : 1 ≤ Λ)
    (hCD : cauchyDirichletBall_existence_statement d Λ) (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) : lemmaE8_statement d Λ := by
  obtain ⟨β, hβ, C, C', h⟩ := exists_limit_with_column hd hΛ hCD hγ₃ hC
  refine ⟨β, hβ, C, fun a y => ?_⟩
  obtain ⟨-, -, -, v, Dv, -, -, -, -, -, hnn, hsol, hdir, hW, hE28, hE29, hE33⟩ :=
    h (translate y a)
  have hmeasI : ∀ t₀ t₁ : ℝ, MeasurableSet (Icc t₀ t₁) := fun _ _ => measurableSet_Icc
  refine ⟨fun w => v (-y + w.1, w.2), fun w => Dv (-y + w.1, w.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (E.27): nonnegativity
    exact fun z hz => hnn (-y + z.1, z.2) hz
  · -- (E.27): the equation of `a = T_{-y} T_y a`
    have := isHalfSpaceParabolicSolution_translate (translate y a) (-y) hsol
    rwa [translate_neg_translate'] at this
  · -- (E.27): the initial trace `δ_y`
    refine hasInitialDirac_translate (-y) y ?_
    rwa [neg_add_cancel]
  · -- the weak gradient of every slice
    intro t ht
    have h1 := (hW t ht).comp_sub_of_isOpen y isOpen_univ
    have hset : {x : Vec d | x - y ∈ univ} = univ := by simp
    rw [hset] at h1
    convert h1 using 2 with x x <;> simp [PDE.parSlice, sub_eq_neg_add]
  · -- (E.28)
    intro ε hε
    obtain ⟨h28a, h28b, hHol⟩ := hE28 ε hε
    refine ⟨fun R hR t₀ t₁ ht₀ ht₀₁ => ?_, fun R hR t₁ ht₁ => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := h28a R hR t₀ t₁ ht₀ ht₀₁
      have hpre : (fun x => -y + x) ⁻¹' ball (0 : Vec d) R = ball y R := by
        rw [preimage_add_ball, zero_sub, neg_neg]
      rw [← hpre]
      exact ⟨parH1SpaceShift (-y) (measurableSet_ball _ _) measurableSet_Icc w,
        fun z hz => hw (-y + z.1, z.2) ⟨hz.1, hz.2⟩⟩
    · obtain ⟨w, hw⟩ := h28b R hR t₁ ht₁
      have hpre : (fun x => -y + x) ⁻¹'
          (ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε}) =
          ball y R \ {x : Vec d | euclideanNorm (x - y) ≤ ε} := by
        rw [preimage_sdiff, preimage_add_ball, preimage_add_closedBall, zero_sub, neg_neg]
      rw [← hpre]
      exact ⟨parH1SpaceShift (-y) (isOpen_ball_diff_closed R ε).measurableSet measurableSet_Ioc w,
        fun z hz => hw (-y + z.1, z.2) ⟨hz.1, hz.2⟩⟩
    · have hmaps : ∀ p ∈ (univ ×ˢ Ioi (0 : ℝ)) \ (ball y ε ×ˢ Ioo 0 (ε ^ 2)),
          ((-y + p.1, p.2) : Vec d × ℝ) ∈
            (univ ×ˢ Ioi (0 : ℝ)) \ (ball (0 : Vec d) ε ×ˢ Ioo 0 (ε ^ 2)) := by
        rintro p ⟨hp, hpn⟩
        refine ⟨⟨mem_univ _, hp.2⟩, fun hq => hpn ⟨?_, hq.2⟩⟩
        have h0 : -y + p.1 ∈ ball (0 : Vec d) ε := hq.1
        rw [← mem_preimage (f := fun x => -y + x), preimage_add_ball, zero_sub, neg_neg] at h0
        exact h0
      refine ⟨hHol.1.comp (Continuous.continuousOn (by fun_prop)) hmaps, ?_⟩
      exact lt_of_le_of_lt (parabolicHolderNorm_translate_le (-y) β hmaps v) hHol.2
  · -- (E.29)–(E.31)
    intro t ht
    obtain ⟨hmass, hbd⟩ := hE29 t ht
    have hsq : ∀ x : Vec d, euclideanSq (-y + x - 0) = euclideanSq (x - y) := fun x => by
      rw [sub_zero, neg_add_eq_sub]
    refine ⟨?_, fun α hα x => ?_⟩
    · rw [← hmass]
      exact lintegral_add_left_eq_self (fun x => ENNReal.ofReal |v (x, t)|) (-y)
    · obtain ⟨h30, h31⟩ := hbd α hα (-y + x)
      refine ⟨by rw [← hsq]; exact h30, fun r hr => ?_⟩
      have h := h31 r hr
      rw [← normalizedLqNorm_translate (-y) x r 2
        (fun w => ENNReal.ofReal (euclideanNorm (Dv (w, t)))), hsq] at h
      exact h
  · -- (E.32)–(E.33) for `f(y + ·)` at the pole `0`
    intro f k hk hf hfk hleb
    have hg : Integrable (fun x => f (y + x)) volume := hf.comp_add_left y
    have hgk : Integrable (fun x => |f (y + x)| * Real.exp (-k * euclideanSq (x - 0))) volume := by
      have := hfk.comp_add_left y
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [add_sub_cancel_left, sub_zero]
    have hlebg : Tendsto (fun h => ⨍ x in ball (0 : Vec d) h, |f (y + x) - f (y + 0)|)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [setAverage_translate] using hleb
    have h := hE33 (fun x => f (y + x)) k hk hg hgk hlebg
    rw [add_zero] at h
    refine h.congr fun t => ?_
    have := integral_add_left_eq_self (μ := volume) (fun x => v (-y + x, t) * f x) y
    simp only [neg_add_cancel_left] at this
    exact this

/-- **Lemma E.8** (AKM.txt 30603-30660) from the Cauchy–Dirichlet problem on balls (E.34) and the
ball case of Proposition E.3, the two inputs of the printed proof (AKM.txt 30656-30667); `d = 0`
by `lemma_E_8_zero`. -/
theorem lemma_E_8_of {Λ : ℝ} (hCD : cauchyDirichletBall_existence_statement d Λ)
    (hE3 : propositionE3_balls_statement d Λ) : lemmaE8_statement d Λ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact lemma_E_8_zero Λ
  · obtain ⟨γ₃, hγ₃, CE, hC⟩ := hE3
    by_cases hΛ : 1 ≤ Λ
    · exact lemma_E_8_pos hd hΛ hCD hγ₃ hC
    · have : NeZero d := ⟨hd.ne'⟩
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ => 0,
        fun a _ => absurd (one_le_of_coefficientField a) hΛ⟩

/-- **Lemma E.8** from the ball case of Proposition E.3 only: the Cauchy–Dirichlet problem (E.34)
on balls is `CauchyDirichlet.cauchyDirichletBall_existence`. -/
theorem lemma_E_8_of_E3 {Λ : ℝ} (hE3 : propositionE3_balls_statement d Λ) :
    lemmaE8_statement d Λ :=
  lemma_E_8_of (CauchyDirichlet.cauchyDirichletBall_existence d Λ) hE3

end E8

end QSH
