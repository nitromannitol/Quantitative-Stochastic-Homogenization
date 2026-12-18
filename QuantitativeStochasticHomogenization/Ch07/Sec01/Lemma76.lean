import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Replacement
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma72Center

/-!
# Lemma 7.6: the conclusion (Step 6)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.1, Lemma 7.6, (7.18), and Step 6 of its proof.

With `f = lemma76F ρ u g` (Step 1) and `G = lemma76G ρ F = (M_ρ(1_{B_1}|F|²))^{1/2}` ((7.25)),
Lemma 7.2 (`lemma_7_2_ball_center`, with `q = ∞`) is applied on each ball `B_{1/4}(z)`,
`|z| ≤ 1/2`:

* on a ball `B_r(x)` with `B_{2r}(x) ⊆ B_{1/4}(z)` and `ρ(x) ≥ 4r` the approximation is
  `f_{x,r} = f` itself, bounded on `B_r(x)` by the comparison (7.21) (Step 2,
  `lemma76F_le_mul_lemma76F`);
* when `ρ(x) < 4r` the approximation is the one of Steps 3-5 (`exists_lemma76_approximation`),
  which gives (7.6)-(7.7) with no `δ`-term.

This gives `‖f‖_{L̲^p(B_{1/8}(z))} ≤ C (‖f‖_{L̲²(B_{1/4}(z))} + ‖G‖_{L̲^p(B_{1/4}(z))})`
(`lemma76_ball_estimate`). A finite cover of `B_{1/2}` by balls `B_{1/8}(z)`, `|z| ≤ 1/2`
(`exists_finset_ball_cover_half`), the uniform `L²` bound of `f` (`eLpMeanNormOn_lemma76F_le`),
`|G|^p ≤ (M_ρ(1_{B_1}|F|²))^{p/2}` and (7.20) (`coarsenedMaximalFunction_le_lemma76F`) give (7.18):
`lemma_7_6`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem mem_ball_self_76 (x : Vec d) {r : ℝ} (hr : 0 < r) : x ∈ ball x r := by
  show euclideanNorm (x - x) < r
  simpa [euclideanNorm, euclideanSq, dot] using hr

private theorem ball_subset_ball_zero_76 {z : Vec d} {a r R : ℝ} (hz : euclideanNorm z ≤ a)
    (h : a + r ≤ R) : ball z r ⊆ ball (0 : Vec d) R := by
  intro y hy
  have hy' : euclideanNorm (y - z) < r := hy
  show euclideanNorm (y - 0) < R
  rw [sub_zero]
  calc euclideanNorm y = euclideanNorm ((y - z) + z) := by rw [sub_add_cancel]
    _ ≤ euclideanNorm (y - z) + euclideanNorm z := euclideanNorm_add_le' _ _
    _ < R := by linarith

private theorem ball_mono_76 (x : Vec d) {r R : ℝ} (h : r ≤ R) : ball x r ⊆ ball x R :=
  fun _ hy => lt_of_lt_of_le hy h

/-- The `L^∞` normalized norm on a measurable set is at most any pointwise bound on the set. -/
private theorem eLpMeanNormOn_top_le_of_forall_76 {U : Set (Vec d)} (hU : MeasurableSet U)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U)) {T : ℝ≥0∞}
    (h : ∀ y ∈ U, ‖f y‖ₑ ≤ T) : PDE.eLpMeanNormOn U ⊤ f ≤ T := by
  have hμ : AEStronglyMeasurable f (PDE.normalizedVolumeOn U) := hf.smul_measure _
  rw [PDE.eLpMeanNormOn, eLpNorm_exponent_top hμ]
  refine essSup_le_of_ae_le T ?_
  unfold PDE.normalizedVolumeOn
  refine Measure.ae_smul_measure ?_ _
  exact (ae_restrict_iff' hU).2 (Filter.Eventually.of_forall h)

/-- `|G|^p ≤ (M_ρ(1_{B_1}|F|²))^{p/2}` for `G = lemma76G ρ F`. -/
private theorem enorm_lemma76G_rpow_le (ρ : Vec d → ℝ) (F : Vec d → Vec d) {p : ℝ} (hp : 0 ≤ p)
    (y : Vec d) :
    ‖lemma76G ρ F y‖ₑ ^ p ≤
      coarsenedMaximalFunction ρ (indicatorSqNorm (ball 0 1) F) y ^ (p / 2) := by
  have ht0 := ENNReal.toReal_nonneg
    (a := coarsenedMaximalFunction ρ (indicatorSqNorm (ball 0 1) F) y)
  rw [lemma76G, Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0,
    ← ENNReal.ofReal_rpow_of_nonneg ht0 (by linarith : (0 : ℝ) ≤ 1 / 2 * p),
    show 1 / 2 * p = p / 2 by ring]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by linarith)

/-- **A finite cover of `B_{1/2}`** by balls `B_{1/8}(z)` with centres `|z| ≤ 1/2`. -/
theorem exists_finset_ball_cover_half :
    ∃ t : Finset (Vec d), (∀ z ∈ t, euclideanNorm z ≤ 1 / 2) ∧
      ball (0 : Vec d) (1 / 2) ⊆ ⋃ i : t, ball (i : Vec d) (1 / 8) := by
  set K : Set (Vec d) := {x | euclideanNorm x ≤ 1 / 2}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : Vec d) (1 / 2)).of_isClosed_subset
      (isClosed_le continuous_euclideanNorm_of_vec continuous_const) ?_
    intro x hx
    have hx' : euclideanNorm x ≤ 1 / 2 := hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_euclideanNorm'' x i).trans hx'
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun z => ball z (1 / 8))
    (fun z _ => (isOpen_ball z _).mem_nhds (mem_ball_self_76 z (by norm_num)))
  refine ⟨t, htK, fun x hx => ?_⟩
  have hxK : x ∈ K := by
    have h : euclideanNorm (x - 0) < 1 / 2 := hx
    rw [sub_zero] at h
    exact h.le
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hcov hxK)
  exact Set.mem_iUnion.2 ⟨⟨z, hz⟩, hxz⟩

/-- **Lemma 7.2 applied on `B_{1/4}(z)`, `|z| ≤ 1/2`** (Step 6): with `f = lemma76F ρ u g` and
`G = lemma76G ρ F`, `‖f‖_{L̲^p(B_{1/8}(z))} ≤ C (‖f‖_{L̲²(B_{1/4}(z))} + ‖G‖_{L̲^p(B_{1/4}(z))})`,
`C = C(p, d, Λ, CL)`. The hypotheses (7.6)-(7.7) of Lemma 7.2 come from Step 2 when `ρ(x) ≥ 4r`
and from Steps 3-5 when `ρ(x) < 4r`. -/
theorem lemma76_ball_estimate (hd : 1 ≤ d) {Λ CL p : ℝ} (hΛ : 1 ≤ Λ) (hCL : 0 < CL)
    (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
      ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
      IsDivergenceFormSolution a.field (ball (0 : Vec d) 1) u g F →
      MemLp (lemma76G ρ F) (ENNReal.ofReal p) (volume.restrict (ball (0 : Vec d) 1)) →
      ∀ z : Vec d, euclideanNorm z ≤ 1 / 2 →
        PDE.eLpMeanNormOn (ball z (1 / 8)) (ENNReal.ofReal p) (lemma76F ρ u g) ≤
          ENNReal.ofReal C * (PDE.eLpMeanNormOn (ball z (1 / 4)) 2 (lemma76F ρ u g) +
            PDE.eLpMeanNormOn (ball z (1 / 4)) (ENNReal.ofReal p) (lemma76G ρ F)) := by
  obtain ⟨A₁, hA₁, happrox⟩ := exists_lemma76_approximation hd hΛ hCL (d := d)
  obtain ⟨C₃, hC₃, hcomp⟩ := lemma76F_le_mul_lemma76F (d := d)
  obtain ⟨C₄, hC₄, hL2⟩ := eLpMeanNormOn_lemma76F_le hd (d := d)
  set A : ℝ := A₁ + C₃ * 2 ^ d + 1 with hAdef
  have hA1 : 1 ≤ A := by
    have : 0 ≤ C₃ * 2 ^ d := by positivity
    linarith
  obtain ⟨δ₀, C, hδ₀, hC, h72⟩ := lemma_7_2_ball_center (d := d) (q := ⊤) hp
    ENNReal.ofReal_lt_top hA1
  refine ⟨C, hC, fun a ρ hρpos hρ hLip u g F hsol hGmem z hz => ?_⟩
  have hH := hsol.1
  have hR : (0 : ℝ) < 1 / 4 := by norm_num
  have hsub34 : ball z (1 / 4) ⊆ ball (0 : Vec d) (3 / 4) :=
    ball_subset_ball_zero_76 hz (by norm_num)
  have h3478 : ball (0 : Vec d) (3 / 4) ⊆ ball 0 (7 / 8) := ball_mono_76 0 (by norm_num)
  have h341 : ball (0 : Vec d) (3 / 4) ⊆ ball 0 1 := ball_mono_76 0 (by norm_num)
  have hfm := lemma76F_aestronglyMeasurable hρpos hρ hH
  have hf0 : ∀ y, 0 ≤ lemma76F ρ u g y := fun y =>
    (vectorRms_nonneg _ _).trans (vectorRms_le_lemma76F (hρpos y))
  have hfL2 : MemLp (lemma76F ρ u g) 2 (volume.restrict (ball z (1 / 4))) :=
    memLp_of_eLpMeanNormOn_ne_top (volume_ball_ne_zero' z hR) (volume_ball_ne_top' z _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (hL2 ρ u g hρpos hρ hH z (1 / 4) hR (by norm_num) (hsub34.trans h3478)))
  have hGz : MemLp (lemma76G ρ F) (ENNReal.ofReal p) (volume.restrict (ball z (1 / 4))) :=
    hGmem.mono_measure (Measure.restrict_mono (hsub34.trans h341) le_rfl)
  have key := (h72 δ₀ hδ₀ le_rfl z (1 / 4) hR (lemma76F ρ u g) (lemma76G ρ F) hfL2 hGz
    (by
      intro x r hr h2r hball
      have hb34 : ball x (2 * r) ⊆ ball (0 : Vec d) (3 / 4) := hball.trans hsub34
      have hr8 : r ≤ 1 / 8 := by linarith
      have hbr : ball x r ⊆ ball (0 : Vec d) (7 / 8) :=
        (ball_subset_ball_two_mul x hr).trans (hb34.trans h3478)
      by_cases hρx : ρ x < 4 * r
      · obtain ⟨fxr, hm, h1, h2⟩ := happrox a ρ hρpos hρ hLip u g F hsol x r hr hr8 hρx hb34
        have hAA : ENNReal.ofReal A₁ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal (by
          have : 0 ≤ C₃ * 2 ^ d := by positivity
          linarith)
        refine ⟨fxr, hm, h1.trans ?_, h2.trans ?_⟩
        · exact add_le_add (mul_le_mul' hAA le_rfl) (mul_le_mul' hAA le_rfl)
        · exact (mul_le_mul' hAA le_rfl).trans le_self_add
      · replace hρx := not_lt.1 hρx
        have hcmp := hcomp ρ u g hρpos hρ hH x r hr hρx hbr
        refine ⟨lemma76F ρ u g, ?_, ?_, ?_⟩
        · refine memLp_top_of_bound (hfm.mono_measure (Measure.restrict_mono hbr le_rfl))
            (C₃ * lemma76F ρ u g x)
            (ae_restrict_of_forall_mem (measurableSet_ball' x r) fun y hy => ?_)
          rw [Real.norm_of_nonneg (hf0 y)]
          exact hcmp y hy x (mem_ball_self_76 x hr)
        · have hvol : volume (ball x (2 * r)) ≤ ENNReal.ofReal (2 ^ d) * volume (ball x r) := by
            rw [volume_ball_eq_ofReal_pow_mul x (by linarith : (0 : ℝ) < 2 * r),
              volume_ball_eq_ofReal_pow_mul x hr, mul_pow,
              ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ d), mul_assoc]
          have hpt : ∀ y ∈ ball x r, ‖lemma76F ρ u g y‖ₑ ≤ ENNReal.ofReal (C₃ * 2 ^ d) *
              PDE.eLpMeanNormOn (ball x (2 * r)) 2 (lemma76F ρ u g) := by
            intro y hy
            have hlow : ∀ z' ∈ ball x r, lemma76F ρ u g y / C₃ ≤ lemma76F ρ u g z' := by
              intro z' hz'
              rw [div_le_iff₀ hC₃, mul_comm]
              exact hcmp y hy z' hz'
            have h1 := ofReal_le_eLpMeanNormOn_two (volume_ball_ne_zero' x hr)
              (volume_ball_ne_top' x r) (measurableSet_ball' x r) hlow
            have h2 := eLpMeanNormOn_le_of_volume_le (ball_subset_ball_two_mul x hr)
              (volume_ball_ne_zero' x hr) (volume_ball_ne_top' x _)
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hvol (s := 2) one_le_two
              (lemma76F ρ u g)
            rw [Real.enorm_eq_ofReal (hf0 y)]
            calc ENNReal.ofReal (lemma76F ρ u g y)
                = ENNReal.ofReal C₃ * ENNReal.ofReal (lemma76F ρ u g y / C₃) := by
                  rw [← ENNReal.ofReal_mul hC₃.le]
                  congr 1
                  field_simp
              _ ≤ ENNReal.ofReal C₃ * (ENNReal.ofReal (2 ^ d) *
                  PDE.eLpMeanNormOn (ball x (2 * r)) 2 (lemma76F ρ u g)) :=
                  mul_le_mul' le_rfl (h1.trans h2)
              _ = _ := by rw [ENNReal.ofReal_mul hC₃.le, mul_assoc]
          refine (eLpMeanNormOn_top_le_of_forall_76 (measurableSet_ball' x r)
            (hfm.mono_measure (Measure.restrict_mono hbr le_rfl)) hpt).trans ?_
          refine le_add_left (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
          have : 0 ≤ A₁ := hA₁.le
          linarith
        · rw [sub_self, PDE.eLpMeanNormOn, eLpNorm_zero]
          exact zero_le)).2
  rwa [show (1 : ℝ) / 4 / 2 = 1 / 8 by norm_num] at key

/-- Departure from the printed proof (erratum E-d): Steps 1 and 6 (pp. 284, 286) define `f(x)` for
`x ∈ B_{1/2}` with the radii up to `1/2` and apply Lemma 7.2 to `f`. For `x ≠ 0` and `r = 1/2`,
`B_r(x) ⊄ B_1`, where `u` is not defined; and Lemma 7.2 (on `B_1`) needs `f` on `B_1`, while `f` lives
on `B_{1/2}` only. Here the radii are at most `1/8` and `x ∈ B_{7/8}` (`lemma76F`), the radii above
`1/8` are covered by the additive term `‖∇u‖_{L̲²(B_1)}`, and Lemma 7.2 is applied on the balls
`B_{1/4}(z)`, `|z| ≤ 1/2` (`lemma_7_2_ball_center`), with a finite cover of `B_{1/2}`.

Departure from the printed proof (erratum E-f): p. 284 prints `p ∈ [2, ∞)`; Step 6 applies Lemma 7.2, which needs
`p > 2`. Here `p ∈ (2, ∞)`.

Difference of form (forced): the deterministic form of the statement, with a positive
2-Lipschitz scale `ρ` above which the Lipschitz estimate holds (`LipschitzEstimateAbove`) in place of
the random scale `εX(·/ε)` and Theorem 3.3; the case `d = 1`, outside the book, is included.

**Lemma 7.6, (7.18).** For `p > 2` there is `C(p, d, Λ, CL)` such that, for `ρ` positive,
2-Lipschitz, above which the Lipschitz estimate holds with constant `CL`, and for every solution
`u ∈ H¹(B_1)` (gradient `g`) of `-∇·(a∇u) = ∇·F` in `B_1`,
`‖M_ρ(1_{B_1}|∇u|²)‖_{L̲^{p/2}(B_{1/2})} ≤ C ‖∇u‖²_{L̲²(B_1)} + C ‖M_ρ(1_{B_1}|F|²)‖_{L̲^{p/2}(B_1)}`.

Proof (Step 6): `lemma76_ball_estimate` on a finite cover of `B_{1/2}` by balls `B_{1/8}(z)`
bounds `‖f‖_{L̲^p(B_{1/2})}` by `‖∇u‖_{L̲²(B_1)}` (the uniform bound `eLpMeanNormOn_lemma76F_le`)
and `‖G‖_{L̲^p(B_1)} ≤ ‖M_ρ(1_{B_1}|F|²)‖^{1/2}_{L̲^{p/2}(B_1)}`; (7.20) gives
`M_ρ(1_{B_1}|∇u|²) ≤ C (f² + M_ρ(1_{B_1}|F|²))` on `B_{1/2}`. -/
theorem lemma_7_6 : lemma_7_6_statement := by
  intro d Λ CL p hd hΛ hCL hp
  obtain ⟨t, ht, hcover⟩ := exists_finset_ball_cover_half (d := d)
  obtain ⟨C₅, hC₅, h720⟩ := coarsenedMaximalFunction_le_lemma76F (d := d) hΛ
  obtain ⟨C₄, hC₄, hL2⟩ := eLpMeanNormOn_lemma76F_le hd (d := d)
  obtain ⟨Cb, hCb, hball⟩ := lemma76_ball_estimate hd hΛ hCL hp (d := d)
  have hp0 : 0 < p := by linarith
  set s : ℝ := p / 2 with hsdef
  have hs1 : 1 ≤ s := by rw [hsdef]; linarith
  have hs0 : 0 < s := by linarith
  have hps : 2 * s = p := by rw [hsdef]; ring
  set ω₁ := volume (ball (0 : Vec d) 1) with hω₁
  set ω₂ := volume (ball (0 : Vec d) (1 / 2)) with hω₂
  set ω₈ := volume (ball (0 : Vec d) (1 / 8)) with hω₈
  have hω₁0 : ω₁ ≠ 0 := volume_ball_ne_zero' 0 one_pos
  have hω₁t : ω₁ ≠ ⊤ := volume_ball_ne_top' 0 1
  have hω₂0 : ω₂ ≠ 0 := volume_ball_ne_zero' 0 (by norm_num)
  have hω₈t : ω₈ ≠ ⊤ := volume_ball_ne_top' 0 _
  have hω₈0 : ω₈ ≠ 0 := volume_ball_ne_zero' 0 (by norm_num)
  set K₁ : ℝ := C₄ * (Real.sqrt ((1 / 4 : ℝ) ^ d))⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set c : ℝ := Cb * (K₁ + 4 ^ d) with hc
  set K₅ : ℝ≥0∞ := ENNReal.ofReal C₅ ^ s * 2 ^ (s - 1) with hK₅
  have hK₅t : K₅ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
  set κ : ℝ≥0∞ := K₅ * (ω₂⁻¹ * ((t.card : ℝ≥0∞) * ω₈) * ENNReal.ofReal c ^ p * 2 ^ s +
    ω₂⁻¹ * ω₁) with hκ
  have hκt : κ ≠ ⊤ := by
    have h2 : ω₂⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hω₂0
    refine ENNReal.mul_ne_top hK₅t (ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top h2 hω₁t⟩)
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top h2
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hω₈t))
      (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top)
  set C : ℝ := (κ ^ (1 / s)).toReal + 1 with hC
  have hCpos : 0 < C := by
    have := ENNReal.toReal_nonneg (a := κ ^ (1 / s))
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro a ρ hρpos hρ hLip u g F hsol
  have hH := hsol.1
  have hcont := continuous_of_lipschitz_two hρ
  set X := PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x)) with hXdef
  set MF := coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) F) with hMF
  set Mg := coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) g) with hMg
  set Y := normalizedLqNorm (ball (0 : Vec d) 1) s MF with hYdef
  have hMFm : Measurable MF := measurable_coarsenedMaximalFunction hcont _
  by_cases hY : Y = ⊤
  · rw [hY, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']
    exact le_top
  have hIY : Y ^ s = ω₁⁻¹ * ∫⁻ x in ball (0 : Vec d) 1, MF x ^ s := by
    rw [hYdef, normalizedLqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne',
      ENNReal.rpow_one]
  -- `G ∈ L^p(B_1)` with `‖G‖_{L̲^p(B_1)} ≤ Y^{1/2}`
  have hGm : Measurable (lemma76G ρ F) := by
    have h := Real.continuous_sqrt.measurable.comp hMFm.ennreal_toReal
    exact h
  have hEG : PDE.eLpMeanNormOn (ball (0 : Vec d) 1) (ENNReal.ofReal p) (lemma76G ρ F) ≤
      Y ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_le_rpow_iff hp0, eLpMeanNormOn_rpow_eq hp0 hGm.aestronglyMeasurable,
      ← ENNReal.rpow_mul, show 1 / 2 * p = s by rw [hsdef]; ring, hIY]
    exact mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_ball' 0 1) fun y _ =>
      enorm_lemma76G_rpow_le ρ F hp0.le y)
  have hGmem : MemLp (lemma76G ρ F) (ENNReal.ofReal p) (volume.restrict (ball (0 : Vec d) 1)) :=
    memLp_of_eLpMeanNormOn_ne_top hω₁0 hω₁t
      (ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hY) hEG)
  -- `‖∇u‖_{L̲²(B_1)}`
  have hgc : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball (0 : Vec d) 1)) := fun i =>
    hH.2.1.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  have hX : X = ENNReal.ofReal (vectorRms volume (ball 0 1) g) :=
    eLpMeanNormOn_two_euclideanNorm_eq hω₁0 hgc
  -- the estimate on each ball of the cover
  set Z : ℝ≥0∞ := ENNReal.ofReal c * (X + Y ^ (1 / 2 : ℝ)) with hZ
  have hEz : ∀ z ∈ t,
      PDE.eLpMeanNormOn (ball z (1 / 8)) (ENNReal.ofReal p) (lemma76F ρ u g) ≤ Z := by
    intro z hz
    have hzt := ht z hz
    have hR : (0 : ℝ) < 1 / 4 := by norm_num
    have hsub78 : ball z (1 / 4) ⊆ ball (0 : Vec d) (7 / 8) :=
      ball_subset_ball_zero_76 hzt (by norm_num)
    have hsub1 : ball z (1 / 4) ⊆ ball (0 : Vec d) 1 := ball_subset_ball_zero_76 hzt (by norm_num)
    have h1 := hball a ρ hρpos hρ hLip u g F hsol hGmem z hzt
    have h2 : PDE.eLpMeanNormOn (ball z (1 / 4)) 2 (lemma76F ρ u g) ≤ ENNReal.ofReal K₁ * X := by
      refine (hL2 ρ u g hρpos hρ hH z (1 / 4) hR (by norm_num) hsub78).trans (le_of_eq ?_)
      rw [hX, ← ENNReal.ofReal_mul hK₁0]
    have hvol : volume (ball (0 : Vec d) 1) ≤ ENNReal.ofReal (4 ^ d) * volume (ball z (1 / 4)) := by
      rw [volume_ball_eq_ofReal_pow_mul z hR, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 ^ d),
        ← mul_pow]
      norm_num
    have h3 : PDE.eLpMeanNormOn (ball z (1 / 4)) (ENNReal.ofReal p) (lemma76G ρ F) ≤
        ENNReal.ofReal (4 ^ d) * Y ^ (1 / 2 : ℝ) := by
      exact (eLpMeanNormOn_le_of_volume_le hsub1 (volume_ball_ne_zero' z hR) hω₁t
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)) hvol
        (ENNReal.one_le_ofReal.2 (by linarith)) (lemma76G ρ F)).trans (mul_le_mul' le_rfl hEG)
    have h40 : (0 : ℝ) ≤ 4 ^ d := by positivity
    have hK4 : ENNReal.ofReal K₁ ≤ ENNReal.ofReal (K₁ + 4 ^ d) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h4K : ENNReal.ofReal (4 ^ d) ≤ ENNReal.ofReal (K₁ + 4 ^ d) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    calc PDE.eLpMeanNormOn (ball z (1 / 8)) (ENNReal.ofReal p) (lemma76F ρ u g)
        ≤ ENNReal.ofReal Cb * (ENNReal.ofReal K₁ * X +
            ENNReal.ofReal (4 ^ d) * Y ^ (1 / 2 : ℝ)) :=
          h1.trans (mul_le_mul' le_rfl (add_le_add h2 h3))
      _ ≤ ENNReal.ofReal Cb * (ENNReal.ofReal (K₁ + 4 ^ d) * X +
            ENNReal.ofReal (K₁ + 4 ^ d) * Y ^ (1 / 2 : ℝ)) :=
          mul_le_mul' le_rfl (add_le_add (mul_le_mul' hK4 le_rfl) (mul_le_mul' h4K le_rfl))
      _ = Z := by rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hCb]
  -- the `L^p` integral of `f` over `B_{1/2}`
  have hfm := lemma76F_aestronglyMeasurable hρpos hρ hH
  have hIf : ∫⁻ x in ball (0 : Vec d) (1 / 2), ‖lemma76F ρ u g x‖ₑ ^ p ≤
      (t.card : ℝ≥0∞) * (ω₈ * Z ^ p) := by
    have hsum : ∀ i : t, ∫⁻ x in ball (i : Vec d) (1 / 8), ‖lemma76F ρ u g x‖ₑ ^ p ≤
        ω₈ * Z ^ p := by
      intro i
      have hzt := ht i i.2
      have h8 : (0 : ℝ) < 1 / 8 := by norm_num
      have hm : AEStronglyMeasurable (lemma76F ρ u g) (volume.restrict (ball (i : Vec d) (1 / 8))) :=
        hfm.mono_measure (Measure.restrict_mono (ball_subset_ball_zero_76 hzt (by norm_num)) le_rfl)
      have he := eLpMeanNormOn_rpow_eq hp0 hm
      have hv : volume (ball (i : Vec d) (1 / 8)) = ω₈ := by
        rw [hω₈, volume_ball_eq_ofReal_pow_mul (i : Vec d) h8, volume_ball_eq_ofReal_pow_mul 0 h8]
      have hint : ∫⁻ x in ball (i : Vec d) (1 / 8), ‖lemma76F ρ u g x‖ₑ ^ p =
          ω₈ * PDE.eLpMeanNormOn (ball (i : Vec d) (1 / 8)) (ENNReal.ofReal p)
            (lemma76F ρ u g) ^ p := by
        rw [he, ← mul_assoc, hv, ENNReal.mul_inv_cancel hω₈0 hω₈t, one_mul]
      rw [hint]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hEz i i.2) hp0.le)
    calc ∫⁻ x in ball (0 : Vec d) (1 / 2), ‖lemma76F ρ u g x‖ₑ ^ p
        ≤ ∫⁻ x in ⋃ i : t, ball (i : Vec d) (1 / 8), ‖lemma76F ρ u g x‖ₑ ^ p :=
          lintegral_mono_set hcover
      _ ≤ ∑' i : t, ∫⁻ x in ball (i : Vec d) (1 / 8), ‖lemma76F ρ u g x‖ₑ ^ p :=
          lintegral_iUnion_le _ _
      _ = ∑ i : t, ∫⁻ x in ball (i : Vec d) (1 / 8), ‖lemma76F ρ u g x‖ₑ ^ p := tsum_fintype _
      _ ≤ (Finset.univ : Finset t).card • (ω₈ * Z ^ p) :=
          Finset.sum_le_card_nsmul _ _ _ fun i _ => hsum i
      _ = (t.card : ℝ≥0∞) * (ω₈ * Z ^ p) := by
          rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  -- the integral of `M_ρ(1_{B_1}|F|²)^{p/2}` over `B_{1/2}`
  have hIM : ∫⁻ x in ball (0 : Vec d) (1 / 2), MF x ^ s ≤ ω₁ * Y ^ s := by
    rw [hIY, ← mul_assoc, ENNReal.mul_inv_cancel hω₁0 hω₁t, one_mul]
    exact lintegral_mono_set (ball_mono_76 0 (by norm_num))
  -- (7.20) on `B_{1/2}`
  have hpt : ∀ x ∈ ball (0 : Vec d) (1 / 2),
      Mg x ^ s ≤ K₅ * (‖lemma76F ρ u g x‖ₑ ^ p + MF x ^ s) := by
    intro x hx
    have hx' : euclideanNorm (x - 0) < 1 / 2 := hx
    rw [sub_zero] at hx'
    have h := h720 a ρ u g F hsol x (by linarith) (hρpos x)
    have hsq : ENNReal.ofReal (lemma76F ρ u g x ^ 2) ^ s = ‖lemma76F ρ u g x‖ₑ ^ p := by
      rw [Real.enorm_eq_ofReal_abs, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.rpow_two, ← ENNReal.rpow_mul, hps]
    calc Mg x ^ s ≤ (ENNReal.ofReal C₅ * (ENNReal.ofReal (lemma76F ρ u g x ^ 2) + MF x)) ^ s :=
          ENNReal.rpow_le_rpow h hs0.le
      _ = ENNReal.ofReal C₅ ^ s * (ENNReal.ofReal (lemma76F ρ u g x ^ 2) + MF x) ^ s :=
          ENNReal.mul_rpow_of_nonneg _ _ hs0.le
      _ ≤ ENNReal.ofReal C₅ ^ s * (2 ^ (s - 1) *
            (ENNReal.ofReal (lemma76F ρ u g x ^ 2) ^ s + MF x ^ s)) :=
          mul_le_mul' le_rfl (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs1)
      _ = K₅ * (‖lemma76F ρ u g x‖ₑ ^ p + MF x ^ s) := by rw [hsq, hK₅, mul_assoc]
  -- `Z^p ≤ c^p 2^s (X² + Y)^s`
  set W : ℝ≥0∞ := X ^ 2 + Y with hW
  have hZp : Z ^ p ≤ ENNReal.ofReal c ^ p * (2 ^ s * W ^ s) := by
    rw [hZ, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine mul_le_mul' le_rfl ?_
    have h2 : (X + Y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤ 2 * W := by
      refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two).trans (le_of_eq ?_)
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
    calc (X + Y ^ (1 / 2 : ℝ)) ^ p = ((X + Y ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ s := by
          rw [← ENNReal.rpow_mul, hps]
      _ ≤ (2 * W) ^ s := ENNReal.rpow_le_rpow h2 hs0.le
      _ = 2 ^ s * W ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs0.le
  have hYW : Y ^ s ≤ W ^ s := ENNReal.rpow_le_rpow le_add_self hs0.le
  -- the integral bound
  have hJ : ω₂⁻¹ * ∫⁻ x in ball (0 : Vec d) (1 / 2), Mg x ^ s ≤ κ * W ^ s := by
    calc ω₂⁻¹ * ∫⁻ x in ball (0 : Vec d) (1 / 2), Mg x ^ s
        ≤ ω₂⁻¹ * ∫⁻ x in ball (0 : Vec d) (1 / 2), K₅ * (‖lemma76F ρ u g x‖ₑ ^ p + MF x ^ s) := by
          exact mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_ball' 0 _) hpt)
      _ = ω₂⁻¹ * (K₅ * ((∫⁻ x in ball (0 : Vec d) (1 / 2), ‖lemma76F ρ u g x‖ₑ ^ p) +
            ∫⁻ x in ball (0 : Vec d) (1 / 2), MF x ^ s)) := by
          rw [lintegral_const_mul' _ _ hK₅t,
            lintegral_add_right' _ (hMFm.pow_const s).aemeasurable]
      _ ≤ ω₂⁻¹ * (K₅ * ((t.card : ℝ≥0∞) * (ω₈ * (ENNReal.ofReal c ^ p * (2 ^ s * W ^ s))) +
            ω₁ * W ^ s)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add
            (hIf.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hZp)))
            (hIM.trans (mul_le_mul' le_rfl hYW))))
      _ = κ * W ^ s := by rw [hκ]; ring
  -- conclusion
  show normalizedLqNorm (ball (0 : Vec d) (1 / 2)) s Mg ≤ ENNReal.ofReal C * W
  unfold normalizedLqNorm
  have hκC : κ ^ (1 / s) ≤ ENNReal.ofReal C :=
    (ENNReal.le_ofReal_iff_toReal_le (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hs0.le) hκt)
      hCpos.le).2 (by rw [hC]; linarith)
  calc (ω₂⁻¹ * ∫⁻ x in ball (0 : Vec d) (1 / 2), Mg x ^ s) ^ (1 / s)
      ≤ (κ * W ^ s) ^ (1 / s) := ENNReal.rpow_le_rpow hJ (one_div_nonneg.2 hs0.le)
    _ = κ ^ (1 / s) * W := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs0.le), ← ENNReal.rpow_mul,
          mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal C * W := mul_le_mul' hκC le_rfl

end QSH
