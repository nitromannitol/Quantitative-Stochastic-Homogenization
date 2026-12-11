import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Approximation in law

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.5, the approximation step (5.144)-(5.145) in the proof of Theorem 5.32, which cites
[26, Theorem 3.2] (Billingsley, *Convergence of Probability Measures*): if `X_{r,m} → Y_m` in law
as `r → ∞` for every `m`, `Y_m → Y` in law as `m → ∞`, and
`lim_m limsup_r P[dist(X_{r,m}, X_r) > ε] = 0` for every `ε > 0`, then `X_r → Y` in law.

We state it for random variables with values in a pseudo-metric space (in particular `Fin n → ℝ`
or `EuclideanSpace ℝ ι`), along any countably generated filter (in particular `atTop` on `ℝ`),
with Mathlib's `TendstoInDistribution`. The proof tests against bounded Lipschitz functions
(`tendsto_iff_forall_lipschitz_integral_tendsto`), as in the proof of
`tendstoInDistribution_of_tendstoInMeasure_sub`.
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace QSH

variable {ι Ω Ω' E : Type*} {Ωm : ℕ → Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [∀ m, MeasurableSpace (Ωm m)] [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- For a bounded Lipschitz `F` (`dist (F x) (F y) ≤ C`, `L`-Lipschitz), the expectations of
`F(X)` and `F(X')` differ by at most `L ε + C P[dist(X, X') > ε]`. -/
theorem abs_integral_sub_le_of_lipschitz {P : Measure Ω} [IsProbabilityMeasure P] {F : E → ℝ}
    {C : ℝ} {L : ℝ≥0} (hFC : ∀ x y, dist (F x) (F y) ≤ C) (hFL : LipschitzWith L F)
    {X X' : Ω → E} (hX : AEMeasurable X P) (hX' : AEMeasurable X' P) {ε : ℝ} (hε : 0 ≤ ε) :
    |∫ ω, F (X ω) ∂P - ∫ ω, F (X' ω) ∂P| ≤
      L * ε + C * P.real {ω | ε < dist (X ω) (X' ω)} := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨x₀⟩⟩
  · have : IsEmpty Ω := ⟨fun ω => hE.elim (X ω)⟩
    exact (IsProbabilityMeasure.ne_zero P (Measure.eq_zero_of_isEmpty P)).elim
  have hC : 0 ≤ C := dist_nonneg.trans (hFC x₀ x₀)
  have hint {Y : Ω → E} (hY : AEMeasurable Y P) : Integrable (fun ω => F (Y ω)) P := by
    refine Integrable.of_bound (hFL.continuous.measurable.comp_aemeasurable hY).aestronglyMeasurable
      (‖F x₀‖ + C) (ae_of_all _ fun ω => ?_)
    have := hFC (Y ω) x₀
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (F (Y ω)) (F x₀)]
  set S := {ω | ε < dist (X ω) (X' ω)}
  set T := toMeasurable P S
  have hbound : ∀ ω, |F (X ω) - F (X' ω)| ≤ L * ε + C * T.indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem (subset_toMeasurable P S hω), Pi.one_apply, mul_one,
        ← Real.dist_eq]
      have : 0 ≤ (L : ℝ) * ε := mul_nonneg L.2 hε
      linarith [hFC (X ω) (X' ω)]
    · have h1 : dist (X ω) (X' ω) ≤ ε := not_lt.1 hω
      have h2 : 0 ≤ C * T.indicator 1 ω :=
        mul_nonneg hC (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      rw [← Real.dist_eq]
      calc dist (F (X ω)) (F (X' ω)) ≤ L * dist (X ω) (X' ω) := hFL.dist_le_mul _ _
        _ ≤ L * ε := by gcongr
        _ ≤ L * ε + C * T.indicator 1 ω := le_add_of_nonneg_right h2
  have hT1 : Integrable (fun ω => C * T.indicator 1 ω) P :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_toMeasurable P S)).const_mul C
  have hT : Integrable (fun ω => (L : ℝ) * ε + C * T.indicator 1 ω) P :=
    (integrable_const _).add hT1
  rw [← integral_sub (hint hX) (hint hX')]
  calc |∫ ω, F (X ω) - F (X' ω) ∂P|
      ≤ ∫ ω, |F (X ω) - F (X' ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (L * ε + C * T.indicator 1 ω) ∂P :=
        integral_mono ((hint hX).sub (hint hX')).abs hT hbound
    _ = L * ε + C * P.real S := by
        rw [integral_add (integrable_const _) hT1, integral_const, integral_const_mul,
          integral_indicator_one (measurableSet_toMeasurable P S)]
        simp [measureReal_def, measure_toMeasurable]

/-- **Approximation in law** ([26, Theorem 3.2], used for (5.144)-(5.145)): if
`X_{r,m} → Y_m` in law as `r → ∞` for every `m`, `Y_m → Y` in law as `m → ∞`, and
`lim_m limsup_r P[dist(X_{r,m}, X_r) > ε] = 0` for every `ε > 0`, then `X_r → Y` in law. -/
theorem tendstoInDistribution_of_approx {l : Filter ι} [l.IsCountablyGenerated]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : ∀ m, Measure (Ωm m)}
    [∀ m, IsProbabilityMeasure (ν m)] {ν' : Measure Ω'} [IsProbabilityMeasure ν']
    {X : ι → ℕ → Ω → E} {Xr : ι → Ω → E} {Y : ∀ m, Ωm m → E} {Z : Ω' → E}
    (hX : ∀ m, TendstoInDistribution (fun r => X r m) l (Y m) (fun _ => P) (ν m))
    (hY : TendstoInDistribution Y atTop Z ν ν') (hXr : ∀ r, AEMeasurable (Xr r) P)
    (happrox : ∀ ε > 0, Tendsto (fun m => limsup (fun r => P {ω | ε < dist (X r m ω) (Xr r ω)}) l)
      atTop (𝓝 0)) :
    TendstoInDistribution Xr l Z (fun _ => P) ν' := by
  refine ⟨hXr, hY.aemeasurable_limit, ?_⟩
  suffices ∀ (F : E → ℝ) (_ : ∃ C : ℝ, ∀ x y, dist (F x) (F y) ≤ C) (_ : ∃ L, LipschitzWith L F),
      Tendsto (fun r => ∫ x, F x ∂(P.map (Xr r))) l (𝓝 (∫ x, F x ∂(ν'.map Z))) by
    exact tendsto_iff_forall_lipschitz_integral_tendsto.2 this
  rintro F ⟨C, hFC⟩ ⟨L, hFL⟩
  have hYF : Tendsto (fun m => ∫ x, F x ∂((ν m).map (Y m))) atTop
      (𝓝 (∫ x, F x ∂(ν'.map Z))) :=
    (tendsto_iff_forall_lipschitz_integral_tendsto.1 hY.tendsto) F ⟨C, hFC⟩ ⟨L, hFL⟩
  have hXF (m : ℕ) : Tendsto (fun r => ∫ x, F x ∂(P.map (X r m))) l
      (𝓝 (∫ x, F x ∂((ν m).map (Y m)))) :=
    (tendsto_iff_forall_lipschitz_integral_tendsto.1 (hX m).tendsto) F ⟨C, hFC⟩ ⟨L, hFL⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  set ε := η / (4 * (L + 1))
  have hε : 0 < ε := by positivity
  have hLε : (L : ℝ) * ε < η / 4 := by
    rw [show (L : ℝ) * ε = η / 4 * (L / (L + 1)) by simp only [ε]; field_simp]
    exact mul_lt_of_lt_one_right (by positivity)
      ((div_lt_one (by positivity)).2 (lt_add_one _))
  set c := η / (4 * (|C| + 1))
  have hc : 0 < c := by positivity
  have hCc : |C| * c < η / 4 := by
    calc |C| * c = η / 4 * (|C| / (|C| + 1)) := by simp only [c]; field_simp
      _ < η / 4 := mul_lt_of_lt_one_right (by positivity)
          ((div_lt_one (by positivity)).2 (lt_add_one _))
  obtain ⟨m, hm1, hm2⟩ := (((happrox ε hε).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hc))).and
    (Metric.tendsto_nhds.1 hYF (η / 4) (by positivity))).exists
  filter_upwards [eventually_lt_of_limsup_lt hm1, Metric.tendsto_nhds.1 (hXF m) (η / 4)
    (by positivity)] with r hr1 hr2
  have hP : P.real {ω | ε < dist (X r m ω) (Xr r ω)} < c :=
    ENNReal.toReal_lt_of_lt_ofReal hr1
  have hXrm := (hX m).forall_aemeasurable r
  rw [integral_map (hXr r) hFL.continuous.aestronglyMeasurable] at ⊢
  rw [integral_map hXrm hFL.continuous.aestronglyMeasurable] at hr2
  have h1 := abs_integral_sub_le_of_lipschitz hFC hFL hXrm (hXr r) hε.le
  have h2 : C * P.real {ω | ε < dist (X r m ω) (Xr r ω)} ≤ |C| * c :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) measureReal_nonneg).trans
      (mul_le_mul_of_nonneg_left hP.le (abs_nonneg C))
  calc dist (∫ ω, F (Xr r ω) ∂P) (∫ x, F x ∂ν'.map Z)
      ≤ dist (∫ ω, F (Xr r ω) ∂P) (∫ ω, F (X r m ω) ∂P) +
          dist (∫ ω, F (X r m ω) ∂P) (∫ x, F x ∂(ν m).map (Y m)) +
          dist (∫ x, F x ∂(ν m).map (Y m)) (∫ x, F x ∂ν'.map Z) := dist_triangle4 _ _ _ _
    _ < η := by
      rw [Real.dist_eq (∫ ω, F (Xr r ω) ∂P), abs_sub_comm]
      linarith

end QSH
