import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Localization
import QuantitativeStochasticHomogenization.Ch05.Sec01.Lemma52

/-!
# Theorem 5.26, steps 1-2: the reductions to the localized energy and to one weighted sum

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26, p. 231 (AKM 14540-14570).

* **Step 1**: "By (5.85), in order to prove (5.77), it suffices to show" the convergence for
  `J₁^{(δ)}` in place of `J₁(Φ)`. For a weight `f` write
  `weightedFluct526 P H r f = r^{d/2} ∫ f(x) (H(rx) - E H(rx)) dx` (the left side of (5.77) for
  `H = J₁(Φ_{·, r^η}, p, q)`). If `|F(z) - G(z)| ≤ O_s(c)` at every center ((5.85)), then
  `|weightedFluct F - weightedFluct G| ≤ r^{d/2} ∫ |f| |F - G|(r·) + 2 c r^{d/2} ∫ |f|`
  (`abs_weightedFluct526_sub_le`), the first term being `O_s(c_s r^{d/2} c ∫ |f|)` by Lemma A.4.
  When `r^{d/2} c → 0` (for (5.85) at the scale `r^η`, `c = C r^{-ηγ}` and `ηγ > d/2`), the
  difference tends to zero in probability (`tendstoInMeasure_of_osBound_526`,
  `tendstoInMeasure_pi_526`), and Slutsky's lemma
  (`tendstoInDistribution_of_tendstoInMeasure_sub`) transfers the convergence in law of a vector
  of such fluctuations (`tendstoInDistribution_of_localization_526`).
* **Step 2**: "As in the beginning of the proof of Proposition 5.25, by appealing to Lemma 5.2".
  The Cramér–Wold lemma along `r → ∞` (`tendstoInDistribution_pi_of_forall_sum_526`; Lemma 5.2 is
  stated for sequences, and `r ↦` laws is reduced to sequences since `atTop` on `ℝ` is countably
  generated), and the polarization of the quadratic form `(p, q) ↦ J₁^{(δ)}(·, p, q)` into its
  entries `J_b` (`sum_mul_weightedFluct526_eq`):
  `Σ_k t_k fluct(f_k, p_k, q_k) = Σ_b fluct_b(F_b)` with `F_b = Σ_k t_k c_b(p_k, q_k) f_k`.
  ROUTE DEVIATION (erratum E-5.26-S2): the print reduces to one weight `f` ((5.119)), which covers
  only combinations with one `f` or one `(p, q)`; with different `f_k` the combination is
  `Σ_b ∫ F_b J_b` with one weight per entry, and the reduction is to these vector weights
  (`tendstoInDistribution_of_entryWeights_526`), as approved (STATEMENTS.md, E-5.26-S2).

The fields are abstract here (jointly measurable, bounded by `M`); the assembly takes them from
the joint version of `J₁` (`HasJointHeatVersion`) and `LocalizedFieldInput`.
-/

open MeasureTheory Filter Topology Function

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Convergence in probability from stochastic bounds -/

section InMeasure

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {l : Filter ι}

/-- If `|X_i| ≤ Y_i + b_i` with `Y_i ≤ O_s(θ_i)`, `θ_i → 0` and `b_i → 0`, then `X_i → 0` in
probability (Lemma A.1). -/
theorem tendstoInMeasure_of_osBound_526 {X Y : ι → Ω → ℝ} {θ b : ι → ℝ} {s : ℝ} (hs : 0 < s)
    (hdom : ∀ᶠ i in l, ∀ ω, |X i ω| ≤ Y i ω + b i)
    (hY : ∀ᶠ i in l, OsBound P (Y i) s (θ i))
    (hθ : Tendsto θ l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    TendstoInMeasure P X l 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hθ' : Tendsto θ l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hθ, hY.mono fun i h => h.2.2.1⟩
  have hu : Tendsto (fun i => 2 * Real.exp (-((ε / 2 / θ i) ^ s))) l (𝓝 0) := by
    have h1 : Tendsto (fun i => ε / 2 / θ i) l atTop := by
      refine ((tendsto_inv_nhdsGT_zero.comp hθ').const_mul_atTop hε2).congr fun i => ?_
      exact (div_eq_mul_inv (ε / 2) (θ i)).symm
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop hs).comp h1)).const_mul 2
    rw [mul_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [hdom, hY, hb.eventually (gt_mem_nhds hε2)] with i hdi hYi hbi
  have hθi : 0 < θ i := hYi.2.2.1
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
    (hYi.measureReal_ge_le (x := ε / 2 / θ i) (by positivity))
  have h1 : ε ≤ ‖X i ω - (0 : Ω → ℝ) ω‖ := hω
  rw [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h1
  show θ i * (ε / 2 / θ i) ≤ Y i ω
  rw [mul_div_cancel₀ _ hθi.ne']
  linarith [hdi ω]

omit [IsProbabilityMeasure P] in
/-- Convergence in probability of a finite vector from that of its components. -/
theorem tendstoInMeasure_pi_526 {κ : Type*} [Fintype κ] {X : ι → Ω → κ → ℝ}
    (h : ∀ k, TendstoInMeasure P (fun i ω => X i ω k) l 0) : TendstoInMeasure P X l 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hsum : Tendsto (fun i => ∑ k, P {ω | ε ≤ ‖X i ω k‖}) l (𝓝 0) := by
    have h' := tendsto_finsetSum Finset.univ fun k _ => (tendstoInMeasure_iff_norm.1 (h k)) ε hε
    simpa using h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun i => zero_le)
    fun i => (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le P _)
  have h1 : ε ≤ ‖X i ω - (0 : Ω → κ → ℝ) ω‖ := hω
  rw [Pi.zero_apply, sub_zero] at h1
  by_contra hne
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hne
  have : ‖X i ω‖ < ε := (pi_norm_lt_iff hε).2 hne
  linarith

end InMeasure

/-! ## The weighted fluctuation of (5.77) -/

section Fluct

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `H(a, z) - E H(·, z)`. -/
def centered526 (P : Measure Ω) (H : Ω → Vec d → ℝ) (a : Ω) (z : Vec d) : ℝ :=
  H a z - ∫ a', H a' z ∂P

/-- The left side of (5.77) for a field `H`: `r^{d/2} ∫ f(x) (H(rx) - E H(rx)) dx`. -/
def weightedFluct526 (P : Measure Ω) (H : Ω → Vec d → ℝ) (r : ℝ) (f : Vec d → ℝ) (a : Ω) : ℝ :=
  r ^ ((d : ℝ) / 2) * ∫ x, f x * centered526 P H a (r • x)

private theorem measurable_integral_526 {H : Ω → Vec d → ℝ}
    (hHm : Measurable fun p : Ω × Vec d => H p.1 p.2) :
    Measurable fun z => ∫ a', H a' z ∂P :=
  hHm.stronglyMeasurable.integral_prod_left'.measurable

theorem measurable_centered526 {H : Ω → Vec d → ℝ}
    (hHm : Measurable fun p : Ω × Vec d => H p.1 p.2) :
    Measurable fun p : Ω × Vec d => centered526 P H p.1 p.2 :=
  hHm.sub ((measurable_integral_526 hHm).comp measurable_snd)

theorem measurable_weightedFluct526 {H : Ω → Vec d → ℝ}
    (hHm : Measurable fun p : Ω × Vec d => H p.1 p.2) {f : Vec d → ℝ} (hfm : Measurable f)
    (r : ℝ) : Measurable (weightedFluct526 P H r f) := by
  have hg : Measurable fun p : Ω × Vec d => f p.2 * centered526 P H p.1 (r • p.2) :=
    (hfm.comp measurable_snd).mul ((measurable_centered526 hHm).comp
      (measurable_fst.prodMk ((measurable_const_smul r).comp measurable_snd)))
  exact hg.stronglyMeasurable.integral_prod_right'.measurable.const_mul _

private theorem integrable_apply_526 {H : Ω → Vec d → ℝ}
    (hHm : Measurable fun p : Ω × Vec d => H p.1 p.2) {M : ℝ} (hH : ∀ a z, |H a z| ≤ M)
    (z : Vec d) : Integrable (fun a => H a z) P :=
  Integrable.of_bound (hHm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable M
    (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hH a z)

theorem abs_centered526_le {H : Ω → Vec d → ℝ} {M : ℝ} (hH : ∀ a z, |H a z| ≤ M) (a : Ω)
    (z : Vec d) : |centered526 P H a z| ≤ 2 * M := by
  have h1 : |∫ a', H a' z ∂P| ≤ M := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M)
      (Eventually.of_forall fun a' => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]; exact hH a' z
    · simp
  unfold centered526
  linarith [abs_sub (H a z) (∫ a', H a' z ∂P), hH a z]

private theorem integrable_mul_centered526 {H : Ω → Vec d → ℝ}
    (hHm : Measurable fun p : Ω × Vec d => H p.1 p.2) {M : ℝ} (hH : ∀ a z, |H a z| ≤ M)
    {f : Vec d → ℝ} (hf : Integrable f) (r : ℝ) (a : Ω) :
    Integrable fun x => f x * centered526 P H a (r • x) :=
  hf.mul_bdd ((measurable_centered526 hHm).comp
      (measurable_const.prodMk (measurable_const_smul r))).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_centered526_le hH a _)

/-- **Step 1, pointwise**: if `|F(z) - G(z)| ≤ O_s(c)` at every center ((5.85)), then
`|fluct F - fluct G| ≤ r^{d/2} ∫ |f| |F - G|(r·) + r^{d/2} (2c ∫ |f|)`. -/
theorem abs_weightedFluct526_sub_le {F G : Ω → Vec d → ℝ} {M s c : ℝ} (hs : 1 ≤ s)
    (hFm : Measurable fun p : Ω × Vec d => F p.1 p.2)
    (hGm : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (hF : ∀ a z, |F a z| ≤ M) (hG : ∀ a z, |G a z| ≤ M)
    (hD : ∀ z, OsBound P (fun a => |F a z - G a z|) s c)
    {f : Vec d → ℝ} (hf : Integrable f) {r : ℝ} (hr : 0 ≤ r) (a : Ω) :
    |weightedFluct526 P F r f a - weightedFluct526 P G r f a| ≤
      r ^ ((d : ℝ) / 2) * (∫ x, |f x| * |F a (r • x) - G a (r • x)|) +
        r ^ ((d : ℝ) / 2) * (2 * c * ∫ x, |f x|) := by
  have hED : ∀ z, |∫ a', F a' z ∂P - ∫ a', G a' z ∂P| ≤ 2 * c := fun z => by
    rw [← integral_sub (integrable_apply_526 hFm hF z) (integrable_apply_526 hGm hG z)]
    exact abs_integral_le_integral_abs.trans
      ((hD z).integrable_and_integral_le hs fun _ => abs_nonneg _).2
  have hR0 : 0 ≤ r ^ ((d : ℝ) / 2) := Real.rpow_nonneg hr _
  have hdiff : Integrable fun x => |f x| * |F a (r • x) - G a (r • x)| := by
    refine hf.abs.mul_bdd ?_ (c := 2 * M) (Eventually.of_forall fun x => ?_)
    · exact (((hFm.comp (measurable_const.prodMk (measurable_const_smul r))).sub
        (hGm.comp (measurable_const.prodMk (measurable_const_smul r)))).abs).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      linarith [abs_sub (F a (r • x)) (G a (r • x)), hF a (r • x), hG a (r • x)]
  unfold weightedFluct526
  rw [← mul_sub, abs_mul, abs_of_nonneg hR0, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hR0
  rw [← integral_sub (integrable_mul_centered526 hFm hF hf r a)
    (integrable_mul_centered526 hGm hG hf r a)]
  calc |∫ x, (f x * centered526 P F a (r • x) - f x * centered526 P G a (r • x))|
      ≤ ∫ x, |f x * centered526 P F a (r • x) - f x * centered526 P G a (r • x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (|f x| * |F a (r • x) - G a (r • x)| + |f x| * (2 * c)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (hdiff.add (hf.abs.mul_const _)) (Eventually.of_forall fun x => ?_)
        have e : f x * centered526 P F a (r • x) - f x * centered526 P G a (r • x) =
            f x * ((F a (r • x) - G a (r • x)) -
              (∫ a', F a' (r • x) ∂P - ∫ a', G a' (r • x) ∂P)) := by
          unfold centered526; ring
        show |f x * centered526 P F a (r • x) - f x * centered526 P G a (r • x)| ≤
          |f x| * |F a (r • x) - G a (r • x)| + |f x| * (2 * c)
        rw [e, abs_mul, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        linarith [abs_sub (F a (r • x) - G a (r • x))
          (∫ a', F a' (r • x) ∂P - ∫ a', G a' (r • x) ∂P), hED (r • x)]
    _ = (∫ x, |f x| * |F a (r • x) - G a (r • x)|) + 2 * c * ∫ x, |f x| := by
        rw [integral_add hdiff (hf.abs.mul_const _), integral_mul_const]
        ring

/-- **Step 1 of the proof of Theorem 5.26**: if the localized fluctuations converge in law
jointly over a finite family `k` and (5.85) holds at every center with `r^{d/2} c(r) → 0`, then
the original fluctuations converge in law to the same limit. -/
theorem tendstoInDistribution_of_localization_526 {κ Ω' : Type*} [Fintype κ]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {F G : ℝ → κ → Ω → Vec d → ℝ} {M s : ℝ} {c : ℝ → κ → ℝ} (hs : 1 ≤ s)
    (hFm : ∀ r k, Measurable fun p : Ω × Vec d => F r k p.1 p.2)
    (hGm : ∀ r k, Measurable fun p : Ω × Vec d => G r k p.1 p.2)
    (hF : ∀ r k a z, |F r k a z| ≤ M) (hG : ∀ r k a z, |G r k a z| ≤ M)
    (hD : ∀ᶠ r in atTop, ∀ k z, OsBound P (fun a => |F r k a z - G r k a z|) s (c r k))
    (hc : ∀ k, Tendsto (fun r => r ^ ((d : ℝ) / 2) * c r k) atTop (𝓝 0))
    {f : κ → Vec d → ℝ} (hfm : ∀ k, Measurable (f k)) (hf : ∀ k, Integrable (f k))
    (hf0 : ∀ k, 0 < ∫ x, |f k x|) {Z : Ω' → κ → ℝ}
    (hlim : TendstoInDistribution (fun r a k => weightedFluct526 P (G r k) r (f k) a) atTop Z
      (fun _ => P) P') :
    TendstoInDistribution (fun r a k => weightedFluct526 P (F r k) r (f k) a) atTop Z
      (fun _ => P) P' := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z hlim ?_ fun r =>
    (Measurable.of_eval fun k =>
      measurable_weightedFluct526 (P := P) (hFm r k) (hfm k) r).aemeasurable
  refine tendstoInMeasure_pi_526 fun k => ?_
  set A : ℝ := ∫ x, |f k x| with hA
  refine tendstoInMeasure_of_osBound_526 (s := s) (by linarith)
    (Y := fun r a => r ^ ((d : ℝ) / 2) * ∫ x, |f k x| * |F r k a (r • x) - G r k a (r • x)|)
    (θ := fun r => lemmaA4Const s * A * (r ^ ((d : ℝ) / 2) * c r k))
    (b := fun r => 2 * A * (r ^ ((d : ℝ) / 2) * c r k)) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 0, hD] with r hr hDr
    intro a
    have h := abs_weightedFluct526_sub_le hs (hFm r k) (hGm r k) (hF r k) (hG r k)
      (fun z => hDr k z) (hf k) hr a
    have e : r ^ ((d : ℝ) / 2) * (2 * c r k * ∫ x, |f k x|) =
        2 * A * (r ^ ((d : ℝ) / 2) * c r k) := by rw [hA]; ring
    rw [e] at h
    simpa only [Pi.sub_apply] using h
  · filter_upwards [eventually_gt_atTop 0, hD] with r hr hDr
    have hX : Measurable (uncurry fun (x : Vec d) (a : Ω) =>
        |F r k a (r • x) - G r k a (r • x)|) := by
      have hsm : Measurable fun p : Vec d × Ω => (p.2, r • p.1) :=
        measurable_snd.prodMk ((measurable_const_smul r).comp measurable_fst)
      exact (((hFm r k).comp hsm).sub ((hGm r k).comp hsm)).abs
    have hc0 : 0 < c r k := (hDr k 0).2.2.1
    have h := osBound_integral_mul_lemma536 (P := P) (G := fun x => |f k x|) (hfm k).abs
      (fun x => abs_nonneg _) (hf k).abs (hf0 k) hX (fun x a => abs_nonneg _) hc0
      (fun x => hDr k (r • x))
    have h2 := h.const_mul (Real.rpow_pos_of_pos hr ((d : ℝ) / 2))
    have e : r ^ ((d : ℝ) / 2) * (lemmaA4Const s * (c r k * ∫ x, |f k x|)) =
        lemmaA4Const s * A * (r ^ ((d : ℝ) / 2) * c r k) := by rw [hA]; ring
    rw [e] at h2
    exact h2
  · simpa using (hc k).const_mul (lemmaA4Const s * A)
  · simpa using (hc k).const_mul (2 * A)

end Fluct

/-! ## Step 2: the Cramér–Wold lemma along `r → ∞` and the polarization -/

/-- **Lemma 5.2 (1) along a countably generated filter**, for finite vectors: if every linear
combination converges in law, the vector does. -/
theorem tendstoInDistribution_pi_of_forall_sum_526 {ι κ Ω Ω' : Type*} [Fintype κ]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {l : Filter ι} [l.IsCountablyGenerated]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ι → Ω → κ → ℝ} {Z : Ω' → κ → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    (hZ : AEMeasurable Z P')
    (h : ∀ t : κ → ℝ, TendstoInDistribution (fun i ω => ∑ k, t k * X i ω k) l
      (fun ω => ∑ k, t k * Z ω k) (fun _ => P) P') :
    TendstoInDistribution X l Z (fun _ => P) P' := by
  set e := EuclideanSpace.equiv κ ℝ with he
  have hinner : ∀ (x : κ → ℝ) (t : EuclideanSpace ℝ κ),
      inner ℝ (e.symm x) t = ∑ k, e t k * x k := by
    intro x t
    simp [he, PiLp.inner_apply, mul_comm]
  have hY : ∀ i, AEMeasurable (fun ω => e.symm (X i ω)) P := fun i =>
    e.symm.continuous.measurable.comp_aemeasurable (hX i)
  have hY' : AEMeasurable (fun ω => e.symm (Z ω)) P' :=
    e.symm.continuous.measurable.comp_aemeasurable hZ
  have hE : TendstoInDistribution (fun i ω => e.symm (X i ω)) l (fun ω => e.symm (Z ω))
      (fun _ => P) P' := by
    refine ⟨hY, hY', ?_⟩
    refine tendsto_iff_seq_tendsto.2 fun u hu => ?_
    have hseq : TendstoInDistribution (fun n ω => e.symm (X (u n) ω)) atTop
        (fun ω => e.symm (Z ω)) (fun _ => P) P' := by
      refine (tendstoInDistribution_iff_tendstoInDistribution_inner hY'
        fun n => hY (u n)).2 fun t => ?_
      have ht := h (e t)
      have hs : TendstoInDistribution (fun n ω => ∑ k, e t k * X (u n) ω k) atTop
          (fun ω => ∑ k, e t k * Z ω k) (fun _ => P) P' :=
        ⟨fun n => ht.forall_aemeasurable (u n), ht.aemeasurable_limit,
          (tendsto_iff_seq_tendsto.1 ht.tendsto) u hu⟩
      have hfX : (fun n ω => inner ℝ (e.symm (X (u n) ω)) t) =
          fun n ω => ∑ k, e t k * X (u n) ω k := funext fun n => funext fun ω => hinner _ _
      have hfZ : (fun ω => inner ℝ (e.symm (Z ω)) t) = fun ω => ∑ k, e t k * Z ω k :=
        funext fun ω => hinner _ _
      rw [← hfX, ← hfZ] at hs
      exact hs
    exact hseq.tendsto
  have h2 := hE.continuous_comp e.continuous
  have hXe : (fun i => e ∘ fun ω => e.symm (X i ω)) = X := by
    funext i ω
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hZe : (e ∘ fun ω => e.symm (Z ω)) = Z := by
    funext ω
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hXe, hZe] at h2
  exact h2

section Polarization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The polarization of step 2**: if `H_k = Σ_b c_{kb} J_b` (the quadratic form
`(p_k, q_k) ↦ J₁^{(δ)}(·, p_k, q_k)` in terms of its entries), then
`Σ_k t_k fluct(H_k, f_k) = Σ_b fluct(J_b, Σ_k t_k c_{kb} f_k)`. -/
theorem sum_mul_weightedFluct526_eq {κ β : Type*} [Fintype κ] [Fintype β]
    {H : κ → Ω → Vec d → ℝ} {J : β → Ω → Vec d → ℝ} {c : κ → β → ℝ} {M : ℝ}
    (hJm : ∀ b, Measurable fun p : Ω × Vec d => J b p.1 p.2) (hJ : ∀ b a z, |J b a z| ≤ M)
    (hH : ∀ k a z, H k a z = ∑ b, c k b * J b a z)
    {f : κ → Vec d → ℝ} (hf : ∀ k, Integrable (f k)) (t : κ → ℝ) (r : ℝ) (a : Ω) :
    ∑ k, t k * weightedFluct526 P (H k) r (f k) a =
      ∑ b, weightedFluct526 P (J b) r (fun x => ∑ k, t k * c k b * f k x) a := by
  have hA : ∀ k z, centered526 P (H k) a z = ∑ b, c k b * centered526 P (J b) a z := by
    intro k z
    unfold centered526
    simp only [hH]
    rw [integral_finsetSum _ fun b _ => (integrable_apply_526 (hJm b) (hJ b) z).const_mul _]
    simp only [integral_const_mul, mul_sub, Finset.sum_sub_distrib]
  have hI : ∀ k b, Integrable fun x => f k x * centered526 P (J b) a (r • x) := fun k b =>
    integrable_mul_centered526 (hJm b) (hJ b) (hf k) r a
  have hL : ∀ k, ∫ x, f k x * centered526 P (H k) a (r • x) =
      ∑ b, c k b * ∫ x, f k x * centered526 P (J b) a (r • x) := by
    intro k
    calc ∫ x, f k x * centered526 P (H k) a (r • x)
        = ∫ x, ∑ b, c k b * (f k x * centered526 P (J b) a (r • x)) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [hA, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b, ∫ x, c k b * (f k x * centered526 P (J b) a (r • x)) :=
          integral_finsetSum _ fun b _ => (hI k b).const_mul _
      _ = ∑ b, c k b * ∫ x, f k x * centered526 P (J b) a (r • x) := by
          simp only [integral_const_mul]
  have hR : ∀ b, ∫ x, (∑ k, t k * c k b * f k x) * centered526 P (J b) a (r • x) =
      ∑ k, t k * c k b * ∫ x, f k x * centered526 P (J b) a (r • x) := by
    intro b
    calc ∫ x, (∑ k, t k * c k b * f k x) * centered526 P (J b) a (r • x)
        = ∫ x, ∑ k, t k * c k b * (f k x * centered526 P (J b) a (r • x)) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, ∫ x, t k * c k b * (f k x * centered526 P (J b) a (r • x)) :=
          integral_finsetSum _ fun k _ => (hI k b).const_mul _
      _ = ∑ k, t k * c k b * ∫ x, f k x * centered526 P (J b) a (r • x) := by
          simp only [integral_const_mul]
  unfold weightedFluct526
  simp only [hL, hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

/-- ROUTE DEVIATION (erratum E-5.26-S2): Theorem 5.26, step 2 (AKM 14565-14583). The print reduces
the joint convergence to one weight `f` ((5.119)), which covers only combinations with one `f` or
one `(p, q)`; the approved replacement reduces to the vector weights `(F_b)_b`.

**Step 2 of the proof of Theorem 5.26**: for fields `H_r^k = Σ_b c_{kb} J_r^b` (the quadratic forms
at `(p_k, q_k)` in terms of their entries), the vector `(fluct(H_r^k, f_k))_k` converges in law to
`Z` as soon as, for every `t`, the sum `Σ_b fluct(J_r^b, F_b^t)` with the vector weight
`F_b^t = Σ_k t_k c_{kb} f_k` converges in law to `Σ_k t_k Z_k`. -/
theorem tendstoInDistribution_of_entryWeights_526 {κ β Ω' : Type*} [Fintype κ] [Fintype β]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {H : ℝ → κ → Ω → Vec d → ℝ} {J : ℝ → β → Ω → Vec d → ℝ} {c : κ → β → ℝ} {M : ℝ}
    (hJm : ∀ r b, Measurable fun p : Ω × Vec d => J r b p.1 p.2)
    (hJ : ∀ r b a z, |J r b a z| ≤ M) (hH : ∀ r k a z, H r k a z = ∑ b, c k b * J r b a z)
    {f : κ → Vec d → ℝ} (hfm : ∀ k, Measurable (f k)) (hf : ∀ k, Integrable (f k))
    {Z : Ω' → κ → ℝ} (hZ : AEMeasurable Z P')
    (hT : ∀ t : κ → ℝ, TendstoInDistribution
      (fun r a => ∑ b, weightedFluct526 P (J r b) r (fun x => ∑ k, t k * c k b * f k x) a)
      atTop (fun ω => ∑ k, t k * Z ω k) (fun _ => P) P') :
    TendstoInDistribution (fun r a k => weightedFluct526 P (H r k) r (f k) a) atTop Z
      (fun _ => P) P' := by
  have hHm : ∀ r k, Measurable fun p : Ω × Vec d => H r k p.1 p.2 := by
    intro r k
    have e : (fun p : Ω × Vec d => H r k p.1 p.2) =
        fun p => ∑ b, c k b * J r b p.1 p.2 := funext fun p => hH r k p.1 p.2
    rw [e]
    exact Finset.measurable_sum _ fun b _ => (hJm r b).const_mul _
  refine tendstoInDistribution_pi_of_forall_sum_526 (fun r => (Measurable.of_eval fun k =>
    measurable_weightedFluct526 (P := P) (hHm r k) (hfm k) r).aemeasurable) hZ fun t => ?_
  have e : (fun r a => ∑ k, t k * weightedFluct526 P (H r k) r (f k) a) =
      fun r a => ∑ b, weightedFluct526 P (J r b) r (fun x => ∑ k, t k * c k b * f k x) a :=
    funext fun r => funext fun a =>
      sum_mul_weightedFluct526_eq (hJm r) (hJ r) (hH r) hf t r a
  rw [e]
  exact hT t

end Polarization

end QSH
