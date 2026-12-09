import QuantitativeStochasticHomogenization.AppB.HalfBallH2
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoliBoundary
import PDEFoundation.Sobolev.Trace.Model.ExtTranslate

/-!
# Lemma 3.30, first step: zero data on the flat part and the Caccioppoli estimate

Armstrong–Kuusi–Mourrat, Section 3.5, the proof of Lemma 3.30. With `H_e = {x · e > 0}`,
`E_r = B_r ∩ H_e` and `E⁰_r = B_r ∩ ∂H_e`, a solution `u` of (3.121) vanishes on `E⁰_R`; here
this is said by extension by zero: `1_{H_e} u` and `1_{H_e} ∇u` form a weak (function,
gradient) pair in `B_R`.

* `h01_halfBall_cutoff_of_zeroExtension`: the zero extension condition gives `η u ∈ H¹₀(E_R)` for
  every smooth `η` with compact support in `B_R` (the cutoff form of `u = 0` on `E⁰_R` used in
  `AppB/HalfBallH2`).
* `halfBall_caccioppoli`: the Caccioppoli estimate of the printed proof ("cf. Lemma C.8"): for
  `r ∈ (0, R]` and `σ ∈ [½, 1)`, `‖∇u‖_{L̲²(E_{σr})} ≤ C ((1 - σ) r)⁻¹ ‖u‖_{L̲²(E_r)}` with
  `C(d, Λ)`, for any coefficient field `a`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- For `f ∈ L²(ℝ^d)` and translations `y_n → 0`, `∫_S (f(x + y_n) - f(x))² → 0`. -/
private theorem tendsto_setIntegral_sq_translate {f : Vec d → ℝ} (hf : MemLp f 2 volume)
    (S : Set (Vec d)) {y : ℕ → Vec d} (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in S, (f (x + y n) - f x) ^ 2) atTop (𝓝 0) := by
  have hf' : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    ((PDE.TraceLane.tendsto_lintegral_translate volume one_le_two hf').comp hy))
  rw [ENNReal.toReal_zero] at h
  have hD : ∀ n, MemLp (fun x => f (x + y n) - f x) 2 volume := fun n =>
    (hf.comp_measurePreserving (measurePreserving_add_right volume (y n))).sub hf
  refine squeeze_zero (fun n => setIntegral_nonneg_of_ae (Eventually.of_forall fun x =>
    sq_nonneg _)) (fun n => ?_) h
  refine (setIntegral_le_integral (hD n).integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _)).trans (le_of_eq ?_)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    (hD n).integrable_sq.aestronglyMeasurable]
  simp only [Function.comp]
  congr 1
  exact lintegral_congr fun z => by rw [Real.rpow_two, sq_abs]

/-- **The zero boundary condition on the flat part, in cutoff form.** Let `E_R = B_R ∩ H_e`,
`H_e = {x · e > 0}`, and let `u ∈ L²(E_R)` with `g ∈ L²(E_R)` be such that the zero extensions
`1_{H_e} u`, `1_{H_e} g` form a weak (function, gradient) pair in `B_R` (this is `u = 0` on
`E⁰_R = B_R ∩ ∂H_e`). Then `η u ∈ H¹₀(E_R)`, with gradient `η g + u ∇η`, for every smooth `η` with
compact support in `B_R`. The proof shifts `η 1_{H_e} u ∈ H¹₀(B_R)` inward along `e` (its support
then lies at positive distance from `∂E_R`) and lets the shift tend to zero, by the continuity of
translations in `L²`. -/
theorem h01_halfBall_cutoff_of_zeroExtension {e : Vec d} (he : e ≠ 0) {R : ℝ} (hR : 0 < R)
    {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : MemLp u 2 (volume.restrict (ball 0 R ∩ {x | 0 < dot x e})))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R ∩ {x | 0 < dot x e})))
    (hext : HasWeakGradient (ball 0 R) ({x | 0 < dot x e}.indicator u)
      ({x | 0 < dot x e}.indicator g))
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηB : tsupport η ⊆ ball 0 R) :
    H01 (ball 0 R ∩ {x | 0 < dot x e}) (fun x => η x * u x)
      (fun x => η x • g x + u x • gradient η x) := by
  classical
  set B : Set (Vec d) := ball 0 R with hBdef
  set H : Set (Vec d) := {x | 0 < dot x e} with hHdef
  have hBo : IsOpen B := (isOpenBoundedConvexDomain_ball 0 hR).1
  have hHc : Continuous fun x : Vec d => dot x e := by unfold dot; fun_prop
  have hHo : IsOpen H := isOpen_lt continuous_const hHc
  have hEo : IsOpen (B ∩ H) := hBo.inter hHo
  have hEm : MeasurableSet (B ∩ H) := hEo.measurableSet
  have hBt : volume B ≠ ⊤ := by
    rw [hBdef, ball_eq_euclideanBall 0 hR]
    exact PDE.volume_euclideanBall_ne_top 0 hR.le
  have hEt : volume (B ∩ H) ≠ ⊤ := ne_top_of_le_ne_top hBt (measure_mono inter_subset_left)
  have hee : 0 < dot e e := by
    have h0 : dot e e ≠ 0 := fun h => he (_root_.Homogenization.vecNormSq_eq_zero h)
    exact lt_of_le_of_ne (euclideanSq_nonneg e) (Ne.symm h0)
  -- the zero extension `w = 1_H u` and its gradient `G = 1_H g` on `B`
  set w : Vec d → ℝ := H.indicator u with hwdef
  set G : Vec d → Vec d := H.indicator g with hGdef
  have hrestr : (volume.restrict B).restrict H = volume.restrict (B ∩ H) := by
    rw [Measure.restrict_restrict hHo.measurableSet, inter_comm]
  have hw : MemLp w 2 (volume.restrict B) :=
    (memLp_indicator_iff_restrict hHo.measurableSet).2 (hrestr ▸ hu)
  have hGi : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict B) := fun i => by
    have e1 : (fun x => G x i) = H.indicator (fun x => g x i) := by
      funext x
      by_cases hx : x ∈ H <;> simp [hGdef, hx]
    rw [e1]
    exact (memLp_indicator_iff_restrict hHo.measurableSet).2 (hrestr ▸ hg i)
  have hf := h01_cutoff_mul_of_isOpen hBo hw hGi hext hη hηc hηB
  set f : Vec d → ℝ := fun x => η x * w x with hfdef
  set F : Vec d → Vec d := fun x => η x • G x + w x • gradient η x with hFdef
  -- `f` and `F` vanish outside `supp η ∩ H`
  have hgradη : ∀ x, x ∉ tsupport η → gradient η x = 0 := fun x hx => by
    funext i
    simp [gradient, coordinateDerivative, fderiv_of_notMem_tsupport ℝ hx]
  have hηz : ∀ x, x ∉ tsupport η → η x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hf0 : ∀ x, x ∉ tsupport η ∨ x ∉ H → f x = 0 := by
    rintro x (hx | hx)
    · simp [hfdef, hηz x hx]
    · simp [hfdef, hwdef, hx]
  have hF0 : ∀ x, x ∉ tsupport η ∨ x ∉ H → F x = 0 := by
    rintro x (hx | hx)
    · simp [hFdef, hηz x hx, hgradη x hx]
    · simp [hFdef, hwdef, hGdef, hx]
  have hηB' : ∀ x, x ∉ B → x ∉ tsupport η := fun x hx h => hx (hηB h)
  -- `f` and the components of `F` are in `L²(ℝ^d)`
  have hfg : MemLp f 2 volume := by
    have e1 : f = B.indicator f := by
      funext x
      by_cases hx : x ∈ B
      · simp [hx]
      · simp [hx, hf0 x (Or.inl (hηB' x hx))]
    rw [e1]
    exact (memLp_indicator_iff_restrict hBo.measurableSet).2 hf.1
  have hFg : ∀ i, MemLp (fun x => F x i) 2 volume := fun i => by
    have e1 : (fun x => F x i) = B.indicator (fun x => F x i) := by
      funext x
      by_cases hx : x ∈ B
      · simp [hx]
      · simp [hx, hF0 x (Or.inl (hηB' x hx))]
    rw [e1]
    exact (memLp_indicator_iff_restrict hBo.measurableSet).2 (hf.2.1.eval i)
  -- a margin `δ`: `z + v ∈ B` for `z ∈ supp η` and `|v| < δ`
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ > 0, ∀ z ∈ tsupport η, ∀ v : Vec d, euclideanNorm v < δ →
      z + v ∈ B := by
    rcases (tsupport η).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by simp [h] at hz⟩
    obtain ⟨z0, hz0, hmax⟩ :=
      hηc.isCompact.exists_isMaxOn h continuous_euclideanNorm_vec.continuousOn
    have hz0B : euclideanNorm z0 < R := by
      have h1 : euclideanNorm (z0 - 0) < R := hηB hz0
      rwa [sub_zero] at h1
    refine ⟨R - euclideanNorm z0, by linarith, fun z hz v hv => ?_⟩
    have h1 := euclideanNorm_add_le' z v
    have h2 : euclideanNorm z ≤ euclideanNorm z0 := hmax hz
    show euclideanNorm (z + v - 0) < R
    rw [sub_zero]
    linarith
  -- the inward shifts `t_n e`, `t_n → 0`
  have hne : 0 ≤ euclideanNorm e := Real.sqrt_nonneg _
  set t : ℕ → ℝ := fun n => δ / ((n + 2) * (euclideanNorm e + 1)) with htdef
  have ht0 : ∀ n, 0 < t n := fun n => by simp only [htdef]; positivity
  have hte : ∀ n, euclideanNorm (t n • e) < δ := fun n => by
    rw [euclideanNorm_smul_of_zero_le _ (ht0 n).le]
    have h1 : t n * (euclideanNorm e + 1) ≤ δ / 2 := by
      simp only [htdef]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith [mul_le_mul_of_nonneg_left this
        (mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ euclideanNorm e + 1))]
    nlinarith [ht0 n]
  have htlim : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) * (euclideanNorm e + 1)) atTop atTop :=
      Tendsto.atTop_mul_const (by linarith) (tendsto_atTop_add_const_right _ _
        tendsto_natCast_atTop_atTop)
    exact h1.const_div_atTop δ
  set y : ℕ → Vec d := fun n => -(t n • e) with hydef
  have hy : Tendsto y atTop (𝓝 0) := by
    have h1 := (htlim.smul_const e).neg
    simpa [hydef] using h1
  -- each shift is in `H¹₀(E_R)`
  have hH : ∀ n, H01 (B ∩ H) (fun x => f (x + y n)) (fun x => F (x + y n)) := by
    intro n
    set Q : Set (Vec d) := {x | x + y n ∈ B} with hQdef
    have hQo : IsOpen Q := hBo.preimage (continuous_id.add continuous_const)
    have hQB : {x | x - y n ∈ Q} = B := by
      ext x
      simp [hQdef]
    have h1 : H01 Q (fun x => f (x + y n)) (fun x => F (x + y n)) :=
      H01.comp_add_of_isOpen hQo (y n) (hQB ▸ hf)
    set K0 : Set (Vec d) := tsupport η ∩ {x | 0 ≤ dot x e} with hK0def
    have hK0 : IsCompact K0 := hηc.isCompact.inter_right (isClosed_le continuous_const hHc)
    have hK : IsCompact ((fun z => z - y n) '' K0) :=
      hK0.image (continuous_id.sub continuous_const)
    have hsh : ∀ z, z - y n = z + t n • e := fun z => by simp [hydef, sub_eq_add_neg]
    refine H01.of_forall_notMem_eq_zero hQo hEo hK ?_ ?_ ?_ ?_ h1
    · rintro _ ⟨z, hz, rfl⟩
      show z - y n + y n ∈ B
      rw [sub_add_cancel]
      exact hηB hz.1
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, ?_⟩
      · show z - y n ∈ B
        rw [hsh]
        exact hδB z hz.1 _ (hte n)
      · show 0 < dot (z - y n) e
        rw [hsh]
        have hz2 : 0 ≤ dot z e := hz.2
        have e1 : dot (z + t n • e) e = dot z e + t n * dot e e := by
          simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        rw [e1]
        nlinarith [ht0 n]
    · intro x hx
      apply hf0
      by_contra hc
      simp only [not_or, not_not] at hc
      exact hx ⟨x + y n, ⟨hc.1, (show 0 < dot (x + y n) e from hc.2).le⟩, by simp⟩
    · intro x hx
      apply hF0
      by_contra hc
      simp only [not_or, not_not] at hc
      exact hx ⟨x + y n, ⟨hc.1, (show 0 < dot (x + y n) e from hc.2).le⟩, by simp⟩
  -- on `E_R` the zero extensions are `u` and `g`
  have hu0 : ∀ x ∈ B ∩ H, f x = η x * u x := fun x hx => by
    simp [hfdef, hwdef, indicator_of_mem hx.2]
  have hg0 : ∀ x ∈ B ∩ H, F x = η x • g x + u x • gradient η x := fun x hx => by
    simp [hFdef, hwdef, hGdef, indicator_of_mem hx.2]
  have hres : volume.restrict (B ∩ H) ≤ volume.restrict B :=
    Measure.restrict_mono inter_subset_left le_rfl
  refine H01_of_tendsto_L2 hEt hH ?_ ?_ ?_ ?_
  · exact (hf.1.mono_measure hres).ae_eq ((ae_restrict_iff' hEm).2 (Eventually.of_forall hu0))
  · exact (hf.2.1.mono_measure hres).ae_eq ((ae_restrict_iff' hEm).2 (Eventually.of_forall hg0))
  · refine (tendsto_setIntegral_sq_translate hfg (B ∩ H) hy).congr' (Eventually.of_forall
      fun n => ?_)
    exact setIntegral_congr_fun hEm fun x hx => by simp only [hu0 x hx]
  · have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      tendsto_setIntegral_sq_translate (hFg i) (B ∩ H) hy
    simp only [Finset.sum_const_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun n => ?_)
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable
        (fun x => (F (x + y n) i - F x i) ^ 2) (volume.restrict (B ∩ H)) := fun i _ =>
      ((((hFg i).comp_measurePreserving (measurePreserving_add_right volume (y n))).sub
        (hFg i)).integrable_sq).restrict
    show ∑ i, ∫ x in B ∩ H, (F (x + y n) i - F x i) ^ 2 = _
    rw [← integral_finsetSum _ hint]
    refine setIntegral_congr_fun hEm fun x hx => ?_
    simp only [euclideanSq, dot, hg0 x hx, Pi.sub_apply, sq]

/-- `B_{ρ/2}((ρ/2) e) ⊆ E_ρ = B_ρ ∩ H_e` for a unit vector `e`. -/
private theorem ball_subset_halfBall {e : Vec d} (he : euclideanNorm e = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ball ((ρ / 2) • e) (ρ / 2) ⊆ ball 0 ρ ∩ {x | 0 < dot x e} := by
  intro x hx
  have hx' : euclideanNorm (x - (ρ / 2) • e) < ρ / 2 := hx
  have hee : dot e e = 1 := by
    have h1 : euclideanSq e = euclideanNorm e ^ 2 := (Real.sq_sqrt (euclideanSq_nonneg e)).symm
    rw [he, one_pow] at h1
    exact h1
  set a : Vec d := x - (ρ / 2) • e with hadef
  have hxa : x = a + (ρ / 2) • e := by rw [hadef, sub_add_cancel]
  refine ⟨?_, ?_⟩
  · show euclideanNorm (x - 0) < ρ
    rw [sub_zero, hxa]
    have h1 := euclideanNorm_add_le' a ((ρ / 2) • e)
    rw [euclideanNorm_smul_of_zero_le _ (by positivity), he] at h1
    linarith
  · show 0 < dot x e
    -- `0 ≤ |a + (ρ/2) e|² = |a|² + ρ a·e + ρ²/4` and `|a|² < ρ²/4`
    have h0 := euclideanSq_nonneg (a + (ρ / 2) • e)
    have ha2 : euclideanSq a < (ρ / 2) ^ 2 := by
      have h1 : euclideanSq a = euclideanNorm a ^ 2 := (Real.sq_sqrt (euclideanSq_nonneg a)).symm
      rw [h1]
      exact pow_lt_pow_left₀ hx' (Real.sqrt_nonneg _) two_ne_zero
    have hae : dot a e = dot e a := by simp only [dot, mul_comm]
    have e1 : euclideanSq (a + (ρ / 2) • e) = euclideanSq a + ρ * dot a e + (ρ / 2) ^ 2 := by
      simp only [euclideanSq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hee ⊢
      have : ∑ i, (a i + ρ / 2 * e i) * (a i + ρ / 2 * e i) = ∑ i, a i * a i +
          ρ * ∑ i, a i * e i + (ρ / 2) ^ 2 * ∑ i, e i * e i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hee, mul_one]
    have e2 : dot x e = dot a e + ρ / 2 := by
      rw [hxa]
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hee ⊢
      rw [show ∑ i, (a i + ρ / 2 * e i) * e i = ∑ i, a i * e i + ρ / 2 * ∑ i, e i * e i by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring, hee, mul_one]
    rw [e1] at h0
    rw [e2]
    nlinarith

/-- `|B_ρ(z)| = ρ^d |B_1|`, in real form. -/
private theorem volume_real_ball_halfBall (z : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (ball z ρ) = ρ ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := by
  rw [measureReal_def, volume_ball_eq_unit z hρ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- **The Caccioppoli estimate at the flat part** (proof of Lemma 3.30, "cf. Lemma C.8").
There is `C(d, Λ) < ∞` such that, if `u ∈ H¹(E_R)` solves `-∇·(a∇u) = 0` in `E_R = B_R ∩ H_e`
and `u = 0` on `E⁰_R` (the zero extensions of `u` and `∇u` form a weak pair in `B_R`), then for
`r ∈ (0, R]` and `σ ∈ [½, 1)`, `‖∇u‖_{L̲²(E_{σr})} ≤ C ((1 - σ) r)⁻¹ ‖u‖_{L̲²(E_r)}`. It is
`caccioppoli_of_cutoff` with the test function `φ² u ∈ H¹₀(E_r)`
(`h01_halfBall_cutoff_of_zeroExtension`), `φ` a cutoff between `B_{σr}` and `B_r`. -/
theorem halfBall_caccioppoli {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (e : Vec d), euclideanNorm e = 1 →
      ∀ (R : ℝ) (u : Vec d → ℝ) (g : Vec d → Vec d),
      MemLp u 2 (volume.restrict (ball 0 R ∩ {x | 0 < dot x e})) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R ∩ {x | 0 < dot x e}))) →
      HasWeakGradient (ball 0 R ∩ {x | 0 < dot x e}) u g →
      HasWeakDivergence (ball 0 R ∩ {x | 0 < dot x e}) (fun x => (a x).mulVec (g x))
        (fun _ => 0) →
      HasWeakGradient (ball 0 R) ({x | 0 < dot x e}.indicator u)
        ({x | 0 < dot x e}.indicator g) →
      ∀ r σ : ℝ, 0 < r → r ≤ R → 1 / 2 ≤ σ → σ < 1 →
        vectorRms volume (ball 0 (σ * r) ∩ {x | 0 < dot x e}) g ≤
          C * ((1 - σ) * r)⁻¹ * scalarRms volume (ball 0 r ∩ {x | 0 < dot x e}) u := by
  set ω : ℝ := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  set M : ℝ := 2 * (2 * (2 * ω ^ (-(1 : ℝ) / d)) + 256 * d + 2 * d ^ 2 + 16384 * Λ) with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; have := Real.rpow_nonneg hω.le (-(1 : ℝ) / d); positivity
  refine ⟨Real.sqrt (4 ^ d * M), Real.sqrt_nonneg _, ?_⟩
  intro a e he R u g hu hg hw hdiv hext r σ hr hrR hσ hσ1
  have he0 : e ≠ 0 := fun h => by
    rw [h] at he
    simp [euclideanNorm, euclideanSq, dot] at he
  have hd : d ≠ 0 := fun h => by
    subst h
    exact he0 (funext fun i => i.elim0)
  set H : Set (Vec d) := {x | 0 < dot x e} with hHdef
  set V : Set (Vec d) := ball 0 r ∩ H with hVdef
  set W : Set (Vec d) := ball 0 (σ * r) ∩ H with hWdef
  have hσr : 0 < σ * r := by nlinarith
  have hr' : 0 < (1 - σ) * r := by nlinarith
  have hHc : Continuous fun x : Vec d => dot x e := by unfold dot; fun_prop
  have hHo : IsOpen H := isOpen_lt continuous_const hHc
  have hrB : ball (0 : Vec d) r ⊆ ball 0 R := fun x hx => by
    have h1 : euclideanNorm (x - 0) < r := hx
    show euclideanNorm (x - 0) < R
    linarith
  have hσB : ball (0 : Vec d) (σ * r) ⊆ ball 0 r := fun x hx => by
    have h1 : euclideanNorm (x - 0) < σ * r := hx
    show euclideanNorm (x - 0) < r
    nlinarith
  have hVo : IsOpen V := (isOpenBoundedConvexDomain_ball 0 hr).1.inter hHo
  have hWm : MeasurableSet W :=
    ((isOpenBoundedConvexDomain_ball 0 hσr).1.inter hHo).measurableSet
  have hVE : V ⊆ ball 0 R ∩ H := inter_subset_inter_left H hrB
  have hWV : W ⊆ V := inter_subset_inter_left H hσB
  have hres : volume.restrict V ≤ volume.restrict (ball 0 R ∩ H) := Measure.restrict_mono hVE le_rfl
  have hBr : volume (ball (0 : Vec d) r) ≠ ⊤ := by
    rw [ball_eq_euclideanBall 0 hr]
    exact PDE.volume_euclideanBall_ne_top 0 hr.le
  have hVt : volume V ≠ ⊤ := ne_top_of_le_ne_top hBr (measure_mono inter_subset_left)
  -- volumes: `(σr/2)^d ω ≤ |W|`, `(r/2)^d ω ≤ |V| ≤ r^d ω`
  have hWlow : (σ * r / 2) ^ d * ω ≤ volume.real W := by
    rw [← volume_real_ball_halfBall ((σ * r / 2) • e) (by positivity)]
    exact measureReal_mono (ball_subset_halfBall he hσr)
      (ne_top_of_le_ne_top hVt (measure_mono hWV))
  have hVlow : (r / 2) ^ d * ω ≤ volume.real V := by
    rw [← volume_real_ball_halfBall ((r / 2) • e) (by positivity)]
    exact measureReal_mono (ball_subset_halfBall he hr) hVt
  have hVup : volume.real V ≤ r ^ d * ω := by
    rw [← volume_real_ball_halfBall 0 hr]
    exact measureReal_mono inter_subset_left hBr
  have hWpos : 0 < volume.real W := lt_of_lt_of_le (by positivity) hWlow
  have hW0 : volume W ≠ 0 := fun h => by
    rw [measureReal_def, h, ENNReal.toReal_zero] at hWpos
    exact lt_irrefl 0 hWpos
  -- the cutoff `φ` between `B_{σr}` and `B_r`, and the test function `φ² u ∈ H¹₀(E_r)`
  have φ : PDE.QuantitativeSmoothCutoff (ball (0 : Vec d) (σ * r)) (ball (0 : Vec d) r)
      (32 / (r - σ * r)) := by
    have h := PDE.quantitativeBallCutoff (0 : Vec d) hσr.le (show σ * r < r by nlinarith)
    rw [← ball_eq_euclideanBall 0 hσr, ← ball_eq_euclideanBall 0 hr] at h
    exact h
  have hφd : Differentiable ℝ φ.toFun := φ.smooth.differentiable (by simp)
  have hθ := h01_halfBall_cutoff_of_zeroExtension he0 hr (hu.mono_measure hres)
    (fun i => (hg i).mono_measure hres) (hasWeakGradient_mono hrB hext)
    (φ.smooth.mul φ.smooth) φ.hasCompactSupport.mul_left
    ((tsupport_mul_subset_left).trans φ.tsupport_subset)
  set v := hθ.toH10Function with hvdef
  have hvfun : ∀ x, v.toH1Function x = φ.toFun x * (φ.toFun x * (u x - 0)) := fun x => by
    rw [hvdef, H01.toH10Function_apply, sub_zero]
    ring
  have hvgrad : ∀ x, v.toH1Function.grad x = φ.toFun x • (φ.toFun x • g x + (u x - 0) •
      PDE.classicalGradient φ.toFun x) + (φ.toFun x * (u x - 0)) •
        PDE.classicalGradient φ.toFun x := fun x => by
    rw [hvdef, H01.toH10Function_grad, TwoScale.gradient_mul_of_differentiable hφd hφd x,
      classicalGradient_eq_gradient, sub_zero]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hgradφ : ∀ x, PDE.vecEuclideanNorm (PDE.classicalGradient φ.toFun x) ≤
      64 / ((1 - σ) * r) := fun x => by
    refine (φ.gradient_bound x).trans ?_
    rw [show r - σ * r = (1 - σ) * r by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hr'.le
  have hdivV : HasWeakDivergence V (fun x => (a x).mulVec (g x) + (fun _ => (0 : Vec d)) x)
      (fun x => -(fun _ => (0 : ℝ)) x) := by
    simpa using hdiv.mono' hVE
  have h := caccioppoli_of_cutoff (f := fun _ => 0) (F := fun _ => 0) hΛ a hVo.measurableSet hVt
    hWm hWV hW0
    (hu.mono_measure hres) (fun i => (hg i).mono_measure hres) (hasWeakGradient_mono hVE hw)
    MemLp.zero (fun i => MemLp.zero) hdivV hr' φ.smooth φ.nonneg φ.le_one
    (fun x hx => φ.eq_one_on_inner x hx.1) hgradφ 0 v hvfun hvgrad
  rw [negativeSobolevOneNorm_zero_zero, add_zero,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h
  have hs0 := scalarRms_nonneg V (fun x => u x - 0)
  have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  simp only [sub_zero] at h'
  -- the constant: `|V|/|W| ≤ 4^d` and `(1 - σ) r |V|^{-1/d} ≤ 2 ω^{-1/d}`
  have hratio : volume.real V / volume.real W ≤ 4 ^ d := by
    rw [div_le_iff₀ hWpos]
    have h1 : (r / 4) ^ d ≤ (σ * r / 2) ^ d :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) d
    have h2 : (4 : ℝ) ^ d * (r / 4) ^ d = r ^ d := by rw [← mul_pow]; ring_nf
    calc volume.real V ≤ r ^ d * ω := hVup
      _ = 4 ^ d * ((r / 4) ^ d * ω) := by rw [← h2]; ring
      _ ≤ 4 ^ d * volume.real W := by
        gcongr
        exact (mul_le_mul_of_nonneg_right h1 hω.le).trans hWlow
  have hpow : (1 - σ) * r * (volume V).toReal ^ (-(1 : ℝ) / d) ≤ 2 * ω ^ (-(1 : ℝ) / d) := by
    have hz : -(1 : ℝ) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    have h1 : (volume V).toReal ^ (-(1 : ℝ) / d) ≤ ((r / 2) ^ d * ω) ^ (-(1 : ℝ) / d) := by
      rw [← measureReal_def]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hVlow hz
    have h2 : ((r / 2) ^ d * ω) ^ (-(1 : ℝ) / d) = (r / 2)⁻¹ * ω ^ (-(1 : ℝ) / d) := by
      rw [Real.mul_rpow (by positivity) hω.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (d : ℝ) * (-(1 : ℝ) / d) = -1 by field_simp, Real.rpow_neg_one]
    have h3 : (1 - σ) * r * (r / 2)⁻¹ ≤ 2 := by
      rw [show (1 - σ) * r * (r / 2)⁻¹ = 2 * (1 - σ) by field_simp]
      linarith
    have hω' : 0 ≤ ω ^ (-(1 : ℝ) / d) := Real.rpow_nonneg hω.le _
    calc (1 - σ) * r * (volume V).toReal ^ (-(1 : ℝ) / d)
        ≤ (1 - σ) * r * ((r / 2)⁻¹ * ω ^ (-(1 : ℝ) / d)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hr'.le
      _ = (1 - σ) * r * (r / 2)⁻¹ * ω ^ (-(1 : ℝ) / d) := by ring
      _ ≤ 2 * ω ^ (-(1 : ℝ) / d) := mul_le_mul_of_nonneg_right h3 hω'
  have hC : Real.sqrt (volume.real V / volume.real W * (2 * (2 * ((1 - σ) * r *
      (volume V).toReal ^ (-(1 : ℝ) / d)) + 256 * d + 2 * d ^ 2 + 16384 * Λ))) ≤
      Real.sqrt (4 ^ d * M) := by
    refine Real.sqrt_le_sqrt (mul_le_mul hratio ?_ (by positivity) (by positivity))
    rw [hMdef]
    linarith
  calc vectorRms volume W g
      ≤ Real.sqrt (volume.real V / volume.real W * (2 * (2 * ((1 - σ) * r *
          (volume V).toReal ^ (-(1 : ℝ) / d)) + 256 * d + 2 * d ^ 2 + 16384 * Λ))) *
          (((1 - σ) * r)⁻¹ * scalarRms volume V u) := h'
    _ ≤ Real.sqrt (4 ^ d * M) * (((1 - σ) * r)⁻¹ * scalarRms volume V u) :=
        mul_le_mul_of_nonneg_right hC
          (mul_nonneg (inv_nonneg.2 hr'.le) (scalarRms_nonneg _ _))
    _ = _ := by ring

end QSH
