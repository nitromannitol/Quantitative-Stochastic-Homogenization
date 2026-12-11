import QuantitativeStochasticHomogenization.Ch08.Sec04.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec03.Remark88
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricGrowthFlatness
import QuantitativeStochasticHomogenization.Ch08.Sec03.CylinderOscillation
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialInputs
import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma89

/-!
# Theorem 8.12 for `k = 0`, deterministic form

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.4. The printed proof of Theorem 8.12 is that of Theorem 3.8 with balls replaced by
parabolic cylinders (AKM.txt 19812–19814: "The proof of Theorem 8.12 is almost the same as that of
Theorem 3.8. With Lemma 8.11 in hand, we just needs to replace balls by parabolic cylinders in the
argument."). Its base case is AKM.txt 6015–6027, with Theorem 3.3 replaced by Theorem 8.7:

"Proof of (i)_0, (ii)_0 and (iii)_0. Observe that (ii)_0 is trivial, since A_0 contains only
constants, and hence Ā_0 ⊆ A_0. Property (iii)_0, on the other hand, is a restatement of
Theorem 3.3. Finally, the property (i)_0 also follows from Theorem 3.3 since, for every u ∈ A_0
and r ⩾ r_0, (1/r) ‖u − (u)_{B_r}‖_{L̲²(B_r)} ⩽ C lim sup_{R→∞} (1/R) ‖u − (u)_{B_R}‖_{L̲²(B_R)} = 0.
We deduce that A_0 = Ā_0 is the set of constant functions."

The statement is for one coefficient field, with the conclusion (8.24) of Theorem 8.7 above a
deterministic radius `r₀` as a hypothesis (`ParabolicLipschitzEstimateFrom`). This is the conclusion
of `theorem_8_7_statement` for one coefficient field, written out on the cylinders
`Q_r = B_r × (-r², 0]` at the origin. The predicate `ParabolicLipschitzEstimateAbove` of Section 8.5
is stated at every centre, on the open backward cylinders, with a scale depending on the centre;
the base case needs only the origin. The random statements for `k = 0` follow from
`theorem_8_7_statement` once it is proved.

* `caloric_base_zero`: (i)_0 (every `u ∈ A_0(Q_∞)` agrees almost everywhere on `Q_∞` with a
  constant, an element of `Ā_0(Q_∞)`), (ii)_0 (`Ā_0(Q_∞) ⊆ A_0(Q_∞)`) and (iii)_0 (for `R ≥ r₀`
  and `u ∈ A(Q_R)` there is a constant `φ ∈ A_0(Q_∞)` with
  `‖u - φ‖_{L̲²(Q_r)} ≤ C' (r/R) ‖u‖_{L̲²(Q_R)}` for `r ∈ [r₀, R]`), in the form of the library's
  `theorem_3_8_zero`;
* `caloric_base_zero_above`: (i)_0 and (ii)_0 in the form (8.37) and (iii')_0, the estimate
  (3.45) transposed with the exponent `1 - δ/2` for every `δ ≥ 0`. These are the three statements
  that the induction over `k` starts from, as `level_zero` for Theorem 3.8.

The constant of (iii)_0 is `(u)_{Q_{r₀}}`. The averages on `Q_{r₀}` and `Q_r` are compared from
(8.24) as in Step 3 of the proof of Theorem 3.3 (AKM.txt 5849–5878, the averages on `B_{2^{-j}R}`
and `B_{2^{-j-1}R}` compared by Jensen's inequality), with the volume exponent `d + 2` of the
cylinders in place of `d` (`abs_setAverage_parabolicCylinder_sub_le_of_decay`,
`scalarRms_sub_setAverage_parabolicCylinder_scale_le`). That an element of `A(Q_R)`, a weak
solution on `B_R × (-R², 0]`, is a weak solution on `B_R × (-R², 0)`, where (8.24) is stated, is a
filled gap (`isParabolicSolution_restrict`). The comparison of averages is used for (iii)_0 only;
(i)_0 uses (8.24) as printed, and the matching of the constants `(u)_{Q_r}` on nested cylinders
("We deduce …") is a filled gap.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The estimate (8.24) above a radius -/

/-- **(8.24) above the radius `r₀`**, the conclusion of Theorem 8.7 (`theorem_8_7_statement`) for
one coefficient field: for every `R ≥ r₀`, every weak solution `u ∈ H¹_par(B_R × (-R², 0))` of
`∂ₜu - ∇·(a∇u) = 0` and every `r ∈ [r₀, R]`,
`r⁻¹ ‖u - (u)_{Q_r}‖_{L̲²(Q_r)} ≤ C R⁻¹ ‖u - (u)_{Q_R}‖_{L̲²(Q_R)}`. -/
def ParabolicLipschitzEstimateFrom {Λ : ℝ} (a : CoefficientField d Λ) (r₀ C : ℝ) : Prop :=
  ∀ R : ℝ, r₀ ≤ R →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0) →
      ∀ r : ℝ, r₀ ≤ r → r ≤ R →
        1 / r * scalarRms volume (parabolicCylinder d r)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d r, u.toFun y) ≤
          C / R * scalarRms volume (parabolicCylinder d R)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y)

/-! ## Averages on parabolic cylinders -/

private theorem volume_parabolicCylinder_ne_zero_base {r : ℝ} (hr : 0 < r) :
    volume (parabolicCylinder d r) ≠ 0 := by
  have hp := volume_real_parabolicCylinder_pos (d := d) hr
  intro h
  simp [measureReal_def, h] at hp

private theorem volume_parabolicCylinder_ne_top_base (r : ℝ) :
    volume (parabolicCylinder d r) ≠ ⊤ :=
  (volume_ball_prod_Ioc_lt_top r (-r ^ 2) 0).ne

/-- Jensen's inequality `|⨍_U f| ≤ ‖f‖_{L̲²(U)}` on a general measure space. -/
private theorem abs_setAverage_le_scalarRms_base {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} (hU0 : μ U ≠ 0) (hU : μ U ≠ ⊤) {f : X → ℝ}
    (hf : MemLp f 2 (μ.restrict U)) :
    |⨍ x in U, f x ∂μ| ≤ scalarRms μ U f := by
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hμ : (μ.restrict U).real univ ≠ 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_ne_zero.mpr ⟨hU0, hU⟩
  unfold scalarRms
  apply Real.abs_le_sqrt
  have h0 : 0 ≤ ⨍ x in U, (f x - ⨍ y in U, f y ∂μ) ^ 2 ∂μ :=
    average_nonneg fun x => sq_nonneg _
  rw [average_sq_sub_const _ hμ hf] at h0
  nlinarith

/-- `‖c‖_{L̲²(Q_r)} = |c|` for `r > 0`. -/
theorem scalarRms_const_parabolicCylinder {r : ℝ} (hr : 0 < r) (c : ℝ) :
    scalarRms volume (parabolicCylinder d r) (fun _ => c) = |c| := by
  show Real.sqrt (⨍ _ in parabolicCylinder d r, c ^ 2) = |c|
  rw [setAverage_const (volume_parabolicCylinder_ne_zero_base hr)
    (volume_parabolicCylinder_ne_top_base r), Real.sqrt_sq_eq_abs]

/-- `|(u)_{Q_ρ} - (u)_{Q_t}| ≤ (t/ρ)^{(d+2)/2} ‖u - (u)_{Q_t}‖_{L̲²(Q_t)}` for `0 < ρ ≤ t`
(Jensen's inequality, as in Step 3 of the proof of Theorem 3.3). -/
theorem abs_setAverage_parabolicCylinder_sub_le {ρ t : ℝ} (hρ : 0 < ρ) (hρt : ρ ≤ t)
    {u : Vec d × ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (parabolicCylinder d t))) :
    |(⨍ z in parabolicCylinder d ρ, u z) - ⨍ z in parabolicCylinder d t, u z| ≤
      Real.sqrt ((t / ρ) ^ (d + 2)) *
        scalarRms volume (parabolicCylinder d t)
          (fun z => u z - ⨍ y in parabolicCylinder d t, u y) := by
  have huρ : MemLp u 2 (volume.restrict (parabolicCylinder d ρ)) :=
    hu.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hρ.le hρt) le_rfl)
  have : IsFiniteMeasure (volume.restrict (parabolicCylinder d ρ)) :=
    isFiniteMeasure_restrict.mpr (volume_parabolicCylinder_ne_top_base ρ)
  have e : (⨍ z in parabolicCylinder d ρ, u z) - (⨍ z in parabolicCylinder d t, u z) =
      ⨍ z in parabolicCylinder d ρ, (u z - ⨍ y in parabolicCylinder d t, u y) := by
    have h := average_sub (μ := volume.restrict (parabolicCylinder d ρ))
      (huρ.integrable one_le_two) (integrable_const (⨍ y in parabolicCylinder d t, u y))
    rw [show (⨍ z in parabolicCylinder d ρ, (u z - ⨍ y in parabolicCylinder d t, u y)) =
        (⨍ z in parabolicCylinder d ρ, u z) -
          ⨍ _ in parabolicCylinder d ρ, (⨍ y in parabolicCylinder d t, u y) from h,
      setAverage_const (volume_parabolicCylinder_ne_zero_base hρ)
        (volume_parabolicCylinder_ne_top_base ρ)]
  rw [e]
  refine (abs_setAverage_le_scalarRms_base
    (f := fun z => u z - ⨍ y in parabolicCylinder d t, u y)
    (volume_parabolicCylinder_ne_zero_base hρ) (volume_parabolicCylinder_ne_top_base ρ)
    (huρ.sub (memLp_const _))).trans ?_
  have : IsFiniteMeasure (volume.restrict (parabolicCylinder d t)) :=
    isFiniteMeasure_restrict.mpr (volume_parabolicCylinder_ne_top_base t)
  exact scalarRms_parabolicCylinder_le hρ hρt (hu.sub (memLp_const _))

/-- The averages of a function with decaying oscillation on cylinders: if
`‖u - (u)_{Q_ρ}‖_{L̲²(Q_ρ)} ≤ (ρ/R) M` for every `ρ ∈ [r, R]`, then
`|(u)_{Q_ρ} - (u)_{Q_R}| ≤ 3 · 2^{(d+2)/2} M` for every `ρ ∈ [r, R]` (Step 3 of the proof of
Theorem 3.3, comparing the averages on `Q_ρ` and `Q_{2ρ}`). -/
theorem abs_setAverage_parabolicCylinder_sub_le_of_decay {r R M : ℝ} (hr : 0 < r)
    {u : Vec d × ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (parabolicCylinder d R)))
    (hdec : ∀ ρ : ℝ, r ≤ ρ → ρ ≤ R →
      scalarRms volume (parabolicCylinder d ρ)
        (fun z => u z - ⨍ y in parabolicCylinder d ρ, u y) ≤ ρ / R * M)
    {ρ : ℝ} (hrρ : r ≤ ρ) (hρR : ρ ≤ R) :
    |(⨍ z in parabolicCylinder d ρ, u z) - ⨍ z in parabolicCylinder d R, u z| ≤
      3 * Real.sqrt (2 ^ (d + 2)) * M := by
  have hR : 0 < R := by linarith
  have hM : 0 ≤ M := by
    have h0 : 0 ≤ scalarRms volume (parabolicCylinder d R)
        (fun z => u z - ⨍ y in parabolicCylinder d R, u y) := Real.sqrt_nonneg _
    have h := h0.trans (hdec R (hrρ.trans hρR) le_rfl)
    rwa [div_self hR.ne', one_mul] at h
  have hK : 0 ≤ Real.sqrt (2 ^ (d + 2)) := Real.sqrt_nonneg _
  have key : ∀ n : ℕ, ∀ ρ : ℝ, r ≤ ρ → ρ ≤ R → R ≤ 2 ^ n * ρ →
      |(⨍ z in parabolicCylinder d ρ, u z) - ⨍ z in parabolicCylinder d R, u z| ≤
        Real.sqrt (2 ^ (d + 2)) * (3 - 2 * ρ / R) * M := by
    intro n
    induction n with
    | zero =>
      intro ρ _ hρR hRρ
      rw [pow_zero, one_mul] at hRρ
      have e : ρ = R := le_antisymm hρR hRρ
      rw [e, sub_self, abs_zero, show 2 * R / R = 2 by field_simp]
      exact mul_nonneg (mul_nonneg hK (by norm_num)) hM
    | succ n ih =>
      intro ρ hrρ hρR hRρ
      have hρ : 0 < ρ := lt_of_lt_of_le hr hrρ
      by_cases h2 : 2 * ρ ≤ R
      · have h1 := ih (2 * ρ) (by linarith) h2 (by rw [pow_succ] at hRρ; linarith)
        have h3 := abs_setAverage_parabolicCylinder_sub_le hρ (by linarith : ρ ≤ 2 * ρ)
          (hu.mono_measure (Measure.restrict_mono
            (parabolicCylinder_subset (by linarith) h2) le_rfl))
        rw [show 2 * ρ / ρ = 2 by field_simp] at h3
        have h4 := hdec (2 * ρ) (by linarith) h2
        calc |(⨍ z in parabolicCylinder d ρ, u z) - ⨍ z in parabolicCylinder d R, u z|
            ≤ |(⨍ z in parabolicCylinder d ρ, u z) - ⨍ z in parabolicCylinder d (2 * ρ), u z| +
              |(⨍ z in parabolicCylinder d (2 * ρ), u z) -
                ⨍ z in parabolicCylinder d R, u z| := abs_sub_le _ _ _
          _ ≤ Real.sqrt (2 ^ (d + 2)) * (2 * ρ / R * M) +
              Real.sqrt (2 ^ (d + 2)) * (3 - 2 * (2 * ρ) / R) * M :=
            add_le_add (h3.trans (mul_le_mul_of_nonneg_left h4 hK)) h1
          _ = Real.sqrt (2 ^ (d + 2)) * (3 - 2 * ρ / R) * M := by ring
      · push Not at h2
        have h3 := abs_setAverage_parabolicCylinder_sub_le hρ hρR hu
        have h4 := hdec R (hrρ.trans hρR) le_rfl
        rw [div_self hR.ne', one_mul] at h4
        have h5 : Real.sqrt ((R / ρ) ^ (d + 2)) ≤ Real.sqrt (2 ^ (d + 2)) :=
          sqrt_pow_le_sqrt_pow (d := d + 2) (by positivity) (by rw [div_le_iff₀ hρ]; linarith)
        have h6 : 1 ≤ 3 - 2 * ρ / R := by
          have : ρ / R ≤ 1 := (div_le_one hR).2 hρR
          have e : 2 * ρ / R = 2 * (ρ / R) := by ring
          rw [e]
          linarith
        calc |(⨍ z in parabolicCylinder d ρ, u z) - ⨍ z in parabolicCylinder d R, u z|
            ≤ Real.sqrt ((R / ρ) ^ (d + 2)) *
              scalarRms volume (parabolicCylinder d R)
                (fun z => u z - ⨍ y in parabolicCylinder d R, u y) := h3
          _ ≤ Real.sqrt (2 ^ (d + 2)) * M := mul_le_mul h5 h4 (Real.sqrt_nonneg _) hK
          _ ≤ Real.sqrt (2 ^ (d + 2)) * (3 - 2 * ρ / R) * M := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM h6) hK
  have hρ : 0 < ρ := lt_of_lt_of_le hr hrρ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ρ) (by norm_num : (1 : ℝ) < 2)
  have h := key n ρ hrρ hρR (by rw [div_lt_iff₀ hρ] at hn; linarith)
  refine h.trans ?_
  have : 0 ≤ 2 * ρ / R := by positivity
  calc Real.sqrt (2 ^ (d + 2)) * (3 - 2 * ρ / R) * M ≤ Real.sqrt (2 ^ (d + 2)) * 3 * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) hM
    _ = 3 * Real.sqrt (2 ^ (d + 2)) * M := by ring

/-- (8.38) for `k = 0` from (8.24): with `c = (u)_{Q_X}`,
`‖u - c‖_{L̲²(Q_r)} ≤ C (1 + 3 · 2^{(d+2)/2}) (r/R) ‖u‖_{L̲²(Q_R)}` for `r ∈ [X, R]`. -/
theorem scalarRms_sub_setAverage_parabolicCylinder_scale_le {X R C : ℝ} (hX : 0 < X) (hC : 0 ≤ C)
    {u : Vec d × ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (parabolicCylinder d R)))
    (h824 : ∀ r : ℝ, X ≤ r → r ≤ R →
      1 / r * scalarRms volume (parabolicCylinder d r)
          (fun z => u z - ⨍ y in parabolicCylinder d r, u y) ≤
        C / R * scalarRms volume (parabolicCylinder d R)
          (fun z => u z - ⨍ y in parabolicCylinder d R, u y))
    {r : ℝ} (hXr : X ≤ r) (hrR : r ≤ R) :
    scalarRms volume (parabolicCylinder d r) (fun z => u z - ⨍ y in parabolicCylinder d X, u y) ≤
      C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) * (r / R) *
        scalarRms volume (parabolicCylinder d R) u := by
  have hr : 0 < r := lt_of_lt_of_le hX hXr
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  obtain ⟨oR, hoR⟩ : ∃ o : ℝ, o = scalarRms volume (parabolicCylinder d R)
      (fun z => u z - ⨍ y in parabolicCylinder d R, u y) := ⟨_, rfl⟩
  rw [← hoR] at h824
  have hoR0 : 0 ≤ oR := by rw [hoR]; exact Real.sqrt_nonneg _
  have hoRu : oR ≤ scalarRms volume (parabolicCylinder d R) u := by
    have h := scalarRms_sub_average_cylinder_le_sub_const hR hu 0
    simp only [sub_zero] at h
    rw [hoR]
    exact h
  have hur : MemLp u 2 (volume.restrict (parabolicCylinder d r)) :=
    hu.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hr.le hrR) le_rfl)
  have hosc : ∀ ρ : ℝ, X ≤ ρ → ρ ≤ R →
      scalarRms volume (parabolicCylinder d ρ)
        (fun z => u z - ⨍ y in parabolicCylinder d ρ, u y) ≤ ρ / R * (C * oR) := by
    intro ρ h1 h2
    have hρ : 0 < ρ := lt_of_lt_of_le hX h1
    have h := h824 ρ h1 h2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hρ] at h
    calc _ ≤ C / R * oR * ρ := h
      _ = ρ / R * (C * oR) := by ring
  have hdec : ∀ ρ : ℝ, X ≤ ρ → ρ ≤ r →
      scalarRms volume (parabolicCylinder d ρ)
        (fun z => u z - ⨍ y in parabolicCylinder d ρ, u y) ≤
        ρ / r * (r / R * (C * oR)) := fun ρ h1 h2 => by
    refine (hosc ρ h1 (h2.trans hrR)).trans (le_of_eq ?_)
    field_simp
  have havg := abs_setAverage_parabolicCylinder_sub_le_of_decay hX hur hdec le_rfl hXr
  have hsplit : scalarRms volume (parabolicCylinder d r)
        (fun z => u z - ⨍ y in parabolicCylinder d X, u y) ≤
      scalarRms volume (parabolicCylinder d r)
          (fun z => u z - ⨍ y in parabolicCylinder d r, u y) +
        |(⨍ y in parabolicCylinder d r, u y) - ⨍ y in parabolicCylinder d X, u y| := by
    have : IsFiniteMeasure (volume.restrict (parabolicCylinder d r)) :=
      isFiniteMeasure_restrict.mpr (volume_parabolicCylinder_ne_top_base r)
    have h := scalarRms_add_le_of_memLp
      (f := fun z => u z - ⨍ y in parabolicCylinder d r, u y)
      (g := fun _ => (⨍ y in parabolicCylinder d r, u y) - ⨍ y in parabolicCylinder d X, u y)
      (hur.sub (memLp_const _)) (memLp_const _)
    rw [scalarRms_const_parabolicCylinder hr] at h
    simpa only [sub_add_sub_cancel] using h
  rw [abs_sub_comm] at havg
  have hK : 0 ≤ Real.sqrt (2 ^ (d + 2)) := Real.sqrt_nonneg _
  have hrR1 : 0 ≤ r / R := by positivity
  calc scalarRms volume (parabolicCylinder d r) (fun z => u z - ⨍ y in parabolicCylinder d X, u y)
      ≤ r / R * (C * oR) + 3 * Real.sqrt (2 ^ (d + 2)) * (r / R * (C * oR)) :=
        hsplit.trans (add_le_add (hosc r hXr hrR) havg)
    _ = C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) * (r / R) * oR := by ring
    _ ≤ C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) * (r / R) *
          scalarRms volume (parabolicCylinder d R) u :=
        mul_le_mul_of_nonneg_left hoRu (by positivity)

/-- A function with `‖f‖_{L̲²(Q_r)} = 0` vanishes almost everywhere on `Q_r`. -/
theorem ae_eq_zero_of_scalarRms_parabolicCylinder_eq_zero {r : ℝ} (hr : 0 < r)
    {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (parabolicCylinder d r)))
    (h0 : scalarRms volume (parabolicCylinder d r) f = 0) :
    ∀ᵐ z ∂(volume.restrict (parabolicCylinder d r)), f z = 0 := by
  have hv : 0 < volume.real (parabolicCylinder d r) := volume_real_parabolicCylinder_pos hr
  unfold scalarRms at h0
  rw [Real.sqrt_eq_zero', setAverage_eq, smul_eq_mul] at h0
  have hI0 : 0 ≤ ∫ z in parabolicCylinder d r, f z ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hI : ∫ z in parabolicCylinder d r, f z ^ 2 = 0 := by
    refine le_antisymm ?_ hI0
    have h1 : (volume.real (parabolicCylinder d r))⁻¹ * ∫ z in parabolicCylinder d r, f z ^ 2 ≤
        (volume.real (parabolicCylinder d r))⁻¹ * 0 := by rw [mul_zero]; exact h0
    exact le_of_mul_le_mul_left h1 (inv_pos.2 hv)
  have h2 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (f z)) hf.integrable_sq).1 hI
  filter_upwards [h2] with z hz
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz

/-! ## Elements of `A(Q_R)` and constants -/

section Constants

variable {Λ : ℝ}

/-- **An element of `A(Q_R)` satisfies (8.24)** for `R ≥ r₀`: it is in `L²(Q_R)`, and its
representative `w ∈ H¹_par(B_R × (-R², 0])`, restricted to `B_R × (-R², 0)`
(`isParabolicSolution_restrict`), is a weak solution there, to which (8.24) applies. -/
theorem memLp_and_decay_of_isCaloricCylinder {a : CoefficientField d Λ} {r₀ C R : ℝ}
    (hr₀ : 0 < r₀) (h824 : ParabolicLipschitzEstimateFrom a r₀ C) (hR : r₀ ≤ R)
    {u : Vec d × ℝ → ℝ} (hu : IsCaloricCylinder a R u) :
    MemLp u 2 (volume.restrict (parabolicCylinder d R)) ∧
    ∀ r : ℝ, r₀ ≤ r → r ≤ R →
      1 / r * scalarRms volume (parabolicCylinder d r)
          (fun z => u z - ⨍ y in parabolicCylinder d r, u y) ≤
        C / R * scalarRms volume (parabolicCylinder d R)
          (fun z => u z - ⨍ y in parabolicCylinder d R, u y) := by
  obtain ⟨w, hw, hwu⟩ := hu
  have hwu' : w.toFun =ᵐ[volume.restrict (parabolicCylinder d R)] u := hwu
  have hmem : MemLp u 2 (volume.restrict (parabolicCylinder d R)) :=
    (w.memL2 : MemLp w.toFun 2 (volume.restrict (parabolicCylinder d R))).ae_eq hwu'
  refine ⟨hmem, fun r hr hrR => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
  have hJ : Ioo (-(R ^ 2)) (0 : ℝ) ⊆ Ioc (-(R ^ 2)) 0 := Ioo_subset_Ioc_self
  have hv := isParabolicSolution_restrict a (subset_refl (ball (0 : Vec d) R)) hJ hw
  have key := h824 R hR _ hv r hr hrR
  -- the oscillations of `w` and of `u` agree on `Q_ρ ⊆ Q_R`
  have hosc : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R →
      scalarRms volume (parabolicCylinder d ρ)
          (fun z => w.toFun z - ⨍ y in parabolicCylinder d ρ, w.toFun y) =
        scalarRms volume (parabolicCylinder d ρ)
          (fun z => u z - ⨍ y in parabolicCylinder d ρ, u y) := by
    intro ρ hρ hρR
    have hae : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d ρ)), w.toFun z = u z :=
      ae_restrict_of_ae_restrict_of_subset (parabolicCylinder_subset hρ hρR) hwu
    have havg : (⨍ y in parabolicCylinder d ρ, w.toFun y) = ⨍ y in parabolicCylinder d ρ, u y :=
      average_congr hae
    refine scalarRms_congr_ae_spaceTime ?_
    filter_upwards [hae] with z hz
    rw [hz, havg]
  have e1 := hosc r hr0.le hrR
  have e2 := hosc R (hr0.le.trans hrR) le_rfl
  simp only [PDE.Parabolic.NashLower.restrictParH1_toFun] at key
  rw [e1, e2] at key
  exact key

/-- **The constants are in `A_0(Q_∞)`**, for every coefficient field: the constant `c` is
`w - (-c)` for the zero solution `w` on each cylinder (`isParabolicSolution_subAffineParH1_const`),
and `r⁻¹ ‖c‖_{L̲²(Q_r)} = r⁻¹ |c| → 0`. -/
theorem const_mem_caloricGrowthSpace (a : CoefficientField d Λ) (c : ℝ) :
    (fun _ : Vec d × ℝ => c) ∈ caloricGrowthSpace a 0 := by
  refine ⟨fun R hR => ?_, ?_⟩
  · obtain ⟨w, hw, hw0⟩ := (zero_mem_caloricGrowthSpace a 0).1 R hR
    refine ⟨subAffineParH1 w (-c) 0, isParabolicSolution_subAffineParH1_const a w (-c) hw, ?_⟩
    filter_upwards [hw0] with z hz
    show w.toFun z - (-c + dot 0 z.1) = c
    rw [hz]
    simp [dot]
  · have h : Tendsto (fun r : ℝ => r⁻¹ * |c|) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const |c|
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [scalarRms_const_parabolicCylinder hr, zero_add, pow_one]

end Constants

/-- **`Ā_0(Q_∞)` consists of constants**: a space-time polynomial of parabolic degree `0` has total
degree `0` (`totalDegree_le_parabolicDegree`). -/
theorem eq_const_of_mem_caloricPolys_zero {A : Mat d} {p : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys A 0) : ∃ c : ℝ, p = fun _ => c := by
  obtain ⟨⟨Q, hQ, hQe⟩, -⟩ := hp
  have hQ0 : Q.totalDegree = 0 := Nat.le_zero.1 ((totalDegree_le_parabolicDegree Q).trans hQ)
  have hQC : Q = MvPolynomial.C (Q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hQ0
  refine ⟨Q.coeff 0, funext fun z => ?_⟩
  rw [hQe z]
  conv_lhs => rw [hQC]
  simp [evalSpaceTime]

/-! ## The base case -/

section Base

variable {Λ : ℝ}

/-- **Theorem 8.12 for `k = 0`** (AKM.txt 6015–6027 transposed, AKM.txt 19812–19814), for one
coefficient field with (8.24) above `r₀` (`ParabolicLipschitzEstimateFrom`), and every matrix `A`:

* (i)_0: every `u ∈ A_0(Q_∞)` agrees almost everywhere on `Q_∞` with a constant in `Ā_0(Q_∞)`
  (the book: "(1/r) ‖u − (u)_{Q_r}‖ ⩽ C lim sup_{R→∞} (1/R) ‖u − (u)_{Q_R}‖ = 0", by (8.24) for
  `R ⩾ r ⩾ r₀`; so `u = (u)_{Q_r}` almost everywhere on `Q_r`; filled gap: the constants agree on
  nested cylinders, `(u)_{Q_r} = (u)_{Q_{r₀}}`, and `Q_∞` is covered by the `Q_{r₀+n}`);
* (ii)_0: `Ā_0(Q_∞) ⊆ A_0(Q_∞)` ("trivial, since `Ā_0` contains only constants");
* (iii)_0: for `R ≥ r₀` and `u ∈ A(Q_R)` the constant `φ = (u)_{Q_{r₀}} ∈ A_0(Q_∞)` satisfies
  `‖u - φ‖_{L̲²(Q_r)} ≤ C (1 + 3 · 2^{(d+2)/2}) (r/R) ‖u‖_{L̲²(Q_R)}` for `r ∈ [r₀, R]`
  ("a restatement of Theorem 3.3", here of Theorem 8.7, with the averages compared as in Step 3 of
  the proof of Theorem 3.3). -/
theorem caloric_base_zero {a : CoefficientField d Λ} {r₀ C : ℝ} (hr₀ : 0 < r₀) (hC : 0 ≤ C)
    (h824 : ParabolicLipschitzEstimateFrom a r₀ C) (A : Mat d) :
    (∀ u ∈ caloricGrowthSpace a 0, ∃ p ∈ caloricPolys A 0,
      ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), u z = p z) ∧
    caloricPolys A 0 ⊆ caloricGrowthSpace a 0 ∧
    ∀ R : ℝ, r₀ ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a 0,
      ∀ r : ℝ, r₀ ≤ r → r ≤ R →
        scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
          C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) * (r / R) ^ (0 + 1) *
            scalarRms volume (parabolicCylinder d R) u := by
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) := ⟨_, rfl⟩
  rw [← hC']
  -- (8.38) for `k = 0` with the constant `(u)_{Q_{r₀}}`
  have h838 : ∀ R : ℝ, r₀ ≤ R → ∀ u, IsCaloricCylinder a R u → ∀ r : ℝ, r₀ ≤ r → r ≤ R →
      scalarRms volume (parabolicCylinder d r)
          (fun z => u z - ⨍ y in parabolicCylinder d r₀, u y) ≤
        C' * (r / R) * scalarRms volume (parabolicCylinder d R) u := by
    intro R hR u hu r hr hrR
    obtain ⟨hmem, hdec⟩ := memLp_and_decay_of_isCaloricCylinder hr₀ h824 hR hu
    have h := scalarRms_sub_setAverage_parabolicCylinder_scale_le hr₀ hC hmem hdec hr hrR
    rwa [← hC'] at h
  refine ⟨fun u hu => ?_, fun p hp => ?_, fun R hR u hu =>
    ⟨fun _ => ⨍ y in parabolicCylinder d r₀, u y, const_mem_caloricGrowthSpace a _,
      fun r hr hrR => by rw [zero_add, pow_one]; exact h838 R hR u hu r hr hrR⟩⟩
  · -- (i)_0
    obtain ⟨hcal, hgrow⟩ := hu
    refine ⟨fun _ => ⨍ y in parabolicCylinder d r₀, u y, const_mem_caloricPolys A 0 _, ?_⟩
    -- the printed display: by (8.24), `(1/r) ‖u − (u)_{Q_r}‖ ⩽ (C/R) ‖u − (u)_{Q_R}‖ ⩽
    -- (C/R) ‖u‖_{L̲²(Q_R)} for every `R ⩾ r`, and the right side tends to `0`
    have hosc : ∀ r : ℝ, r₀ ≤ r →
        scalarRms volume (parabolicCylinder d r)
          (fun z => u z - ⨍ y in parabolicCylinder d r, u y) = 0 := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
      have hlim : Tendsto (fun R : ℝ => r * C *
          ((R ^ (0 + 1))⁻¹ * scalarRms volume (parabolicCylinder d R) u)) atTop (𝓝 0) := by
        have h := hgrow.const_mul (r * C)
        rwa [mul_zero] at h
      refine le_antisymm (ge_of_tendsto hlim ?_) (Real.sqrt_nonneg _)
      filter_upwards [eventually_ge_atTop r] with R hrR
      have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
      obtain ⟨hmem, hdec⟩ :=
        memLp_and_decay_of_isCaloricCylinder hr₀ h824 (hr.trans hrR) (hcal R hR0)
      have h1 := hdec r hr hrR
      have h2 := scalarRms_sub_average_cylinder_le_sub_const hR0 hmem 0
      simp only [sub_zero] at h2
      rw [zero_add, pow_one]
      calc scalarRms volume (parabolicCylinder d r)
            (fun z => u z - ⨍ y in parabolicCylinder d r, u y)
          = r * (1 / r * scalarRms volume (parabolicCylinder d r)
            (fun z => u z - ⨍ y in parabolicCylinder d r, u y)) := by
            field_simp
        _ ≤ r * (C / R * scalarRms volume (parabolicCylinder d R)
            (fun z => u z - ⨍ y in parabolicCylinder d R, u y)) :=
            mul_le_mul_of_nonneg_left h1 hr0.le
        _ ≤ r * (C / R * scalarRms volume (parabolicCylinder d R) u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (div_nonneg hC hR0.le))
              hr0.le
        _ = r * C * (R⁻¹ * scalarRms volume (parabolicCylinder d R) u) := by
            rw [div_eq_mul_inv]
            ring
    -- hence `u = (u)_{Q_r}` almost everywhere on `Q_r`, for every `r ⩾ r₀`
    have hae : ∀ r : ℝ, r₀ ≤ r → ∀ᵐ z ∂(volume.restrict (parabolicCylinder d r)),
        u z = ⨍ y in parabolicCylinder d r, u y := by
      intro r hr
      have hpos : 0 < r := lt_of_lt_of_le hr₀ hr
      have hmem := (memLp_and_decay_of_isCaloricCylinder hr₀ h824 hr (hcal _ hpos)).1
      have : IsFiniteMeasure (volume.restrict (parabolicCylinder d r)) :=
        isFiniteMeasure_restrict.mpr (volume_parabolicCylinder_ne_top_base _)
      have h0 := ae_eq_zero_of_scalarRms_parabolicCylinder_eq_zero hpos
        (hmem.sub (memLp_const _)) (hosc r hr)
      filter_upwards [h0] with z hz
      exact sub_eq_zero.1 hz
    -- Filled gap ("We deduce that A_0 = Ā_0 is the set of constant functions"): the constants
    -- agree on nested cylinders, `(u)_{Q_r} = (u)_{Q_{r₀}}`, since `u = (u)_{Q_r}` almost
    -- everywhere on `Q_{r₀} ⊆ Q_r`
    have havg : ∀ r : ℝ, r₀ ≤ r →
        (⨍ y in parabolicCylinder d r, u y) = ⨍ y in parabolicCylinder d r₀, u y := by
      intro r hr
      have h1 := ae_restrict_of_ae_restrict_of_subset (parabolicCylinder_subset hr₀.le hr)
        (hae r hr)
      have hp := volume_real_parabolicCylinder_pos (d := d) hr₀
      rw [average_congr h1, setAverage_const]
      · intro h
        simp [measureReal_def, h] at hp
      · intro h
        simp [measureReal_def, h] at hp
    have hsub : infiniteParabolicCylinder d ⊆ ⋃ n : ℕ, parabolicCylinder d (r₀ + n) := by
      intro z hz
      have ht : z.2 ≤ 0 := hz.2
      have hx0 : 0 ≤ euclideanNorm z.1 := Real.sqrt_nonneg _
      have ht0 := abs_nonneg z.2
      obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm z.1 + |z.2| + 1)
      have hn0 : euclideanNorm z.1 + |z.2| + 1 < r₀ + n := by linarith
      have h1 : 1 < r₀ + n := by linarith
      have h2 : |z.2| < r₀ + n := by linarith
      have h3 : r₀ + n < (r₀ + n) ^ 2 := by nlinarith
      have h4 : -z.2 ≤ |z.2| := neg_le_abs z.2
      refine mem_iUnion.2 ⟨n, mem_ball_zero_iff'.2 (by linarith), ?_, ht⟩
      linarith
    refine ae_restrict_of_ae_restrict_of_subset hsub ?_
    rw [ae_restrict_iUnion_iff]
    intro n
    have hrn : r₀ ≤ r₀ + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    filter_upwards [hae _ hrn] with z hz
    exact hz.trans (havg _ hrn)
  · -- (ii)_0
    obtain ⟨c, rfl⟩ := eq_const_of_mem_caloricPolys_zero hp
    exact const_mem_caloricGrowthSpace a c

/-- **The base of the induction over `k`**: (i)_0 and (ii)_0 in the form (8.37) and (iii')_0, the
transposed (3.45) with the exponent `1 - δ/2`, for every `δ ≥ 0`, above `r₀`, with the constant
`C (1 + 3 · 2^{(d+2)/2})` (from `caloric_base_zero`; the left sides of (8.37) vanish, since
`u = p` almost everywhere on `Q_∞`, and `r/R ≤ (r/R)^{1 - δ/2}` for `r ≤ R`). -/
theorem caloric_base_zero_above {a : CoefficientField d Λ} {r₀ C : ℝ} (hr₀ : 0 < r₀)
    (hC : 0 ≤ C) (h824 : ParabolicLipschitzEstimateFrom a r₀ C) (A : Mat d) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (∀ u ∈ caloricGrowthSpace a 0, ∃ p ∈ caloricPolys A 0, ∀ R : ℝ, r₀ ≤ R →
      scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
        C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) * R ^ (-δ) *
          scalarRms volume (parabolicCylinder d R) p) ∧
    (∀ p ∈ caloricPolys A 0, ∃ u ∈ caloricGrowthSpace a 0, ∀ R : ℝ, r₀ ≤ R →
      scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
        C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) * R ^ (-δ) *
          scalarRms volume (parabolicCylinder d R) p) ∧
    ∀ R : ℝ, r₀ ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a 0,
      ∀ r : ℝ, r₀ ≤ r → r ≤ R →
        scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
          C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) * (r / R) ^ (((0 : ℕ) : ℝ) + 1 - δ / 2) *
            scalarRms volume (parabolicCylinder d R) u := by
  obtain ⟨h1, h2, h3⟩ := caloric_base_zero hr₀ hC h824 A
  have hC'0 : 0 ≤ C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) := by positivity
  have hzero : ∀ (f g : Vec d × ℝ → ℝ),
      (∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), f z = g z) →
      ∀ R : ℝ, scalarRms volume (parabolicCylinder d R) (fun z => f z - g z) = 0 := by
    intro f g hfg R
    have hR : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d R)), f z = g z :=
      ae_restrict_of_ae_restrict_of_subset (parabolicCylinder_subset_infiniteParabolicCylinder R)
        hfg
    have h0 : scalarRms volume (parabolicCylinder d R) (fun z => f z - g z) =
        scalarRms volume (parabolicCylinder d R) (fun _ => (0 : ℝ)) :=
      scalarRms_congr_ae_spaceTime (by filter_upwards [hR] with z hz; rw [hz, sub_self])
    rw [h0]
    unfold scalarRms
    simp
  have hrhs : ∀ (p : Vec d × ℝ → ℝ) (R : ℝ), r₀ ≤ R →
      0 ≤ C * (1 + 3 * Real.sqrt (2 ^ (d + 2))) * R ^ (-δ) *
        scalarRms volume (parabolicCylinder d R) p := fun p R hR =>
    mul_nonneg (mul_nonneg hC'0 (Real.rpow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)
  refine ⟨fun u hu => ?_, fun p hp => ?_, fun R hR u hu => ?_⟩
  · obtain ⟨p, hp, hup⟩ := h1 u hu
    exact ⟨p, hp, fun R hR => by rw [hzero _ _ hup]; exact hrhs p R hR⟩
  · exact ⟨p, h2 hp, fun R hR => by
      rw [hzero _ _ (Eventually.of_forall fun _ => rfl)]; exact hrhs p R hR⟩
  · obtain ⟨φ, hφ, hb⟩ := h3 R hR u hu
    refine ⟨φ, hφ, fun r hr hrR => (hb r hr hrR).trans ?_⟩
    have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
    have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
    have hx0 : 0 < r / R := div_pos hr0 hR0
    have hx1 : r / R ≤ 1 := (div_le_one hR0).2 hrR
    have hpow : (r / R) ^ (0 + 1) ≤ (r / R) ^ (((0 : ℕ) : ℝ) + 1 - δ / 2) := by
      rw [zero_add, pow_one]
      conv_lhs => rw [← Real.rpow_one (r / R)]
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by push_cast; linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC'0)
      (Real.sqrt_nonneg _)

end Base

end QSH
