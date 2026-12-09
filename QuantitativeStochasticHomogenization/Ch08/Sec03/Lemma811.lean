import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomials

/-!
# Lemma 8.11 for every `k`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, Lemma 8.11 (AKM 19740-19762): if `u` is approximated on every `Q_{r/2}`, `r ∈ [X, R]`,
by a weak solution `w_r` of `∂ₜ w - ∇·(ā∇w) = 0` with relative error `K r^{-α}` (8.34), then
`inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(Q_{θr})} ≤ ¼ θ^{k+1-α/2} inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(Q_r)}
+ C K r^{-α} ‖u - (u)_{Q_r}‖_{L̲²(Q_r)}` (8.35), for every `k`.

The book: "The proof is similar to that of Lemma 3.6 and we omit it" (AKM 19762). The proof here
is the printed proof of Lemma 3.6 (AKM 5646-5672) on the cylinders `Q_r = B_r × (-r², 0]`, with
(8.33) in place of (3.24) and the volume exponent `d + 2` in place of `d`:

* for `t = θr ≤ r/4`, the triangle inequality with `w_r`, (8.33) for `w_r - p` on `Q_{r/2}`, the
  triangle inequality again and the volume factor `(r/(2t))^{(d+2)/2}` give
  `‖u - p'‖_{L̲²(Q_t)} ≤ C₁ (2t/r)^{k+1} (‖u - w_r‖ + 2^{(d+2)/2} ‖u - p‖_{L̲²(Q_r)})
  + (r/(2t))^{(d+2)/2} ‖u - w_r‖` with `p' = p + q ∈ Ā_k` (`exists_caloricPoly_improvement`; each
  infimum of the printed chain is taken through a given `p ∈ Ā_k`, as in `lemma_3_6` and
  `lemma_8_11_one`);
* the choice `θ = min(¼, B^{-2/α})`, `B = 4 (C₁ + 1) 2^{k+1} 2^{(d+2)/2}` (the printed
  `θ = (C_k 2^{2+d/2})^{-2/α}`, with `2^{k+1}` from the ratio `t/(r/2)` of (8.33) and `d + 2` for `d`),
  (8.34), and the infimum over `p` (`lemma_8_11`).

Inputs not yet in the library, taken as hypotheses:

* `caloricPolys_subWeakSolution_statement` (row T3 of the plan): `w - p` is a weak solution in
  `H¹_par(Q_ρ)` when `w` is one and `p ∈ Ā_k`;
* `caloricPolyApproximation_statement d Λ k` (row T6): (8.33) for every `k`, as printed
  (`s ∈ (0, r/2]`).

The case `α = 0` (`lemma_8_11_zero_statement`, `K ≥ 1`) is `lemma_8_11_zero`, a route deviation
(erratum 8.11-α0, approved by lc-coord, 9 Dec): the printed choice `θ = (C_k 2^{2+d/2})^{-2/α}` is
undefined at `α = 0`, and no `θ` makes the factor of the improvement step at most `¼ θ^{k+1}`.
The same improvement step is taken at the fixed `θ = ¼`, and its factor is absorbed into the
oscillation term by `inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(Q_r)} ≤ ‖u - (u)_{Q_r}‖_{L̲²(Q_r)}` (constants
lie in `Ā_k`) and `K ≥ 1`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

section Inputs

/-- **Subtracting a caloric polynomial from a weak solution** (row T3 of the plan, the step of the
proof of Lemma 3.6 that subtracts `p ∈ Ā_k` from the solution `w_r`): if `w ∈ H¹_par(Q_ρ)` solves
`∂ₜ w - ∇·(A∇w) = 0` weakly in `Q_ρ` and `p ∈ Ā_k`, then `w - p` is an element of `H¹_par(Q_ρ)`
solving the same equation. -/
def caloricPolys_subWeakSolution_statement (d : ℕ) : Prop :=
  ∀ (A : Mat d) (k : ℕ) (p : Vec d × ℝ → ℝ), p ∈ caloricPolys A k →
    ∀ ρ : ℝ, ∀ w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0),
      PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0) w →
      ∃ v : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0),
        (∀ z, v.toFun z = w.toFun z - p z) ∧
        PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0) v

end Inputs

section Integrability

/-- A continuous function is square integrable on every cylinder `Q_t`. -/
theorem memLp_parabolicCylinder_of_continuous {f : Vec d × ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    MemLp f 2 (volume.restrict (parabolicCylinder d t)) := by
  have hb : Bornology.IsBounded (parabolicCylinder d t) :=
    (isBounded_ball (0 : Vec d) t).prod (Metric.isBounded_Ioc (-t ^ 2) 0)
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict (parabolicCylinder d t)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_prod_Ioc_lt_top (d := d) t (-t ^ 2) 0).ne
  have hm : MeasurableSet (parabolicCylinder d t) :=
    (measurableSet_ball' (0 : Vec d) t).prod measurableSet_Ioc
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  exact hM z (subset_closure hz)

/-- An element of `Ā_k` is square integrable on every cylinder `Q_t`. -/
theorem memLp_parabolicCylinder_of_mem_caloricPolys {A : Mat d} {k : ℕ} {p : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys A k) (t : ℝ) :
    MemLp p 2 (volume.restrict (parabolicCylinder d t)) := by
  obtain ⟨⟨P, -, hP⟩, -⟩ := hp
  have e : p = evalSpaceTime P := funext hP
  rw [e]
  exact memLp_parabolicCylinder_of_continuous (contDiff_evalSpaceTime P (n := 0)).continuous t

end Integrability

section Lemma811

/-- **The improvement step of the proof of Lemma 3.6, on parabolic cylinders, for every `k`**
(AKM 5646-5665, transposed as Lemma 8.11 indicates, AKM 19762): if `w` solves the
constant-coefficient equation in `Q_{r/2}` and `t = θr` with `θ ≤ ¼`, then for every `p ∈ Ā_k` there
is `p' ∈ Ā_k` with
`‖u - p'‖_{L̲²(Q_{θr})} ≤ C₁ (2θ)^{k+1} 2^{(d+2)/2} ‖u - p‖_{L̲²(Q_r)}
+ ((2θ)^{-(d+2)/2} + C₁ (2θ)^{k+1}) ‖u - w‖_{L̲²(Q_{r/2})}`.
The steps are those of the printed chain: the triangle inequality with `w`, (8.33) for `w - p` on
`Q_{r/2}` at `s = θr` (which gives `q ∈ Ā_k`, and `p' = p + q`), the volume factor for
`‖u - w‖_{L̲²(Q_{θr})}`, and the triangle inequality
`‖w - p‖_{L̲²(Q_{r/2})} ≤ ‖u - w‖_{L̲²(Q_{r/2})} + 2^{(d+2)/2} ‖u - p‖_{L̲²(Q_r)}`. -/
theorem exists_caloricPoly_improvement (hT3 : caloricPolys_subWeakSolution_statement d)
    {Λ : ℝ} {k : ℕ} (hT6 : caloricPolyApproximation_statement d Λ k) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 →
      ∀ r : ℝ, 0 < r → ∀ u : Vec d × ℝ → ℝ, MemLp u 2 (volume.restrict (parabolicCylinder d r)) →
      ∀ w : PDE.ParH1Function (ball (0 : Vec d) (r / 2)) (Ioc (-((r / 2) ^ 2)) 0),
      PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) (r / 2))
        (Ioc (-((r / 2) ^ 2)) 0) w →
      ∀ p ∈ caloricPolys A k, ∃ p' ∈ caloricPolys A k,
        scalarRms volume (parabolicCylinder d (θ * r)) (fun z => u z - p' z) ≤
          C₁ * (2 * θ) ^ (k + 1) * Real.sqrt (2 ^ (d + 2)) *
              scalarRms volume (parabolicCylinder d r) (fun z => u z - p z) +
            (Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) + C₁ * (2 * θ) ^ (k + 1)) *
              scalarRms volume (parabolicCylinder d (r / 2)) (fun z => u z - w.toFun z) := by
  obtain ⟨C₁, hC₁, happrox⟩ := hT6
  refine ⟨C₁, hC₁.le, ?_⟩
  intro A hsym hA θ hθ hθ4 r hr u hu w hw p hp
  have hr2 : 0 < r / 2 := by positivity
  obtain ⟨v, hv, hvw⟩ := hT3 A k p hp (r / 2) w hw
  obtain ⟨q, hq, hqv⟩ := happrox A hsym hA (r / 2) hr2 v hvw
  set η := scalarRms volume (parabolicCylinder d (r / 2)) (fun z => u z - w.toFun z) with hη
  set F := scalarRms volume (parabolicCylinder d r) (fun z => u z - p z) with hF
  have ht : 0 < θ * r := mul_pos hθ hr
  have hth : θ * r ≤ r / 2 / 2 := by nlinarith
  have hth' : θ * r ≤ r / 2 := by nlinarith
  have hsub2 : parabolicCylinder d (r / 2) ⊆ parabolicCylinder d r :=
    parabolicCylinder_subset hr2.le (by linarith)
  have hsubt : parabolicCylinder d (θ * r) ⊆ parabolicCylinder d (r / 2) :=
    parabolicCylinder_subset ht.le hth'
  have hu2 : MemLp u 2 (volume.restrict (parabolicCylinder d (r / 2))) :=
    hu.mono_measure (Measure.restrict_mono hsub2 le_rfl)
  have hw2 : MemLp w.toFun 2 (volume.restrict (parabolicCylinder d (r / 2))) := w.memL2
  have huw : MemLp (fun z => u z - w.toFun z) 2
      (volume.restrict (parabolicCylinder d (r / 2))) := hu2.sub hw2
  have hpm : ∀ s : ℝ, MemLp p 2 (volume.restrict (parabolicCylinder d s)) :=
    memLp_parabolicCylinder_of_mem_caloricPolys hp
  have hqm : ∀ s : ℝ, MemLp q 2 (volume.restrict (parabolicCylinder d s)) :=
    memLp_parabolicCylinder_of_mem_caloricPolys hq
  have hvfun : v.toFun = fun z => w.toFun z - p z := funext hv
  -- (8.33) for `w - p` on `Q_{r/2}`, at `s = θr`
  have hdec : scalarRms volume (parabolicCylinder d (θ * r))
      (fun z => (w.toFun z - p z) - q z) ≤
      C₁ * (2 * θ) ^ (k + 1) *
        scalarRms volume (parabolicCylinder d (r / 2)) (fun z => w.toFun z - p z) := by
    have e : θ * r / (r / 2) = 2 * θ := by field_simp
    refine scalarRms_parabolicCylinder_le_of_ae_abs_le ht
      (mul_nonneg (mul_nonneg hC₁.le (by positivity)) (Real.sqrt_nonneg _)) ?_
    filter_upwards [hqv (θ * r) ht hth] with z hz
    rw [e, hvfun] at hz
    exact hz
  -- the triangle inequality on `Q_{r/2}` and the volume factor `2^{(d+2)/2}`
  have hwl : scalarRms volume (parabolicCylinder d (r / 2)) (fun z => w.toFun z - p z) ≤
      η + Real.sqrt (2 ^ (d + 2)) * F := by
    have e : (fun z => w.toFun z - p z) = fun z => (u z - p z) - (u z - w.toFun z) :=
      funext fun z => by ring
    have hup2 : MemLp (fun z => u z - p z) 2 (volume.restrict (parabolicCylinder d (r / 2))) :=
      hu2.sub (hpm _)
    have hupr : MemLp (fun z => u z - p z) 2 (volume.restrict (parabolicCylinder d r)) :=
      hu.sub (hpm r)
    rw [e]
    refine (scalarRms_sub_le_of_memLp hup2 huw).trans ?_
    have h1 := scalarRms_parabolicCylinder_le hr2 (by linarith : r / 2 ≤ r) hupr
    have e2 : r / (r / 2) = 2 := by field_simp
    rw [e2, ← hF] at h1
    rw [← hη]
    linarith
  refine ⟨fun z => p z + q z, add_mem_caloricPolys hp hq, ?_⟩
  show scalarRms volume (parabolicCylinder d (θ * r)) (fun z => u z - (p z + q z)) ≤ _
  have e : (fun z => u z - (p z + q z)) =
      fun z => (u z - w.toFun z) + ((w.toFun z - p z) - q z) := funext fun z => by ring
  rw [e]
  have hhm : MemLp (fun z => (w.toFun z - p z) - q z) 2
      (volume.restrict (parabolicCylinder d (r / 2))) := (hw2.sub (hpm _)).sub (hqm _)
  have hA1 := scalarRms_add_le_of_memLp (huw.mono_measure (Measure.restrict_mono hsubt le_rfl))
    (hhm.mono_measure (Measure.restrict_mono hsubt le_rfl))
  have hA2 := scalarRms_parabolicCylinder_le ht hth' huw
  have e3 : r / 2 / (θ * r) = 1 / (2 * θ) := by field_simp
  rw [e3, ← hη] at hA2
  have hs0 : 0 ≤ Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) := Real.sqrt_nonneg _
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  calc scalarRms volume (parabolicCylinder d (θ * r))
        (fun z => (u z - w.toFun z) + ((w.toFun z - p z) - q z))
      ≤ Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) * η +
          C₁ * (2 * θ) ^ (k + 1) *
            scalarRms volume (parabolicCylinder d (r / 2)) (fun z => w.toFun z - p z) := by
        linarith
    _ ≤ Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) * η +
          C₁ * (2 * θ) ^ (k + 1) * (η + Real.sqrt (2 ^ (d + 2)) * F) := by
        gcongr
    _ = C₁ * (2 * θ) ^ (k + 1) * Real.sqrt (2 ^ (d + 2)) * F +
          (Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) + C₁ * (2 * θ) ^ (k + 1)) * η := by ring

/-- **Lemma 8.11 for every `k` (every `α > 0`)** (AKM 19740-19762; the proof of Lemma 3.6,
AKM 5646-5672, on parabolic cylinders, as the book indicates), given the step `w - p` of row T3
(`caloricPolys_subWeakSolution_statement`) and (8.33) for `k` (`caloricPolyApproximation_statement`):
with `θ = min(¼, B^{-2/α})`, `B = 4 (C₁ + 1) 2^{k+1} 2^{(d+2)/2}`, the contraction factor
`C₁ (2θ)^{k+1} 2^{(d+2)/2}` of the improvement step is at most `¼ θ^{k+1-α/2}`; (8.34) bounds
`‖u - w_r‖_{L̲²(Q_{r/2})}`, and the infimum over `p ∈ Ā_k` gives (8.35). -/
theorem lemma_8_11 (hT3 : caloricPolys_subWeakSolution_statement d) {Λ : ℝ} {k : ℕ}
    (hT6 : caloricPolyApproximation_statement d Λ k) (α : ℝ) :
    lemma_8_11_statement d Λ α k := by
  intro hα
  obtain ⟨C₁, hC₁, himp⟩ := exists_caloricPoly_improvement hT3 hT6
  set s₂ : ℝ := Real.sqrt (2 ^ (d + 2)) with hs₂
  have hs₂0 : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hs₂1 : 1 ≤ s₂ := by
    rw [hs₂, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
  set B : ℝ := 4 * (C₁ + 1) * 2 ^ (k + 1) * s₂ with hB
  have hB0 : 0 < B := by positivity
  set θ : ℝ := min (1 / 4) (B ^ (-(2 / α))) with hθdef
  have hθ0 : 0 < θ := lt_min (by norm_num) (Real.rpow_pos_of_pos hB0 _)
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθB : θ ≤ B ^ (-(2 / α)) := min_le_right _ _
  set C : ℝ := Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) + C₁ * (2 * θ) ^ (k + 1) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨θ, C, hθ0, by linarith, hC0, ?_⟩
  -- the contraction factor
  set a : ℝ := C₁ * (2 * θ) ^ (k + 1) * s₂ with ha
  have ha0 : 0 ≤ a := by positivity
  have hpow : θ ^ (α / 2) ≤ B⁻¹ := by
    have h1 : θ ^ (α / 2) ≤ (B ^ (-(2 / α))) ^ (α / 2) :=
      Real.rpow_le_rpow hθ0.le hθB (by positivity)
    rw [← Real.rpow_mul hB0.le] at h1
    have e : -(2 / α) * (α / 2) = -1 := by field_simp
    rwa [e, Real.rpow_neg_one] at h1
  have hθpos : 0 < θ ^ (α / 2) := Real.rpow_pos_of_pos hθ0 _
  have hrpow : θ ^ ((k : ℝ) + 1 - α / 2) = θ ^ (k + 1) / θ ^ (α / 2) := by
    rw [Real.rpow_sub hθ0, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hale : a ≤ 1 / 4 * θ ^ ((k : ℝ) + 1 - α / 2) := by
    rw [hrpow, ha, mul_pow]
    have hBθ : B * θ ^ (α / 2) ≤ 1 := by
      calc B * θ ^ (α / 2) ≤ B * B⁻¹ := mul_le_mul_of_nonneg_left hpow hB0.le
        _ = 1 := mul_inv_cancel₀ hB0.ne'
    rw [← mul_div_assoc, le_div_iff₀ hθpos]
    have hθk : 0 ≤ θ ^ (k + 1) := pow_nonneg hθ0.le _
    have h2k : 0 ≤ (2 : ℝ) ^ (k + 1) * s₂ := by positivity
    have : C₁ * 2 ^ (k + 1) * s₂ * θ ^ (α / 2) ≤ 1 / 4 := by
      have h2 : C₁ * 2 ^ (k + 1) * s₂ ≤ B / 4 := by rw [hB]; nlinarith
      calc C₁ * 2 ^ (k + 1) * s₂ * θ ^ (α / 2) ≤ B / 4 * θ ^ (α / 2) :=
            mul_le_mul_of_nonneg_right h2 hθpos.le
        _ = (B * θ ^ (α / 2)) / 4 := by ring
        _ ≤ 1 / 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this hθk]
  intro A hsym hA K X R hX u hu hyp r hXr hrR
  have hr : 0 < r := by linarith
  obtain ⟨w, hw, hη⟩ := hyp r hXr hrR
  have hur : MemLp u 2 (volume.restrict (parabolicCylinder d r)) :=
    hu.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hr.le hrR) le_rfl)
  set η := scalarRms volume (parabolicCylinder d (r / 2)) (fun z => u z - w.toFun z) with hηdef
  have key : ∀ p : caloricPolys A k, caloricFlatness A k u (θ * r) - C * η ≤
      a * scalarRms volume (parabolicCylinder d r) (fun z => u z - (p : Vec d × ℝ → ℝ) z) := by
    intro p
    obtain ⟨p', hp', h1⟩ := himp A hsym hA θ hθ0 hθ4 r hr u hur w hw p.1 p.2
    have h2 := caloricFlatness_le u (θ * r) hp'
    rw [← hηdef] at h1
    linarith
  have : Nonempty (caloricPolys A k) := ⟨⟨_, zero_mem_caloricPolys A k⟩⟩
  have hinf : caloricFlatness A k u (θ * r) - C * η ≤ a * caloricFlatness A k u r := by
    unfold caloricFlatness
    rw [Real.mul_iInf_of_nonneg ha0]
    exact le_ciInf key
  have hF0 := caloricFlatness_nonneg A k u r
  have h3 : C * η ≤ C * (K * r ^ (-α) * cylinderOscillation u r) :=
    mul_le_mul_of_nonneg_left hη hC0
  have h4 : a * caloricFlatness A k u r ≤
      1 / 4 * θ ^ ((k : ℝ) + 1 - α / 2) * caloricFlatness A k u r :=
    mul_le_mul_of_nonneg_right hale hF0
  nlinarith

/-- **Lemma 8.11 at `α = 0`** (AKM 19740-19762, `K ≥ 1`), given the step `w - p` of row T3
(`caloricPolys_subWeakSolution_statement`) and (8.33) for `k` (`caloricPolyApproximation_statement`),
with `θ = ¼`.

ROUTE DEVIATION (erratum 8.11-α0): the statement of Lemma 8.11 allows `α ∈ [0, 1]` (AKM 19740), and
its proof is "similar to that of Lemma 3.6" (AKM 19762), whose last step chooses
`θ = (C_k 2^{2+d/2})^{-2/α}` (AKM 5662) so that the factor `C₁ (2θ)^{k+1} 2^{(d+2)/2}` of the
improvement step is at most `¼ θ^{k+1-α/2}`. At `α = 0` this `θ` is undefined, and the inequality
`C₁ (2θ)^{k+1} 2^{(d+2)/2} ≤ ¼ θ^{k+1}` fails for every `θ` once `C₁ ≥ 1`. Replacement (option (b),
approved by lc-coord, 9 Dec): the same improvement step (`exists_caloricPoly_improvement`) at the
fixed `θ = ¼`, then `inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(Q_r)} ≤ ‖u - (u)_{Q_r}‖_{L̲²(Q_r)}` (the constant
`(u)_{Q_r}` lies in `Ā_k`) and `K ≥ 1` move the factor of the improvement step into the constant of
the oscillation term. -/
theorem lemma_8_11_zero (hT3 : caloricPolys_subWeakSolution_statement d) {Λ : ℝ} {k : ℕ}
    (hT6 : caloricPolyApproximation_statement d Λ k) : lemma_8_11_zero_statement d Λ k := by
  obtain ⟨C₁, hC₁, himp⟩ := exists_caloricPoly_improvement hT3 hT6
  set θ : ℝ := 1 / 4 with hθdef
  have hθ0 : 0 < θ := by norm_num [hθdef]
  have hθ4 : θ ≤ 1 / 4 := le_of_eq hθdef
  set a : ℝ := C₁ * (2 * θ) ^ (k + 1) * Real.sqrt (2 ^ (d + 2)) with ha
  have ha0 : 0 ≤ a := by positivity
  set C : ℝ := Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) + C₁ * (2 * θ) ^ (k + 1) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨θ, C + a, hθ0, by norm_num [hθdef], by positivity, ?_⟩
  intro A hsym hA K X R hK hX u hu hyp r hXr hrR
  have hr : 0 < r := by linarith
  obtain ⟨w, hw, hη⟩ := hyp r hXr hrR
  rw [neg_zero, Real.rpow_zero, mul_one] at hη
  have hur : MemLp u 2 (volume.restrict (parabolicCylinder d r)) :=
    hu.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hr.le hrR) le_rfl)
  set η := scalarRms volume (parabolicCylinder d (r / 2)) (fun z => u z - w.toFun z) with hηdef
  -- the improvement step at `θ = ¼`, through every `p ∈ Ā_k`, then the infimum
  have key : ∀ p : caloricPolys A k, caloricFlatness A k u (θ * r) - C * η ≤
      a * scalarRms volume (parabolicCylinder d r) (fun z => u z - (p : Vec d × ℝ → ℝ) z) := by
    intro p
    obtain ⟨p', hp', h1⟩ := himp A hsym hA θ hθ0 hθ4 r hr u hur w hw p.1 p.2
    have h2 := caloricFlatness_le u (θ * r) hp'
    have h1' : scalarRms volume (parabolicCylinder d (θ * r)) (fun z => u z - p' z) ≤
        a * scalarRms volume (parabolicCylinder d r) (fun z => u z - (p : Vec d × ℝ → ℝ) z) +
          C * η := h1
    linarith
  have : Nonempty (caloricPolys A k) := ⟨⟨_, zero_mem_caloricPolys A k⟩⟩
  have hinf : caloricFlatness A k u (θ * r) - C * η ≤ a * caloricFlatness A k u r := by
    unfold caloricFlatness
    rw [Real.mul_iInf_of_nonneg ha0]
    exact le_ciInf key
  -- the constant `(u)_{Q_r}` lies in `Ā_k`: the flatness is at most the oscillation
  have hfo : caloricFlatness A k u r ≤ cylinderOscillation u r :=
    caloricFlatness_le u r (const_mem_caloricPolys A k (⨍ y in parabolicCylinder d r, u y))
  have hosc0 : 0 ≤ cylinderOscillation u r := Real.sqrt_nonneg _
  have hKo : cylinderOscillation u r ≤ K * cylinderOscillation u r :=
    le_mul_of_one_le_left hosc0 hK
  have h3 : C * η ≤ C * (K * cylinderOscillation u r) := mul_le_mul_of_nonneg_left hη hC0
  have h4 : a * caloricFlatness A k u r ≤ a * (K * cylinderOscillation u r) :=
    mul_le_mul_of_nonneg_left (hfo.trans hKo) ha0
  have h5 : 0 ≤ 1 / 4 * θ ^ ((k : ℝ) + 1) * caloricFlatness A k u r :=
    mul_nonneg (by positivity) (caloricFlatness_nonneg A k u r)
  nlinarith

end Lemma811

end QSH
