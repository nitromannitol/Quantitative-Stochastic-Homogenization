import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma85Boundary
import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma86
import QuantitativeStochasticHomogenization.Ch08.Sec02.Expansion

/-!
# Section 8.2: proof of Theorem 8.3

Armstrong–Kuusi–Mourrat, Section 8.2, the proof of Theorem 8.3 (AKM 19460-19466): the estimate
(8.21) from Lemmas 8.5 and 8.6, by the triangle inequality through the expansion `w^ε` of (8.14).
With `X = ‖u^ε - w^ε‖_{H̲¹_par(I × U)}` (Lemma 8.5) and the three terms of Lemma 8.6:

* `‖u^ε - u‖_{L̲²} ≤ ‖u^ε - w^ε‖_{L̲²} + ‖w^ε - u‖_{L̲²}`;
* `‖∇(u^ε - u)‖_{L̲²(I; H̲⁻¹(U))} ≤ C ‖∇(u^ε - w^ε)‖_{L̲²(I × U)} + ‖∇(w^ε - u)‖_{L̲²(I; H̲⁻¹(U))}`;
* `‖a^ε∇u^ε - aBar∇u‖_{L̲²(I; H̲⁻¹(U))} ≤ C Λ ‖∇(u^ε - w^ε)‖_{L̲²(I × U)} +
  ‖a^ε∇w^ε - aBar∇u‖_{L̲²(I; H̲⁻¹(U))}`;

and `r^{-2-(2+d)/2} ≤ r^{-3-(2+d)/2}` for `r < 1`. The functions of time `t ↦ ‖F(·, t)‖_{H̲⁻¹(U)}`
are not known to be measurable; the time norm is a lower integral, and the triangle inequality
for it holds when one of the two summands is measurable (`timeMeanL2_add_le_of_aemeasurable`).

* `theorem_8_3_of_inputs`: Theorem 8.3 from the global Meyers estimate (8.17) and the existence of
  the expansion in `H¹_par` (`expansion_exists_statement`);
* `theorem_8_3_of_meyers`: Theorem 8.3 from (8.17), with `expansion_exists`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The time norm -/

/-- **The triangle inequality for `timeMeanL2` with one measurable summand**: for `h₁` measurable
and any `h₂`, `(⨍_I (h₁ + h₂)²)^{1/2} ≤ (⨍_I h₁²)^{1/2} + (⨍_I h₂²)^{1/2}` (lower integrals). -/
theorem timeMeanL2_add_le_of_aemeasurable {I : Set ℝ} {h₁ h₂ : ℝ → ℝ≥0∞}
    (h₁m : AEMeasurable h₁ (volume.restrict I)) :
    timeMeanL2 I (fun t => h₁ t + h₂ t) ≤ timeMeanL2 I h₁ + timeMeanL2 I h₂ := by
  obtain ⟨g, hgm, hgle, hgeq⟩ :=
    exists_measurable_le_lintegral_eq (volume.restrict I) (fun t => (h₁ t + h₂ t) ^ 2)
  set s : ℝ → ℝ≥0∞ := fun t => g t ^ (1 / 2 : ℝ) with hs
  have hs2 : ∀ t, s t ^ 2 = g t := fun t => by
    show (g t ^ (1 / 2 : ℝ)) ^ 2 = g t
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsle : ∀ t, s t ≤ h₁ t + h₂ t := fun t => by
    have h := ENNReal.rpow_le_rpow (hgle t) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have e : ((h₁ t + h₂ t) ^ 2) ^ (1 / 2 : ℝ) = h₁ t + h₂ t := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    exact h.trans_eq e
  have hmm : AEMeasurable (fun t => s t - h₁ t) (volume.restrict I) :=
    (hgm.pow_const _).aemeasurable.sub h₁m
  have hint : ∫⁻ t in I, (h₁ t + h₂ t) ^ 2 = ∫⁻ t in I, s t ^ 2 := by
    rw [hgeq]
    exact lintegral_congr fun t => (hs2 t).symm
  have heq : timeMeanL2 I (fun t => h₁ t + h₂ t) = timeMeanL2 I s := by
    unfold timeMeanL2
    rw [hint]
  rw [heq]
  calc timeMeanL2 I s ≤ timeMeanL2 I (fun t => h₁ t + (s t - h₁ t)) :=
        timeMeanL2_mono_ae (ae_of_all _ fun t => by
          rw [add_comm]
          exact le_tsub_add)
    _ ≤ timeMeanL2 I h₁ + timeMeanL2 I (fun t => s t - h₁ t) := timeMeanL2_add_le h₁m hmm
    _ ≤ timeMeanL2 I h₁ + timeMeanL2 I h₂ :=
        add_le_add le_rfl (timeMeanL2_mono_ae (ae_of_all _ fun t => tsub_le_iff_left.2 (hsle t)))

theorem timeMeanL2_const_mul (I : Set ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ℝ → ℝ≥0∞) :
    timeMeanL2 I (fun t => c * h t) = c * timeMeanL2 I h := by
  unfold timeMeanL2
  simp_rw [mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc), mul_left_comm,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-! ## Elementary bounds -/

private theorem abs_apply_le_euclideanNorm_t83 (v : Vec d) (j : Fin d) :
    |v j| ≤ euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))
    (Finset.mem_univ j)

/-- `|(a(x) v)_i| ≤ d |Λ| |v|`. -/
theorem abs_coefficient_mulVec_apply_le {Λ : ℝ} (a : CoefficientField d Λ) (x v : Vec d)
    (i : Fin d) : |(a x).mulVec v i| ≤ d * |Λ| * euclideanNorm v := by
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ j, a x i j * v j| ≤ ∑ j, |a x i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, |Λ| * euclideanNorm v := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul ((abs_coefficient_entry_le a x i j).trans (le_abs_self Λ))
          (abs_apply_le_euclideanNorm_t83 v j) (abs_nonneg _) (abs_nonneg _)
    _ = d * |Λ| * euclideanNorm v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The components of `a(·/ε) v` are in `L²(V)` when those of `v` are. -/
theorem memLp_spaceTime_coefficient_mulVec {Λ : ℝ} (a : CoefficientField d Λ) {ε : ℝ} (hε : 0 < ε)
    {V : Set (Vec d × ℝ)} {v : Vec d × ℝ → Vec d}
    (hv : ∀ j, MemLp (fun z => v z j) 2 (volume.restrict V)) (i : Fin d) :
    MemLp (fun z => (a (ε⁻¹ • z.1)).mulVec (v z) i) 2 (volume.restrict V) := by
  have hent : ∀ j, AEStronglyMeasurable (fun z : Vec d × ℝ => a (ε⁻¹ • z.1) i j)
      (volume.restrict V) := by
    intro j
    have h1 : LocallyIntegrable (fun x : Vec d => a (ε⁻¹ • x) i j) volume := by
      have h := LocallyIntegrableOn.comp_smul_preimage (inv_pos.2 hε)
        ((a.locally_integrable i j).locallyIntegrableOn Set.univ)
      rw [← locallyIntegrableOn_univ]
      simpa using h
    have h2 : AEStronglyMeasurable (fun z : Vec d × ℝ => a (ε⁻¹ • z.1) i j)
        ((volume : Measure (Vec d)).prod (volume : Measure ℝ)) :=
      h1.aestronglyMeasurable.comp_fst
    rw [← Measure.volume_eq_prod] at h2
    exact h2.restrict
  have e : (fun z => (a (ε⁻¹ • z.1)).mulVec (v z) i) =
      fun z => ∑ j, a (ε⁻¹ • z.1) i j * v z j := by
    funext z
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  refine memLp_finsetSum Finset.univ fun j _ => ?_
  refine ((hv j).const_mul Λ).of_le ((hent j).mul (hv j).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_coefficient_entry_le a _ i j).trans (le_abs_self Λ))
    (abs_nonneg _)

/-- The components of `A v` are in `L²(V)` when those of `v` are, for a constant matrix `A`. -/
theorem memLp_mulVec_const (A : Mat d) {V : Set (Vec d × ℝ)} {v : Vec d × ℝ → Vec d}
    (hv : ∀ j, MemLp (fun z => v z j) 2 (volume.restrict V)) (i : Fin d) :
    MemLp (fun z => A.mulVec (v z) i) 2 (volume.restrict V) := by
  have e : (fun z => A.mulVec (v z) i) = fun z => ∑ j, A i j * v z j := by
    funext z
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact memLp_finsetSum Finset.univ fun j _ => (hv j).const_mul _

/-- The triangle inequality for `‖·‖_{L̲²(V)}`. -/
theorem ofReal_scalarRms_sub_le {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    {f g h : Vec d × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict V))
    (hg : MemLp g 2 (volume.restrict V)) (hh : MemLp h 2 (volume.restrict V)) :
    ENNReal.ofReal (scalarRms volume V (fun z => f z - g z)) ≤
      ENNReal.ofReal (scalarRms volume V (fun z => f z - h z)) +
        ENNReal.ofReal (scalarRms volume V (fun z => h z - g z)) := by
  rw [ofReal_scalarRms_eq_spaceTimeMeanLpNorm (f := fun z => f z - g z) hV0 (hf.sub hg),
    ofReal_scalarRms_eq_spaceTimeMeanLpNorm (f := fun z => f z - h z) hV0 (hf.sub hh),
    ofReal_scalarRms_eq_spaceTimeMeanLpNorm (f := fun z => h z - g z) hV0 (hh.sub hg)]
  unfold spaceTimeMeanLpNorm
  have e : (fun z => f z - g z) = (fun z => f z - h z) + (fun z => h z - g z) := by
    funext z
    simp only [Pi.add_apply]
    ring
  rw [e]
  exact eLpNorm_add_le one_le_two

/-! ## The `H̲⁻¹(U)` norms -/

/-- The triangle inequality `‖A - B‖_{H̲⁻¹(U)} ≤ ‖A - C‖_{H̲⁻¹(U)} + ‖C - B‖_{H̲⁻¹(U)}` for vector
fields, summed over the components. -/
theorem vectorNegativeSobolevOneNorm_sub_le {U : Set (Vec d)} {A B C : Vec d → Vec d}
    (h₁ : ∀ i, IntegrableOn (fun x => A x i - C x i) U)
    (h₂ : ∀ i, IntegrableOn (fun x => C x i - B x i) U) :
    vectorNegativeSobolevOneNorm 2 U (fun x => A x - B x) ≤
      vectorNegativeSobolevOneNorm 2 U (fun x => A x - C x) +
        vectorNegativeSobolevOneNorm 2 U (fun x => C x - B x) := by
  unfold vectorNegativeSobolevOneNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := negativeSobolevOneNorm_add_add_le (s := 2) (F₁ := 0) (F₂ := 0) (h₁ i) (h₂ i)
    (fun _ => integrableOn_zero) (fun _ => integrableOn_zero)
  have hL : negativeSobolevOneNorm 2 U (fun x => (A x - B x) i) 0 =
      negativeSobolevOneNorm 2 U (fun x => (A x i - C x i) + (C x i - B x i))
        (fun x => (0 : Vec d → Vec d) x + (0 : Vec d → Vec d) x) := by
    congr 1
    · funext x
      simp only [Pi.sub_apply]
      ring
    · funext x
      simp
  exact (le_of_eq hL).trans h

/-- **The `L²(I; H̲⁻¹(U))` norm by the `L̲²` norm, with a measurable majorant**: if
`|G_i| ≤ c |H|` with `G`, `H` in `L²(U × I)`, then at almost every time
`‖G(·, t)‖_{H̲⁻¹(U)} ≤ m(t)` for a measurable `m` with
`(⨍_I m²)^{1/2} = d |U|^{1/d} c ‖H‖_{L̲²(U × I)}`. -/
theorem exists_vectorNegativeSobolevOneNorm_le_of_le {U : Set (Vec d)} {I : Set ℝ}
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) (hV0 : volume (U ×ˢ I) ≠ 0)
    {G H : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ I)))
    (hH : ∀ i, MemLp (fun z => H z i) 2 (volume.restrict (U ×ˢ I))) {c : ℝ}
    (hle : ∀ z i, |G z i| ≤ c * euclideanNorm (H z)) :
    ∃ m : ℝ → ℝ≥0∞, AEMeasurable m (volume.restrict I) ∧
      (∀ᵐ t ∂(volume.restrict I), vectorNegativeSobolevOneNorm 2 U (fun x => G (x, t)) ≤ m t) ∧
      timeMeanL2 I m = ENNReal.ofReal (d * (volume U).toReal ^ ((1 : ℝ) / d) * c) *
        ENNReal.ofReal (vectorRms volume (U ×ˢ I) H) := by
  set n : Vec d × ℝ → ℝ := fun z => euclideanNorm (H z) with hn
  have hnm : AEStronglyMeasurable n (volume.restrict (U ×ˢ I)) := by
    have hs : AEStronglyMeasurable (fun z => euclideanSq (H z)) (volume.restrict (U ×ˢ I)) := by
      simp only [euclideanSq, dot]
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hH i).aestronglyMeasurable.mul (hH i).aestronglyMeasurable
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hs
  have hnL : MemLp n 2 (volume.restrict (U ×ˢ I)) := by
    refine (memLp_finsetSum (f := fun i z => |H z i|) Finset.univ
      fun i _ => (hH i).abs).of_le hnm (ae_of_all _ fun z => ?_)
    have hnn : 0 ≤ n z := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact euclideanNorm_le_sum_abs_apply _
  obtain ⟨hmeas, heq⟩ := timeMeanL2_eLpMeanNormOn_eq hU0 hUt hnm
  set K := ENNReal.ofReal (d * (volume U).toReal ^ ((1 : ℝ) / d) * c) with hK
  refine ⟨fun t => K * PDE.eLpMeanNormOn U 2 (fun x => n (x, t)), hmeas.const_mul _, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 fun i => ae_memLp_slice (hG i), ae_memLp_slice hnL]
      with t hGt hnt
    unfold vectorNegativeSobolevOneNorm
    have hp : 0 ≤ (volume U).toReal ^ ((1 : ℝ) / d) :=
      Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hone : ∀ i, negativeSobolevOneNorm 2 U (fun x => G (x, t) i) 0 ≤
        ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
          (ENNReal.ofReal c * PDE.eLpMeanNormOn U 2 (fun x => n (x, t))) := by
      intro i
      refine (negativeSobolevOneNorm_two_le hU0 hUt (hGt i)).trans ?_
      have hfin : PDE.eLpMeanNormOn U 2 (fun x => G (x, t) i) ≠ ⊤ := by
        unfold PDE.eLpMeanNormOn PDE.normalizedVolumeOn
        exact ((hGt i).smul_measure (ENNReal.inv_ne_top.2 hU0)).eLpNorm_ne_top
      rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal hfin]
      gcongr
      unfold PDE.eLpMeanNormOn
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hGt i).aestronglyMeasurable.smul_measure _) (ae_of_all _ fun x => ?_) 2
      have hnn : 0 ≤ n (x, t) := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
      exact hle (x, t) i
    refine (Finset.sum_le_sum fun i _ => hone i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK,
      ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg d) hp),
      ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
    ring
  · have e : scalarRms volume (U ×ˢ I) n = vectorRms volume (U ×ˢ I) H := by
      have : (fun z => n z ^ 2) = fun z => euclideanSq (H z) := funext fun z => by
        show euclideanNorm (H z) ^ 2 = euclideanSq (H z)
        rw [euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg' _)]
      simp only [scalarRms, vectorRms, this]
    rw [timeMeanL2_const_mul I ENNReal.ofReal_ne_top, heq,
      ← ofReal_scalarRms_eq_spaceTimeMeanLpNorm hV0 hnL, e]

/-- **The triangle inequality in `L²(I; H̲⁻¹(U))` with an `L²` term**: if `|(A - C)_i| ≤ c |H|`,
then `‖A - B‖_{L̲²(I; H̲⁻¹(U))} ≤ d |U|^{1/d} c ‖H‖_{L̲²(U × I)} + ‖C - B‖_{L̲²(I; H̲⁻¹(U))}`. -/
theorem timeVectorNegativeSobolevNorm_sub_le {U : Set (Vec d)} {I : Set ℝ}
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) (hV0 : volume (U ×ˢ I) ≠ 0)
    {A B C H : Vec d × ℝ → Vec d}
    (hAC : ∀ i, MemLp (fun z => A z i - C z i) 2 (volume.restrict (U ×ˢ I)))
    (hCB : ∀ i, MemLp (fun z => C z i - B z i) 2 (volume.restrict (U ×ˢ I)))
    (hH : ∀ i, MemLp (fun z => H z i) 2 (volume.restrict (U ×ˢ I))) {c : ℝ}
    (hle : ∀ z i, |A z i - C z i| ≤ c * euclideanNorm (H z)) :
    timeVectorNegativeSobolevNorm I U (fun z => A z - B z) ≤
      ENNReal.ofReal (d * (volume U).toReal ^ ((1 : ℝ) / d) * c) *
          ENNReal.ofReal (vectorRms volume (U ×ˢ I) H) +
        timeVectorNegativeSobolevNorm I U (fun z => C z - B z) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUt
  obtain ⟨m, hmm, hm, hmT⟩ := exists_vectorNegativeSobolevOneNorm_le_of_le hU0 hUt hV0
    (G := fun z => A z - C z) hAC hH hle
  rw [timeVectorNegativeSobolevNorm_eq_timeMeanL2, timeVectorNegativeSobolevNorm_eq_timeMeanL2,
    ← hmT]
  refine (timeMeanL2_mono_ae ?_).trans (timeMeanL2_add_le_of_aemeasurable hmm)
  filter_upwards [hm, ae_all_iff.2 fun i => ae_memLp_slice (hAC i),
    ae_all_iff.2 fun i => ae_memLp_slice (hCB i)] with t ht h1 h2
  exact (vectorNegativeSobolevOneNorm_sub_le (A := fun x => A (x, t)) (B := fun x => B (x, t))
    (C := fun x => C (x, t)) (fun i => (h1 i).integrable one_le_two)
    (fun i => (h2 i).integrable one_le_two)).trans (add_le_add ht le_rfl)

/-! ## Theorem 8.3 -/

/-- **Theorem 8.3, the estimate (8.21)** (AKM 19460-19466), from the global Meyers estimate (8.17)
and the existence of the expansion `w^ε` of (8.14) in `H¹_par(I × U)`: Lemmas 8.5 (`lemma_8_5`) and
8.6 (`lemma_8_6_of_inputs`) with the cutoff `η` of (8.15) (`exists_cauchyDirichletCutoff`) and the
triangle inequality through `w^ε`; `δ₀` is the smaller of the exponents of the two lemmas. -/
theorem theorem_8_3_of_inputs (h3 : meyers_8_17_statement) (hA : expansion_exists_statement) :
    theorem_8_3_statement := by
  intro d Λ hd U hUL hUsub
  obtain ⟨δ₅, hδ₅, h5⟩ := lemma_8_5 h3 d Λ hd U hUL hUsub
  obtain ⟨δ₆, hδ₆, h6⟩ := lemma_8_6_of_inputs h3 d Λ hd U hUL hUsub
  obtain ⟨K₀, hK₀, hcut⟩ := exists_cauchyDirichletCutoff d
  refine ⟨min δ₅ δ₆, lt_min hδ₅ hδ₆, fun δ hδ hδm t₀ t₁ ht₀ ht₀₁ ht₁ => ?_⟩
  obtain ⟨C₅, hC₅, H5⟩ :=
    h5 δ hδ (hδm.trans (min_le_left _ _)) t₀ t₁ ht₀ ht₀₁ ht₁ K₀ hK₀
  obtain ⟨C₆, hC₆, H6⟩ :=
    h6 δ hδ (hδm.trans (min_le_right _ _)) t₀ t₁ ht₀ ht₀₁ ht₁ K₀ hK₀
  have hd0 : 0 < d := by omega
  have hU : IsOpen U := hUL.1
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  have hU0 : volume U ≠ 0 := hU.measure_ne_zero volume hUL.2.1.nonempty
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hVeq : volume (U ×ˢ Ioo t₀ t₁) = volume U * ENNReal.ofReal (t₁ - t₀) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have hV0 : volume (U ×ˢ Ioo t₀ t₁) ≠ 0 := by
    rw [hVeq]
    exact mul_ne_zero hU0 (ENNReal.ofReal_pos.2 (by linarith)).ne'
  by_cases hΛ : 1 ≤ Λ
  swap
  · refine ⟨1, one_pos, fun a aBar _ haBar => ?_⟩
    exfalso
    have h := haBar (unitVector ⟨0, hd0⟩)
    have h1 : euclideanSq (unitVector (⟨0, hd0⟩ : Fin d)) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [h1] at h
    linarith [h.1.trans h.2]
  set p : ℝ := (volume U).toReal ^ ((1 : ℝ) / d) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set c₁ : ℝ := d * p * 1 with hc₁
  set c₂ : ℝ := d * p * (d * |Λ|) with hc₂
  have hc₁0 : 0 ≤ c₁ := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hp0) zero_le_one
  have hc₂0 : 0 ≤ c₂ := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hp0)
    (mul_nonneg (Nat.cast_nonneg d) (abs_nonneg Λ))
  have hs0 : 0 ≤ 1 + c₁ + c₂ := by linarith
  refine ⟨(1 + c₁ + c₂) * C₅ + C₆, add_pos_of_nonneg_of_pos (mul_nonneg hs0 hC₅.le) hC₆, ?_⟩
  intro a aBar hsym haBar φ Dφ hφ ε hε hε2 f G hfG uε u hDirε huε hDir hu r hεr hr1
  have hr : 0 < r := hε.trans_le hεr
  obtain ⟨η, hη⟩ := hcut U hUb t₀ t₁ r K₀ hr le_rfl
  obtain ⟨w, hw⟩ := hA d Λ hd hΛ U hU hUsub t₀ t₁ r K₀ hr hK₀.le a aBar hsym haBar φ Dφ hφ ε hε
    η hη u hu
  have h5' := H5 a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG uε u hDirε huε hDir hu
    w hw
  have h6' := H6 a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG u hDir hu w hw
  set V := U ×ˢ Ioo t₀ t₁ with hV
  set E := cauchyDirichletCorrectorError a aBar ε φ Dφ with hE
  set P := parabolicSobolevNorm V (ENNReal.ofReal (2 + δ)) f.toFun f.grad G with hP
  set R₅ := ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
    ENNReal.ofReal (r ^ (-(3 + (2 + (d : ℝ)) / 2))) * E with hR₅
  set X := parH1Norm U (Ioo t₀ t₁) (fun z => uε.toFun z - w.toFun z)
    (fun z => uε.grad z - w.grad z) with hX
  -- the factor of Lemma 8.6 is at most the factor of Lemma 8.5
  have hR : ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
      ENNReal.ofReal (r ^ (-(2 + (2 + (d : ℝ)) / 2))) * E ≤ R₅ := by
    rw [hR₅]
    gcongr ENNReal.ofReal ?_ + ENNReal.ofReal ?_ * _
    · exact le_rfl
    · exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  -- the two terms of `X`
  have hSX : ENNReal.ofReal (scalarRms volume V (fun z => uε.toFun z - w.toFun z)) ≤ X := by
    rw [hX, parH1Norm, add_assoc]
    exact le_self_add
  have hGX : ENNReal.ofReal (vectorRms volume V (fun z => uε.grad z - w.grad z)) ≤ X := by
    rw [hX, parH1Norm]
    exact le_add_right le_add_self
  -- the three triangle inequalities
  have hH : ∀ i, MemLp (fun z => (uε.grad z - w.grad z) i) 2 (volume.restrict V) := fun i =>
    (uε.gradMemL2 i).sub (w.gradMemL2 i)
  have hS := ofReal_scalarRms_sub_le hV0 uε.memL2 u.memL2 w.memL2
  have hT₁ := timeVectorNegativeSobolevNorm_sub_le hU0 hUt hV0
    (A := uε.grad) (B := u.grad) (C := w.grad) (H := fun z => uε.grad z - w.grad z)
    (fun i => (uε.gradMemL2 i).sub (w.gradMemL2 i)) (fun i => (w.gradMemL2 i).sub (u.gradMemL2 i))
    hH (c := 1) (fun z i => by
      rw [one_mul]
      exact abs_apply_le_euclideanNorm_t83 (uε.grad z - w.grad z) i)
  have hT₂ := timeVectorNegativeSobolevNorm_sub_le hU0 hUt hV0
    (A := fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z)) (B := fun z => aBar.mulVec (u.grad z))
    (C := fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z)) (H := fun z => uε.grad z - w.grad z)
    (fun i => (memLp_spaceTime_coefficient_mulVec a hε uε.gradMemL2 i).sub
      (memLp_spaceTime_coefficient_mulVec a hε w.gradMemL2 i))
    (fun i => (memLp_spaceTime_coefficient_mulVec a hε w.gradMemL2 i).sub
      (memLp_mulVec_const aBar u.gradMemL2 i))
    hH (c := d * |Λ|) (fun z i => by
      have e : (a (ε⁻¹ • z.1)).mulVec (uε.grad z) i - (a (ε⁻¹ • z.1)).mulVec (w.grad z) i =
          (a (ε⁻¹ • z.1)).mulVec (uε.grad z - w.grad z) i := by
        rw [Matrix.mulVec_sub]
        rfl
      exact (le_of_eq (congrArg abs e)).trans (abs_coefficient_mulVec_apply_le a _ _ i))
  -- assembly
  set N := ENNReal.ofReal (vectorRms volume V (fun z => uε.grad z - w.grad z)) with hN
  calc ENNReal.ofReal (scalarRms volume V (fun z => uε.toFun z - u.toFun z)) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => uε.grad z - u.grad z) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
            (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z) - aBar.mulVec (u.grad z))
        ≤ (ENNReal.ofReal (scalarRms volume V (fun z => uε.toFun z - w.toFun z)) +
            ENNReal.ofReal (scalarRms volume V (fun z => w.toFun z - u.toFun z))) +
          (ENNReal.ofReal c₁ * N +
            timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => w.grad z - u.grad z)) +
          (ENNReal.ofReal c₂ * N +
            timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
              (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z) - aBar.mulVec (u.grad z))) :=
        add_le_add (add_le_add hS hT₁) hT₂
    _ = (ENNReal.ofReal (scalarRms volume V (fun z => uε.toFun z - w.toFun z)) +
            ENNReal.ofReal c₁ * N + ENNReal.ofReal c₂ * N) +
          (ENNReal.ofReal (scalarRms volume V (fun z => w.toFun z - u.toFun z)) +
            timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => w.grad z - u.grad z) +
            timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
              (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z) - aBar.mulVec (u.grad z))) := by
        ring
    _ ≤ (X + ENNReal.ofReal c₁ * X + ENNReal.ofReal c₂ * X) +
          ENNReal.ofReal C₆ * R₅ * P := by
        gcongr
        exact h6'.trans (by gcongr)
    _ = (1 + ENNReal.ofReal c₁ + ENNReal.ofReal c₂) * X + ENNReal.ofReal C₆ * R₅ * P := by
        ring
    _ ≤ (1 + ENNReal.ofReal c₁ + ENNReal.ofReal c₂) * (ENNReal.ofReal C₅ * R₅ * P) +
          ENNReal.ofReal C₆ * R₅ * P := by
        gcongr
    _ = ENNReal.ofReal ((1 + c₁ + c₂) * C₅ + C₆) * R₅ * P := by
        rw [ENNReal.ofReal_add (mul_nonneg hs0 hC₅.le) hC₆.le, ENNReal.ofReal_mul hs0,
          ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ 1 + c₁) hc₂0,
          ENNReal.ofReal_add zero_le_one hc₁0, ENNReal.ofReal_one]
        ring

/-- **Theorem 8.3, the estimate (8.21)** (AKM 19460-19466), from the global Meyers estimate
(8.17): `theorem_8_3_of_inputs` with the expansion of (8.14) in `H¹_par(I × U)`
(`expansion_exists`). -/
theorem theorem_8_3_of_meyers (h3 : meyers_8_17_statement) : theorem_8_3_statement :=
  theorem_8_3_of_inputs h3 expansion_exists

end QSH
