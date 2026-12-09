import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma84Identity
import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma84Multipliers
import QuantitativeStochasticHomogenization.Ch08.Sec02.ParabolicResidual
import QuantitativeStochasticHomogenization.Ch08.Sec02.Cutoff
import QuantitativeStochasticHomogenization.Ch08.Sec02.EnergyBound
import QuantitativeStochasticHomogenization.AppB.DivergenceRepresentation

/-!
# Section 8.2: Lemma 8.4

Armstrong–Kuusi–Mourrat, Section 8.2, Lemma 8.4 (AKM 19164-19318), from the identity of the proof
(`Lemma84Identity.lean`), the multipliers `η ∂_{x_k} u` ((8.15), (8.16): `Lemma84Multipliers.lean`)
and the global Meyers estimate (8.17) as a hypothesis.

The proof in the book's order:

1. the identity `(∂ₜ - ∇·a^ε∇)w^ε = g + ∇·F` (`lemma84_weak_identity`) gives
   `‖(∂ₜ - ∇·a^ε∇)w^ε‖_{L̲²(I; H̲⁻¹(U))} ≤ (⨍_I ‖g(·, t) + ∇·F(·, t)‖²_{H̲⁻¹(U)} dt)^{1/2}`
   (`parabolicResidualNorm_lemma84_le`), with the source `g` and the field `F` integrable on
   `U × I`;
2. the four terms of the right side are bounded with (8.15), (8.16) and the definition of
   `E(ε)`; the factor `‖∇u‖_{L̲²(I × U)}` of the first three by the energy estimate
   (`vectorRms_grad_le_of_parabolicDirichlet`, the right side of (8.16) as corrected by E3) and
   `‖∇f‖_{L̲²} + ‖G‖_{L̲²} ≤ ‖f‖_{W̲^{1,2+δ}_par}` (`ofReal_vectorRms_add_le_parabolicSobolevNorm`),
   the fourth with (8.17).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Integrability on `U × I` -/

/-- A bounded measurable factor preserves integrability. -/
private theorem integrable_bdd_mul_l84b {μ : Measure (Vec d × ℝ)} {c g : Vec d × ℝ → ℝ}
    (hg : Integrable g μ) (hc : AEStronglyMeasurable c μ) {M : ℝ} (hM : ∀ᵐ z ∂μ, |c z| ≤ M) :
    Integrable (fun z => c z * g z) μ :=
  (hg.norm.const_mul M).mono' (hc.mul hg.aestronglyMeasurable) (hM.mono fun z hz => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _))

private theorem restrict_prod_l84b (U : Set (Vec d)) (t₀ t₁ : ℝ) :
    volume.restrict (U ×ˢ Ioo t₀ t₁) =
      (volume.restrict U).prod (volume.restrict (Ioo t₀ t₁)) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- `f(x)` is integrable on `U × I` for `f ∈ L¹_loc(ℝ^d)` and `U` bounded. -/
private theorem integrableOn_fst_l84b {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (t₀ t₁ : ℝ) {f : Vec d → ℝ} (hf : LocallyIntegrable f volume) :
    IntegrableOn (fun z : Vec d × ℝ => f z.1) (U ×ˢ Ioo t₀ t₁) := by
  have hfU : IntegrableOn f U :=
    (hf.integrableOn_isCompact hUb.isCompact_closure).mono_set subset_closure
  have : IsFiniteMeasure (volume.restrict (Ioo t₀ t₁)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  show Integrable _ _
  rw [restrict_prod_l84b]
  exact hfU.comp_fst _

/-- `f(x) m(x, t)` is integrable on `U × I` for `f ∈ L¹_loc(ℝ^d)` and `m` bounded and measurable
on `U × I`. -/
private theorem integrableOn_fst_mul_l84b {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (hUm : MeasurableSet U) {t₀ t₁ : ℝ} {f : Vec d → ℝ} (hf : LocallyIntegrable f volume)
    {m : Vec d × ℝ → ℝ} (hm : AEStronglyMeasurable m (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    {M : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |m z| ≤ M) :
    IntegrableOn (fun z => f z.1 * m z) (U ×ˢ Ioo t₀ t₁) := by
  have h := integrable_bdd_mul_l84b (integrableOn_fst_l84b hUb t₀ t₁ hf) hm (M := M)
    ((ae_restrict_mem (hUm.prod measurableSet_Ioo)).mono fun z hz => hM z hz)
  exact h.congr (ae_of_all _ fun z => mul_comm _ _)

/-- Composition with `x ↦ ε⁻¹ x` preserves local integrability on `ℝ^d`. -/
private theorem locallyIntegrable_comp_inv_smul_l84b {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) {ε : ℝ} (hε : 0 < ε) :
    LocallyIntegrable (fun x => f (ε⁻¹ • x)) volume := by
  have h := LocallyIntegrableOn.comp_smul_preimage (inv_pos.2 hε)
    (hf.locallyIntegrableOn Set.univ)
  rw [← locallyIntegrableOn_univ]
  simpa using h

/-- The corrector term `Φ_k = ε φ̃^ε_{e_k}` is locally integrable. -/
private theorem locallyIntegrable_lemma84Corrector_l84b (hd : 0 < d) {Λ : ℝ}
    {a : CoefficientField d Λ} {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d}
    (hφ : IsCoordinateCorrectorFamily a φ Dφ) {ε : ℝ} (hε : 0 < ε) (k : Fin d) :
    LocallyIntegrable (lemma84Corrector ε φ k) volume := by
  have h1 : LocallyIntegrable (φ (unitVector k)) volume :=
    locallyIntegrableOn_univ.mp ((hφ k).1.2 ⟨0, hd⟩).1
  have h2 := (locallyIntegrable_comp_inv_smul_l84b h1 hε).sub
    (locallyIntegrable_const (⨍ y in triadicCube d 0, φ (unitVector k) (ε⁻¹ • y)))
  unfold lemma84Corrector cubeNormalizedCorrector
  exact h2.smul ε

/-- The entries of `a(·/ε)` are measurable on `U × I`. -/
private theorem aestronglyMeasurable_entry_l84b {Λ : ℝ} (a : CoefficientField d Λ) {ε : ℝ}
    (hε : 0 < ε) {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (t₀ t₁ : ℝ) (i j : Fin d) :
    AEStronglyMeasurable (fun z : Vec d × ℝ => a (ε⁻¹ • z.1) i j)
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
  (integrableOn_fst_l84b hUb t₀ t₁
    (locallyIntegrable_comp_inv_smul_l84b (a.locally_integrable i j) hε)).aestronglyMeasurable

/-- The derivatives of a `C¹` function on the open `U × I` are measurable there. -/
private theorem aestronglyMeasurable_fderiv_apply_l84b {U : Set (Vec d)} (hU : IsOpen U)
    {t₀ t₁ : ℝ} {Ψ : Vec d × ℝ → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ (U ×ˢ Ioo t₀ t₁)) (v : Vec d × ℝ) :
    AEStronglyMeasurable (fun z => fderiv ℝ Ψ z v) (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
  ((hΨ.continuousOn_fderiv_of_isOpen (hU.prod isOpen_Ioo) le_rfl).clm_apply
    continuousOn_const).aestronglyMeasurable (hU.measurableSet.prod measurableSet_Ioo)

/-- `|(A v)_i| ≤ ∑_j |A_{ij}| |v_j|`, bounded by `d Λ M` when `|A_{ij}| ≤ Λ` and `|v_j| ≤ M`. -/
private theorem abs_mulVec_apply_le_l84b {A : Mat d} {v : Vec d} {Λ M : ℝ}
    (hA : ∀ i j, |A i j| ≤ Λ) (hv : ∀ j, |v j| ≤ M) (i : Fin d) :
    |A.mulVec v i| ≤ d * (Λ * M) := by
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ j, A i j * v j| ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, Λ * M := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))
    _ = d * (Λ * M) := by simp

/-! ## The triangle inequality for the `H̲⁻¹(U)` norm -/

/-- `‖(f₁ + f₂) + ∇·(F₁ + F₂)‖ ≤ ‖f₁ + ∇·F₁‖ + ‖f₂ + ∇·F₂‖` for the normalized `W^{-1,s}(U)`
norm, with integrable data. -/
theorem negativeSobolevOneNorm_add_add_le {U : Set (Vec d)} {s : ℝ} {f₁ f₂ : Vec d → ℝ}
    {F₁ F₂ : Vec d → Vec d} (hf₁ : IntegrableOn f₁ U) (hf₂ : IntegrableOn f₂ U)
    (hF₁ : ∀ i, IntegrableOn (fun x => F₁ x i) U) (hF₂ : ∀ i, IntegrableOn (fun x => F₂ x i) U) :
    negativeSobolevOneNorm s U (fun x => f₁ x + f₂ x) (fun x => F₁ x + F₂ x) ≤
      negativeSobolevOneNorm s U f₁ F₁ + negativeSobolevOneNorm s U f₂ F₂ := by
  refine iSup_le fun ψ => ?_
  obtain ⟨ψ, htest, hT⟩ := ψ
  let φ : PDE.WeakTestFunction U := ⟨ψ, htest.1, htest.2.1, htest.2.2⟩
  have h1 := integrableOn_distributionPairing_integrand hf₁ hF₁ φ
  have h2 := integrableOn_distributionPairing_integrand hf₂ hF₂ φ
  have hsplit : distributionPairing U (fun x => f₁ x + f₂ x) (fun x => F₁ x + F₂ x) ψ =
      distributionPairing U f₁ F₁ ψ + distributionPairing U f₂ F₂ ψ := by
    simp only [distributionPairing, setAverage_eq, smul_eq_mul]
    rw [← mul_add, ← integral_add h1 h2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (f₁ x + f₂ x) * ψ x - dot (F₁ x + F₂ x) (gradient ψ x) =
      (f₁ x * ψ x - dot (F₁ x) (gradient ψ x)) + (f₂ x * ψ x - dot (F₂ x) (gradient ψ x))
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  rw [hsplit]
  calc ENNReal.ofReal |distributionPairing U f₁ F₁ ψ + distributionPairing U f₂ F₂ ψ|
      ≤ ENNReal.ofReal |distributionPairing U f₁ F₁ ψ| +
          ENNReal.ofReal |distributionPairing U f₂ F₂ ψ| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ ≤ negativeSobolevOneNorm s U f₁ F₁ + negativeSobolevOneNorm s U f₂ F₂ :=
        add_le_add
          (le_iSup (fun ψ : {ψ : Vec d → ℝ // IsSpatialTest U ψ ∧
            sobolevOneTestNorm (ENNReal.ofReal (s / (s - 1))) U ψ ≤ 1} =>
              ENNReal.ofReal |distributionPairing U f₁ F₁ ψ.1|) ⟨ψ, htest, hT⟩)
          (le_iSup (fun ψ : {ψ : Vec d → ℝ // IsSpatialTest U ψ ∧
            sobolevOneTestNorm (ENNReal.ofReal (s / (s - 1))) U ψ ≤ 1} =>
              ENNReal.ofReal |distributionPairing U f₂ F₂ ψ.1|) ⟨ψ, htest, hT⟩)

/-- The triangle inequality for finite sums: `‖∑_j (f_j + ∇·F_j)‖ ≤ ∑_j ‖f_j + ∇·F_j‖` for the
normalized `W^{-1,s}(U)` norm, with integrable data. -/
theorem negativeSobolevOneNorm_sum_le {ι : Type*} (S : Finset ι) {U : Set (Vec d)} {s : ℝ}
    {f : ι → Vec d → ℝ} {F : ι → Vec d → Vec d} (hf : ∀ j ∈ S, IntegrableOn (f j) U)
    (hF : ∀ j ∈ S, ∀ i, IntegrableOn (fun x => F j x i) U) :
    negativeSobolevOneNorm s U (fun x => ∑ j ∈ S, f j x) (fun x => ∑ j ∈ S, F j x) ≤
      ∑ j ∈ S, negativeSobolevOneNorm s U (f j) (F j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine iSup_le fun ψ => ?_
    simp [distributionPairing, dot]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have hS : ∀ j ∈ S, IntegrableOn (f j) U := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hFS : ∀ j ∈ S, ∀ i, IntegrableOn (fun x => F j x i) U := fun j hj =>
      hF j (Finset.mem_insert_of_mem hj)
    refine (negativeSobolevOneNorm_add_add_le (hf a (Finset.mem_insert_self a S))
      (integrable_finsetSum S hS) (hF a (Finset.mem_insert_self a S)) fun i => ?_).trans
        (add_le_add le_rfl (ih hS hFS))
    refine (integrable_finsetSum S fun j hj => hFS j hj i).congr (ae_of_all _ fun x => ?_)
    exact (Finset.sum_apply i S fun j => F j x).symm

/-- The triangle inequality for finite sums of sources. -/
theorem negativeSobolevOneNorm_sum_zero_le {ι : Type*} (S : Finset ι) {U : Set (Vec d)} {s : ℝ}
    {f : ι → Vec d → ℝ} (hf : ∀ j ∈ S, IntegrableOn (f j) U) :
    negativeSobolevOneNorm s U (fun x => ∑ j ∈ S, f j x) 0 ≤
      ∑ j ∈ S, negativeSobolevOneNorm s U (f j) 0 := by
  have h := negativeSobolevOneNorm_sum_le S (s := s) (F := fun _ _ => (0 : Vec d)) hf
    (fun _ _ _ => integrableOn_zero)
  have e : (fun x : Vec d => ∑ j ∈ S, (fun _ _ => (0 : Vec d)) j x) = 0 := by
    funext x
    simp
  rw [e] at h
  exact h

/-! ## Step 2: the four terms at each time -/

/-- The splitting of `‖∑_k (f_k + ∑_i f_{k,i}) + ∇·(H + ∑_k G_k)‖_{H̲⁻¹(U)}` into the four sums of
the proof of Lemma 8.4. -/
theorem negativeSobolevOneNorm_four_le {U : Set (Vec d)} {s : ℝ} {f₁ : Fin d → Vec d → ℝ}
    {f₂ : Fin d → Fin d → Vec d → ℝ} {G : Fin d → Vec d → Vec d} {H : Vec d → Vec d}
    (hf₁ : ∀ k, IntegrableOn (f₁ k) U) (hf₂ : ∀ k i, IntegrableOn (f₂ k i) U)
    (hG : ∀ k i, IntegrableOn (fun x => G k x i) U) (hH : ∀ i, IntegrableOn (fun x => H x i) U) :
    negativeSobolevOneNorm s U (fun x => ∑ k, (f₁ k x + ∑ i, f₂ k i x))
        (fun x => H x + ∑ k, G k x) ≤
      ∑ k, negativeSobolevOneNorm s U (f₁ k) 0 +
        ∑ k, ∑ i, negativeSobolevOneNorm s U (f₂ k i) 0 +
        ∑ k, negativeSobolevOneNorm s U (fun _ => 0) (G k) +
        negativeSobolevOneNorm s U (fun _ => 0) H := by
  have h0 : IntegrableOn (fun _ : Vec d => (0 : ℝ)) U := integrableOn_zero
  have h0v : ∀ i : Fin d, IntegrableOn (fun x => (0 : Vec d → Vec d) x i) U := fun _ =>
    integrableOn_zero
  have hs₁ : IntegrableOn (fun x => ∑ k, f₁ k x) U := integrable_finsetSum _ fun k _ => hf₁ k
  have hs₂k : ∀ k, IntegrableOn (fun x => ∑ i, f₂ k i x) U := fun k =>
    integrable_finsetSum _ fun i _ => hf₂ k i
  have hs₂ : IntegrableOn (fun x => ∑ k, ∑ i, f₂ k i x) U :=
    integrable_finsetSum _ fun k _ => hs₂k k
  have hsG : ∀ i, IntegrableOn (fun x => (∑ k, G k x) i) U := fun i =>
    (integrable_finsetSum _ fun k _ => hG k i).congr
      (ae_of_all _ fun x => (Finset.sum_apply i Finset.univ fun k => G k x).symm)
  -- the source and the field
  have e₁ : (fun x => ∑ k, (f₁ k x + ∑ i, f₂ k i x)) =
      fun x => (∑ k, f₁ k x + ∑ k, ∑ i, f₂ k i x) + (fun _ => (0 : ℝ)) x := by
    funext x
    simp only [Finset.sum_add_distrib, add_zero]
  have e₂ : (fun x => H x + ∑ k, G k x) = fun x => (0 : Vec d → Vec d) x + (H x + ∑ k, G k x) := by
    funext x
    simp
  rw [e₁, e₂]
  refine (negativeSobolevOneNorm_add_add_le (hs₁.add hs₂) h0 h0v fun i => ?_).trans ?_
  · exact (hH i).add (hsG i)
  -- the source: the first two sums
  have hA : negativeSobolevOneNorm s U (fun x => ∑ k, f₁ k x + ∑ k, ∑ i, f₂ k i x) 0 ≤
      ∑ k, negativeSobolevOneNorm s U (f₁ k) 0 + ∑ k, ∑ i, negativeSobolevOneNorm s U (f₂ k i) 0 := by
    calc negativeSobolevOneNorm s U (fun x => ∑ k, f₁ k x + ∑ k, ∑ i, f₂ k i x) 0
        = negativeSobolevOneNorm s U (fun x => ∑ k, f₁ k x + ∑ k, ∑ i, f₂ k i x)
            (fun x => (0 : Vec d → Vec d) x + (0 : Vec d → Vec d) x) := by
          congr 1
          funext x
          simp
      _ ≤ negativeSobolevOneNorm s U (fun x => ∑ k, f₁ k x) 0 +
            negativeSobolevOneNorm s U (fun x => ∑ k, ∑ i, f₂ k i x) 0 :=
          negativeSobolevOneNorm_add_add_le hs₁ hs₂ h0v h0v
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · exact negativeSobolevOneNorm_sum_zero_le Finset.univ fun k _ => hf₁ k
          · refine (negativeSobolevOneNorm_sum_zero_le Finset.univ fun k _ => hs₂k k).trans
              (Finset.sum_le_sum fun k _ => ?_)
            exact negativeSobolevOneNorm_sum_zero_le Finset.univ fun i _ => hf₂ k i
  -- the field: the last two terms
  have hB : negativeSobolevOneNorm s U (fun _ => 0) (fun x => H x + ∑ k, G k x) ≤
      ∑ k, negativeSobolevOneNorm s U (fun _ => 0) (G k) +
        negativeSobolevOneNorm s U (fun _ => 0) H := by
    calc negativeSobolevOneNorm s U (fun _ => 0) (fun x => H x + ∑ k, G k x)
        = negativeSobolevOneNorm s U (fun x => (fun _ : Vec d => (0 : ℝ)) x +
            (fun x => ∑ _k : Fin d, (fun _ : Vec d => (0 : ℝ)) x) x)
            (fun x => H x + ∑ k, G k x) := by
          congr 1
          funext x
          simp
      _ ≤ negativeSobolevOneNorm s U (fun _ => 0) H +
            negativeSobolevOneNorm s U (fun x => ∑ _k : Fin d, (fun _ : Vec d => (0 : ℝ)) x)
              (fun x => ∑ k, G k x) :=
          negativeSobolevOneNorm_add_add_le h0 (integrable_finsetSum _ fun k _ => h0) hH hsG
      _ ≤ negativeSobolevOneNorm s U (fun _ => 0) H +
            ∑ k, negativeSobolevOneNorm s U (fun _ => 0) (G k) :=
          add_le_add le_rfl (negativeSobolevOneNorm_sum_le Finset.univ (f := fun _ _ => 0)
            (fun k _ => h0) fun k _ i => hG k i)
      _ = _ := add_comm _ _
  calc _ ≤ (∑ k, negativeSobolevOneNorm s U (f₁ k) 0 +
          ∑ k, ∑ i, negativeSobolevOneNorm s U (f₂ k i) 0) +
        (∑ k, negativeSobolevOneNorm s U (fun _ => 0) (G k) +
          negativeSobolevOneNorm s U (fun _ => 0) H) := add_le_add hA hB
    _ = _ := by ring

/-- **Step 2 of the proof of Lemma 8.4**, at a time `t`: the `H̲⁻¹(U)` norm of the source and the
field of the identity is at most the sum of the four terms of the printed bound,
`∑_k ‖εφ̃_k ∂ₜψ_k‖`, `∑_k ‖∇ψ_k · (a^ε(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k)‖_{H̲⁻¹}`,
`∑_k ‖εφ̃_k a^ε∇ψ_k‖` and `‖(1 - η)(a^ε - aBar)∇u‖`. -/
theorem negativeSobolevOneNorm_lemma84Slice_le {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d)
    (ε : ℝ) (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) (η : Vec d × ℝ → ℝ)
    (ψ : Fin d → Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d) (t : ℝ) {U : Set (Vec d)} {s : ℝ}
    (h₁ : ∀ k, IntegrableOn (fun x => lemma84Corrector ε φ k x * PDE.parTimeDeriv (ψ k) (x, t)) U)
    (h₂ : ∀ k i, IntegrableOn
      (fun x => -PDE.parSpaceGrad (ψ k) (x, t) i * lemma84Flux a aBar ε Dφ k x i) U)
    (h₃ : ∀ k i, IntegrableOn (fun x =>
      (-(lemma84Corrector ε φ k x • (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)))) i) U)
    (h₄ : ∀ i, IntegrableOn (fun x => (-((1 - η (x, t)) •
      ((a (ε⁻¹ • x)).mulVec (Du (x, t)) - aBar.mulVec (Du (x, t))))) i) U) :
    negativeSobolevOneNorm s U (fun x => lemma84Source a aBar ε φ Dφ ψ (x, t))
        (fun x => lemma84Field a aBar ε φ η ψ Du (x, t)) ≤
      ∑ k, negativeSobolevOneNorm s U
          (fun x => lemma84Corrector ε φ k x * PDE.parTimeDeriv (ψ k) (x, t)) 0 +
        ∑ k, ∑ i, negativeSobolevOneNorm s U
          (fun x => -PDE.parSpaceGrad (ψ k) (x, t) i * lemma84Flux a aBar ε Dφ k x i) 0 +
        ∑ k, negativeSobolevOneNorm s U (fun _ => 0) (fun x =>
          -(lemma84Corrector ε φ k x • (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)))) +
        negativeSobolevOneNorm s U (fun _ => 0) (fun x => -((1 - η (x, t)) •
          ((a (ε⁻¹ • x)).mulVec (Du (x, t)) - aBar.mulVec (Du (x, t))))) := by
  have e₁ : (fun x => lemma84Source a aBar ε φ Dφ ψ (x, t)) = fun x =>
      ∑ k, (lemma84Corrector ε φ k x * PDE.parTimeDeriv (ψ k) (x, t) +
        ∑ i, -PDE.parSpaceGrad (ψ k) (x, t) i * lemma84Flux a aBar ε Dφ k x i) := by
    funext x
    simp only [lemma84Source, dot]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have e₂ : (fun x => lemma84Field a aBar ε φ η ψ Du (x, t)) = fun x =>
      -((1 - η (x, t)) • ((a (ε⁻¹ • x)).mulVec (Du (x, t)) - aBar.mulVec (Du (x, t)))) +
        ∑ k, -(lemma84Corrector ε φ k x • (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t))) := by
    funext x
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rfl
  rw [e₁, e₂]
  exact negativeSobolevOneNorm_four_le h₁ h₂ h₃ h₄

/-! ## Terms 1 and 3: a bounded multiplier -/

/-- `‖Φ m‖_{L̲²(U)} ≤ B ‖Φ‖_{L̲²(U)}` for `|m| ≤ B` on `U`. -/
theorem eLpMeanNormOn_mul_le_of_abs_le {U : Set (Vec d)} (hUm : MeasurableSet U)
    {Φ m : Vec d → ℝ} (hΦ : AEStronglyMeasurable Φ (volume.restrict U))
    (hm : AEStronglyMeasurable m (volume.restrict U)) {B : ℝ} (hB : ∀ x ∈ U, |m x| ≤ B) :
    PDE.eLpMeanNormOn U 2 (fun x => Φ x * m x) ≤ ENNReal.ofReal B * PDE.eLpMeanNormOn U 2 Φ := by
  rw [PDE.eLpMeanNormOn, PDE.eLpMeanNormOn, PDE.normalizedVolumeOn]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hΦ.mul hm).smul_measure _)
    (Measure.ae_smul_measure ((ae_restrict_mem hUm).mono fun x hx => ?_) _) 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _)

/-! ## Step 1: the residual through the identity -/

/-- **Step 1 of the proof of Lemma 8.4.** With multipliers `ψ_k` which are `C¹` on `U × I`, equal
to `η ∂_k u` almost everywhere, with bounded first derivatives, the identity of the proof gives
`‖(∂ₜ - ∇·a^ε∇)w‖_{L̲²(I; H̲⁻¹(U))} ≤ (⨍_I ‖g(·, t) + ∇·F(·, t)‖²_{H̲⁻¹(U)} dt)^{1/2}` with the source
`g = lemma84Source` and the field `F = lemma84Field`. -/
theorem parabolicResidualNorm_lemma84_le (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {aBar : Mat d} {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d}
    (hφ : IsCoordinateCorrectorFamily a φ Dφ) {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUsub : U ⊆ triadicCube d 0)
    {t₀ t₁ r K : ℝ} {η : Vec d × ℝ → ℝ} (hη : IsCauchyDirichletCutoff U t₀ t₁ r K η)
    {ψ : Fin d → Vec d × ℝ → ℝ} (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁))
    (hψb : ∀ k, ∃ M, ∀ z ∈ U ×ˢ Ioo t₀ t₁,
      |PDE.parTimeDeriv (ψ k) z| ≤ M ∧ ∀ i, |PDE.parSpaceGrad (ψ k) z i| ≤ M)
    (u w : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)))
    (hψu : ∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k)
    (hw : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) :
    parabolicResidualNorm U (Ioo t₀ t₁) w.toFun (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z)) ≤
      timeMeanL2 (Ioo t₀ t₁) (fun t => negativeSobolevOneNorm 2 U
        (fun x => lemma84Source a aBar ε φ Dφ ψ (x, t))
        (fun x => lemma84Field a aBar ε φ η ψ u.grad (x, t))) := by
  set V := U ×ˢ Ioo t₀ t₁ with hV
  have hUm : MeasurableSet U := hU.measurableSet
  have hVm : MeasurableSet V := hUm.prod measurableSet_Ioo
  have hVt : volume V ≠ ⊤ := by
    rw [hV, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hUb.measure_lt_top.ne (by simp)
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hVt
  have hΛ : ∀ x i j, |a x i j| ≤ Λ := fun x i j => abs_coefficient_entry_le a x i j
  choose M hM using hψb
  have hdt : ∀ k, AEStronglyMeasurable (fun z => PDE.parTimeDeriv (ψ k) z) (volume.restrict V) :=
    fun k => aestronglyMeasurable_fderiv_apply_l84b hU (hψ k) (0, 1)
  have hds : ∀ k i, AEStronglyMeasurable (fun z => PDE.parSpaceGrad (ψ k) z i)
      (volume.restrict V) :=
    fun k i => aestronglyMeasurable_fderiv_apply_l84b hU (hψ k) (PDE.basisVec i, 0)
  -- the source
  have hg : IntegrableOn (lemma84Source a aBar ε φ Dφ ψ) V := by
    show Integrable (fun z => ∑ k : Fin d, (lemma84Corrector ε φ k z.1 * PDE.parTimeDeriv (ψ k) z -
      dot (lemma84Flux a aBar ε Dφ k z.1) (PDE.parSpaceGrad (ψ k) z))) _
    refine integrable_finsetSum _ fun k _ => Integrable.sub ?_ ?_
    · exact integrableOn_fst_mul_l84b hUb hUm (locallyIntegrable_lemma84Corrector_l84b hd hφ hε k)
        (hdt k) (fun z hz => (hM k z hz).1)
    · show Integrable (fun z => ∑ i, lemma84Flux a aBar ε Dφ k z.1 i *
        PDE.parSpaceGrad (ψ k) z i) _
      refine integrable_finsetSum _ fun i _ => ?_
      exact integrableOn_fst_mul_l84b hUb hUm
        (locallyIntegrableOn_univ.mp ((hasWeakDivergence_lemma84Flux aBar hφ hε k).1 i))
        (hds k i) (fun z hz => (hM k z hz).2 i)
  -- the field
  have hF : ∀ i, IntegrableOn (fun z => lemma84Field a aBar ε φ η ψ u.grad z i) V := by
    intro i
    have hgrad : ∀ j, Integrable (fun z => u.grad z j) (volume.restrict V) := fun j =>
      (u.gradMemL2 j).integrable one_le_two
    have hA : Integrable (fun z => (a (ε⁻¹ • z.1)).mulVec (u.grad z) i -
        aBar.mulVec (u.grad z) i) (volume.restrict V) := by
      simp only [Matrix.mulVec, dotProduct]
      refine (integrable_finsetSum _ fun j _ => ?_).sub
        (integrable_finsetSum _ fun j _ => (hgrad j).const_mul _)
      exact integrable_bdd_mul_l84b (hgrad j) (aestronglyMeasurable_entry_l84b a hε hUb t₀ t₁ i j)
        (ae_of_all _ fun z => hΛ _ i j)
    have hη1 : ∀ z, |1 - η z| ≤ 1 := fun z =>
      abs_le.mpr ⟨by linarith [(hη.2.1 z).2], by linarith [(hη.2.1 z).1]⟩
    have hηm : AEStronglyMeasurable (fun z => 1 - η z) (volume.restrict V) :=
      (continuous_const.sub (hη.1.continuous)).aestronglyMeasurable
    have h1 := integrable_bdd_mul_l84b hA hηm (ae_of_all _ hη1)
    have h2 : Integrable (fun z => ∑ k : Fin d, lemma84Corrector ε φ k z.1 *
        (a (ε⁻¹ • z.1)).mulVec (PDE.parSpaceGrad (ψ k) z) i) (volume.restrict V) := by
      refine integrable_finsetSum _ fun k _ => ?_
      refine integrableOn_fst_mul_l84b hUb hUm (locallyIntegrable_lemma84Corrector_l84b hd hφ hε k)
        ?_ (M := d * (Λ * M k)) (fun z hz => abs_mulVec_apply_le_l84b (fun i j => hΛ _ i j)
          (fun j => (hM k z hz).2 j) i)
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (aestronglyMeasurable_entry_l84b a hε hUb t₀ t₁ i j).mul (hds k j)
    have he : (fun z => lemma84Field a aBar ε φ η ψ u.grad z i) = fun z =>
        -((1 - η z) * ((a (ε⁻¹ • z.1)).mulVec (u.grad z) i - aBar.mulVec (u.grad z) i)) -
          ∑ k : Fin d, lemma84Corrector ε φ k z.1 *
            (a (ε⁻¹ • z.1)).mulVec (PDE.parSpaceGrad (ψ k) z) i := by
      funext z
      simp only [lemma84Field, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply]
    rw [he]
    exact h1.neg.sub h2
  exact parabolicResidualNorm_le_of_source hd hUm hUsub measurableSet_Ioo hg hF fun ζ =>
    lemma84_weak_identity hφ hε hU hψ u w hu hψu hw ζ

/-! ## Item 1: the slices

At a time `t ∈ I` the slices of `∂ₜψ_k`, `∂_iψ_k` are continuous and bounded on `U`, the corrector
term `Φ_k` and the field `a(·/ε)(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k` are in `L²(□₀)`, and the slice
`∇u(·, t)` is in `L²(U)` for almost every `t`. -/

/-- A bounded measurable factor preserves square integrability. -/
private theorem memLp_bdd_mul_l84c {μ : Measure (Vec d)} {c g : Vec d → ℝ} (hg : MemLp g 2 μ)
    (hc : AEStronglyMeasurable c μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, |c x| ≤ M) :
    MemLp (fun x => c x * g x) 2 μ :=
  hg.of_le_mul (hc.mul hg.aestronglyMeasurable) (hM.mono fun x hx => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))

private theorem isFiniteMeasure_cube_l84c :
    IsFiniteMeasure (volume.restrict (triadicCube d 0)) :=
  isFiniteMeasure_restrict.mpr (by rw [volume_triadicCube]; simp)

/-- The entries of `a(·/ε)` are measurable on every set. -/
private theorem aestronglyMeasurable_entry_slice_l84c {Λ : ℝ} (a : CoefficientField d Λ) {ε : ℝ}
    (hε : 0 < ε) (U : Set (Vec d)) (i j : Fin d) :
    AEStronglyMeasurable (fun x : Vec d => a (ε⁻¹ • x) i j) (volume.restrict U) :=
  (locallyIntegrable_comp_inv_smul_l84b (a.locally_integrable i j) hε).aestronglyMeasurable.restrict

/-- `□₀ ⊆ ε B_{√d/ε}`. -/
private theorem cube_subset_preimage_l84c (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    triadicCube d 0 ⊆ {y : Vec d | ε⁻¹ • y ∈ ball 0 (Real.sqrt d / ε)} := fun y hy => by
  show euclideanNorm (ε⁻¹ • y - 0) < Real.sqrt d / ε
  have hy' : euclideanNorm (y - 0) < Real.sqrt d * (3 : ℝ) ^ 0 := triadicCube_subset_ball hd 0 hy
  rw [sub_zero, pow_zero, mul_one] at hy'
  rw [sub_zero, euclideanNorm_smul, abs_of_pos (inv_pos.2 hε), div_eq_inv_mul]
  exact mul_lt_mul_of_pos_left hy' (inv_pos.2 hε)

/-- The corrector term `Φ_k = ε φ̃^ε_{e_k}` is square integrable on `□₀`. -/
theorem memLp_lemma84Corrector (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) (k : Fin d) :
    MemLp (lemma84Corrector ε φ k) 2 (volume.restrict (triadicCube d 0)) := by
  have := isFiniteMeasure_cube_l84c (d := d)
  have hR : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hε
  have hsub := cube_subset_preimage_l84c hd hε
  have h1 : MemLp (fun x => φ (unitVector k) (ε⁻¹ • x)) 2 (volume.restrict (triadicCube d 0)) :=
    (MemLp.comp_smul_preimage (inv_pos.2 hε) ((hφ k).1.1 _ hR).1).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  exact (h1.sub (memLp_const _)).const_mul ε

/-- The field `a(·/ε)(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k` is square integrable on `□₀`. -/
theorem memLp_lemma84Flux (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ} (aBar : Mat d)
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) (k i : Fin d) :
    MemLp (fun x => lemma84Flux a aBar ε Dφ k x i) 2 (volume.restrict (triadicCube d 0)) := by
  have := isFiniteMeasure_cube_l84c (d := d)
  have hR : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hε
  have hsub := cube_subset_preimage_l84c hd hε
  have hD : MemLp (fun x => Dφ (unitVector k) (ε⁻¹ • x)) 2 (volume.restrict (triadicCube d 0)) :=
    (MemLp.comp_smul_preimage (inv_pos.2 hε) ((hφ k).1.1 _ hR).2).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hDj : ∀ j, MemLp (fun x => unitVector k j + Dφ (unitVector k) (ε⁻¹ • x) j) 2
      (volume.restrict (triadicCube d 0)) := fun j =>
    (memLp_const (unitVector k j)).add (hD.eval j)
  have hw : ∀ j, MemLp (fun x => a (ε⁻¹ • x) i j *
      (unitVector k j + Dφ (unitVector k) (ε⁻¹ • x) j)) 2 (volume.restrict (triadicCube d 0)) :=
    fun j => memLp_bdd_mul_l84c (hDj j) (aestronglyMeasurable_entry_slice_l84c a hε _ i j)
      (ae_of_all _ fun x => abs_coefficient_entry_le a _ i j)
  have hs : MemLp (fun x => ∑ j, a (ε⁻¹ • x) i j *
      (unitVector k j + Dφ (unitVector k) (ε⁻¹ • x) j) - aBar.mulVec (unitVector k) i) 2
      (volume.restrict (triadicCube d 0)) :=
    (memLp_finsetSum (f := fun j x => a (ε⁻¹ • x) i j *
      (unitVector k j + Dφ (unitVector k) (ε⁻¹ • x) j)) Finset.univ fun j _ => hw j).sub
    (memLp_const (aBar.mulVec (unitVector k) i))
  refine hs.ae_eq (ae_of_all _ fun x => ?_)
  simp only [lemma84Flux, Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.add_apply]

/-- The entries of a symmetric matrix with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²` are bounded by `Λ`. -/
private theorem abs_entry_le_l84c {A : Mat d} (hAs : A.transpose = A) {Λ : ℝ}
    (hA : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (j k : Fin d) : |A j k| ≤ Λ := by
  have hs : A k j = A j k := by
    have h := congrFun (congrFun hAs j) k
    simpa [Matrix.transpose_apply] using h
  have quad : ∀ ξ : Vec d, dot ξ (A.mulVec ξ) = ∑ i, ∑ l, ξ i * A i l * ξ l := by
    intro ξ
    unfold dot
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hsq : ∀ ξ : Vec d, euclideanSq ξ = ∑ i, ξ i * ξ i := fun ξ => rfl
  by_cases hjk : j = k
  · subst hjk
    have h1 := (hA (unitVector j)).1
    have h2 := (hA (unitVector j)).2
    rw [quad, hsq] at h1 h2
    simp [unitVector, Pi.single_apply] at h1 h2
    rw [abs_of_nonneg (by linarith)]
    exact h2
  · have hp := (hA (unitVector j + unitVector k)).2
    have hm := (hA (unitVector j + unitVector k)).1
    have hjj := (hA (unitVector j)).1
    have hkk := (hA (unitVector k)).1
    have hjj' := (hA (unitVector j)).2
    have hkk' := (hA (unitVector k)).2
    rw [quad, hsq] at hp hm hjj hkk hjj' hkk'
    simp only [unitVector, Pi.add_apply, Pi.single_apply] at hp hm hjj hkk hjj' hkk'
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_add_distrib, add_mul, mul_add] at hp hm hjj hkk hjj' hkk'
    have hkj : k ≠ j := fun h => hjk h.symm
    simp only [hjk, hkj, ite_false, add_zero, zero_add] at hp hm hjj hkk hjj' hkk'
    rw [hs] at hp hm
    rw [abs_le]
    constructor <;> nlinarith

/-- The slices of the derivatives of a `C¹` function on `U × I` are continuous on `U`. -/
private theorem continuousOn_fderiv_slice_l84c {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {Ψ : Vec d × ℝ → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ (U ×ˢ Ioo t₀ t₁)) (v : Vec d × ℝ) {t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) : ContinuousOn (fun x => fderiv ℝ Ψ (x, t) v) U :=
  ((hΨ.continuousOn_fderiv_of_isOpen (hU.prod isOpen_Ioo) le_rfl).clm_apply
    continuousOn_const).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx => ⟨hx, ht⟩

/-- **The slices of item 1.** For `U ⊆ □₀` open, `t ∈ I`, multipliers `ψ_k` which are `C¹` on
`U × I` with `|∂ₜψ_k|, |∂_iψ_k| ≤ M` on `U × I`, and a slice `Du(·, t) ∈ L²(U)`, the four slices of
step 2 are square integrable on `U`, hence integrable. -/
theorem memLp_lemma84Slices (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} (hU : IsOpen U) (hUsub : U ⊆ triadicCube d 0)
    {t₀ t₁ : ℝ} {η : Vec d × ℝ → ℝ} (hηc : Continuous η) (hη1 : ∀ z, |1 - η z| ≤ 1)
    {ψ : Fin d → Vec d × ℝ → ℝ} (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) {M : ℝ}
    (hM : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁,
      |PDE.parTimeDeriv (ψ k) z| ≤ M ∧ ∀ i, |PDE.parSpaceGrad (ψ k) z i| ≤ M)
    {Du : Vec d × ℝ → Vec d} {t : ℝ} (ht : t ∈ Ioo t₀ t₁)
    (hDu : ∀ i, MemLp (fun x => Du (x, t) i) 2 (volume.restrict U)) :
    (∀ k, MemLp (fun x => lemma84Corrector ε φ k x * PDE.parTimeDeriv (ψ k) (x, t)) 2
      (volume.restrict U)) ∧
    (∀ k i, MemLp (fun x => -PDE.parSpaceGrad (ψ k) (x, t) i * lemma84Flux a aBar ε Dφ k x i) 2
      (volume.restrict U)) ∧
    (∀ k i, MemLp (fun x =>
      (-(lemma84Corrector ε φ k x • (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)))) i) 2
      (volume.restrict U)) ∧
    (∀ i, MemLp (fun x => (-((1 - η (x, t)) •
      ((a (ε⁻¹ • x)).mulVec (Du (x, t)) - aBar.mulVec (Du (x, t))))) i) 2 (volume.restrict U)) := by
  have hUm : MeasurableSet U := hU.measurableSet
  have hUmem : ∀ᵐ x ∂(volume.restrict U), x ∈ U := ae_restrict_mem hUm
  have hres : volume.restrict U ≤ volume.restrict (triadicCube d 0) :=
    Measure.restrict_mono hUsub le_rfl
  have hΦ : ∀ k, MemLp (lemma84Corrector ε φ k) 2 (volume.restrict U) := fun k =>
    (memLp_lemma84Corrector hd hφ hε k).mono_measure hres
  have hdt : ∀ k, AEStronglyMeasurable (fun x => PDE.parTimeDeriv (ψ k) (x, t))
      (volume.restrict U) := fun k =>
    (continuousOn_fderiv_slice_l84c hU (hψ k) (0, 1) ht).aestronglyMeasurable hUm
  have hds : ∀ k i, AEStronglyMeasurable (fun x => PDE.parSpaceGrad (ψ k) (x, t) i)
      (volume.restrict U) := fun k i =>
    (continuousOn_fderiv_slice_l84c hU (hψ k) (PDE.basisVec i, 0) ht).aestronglyMeasurable hUm
  have hent := aestronglyMeasurable_entry_slice_l84c a hε U
  refine ⟨fun k => ?_, fun k i => ?_, fun k i => ?_, fun i => ?_⟩
  · refine (memLp_bdd_mul_l84c (hΦ k) (hdt k) (M := M)
      (hUmem.mono fun x hx => (hM k (x, t) ⟨hx, ht⟩).1)).ae_eq (ae_of_all _ fun x => ?_)
    exact mul_comm _ _
  · exact memLp_bdd_mul_l84c ((memLp_lemma84Flux hd aBar hφ hε k i).mono_measure hres)
      (hds k i).neg (hUmem.mono fun x hx => by
        rw [abs_neg]; exact (hM k (x, t) ⟨hx, ht⟩).2 i)
  · have hm : AEStronglyMeasurable
        (fun x => (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)) i) (volume.restrict U) := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.aestronglyMeasurable_fun_sum (f := fun j x => a (ε⁻¹ • x) i j *
        PDE.parSpaceGrad (ψ k) (x, t) j) Finset.univ fun j _ => (hent i j).mul (hds k j)
    refine (memLp_bdd_mul_l84c (hΦ k) hm (M := d * (Λ * M)) (hUmem.mono fun x hx =>
      abs_mulVec_apply_le_l84b (fun i j => abs_coefficient_entry_le a _ i j)
        (fun j => (hM k (x, t) ⟨hx, ht⟩).2 j) i)).neg.ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hA : MemLp (fun x => (a (ε⁻¹ • x)).mulVec (Du (x, t)) i - aBar.mulVec (Du (x, t)) i) 2
        (volume.restrict U) := by
      have h1 := memLp_finsetSum (f := fun j x => a (ε⁻¹ • x) i j * Du (x, t) j) Finset.univ
        fun j _ => memLp_bdd_mul_l84c (hDu j) (hent i j)
          (ae_of_all _ fun x => abs_coefficient_entry_le a _ i j)
      have h2 := memLp_finsetSum (f := fun j x => aBar i j * Du (x, t) j) Finset.univ
        fun j _ => (hDu j).const_mul (aBar i j)
      exact h1.sub h2
    have hηm : AEStronglyMeasurable (fun x => 1 - η (x, t)) (volume.restrict U) :=
      (continuous_const.sub (hηc.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    refine (memLp_bdd_mul_l84c hA hηm (ae_of_all _ fun x => hη1 (x, t))).neg.ae_eq
      (ae_of_all _ fun x => ?_)
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-! ## Items 2-4: the terms 1, 2 and 3 at a time -/

/-- `U ⊆ □₀` of positive measure has `0 < |U| ≤ 1`. -/
private theorem volume_facts_l84c {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUsub : U ⊆ triadicCube d 0) :
    volume U ≠ ⊤ ∧ 0 < volume.real U ∧ volume.real U ≤ 1 ∧ volume (triadicCube d 0) = 1 := by
  have hQvol : volume (triadicCube d 0) = 1 := by rw [volume_triadicCube]; simp
  have hUle : volume U ≤ 1 := (measure_mono hUsub).trans_eq hQvol
  have hUt : volume U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hUle
  refine ⟨hUt, ENNReal.toReal_pos hU0 hUt, ?_, hQvol⟩
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hUle)

/-- **(8.19) on `U`.** For `U ⊆ □₀` and `|m| ≤ B` on `U`,
`‖Φ_k m‖_{L̲²(U)} ≤ B |U|⁻¹ ‖Φ_k‖_{L̲²(□₀)}`, with `‖Φ_k‖_{L̲²(□₀)}` the corrector term of `E(ε)`. -/
theorem eLpMeanNormOn_lemma84Corrector_mul_le (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} (hUm : MeasurableSet U) (hU0 : volume U ≠ 0)
    (hUsub : U ⊆ triadicCube d 0) (k : Fin d) {m : Vec d → ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict U)) {B : ℝ} (hB : ∀ x ∈ U, |m x| ≤ B) :
    PDE.eLpMeanNormOn U 2 (fun x => lemma84Corrector ε φ k x * m x) ≤
      ENNReal.ofReal (B * (volume.real U)⁻¹) *
        ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
  obtain ⟨hUt, hUr, hUr1, hQvol⟩ := volume_facts_l84c hU0 hUsub
  have hQ := memLp_lemma84Corrector hd hφ hε k
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hU0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x₀ hx₀)
  have hvol : volume (triadicCube d 0) ≤ ENNReal.ofReal ((volume.real U)⁻¹) * volume U := by
    rw [hQvol, ← ENNReal.ofReal_toReal hUt, ← ENNReal.ofReal_mul (inv_nonneg.2 hUr.le),
      ← measureReal_def, inv_mul_cancel₀ hUr.ne', ENNReal.ofReal_one]
  calc PDE.eLpMeanNormOn U 2 (fun x => lemma84Corrector ε φ k x * m x)
      ≤ ENNReal.ofReal B * PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k) :=
        eLpMeanNormOn_mul_le_of_abs_le hUm
          (hQ.mono_measure (Measure.restrict_mono hUsub le_rfl)).aestronglyMeasurable hm hB
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal ((volume.real U)⁻¹) *
          PDE.eLpMeanNormOn (triadicCube d 0) 2 (lemma84Corrector ε φ k)) := by
        gcongr
        exact eLpMeanNormOn_le_of_volume_le hUsub hU0 (by rw [hQvol]; exact ENNReal.one_ne_top)
          ((one_le_inv₀ hUr).2 hUr1) hvol one_le_two _
    _ = _ := by
        rw [eLpMeanNormOn_two_eq_ofReal_scalarRms (by rw [hQvol]; exact one_ne_zero) hQ,
          ENNReal.ofReal_mul hB0, mul_assoc]

/-- **Term 1 at a time** (AKM 19270-19283). For `U ⊆ □₀` and `|m| ≤ B` on `U`,
`‖Φ_k m‖_{H̲⁻¹(U)} ≤ B |U|⁻¹ ‖Φ_k‖_{L̲²(□₀)}`; with `m = ∂ₜψ_k(·, t)` this is the bound of
`‖εφ^ε_{e_k} ∂ₜ(η∂_{x_k}u)‖` by `‖∂ₜ(η∂_{x_k}u)‖_{L^∞}` and (8.19). -/
theorem negativeSobolevOneNorm_lemma84Term1_le (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} (hUm : MeasurableSet U) (hU0 : volume U ≠ 0)
    (hUsub : U ⊆ triadicCube d 0) (k : Fin d) {m : Vec d → ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict U)) {B : ℝ} (hB : ∀ x ∈ U, |m x| ≤ B) :
    negativeSobolevOneNorm 2 U (fun x => lemma84Corrector ε φ k x * m x) 0 ≤
      ENNReal.ofReal (B * (volume.real U)⁻¹) *
        ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
  obtain ⟨hUt, -, -, -⟩ := volume_facts_l84c hU0 hUsub
  have hΦ : MemLp (lemma84Corrector ε φ k) 2 (volume.restrict U) :=
    (memLp_lemma84Corrector hd hφ hε k).mono_measure (Measure.restrict_mono hUsub le_rfl)
  have hΦm : MemLp (fun x => lemma84Corrector ε φ k x * m x) 2 (volume.restrict U) :=
    (memLp_bdd_mul_l84c hΦ hm (M := B) ((ae_restrict_mem hUm).mono fun x hx => hB x hx)).ae_eq
      (ae_of_all _ fun x => mul_comm _ _)
  refine (negativeSobolevOneNorm_two_le hU0 hUt hΦm).trans
    (le_trans ?_ (eLpMeanNormOn_lemma84Corrector_mul_le hd hφ hε hUm hU0 hUsub k hm hB))
  have hU1 : (volume U).toReal ≤ 1 := by
    rw [← measureReal_def]; exact (volume_facts_l84c hU0 hUsub).2.2.1
  have h1 : (volume U).toReal ^ ((1 : ℝ) / d) ≤ 1 :=
    Real.rpow_le_one ENNReal.toReal_nonneg hU1 (by positivity)
  calc ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d) *
        (PDE.eLpMeanNormOn U 2 (fun x => lemma84Corrector ε φ k x * m x)).toReal)
      ≤ ENNReal.ofReal
          (PDE.eLpMeanNormOn U 2 (fun x => lemma84Corrector ε φ k x * m x)).toReal :=
        ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left ENNReal.toReal_nonneg h1)
    _ ≤ _ := ENNReal.ofReal_toReal_le

/-- **Term 2 at a time** (AKM 19290-19296). For `U ⊆ □₀` and a `C¹` function `g` with `|g| ≤ M₀`
and `|∂_j g| ≤ M₁` on `U`,
`‖g (a^ε(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k)_i‖_{H̲⁻¹(U)} ≤ |U|^{-1/2} (2M₀ + dM₁)
‖(a^ε(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k)_i‖_{H̲⁻¹(□₀)}`: the print's bound by
`‖∇(η∂_{x_k}u)‖_{L^∞(I; W^{1,∞}(U))}`, with `g = -∂_iψ_k(·, t)`. -/
theorem negativeSobolevOneNorm_lemma84Term2_le (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    (aBar : Mat d) {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d}
    (hφ : IsCoordinateCorrectorFamily a φ Dφ) {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hUsub : U ⊆ triadicCube d 0) (k i : Fin d) {g : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : ∀ x ∈ U, |g x| ≤ M₀)
    (hM₁ : ∀ x ∈ U, ∀ j, |coordinateDerivative j g x| ≤ M₁) :
    negativeSobolevOneNorm 2 U (fun x => -g x * lemma84Flux a aBar ε Dφ k x i) 0 ≤
      ENNReal.ofReal (volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M₀ + d * M₁)) *
        negativeSobolevOneNorm 2 (triadicCube d 0) (fun x => lemma84Flux a aBar ε Dφ k x i) 0 :=
  negativeSobolevOneNorm_mul_le_cube hU0 hUsub hg.neg
    (fun x hx => by rw [abs_neg]; exact hM₀ x hx)
    (fun x hx j => by
      show |fderiv ℝ (fun y => -g y) x (unitVector j)| ≤ M₁
      rw [fderiv_fun_neg, neg_apply, abs_neg]
      exact hM₁ x hx j)
    (memLp_lemma84Flux hd aBar hφ hε k i)

/-- `|v| ≤ d B` when every coordinate of `v` is at most `B` in absolute value. -/
private theorem euclideanNorm_le_of_abs_le_l84c {v : Vec d} {B : ℝ} (hv : ∀ i, |v i| ≤ B) :
    euclideanNorm v ≤ d * B :=
  (euclideanNorm_le_sum_abs_apply v).trans ((Finset.sum_le_sum fun i _ => hv i).trans_eq
    (by simp))

/-- The Euclidean norm of a field with measurable coordinates is measurable. -/
private theorem aestronglyMeasurable_euclideanNorm_l84c {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {G : α → Vec d} (hG : ∀ i, AEStronglyMeasurable (fun z => G z i) μ) :
    AEStronglyMeasurable (fun z => euclideanNorm (G z)) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum (f := fun i z => G z i * G z i) Finset.univ
      fun i _ => (hG i).mul (hG i))

/-- **Term 3 at a time** (AKM 19298-19303). For `U ⊆ □₀` and a field `w` with `|w_i| ≤ B` on `U`,
`‖∇·(Φ_k w)‖_{H̲⁻¹(U)} ≤ d B |U|⁻¹ ‖Φ_k‖_{L̲²(□₀)}`; with `w = a^ε∇ψ_k(·, t)` this is the bound of
`‖εφ^ε_{e_k} ∇(η∂_{x_k}u)‖` by `‖∇(η∂_{x_k}u)‖_{L^∞}` and (8.19). -/
theorem negativeSobolevOneNorm_lemma84Term3_le (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} (hUm : MeasurableSet U) (hU0 : volume U ≠ 0)
    (hUsub : U ⊆ triadicCube d 0) (k : Fin d) {w : Vec d → Vec d}
    (hw : ∀ i, AEStronglyMeasurable (fun x => w x i) (volume.restrict U)) {B : ℝ}
    (hB : ∀ x ∈ U, ∀ i, |w x i| ≤ B) :
    negativeSobolevOneNorm 2 U (fun _ => 0) (fun x => -(lemma84Corrector ε φ k x • w x)) ≤
      ENNReal.ofReal (d * B * (volume.real U)⁻¹) *
        ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
  have hΦ : MemLp (lemma84Corrector ε φ k) 2 (volume.restrict U) :=
    (memLp_lemma84Corrector hd hφ hε k).mono_measure (Measure.restrict_mono hUsub le_rfl)
  have hUmem : ∀ᵐ x ∂(volume.restrict U), x ∈ U := ae_restrict_mem hUm
  have hF : ∀ i, MemLp (fun x => (-(lemma84Corrector ε φ k x • w x)) i) 2 (volume.restrict U) :=
    fun i => (memLp_bdd_mul_l84c hΦ (hw i) (hUmem.mono fun x hx => hB x hx i)).neg.ae_eq
      (ae_of_all _ fun x => by
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring)
  refine (negativeSobolevOneNorm_two_zero_le hU0 hF).trans ?_
  have hle : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (-(lemma84Corrector ε φ k x • w x))) ≤
      PDE.eLpMeanNormOn U 2 (fun x => lemma84Corrector ε φ k x * euclideanNorm (w x)) := by
    rw [PDE.eLpMeanNormOn, PDE.eLpMeanNormOn, PDE.normalizedVolumeOn]
    refine eLpNorm_mono ((aestronglyMeasurable_euclideanNorm_l84c
      (G := fun x => -(lemma84Corrector ε φ k x • w x))
        fun i => (hF i).aestronglyMeasurable).smul_measure _) fun x => le_of_eq ?_
    rw [← neg_smul, euclideanNorm_smul, abs_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_abs]
  refine hle.trans ?_
  exact eLpMeanNormOn_lemma84Corrector_mul_le hd hφ hε hUm hU0 hUsub k
    (aestronglyMeasurable_euclideanNorm_l84c hw) fun x hx => by
      rw [abs_of_nonneg (euclideanNorm_nonneg _)]
      exact euclideanNorm_le_of_abs_le_l84c (hB x hx)

/-! ## Step 2 at a time, with the terms 1, 2 and 3 bounded -/

/-- `E(ε)` as the sum over `k` of the corrector term and the components of the field. -/
private theorem cauchyDirichletCorrectorError_eq_l84c {Λ : ℝ} (a : CoefficientField d Λ)
    (aBar : Mat d) (ε : ℝ) (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) :
    cauchyDirichletCorrectorError a aBar ε φ Dφ =
      ∑ k, (ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) +
        ∑ i, negativeSobolevOneNorm 2 (triadicCube d 0)
          (fun x => lemma84Flux a aBar ε Dφ k x i) 0) :=
  rfl

private theorem add_add_le_two_mul_l84c (A R N : ℝ≥0∞) :
    A * R + A * N + A * R ≤ 2 * A * (R + N) := by
  calc A * R + A * N + A * R ≤ (A * R + A * N + A * R) + A * N := le_self_add
    _ = 2 * A * (R + N) := by ring

/-- **Step 2 at a time, with the terms 1, 2 and 3 bounded.** For `U ⊆ □₀` open of positive
measure, a continuous cutoff with `|1 - η| ≤ 1`, multipliers `ψ_k` which are `C¹` on `U × I`, with
`C¹` spatial slices of `∂_iψ_k` at the time `t ∈ I` and with `|∂ₜψ_k|`, `|∂_iψ_k|`, `|∂_j∂_iψ_k| ≤ M`
on `U × I`, and a slice `Du(·, t) ∈ L²(U)`: the `H̲⁻¹(U)` norm of the slices of the source and the
field is at most `2 (3 + d + d²Λ) M |U|⁻¹ E(ε) + ‖(1 - η)(a^ε - aBar)Du(·, t)‖_{L̲²(U)}`. -/
theorem negativeSobolevOneNorm_lemma84Slice_le_bound (hd : 0 < d) {Λ : ℝ}
    {a : CoefficientField d Λ} {aBar : Mat d} {φ : Vec d → Vec d → ℝ}
    {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (Vec d)} (hU : IsOpen U) (hU0 : volume U ≠ 0) (hUsub : U ⊆ triadicCube d 0)
    {t₀ t₁ : ℝ} {η : Vec d × ℝ → ℝ} (hηc : Continuous η) (hη1 : ∀ z, |1 - η z| ≤ 1)
    {ψ : Fin d → Vec d × ℝ → ℝ} (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) {M : ℝ}
    (hM : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |PDE.parTimeDeriv (ψ k) z| ≤ M ∧
      (∀ i, |PDE.parSpaceGrad (ψ k) z i| ≤ M) ∧
      ∀ i j, |coordinateDerivative j (fun y => PDE.parSpaceGrad (ψ k) (y, z.2) i) z.1| ≤ M)
    {Du : Vec d × ℝ → Vec d} {t : ℝ} (ht : t ∈ Ioo t₀ t₁)
    (hψs : ∀ k i, ContDiff ℝ 1 (fun x => PDE.parSpaceGrad (ψ k) (x, t) i))
    (hDu : ∀ i, MemLp (fun x => Du (x, t) i) 2 (volume.restrict U)) :
    negativeSobolevOneNorm 2 U (fun x => lemma84Source a aBar ε φ Dφ ψ (x, t))
        (fun x => lemma84Field a aBar ε φ η ψ Du (x, t)) ≤
      ENNReal.ofReal (2 * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹)) *
          cauchyDirichletCorrectorError a aBar ε φ Dφ +
        PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (-((1 - η (x, t)) •
          ((a (ε⁻¹ • x)).mulVec (Du (x, t)) - aBar.mulVec (Du (x, t)))))) := by
  have hUm : MeasurableSet U := hU.measurableSet
  obtain ⟨hUt, hUr, hUr1, -⟩ := volume_facts_l84c hU0 hUsub
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨h₁, h₂, h₃, h₄⟩ := memLp_lemma84Slices hd (aBar := aBar) hφ hε hU hUsub hηc hη1 hψ
    (fun k z hz => ⟨(hM k z hz).1, (hM k z hz).2.1⟩) ht hDu
  refine (negativeSobolevOneNorm_lemma84Slice_le a aBar ε φ Dφ η ψ Du t
    (fun k => (h₁ k).integrable one_le_two) (fun k i => (h₂ k i).integrable one_le_two)
    (fun k i => (h₃ k i).integrable one_le_two) (fun i => (h₄ i).integrable one_le_two)).trans
    (add_le_add ?_ (negativeSobolevOneNorm_two_zero_le hU0 h₄))
  -- the constant
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hU0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, hd⟩ (x₀, t) ⟨hx₀, ht⟩).1
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (abs_coefficient_entry_le a 0 ⟨0, hd⟩ ⟨0, hd⟩)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc1 : 1 ≤ (volume.real U)⁻¹ := (one_le_inv₀ hUr).2 hUr1
  have hMc : 0 ≤ M * (volume.real U)⁻¹ := mul_nonneg hM0 (zero_le_one.trans hc1)
  have hdΛ : 0 ≤ (d : ℝ) * (d * Λ) := mul_nonneg hd0 (mul_nonneg hd0 hΛ0)
  have hA1 : M * (volume.real U)⁻¹ ≤ (3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹ := by
    nlinarith [mul_nonneg hdΛ hMc, mul_nonneg hd0 hMc]
  have hA2 : volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) ≤
      (3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹ := by
    have hp : volume.real U ^ (-(1 / 2 : ℝ)) ≤ (volume.real U)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hUr hUr1 (by norm_num)
    calc volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M)
        ≤ (volume.real U)⁻¹ * (2 * M + d * M) :=
          mul_le_mul_of_nonneg_right hp (add_nonneg (mul_nonneg zero_le_two hM0)
            (mul_nonneg hd0 hM0))
      _ ≤ _ := by nlinarith [mul_nonneg hdΛ hMc, mul_nonneg hd0 hMc]
  have hA3 : d * (d * (Λ * M)) * (volume.real U)⁻¹ ≤
      (3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹ := by
    nlinarith [mul_nonneg hdΛ hMc, mul_nonneg hd0 hMc]
  generalize (3 + (d : ℝ) + d * (d * Λ)) * M * (volume.real U)⁻¹ = A at hA1 hA2 hA3 ⊢
  -- the sum over `k`
  rw [cauchyDirichletCorrectorError_eq_l84c, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have e1 := (negativeSobolevOneNorm_lemma84Term1_le hd hφ hε hUm hU0 hUsub k
    ((continuousOn_fderiv_slice_l84c hU (hψ k) (0, 1) ht).aestronglyMeasurable hUm)
    (fun x hx => (hM k (x, t) ⟨hx, ht⟩).1)).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hA1) (by positivity))
  have e2 : ∑ i, negativeSobolevOneNorm 2 U (fun x =>
      -PDE.parSpaceGrad (ψ k) (x, t) i * lemma84Flux a aBar ε Dφ k x i) 0 ≤
      ENNReal.ofReal A * ∑ i, negativeSobolevOneNorm 2 (triadicCube d 0)
        (fun x => lemma84Flux a aBar ε Dφ k x i) 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (negativeSobolevOneNorm_lemma84Term2_le hd aBar hφ hε hU0
      hUsub k i (hψs k i) (fun x hx => (hM k (x, t) ⟨hx, ht⟩).2.1 i)
      (fun x hx j => (hM k (x, t) ⟨hx, ht⟩).2.2 i j)).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hA2) (by positivity))
  have hw : ∀ i, AEStronglyMeasurable
      (fun x => (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)) i) (volume.restrict U) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.aestronglyMeasurable_fun_sum (f := fun j x => a (ε⁻¹ • x) i j *
      PDE.parSpaceGrad (ψ k) (x, t) j) Finset.univ fun j _ =>
        (aestronglyMeasurable_entry_slice_l84c a hε U i j).mul
          ((continuousOn_fderiv_slice_l84c hU (hψ k) (PDE.basisVec j, 0) ht).aestronglyMeasurable
            hUm)
  have e3 := (negativeSobolevOneNorm_lemma84Term3_le hd hφ hε hUm hU0 hUsub k hw
    (B := d * (Λ * M)) (fun x hx i => abs_mulVec_apply_le_l84b
      (fun i j => abs_coefficient_entry_le a _ i j) (fun j => (hM k (x, t) ⟨hx, ht⟩).2.1 j) i)).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hA3) (by positivity))
  refine (add_le_add (add_le_add e1 e2) e3).trans
    ((add_add_le_two_mul_l84c _ _ _).trans_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-! ## Items 5-6: term 4 and the assembly -/

/-- `|(A - B)v| ≤ 2d²Λ|v|` for matrices with entries bounded by `Λ`. -/
private theorem euclideanNorm_mulVec_sub_le_l84c {A B : Mat d} {Λ : ℝ} (hA : ∀ i j, |A i j| ≤ Λ)
    (hB : ∀ i j, |B i j| ≤ Λ) (v : Vec d) :
    euclideanNorm (A.mulVec v - B.mulVec v) ≤ 2 * d * (d * Λ) * euclideanNorm v := by
  have h := euclideanNorm_le_of_abs_le_l84c (v := A.mulVec v - B.mulVec v)
    (B := 2 * (d * (Λ * euclideanNorm v))) fun i => by
      rw [Pi.sub_apply]
      have h1 := abs_mulVec_apply_le_l84b hA (fun j => abs_apply_le_euclideanNorm'' v j) i
      have h2 := abs_mulVec_apply_le_l84b hB (fun j => abs_apply_le_euclideanNorm'' v j) i
      linarith [abs_sub (A.mulVec v i) (B.mulVec v i)]
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **Hölder's inequality of term 4.** For `S` measurable and `δ > 0`,
`‖1_S g‖_{L̲²(V)} ≤ (|S ∩ V|/|V|)^{δ/(4+2δ)} ‖g‖_{L̲^{2+δ}(V)}`. -/
theorem spaceTimeMeanLpNorm_two_indicator_le {V S : Set (Vec d × ℝ)} (hSm : MeasurableSet S)
    {δ : ℝ} (hδ : 0 < δ) {g : Vec d × ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict V)) :
    spaceTimeMeanLpNorm V 2 (S.indicator g) ≤
      ((volume V)⁻¹ * volume (S ∩ V)) ^ (δ / (4 + 2 * δ)) *
        spaceTimeMeanLpNorm V (ENNReal.ofReal (2 + δ)) g := by
  unfold spaceTimeMeanLpNorm
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm]
  have hq : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := ((volume V)⁻¹ • volume.restrict V).restrict S) hq ((hg.smul_measure _).restrict)
  have hexp : 1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal (2 + δ)).toReal = δ / (4 + 2 * δ) := by
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofNat]
    field_simp
    ring
  have hS : ((volume V)⁻¹ • volume.restrict V).restrict S univ =
      (volume V)⁻¹ * volume (S ∩ V) := by
    rw [Measure.restrict_apply_univ, Measure.smul_apply, Measure.restrict_apply hSm, smul_eq_mul]
  rw [hexp, hS] at h1
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (eLpNorm_mono_measure g Measure.restrict_le_self) (by positivity)

/-- **Term 4** (AKM 19305-19312), in time. For `U` bounded of positive measure, `V = U × I`, a
continuous cutoff with `|1 - η| ≤ 1` and `|{η ≠ 1} ∩ V| ≤ C_S r`, coefficients with entries at most
`Λ` and `Du ∈ L²(V)`, the time slices of `(1 - η)(a^ε - aBar)Du` have a measurable `L̲²(U)` norm
and `(⨍_I ‖(1 - η)(a^ε - aBar)Du(·, t)‖²_{L̲²(U)} dt)^{1/2} ≤
2d²Λ (C_S/|V|)^{δ/(4+2δ)} r^{δ/(4+2δ)} ‖Du‖_{L̲^{2+δ}(V)}`: Hölder's inequality with the
measure of `{η ≠ 1}`. -/
theorem timeMeanL2_lemma84Term4_le (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    (haBar : ∀ i j, |aBar i j| ≤ Λ) {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} (hUm : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {η : Vec d × ℝ → ℝ} (hηc : Continuous η) (hη1 : ∀ z, |1 - η z| ≤ 1) {CS r : ℝ}
    (hCS : 0 < CS) (hr : 0 < r) (hS : volume.real {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} ≤ CS * r)
    {δ : ℝ} (hδ : 0 < δ) {Du : Vec d × ℝ → Vec d}
    (hDu : ∀ i, MemLp (fun z => Du z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) :
    AEMeasurable (fun t => PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (-((1 - η (x, t)) •
      ((a (ε⁻¹ • x)).mulVec (Du (x, t)) - aBar.mulVec (Du (x, t)))))))
      (volume.restrict (Ioo t₀ t₁)) ∧
    timeMeanL2 (Ioo t₀ t₁) (fun t => PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm
      (-((1 - η (x, t)) • ((a (ε⁻¹ • x)).mulVec (Du (x, t)) - aBar.mulVec (Du (x, t))))))) ≤
      ENNReal.ofReal (2 * d * (d * Λ) *
          (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ))) *
        ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) *
        spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ))
          (fun z => euclideanNorm (Du z)) := by
  have hVm : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hUm.prod measurableSet_Ioo
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hVeq : volume (U ×ˢ Ioo t₀ t₁) = volume U * ENNReal.ofReal (t₁ - t₀) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have hV0 : volume (U ×ˢ Ioo t₀ t₁) ≠ 0 := by
    rw [hVeq]
    exact mul_ne_zero hU0 (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hVt : volume (U ×ˢ Ioo t₀ t₁) ≠ ⊤ := by
    rw [hVeq]
    exact ENNReal.mul_ne_top hUt ENNReal.ofReal_ne_top
  have hVr : 0 < volume.real (U ×ˢ Ioo t₀ t₁) := ENNReal.toReal_pos hV0 hVt
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (haBar ⟨0, hd⟩ ⟨0, hd⟩)
  have hc4 : 0 ≤ 2 * (d : ℝ) * (d * Λ) := mul_nonneg (mul_nonneg zero_le_two hd0) (mul_nonneg hd0 hΛ0)
  have he0 : 0 ≤ δ / (4 + 2 * δ) := div_nonneg hδ.le (by linarith)
  -- the field is measurable on `U × I`
  have hcomp : ∀ i, AEStronglyMeasurable (fun z : Vec d × ℝ =>
      (-((1 - η z) • ((a (ε⁻¹ • z.1)).mulVec (Du z) - aBar.mulVec (Du z)))) i)
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := by
    intro i
    have h1 : AEStronglyMeasurable (fun z : Vec d × ℝ =>
        (a (ε⁻¹ • z.1)).mulVec (Du z) i - aBar.mulVec (Du z) i)
        (volume.restrict (U ×ˢ Ioo t₀ t₁)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.aestronglyMeasurable_fun_sum (f := fun j z => a (ε⁻¹ • z.1) i j * Du z j)
        Finset.univ fun j _ => (aestronglyMeasurable_entry_l84b a hε hUb t₀ t₁ i j).mul
          (hDu j).aestronglyMeasurable).sub
        (Finset.aestronglyMeasurable_fun_sum (f := fun j z => aBar i j * Du z j) Finset.univ
          fun j _ => (hDu j).aestronglyMeasurable.const_mul _)
    have hηm : AEStronglyMeasurable (fun z : Vec d × ℝ => 1 - η z)
        (volume.restrict (U ×ˢ Ioo t₀ t₁)) := (continuous_const.sub hηc).aestronglyMeasurable
    refine ((hηm.mul h1).neg).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.neg_apply, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hfm := aestronglyMeasurable_euclideanNorm_l84c hcomp
  obtain ⟨hm, heq⟩ := timeMeanL2_eLpMeanNormOn_eq hU0 hUt hfm
  refine ⟨hm, le_trans (le_of_eq heq) ?_⟩
  -- Hölder's inequality with the measure of `{η ≠ 1}`
  have hSm : MeasurableSet {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} :=
    hVm.inter (isOpen_ne_fun hηc continuous_const).measurableSet
  have hgm : AEStronglyMeasurable (fun z => euclideanNorm (Du z))
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    aestronglyMeasurable_euclideanNorm_l84c fun i => (hDu i).aestronglyMeasurable
  have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  have hpt : ∀ z ∈ U ×ˢ Ioo t₀ t₁,
      ‖euclideanNorm (-((1 - η z) • ((a (ε⁻¹ • z.1)).mulVec (Du z) - aBar.mulVec (Du z))))‖ ≤
        2 * d * (d * Λ) *
          ‖{z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1}.indicator (fun z => euclideanNorm (Du z)) z‖ := by
    intro z hz
    by_cases hη : η z = 1
    · rw [hη, sub_self, zero_smul, neg_zero, h0, norm_zero]
      exact mul_nonneg hc4 (norm_nonneg _)
    · rw [Set.indicator_of_mem (show z ∈ {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} from ⟨hz, hη⟩),
        Real.norm_of_nonneg (euclideanNorm_nonneg _), Real.norm_of_nonneg (euclideanNorm_nonneg _),
        ← neg_smul, euclideanNorm_smul, abs_neg]
      calc |1 - η z| * euclideanNorm ((a (ε⁻¹ • z.1)).mulVec (Du z) - aBar.mulVec (Du z))
          ≤ 1 * (2 * d * (d * Λ) * euclideanNorm (Du z)) :=
            mul_le_mul (hη1 z) (euclideanNorm_mulVec_sub_le_l84c
              (fun i j => abs_coefficient_entry_le a _ i j) haBar _) (euclideanNorm_nonneg _)
              zero_le_one
        _ = _ := one_mul _
  have h2 : spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) 2 (fun z =>
      euclideanNorm (-((1 - η z) • ((a (ε⁻¹ • z.1)).mulVec (Du z) - aBar.mulVec (Du z))))) ≤
      ENNReal.ofReal (2 * d * (d * Λ)) * spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) 2
        ({z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1}.indicator (fun z => euclideanNorm (Du z))) := by
    unfold spaceTimeMeanLpNorm
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hfm.smul_measure _)
      (Measure.ae_smul_measure ((ae_restrict_mem hVm).mono hpt) _) 2
  have h3 := spaceTimeMeanLpNorm_two_indicator_le (V := U ×ˢ Ioo t₀ t₁) hSm hδ hgm
  have hSV : {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} ∩ (U ×ˢ Ioo t₀ t₁) =
      {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} := Set.inter_eq_left.2 fun z hz => hz.1
  have hSt : volume {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} ≠ ⊤ :=
    ne_top_of_le_ne_top hVt (measure_mono fun z hz => hz.1)
  have hmeas : (volume (U ×ˢ Ioo t₀ t₁))⁻¹ * volume {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} =
      ENNReal.ofReal ((volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ *
        volume.real {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1}) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hVr.le), ENNReal.ofReal_inv_of_pos hVr, measureReal_def,
      measureReal_def, ENNReal.ofReal_toReal hVt, ENNReal.ofReal_toReal hSt]
  have hle : (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ * volume.real {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} ≤
      CS / volume.real (U ×ˢ Ioo t₀ t₁) * r := by
    rw [div_mul_eq_mul_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hVr.le)
  have h4 : ((volume (U ×ˢ Ioo t₀ t₁))⁻¹ *
      volume ({z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} ∩ (U ×ˢ Ioo t₀ t₁))) ^ (δ / (4 + 2 * δ)) ≤
      ENNReal.ofReal ((CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ))) *
        ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) := by
    rw [hSV, hmeas]
    calc ENNReal.ofReal ((volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ *
          volume.real {z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1}) ^ (δ / (4 + 2 * δ))
        ≤ ENNReal.ofReal (CS / volume.real (U ×ˢ Ioo t₀ t₁) * r) ^ (δ / (4 + 2 * δ)) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) he0
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (div_nonneg hCS.le hVr.le) hr.le) he0,
            Real.mul_rpow (div_nonneg hCS.le hVr.le) hr.le, ENNReal.ofReal_mul (by positivity)]
  calc spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) 2 (fun z =>
        euclideanNorm (-((1 - η z) • ((a (ε⁻¹ • z.1)).mulVec (Du z) - aBar.mulVec (Du z)))))
      ≤ _ := h2
    _ ≤ ENNReal.ofReal (2 * d * (d * Λ)) *
          (((volume (U ×ˢ Ioo t₀ t₁))⁻¹ *
            volume ({z ∈ U ×ˢ Ioo t₀ t₁ | η z ≠ 1} ∩ (U ×ˢ Ioo t₀ t₁))) ^ (δ / (4 + 2 * δ)) *
          spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ))
            (fun z => euclideanNorm (Du z))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ ENNReal.ofReal (2 * d * (d * Λ)) *
          (ENNReal.ofReal ((CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ))) *
            ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) *
          spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ))
            (fun z => euclideanNorm (Du z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity)
    _ = _ := by
        rw [ENNReal.ofReal_mul hc4]
        ring

/-- `‖∇u‖_{L̲²(V)} ≤ ‖∇u‖_{L̲^p(V)}` for `p ≥ 2`, with the root mean square `vectorRms` on the
left. -/
theorem ofReal_vectorRms_le_spaceTimeMeanLpNorm {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    (hVt : volume V ≠ ⊤) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict V)) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    ENNReal.ofReal (vectorRms volume V G) ≤
      spaceTimeMeanLpNorm V p (fun z => euclideanNorm (G z)) := by
  unfold spaceTimeMeanLpNorm
  have : IsProbabilityMeasure ((volume V)⁻¹ • volume.restrict V) := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hV0 hVt]⟩
  refine le_trans (le_of_eq ?_) (eLpNorm_le_eLpNorm_of_exponent_le hp)
  have hg : MemLp (fun z => euclideanNorm (G z)) 2 (volume.restrict V) := by
    refine (memLp_finsetSum (f := fun i z => |G z i|) Finset.univ fun i _ => (hG i).abs).of_le
      (aestronglyMeasurable_euclideanNorm_l84c fun i => (hG i).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (euclideanNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact euclideanNorm_le_sum_abs_apply _
  have hint : ∫ z in V, ‖euclideanNorm (G z)‖ ^ (2 : ℝ) = ∫ z in V, euclideanSq (G z) :=
    integral_congr_ae (ae_of_all _ fun z => by
      dsimp only
      rw [Real.norm_of_nonneg (euclideanNorm_nonneg _), Real.rpow_two, euclideanNorm,
        Real.sq_sqrt (euclideanSq_nonneg' _)])
  rw [(hg.smul_measure (ENNReal.inv_ne_top.2 hV0)).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, integral_smul_measure, ENNReal.toReal_ofNat, hint, vectorRms,
    setAverage_eq, ENNReal.toReal_inv, ← measureReal_def, Real.sqrt_eq_rpow, one_div]

/-- **`‖f‖_{H̲¹_par} ≤ ‖f‖_{W̲^{1,p}_par}`, gradient parts**, `p ≥ 2` (Jensen on each part of (8.3)
and (8.5)): `‖Df‖_{L̲²(V)} + ‖G‖_{L̲²(V)} ≤ ‖f‖_{W̲^{1,p}_par(V)}`, with `∂ₜf = ∇·G`, so that
`‖G‖_{L̲²(V)}` bounds `‖∂ₜf‖_{L̲²(I; H̲⁻¹(U))}`. -/
theorem ofReal_vectorRms_add_le_parabolicSobolevNorm {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    (hVt : volume V ≠ ⊤) {f : Vec d × ℝ → ℝ} {Df G : Vec d × ℝ → Vec d}
    (hDf : ∀ i, MemLp (fun z => Df z i) 2 (volume.restrict V))
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict V)) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    ENNReal.ofReal (vectorRms volume V Df) + ENNReal.ofReal (vectorRms volume V G) ≤
      parabolicSobolevNorm V p f Df G := by
  unfold parabolicSobolevNorm
  calc ENNReal.ofReal (vectorRms volume V Df) + ENNReal.ofReal (vectorRms volume V G)
      ≤ spaceTimeMeanLpNorm V p (fun z => euclideanNorm (Df z)) +
          spaceTimeMeanLpNorm V p (fun z => euclideanNorm (G z)) :=
        add_le_add (ofReal_vectorRms_le_spaceTimeMeanLpNorm hV0 hVt hDf hp)
          (ofReal_vectorRms_le_spaceTimeMeanLpNorm hV0 hVt hG hp)
    _ ≤ _ := by
        rw [add_assoc]
        exact le_add_self

private theorem final_algebra_l84c {Ca Cb CE CH ρ ρe N : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hCE : 0 ≤ CE) (hCH : 0 ≤ CH) (hρ : 0 ≤ ρ) {E P F : ℝ≥0∞}
    (hNF : ENNReal.ofReal N ≤ ENNReal.ofReal CE * F) (hP : P ≤ ENNReal.ofReal CH * F) :
    ENNReal.ofReal (Ca * ρ * N) * E + ENNReal.ofReal Cb * ENNReal.ofReal ρe * P ≤
      ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρe + ENNReal.ofReal ρ * E) *
        F := by
  have hb := mul_nonneg (by linarith : (0 : ℝ) ≤ Cb + 1) hCH
  have hae := mul_nonneg hCa hCE
  have h1 : ENNReal.ofReal Ca * ENNReal.ofReal CE ≤ ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) := by
    rw [← ENNReal.ofReal_mul hCa]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : ENNReal.ofReal Cb * ENNReal.ofReal CH ≤ ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) := by
    rw [← ENNReal.ofReal_mul hCb]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  rw [ENNReal.ofReal_mul (mul_nonneg hCa hρ), ENNReal.ofReal_mul hCa]
  calc ENNReal.ofReal Ca * ENNReal.ofReal ρ * ENNReal.ofReal N * E +
        ENNReal.ofReal Cb * ENNReal.ofReal ρe * P
      ≤ ENNReal.ofReal Ca * ENNReal.ofReal ρ * (ENNReal.ofReal CE * F) * E +
          ENNReal.ofReal Cb * ENNReal.ofReal ρe * (ENNReal.ofReal CH * F) := by
        gcongr
    _ = (ENNReal.ofReal Ca * ENNReal.ofReal CE) * (ENNReal.ofReal ρ * E * F) +
          (ENNReal.ofReal Cb * ENNReal.ofReal CH) * (ENNReal.ofReal ρe * F) := by ring
    _ ≤ ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρ * E * F) +
          ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρe * F) := by
        gcongr
    _ = ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρe + ENNReal.ofReal ρ * E) *
          F := by ring

/-! ## Lemma 8.4 from the global Meyers estimate -/

/-- **The global Meyers estimate (8.17)** for the homogenized equation, in the form used by the
proof of Lemma 8.4: there is `δ₀(d, Λ, U) > 0` such that for `δ ∈ (0, δ₀]`,
`‖∇u‖_{L̲^{2+δ}(I × U)} ≤ C ‖f‖_{W̲^{1,2+δ}_par(I × U)}` for the solution `u ∈ f + H¹_par,⊔(I × U)`
of `∂ₜu - ∇·aBar∇u = 0` in `I × U`. The print states (8.17) for the full norm `‖u‖_{W^{1,2+δ}_par}`
and does not prove it ("[7, Proposition B.2]", AKM 19155-19163); the proof of Lemma 8.4 uses only
its gradient part. -/
def meyers_8_17_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 →
  ∃ C : ℝ, 0 < C ∧ ∀ aBar : Mat d, aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
      spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ))
          (fun z => euclideanNorm (u.grad z)) ≤
        ENNReal.ofReal C *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G

/-- **Lemma 8.4** (AKM 19164-19318), from the global Meyers estimate (8.17): `δ₀` is the exponent
of (8.17), and the four terms of the printed proof are bounded at each time by (8.15), (8.16)
(`exists_lemma84_multipliers`), the definition of `E(ε)` and, for the fourth, Hölder's inequality
with `|{η ≠ 1}| ≤ C r` (`exists_volume_cauchyDirichletCutoff_ne_one_le`) and (8.17). In the first
three the factor `‖∇u‖_{L̲²(I × U)}` of the `L^∞` bounds (8.16) of the multipliers is bounded as in
the print (AKM 19146-19148 with E3, 19272-19274, 19292, 19301) by the energy estimate
`‖∇u‖_{L̲²} ≤ C(Λ) (‖∇f‖_{L̲²} + ‖G‖_{L̲²})` (`vectorRms_grad_le_of_parabolicDirichlet`) and then
by `C ‖f‖_{W̲^{1,2+δ}_par}` (`ofReal_vectorRms_add_le_parabolicSobolevNorm`, (8.18)); (8.17) is used
for the fourth term only. -/
theorem lemma_8_4_of_inputs (h3 : meyers_8_17_statement) : lemma_8_4_statement := by
  intro d Λ hd U hUL hUsub
  obtain ⟨δ₀, hδ₀, hM3⟩ := h3 d Λ hd U hUL hUsub
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁ K hK => ?_⟩
  obtain ⟨CH, hCH, hH⟩ := hM3 δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  have hU : IsOpen U := hUL.1
  have hUm : MeasurableSet U := hU.measurableSet
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  have hU0 : volume U ≠ 0 := hU.measure_ne_zero volume hUL.2.1.nonempty
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hUr : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hVeq : volume (U ×ˢ Ioo t₀ t₁) = volume U * ENNReal.ofReal (t₁ - t₀) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have hV0 : volume (U ×ˢ Ioo t₀ t₁) ≠ 0 := by
    rw [hVeq]
    exact mul_ne_zero hU0 (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hVt : volume (U ×ˢ Ioo t₀ t₁) ≠ ⊤ := by
    rw [hVeq]
    exact ENNReal.mul_ne_top hUt ENNReal.ofReal_ne_top
  have hVr : 0 < volume.real (U ×ˢ Ioo t₀ t₁) := ENNReal.toReal_pos hV0 hVt
  have hI0 : volume (Ioo t₀ t₁) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hIt : volume (Ioo t₀ t₁) ≠ ⊤ := measure_Ioo_lt_top.ne
  by_cases hΛ : 1 ≤ Λ
  swap
  · refine ⟨1, one_pos, fun a aBar _ haBar => ?_⟩
    exfalso
    have h := haBar (unitVector ⟨0, hd0⟩)
    have h1 : euclideanSq (unitVector (⟨0, hd0⟩ : Fin d)) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [h1] at h
    linarith [h.1.trans h.2]
  obtain ⟨CM, hCM, hmult⟩ := exists_lemma84_multipliers d hΛ U hU hUb t₀ t₁ K hK.le
  obtain ⟨CS, hCS, hS⟩ := exists_volume_cauchyDirichletCutoff_ne_one_le hUL hUb ht₀₁.le
  have hd0' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hCa : 0 ≤ 2 * ((3 + d + d * (d * Λ)) * CM * (volume.real U)⁻¹) := by
    have : 0 ≤ (3 + d + d * (d * Λ)) := by
      have := mul_nonneg hd0' (mul_nonneg hd0' hΛ0)
      linarith
    have := mul_nonneg (mul_nonneg this hCM.le) (inv_nonneg.2 hUr.le)
    linarith
  have hCb : 0 ≤ 2 * d * (d * Λ) * (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hd0') (mul_nonneg hd0' hΛ0))
      (Real.rpow_nonneg (div_nonneg hCS.le hVr.le) _)
  have hCE : (0 : ℝ) ≤ 2 * |Λ| + 2 := by positivity
  refine ⟨2 * ((3 + d + d * (d * Λ)) * CM * (volume.real U)⁻¹) * (2 * |Λ| + 2) +
      (2 * d * (d * Λ) * (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ)) + 1) * CH,
    by nlinarith [mul_nonneg hCa hCE, mul_pos (by linarith : (0 : ℝ) <
      2 * d * (d * Λ) * (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ)) + 1) hCH], ?_⟩
  intro a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG u hDir hu w hw
  have hr : 0 < r := hε.trans_le hεr
  obtain ⟨ψ, hψ, hψu, hψs, hψb⟩ := hmult aBar hsym haBar r hr η hη u hu
  have hη1 : ∀ z, |1 - η z| ≤ 1 := fun z =>
    abs_le.mpr ⟨by linarith [(hη.2.1 z).2], by linarith [(hη.2.1 z).1]⟩
  have hN0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad := Real.sqrt_nonneg _
  have hρ : 0 ≤ r ^ (-(3 + (2 + (d : ℝ)) / 2)) := Real.rpow_nonneg hr.le _
  have hp2 : r ^ (-(2 + (2 + (d : ℝ)) / 2)) ≤ r ^ (-(3 + (2 + (d : ℝ)) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  have hp1 : r ^ (-(1 + (2 + (d : ℝ)) / 2)) ≤ r ^ (-(3 + (2 + (d : ℝ)) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = CM * r ^ (-(3 + (2 + (d : ℝ)) / 2)) *
      vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad := ⟨_, rfl⟩
  have hle : ∀ {s : ℝ}, r ^ s ≤ r ^ (-(3 + (2 + (d : ℝ)) / 2)) →
      CM * r ^ s * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad ≤ M := fun h => by
    rw [hM]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hCM.le) hN0
  have hMb : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |PDE.parTimeDeriv (ψ k) z| ≤ M ∧
      (∀ i, |PDE.parSpaceGrad (ψ k) z i| ≤ M) ∧
      ∀ i j, |coordinateDerivative j (fun y => PDE.parSpaceGrad (ψ k) (y, z.2) i) z.1| ≤ M := by
    intro k z hz
    obtain ⟨-, h1, h2, -, h4⟩ := hψb k z hz
    exact ⟨h1.trans (hle hp2), fun i => (h2 i).trans (hle hp1), fun i j => (h4 i j).trans (hle hp2)⟩
  -- step 1
  have h1 := parabolicResidualNorm_lemma84_le hd0 hφ hε hU hUb hUsub hη hψ
    (fun k => ⟨M, fun z hz => ⟨(hMb k z hz).1, (hMb k z hz).2.1⟩⟩) u w hu hψu hw
  -- step 2 at almost every time: items 1-4
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)),
      negativeSobolevOneNorm 2 U (fun x => lemma84Source a aBar ε φ Dφ ψ (x, t))
        (fun x => lemma84Field a aBar ε φ η ψ u.grad (x, t)) ≤
      ENNReal.ofReal (2 * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹)) *
          cauchyDirichletCorrectorError a aBar ε φ Dφ +
        PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (-((1 - η (x, t)) •
          ((a (ε⁻¹ • x)).mulVec (u.grad (x, t)) - aBar.mulVec (u.grad (x, t)))))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_all_iff.2 fun i => ae_slice_memLp_restrict hUm (u.gradMemL2 i)] with t ht hDu
    exact negativeSobolevOneNorm_lemma84Slice_le_bound hd0 hφ hε hU hU0 hUsub hη.1.continuous
      hη1 hψ hMb ht (fun k i => hψs k i t ht) hDu
  -- item 5: term 4
  obtain ⟨hLm, hL⟩ := timeMeanL2_lemma84Term4_le hd0 (abs_entry_le_l84c hsym haBar) hε hUm hUb
    hU0 ht₀₁ hη.1.continuous hη1 hCS hr (hS r K η hr hr1.le hη) hδ (Du := u.grad) u.gradMemL2
  -- item 6: the factor `‖∇u‖_{L̲²}` of terms 1-3 by the energy estimate, and (8.17) for term 4
  have hP := hH aBar hsym haBar f G hfG u hDir hu
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have : IsFiniteMeasure (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    isFiniteMeasure_restrict.2 hVt
  have hG2 : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    fun i => (hfG.2.2.1 i).mono_exponent hq2
  have hE := vectorRms_grad_le_of_parabolicDirichlet hU ht₀₁ hsym haBar f u hG2 hfG.2.2.2 hDir hu
  have hJ := ofReal_vectorRms_add_le_parabolicSobolevNorm (f := f.toFun) hV0 hVt f.gradMemL2 hG2
    hq2
  have hNF : ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) ≤
      ENNReal.ofReal (2 * |Λ| + 2) *
        parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G := by
    have hf0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) f.grad := Real.sqrt_nonneg _
    have hG0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) G := Real.sqrt_nonneg _
    have h2 : (2 : ℝ) * vectorRms volume (U ×ˢ Ioo t₀ t₁) G ≤
        (2 * |Λ| + 2) * vectorRms volume (U ×ˢ Ioo t₀ t₁) G :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Λ]) hG0
    calc ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad)
        ≤ ENNReal.ofReal ((2 * |Λ| + 2) * vectorRms volume (U ×ˢ Ioo t₀ t₁) f.grad +
            (2 * |Λ| + 2) * vectorRms volume (U ×ˢ Ioo t₀ t₁) G) :=
          ENNReal.ofReal_le_ofReal (hE.trans (add_le_add le_rfl h2))
      _ = ENNReal.ofReal (2 * |Λ| + 2) *
            (ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) f.grad) +
              ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) G)) := by
          rw [← mul_add, ENNReal.ofReal_mul hCE, ENNReal.ofReal_add hf0 hG0]
      _ ≤ _ := mul_le_mul' le_rfl hJ
  refine h1.trans ((timeMeanL2_mono_ae hae).trans ((timeMeanL2_add_le aemeasurable_const hLm).trans
    ?_))
  rw [timeMeanL2_const hI0 hIt]
  refine (add_le_add le_rfl hL).trans ?_
  have hX : 2 * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) =
      2 * ((3 + d + d * (d * Λ)) * CM * (volume.real U)⁻¹) * r ^ (-(3 + (2 + (d : ℝ)) / 2)) *
        vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad := by
    rw [hM]
    ring
  rw [hX]
  exact final_algebra_l84c hCa hCb hCE hCH.le hρ hNF hP

end QSH
