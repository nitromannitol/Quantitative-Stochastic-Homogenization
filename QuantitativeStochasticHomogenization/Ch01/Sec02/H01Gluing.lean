import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer

/-!
# Gluing functions of `H¹₀` over disjoint open pieces

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.2, Step 5 of the proof of Lemma 1.1: the function (1.18) glued from functions of
`ℓ_p + H¹₀(Uᵢ)` lies in `ℓ_p + H¹₀(U)`, since each piece is approximated by tests supported in `Uᵢ`
and the glued tests approximate the glued function.

* `H01.indicator_of_subset`: the extension by zero of a function of `H¹₀(Q)` lies in `H¹₀(U)` for
  an open `Q ⊆ U`, with the extension by zero of its weak gradient.
* `H01.sum_indicator_of_subset`: the sum of such extensions over finitely many open pieces.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

open BaseExponent

/-! ## Zero extension in `H¹₀` -/

private theorem gradient_eq_zero_of_notMem_tsupport' {v : Vec d → ℝ} {x : Vec d}
    (hx : x ∉ tsupport v) : gradient v x = 0 := by
  funext i
  simp [gradient, coordinateDerivative, fderiv_of_notMem_tsupport ℝ hx]

private theorem setIntegral_eq_of_forall_notMem_eq_zero {Q U : Set (Vec d)} (hQU : Q ⊆ U)
    {f : Vec d → ℝ} (h : ∀ x, x ∉ Q → f x = 0) : ∫ x in U, f x = ∫ x in Q, f x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h x fun hxQ => hx (hQU hxQ)),
    setIntegral_eq_integral_of_forall_compl_eq_zero h]

/-- **Extension by zero in `H¹₀`.** If `Q ⊆ U` is open, `U` has finite measure and `u ∈ H¹₀(Q)`
has weak gradient `g`, then the extensions of `u` and `g` by zero lie in `H¹₀(U)`, with the second
the weak gradient of the first. -/
theorem H01.indicator_of_subset {Q U : Set (Vec d)} (hQo : IsOpen Q) (hQU : Q ⊆ U)
    (hU : volume U ≠ ⊤) {u : Vec d → ℝ} {g : Vec d → Vec d} (h : H01 Q u g) :
    H01 U (Q.indicator u) (Q.indicator g) := by
  obtain ⟨hu2, hg2, -, v, hv, hvu, hvg⟩ := h
  have hQm := hQo.measurableSet
  have hrs : (volume.restrict U).restrict Q = volume.restrict Q := by
    rw [Measure.restrict_restrict hQm, inter_eq_left.mpr hQU]
  have hu2' : MemLp (Q.indicator u) 2 (volume.restrict U) :=
    (memLp_indicator_iff_restrict hQm).2 (by rwa [hrs])
  have hg2' : MemLp (Q.indicator g) 2 (volume.restrict U) :=
    (memLp_indicator_iff_restrict hQm).2 (by rwa [hrs])
  have hvU : ∀ n, IsSpatialTest U (v n) := fun n => ⟨(hv n).1, (hv n).2.1, (hv n).2.2.trans hQU⟩
  have hv0 : ∀ n x, x ∉ Q → v n x = 0 := fun n x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ((hv n).2.2 h)
  have hdv0 : ∀ n x, x ∉ Q → gradient (v n) x = 0 := fun n x hx =>
    gradient_eq_zero_of_notMem_tsupport' fun h => hx ((hv n).2.2 h)
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  refine ⟨hu2', hg2', fun i => ⟨?_, ?_, fun ψ hψ => ?_⟩, v, hvU, ?_, ?_⟩
  · exact IntegrableOn.locallyIntegrableOn (hu2'.integrable one_le_two)
  · exact IntegrableOn.locallyIntegrableOn ((MemLp.eval hg2' i).integrable one_le_two)
  · have e1 : ∫ x in U, Q.indicator u x * coordinateDerivative i ψ x =
        ∫ x in Q, u x * coordinateDerivative i ψ x := by
      rw [setIntegral_eq_of_forall_notMem_eq_zero hQU
        (f := fun x => Q.indicator u x * coordinateDerivative i ψ x)
        (fun x hx => by simp [Set.indicator_of_notMem hx])]
      exact setIntegral_congr_fun hQm fun x hx => by simp [Set.indicator_of_mem hx]
    have e2 : ∫ x in U, Q.indicator g x i * ψ x = ∫ x in Q, g x i * ψ x := by
      rw [setIntegral_eq_of_forall_notMem_eq_zero hQU
        (f := fun x => Q.indicator g x i * ψ x)
        (fun x hx => by simp [Set.indicator_of_notMem hx])]
      exact setIntegral_congr_fun hQm fun x hx => by simp [Set.indicator_of_mem hx]
    rw [e1, e2]
    have hpsi : ∀ n, ∫ x in Q, v n x * coordinateDerivative i ψ x =
        -∫ x in Q, gradient (v n) x i * ψ x := by
      intro n
      have h := (hvU n).integral_mul_coordinateDerivative hψ i
      rwa [setIntegral_eq_of_forall_notMem_eq_zero hQU
        (f := fun x => v n x * coordinateDerivative i ψ x)
        (fun x hx => by rw [hv0 n x hx, zero_mul]),
        setIntegral_eq_of_forall_notMem_eq_zero hQU
        (f := fun x => gradient (v n) x i * ψ x)
        (fun x hx => by rw [hdv0 n x hx]; simp)] at h
    have hψL2 : MemLp (fun x => coordinateDerivative i ψ x) 2 (volume.restrict Q) :=
      MemLp.eval (hψ.memLp_gradient _) i
    have hψ0 : MemLp ψ 2 (volume.restrict Q) := hψ.memLp_two _
    have t1 := tendsto_integral_mul_of_tendsto_integral_sq_sub (μ := volume.restrict Q)
      (f := u) (h := fun x => coordinateDerivative i ψ x) (F := fun n => v n) hu2 hψL2
      (fun n => (hv n).memLp_two _) hvu
    have hlim2 : Tendsto (fun n => ∫ x in Q, (gradient (v n) x i - g x i) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hvg
      refine integral_mono ?_ ?_ fun x => ?_
      · exact ((MemLp.eval ((hv n).memLp_gradient _) i).sub (MemLp.eval hg2 i)).integrable_sq
      · exact integrable_euclideanSq_of_memLp (((hv n).memLp_gradient _).sub hg2)
      · exact sq_apply_le_euclideanSq (gradient (v n) x - g x) i
    have t2 := tendsto_integral_mul_of_tendsto_integral_sq_sub (μ := volume.restrict Q)
      (f := fun x => g x i) (h := ψ) (F := fun n x => gradient (v n) x i)
      (MemLp.eval hg2 i) hψ0 (fun n => MemLp.eval ((hv n).memLp_gradient _) i) hlim2
    have t3 : Tendsto (fun n => ∫ x in Q, v n x * coordinateDerivative i ψ x) atTop
        (𝓝 (-∫ x in Q, g x i * ψ x)) :=
      t2.neg.congr fun n => (hpsi n).symm
    exact tendsto_nhds_unique t1 t3
  · refine hvu.congr fun n => ?_
    symm
    rw [setIntegral_eq_of_forall_notMem_eq_zero hQU
      (f := fun x => (v n x - Q.indicator u x) ^ 2)
      (fun x hx => by simp [hv0 n x hx, Set.indicator_of_notMem hx])]
    exact setIntegral_congr_fun hQm fun x hx => by simp [Set.indicator_of_mem hx]
  · refine hvg.congr fun n => ?_
    symm
    rw [setIntegral_eq_of_forall_notMem_eq_zero hQU
      (f := fun x => euclideanSq (gradient (v n) x - Q.indicator g x))
      (fun x hx => by simp [hdv0 n x hx, Set.indicator_of_notMem hx, euclideanSq, dot])]
    exact setIntegral_congr_fun hQm fun x hx => by simp [Set.indicator_of_mem hx]

/-- **Gluing in `H¹₀`.** If `Qₖ ⊆ U` are open, `U` has finite measure and `uₖ ∈ H¹₀(Qₖ)` has weak
gradient `gₖ`, then `Σₖ uₖ 1_{Qₖ} ∈ H¹₀(U)` with weak gradient `Σₖ gₖ 1_{Qₖ}`. -/
theorem H01.sum_indicator_of_subset {ι : Type*} [Fintype ι] {Q : ι → Set (Vec d)}
    {U : Set (Vec d)} (hQo : ∀ k, IsOpen (Q k)) (hQU : ∀ k, Q k ⊆ U) (hU : volume U ≠ ⊤)
    {u : ι → Vec d → ℝ} {g : ι → Vec d → Vec d} (h : ∀ k, H01 (Q k) (u k) (g k)) :
    H01 U (fun x => ∑ k, (Q k).indicator (u k) x) (fun x => ∑ k, (Q k).indicator (g k) x) := by
  classical
  have key : ∀ s : Finset ι, H01 U (fun x => ∑ k ∈ s, (Q k).indicator (u k) x)
      (fun x => ∑ k ∈ s, (Q k).indicator (g k) x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using H01_zero U
    | insert a s ha ih =>
      refine ((H01.indicator_of_subset (hQo a) (hQU a) hU (h a)).linearCombination ih 1 1).congr
        (fun x => ?_) (fun x => ?_)
      · rw [Finset.sum_insert ha]; ring
      · rw [Finset.sum_insert ha, one_smul, one_smul]
  exact key Finset.univ

end QSH
