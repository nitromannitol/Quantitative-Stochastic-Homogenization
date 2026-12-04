import QuantitativeStochasticHomogenization.Ch11.Sec03.MuStarExpectation
import QuantitativeStochasticHomogenization.Ch02.Sec02.SubcubeVariance

/-!
# Probabilistic ingredients of Step 2 of Lemma 11.5

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Lemma 11.5, Step 2, (11.45): the argument is that of Step 2 of the proof of
Lemma 2.13. For a law `P` of Lagrangians satisfying `LagrangianLawHypotheses`:

* `measurable_gradient_muStar_localSigma`: the mean gradient `L ↦ D_q μ*(U, q)ᵢ = ⨍_U ∂ᵢu(·, U, q)`
  is `F_U`-measurable for a bounded open convex `U`;
* `vecVariance_gradient_muStar_partitionCube`: by stationarity, the mean gradients on the
  subcubes `z + □ₙ ⊆ □_{n+r}` have the variance of the mean gradient on `□ₙ`;
* `indepFun_gradient_muStar_corner`: for `n ≥ 1`, the mean gradients on two opposite corner
  subcubes of `□ₙ₊₁`, which are at distance at least `3ⁿ > 1`, are independent.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- The partial derivative of a family of differentiable functions is measurable for any
σ-algebra for which the functions are measurable, being a limit of difference quotients. -/
private theorem measurable_gradient_of_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Ω → Vec d → ℝ} (hdiff : ∀ ω, Differentiable ℝ (F ω))
    (hF : ∀ q, Measurable[m] fun ω => F ω q) (q : Vec d) (i : Fin d) :
    Measurable[m] fun ω => gradient (F ω) q i := by
  let _ : MeasurableSpace Ω := m
  refine measurable_of_tendsto_metrizable
    (f := fun (k : ℕ) (ω : Ω) => (1 / ((k : ℝ) + 1))⁻¹ *
      (F ω (q + (1 / ((k : ℝ) + 1)) • unitVector i) - F ω q)) (fun k => ?_)
    (tendsto_pi_nhds.2 fun ω => ?_)
  · exact ((hF _).sub (hF q)).const_mul _
  · have hd : HasDerivAt (fun t : ℝ => F ω (q + t • unitVector i)) (gradient (F ω) q i) 0 := by
      have h1 : HasFDerivAt (F ω) (fderiv ℝ (F ω) q) (q + (0 : ℝ) • unitVector i) := by
        rw [zero_smul, add_zero]
        exact (hdiff ω q).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => q + t • unitVector i) (unitVector i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector i)).const_add q
      exact h1.comp_hasDerivAt (0 : ℝ) h2
    have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
    have hg : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k => by simp; positivity⟩
    refine (hs.comp hg).congr fun k => ?_
    simp [zero_add, smul_eq_mul]

/-- For a bounded open convex `U`, the mean gradient `L ↦ D_q μ*(U, q)ᵢ = ⨍_U ∂ᵢu(·, U, q)` is
`F_U`-measurable. -/
theorem measurable_gradient_muStar_localSigma {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (q : Vec d) (i : Fin d) :
    Measurable[lagrangianLocalSigma U]
      (fun L : Lagrangian d Λ K => gradient (L.muStar U) q i) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · have h0 : ∀ (L : Lagrangian d Λ K), L.muStar ∅ = fun _ => 0 := fun L => by
      funext q'
      unfold Lagrangian.muStar
      simp only [Measure.restrict_empty, average_zero_measure]
      by_cases h : ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (∅ : Set (Vec d)) u g
      · simp [h]
      · simp [h]
    simp only [h0]
    simp [gradient, coordinateDerivative]
  · exact measurable_gradient_of_measurable
      (fun L : Lagrangian d Λ K => L.differentiable_muStar hUo hUb hUc hne)
      (fun q' => measurable_muStar hUo hUb hUc q') q i

private theorem convex_partitionCube (n : ℕ) (k : Fin d → Fin (3 ^ 1)) :
    Convex ℝ (partitionCube n 1 k) := by
  have h : Convex ℝ (triadicCube d n) := convex_pi fun _ _ => convex_Ioo _ _
  convert h.translate_preimage_right (-latticeShift (partitionCenter n 1 k)) using 1
  ext x
  simp [partitionCube, sub_eq_neg_add]

private theorem isBounded_partitionCube (n : ℕ) (k : Fin d → Fin (3 ^ 1)) :
    Bornology.IsBounded (partitionCube n 1 k) :=
  (isBounded_triadicCube (n + 1)).subset (partitionCube_subset n 1 k)

/-- The mean gradient is `F`-measurable. -/
private theorem measurable_gradient_muStar_partitionCube (n : ℕ) (k : Fin d → Fin (3 ^ 1))
    (q : Vec d) (i : Fin d) :
    Measurable (fun L : Lagrangian d Λ K => gradient (L.muStar (partitionCube n 1 k)) q i) :=
  (measurable_gradient_muStar_localSigma (isOpen_partitionCube n 1 k) (isBounded_partitionCube n k)
    (convex_partitionCube n k) q i).mono (lagrangianLocalSigma_le _) le_rfl

private theorem measurable_gradient_muStar_triadicCube (n : ℕ) (q : Vec d) (i : Fin d) :
    Measurable (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d n)) q i) :=
  (measurable_gradient_muStar_localSigma (isOpen_triadicCube n) (isBounded_triadicCube n)
    (convex_pi fun _ _ => convex_Ioo _ _) q i).mono (lagrangianLocalSigma_le _) le_rfl

/-- The mean gradient on a subcube `z + □ₙ ⊆ □_{n+r}` is that of `□ₙ` at the translated
Lagrangian. -/
private theorem gradient_muStar_partitionCube_eq (n : ℕ) {r : ℕ} (k : Fin d → Fin (3 ^ r))
    (q : Vec d) (L : Lagrangian d Λ K) :
    gradient (L.muStar (partitionCube n r k)) q =
      gradient ((L.translate (latticeShift (partitionCenter n r k))).muStar
        (triadicCube d n)) q := by
  congr 1
  funext q'
  exact (L.muStar_translate _ _ q').symm

/-- Stationarity: the mean gradients on the subcubes `z + □ₙ ⊆ □_{n+r}` have the variance of the
mean gradient on `□ₙ`. -/
theorem vecVariance_gradient_muStar_partitionCube {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) {r : ℕ} (k : Fin d → Fin (3 ^ r)) (q : Vec d) :
    vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (partitionCube n r k)) q) =
      vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d n)) q) := by
  simp_rw [gradient_muStar_partitionCube_eq n k q]
  have hT : AEMeasurable (Lagrangian.translate (latticeShift (partitionCenter n r k))) P :=
    (Lagrangian.measurable_translate (Λ := Λ) (K := K) _).aemeasurable
  have hm : ∀ i, ∫ L, gradient ((L.translate (latticeShift (partitionCenter n r k))).muStar
      (triadicCube d n)) q i ∂P = ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P := fun i => by
    rw [← integral_map hT (measurable_gradient_muStar_triadicCube n q i).aestronglyMeasurable,
      hP.2.1 (partitionCenter n r k)]
  unfold vecVariance
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [hm]
  rw [← integral_map hT (((measurable_gradient_muStar_triadicCube n q i).sub_const _).pow_const
    2).aestronglyMeasurable, hP.2.1 (partitionCenter n r k)]

/-- The opposite corner subcubes `3ⁿ(0 - 1) + □ₙ` and `3ⁿ(2 - 1) + □ₙ` of `□ₙ₊₁` are at distance
at least `3ⁿ`. -/
private theorem le_euclideanNorm_sub_of_corner [NeZero d] {n : ℕ} {x y : Vec d}
    (hx : x ∈ partitionCube n 1 (fun _ => 0)) (hy : y ∈ partitionCube n 1 (fun _ => 2)) :
    (3 : ℝ) ^ n ≤ euclideanNorm (x - y) := by
  have hx0 := mem_partitionCube_iff.mp hx 0
  have hy0 := mem_partitionCube_iff.mp hy 0
  norm_num at hx0 hy0
  have h1 := abs_lt.mp hx0
  have h2 := abs_lt.mp hy0
  have h := abs_apply_le_euclideanNorm (x - y) 0
  rw [Pi.sub_apply] at h
  have h3 : (3 : ℝ) ^ n ≤ |x 0 - y 0| := by
    rw [abs_sub_comm, abs_of_pos (by nlinarith)]
    nlinarith
  exact h3.trans h

/-- Independence of the mean gradients on two opposite corner subcubes of `□ₙ₊₁`, `n ≥ 1`. -/
theorem indepFun_gradient_muStar_corner [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) {n : ℕ} (hn : 1 ≤ n) (q : Vec d) (i : Fin d) :
    IndepFun (fun L : Lagrangian d Λ K => gradient (L.muStar (partitionCube n 1 (fun _ => 0))) q i)
      (fun L : Lagrangian d Λ K => gradient (L.muStar (partitionCube n 1 (fun _ => 2))) q i)
      P := by
  have hsep : ∃ t : ℝ, 1 < t ∧ ∀ x ∈ partitionCube (d := d) n 1 (fun _ => 0),
      ∀ y ∈ partitionCube (d := d) n 1 (fun _ => 2), t ≤ euclideanNorm (x - y) :=
    ⟨(3 : ℝ) ^ n, one_lt_pow₀ (by norm_num) (by omega), fun x hx y hy =>
      le_euclideanNorm_sub_of_corner hx hy⟩
  have hind := hP.2.2 _ _ (isOpen_partitionCube n 1 _).measurableSet
    (isOpen_partitionCube n 1 _).measurableSet hsep
  have hmeas : ∀ k : Fin d → Fin (3 ^ 1),
      Measurable[lagrangianLocalSigma (partitionCube n 1 k)]
        (fun L : Lagrangian d Λ K => gradient (L.muStar (partitionCube n 1 k)) q i) :=
    fun k => measurable_gradient_muStar_localSigma (isOpen_partitionCube n 1 k)
      (isBounded_partitionCube n k) (convex_partitionCube n k) q i
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind (hmeas _).comap_le)
    (hmeas _).comap_le

end QSH
