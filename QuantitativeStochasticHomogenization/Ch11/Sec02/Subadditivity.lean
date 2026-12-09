import QuantitativeStochasticHomogenization.Ch11.Sec02.Quantities
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizerExt
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch01.Sec03.MinimizerOscillation

/-!
# Subadditivity of `μ` and `μ*`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.2, Lemma 11.2, (11.21): for pairwise disjoint open sets `U₁, …, U_N ⊆ U` with
`|U \ ⋃ Uᵢ| = 0`,
`μ(U, p) ≤ Σᵢ |Uᵢ|/|U| μ(Uᵢ, p)` and `μ*(U, q) ≤ Σᵢ |Uᵢ|/|U| μ*(Uᵢ, q)`.

The proof is that of (2.15):

* `H01.indicator_of_subset` and `H01.sum_indicator_of_subset`: the extensions by zero of functions
  of `H¹₀(Uᵢ)` lie in `H¹₀(U)`, and so do their sums, which glue competitors of `μ(Uᵢ, p)`.
* the average over `U` is the weighted sum of the averages over
  the pieces.
* `integrable_toFun_comp`, `mu_le_of_H01`, `le_muStar_of_H1`: the integrands of (11.16) and (11.17)
  are integrable and the infimum and the supremum are over sets bounded below and above, by
  (11.11).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ K : ℝ}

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

/-! ## Splitting averages over a partition -/

/-- **The average over a partition.** For pairwise disjoint open sets `Qₖ ⊆ U` with
`|U \ ⋃ Qₖ| = 0`, `|U| < ∞` and `f` integrable on `U`, `⨍_U f = Σₖ |Qₖ|/|U| ⨍_{Qₖ} f`. -/
private theorem setAverage_eq_sum_of_partition {ι : Type*} [Fintype ι] {U : Set (Vec d)}
    {Q : ι → Set (Vec d)} (hQo : ∀ k, IsOpen (Q k)) (hQd : Pairwise (Function.onFun Disjoint Q))
    (hU : volume U ≠ ⊤) (hQU : ∀ k, Q k ⊆ U) (hnull : volume (U \ ⋃ k, Q k) = 0)
    {f : Vec d → ℝ} (hf : IntegrableOn f U) :
    ⨍ x in U, f x = ∑ k, (volume.real (Q k) / volume.real U) * ⨍ x in Q k, f x := by
  have hae : U =ᵐ[volume] ⋃ k, Q k := by
    refine ae_eq_set.mpr ⟨hnull, ?_⟩
    rw [sdiff_eq_empty.mpr (iUnion_subset hQU), measure_empty]
  have hsplit : ∫ x in U, f x = ∑ k, ∫ x in Q k, f x := by
    rw [setIntegral_congr_set hae, integral_iUnion_fintype (fun k => (hQo k).measurableSet) hQd
      fun k => IntegrableOn.mono_set hf (hQU k)]
  rw [setAverage_eq, smul_eq_mul, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setAverage_eq, smul_eq_mul]
  rcases eq_or_ne (volume (Q k)) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
    simp [Measure.real, h0]
  · have hpos : 0 < volume.real (Q k) :=
      ENNReal.toReal_pos h0 (ne_top_of_le_ne_top hU (measure_mono (hQU k)))
    field_simp

/-- A function bounded below by `c ≤ 0` has average at least `c` over a set of finite measure. -/
theorem le_setAverage_of_forall_le {U : Set (Vec d)} (hU : volume U ≠ ⊤) {c : ℝ} (hc : c ≤ 0)
    {f : Vec d → ℝ} (hf : ∀ x, c ≤ f x) : c ≤ ⨍ x in U, f x := by
  rw [setAverage_eq, smul_eq_mul]
  rcases eq_or_ne (volume U) 0 with h0 | h0
  · simp [Measure.real, h0, hc]
  · have hpos : 0 < volume.real U := ENNReal.toReal_pos h0 hU
    by_cases hi : Integrable f (volume.restrict U)
    · have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
      have h := integral_mono (integrable_const c) hi hf
      rw [setIntegral_const, smul_eq_mul] at h
      rw [← div_eq_inv_mul, le_div_iff₀ hpos]
      linarith
    · rw [integral_undef hi, mul_zero]
      exact hc

/-- A function bounded above by `c ≥ 0` has average at most `c` over a set of finite measure. -/
theorem setAverage_le_of_forall_le {U : Set (Vec d)} (hU : volume U ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    {f : Vec d → ℝ} (hf : ∀ x, f x ≤ c) : ⨍ x in U, f x ≤ c := by
  have h := le_setAverage_of_forall_le hU (c := -c) (by linarith) (f := fun x => -f x)
    (fun x => by linarith [hf x])
  rw [setAverage_eq, smul_eq_mul, integral_neg, mul_neg] at h
  rw [setAverage_eq, smul_eq_mul]
  linarith

namespace Lagrangian

/-! ## Integrability and bounds from (11.11) -/

/-- The growth bound `|L(p, x)| ≤ (|Λ|/2) |p|² + |K| |p|`, from (11.11). -/
theorem abs_toFun_le (L : Lagrangian d Λ K) (p x : Vec d) :
    |L.toFun p x| ≤ |Λ| / 2 * euclideanSq p + |K| * euclideanNorm p := by
  have h1 := L.growth_lower p x
  have h2 := L.growth_upper p x
  have hs := euclideanSq_nonneg p
  have hn := euclideanNorm_nonneg p
  have a1 := mul_nonneg hn (sub_nonneg.2 (le_abs_self K))
  have a2 := mul_nonneg hn (sub_nonneg.2 (neg_abs_le K))
  have a3 := mul_nonneg hs (sub_nonneg.2 (le_abs_self Λ))
  have a4 := mul_nonneg hs (abs_nonneg Λ)
  rw [abs_le]
  constructor <;> nlinarith

/-- **Integrability of the Lagrangian along an `L²` field**: if `G ∈ L²(U)` and `|U| < ∞`, then
`x ↦ L(G(x), x)` is integrable on `U`. -/
theorem integrable_toFun_comp (L : Lagrangian d Λ K) {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) :
    Integrable (fun x => L.toFun (G x) x) (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hm : AEMeasurable (fun x => L.toFun (G x) x) (volume.restrict U) :=
    L.measurable.comp_aemeasurable (hG.aemeasurable.prodMk aemeasurable_id)
  refine Integrable.mono' (((integrable_euclideanSq_of_memLp hG).const_mul (|Λ| / 2 + |K|)).add
    (integrable_const |K|)) hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (L.abs_toFun_le (G x) x).trans ?_
  have hn := euclideanNorm_nonneg (G x)
  have hsq := euclideanSq_nonneg (G x)
  have hK := abs_nonneg K
  have hn1 : euclideanNorm (G x) ≤ euclideanSq (G x) + 1 := by
    nlinarith [sq_nonneg (euclideanNorm (G x) - 1), euclideanNorm_sq (G x)]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left hn1 hK, mul_nonneg hK hsq]

/-- The integrability of `x ↦ q · G(x)` for `G ∈ L²(U)`, `|U| < ∞`. -/
theorem integrable_dot_comp {U : Set (Vec d)} (hU : volume U ≠ ⊤) (q : Vec d) {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) : Integrable (fun x => dot q (G x)) (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  simp only [dot]
  exact integrable_finsetSum _ fun i _ => ((MemLp.eval hG i).integrable one_le_two).const_mul (q i)

/-- The lower bound `L(p, x) ≥ -K²/2`, from (11.11). -/
theorem neg_sq_div_two_le_toFun (L : Lagrangian d Λ K) (p x : Vec d) :
    -(K ^ 2) / 2 ≤ L.toFun p x := by
  have h1 := L.growth_lower p x
  have h2 := euclideanNorm_sq p
  nlinarith [sq_nonneg (euclideanNorm p - K)]

/-- The upper bound `-L(p, x) + q·p ≤ (|K| + |q|)²/2`, from (11.11). -/
theorem neg_toFun_add_dot_le (L : Lagrangian d Λ K) (q p x : Vec d) :
    -L.toFun p x + dot q p ≤ (|K| + euclideanNorm q) ^ 2 / 2 := by
  have h1 := L.growth_lower p x
  have h2 := euclideanNorm_sq p
  have h3 := BaseExponent.dot_le q p
  have hn := euclideanNorm_nonneg p
  have h4 : K * euclideanNorm p ≤ |K| * euclideanNorm p :=
    mul_le_mul_of_nonneg_right (le_abs_self K) hn
  have h5 : dot q p ≤ euclideanNorm q * euclideanNorm p := h3
  nlinarith [sq_nonneg (euclideanNorm p - (|K| + euclideanNorm q))]

/-! ## Competitors for `μ` and `μ*` -/

/-- The set of energies in (11.16) is bounded below by `-K²/2` when `|U| < ∞`. -/
theorem bddBelow_muSet (L : Lagrangian d Λ K) {U : Set (Vec d)} (hU : volume U ≠ ⊤) (p : Vec d) :
    BddBelow {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g ∧
      E = ⨍ x in U, L.toFun (p + g x) x ∂volume} := by
  refine ⟨-(K ^ 2) / 2, ?_⟩
  rintro E ⟨u, g, -, rfl⟩
  exact le_setAverage_of_forall_le hU (by have := sq_nonneg K; linarith)
    fun x => L.neg_sq_div_two_le_toFun _ x

/-- The set of energies in (11.17) is bounded above by `(|K| + |q|)²/2` when `|U| < ∞`. -/
theorem bddAbove_muStarSet (L : Lagrangian d Λ K) {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (q : Vec d) :
    BddAbove {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g ∧
      E = ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) ∂volume} := by
  refine ⟨(|K| + euclideanNorm q) ^ 2 / 2, ?_⟩
  rintro E ⟨u, g, -, rfl⟩
  exact setAverage_le_of_forall_le hU (by positivity) fun x => L.neg_toFun_add_dot_le q (g x) x

/-- **`μ(U, p) ≤ ⨍_U L(p + ∇u, ·)`** for every `u ∈ H¹₀(U)` with weak gradient `g`. -/
theorem mu_le_of_H01 (L : Lagrangian d Λ K) {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (h : H01 U u g) (p : Vec d) :
    L.mu U p ≤ ⨍ x in U, L.toFun (p + g x) x :=
  csInf_le (L.bddBelow_muSet hU p) ⟨u, g, h, rfl⟩

/-- **`⨍_U (-L(∇u, ·) + q·∇u) ≤ μ*(U, q)`** for every `u ∈ H¹(U)` with weak gradient `g`. -/
theorem le_muStar_of_H1 (L : Lagrangian d Λ K) {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (h : H1 U u g) (q : Vec d) :
    ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) ≤ L.muStar U q :=
  le_csSup (L.bddAbove_muStarSet hU q) ⟨u, g, h, rfl⟩

/-- **The lower bound `μ(U, p) ≥ -K²/2`** for `|U| < ∞`. -/
theorem neg_sq_div_two_le_mu (L : Lagrangian d Λ K) {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (p : Vec d) : -(K ^ 2) / 2 ≤ L.mu U p :=
  le_csInf ⟨_, _, _, H01_zero U, rfl⟩ fun _ ⟨_, _, _, hE⟩ => hE ▸
    le_setAverage_of_forall_le hU (by have := sq_nonneg K; linarith)
      fun x => L.neg_sq_div_two_le_toFun _ x

/-- **The upper bound `μ*(U, q) ≤ (|K| + |q|)²/2`** for `|U| < ∞`. -/
theorem muStar_le_sq_div_two (L : Lagrangian d Λ K) {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (q : Vec d) : L.muStar U q ≤ (|K| + euclideanNorm q) ^ 2 / 2 :=
  csSup_le ⟨_, fun _ => 0, fun _ => 0, ⟨(H01_zero U).1, (H01_zero U).2.1, (H01_zero U).2.2.1⟩, rfl⟩
    fun _ ⟨_, _, _, hE⟩ => hE ▸
      setAverage_le_of_forall_le hU (by positivity) fun x => L.neg_toFun_add_dot_le q _ x

/-- **Near-minimizers of `μ`**: for `ε > 0` there is `u ∈ H¹₀(U)` with weak gradient `g` and
`⨍_U L(p + g, ·) < μ(U, p) + ε`. -/
theorem exists_H01_average_lt_mu (L : Lagrangian d Λ K) (U : Set (Vec d)) (p : Vec d) {ε : ℝ}
    (hε : 0 < ε) : ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g ∧
      ⨍ x in U, L.toFun (p + g x) x < L.mu U p + ε := by
  obtain ⟨E, ⟨u, g, hH, rfl⟩, hE⟩ := exists_lt_of_csInf_lt
    (s := {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g ∧
      E = ⨍ x in U, L.toFun (p + g x) x ∂volume}) ⟨_, _, _, H01_zero U, rfl⟩
    (lt_add_of_pos_right (L.mu U p) hε)
  exact ⟨u, g, hH, hE⟩

/-! ## Lemma 11.2: subadditivity (11.21) -/

/-- **Subadditivity of `μ`, (11.21)** (Lemma 11.2): for pairwise disjoint open sets `Qₖ ⊆ U`
with `|U \ ⋃ Qₖ| = 0`, `μ(U, p) ≤ Σₖ |Qₖ|/|U| μ(Qₖ, p)`. -/
theorem mu_le_sum_of_partition (L : Lagrangian d Λ K) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {ι : Type} [Fintype ι] (Q : ι → Set (Vec d))
    (hQo : ∀ k, IsOpen (Q k)) (hQd : Pairwise (Function.onFun Disjoint Q)) (hQU : ∀ k, Q k ⊆ U)
    (hnull : volume (U \ ⋃ k, Q k) = 0) (p : Vec d) :
    L.mu U p ≤ ∑ k, (volume.real (Q k) / volume.real U) * L.mu (Q k) p := by
  classical
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have _ := hUo.measure_pos volume hne
  set c : ℝ := ∑ k, volume.real (Q k) / volume.real U with hc
  have hw : ∀ k, 0 ≤ volume.real (Q k) / volume.real U := fun k =>
    div_nonneg measureReal_nonneg measureReal_nonneg
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun k _ => hw k
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hδ' : 0 < δ / (c + 1) := by positivity
  choose u g hH hlt using fun k => L.exists_H01_average_lt_mu (Q k) p hδ'
  have hHU := H01.sum_indicator_of_subset hQo hQU hU hH
  have hGk : ∀ k, ∀ x ∈ Q k, (∑ j, (Q j).indicator (g j) x) = g k x := by
    intro k x hx
    rw [Finset.sum_eq_single k]
    · rw [Set.indicator_of_mem hx]
    · intro j _ hjk
      rw [Set.indicator_of_notMem]
      exact fun hxj => Set.disjoint_left.mp (hQd hjk) hxj hx
    · intro h
      exact absurd (Finset.mem_univ k) h
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hint : IntegrableOn (fun x => L.toFun (p + ∑ k, (Q k).indicator (g k) x) x) U :=
    L.integrable_toFun_comp hU ((memLp_const p).add hHU.2.1)
  have hle := L.mu_le_of_H01 hU hHU p
  rw [setAverage_eq_sum_of_partition hQo hQd hU hQU hnull hint] at hle
  calc L.mu U p
      ≤ ∑ k, (volume.real (Q k) / volume.real U) * (L.mu (Q k) p + δ / (c + 1)) := by
        refine hle.trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw k))
        have : ⨍ x in Q k, L.toFun (p + ∑ j, (Q j).indicator (g j) x) x =
            ⨍ x in Q k, L.toFun (p + g k x) x := by
          simp only [setAverage_eq, smul_eq_mul]
          congr 1
          exact setIntegral_congr_fun (hQo k).measurableSet fun x hx => by rw [hGk k x hx]
        rw [this]
        exact (hlt k).le
    _ = ∑ k, (volume.real (Q k) / volume.real U) * L.mu (Q k) p + c * (δ / (c + 1)) := by
        rw [hc, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k, (volume.real (Q k) / volume.real U) * L.mu (Q k) p + δ := by
        have : c * (δ / (c + 1)) ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        linarith

/-- **Subadditivity of `μ*`, (11.21)** (Lemma 11.2): for pairwise disjoint open sets `Qₖ ⊆ U`
with `|U \ ⋃ Qₖ| = 0`, `μ*(U, q) ≤ Σₖ |Qₖ|/|U| μ*(Qₖ, q)`. -/
theorem muStar_le_sum_of_partition (L : Lagrangian d Λ K) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {ι : Type} [Fintype ι] (Q : ι → Set (Vec d))
    (hQo : ∀ k, IsOpen (Q k)) (hQd : Pairwise (Function.onFun Disjoint Q)) (hQU : ∀ k, Q k ⊆ U)
    (hnull : volume (U \ ⋃ k, Q k) = 0) (q : Vec d) :
    L.muStar U q ≤ ∑ k, (volume.real (Q k) / volume.real U) * L.muStar (Q k) q := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have _ := hUo.measure_pos volume hne
  have hQ : ∀ k, volume (Q k) ≠ ⊤ := fun k => ne_top_of_le_ne_top hU (measure_mono (hQU k))
  refine csSup_le ⟨_, fun _ => 0, fun _ => 0,
    ⟨(H01_zero U).1, (H01_zero U).2.1, (H01_zero U).2.2.1⟩, rfl⟩ ?_
  rintro E ⟨u, g, hH, rfl⟩
  have hint : IntegrableOn (fun x => -L.toFun (g x) x + dot q (g x)) U :=
    (L.integrable_toFun_comp hU hH.2.1).neg.add (integrable_dot_comp hU q hH.2.1)
  rw [setAverage_eq_sum_of_partition hQo hQd hU hQU hnull hint]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (L.le_muStar_of_H1 (hQ k) (hH.mono (hQU k)) q)
    (div_nonneg measureReal_nonneg measureReal_nonneg)

end Lagrangian

end QSH
