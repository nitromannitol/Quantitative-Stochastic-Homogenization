import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Flux

/-!
# Lemma 9.19, Step 1: the integrability hypotheses of (9.87) from weighted bounds

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23766-23771: (9.87) "for each
t′ ∈ (t, t + s − 1)". The deterministic form `abs_integral_le_9_87` (Lemma919Flux) carries the
integrability of each term of the computation as a hypothesis. The book does not discuss them.

Filled gap (c95i, part of the computation the book omits): all of them follow from four kinds of
bounds, stated here with a weight `ω` (`0 ≤ ω ≤ 1`, integrable; it will be a Gaussian centred at
`y`):
* the derivatives of `Q` of order one and two are at most `M ω`, and `∇·(ā∇Q)` is bounded;
* the potentials `φ_k`, the gradients `∇φ_k` and the entries of the flux correctors `S_k` are
  square integrable against `ω` (`WeightedL2`);
* the slice `u = P(t + s − t′, x, ·)` is bounded and integrable, and its gradient `g = ∇_zP` is in
  `L²(ℝ^d)`;
* the products of the time derivatives with `u` are integrable (kept as hypotheses).
Then every field that is paired with `g` or `u` in the computation is in `L²(ℝ^d)`
(`memLp_two_of_le`), and the pairings are integrable by the Cauchy–Schwarz inequality.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-! ## Weights and functions square integrable against a weight -/

/-- **A weight**: `0 ≤ ω ≤ 1` and `ω` integrable. -/
structure IsWeight (ω : Vec d → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ ω z
  le_one : ∀ z, ω z ≤ 1
  integrable : Integrable ω

/-- **`h` is square integrable against the weight `ω`**: `∫ ω h² < ∞`. -/
def WeightedL2 (ω h : Vec d → ℝ) : Prop :=
  AEStronglyMeasurable h volume ∧ Integrable (fun z => ω z * h z ^ 2)

namespace WeightedL2

variable {ω h h₁ h₂ : Vec d → ℝ}

theorem congr (H : WeightedL2 ω h) {h' : Vec d → ℝ} (e : ∀ z, h z = h' z) : WeightedL2 ω h' := by
  have : h = h' := funext e
  exact this ▸ H

theorem const (W : IsWeight ω) (c : ℝ) : WeightedL2 ω (fun _ => c) :=
  ⟨aestronglyMeasurable_const, W.integrable.mul_const _⟩

theorem add (W : IsWeight ω) (H₁ : WeightedL2 ω h₁) (H₂ : WeightedL2 ω h₂) :
    WeightedL2 ω (fun z => h₁ z + h₂ z) := by
  refine ⟨H₁.1.add H₂.1, ((H₁.2.add H₂.2).const_mul 2).mono'
    (W.integrable.aestronglyMeasurable.mul ((H₁.1.add H₂.1).pow 2))
    (Eventually.of_forall fun z => ?_)⟩
  have h0 := W.nonneg z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
  show ω z * (h₁ z + h₂ z) ^ 2 ≤ 2 * (ω z * h₁ z ^ 2 + ω z * h₂ z ^ 2)
  have e : 2 * (ω z * h₁ z ^ 2 + ω z * h₂ z ^ 2) - ω z * (h₁ z + h₂ z) ^ 2 =
      ω z * (h₁ z - h₂ z) ^ 2 := by ring
  linarith [mul_nonneg h0 (sq_nonneg (h₁ z - h₂ z))]

theorem mul_bdd (H : WeightedL2 ω h) (W : IsWeight ω) {b : Vec d → ℝ}
    (hb : AEStronglyMeasurable b volume) {B : ℝ} (hbB : ∀ z, |b z| ≤ B) :
    WeightedL2 ω (fun z => b z * h z) := by
  refine ⟨hb.mul H.1, (H.2.const_mul (B ^ 2)).mono'
    (W.integrable.aestronglyMeasurable.mul ((hb.mul H.1).pow 2))
    (Eventually.of_forall fun z => ?_)⟩
  have h0 := W.nonneg z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
  have hb2 : b z ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbB z) 2
  calc ω z * (b z * h z) ^ 2 = b z ^ 2 * (ω z * h z ^ 2) := by ring
    _ ≤ B ^ 2 * (ω z * h z ^ 2) :=
        mul_le_mul_of_nonneg_right hb2 (mul_nonneg h0 (sq_nonneg _))

theorem const_mul (H : WeightedL2 ω h) (W : IsWeight ω) (c : ℝ) :
    WeightedL2 ω (fun z => c * h z) :=
  H.mul_bdd W aestronglyMeasurable_const (B := |c|) fun _ => le_rfl

theorem sub (W : IsWeight ω) (H₁ : WeightedL2 ω h₁) (H₂ : WeightedL2 ω h₂) :
    WeightedL2 ω (fun z => h₁ z - h₂ z) :=
  (add W H₁ (H₂.const_mul W (-1))).congr fun z => by ring

theorem sum (W : IsWeight ω) {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ i ∈ s, WeightedL2 ω (f i)) : WeightedL2 ω (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const W 0).congr fun z => by simp
  | insert i s his ih =>
    refine (add W (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr fun z => ?_
    rw [Finset.sum_insert his]

end WeightedL2

/-- **A function dominated by `M ω |h|`, `h` square integrable against `ω`, is in `L²(ℝ^d)`**
(`ω² ≤ ω`). -/
theorem memLp_two_of_le {ω h f : Vec d → ℝ} (W : IsWeight ω) (H : WeightedL2 ω h)
    (hf : AEStronglyMeasurable f volume) (M : ℝ) (hle : ∀ z, |f z| ≤ M * ω z * |h z|) :
    MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq hf).2 ((H.2.const_mul (M ^ 2)).mono' (hf.pow 2)
    (Eventually.of_forall fun z => ?_))
  have h0 := W.nonneg z
  have h1 := W.le_one z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hM : 0 ≤ M * ω z * |h z| := (abs_nonneg _).trans (hle z)
  have e1 : f z ^ 2 ≤ (M * ω z * |h z|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle z) 2
  have e2 : (M * ω z * |h z|) ^ 2 = M ^ 2 * (ω z * h z ^ 2) * ω z := by
    rw [mul_pow, mul_pow, sq_abs]
    ring
  have e3 : M ^ 2 * (ω z * h z ^ 2) * ω z ≤ M ^ 2 * (ω z * h z ^ 2) :=
    mul_le_of_le_one_right (by positivity) h1
  linarith

/-- `L²` times `L²` is integrable. -/
theorem integrable_mul_of_memLp_two {f g : Vec d → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun z => f z * g z) :=
  hf.integrable_mul hg

/-- A bounded integrable function is in `L²`. -/
theorem memLp_two_of_bdd_integrable {u : Vec d → ℝ} (hu : Integrable u) {K : ℝ}
    (hK : ∀ z, |u z| ≤ K) : MemLp u 2 volume := by
  refine (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2
    ((hu.abs.const_mul K).mono' (hu.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun z => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hK z) (abs_nonneg _)

/-- `dot v g` is integrable when every component of `v` and of `g` is in `L²`. -/
theorem integrable_dot_of_memLp {v g : Vec d → Vec d} (hv : ∀ i, MemLp (fun z => v z i) 2 volume)
    (hg : ∀ i, MemLp (fun z => g z i) 2 volume) : Integrable (fun z => dot (v z) (g z)) :=
  integrable_finsetSum _ fun i _ => integrable_mul_of_memLp_two (hv i) (hg i)

/-! ## (9.87) at one time slice from the weighted bounds -/

/-- **(9.87) at one time slice, with the integrability discharged** (Filled gap, c95i):
`abs_integral_le_9_87` under the weighted bounds of the module docstring. The weight `ω` is
`0 ≤ ω ≤ 1` and integrable; `|∂_kQ|, |∂_j∂_kQ| ≤ Mω`, `|∇·(ā∇Q)| ≤ M`; `φ_k`, `∂_jφ_k` and the
entries of `S_k` are square integrable against `ω`; `u` is bounded and integrable and `g ∈ L²`. -/
theorem abs_integral_le_9_87_of_weight {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d)
    {Q : Vec d → ℝ} (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (φv : Fin d → Vec d → ℝ)
    (Dφ : Fin d → Vec d → Vec d) (c : Fin d → ℝ) (S : Fin d → Vec d → Mat d)
    (cS : Fin d → Mat d)
    (hrow : ∀ k i, HasWeakDivergence univ (fun x m => S k x i m)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) i - A.mulVec (unitVector k) i))
    (hsym : ∀ k i j, ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)), S k x i j + S k x j i = C)
    {ω : Vec d → ℝ} (hω : IsWeight ω)
    (hφ2 : ∀ k, WeightedL2 ω (φv k)) (hDφ2 : ∀ k j, WeightedL2 ω (fun z => Dφ k z j))
    (hS2 : ∀ k i j, WeightedL2 ω (fun z => S k z i j))
    {M : ℝ} (hQ1 : ∀ k z, |coordinateDerivative k Q z| ≤ M * ω z)
    (hQ2 : ∀ j k z, |coordinateDerivative j (coordinateDerivative k Q) z| ≤ M * ω z)
    (hQ3 : ∀ k z, |coordinateDerivative k (fun z' => A.mulVec (gradient Q z') k) z| ≤ M)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ u g)
    (hui : Integrable u) {K : ℝ} (huK : ∀ z, |u z| ≤ K)
    (hg2 : ∀ i, MemLp (fun z => g z i) 2 volume)
    (τK τP W : Vec d → ℝ) (hheat : ∀ z, divMulVecGrad A Q z = τP z - W z)
    (hτK : Integrable fun z => τK z * u z) (hτP : Integrable fun z => τP z * u z)
    (hW : Integrable fun z => W z * u z) :
    ENNReal.ofReal |∫ z, (τK z * u z + dot ((a z).mulVec (gradient Q z + ∑ k : Fin d,
        (coordinateDerivative k Q z • Dφ k z +
          (φv k z - c k) • gradient (coordinateDerivative k Q) z))) (g z))| ≤
      (∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |S k z i j - cS k i j| +
          ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |a z i j * (φv k z - c k)|) *
          hessianNorm Q z * euclideanNorm (g z))) +
        ENNReal.ofReal |∫ z, W z * u z| + ENNReal.ofReal |∫ z, (τK z - τP z) * u z| := by
  have hu2 : MemLp u 2 volume := memLp_two_of_bdd_integrable hui huK
  have hc1 : ∀ k, Continuous (coordinateDerivative k Q) := fun k =>
    (contDiff_top_coordinateDerivative hQ k).continuous
  have hc2 : ∀ j k, Continuous (coordinateDerivative j (coordinateDerivative k Q)) := fun j k =>
    (contDiff_top_coordinateDerivative (contDiff_top_coordinateDerivative hQ k) j).continuous
  have hΛ : ∀ i j z, |a z i j| ≤ Λ := fun i j z => abs_coefficient_entry_le a z i j
  have ham : ∀ i j, AEStronglyMeasurable (fun z => a z i j) volume := fun i j =>
    (a.locally_integrable i j).aestronglyMeasurable
  -- the components of `a(e_k + ∇φ_k) − ā e_k`
  have hF : ∀ k i, WeightedL2 ω
      (fun z => ((a z).mulVec (unitVector k + Dφ k z) - A.mulVec (unitVector k)) i) := by
    intro k i
    have h1 : WeightedL2 ω (fun z => ∑ j, a z i j * (unitVector k j + Dφ k z j)) :=
      WeightedL2.sum hω _ fun j _ =>
        ((WeightedL2.const hω _).add hω (hDφ2 k j)).mul_bdd hω (ham i j) (hΛ i j)
    refine (WeightedL2.sub hω h1 (WeightedL2.const hω (A.mulVec (unitVector k) i))).congr
      fun z => ?_
    simp [Matrix.mulVec, dotProduct]
  -- the entries of `skewCentered S_k c_k`
  have hsk : ∀ k i m, WeightedL2 ω (fun z => skewCentered (S k) (cS k) z i m) := by
    intro k i m
    refine ((WeightedL2.sub hω (WeightedL2.sub hω (hS2 k i m) (WeightedL2.const hω (cS k i m)))
      (WeightedL2.sub hω (hS2 k m i) (WeightedL2.const hω (cS k m i)))).const_mul hω
        (1 / 2)).congr fun z => ?_
    simp only [skewCentered, Matrix.of_apply]
    ring
  have hT2 : ∀ k i m, MemLp (fun z => skewCentered (S k) (cS k) z i m *
      gradient (coordinateDerivative k Q) z m) 2 volume := fun k i m =>
    memLp_two_of_le hω (hsk k i m) ((hsk k i m).1.mul (hc2 m k).aestronglyMeasurable) M
      fun z => by
        rw [abs_mul, mul_comm (M * ω z)]
        exact mul_le_mul_of_nonneg_left (hQ2 m k z) (abs_nonneg _)
  have hskv : ∀ k i, MemLp (fun z => (skewCentered (S k) (cS k) z).mulVec
      (gradient (coordinateDerivative k Q) z) i) 2 volume := fun k i =>
    memLp_finsetSum Finset.univ fun m _ => hT2 k i m
  -- the components of the flux field are in `L²`
  have hq2 : ∀ k i, MemLp (fun z => fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) z i) 2 volume := by
    intro k i
    have t1 : MemLp (fun z => coordinateDerivative k Q z *
        ((a z).mulVec (unitVector k + Dφ k z) - A.mulVec (unitVector k)) i) 2 volume :=
      memLp_two_of_le hω (hF k i) ((hc1 k).aestronglyMeasurable.mul (hF k i).1) M fun z => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hQ1 k z) (abs_nonneg _)
    exact t1.add (memLp_finsetSum Finset.univ fun m _ => hT2 k i m)
  -- the corrector term
  have hφa : ∀ k i, MemLp (fun z => ∑ j : Fin d, a z i j * (φv k z - c k) *
      gradient (coordinateDerivative k Q) z j) 2 volume := by
    intro k i
    refine memLp_finsetSum Finset.univ fun j _ => ?_
    have H : WeightedL2 ω (fun z => a z i j * (φv k z - c k)) :=
      (WeightedL2.sub hω (hφ2 k) (WeightedL2.const hω (c k))).mul_bdd hω (ham i j) (hΛ i j)
    refine memLp_two_of_le hω H (H.1.mul (hc2 j k).aestronglyMeasurable) M fun z => ?_
    rw [abs_mul, mul_comm (M * ω z)]
    exact mul_le_mul_of_nonneg_left (hQ2 j k z) (abs_nonneg _)
  -- the term `ā∇Q`
  have hAQ : ∀ k, MemLp (fun z => A.mulVec (gradient Q z) k) 2 volume := by
    intro k
    show MemLp (fun z => ∑ j : Fin d, A k j * gradient Q z j) 2 volume
    refine memLp_finsetSum Finset.univ fun j _ => ?_
    refine memLp_two_of_le hω (WeightedL2.const hω 1)
      (aestronglyMeasurable_const.mul (hc1 j).aestronglyMeasurable) (|A k j| * M) fun z => ?_
    rw [abs_mul, abs_one, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ1 j z) (abs_nonneg _)
  have hqL : ∀ k, ∀ R : ℝ, 0 < R → ∀ i, MemLp (fun x => fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) x i) 2 (volume.restrict (ball 0 R)) :=
    fun k R _ i => (hq2 k i).restrict _
  have hq : ∀ k, Integrable fun x => dot (fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) x) (g x) := fun k => integrable_dot_of_memLp (hq2 k) hg2
  have huq : ∀ k i, Integrable fun x => u x * fluxField (S k) (cS k)
      (fun x => (a x).mulVec (unitVector k + Dφ k x) - A.mulVec (unitVector k))
      (coordinateDerivative k Q) x i := fun k i => integrable_mul_of_memLp_two hu2 (hq2 k i)
  have hS : ∀ k, Integrable fun x =>
      dot ((skewCentered (S k) (cS k) x).mulVec (gradient (coordinateDerivative k Q) x)) (g x) :=
    fun k => integrable_dot_of_memLp (hskv k) hg2
  have hφ : ∀ k, Integrable fun x =>
      (φv k x - c k) * dot ((a x).mulVec (gradient (coordinateDerivative k Q) x)) (g x) := by
    intro k
    refine (integrable_finsetSum Finset.univ fun i _ =>
      integrable_mul_of_memLp_two (hφa k i) (hg2 i)).congr (Eventually.of_forall fun z => ?_)
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 : ∀ k, Integrable fun z => A.mulVec (gradient Q z) k * g z k := fun k =>
    integrable_mul_of_memLp_two (hAQ k) (hg2 k)
  have h2 : ∀ k, Integrable fun z =>
      u z * coordinateDerivative k (fun z' => A.mulVec (gradient Q z') k) z := fun k =>
    hui.mul_bdd (contDiff_top_coordinateDerivative (contDiff_mulVec_gradient A hQ k)
      k).continuous.aestronglyMeasurable (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hQ3 k z)
  have h3 : ∀ k, Integrable fun z => A.mulVec (gradient Q z) k * u z := fun k =>
    integrable_mul_of_memLp_two (hAQ k) hu2
  exact abs_integral_le_9_87 (fun z => a z) A hQ φv Dφ c S cS hrow hsym hw
    (fun R _ => hu2.restrict _) (fun R _ i => (hg2 i).restrict _) hqL hq huq hS hφ h1 h2 h3
    τK τP W hheat hτK hτP hW

end Lemma919

end QSH
