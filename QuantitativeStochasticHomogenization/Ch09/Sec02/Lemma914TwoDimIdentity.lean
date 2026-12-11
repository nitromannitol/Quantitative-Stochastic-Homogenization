import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914Bound
import QuantitativeStochasticHomogenization.Ch09.Sec02.Estimates966970Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of

/-!
# Lemma 9.14, `d = 2`: the identity in the proof of (9.69)

AKM.txt 23215–23237 ("To prove (9.69) in dimension d = 2, we apply Lemma 9.6 (which we note is
valid for every t ∈ [1, ∞) and K = C(σ, d, Λ), by (9.8) and Theorem 9.1) and Lemma A.4
repeatedly, together with the semigroup property, to obtain δ(d, Λ) > 0 such that, for every
x ∈ Rd, s ∈ [0, ∞) and t ∈ [1, ∞),

∫ u_e(t, y)P̄(s, x − y) dy
  = ∫∫ u_e(t/2, z)P(t/2, y, z) dz P̄(s, x − y) dy
  = ∫∫ u_e(t/2, z)P̄(t/2, y − z) dz P̄(s, x − y) dy + Oσ(Ct^{−δ(2−σ)−1})
  = ∫ u_e(t/2, z)P̄(s + t/2, x − z) dz + Oσ(Ct^{−δ(2−σ)−1})
  = ∫ u_e(t/2, z)P(s + t/2, x, z) dz + Oσ(Ct^{−δ(2−σ)−1}) + Oσ(C(s + t)^{−δ(2−σ)−1})
  = u_e(t + s, x) + Oσ(Ct^{−δ(2−σ)−1}).")

The bar of `P̄` and the primes are lost in AKM.txt; `t^{−1} = t^{−1/2−d/4}` at `d = 2`.

| book step | Lean | status |
|---|---|---|
| `u(t) = ∫ P(t/2, ·, z) u(t/2, z) dz` (semigroup property) | `semigroupSolution_semigroup` | proved from Proposition E.1 |
| `P(t/2, y, z) → P̄(t/2, y − z)`: Lemma 9.6 at `(t/2, t/2)`, then Lemma A.4 in `y` | `h96`, `osBound_integral_lemmaA4` | printed step; Lemma 9.6 open input |
| `∫ P̄(t/2, y − z) P̄(s, x − y) dy = P̄(s + t/2, x − z)` (Fubini) | `integral_homogenizedHeatKernel_mul`, `identity_9_69_chain` | proved (library) |
| `P̄(s + t/2, x − z) → P(s + t/2, x, z)`: Lemma 9.6 at `(t/2, s + t/2)` | `h96` | printed step; Lemma 9.6 open input |
| `∫ P(s + t/2, x, z) u(t/2, z) dz = u(t + s, x)` | `semigroupSolution_semigroup` | proved from Proposition E.1 |
| (9.26) with `K = C`: "by (9.8) and Theorem 9.1" | `exists_abs_semigroupSolution_le` ((9.8), `L∞` half), `h91` | proved from E.1; Theorem 9.1 open input |
| the sum of the errors, `t ≥ 2` | `AEOsBound.add_le_sum`, `estimate_identity_9_69_two_le` | proved |
| `t ∈ [1, 2)`: the error by (9.8) (filled gap) | `abs_err969_le`, `estimate_identity_9_69` | proved from E.1 |

Filled gaps: Lemma 9.6 at time `t/2` needs `t ≥ 2`; for `t ∈ [1, 2)` the error is bounded by (9.8)
(`abs_err969_le`), so the identity holds for `t ∈ [1, ∞)` as printed (`estimate_identity_9_69`;
`estimate_identity_9_69_two_le` is the printed computation for `t ≥ 2`). `s > 0` (`P̄(0, ·)` is not
a kernel; the print's `s ∈ [0, ∞)` is used only for `s ≥ 1`). The integrability and Fubini steps
behind the displayed equalities are not printed.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma914

open SemigroupRegularity

variable {d : ℕ} {Λ : ℝ}

/-! ## Kernel facts -/

theorem homogenizedHeatKernel_pos_of {Λ' : ℝ} {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ') {s : ℝ} (hs : 0 < s) (w : Vec d) :
    0 < homogenizedHeatKernel A s w := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hdet1 := one_le_det_of_frame hlam hdet
  unfold homogenizedHeatKernel
  have h1 : 0 < 4 * Real.pi * s := by positivity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos (by linarith) _))
    (Real.exp_pos _)

theorem integral_homogenizedHeatKernel_sub {Λ' : ℝ} {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ') {s : ℝ} (hs : 0 < s) (x : Vec d) :
    ∫ y, homogenizedHeatKernel A s (x - y) = 1 := by
  rw [integral_sub_left_eq_self (fun w => homogenizedHeatKernel A s w) volume x]
  exact integral_homogenizedHeatKernel hsymm hA hs

theorem integrable_homogenizedHeatKernel_sub {Λ' : ℝ} {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ') {s : ℝ} (hs : 0 < s) (x : Vec d) :
    Integrable (fun y => homogenizedHeatKernel A s (x - y)) :=
  (integrable_homogenizedHeatKernel hsymm hA hs).comp_sub_left x

/-! ## The chain of equalities (deterministic part) -/

/-- **The chain of (9.69), for one coefficient field.** With `v = u(t/2, ·)` bounded,
`u(t, y) = ∫ P(t/2, y, z) v(z) dz` (semigroup property) and `τ = t/2`:
`∫ u(t, y) P̄(s, x − y) dy = ∫ E(y) P̄(s, x − y) dy + (∫ P(s + τ, x, z) v(z) dz − E'(x))`,
where `E(y) = ∫ v(z)(P(τ, y, z) − P̄(τ, y − z)) dz` and
`E'(x) = ∫ v(z)(P(s + τ, x, z) − P̄(s + τ, x − z)) dz` are the two errors of Lemma 9.6. Filled
gap: the integrability and the Fubini step of the third equality are not printed. -/
theorem identity_9_69_chain {Λ' : ℝ} {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ') {a : CoefficientField d Λ}
    {Gt : ℝ → Vec d → Vec d → ℝ} {Dx Dy : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a Gt Dx Dy) {v uT : Vec d → ℝ} (hv : Measurable v) {M : ℝ}
    (hvM : ∀ z, |v z| ≤ M) (huT : Measurable uT) {M' : ℝ} (huTM : ∀ y, |uT y| ≤ M')
    {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hT : ∀ y, uT y = ∫ z, Gt τ y z * v z) (x : Vec d) :
    ∫ y, uT y * homogenizedHeatKernel A s (x - y) =
      (∫ y, (∫ z, v z * (Gt τ y z - homogenizedHeatKernel A τ (y - z))) *
          homogenizedHeatKernel A s (x - y)) +
        ((∫ z, Gt (s + τ) x z * v z) -
          ∫ z, v z * (Gt (s + τ) x z - homogenizedHeatKernel A (s + τ) (x - z))) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hdet0 : 0 ≤ A.det := by linarith [one_le_det_of_frame hlam hdet]
  have hkc : ∀ r, Continuous (homogenizedHeatKernel A r) := fun r =>
    (contDiff_homogenizedHeatKernel A r).continuous
  have hkI : ∀ r, 0 < r → ∀ y : Vec d, Integrable (fun z => homogenizedHeatKernel A r (y - z)) :=
    fun r hr y => integrable_homogenizedHeatKernel_sub hsymm hA hr y
  have hkn : ∀ r, 0 < r → ∀ w : Vec d, 0 ≤ homogenizedHeatKernel A r w := fun r hr w =>
    homogenizedHeatKernel_nonneg hdet0 hr w
  have hk1 : ∀ r, 0 < r → ∀ y : Vec d, ∫ z, homogenizedHeatKernel A r (y - z) = 1 :=
    fun r hr y => integral_homogenizedHeatKernel_sub hsymm hA hr y
  have hvb : ∀ᵐ z ∂(volume : Measure (Vec d)), ‖v z‖ ≤ M :=
    Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hvM z
  have hvk : ∀ r, 0 < r → ∀ y : Vec d,
      Integrable (fun z => v z * homogenizedHeatKernel A r (y - z)) := fun r hr y =>
    (hkI r hr y).bdd_mul hv.aestronglyMeasurable hvb
  have hvG : ∀ r, 0 < r → ∀ y : Vec d, Integrable (fun z => v z * Gt r y z) := fun r hr y =>
    (integrable_green_snd hG hr y).bdd_mul hv.aestronglyMeasurable hvb
  -- the convolution `c(y) = ∫ v(z) P̄(τ, y − z) dz`
  have hcm : Measurable (fun y => ∫ z, v z * homogenizedHeatKernel A τ (y - z)) := by
    have hF : Measurable (fun p : Vec d × Vec d => v p.2 * homogenizedHeatKernel A τ (p.1 - p.2)) :=
      (hv.comp measurable_snd).mul ((hkc τ).measurable.comp (measurable_fst.sub measurable_snd))
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable
  have hcM : ∀ y, |∫ z, v z * homogenizedHeatKernel A τ (y - z)| ≤ M := fun y => by
    calc |∫ z, v z * homogenizedHeatKernel A τ (y - z)|
        ≤ ∫ z, |v z * homogenizedHeatKernel A τ (y - z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, M * homogenizedHeatKernel A τ (y - z) :=
          integral_mono (hvk τ hτ y).abs ((hkI τ hτ y).const_mul M) fun z => by
            rw [abs_mul, abs_of_nonneg (hkn τ hτ _)]
            exact mul_le_mul_of_nonneg_right (hvM z) (hkn τ hτ _)
      _ = M := by rw [integral_const_mul, hk1 τ hτ y, mul_one]
  -- first and second equalities: `u(t, y) = E(y) + c(y)`
  have hE : ∀ y, (∫ z, v z * (Gt τ y z - homogenizedHeatKernel A τ (y - z))) =
      uT y - ∫ z, v z * homogenizedHeatKernel A τ (y - z) := fun y => by
    have e1 : (∫ z, v z * (Gt τ y z - homogenizedHeatKernel A τ (y - z))) =
        (∫ z, v z * Gt τ y z) - ∫ z, v z * homogenizedHeatKernel A τ (y - z) := by
      rw [← integral_sub (hvG τ hτ y) (hvk τ hτ y)]
      congr 1
      funext z
      ring
    have e2 : uT y = ∫ z, v z * Gt τ y z := by
      rw [hT y]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    rw [e1, e2]
  -- third equality: Fubini and the semigroup property of `P̄`
  have hB : ∫ y, (∫ z, v z * homogenizedHeatKernel A τ (y - z)) * homogenizedHeatKernel A s (x - y) =
      ∫ z, v z * homogenizedHeatKernel A (s + τ) (x - z) := by
    have hmeas : Measurable (fun p : Vec d × Vec d =>
        v p.2 * homogenizedHeatKernel A τ (p.1 - p.2) * homogenizedHeatKernel A s (x - p.1)) :=
      ((hv.comp measurable_snd).mul ((hkc τ).measurable.comp (measurable_fst.sub measurable_snd))).mul
        ((hkc s).measurable.comp (measurable_const.sub measurable_fst))
    have hprod : Integrable (Function.uncurry fun y z =>
        v z * homogenizedHeatKernel A τ (y - z) * homogenizedHeatKernel A s (x - y))
        ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) := by
      have hm' : AEStronglyMeasurable (Function.uncurry fun y z =>
          v z * homogenizedHeatKernel A τ (y - z) * homogenizedHeatKernel A s (x - y))
          ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) :=
        hmeas.aestronglyMeasurable
      rw [integrable_prod_iff hm']
      refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
      · simp only [Function.uncurry_apply_pair]
        exact (hvk τ hτ y).mul_const _
      refine Integrable.mono' ((hkI s hs x).const_mul M)
        (hm'.norm.integral_prod_right') (Eventually.of_forall fun y => ?_)
      simp only [Function.uncurry_apply_pair]
      have hn : 0 ≤ ∫ z, ‖v z * homogenizedHeatKernel A τ (y - z) *
          homogenizedHeatKernel A s (x - y)‖ := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_of_nonneg hn]
      calc ∫ z, ‖v z * homogenizedHeatKernel A τ (y - z) * homogenizedHeatKernel A s (x - y)‖
          ≤ ∫ z, M * homogenizedHeatKernel A τ (y - z) * homogenizedHeatKernel A s (x - y) := by
            refine integral_mono ((hvk τ hτ y).mul_const _).norm
              (((hkI τ hτ y).const_mul M).mul_const _) fun z => ?_
            show ‖v z * homogenizedHeatKernel A τ (y - z) * homogenizedHeatKernel A s (x - y)‖ ≤ _
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hkn τ hτ _),
              abs_of_nonneg (hkn s hs _)]
            have := hvM z
            have h1 := hkn τ hτ (y - z)
            have h2 := hkn s hs (x - y)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this h1) h2
        _ = M * homogenizedHeatKernel A s (x - y) := by
            rw [integral_mul_const, integral_const_mul, hk1 τ hτ y, mul_one]
    calc ∫ y, (∫ z, v z * homogenizedHeatKernel A τ (y - z)) * homogenizedHeatKernel A s (x - y)
        = ∫ y, ∫ z, v z * homogenizedHeatKernel A τ (y - z) * homogenizedHeatKernel A s (x - y) := by
          congr 1
          funext y
          exact (integral_mul_const _ _).symm
      _ = ∫ z, ∫ y, v z * homogenizedHeatKernel A τ (y - z) * homogenizedHeatKernel A s (x - y) :=
          integral_integral_swap hprod
      _ = ∫ z, v z * homogenizedHeatKernel A (s + τ) (x - z) := by
          congr 1
          funext z
          rw [← integral_homogenizedHeatKernel_mul hsymm hA hs hτ x z, ← integral_const_mul]
          congr 1
          funext y
          ring
  -- fourth and fifth equalities at the point `x`
  have hst : 0 < s + τ := by linarith
  have hx : (∫ z, Gt (s + τ) x z * v z) -
      ∫ z, v z * (Gt (s + τ) x z - homogenizedHeatKernel A (s + τ) (x - z)) =
      ∫ z, v z * homogenizedHeatKernel A (s + τ) (x - z) := by
    have e1 : (∫ z, v z * (Gt (s + τ) x z - homogenizedHeatKernel A (s + τ) (x - z))) =
        (∫ z, v z * Gt (s + τ) x z) - ∫ z, v z * homogenizedHeatKernel A (s + τ) (x - z) := by
      rw [← integral_sub (hvG _ hst x) (hvk _ hst x)]
      congr 1
      funext z
      ring
    have e2 : (∫ z, Gt (s + τ) x z * v z) = ∫ z, v z * Gt (s + τ) x z :=
      integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    rw [e1, e2]
    ring
  -- integrability and assembly
  have hcI : Integrable (fun y => (∫ z, v z * homogenizedHeatKernel A τ (y - z)) *
      homogenizedHeatKernel A s (x - y)) :=
    (hkI s hs x).bdd_mul hcm.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hcM y)
  have huI : Integrable (fun y => uT y * homogenizedHeatKernel A s (x - y)) :=
    (hkI s hs x).bdd_mul huT.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact huTM y)
  have hEI : Integrable (fun y => (∫ z, v z * (Gt τ y z - homogenizedHeatKernel A τ (y - z))) *
      homogenizedHeatKernel A s (x - y)) := by
    have e : (fun y => (∫ z, v z * (Gt τ y z - homogenizedHeatKernel A τ (y - z))) *
        homogenizedHeatKernel A s (x - y)) = fun y => uT y * homogenizedHeatKernel A s (x - y) -
          (∫ z, v z * homogenizedHeatKernel A τ (y - z)) * homogenizedHeatKernel A s (x - y) := by
      funext y
      rw [hE y]
      ring
    rw [e]
    exact huI.sub hcI
  rw [hx, ← hB]
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_add hEI hcI)
  show uT y * _ = _ * _ + _ * _
  rw [hE y]
  ring

/-! ## The bound (the errors of Lemma 9.6, Lemma A.4) -/

/-- **The identity of (9.69) with its error, `t ≥ 2`**, AKM.txt 23215–23237: for `t ≥ 2`, `s > 0`
and `x`, `∫ u(t, y) P̄(s, x − y) dy − u(t + s, x) = O_σ(C t^{−δ(2−σ)−1/2−d/4})` (at `d = 2`,
`t^{−δ(2−σ)−1}`), for every datum `g` of Section 9.1: the printed computation (Lemma 9.6 at time
`t/2 ≥ 1`). Printed step proved; inputs open (Proposition E.1, Theorem 9.1, Lemma 9.6). -/
theorem estimate_identity_9_69_two_le (hE1 : propositionE1_statement d Λ)
    (h91 : theorem_9_1_statement) (h96 : lemma_9_6_statement) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ, 0 < C ∧
      ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
        (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
        IsSemigroupDecayData P g G DxG DyG →
        ∀ t : ℝ, 2 ≤ t → ∀ s : ℝ, 0 < s → ∀ x : Vec d,
          AEOsBound P (fun a => |(∫ y, semigroupSolution g DyG a t y *
              homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) -
              semigroupSolution g DyG a (t + s) x|) σ
            (C * t ^ (-(δ * (2 - σ)) - 1 / 2 - (d : ℝ) / 4)) := by
  obtain ⟨δ, hδ, h96'⟩ := h96 d hd Λ hΛ
  refine ⟨δ, hδ, fun σ hσ => ?_⟩
  obtain ⟨C96, hC96⟩ := h96' σ hσ
  obtain ⟨C91, hC91⟩ := h91 d hd Λ hΛ σ hσ
  obtain ⟨Cu, hCu, hUb⟩ := exists_abs_semigroupSolution_le hE1 hΛ
  have hσ0 : 0 < σ := hσ.1
  set K : ℝ := max (max Cu C91) 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  set ε : ℝ := δ * (2 - σ) with hεdef
  have hε : 0 ≤ ε := mul_nonneg hδ.le (by linarith [hσ.2])
  set γ : ℝ := -(1 / 2 : ℝ) - (d : ℝ) / 4 with hγdef
  set L : ℝ := lemmaA4Const σ with hLdef
  have hL1 : 1 ≤ L := one_le_lemmaA4Const hσ0
  set C : ℝ := 2 * (2 : ℝ) ^ σ⁻¹ * (L + 1) * (|C96| + 1) * K * (2 : ℝ) ^ (ε - γ) with hCdef
  have h2σ : 0 < 2 * (2 : ℝ) ^ σ⁻¹ := by positivity
  have hCpos : 0 < C := by
    have : 0 < K := by linarith
    positivity
  refine ⟨C, hCpos, fun P g G DxG DyG hD t ht s hs x => ?_⟩
  have : IsProbabilityMeasure P := hD.law.1
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hD.law hΛ
  set τ : ℝ := t / 2 with hτdef
  have hτ1 : 1 ≤ τ := by rw [hτdef]; linarith
  have hτ0 : 0 < τ := by linarith
  have ht0 : 0 < t := by linarith
  have hJ := measurable_semigroupSolution_joint hD
  have hum : ∀ r : ℝ, Measurable (fun p : CoefficientField d Λ × Vec d =>
      semigroupSolution g DyG p.1 r p.2) := fun r =>
    hJ.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have humz : ∀ a r, Measurable (fun z => semigroupSolution g DyG a r z) := fun a r =>
    (hum r).comp (measurable_const.prodMk measurable_id)
  have hGm := hD.measurable_green
  have hkc : ∀ r, Continuous (homogenizedHeatKernel (homogenizedMatrix P) r) := fun r =>
    (contDiff_homogenizedHeatKernel _ r).continuous
  -- (9.26) at `τ = t/2` with `K`: "by (9.8) and Theorem 9.1"
  have h926 : ∀ y : Vec d, (∀ᵐ a ∂P, |semigroupSolution g DyG a τ y| ≤ K * τ ^ (-(1 / 2 : ℝ))) ∧
      AEOsBound P (fun a => |semigroupSolution g DyG a τ y|) σ
        (K * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := fun y => by
    refine ⟨Eventually.of_forall fun a => ?_, ?_⟩
    · have h := hUb P g G DxG DyG hD a τ hτ0 y
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hτ0.le] at h
      exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
        (Real.rpow_nonneg hτ0.le _))
    · exact (hC91 P g G DxG DyG hD τ hτ1 y).mono_scale (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hτ0.le _))
  have h96a := hC96 P g G DxG DyG hD K τ hK1 hτ1 h926
  -- the error bound `B = C₉.₆ τ^{-ε} K τ^{γ}`
  set B : ℝ := C96 * τ ^ (-ε) * K * τ ^ γ with hBdef
  -- the error `E(y)` of Lemma 9.6 at `(τ, τ)`, as a function of `(y, a)`
  set E : Vec d → CoefficientField d Λ → ℝ := fun y a =>
    ∫ z, semigroupSolution g DyG a τ z *
      (G a τ y z - homogenizedHeatKernel (homogenizedMatrix P) τ (y - z)) with hEdef
  have hEm : Measurable (Function.uncurry E) := by
    have hF : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
        semigroupSolution g DyG q.1.2 τ q.2 *
          (G q.1.2 τ q.1.1 q.2 - homogenizedHeatKernel (homogenizedMatrix P) τ (q.1.1 - q.2))) :=
      ((hum τ).comp (measurable_fst.snd.prodMk measurable_snd)).mul
        ((hGm.comp (measurable_fst.snd.prodMk (measurable_const.prodMk
          (measurable_fst.fst.prodMk measurable_snd)))).sub
          ((hkc τ).measurable.comp (measurable_fst.fst.sub measurable_snd)))
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable
  have hE96 : ∀ y, AEOsBound P (fun a => |E y a|) σ B := fun y =>
    (h96a τ le_rfl y)
  have hBpos : 0 < B := (hE96 0).2.2.1
  -- Lemma A.4 in `y` against `P̄(s, x − y) dy`
  set X : Vec d → CoefficientField d Λ → ℝ := fun y a =>
    homogenizedHeatKernel (homogenizedMatrix P) s (x - y) * |E y a| with hXdef
  set θ : Vec d → ℝ := fun y => homogenizedHeatKernel (homogenizedMatrix P) s (x - y) * B
    with hθdef
  have hkpos : ∀ y : Vec d, 0 < homogenizedHeatKernel (homogenizedMatrix P) s (x - y) := fun y =>
    homogenizedHeatKernel_pos_of hsymm hA hs _
  have hXm : Measurable (Function.uncurry X) :=
    ((hkc s).measurable.comp (measurable_const.sub measurable_fst)).mul
      (continuous_abs.measurable.comp hEm)
  have hX0 : ∀ y a, 0 ≤ X y a := fun y a => mul_nonneg (hkpos y).le (abs_nonneg _)
  have hθm : Measurable θ :=
    ((hkc s).measurable.comp (measurable_const.sub measurable_id)).mul_const B
  have hθi : Integrable θ := (integrable_homogenizedHeatKernel_sub hsymm hA hs x).mul_const B
  have hθint : ∫ y, θ y = B := by
    simp only [hθdef]
    rw [integral_mul_const, integral_homogenizedHeatKernel_sub hsymm hA hs x, one_mul]
  have hXos : ∀ y, OsBound P (X y) σ (θ y) := fun y => by
    have hm : Measurable (fun a => |E y a|) :=
      continuous_abs.measurable.comp (hEm.comp (measurable_const.prodMk measurable_id))
    exact ((hE96 y).osBound_of_measurable hm).const_mul (hkpos y)
  have hA4 := (osBound_integral_lemmaA4 (P := P) (μ := volume) hXm hX0 hθm hθi
    (by rw [hθint]; exact hBpos) hXos).2
  rw [hθint] at hA4
  -- the error `E'(x)` of Lemma 9.6 at `(τ, s + τ)`
  have hE' := (h96a (s + τ) (by linarith) x).mono_scale (show C96 * (s + τ) ^ (-ε) * K *
      τ ^ γ ≤ B by
    rw [hBdef]
    have hC96 : 0 ≤ C96 := by
      by_contra hneg
      have h1 : 0 < C96 * τ ^ (-ε) * K * τ ^ γ := hBpos
      have h2 : C96 * τ ^ (-ε) * K * τ ^ γ ≤ 0 := by
        have : 0 < τ ^ (-ε) * K * τ ^ γ := by
          have := Real.rpow_pos_of_pos hτ0 (-ε)
          have := Real.rpow_pos_of_pos hτ0 γ
          have : 0 < K := by linarith
          positivity
        nlinarith
      linarith
    have hmono : (s + τ) ^ (-ε) ≤ τ ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos hτ0 (by linarith) (by linarith)
    have : 0 ≤ K * τ ^ γ := mul_nonneg (by linarith) (Real.rpow_nonneg hτ0.le _)
    calc C96 * (s + τ) ^ (-ε) * K * τ ^ γ = C96 * (s + τ) ^ (-ε) * (K * τ ^ γ) := by ring
      _ ≤ C96 * τ ^ (-ε) * (K * τ ^ γ) := by gcongr
      _ = C96 * τ ^ (-ε) * K * τ ^ γ := by ring)
  have hsum := (hA4.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)).add_le_sum hE'
  -- the identity, for every coefficient field
  have hmeasX : Measurable (fun a => |(∫ y, semigroupSolution g DyG a t y *
      homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) - semigroupSolution g DyG a (t + s) x|) := by
    have hF : Measurable (fun p : CoefficientField d Λ × Vec d => semigroupSolution g DyG p.1 t p.2 *
        homogenizedHeatKernel (homogenizedMatrix P) s (x - p.2)) :=
      (hum t).mul ((hkc s).measurable.comp (measurable_const.sub measurable_snd))
    exact continuous_abs.measurable.comp
      ((hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable.sub
        ((hum (t + s)).comp (measurable_id.prodMk measurable_const)))
  refine (hsum.of_le_ae hmeasX.aemeasurable (Eventually.of_forall fun a => ?_)).mono_scale ?_
  · -- `|∫ u(t) P̄(s) − u(t + s)| ≤ ∫ P̄(s)|E| + |E'|`
    have hv : ∀ z, |semigroupSolution g DyG a τ z| ≤ Cu / Real.sqrt τ := fun z =>
      hUb P g G DxG DyG hD a τ hτ0 z
    have huT : ∀ y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t := fun y =>
      hUb P g G DxG DyG hD a t ht0 y
    have hT : ∀ y, semigroupSolution g DyG a t y =
        ∫ z, G a τ y z * semigroupSolution g DyG a τ z := fun y => by
      have h := semigroupSolution_semigroup hE1 hD a hτ0 (t := t) (by rw [hτdef]; linarith) y
      rwa [show t - τ = τ by rw [hτdef]; ring] at h
    have hTs : semigroupSolution g DyG a (t + s) x =
        ∫ z, G a (s + τ) x z * semigroupSolution g DyG a τ z := by
      have h := semigroupSolution_semigroup hE1 hD a hτ0 (by rw [hτdef]; linarith) x
        (t := t + s)
      rwa [show t + s - τ = s + τ by rw [hτdef]; ring] at h
    have hid := identity_9_69_chain hsymm hA (hD.green a) (humz a τ) hv (humz a t) huT hτ0 hs hT x
    rw [hid, ← hTs]
    have h1 : |∫ y, (∫ z, semigroupSolution g DyG a τ z *
        (G a τ y z - homogenizedHeatKernel (homogenizedMatrix P) τ (y - z))) *
          homogenizedHeatKernel (homogenizedMatrix P) s (x - y)| ≤ ∫ y, X y a := by
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      congr 1
      funext y
      rw [abs_mul, abs_of_pos (hkpos y), mul_comm]
    have key : ∀ p q r : ℝ, |p + (r - q) - r| ≤ |p| + |q| := fun p q r => by
      rw [show p + (r - q) - r = p - q by ring]
      exact abs_sub _ _
    calc _ ≤ _ := key _ _ _
      _ ≤ _ := add_le_add h1 le_rfl
  · -- the constant
    have hB' : B ≤ (|C96| + 1) * K * (2 : ℝ) ^ (ε - γ) * t ^ (-ε + γ) := by
      rw [hBdef]
      have e : τ ^ (-ε) * τ ^ γ = (2 : ℝ) ^ (ε - γ) * t ^ (-ε + γ) := by
        rw [← Real.rpow_add hτ0, hτdef, Real.div_rpow ht0.le (by norm_num : (0 : ℝ) ≤ 2),
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        ring_nf
      have hK0 : 0 ≤ K := by linarith
      calc C96 * τ ^ (-ε) * K * τ ^ γ = C96 * K * (τ ^ (-ε) * τ ^ γ) := by ring
        _ = C96 * K * ((2 : ℝ) ^ (ε - γ) * t ^ (-ε + γ)) := by rw [e]
        _ ≤ (|C96| + 1) * K * ((2 : ℝ) ^ (ε - γ) * t ^ (-ε + γ)) := by
            have hpos : 0 ≤ K * ((2 : ℝ) ^ (ε - γ) * t ^ (-ε + γ)) :=
              mul_nonneg hK0 (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (Real.rpow_nonneg ht0.le _))
            rw [mul_assoc C96, mul_assoc (|C96| + 1)]
            exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C96]) hpos
        _ = (|C96| + 1) * K * (2 : ℝ) ^ (ε - γ) * t ^ (-ε + γ) := by ring
    have hexp : -ε + γ = -(δ * (2 - σ)) - 1 / 2 - (d : ℝ) / 4 := by rw [hεdef, hγdef]; ring
    rw [hexp] at hB'
    have hL0 : 0 ≤ L := by linarith
    calc 2 * (2 : ℝ) ^ σ⁻¹ * (L * B + B) = 2 * (2 : ℝ) ^ σ⁻¹ * (L + 1) * B := by ring
      _ ≤ 2 * (2 : ℝ) ^ σ⁻¹ * (L + 1) * ((|C96| + 1) * K * (2 : ℝ) ^ (ε - γ) *
            t ^ (-(δ * (2 - σ)) - 1 / 2 - (d : ℝ) / 4)) := by gcongr
      _ = C * t ^ (-(δ * (2 - σ)) - 1 / 2 - (d : ℝ) / 4) := by rw [hCdef]; ring

/-! ## `t ∈ [1, 2)` by (9.8), and the identity for `t ≥ 1` -/

section Error

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- The error of the identity of (9.69): `∫ u(t, y) P̄(r, x − y) dy − u(t + r, x)`. -/
def err969 (g : CoefficientField d Λ → Vec d → Vec d)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (A : Mat d) (x : Vec d) (r : ℝ)
    (a : CoefficientField d Λ) (t : ℝ) : ℝ :=
  (∫ y, semigroupSolution g DyG a t y * homogenizedHeatKernel A r (x - y)) -
    semigroupSolution g DyG a (t + r) x

theorem measurable_err969 (hD : IsSemigroupDecayData P g G DxG DyG) (A : Mat d) (x : Vec d)
    (r : ℝ) : Measurable (fun p : CoefficientField d Λ × ℝ => err969 g DyG A x r p.1 p.2) := by
  have hJ := measurable_semigroupSolution_joint hD
  have hF : Measurable (fun q : (CoefficientField d Λ × ℝ) × Vec d =>
      semigroupSolution g DyG q.1.1 q.1.2 q.2 * homogenizedHeatKernel A r (x - q.2)) :=
    (hJ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
      ((contDiff_homogenizedHeatKernel A r).continuous.measurable.comp
        (measurable_const.sub measurable_snd))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable.sub
    (hJ.comp (measurable_fst.prodMk ((measurable_snd.add_const r).prodMk measurable_const)))

/-- `|∫ u(t, y) P̄(r, x − y) dy| ≤ C t^{−1/2}` by (9.8) (`P̄ ≥ 0`, mass one). -/
theorem abs_integral_semigroupSolution_mul_le (hD : IsSemigroupDecayData P g G DxG DyG)
    (hΛ : 1 ≤ Λ) {Cu : ℝ}
    (hUb : ∀ a t, 0 < t → ∀ y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t)
    (x : Vec d) {r : ℝ} (hr : 0 < r) (a : CoefficientField d Λ) {t : ℝ} (ht : 0 < t) :
    |∫ y, semigroupSolution g DyG a t y * homogenizedHeatKernel (homogenizedMatrix P) r (x - y)| ≤
      Cu / Real.sqrt t := by
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hD.law hΛ
  have hJ := measurable_semigroupSolution_joint hD
  have hum : Measurable (fun y => semigroupSolution g DyG a t y) :=
    hJ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hkI := integrable_homogenizedHeatKernel_sub hsymm hA hr x
  have hk0 : ∀ y, 0 ≤ homogenizedHeatKernel (homogenizedMatrix P) r (x - y) := fun y =>
    (homogenizedHeatKernel_pos_of hsymm hA hr _).le
  have hI : Integrable (fun y => semigroupSolution g DyG a t y *
      homogenizedHeatKernel (homogenizedMatrix P) r (x - y)) :=
    hkI.bdd_mul hum.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hUb a t ht y)
  calc _ ≤ ∫ y, |semigroupSolution g DyG a t y *
        homogenizedHeatKernel (homogenizedMatrix P) r (x - y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, Cu / Real.sqrt t * homogenizedHeatKernel (homogenizedMatrix P) r (x - y) :=
        integral_mono hI.abs (hkI.const_mul _) fun y => by
          rw [abs_mul, abs_of_nonneg (hk0 y)]
          exact mul_le_mul_of_nonneg_right (hUb a t ht y) (hk0 y)
    _ = Cu / Real.sqrt t := by
        rw [integral_const_mul, integral_homogenizedHeatKernel_sub hsymm hA hr x, mul_one]

/-- **The error of (9.69) for `t ≥ 1` by (9.8)**: `|∫ u(t, y) P̄(r, x − y) dy − u(t + r, x)| ≤ 2C`. -/
theorem abs_err969_le (hD : IsSemigroupDecayData P g G DxG DyG) (hΛ : 1 ≤ Λ) {Cu : ℝ}
    (hCu : 0 < Cu)
    (hUb : ∀ a t, 0 < t → ∀ y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t)
    (x : Vec d) {r : ℝ} (hr : 0 < r) (a : CoefficientField d Λ) {t : ℝ} (ht : 1 ≤ t) :
    |err969 g DyG (homogenizedMatrix P) x r a t| ≤ 2 * Cu := by
  have hsq : ∀ t : ℝ, 1 ≤ t → Cu / Real.sqrt t ≤ Cu := fun t ht =>
    div_le_self hCu.le (by rw [Real.one_le_sqrt]; exact ht)
  have h1 := (abs_integral_semigroupSolution_mul_le hD hΛ hUb x hr a (by linarith)).trans
    (hsq t ht)
  have h2 := (hUb a (t + r) (by linarith) x).trans (hsq (t + r) (by linarith))
  unfold err969
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 2 * Cu := by linarith

end Error

/-- **The identity of (9.69) with its error**, AKM.txt 23215–23237: for `t ≥ 1` (as printed),
`s > 0` and `x`, `∫ u(t, y) P̄(s, x − y) dy − u(t + s, x) = O_σ(C t^{−δ(2−σ)−1/2−d/4})`, for every
datum `g` of Section 9.1.

Filled gap: Lemma 9.6 at time `t/2` needs `t ≥ 2` (`estimate_identity_9_69_two_le`); for
`t ∈ [1, 2)` the error is bounded by (9.8) (`abs_err969_le`). Printed step proved; inputs open
(Proposition E.1, Theorem 9.1, Lemma 9.6). -/
theorem estimate_identity_9_69 (hE1 : propositionE1_statement d Λ)
    (h91 : theorem_9_1_statement) (h96 : lemma_9_6_statement) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ, 0 < C ∧
      ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
        (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
        IsSemigroupDecayData P g G DxG DyG →
        ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, 0 < s → ∀ x : Vec d,
          AEOsBound P (fun a => |(∫ y, semigroupSolution g DyG a t y *
              homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) -
              semigroupSolution g DyG a (t + s) x|) σ
            (C * t ^ (-(δ * (2 - σ)) - 1 / 2 - (d : ℝ) / 4)) := by
  obtain ⟨δ, hδ, h2⟩ := estimate_identity_9_69_two_le hE1 h91 h96 hd hΛ
  refine ⟨δ, hδ, fun σ hσ => ?_⟩
  obtain ⟨C, hC, hb⟩ := h2 σ hσ
  obtain ⟨Cu, hCu, hUb⟩ := exists_abs_semigroupSolution_le hE1 hΛ
  have hσ0 : 0 < σ := hσ.1
  set e : ℝ := -(δ * (2 - σ)) - 1 / 2 - (d : ℝ) / 4 with hedef
  have he : e ≤ 0 := by
    have : 0 ≤ δ * (2 - σ) := mul_nonneg hδ.le (by linarith [hσ.2])
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hedef]; linarith
  have hl : 0 < Real.log 2 ^ σ⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set C' : ℝ := C + 2 * Cu / Real.log 2 ^ σ⁻¹ * 2 ^ (-e) with hC'def
  have hsmall : 0 ≤ 2 * Cu / Real.log 2 ^ σ⁻¹ * 2 ^ (-e) := by positivity
  refine ⟨C', by rw [hC'def]; linarith, fun P g G DxG DyG hD t ht s hs x => ?_⟩
  have : IsProbabilityMeasure P := hD.law.1
  have ht0 : 0 < t := by linarith
  have htp : 0 ≤ t ^ e := Real.rpow_nonneg ht0.le _
  rcases le_or_gt 2 t with h2t | h2t
  · exact (hb P g G DxG DyG hD t h2t s hs x).mono_scale
      (mul_le_mul_of_nonneg_right (by rw [hC'def]; linarith) htp)
  · have hm : Measurable (fun a => |err969 g DyG (homogenizedMatrix P) x s a t|) :=
      continuous_abs.measurable.comp
        ((measurable_err969 hD _ x s).comp (measurable_id.prodMk measurable_const))
    have hc := (osBound_of_le_const (P := P) hm hσ0 (by linarith : (0 : ℝ) < 2 * Cu)
      (Eventually.of_forall fun a =>
        abs_err969_le hD hΛ hCu (fun a t ht y => hUb P g G DxG DyG hD a t ht y) x hs a ht))
    refine (hc.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)).mono_scale ?_
    have h2e : (2 : ℝ) ^ e ≤ t ^ e := Real.rpow_le_rpow_of_nonpos ht0 h2t.le he
    have h22 : (2 : ℝ) ^ (-e) * 2 ^ e = 1 := by
      rw [← Real.rpow_add two_pos]; simp
    calc 2 * Cu / Real.log 2 ^ σ⁻¹
        = 2 * Cu / Real.log 2 ^ σ⁻¹ * 2 ^ (-e) * 2 ^ e := by rw [mul_assoc, h22, mul_one]
      _ ≤ 2 * Cu / Real.log 2 ^ σ⁻¹ * 2 ^ (-e) * t ^ e :=
          mul_le_mul_of_nonneg_left h2e hsmall
      _ ≤ C' * t ^ e := mul_le_mul_of_nonneg_right (by rw [hC'def]; linarith) htp

end Lemma914

end QSH
