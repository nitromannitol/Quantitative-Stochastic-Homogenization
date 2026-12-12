import QuantitativeStochasticHomogenization.AppD.PropositionD1Distribution
import QuantitativeStochasticHomogenization.AppD.PropositionD2Integer
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2

/-!
# Appendix D: Proposition D.1 for `α ∈ ℕ`, the first inequality of (D.1)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proposition D.1, (D.1) (AKM.txt 29086-29100): for `p ∈ (1, ∞)` and `α ∈ ℕ`, `α ≥ 1`,
there is `C(α, p, d)` such that for every `u ∈ W^{-α,p}(ℝ^d)`,
`‖u‖_{W^{-α,p}(ℝ^d)} ≤ C (∫_{ℝ^d} (∫_0^1 (t^{α/2} |(u ∗ Φ(t, ·))(x)|)² dt/t)^{p/2} dx)^{1/p}`
(`propositionD1_integer_lower`). The class of `u` is that of Remark B.6, as in
`propositionD1_distribution`: `u = ∑_{l ∈ S} ∂^l f_l`, `f_l ∈ L^p(ℝ^d)`, with the pairing
`distribPairing` and the heat flow `distribHeatFlow`; the norm (B.4) is taken against the norm (B.1)
of `W^{α,q}(ℝ^d)`, `∑_{0⩽|β|⩽α} ‖∂^β g‖_{L^q}` over multi-indices (`integerSobolevNormLp`).
The second inequality of (D.1) (`propositionD1_integer_upper_statement`) is proved:
`propositionD1_integer_upper` (AppD/PropositionD1IntegerUpper.lean), the printed Step 1 with filled
gaps F1-F3 (Remark B.6 at order α on ℝ^d: `remark_B_6_integer_euclidean`; FILL ROUTE check lc-chk2
d1u: SOUND).

**The proof** is the book's Step 2 (AKM.txt 29794-29915), with `q = p/(p-1)`,
`ρ(t) = ⟨u, Φ(t) ∗ g⟩` for a test `g`, and `k = ⌊α/2⌋ + 1`, so that `k - 1 ≤ α/2 < k`. AKM.txt 29806
prints "Let k ∈ N be such that k − 1 ⩽ 2α < k": the text file flattens the stacked fraction `α/2` to
`2α`, exactly as the third line of (D.22), AKM.txt 29830, prints "u ∗  2t , ·" for `u ∗ Φ(t/2, ·)`.
* (D.21)-(D.22): Taylor's formula of order `k` for `ρ` (`distribPairing_eq_taylor`), and, splitting
  at `t/2` as in the third line of (D.22),
  `ρ^{(j)}(t) = ∫ (u ∗ Φ(t/2, ·)) (Φ(t/2, ·) ∗ Δ^j g)` (`heatSmooth_distribHeatFlow`,
  `integral_mul_heatSmooth_comm`);
* (D.23): Cauchy–Schwarz in `t` with the weights `t^α` and `t^{2k-α}` against `dt/t`, then Hölder's
  inequality in `x` (`lintegral_remainder_heatSquare_le`), and the side of `g` by (D.3) with `2k` derivatives
  (`propositionD2_integer`);
* the terms `j < k` (AKM.txt 29866-29868): `|ρ^{(j)}(1)| ≤ ‖u ∗ Φ(1/2, ·)‖_{L^p} ‖Δ^j Φ(1/2, ·) ∗ g‖_{L^q}
  ≤ C ‖g‖_{L^q} ‖u ∗ Φ(1/2, ·)‖_{L^p}`, the derivatives on `Φ(1/2, ·)`
  (`eLpNorm_heatSmooth_iterLaplacian_le`) and `‖g‖_{L^q} ≤ ‖g‖_{W^{α,q}}`;
* (D.24): a time `τ = 3/8 ∈ (1/4, 1/2)` with `‖u ∗ Φ(τ, ·)‖_{L^p} ≤ C` times the square function
  (`lintegral_heatFlow_tau_le`, a FILL) and the contraction
  `‖u ∗ Φ(1/2, ·)‖ = ‖Φ(1/2 - τ) ∗ (u ∗ Φ(τ, ·))‖ ≤ ‖u ∗ Φ(τ, ·)‖` (`eLpNorm_heatFlow_half_le`).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff Convolution Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The statements -/

/-- The norm (B.1) of `W^{m,q}(ℝ^d)`: `∑_{0⩽|β|⩽m} ‖∂^β g‖_{L^q(ℝ^d)}` over multi-indices `β`.
Convention: each multi-index `β = (β_1, …, β_d)` with `∑_j β_j ≤ m` is counted once (a multi-index is
`β : Fin d → Fin (m + 1)`, the terms with `∑_j β_j > m` are `0`), and `∂^β = ∂_1^{β_1} ⋯ ∂_d^{β_d}`
is `multiIndexDerivative β`. -/
def integerSobolevNormLp (m : ℕ) (q : ℝ) (g : Vec d → ℝ) : ℝ≥0∞ :=
  ∑ β : Fin d → Fin (m + 1),
    if (∑ j : Fin d, (β j).val) ≤ m then
      eLpNorm (multiIndexDerivative β g) (ENNReal.ofReal q) volume
    else 0

/-- The norm (B.4) of `u = ∑_{l ∈ S} ∂^l f_l` in `W^{−m,p}(ℝ^d)`, `m ∈ ℕ`: the supremum of
`|⟨u, g⟩|` over `g ∈ C_c^∞(ℝ^d)` with `‖g‖_{W^{m,p/(p−1)}(ℝ^d)} ≤ 1`. -/
def negativeIntegerSobolevNormDistrib (m : ℕ) (p : ℝ) (S : Finset (List (Fin d)))
    (f : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ g : {g : Vec d → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      integerSobolevNormLp m (p / (p - 1)) g ≤ 1},
    ENNReal.ofReal |distribPairing S f g.1|

/-- The middle term of (D.1):
`(∫_{ℝ^d} (∫_0^1 (t^{α/2} |(u ∗ Φ(t, ·))(x)|)² dt/t)^{p/2} dx)^{1/p}`. -/
def heatSquareFunctionDistrib (α : ℕ) (p : ℝ) (S : Finset (List (Fin d)))
    (f : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
      ENNReal.ofReal (distribHeatFlow S f t x ^ 2)) ^ (p / 2)) ^ (1 / p)

/-- **Proposition D.1, the first inequality of (D.1)** (AKM.txt 29086-29100; proof, Step 2,
AKM.txt 29794-29915), for `α ∈ ℕ`, `α ≥ 1`, and every `u ∈ W^{−α,p}(ℝ^d)` in the form of Remark B.6,
`u = ∑_{l ∈ S} ∂^l f_l` with `f_l ∈ L^p(ℝ^d)`, for any finite `S`:
`(1/C) ‖u‖_{W^{−α,p}(R^d)} ⩽ (∫_{R^d} (∫_0^1 (t^{α/2} |(u ∗ Φ(t, ·))(x)|)^2 dt/t)^{p/2} dx)^{1/p}`,
with `C(α, p, d)`. -/
def propositionD1_integer_lower_statement (d : ℕ) : Prop :=
  ∀ α : ℕ, 1 ≤ α → ∀ p : ℝ, 1 < p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
        negativeIntegerSobolevNormDistrib α p S f ≤
          ENNReal.ofReal C * heatSquareFunctionDistrib α p S f

/-- **Proposition D.1, the second inequality of (D.1)** (AKM.txt 29086-29100; proof, Step 1,
AKM.txt 29765-29793), for `α ∈ ℕ`, `α ≥ 1`, and every `u ∈ W^{−α,p}(ℝ^d)` in the form of Remark B.6,
`u = ∑_{l ∈ S} ∂^l f_l` with `f_l ∈ L^p(ℝ^d)`, for any finite `S`:
`(∫_{R^d} (∫_0^1 (t^{α/2} |(u ∗ Φ(t, ·))(x)|)^2 dt/t)^{p/2} dx)^{1/p} ⩽ C ‖u‖_{W^{−α,p}(R^d)}`,
with `C(α, p, d)`. Proved: `propositionD1_integer_upper` (AppD/PropositionD1IntegerUpper.lean),
the printed Step 1 with filled gaps F1-F3 (Remark B.6 at order α on ℝ^d:
`remark_B_6_integer_euclidean`; FILL ROUTE check lc-chk2 d1u: SOUND). -/
def propositionD1_integer_upper_statement (d : ℕ) : Prop :=
  ∀ α : ℕ, 1 ≤ α → ∀ p : ℝ, 1 < p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
        heatSquareFunctionDistrib α p S f ≤
          ENNReal.ofReal C * negativeIntegerSobolevNormDistrib α p S f

/-! ## The norm (B.1) of the test -/

/-- A derivative of order at most `m` along a list is bounded in `L^q` by the norm (B.1). -/
theorem eLpNorm_foldr_le_integerSobolevNormLp {m : ℕ} {q : ℝ} {g : Vec d → ℝ}
    (hg : ContDiff ℝ ∞ g) (l : List (Fin d)) (hl : l.length ≤ m) :
    eLpNorm (l.foldr coordinateDerivative g) (ENNReal.ofReal q) volume ≤
      integerSobolevNormLp m q g := by
  set β : Fin d → Fin (m + 1) := fun i =>
    ⟨l.count i, Nat.lt_succ_of_le (List.count_le_length.trans hl)⟩ with hβ
  have hsum : (∑ j : Fin d, (β j).val) ≤ m := by
    simp only [hβ]
    rw [sum_count_eq_length]
    exact hl
  rw [foldr_coordinateDerivative_eq_multiIndexDerivative hg β (fun i => rfl)]
  unfold integerSobolevNormLp
  refine le_trans ?_ (Finset.single_le_sum (f := fun β : Fin d → Fin (m + 1) =>
    if (∑ j : Fin d, (β j).val) ≤ m then
      eLpNorm (multiIndexDerivative β g) (ENNReal.ofReal q) volume else 0)
    (fun _ _ => bot_le) (Finset.mem_univ β))
  simp [hsum]

/-- The constant `∑_w ‖∂_{w₁}∂_{w₁} ⋯ ∂_{w_K}∂_{w_K} Φ(t, ·)‖_{L¹}` of `‖Δ^K Φ(t, ·)‖_{L¹}`, summed over
the words `w`. -/
def heatLaplacianConst (d K : ℕ) (t : ℝ) : ℝ :=
  ∑ w : Fin K → Fin d, (∫⁻ z, ‖heatKernelDeriv t (doubledList w).reverse z‖ₑ).toReal

/-- **The derivatives on the heat kernel**: `‖Φ(t, ·) ∗ Δ^K g‖_{L^q} = ‖Δ^K Φ(t, ·) ∗ g‖_{L^q} ≤
C(K, t, d) ‖g‖_{L^q}`, by Young's inequality for each word of `Δ^K = ∑_w ∂_{w₁}² ⋯ ∂_{w_K}²`. -/
theorem eLpNorm_heatSmooth_iterLaplacian_le {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcg : HasCompactSupport g) {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 1 < q) (K : ℕ) :
    eLpNorm (heatSmooth t (iterLaplacian K g)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (heatLaplacianConst d K t) * eLpNorm g (ENNReal.ofReal q) volume := by
  have hgq : MemLp g (ENNReal.ofReal q) volume := hg.continuous.memLp_of_hasCompactSupport hcg
  have heq : heatSmooth t (iterLaplacian K g) =
      ∑ w : Fin K → Fin d, kconv (heatKernelDeriv t (doubledList w).reverse) g := by
    funext x
    rw [Finset.sum_apply, iterLaplacian_eq_sum hg K]
    have hsum : heatSmooth t (fun y => ∑ w : Fin K → Fin d,
        (doubledList w).foldr coordinateDerivative g y) x =
        ∑ w : Fin K → Fin d, heatSmooth t ((doubledList w).foldr coordinateDerivative g) x := by
      change kconv _ _ x = ∑ w : Fin K → Fin d, kconv _ _ x
      simp_rw [kconv_apply, Finset.mul_sum]
      refine integral_finsetSum _ fun w _ => ?_
      exact integrable_mul_of_bound_of_memLp (K := fun y => euclideanHeatKernel t (x - y)) le_rfl
        ((integrable_euclideanHeatKernel ht).comp_sub_left x)
        ((continuous_euclideanHeatKernel t).comp (continuous_const.sub continuous_id))
        (fun z => by
          rw [abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
          exact euclideanHeatKernel_le_const ht _)
        ((foldr_coordinateDerivative_contDiff hg _).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_foldr_coordinateDerivative hcg _))
    rw [hsum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [kconv_heatKernelDeriv_eq_heatSmooth hg hcg, List.reverse_reverse]
  have hfin : ∀ w : Fin K → Fin d, ∫⁻ z, ‖heatKernelDeriv t (doubledList w).reverse z‖ₑ ≠ ⊤ :=
    fun w => (integrable_heatKernelDeriv ht _).2.ne
  rw [heq]
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hq.le)).trans ?_
  refine (Finset.sum_le_sum fun w _ => (memLp_kconv_of_memLp hq (integrable_heatKernelDeriv ht _)
    (continuous_heatKernelDeriv t _).measurable hgq).2).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, heatLaplacianConst,
    ENNReal.ofReal_sum_of_nonneg (fun w _ => ENNReal.toReal_nonneg)]
  congr 1
  exact Finset.sum_congr rfl fun w _ => (ENNReal.ofReal_toReal (hfin w)).symm

/-- `‖∇^α g‖_{L^q} ≤ d^α ‖g‖_{W^{α,q}}`: the right side of (D.3) by the norm (B.1). -/
theorem sobolevSeminormLp_le_integer {α : ℕ} {q : ℝ} (hq : 1 ≤ q) {g : Vec d → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    sobolevSeminormLp α q (fun l => l.foldr coordinateDerivative g) ≤
      (d : ℝ≥0∞) ^ α * integerSobolevNormLp α q g := by
  have hq0 : 0 < q := by linarith
  set F : Vec d → ℝ := fun x => ∑ v : Fin α → Fin d,
    |(List.ofFn v).foldr coordinateDerivative g x| with hF
  have hpt : ∀ x, ENNReal.ofReal (∑ v : Fin α → Fin d,
      (List.ofFn v).foldr coordinateDerivative g x ^ 2) ^ (q / 2) ≤ ‖F x‖ₑ ^ q := by
    intro x
    have hF0 : 0 ≤ F x := Finset.sum_nonneg fun v _ => abs_nonneg _
    have hle : ∑ v : Fin α → Fin d, (List.ofFn v).foldr coordinateDerivative g x ^ 2 ≤ F x ^ 2 := by
      rw [hF, sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← sq_abs, sq]
      exact Finset.single_le_sum (f := fun w => |(List.ofFn v).foldr coordinateDerivative g x| *
        |(List.ofFn w).foldr coordinateDerivative g x|)
        (fun w _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ v)
    rw [Real.enorm_of_nonneg hF0, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun v _ =>
        sq_nonneg _) (by positivity), ENNReal.ofReal_rpow_of_nonneg hF0 hq0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∑ v : Fin α → Fin d, (List.ofFn v).foldr coordinateDerivative g x ^ 2) ^ (q / 2)
        ≤ (F x ^ 2) ^ (q / 2) := Real.rpow_le_rpow (Finset.sum_nonneg fun v _ => sq_nonneg _)
          hle (by positivity)
      _ = F x ^ q := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hF0]
          congr 1
          push_cast
          ring
  have hFm : AEStronglyMeasurable F volume :=
    (continuous_finsetSum _ fun v _ =>
      (foldr_coordinateDerivative_contDiff hg (List.ofFn v)).continuous.abs).aestronglyMeasurable
  unfold sobolevSeminormLp
  calc (∫⁻ x, ENNReal.ofReal (∑ v : Fin α → Fin d,
          (List.ofFn v).foldr coordinateDerivative g x ^ 2) ^ (q / 2)) ^ (1 / q)
      ≤ (∫⁻ x, ‖F x‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = eLpNorm F (ENNReal.ofReal q) volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hFm,
          ENNReal.toReal_ofReal hq0.le]
    _ ≤ ∑ v : Fin α → Fin d,
          eLpNorm (fun x => |(List.ofFn v).foldr coordinateDerivative g x|)
            (ENNReal.ofReal q) volume := by
        have h := eLpNorm_sum_le (μ := volume) (p := ENNReal.ofReal q) (s := Finset.univ)
          (f := fun (v : Fin α → Fin d) x => |(List.ofFn v).foldr coordinateDerivative g x|)
          (ENNReal.one_le_ofReal.mpr hq)
        refine le_trans (le_of_eq ?_) h
        congr 1
        funext x
        simp [hF, Finset.sum_apply]
    _ ≤ ∑ _v : Fin α → Fin d, integerSobolevNormLp α q g := by
        refine Finset.sum_le_sum fun v _ => ?_
        have h := eLpNorm_foldr_le_integerSobolevNormLp (q := q) hg (List.ofFn v)
          (by rw [List.length_ofFn])
        refine le_trans (le_of_eq ?_) h
        simpa only [Real.norm_eq_abs] using
          eLpNorm_norm (μ := volume) (p := ENNReal.ofReal q)
            ((List.ofFn v).foldr coordinateDerivative g)
            (foldr_coordinateDerivative_contDiff hg (List.ofFn v)).continuous.aestronglyMeasurable
    _ = (d : ℝ≥0∞) ^ α * integerSobolevNormLp α q g := by
        simp [Finset.card_univ]

/-! ## The time `τ` of (D.24) -/

/-- **Jensen's inequality for the heat kernel**: `∫ (Φ(s) ∗ V)^p ≤ ∫ V^p` for `V ≥ 0`, `p > 1`. -/
theorem lintegral_rpow_heatKernel_le {s : ℝ} (hs : 0 < s) {p : ℝ} (hp : 1 < p)
    {V : Vec d → ℝ≥0∞} (hV : Measurable V) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (x - y)) * V y) ^ p ≤
      ∫⁻ y, V y ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set q := p / (p - 1) with hq
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  set K : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (euclideanHeatKernel s z) with hK
  have hKm : Measurable K := (continuous_euclideanHeatKernel s).measurable.ennreal_ofReal
  have hK1 : ∫⁻ z, K z = 1 := by
    rw [← lintegral_enorm_euclideanHeatKernel (d := d) hs]
    refine lintegral_congr fun z => ?_
    rw [hK, Real.enorm_of_nonneg (euclideanHeatKernel_nonneg hs.le z)]
  have hKx : ∀ x : Vec d, ∫⁻ y, K (x - y) = 1 := fun x => by
    have h : ∀ y, K (x - y) = K (y - x) := fun y => by
      rw [hK]
      simp only
      rw [← euclideanHeatKernel_neg, neg_sub]
    simp_rw [h]
    rw [lintegral_sub_right_eq_self K x, hK1]
  have h1pq : 1 / p + 1 / q = 1 := by
    rw [one_div, one_div]
    exact hpq.inv_add_inv_eq_one
  have hpt : ∀ x, (∫⁻ y, K (x - y) * V y) ^ p ≤ ∫⁻ y, K (x - y) * V y ^ p := by
    intro x
    have hf : AEMeasurable (fun y => K (x - y) ^ (1 / p) * V y) volume :=
      (((hKm.comp (measurable_const.sub measurable_id)).pow_const _).mul hV).aemeasurable
    have hg : AEMeasurable (fun y => K (x - y) ^ (1 / q)) volume :=
      ((hKm.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf hg
    simp only [Pi.mul_apply] at hH
    have e1 : ∀ y, K (x - y) ^ (1 / p) * V y * K (x - y) ^ (1 / q) = K (x - y) * V y := fun y => by
      rw [mul_comm (K (x - y) ^ (1 / p)), mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _
        hpq.one_div_nonneg hpq.symm.one_div_nonneg, h1pq, ENNReal.rpow_one,
        mul_comm]
    have e2 : ∀ y, (K (x - y) ^ (1 / p) * V y) ^ p = K (x - y) * V y ^ p := fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
    have e3 : ∀ y, (K (x - y) ^ (1 / q)) ^ q = K (x - y) := fun y => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    simp only [e1, e2, e3, hKx x, ENNReal.one_rpow, mul_one] at hH
    calc (∫⁻ y, K (x - y) * V y) ^ p
        ≤ ((∫⁻ y, K (x - y) * V y ^ p) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hH hp0.le
      _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (x - y)) * V y) ^ p
      ≤ ∫⁻ x, ∫⁻ y, K (x - y) * V y ^ p := lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, K (x - y) * V y ^ p := by
        refine lintegral_lintegral_swap ?_
        exact ((hKm.comp (measurable_fst.sub measurable_snd)).mul
          ((hV.pow_const p).comp measurable_snd)).aemeasurable
    _ = ∫⁻ y, V y ^ p := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const (V y ^ p) (f := fun x => K (x - y))
          (hKm.comp (measurable_id.sub_const y)), lintegral_sub_right_eq_self K y, hK1, one_mul]

/-- `heatSmooth t f x = ∫ Φ(t, x - y) f(y) dy` (as `heatSmooth_eq_integral_sub` of
`Ch04/Sec04/MultiscalePoincareWeight`, which this module does not import). -/
theorem heatSmooth_eq_integral_sub_kernel (t : ℝ) (f : Vec d → ℝ) (x : Vec d) :
    heatSmooth t f x = ∫ y, euclideanHeatKernel t (x - y) * f y := by
  have h := integral_sub_left_eq_self
    (fun y : Vec d => euclideanHeatKernel t (x - y) * f y) volume x
  simp only [sub_sub_cancel] at h
  rw [← h]
  simp [heatSmooth, convolution_def]

/-- `Φ(a, z) ≤ 2^{d/2} Φ(1/8, z)` for `a ∈ [1/16, 1/8]`. -/
theorem euclideanHeatKernel_le_eighth {a : ℝ} (ha : 1 / 16 ≤ a) (ha' : a ≤ 1 / 8) (z : Vec d) :
    euclideanHeatKernel a z ≤ 2 ^ ((d : ℝ) / 2) * euclideanHeatKernel (1 / 8) z := by
  have ha0 : 0 < a := by linarith
  refine (euclideanHeatKernel_le_mul ha0 ha' z).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (euclideanHeatKernel_nonneg (by norm_num) z)
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [div_le_iff₀ ha0]
  linarith

/-- **The time `τ = 3/8`, pointwise** (FILL, see `lintegral_heatFlow_tau_le`): for a heat flow `U`
(`Φ(a) ∗ U(b) = U(a + b)`), `|U(3/8, x)| ≤ 4 · 2^{d/2} (Φ(1/8) ∗ V)(x)` with
`V(y) = (∫_{1/4}^{5/16} |U(t, y)|² dt)^{1/2}`: `U(3/8)` is the average over `t ∈ (1/4, 5/16)` of
`Φ(3/8 - t) ∗ U(t)`, then Cauchy–Schwarz in `t`. -/
theorem enorm_heatFlow_tau_le {U : ℝ → Vec d → ℝ}
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x, heatSmooth a (U b) x = U (a + b) x)
    {HU : ℝ × Vec d → ℝ} (hHUm : Measurable HU) (hHU : ∀ t, 0 < t → ∀ x, U t x = HU (t, x))
    (x : Vec d) :
    ‖U (3 / 8) x‖ₑ ≤ ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) *
      ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (1 / 8) (x - y)) *
        (∫⁻ t in Ioo (1 / 4 : ℝ) (5 / 16), ‖HU (t, y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  set J := Ioo (1 / 4 : ℝ) (5 / 16) with hJdef
  have hJ : volume J = ENNReal.ofReal (1 / 16) := by
    rw [hJdef, Real.volume_Ioo]
    norm_num
  set c : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) with hc
  set Kx : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (euclideanHeatKernel (1 / 8) (x - y)) with hKx
  have hKxm : Measurable Kx :=
    ((continuous_euclideanHeatKernel _).measurable.comp
      (measurable_const.sub measurable_id)).ennreal_ofReal
  have hUt : ∀ y, Measurable fun t => ‖HU (t, y)‖ₑ := fun y =>
    (hHUm.comp (measurable_id.prodMk measurable_const)).enorm
  have step1 : ∀ t ∈ J, ‖U (3 / 8) x‖ₑ ≤ c * ∫⁻ y, Kx y * ‖HU (t, y)‖ₑ := by
    intro t ht
    have ha : 0 < 3 / 8 - t := by linarith [ht.2]
    have ht0 : 0 < t := by linarith [ht.1]
    have hU : U (3 / 8) x = heatSmooth (3 / 8 - t) (U t) x := by
      rw [hsg _ _ ha ht0, sub_add_cancel]
    rw [hU, heatSmooth_eq_integral_sub_kernel, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul, Real.enorm_of_nonneg (euclideanHeatKernel_nonneg ha.le _), hHU t ht0 y,
      hKx]
    beta_reduce
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact euclideanHeatKernel_le_eighth (by linarith [ht.2]) (by linarith [ht.1]) _
  have hCS : ∀ y, ∫⁻ t in J, ‖HU (t, y)‖ₑ ≤
      (∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / 4) := by
    intro y
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict J)
      Real.HolderConjugate.two_two (hUt y).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul, hJ] at hH
    refine hH.trans (le_of_eq ?_)
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
    congr 1
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have e16 : (16 : ℝ≥0∞) * ∫⁻ _t in J, ‖U (3 / 8) x‖ₑ = ‖U (3 / 8) x‖ₑ := by
    rw [setLIntegral_const, hJ, mul_comm, mul_assoc,
      show ENNReal.ofReal (1 / 16) * 16 = 1 by
        rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num, mul_one]
  have hmeas : AEMeasurable (Function.uncurry fun (t : ℝ) (y : Vec d) => Kx y * ‖HU (t, y)‖ₑ)
      ((volume.restrict J).prod volume) :=
    ((hKxm.comp measurable_snd).mul hHUm.enorm).aemeasurable
  calc ‖U (3 / 8) x‖ₑ = 16 * ∫⁻ _t in J, ‖U (3 / 8) x‖ₑ := e16.symm
    _ ≤ 16 * ∫⁻ t in J, c * ∫⁻ y, Kx y * ‖HU (t, y)‖ₑ :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo step1)
    _ = 16 * c * ∫⁻ y, Kx y * ∫⁻ t in J, ‖HU (t, y)‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas,
          mul_assoc]
        congr 2
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 16 * c * ∫⁻ y, Kx y * ((∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (1 / 4)) :=
        mul_le_mul' le_rfl (lintegral_mono fun y => mul_le_mul' le_rfl (hCS y))
    _ = 16 * c * ENNReal.ofReal (1 / 4) * ∫⁻ y, Kx y *
          (∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [mul_assoc (16 * c), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr fun y => ?_
        ring
    _ = _ := by
        congr 1
        rw [hc, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- `1 ≤ 4^{α-1} t^α/t` for `t ≥ 1/4`, `α ≥ 1`. -/
theorem one_le_four_pow_mul_div {α : ℕ} (hα : 1 ≤ α) {t : ℝ} (ht : 1 / 4 ≤ t) :
    1 ≤ 4 ^ (α - 1) * (t ^ α / t) := by
  have ht0 : 0 < t := by linarith
  have h1 : t ^ α / t = t ^ (α - 1) := by
    rw [div_eq_iff ht0.ne', ← pow_succ, Nat.sub_add_cancel hα]
  rw [h1, ← mul_pow]
  exact one_le_pow₀ (by linarith)

/-- **The time `τ = 3/8 ∈ (1/4, 1/2)` of (D.24)**:
`∫ |u ∗ Φ(τ, ·)|^p ≤ (4 · 2^{d/2})^p (4^{α-1})^{p/2} ∫ (∫_0^1 t^α |u ∗ Φ(t, ·)|² dt/t)^{p/2}`.

FILL: the book says "we can find τ ∈ (1/4, 1/2) such that
‖u ∗ Φ(τ, ·)‖_{L^p} ⩽ C ‖(∫_0^1 t^α |u ∗ Φ(t, ·)|² dt/t)^{1/2}‖_{L^p}" (AKM.txt 29884-29890). For
`p ≤ 2` this follows from averaging in `t` and Jensen's inequality, but for `p > 2` averaging in `t`
alone does not give it (a family of translates of a narrow bump has `‖U(t)‖_{L^p}` constant while
`‖(∫ |U(t)|² dt)^{1/2}‖_{L^p}` is small). The step uses the heat semigroup: `u ∗ Φ(τ, ·)` is the
average over `t ∈ (1/4, 5/16)` of `Φ(τ − t) ∗ (u ∗ Φ(t, ·))`, then Cauchy–Schwarz in `t`
(`enorm_heatFlow_tau_le`) and the contraction of `L^p` norms by `Φ(1/8)`
(`lintegral_rpow_heatKernel_le`). -/
theorem lintegral_heatFlow_tau_le {α : ℕ} (hα : 1 ≤ α) {p : ℝ} (hp : 1 < p) {U : ℝ → Vec d → ℝ}
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x, heatSmooth a (U b) x = U (a + b) x)
    {HU : ℝ × Vec d → ℝ} (hHUm : Measurable HU) (hHU : ∀ t, 0 < t → ∀ x, U t x = HU (t, x)) :
    ∫⁻ x, ‖U (3 / 8) x‖ₑ ^ p ≤
      ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) ^ p * ENNReal.ofReal (4 ^ (α - 1)) ^ (p / 2) *
        ∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
          ENNReal.ofReal (U t x ^ 2)) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  set J := Ioo (1 / 4 : ℝ) (5 / 16) with hJdef
  set V : Vec d → ℝ≥0∞ := fun y => (∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) with hV
  have hVm : Measurable V :=
    ((hHUm.enorm.pow_const (2 : ℝ)).lintegral_prod_left').pow_const _
  have hVW : ∀ y, V y ^ p ≤ ENNReal.ofReal (4 ^ (α - 1)) ^ (p / 2) *
      (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) * ENNReal.ofReal (U t y ^ 2)) ^ (p / 2) := by
    intro y
    have h2 : ∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (4 ^ (α - 1)) *
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) * ENNReal.ofReal (U t y ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ t in J, ENNReal.ofReal (4 ^ (α - 1)) *
              (ENNReal.ofReal (t ^ α / t) * ENNReal.ofReal (U t y ^ 2)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
            have ht0 : 0 < t := by linarith [ht.1]
            rw [← hHU t ht0 y, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
              show |U t y| ^ (2 : ℝ) = U t y ^ 2 by rw [Real.rpow_two, sq_abs]]
            calc ENNReal.ofReal (U t y ^ 2) = 1 * ENNReal.ofReal (U t y ^ 2) := (one_mul _).symm
              _ ≤ _ := mul_le_mul' (ENNReal.one_le_ofReal.mpr
                  (one_le_four_pow_mul_div hα ht.1.le)) le_rfl
        _ ≤ _ := lintegral_mono_set (show J ⊆ Ioc (0 : ℝ) 1 from
            fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    calc V y ^ p = (∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
          rw [hV, ← ENNReal.rpow_mul]
          congr 1
          ring
      _ ≤ (ENNReal.ofReal (4 ^ (α - 1)) * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
            ENNReal.ofReal (U t y ^ 2)) ^ (p / 2) := ENNReal.rpow_le_rpow h2 (by positivity)
      _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  calc ∫⁻ x, ‖U (3 / 8) x‖ₑ ^ p
      ≤ ∫⁻ x, (ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) *
          ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (1 / 8) (x - y)) * V y) ^ p :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (enorm_heatFlow_tau_le hsg hHUm hHU x) hp0.le
    _ = ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) ^ p *
          ∫⁻ x, (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (1 / 8) (x - y)) * V y) ^ p := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) ^ p * ∫⁻ y, V y ^ p :=
        mul_le_mul' le_rfl (lintegral_rpow_heatKernel_le (by norm_num) hp hVm)
    _ ≤ ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) ^ p * ∫⁻ y, ENNReal.ofReal (4 ^ (α - 1)) ^ (p / 2) *
          (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
            ENNReal.ofReal (U t y ^ 2)) ^ (p / 2) :=
        mul_le_mul' le_rfl (lintegral_mono hVW)
    _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity)
          ENNReal.ofReal_ne_top), mul_assoc]

/-- **The contraction after (D.24)**, from `τ` to `1/2`: `‖u ∗ Φ(1/2, ·)‖_{L^p} =
‖Φ(1/2 - τ) ∗ (u ∗ Φ(τ, ·))‖_{L^p} ≤ ‖u ∗ Φ(τ, ·)‖_{L^p}`, `τ = 3/8` (the heat kernel contracts `L^p`
norms, AKM.txt 29882-29886). -/
theorem eLpNorm_heatFlow_half_le {p : ℝ} (hp : 1 < p) {U : ℝ → Vec d → ℝ}
    (hUL : ∀ t, 0 < t → MemLp (U t) (ENNReal.ofReal p) volume)
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x, heatSmooth a (U b) x = U (a + b) x) :
    eLpNorm (U (1 / 2)) (ENNReal.ofReal p) volume ≤ (∫⁻ x, ‖U (3 / 8) x‖ₑ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h1 : U (1 / 2) = heatSmooth (1 / 8) (U (3 / 8)) := funext fun x => by
    rw [hsg _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [h1]
  refine (memLp_heatSmooth_of_memLp (by norm_num) hp (hUL _ (by norm_num))).2.trans (le_of_eq ?_)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
    (hUL _ (by norm_num)).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]

/-! ## The remainder (D.23) -/

/-- **(D.23)**: for `α < 2k` and `c = 2k - α`,
`∫_0^1 s^{k-1} ∫ |U(s/2)| |∇^{2k} Φ(s/2) ∗ g| dx ds
  ≤ 2^{α/2} 2^{c/2} ‖(∫_0^1 t^α |U(t)|² dt/t)^{1/2}‖_{L^p} ‖(∫_0^∞ t^c |∇^{2k} Φ(t) ∗ g|² dt/t)^{1/2}‖_{L^q}`:
Cauchy–Schwarz in `s` with the weights `s^α` and `s^c` against `ds/s`, then Hölder's inequality
in `x`. -/
theorem lintegral_remainder_heatSquare_le {p q : ℝ} (hpq : p.HolderConjugate q) {α n : ℕ}
    (hαn : α < 2 * (n + 1)) {U : ℝ → Vec d → ℝ}
    {HU : ℝ × Vec d → ℝ} (hHUm : Measurable HU) (hHU : ∀ t, 0 < t → ∀ x, U t x = HU (t, x))
    {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ∫⁻ x, ‖U (s / 2) x‖ₑ *
        ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x)) ≤
      ENNReal.ofReal (2 ^ (α : ℝ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (2 ^ ((2 * (n + 1) - α : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
        ((∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
            ENNReal.ofReal (U t x ^ 2)) ^ (p / 2)) ^ (1 / p) *
          (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (2 * (n + 1) - α) / t) *
            ENNReal.ofReal (heatGradSq (2 * (n + 1)) t g x)) ^ (q / 2)) ^ (1 / q)) := by
  set c : ℕ := 2 * (n + 1) - α with hcdef
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  obtain ⟨H, hHm, hH⟩ := exists_measurable_heatGradSq (2 * (n + 1)) hg.continuous.aestronglyMeasurable
  set W : Vec d → ℝ≥0∞ := fun x => ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
    ENNReal.ofReal (U t x ^ 2) with hW
  set G : Vec d → ℝ≥0∞ := fun x => ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ c / t) *
    ENNReal.ofReal (heatGradSq (2 * (n + 1)) t g x) with hG
  have hWm : Measurable W := by
    have heq : W = fun x => ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
        ENNReal.ofReal (HU (t, x) ^ 2) := funext fun x =>
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hHU t ht.1 x]
    rw [heq]
    exact (((measurable_fst.pow_const α).div measurable_fst).ennreal_ofReal.mul
      (hHUm.pow_const 2).ennreal_ofReal).lintegral_prod_left'
  have hGm : Measurable G := measurable_lintegral_heatGradSq c (2 * (n + 1))
    hg.continuous.aestronglyMeasurable
  -- the integrand with the measurable versions
  set F : ℝ → Vec d → ℝ≥0∞ := fun s x => ENNReal.ofReal (s ^ n) *
    (‖HU (s / 2, x)‖ₑ * ENNReal.ofReal (Real.sqrt (H (s / 2, x)))) with hF
  have hFm : Measurable (Function.uncurry F) :=
    ((measurable_fst.pow_const n).ennreal_ofReal).mul
      ((hHUm.comp ((measurable_fst.div_const 2).prodMk measurable_snd)).enorm.mul
        ((hHm.comp ((measurable_fst.div_const 2).prodMk measurable_snd)).sqrt.ennreal_ofReal))
  have hL : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ∫⁻ x, ‖U (s / 2) x‖ₑ *
        ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x)) =
      ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, F s x := by
    rw [← lintegral_lintegral_swap hFm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [hF, hHU _ (half_pos hs.1) x, hH _ (half_pos hs.1) x]
  -- Cauchy–Schwarz in `s`
  have hCS : ∀ x, ∫⁻ s in Ioc (0 : ℝ) 1, F s x ≤
      (ENNReal.ofReal (2 ^ (α : ℝ)) * W x) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (2 ^ (c : ℝ)) * G x) ^ (1 / 2 : ℝ) := by
    intro x
    set A : ℝ → ℝ≥0∞ := fun t => ‖HU (t, x)‖ₑ ^ (2 : ℝ) with hA
    set B : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (H (t, x)) with hB
    have hAm : Measurable A := (hHUm.comp (measurable_id.prodMk measurable_const)).enorm.pow_const _
    have hBm : Measurable B := (hHm.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    have hW1 : ∀ s : ℝ, Measurable fun s : ℝ => ENNReal.ofReal (s ^ (α : ℝ) / s) := fun _ =>
      ((measurable_id.pow_const _).div measurable_id).ennreal_ofReal
    have hf : AEMeasurable (fun s : ℝ => (ENNReal.ofReal (s ^ (α : ℝ) / s) * A (s / 2)) ^ (1 / 2 : ℝ))
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (((hW1 0).mul (hAm.comp (measurable_id.div_const 2))).pow_const _).aemeasurable
    have hg' : AEMeasurable (fun s : ℝ => (ENNReal.ofReal (s ^ (c : ℝ) / s) * B (s / 2)) ^ (1 / 2 : ℝ))
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (((((measurable_id.pow_const _).div measurable_id).ennreal_ofReal).mul
        (hBm.comp (measurable_id.div_const 2))).pow_const _).aemeasurable
    have hH2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1))
      Real.HolderConjugate.two_two hf hg'
    simp only [Pi.mul_apply] at hH2
    have e2 : ∀ (X : ℝ≥0∞), (X ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = X := fun X => by
      rw [← ENNReal.rpow_mul]
      norm_num
    simp only [e2] at hH2
    have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, F s x =
        (ENNReal.ofReal (s ^ (α : ℝ) / s) * A (s / 2)) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (s ^ (c : ℝ) / s) * B (s / 2)) ^ (1 / 2 : ℝ) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have ha0 : 0 ≤ s ^ (α : ℝ) / s := by positivity
      have hc0 : 0 ≤ s ^ (c : ℝ) / s := by positivity
      have hreal : s ^ n = (s ^ (α : ℝ) / s) ^ (1 / 2 : ℝ) * (s ^ (c : ℝ) / s) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow ha0 hc0, div_mul_div_comm, ← Real.rpow_add hs0, ← sq,
          ← Real.rpow_natCast s 2, ← Real.rpow_sub hs0, ← Real.rpow_mul hs0.le,
          ← Real.rpow_natCast]
        congr 1
        have : (c : ℝ) = 2 * (n + 1) - α := by
          rw [hcdef, Nat.cast_sub hαn.le]
          push_cast
          ring
        rw [this]
        push_cast
        ring
      have hA2 : A (s / 2) ^ (1 / 2 : ℝ) = ‖HU (s / 2, x)‖ₑ := by
        rw [hA, ← ENNReal.rpow_mul]
        norm_num
      have hB2 : B (s / 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (H (s / 2, x))) := by
        rw [hB, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg _ (by norm_num)]
        · rw [← hH _ (half_pos hs0) x]
          exact heatGradSq_nonneg _ _ _ _
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        hA2, hB2, ENNReal.ofReal_rpow_of_nonneg ha0 (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hc0 (by norm_num), hF]
      simp only
      rw [hreal, ENNReal.ofReal_mul (Real.rpow_nonneg ha0 _)]
      ring
    have hWx : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (α : ℝ) / s) * A (s / 2) ≤
        ENNReal.ofReal (2 ^ (α : ℝ)) * W x := by
      refine (lintegral_Ioc_weight_comp_half_le (α : ℝ) A).trans (le_of_eq ?_)
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hA, Real.rpow_natCast]
      beta_reduce
      rw [← hHU t ht.1 x, Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    have hGx : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (c : ℝ) / s) * B (s / 2) ≤
        ENNReal.ofReal (2 ^ (c : ℝ)) * G x := by
      refine (lintegral_mono_set Ioc_subset_Ioi_self).trans ?_
      rw [lintegral_Ioi_weight_comp_half (c : ℝ) B]
      refine le_of_eq ?_
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hB, Real.rpow_natCast]
      beta_reduce
      rw [← hH t ht x]
    calc ∫⁻ s in Ioc (0 : ℝ) 1, F s x
        = ∫⁻ s in Ioc (0 : ℝ) 1, (ENNReal.ofReal (s ^ (α : ℝ) / s) * A (s / 2)) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (s ^ (c : ℝ) / s) * B (s / 2)) ^ (1 / 2 : ℝ) :=
          setLIntegral_congr_fun measurableSet_Ioc hpt
      _ ≤ _ := hH2
      _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hWx (by norm_num))
          (ENNReal.rpow_le_rpow hGx (by norm_num))
  -- Hölder's inequality in `x`
  have hHx := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    ((hWm.pow_const (1 / 2 : ℝ)).aemeasurable) ((hGm.pow_const (1 / 2 : ℝ)).aemeasurable)
  simp only [Pi.mul_apply] at hHx
  have ep : ∀ X : ℝ≥0∞, (X ^ (1 / 2 : ℝ)) ^ p = X ^ (p / 2) := fun X => by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have eq' : ∀ X : ℝ≥0∞, (X ^ (1 / 2 : ℝ)) ^ q = X ^ (q / 2) := fun X => by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  simp only [ep, eq'] at hHx
  rw [hL]
  calc ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, F s x
      ≤ ∫⁻ x, (ENNReal.ofReal (2 ^ (α : ℝ)) * W x) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (2 ^ (c : ℝ)) * G x) ^ (1 / 2 : ℝ) := lintegral_mono hCS
    _ = ENNReal.ofReal (2 ^ (α : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 ^ (c : ℝ)) ^ (1 / 2 : ℝ) *
          ∫⁻ x, W x ^ (1 / 2 : ℝ) * G x ^ (1 / 2 : ℝ) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        ring
    _ ≤ _ := mul_le_mul' le_rfl hHx

/-! ## Proposition D.1, first inequality of (D.1) -/

/-- **Proposition D.1, the first inequality of (D.1)** (AKM.txt 29086-29100; proof, Step 2,
AKM.txt 29794-29915). -/
theorem propositionD1_integer_lower : propositionD1_integer_lower_statement d := by
  intro α hα p hp
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set q := p / (p - 1) with hq
  have hq1 : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := hpq.pos
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  set n := α / 2 with hn
  have hαn : α < 2 * (n + 1) := by omega
  obtain ⟨C₂, hC₂, hD2⟩ := propositionD2_integer (d := d) α (2 * (n + 1)) hαn q hq1
  set Cτ : ℝ := 4 * 2 ^ ((d : ℝ) / 2) * (4 ^ (α - 1) : ℝ) ^ (1 / 2 : ℝ) with hCτ
  set C₁ : ℝ := ∑ j ∈ Finset.range (n + 1), 1 / (j ! : ℝ) * (heatLaplacianConst d j (1 / 2) * Cτ)
    with hC₁_def
  set C₃ : ℝ := 1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1) * (2 ^ (α : ℝ)) ^ (1 / 2 : ℝ) *
    (2 ^ ((2 * (n + 1) - α : ℕ) : ℝ)) ^ (1 / 2 : ℝ) * (C₂ * (d : ℝ) ^ α) with hC₃_def
  have hCτ0 : 0 ≤ Cτ := by positivity
  have hLc : ∀ j, 0 ≤ heatLaplacianConst d j (1 / 2) := fun j =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
    (mul_nonneg (hLc j) hCτ0)
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨C₁ + C₃, add_nonneg hC₁ hC₃, fun S f hf => ?_⟩
  set U := distribHeatFlow S f with hU
  have hUL : ∀ t : ℝ, 0 < t → MemLp (U t) (ENNReal.ofReal p) volume := fun t ht =>
    memLp_distribHeatFlow hp hf ht
  have hsg : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x, heatSmooth a (U b) x = U (a + b) x :=
    fun a b ha hb x => heatSmooth_distribHeatFlow ha hb hp hf x
  obtain ⟨HU, hHUm, hHU⟩ := exists_measurable_distribHeatFlow S
    (fun l hl => (hf l hl).aestronglyMeasurable)
  set SF := heatSquareFunctionDistrib α p S f with hSF
  -- `‖u ∗ Φ(1/2, ·)‖_{L^p} ≤ ‖u ∗ Φ(τ, ·)‖_{L^p} ≤ Cτ` times the square function
  have hU1 : eLpNorm (U (1 / 2)) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal Cτ * SF := by
    refine (eLpNorm_heatFlow_half_le hp hUL hsg).trans ?_
    refine (ENNReal.rpow_le_rpow (lintegral_heatFlow_tau_le hα hp hsg hHUm hHU)
      (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      show p / 2 * (1 / p) = (1 / 2 : ℝ) by field_simp,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      hSF, heatSquareFunctionDistrib, hCτ]
  unfold negativeIntegerSobolevNormDistrib
  refine iSup_le ?_
  rintro ⟨g, hg, hcg, hgn⟩
  dsimp only
  rw [← Real.enorm_eq_ofReal_abs, distribPairing_eq_taylor hp hf hg hcg n]
  -- (D.22): `ρ^{(j)}(s) = ∫ (u ∗ Φ(s/2, ·)) (Φ(s/2, ·) ∗ Δ^j g)`
  have hsplit : ∀ j : ℕ, ∀ s : ℝ, 0 < s → ∫ x, U s x * iterLaplacian j g x =
      ∫ x, U (s / 2) x * heatSmooth (s / 2) (iterLaplacian j g) x := by
    intro j s hs
    have hs2 : 0 < s / 2 := half_pos hs
    have hk := iterLaplacian_smooth hg hcg j
    rw [integral_mul_heatSmooth_comm hs2 (hUL (s / 2) hs2).aestronglyMeasurable
      (integrable_mul_euclideanHeatKernel_of_memLp (by positivity) hp.le (hUL (s / 2) hs2))
      hk.1.continuous hk.2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [hU, heatSmooth_distribHeatFlow hs2 hs2 hp hf x, add_halves]
  -- the terms `ρ^{(j)}(1)`, `j < k`: split at `1/2` as in (D.22), the derivatives on `Φ(1/2, ·)`
  have hgq : eLpNorm g (ENNReal.ofReal q) volume ≤ 1 :=
    (eLpNorm_foldr_le_integerSobolevNormLp (m := α) hg [] (Nat.zero_le _)).trans hgn
  have hT : ∀ j ∈ Finset.range (n + 1),
      ‖(-1) ^ j / (j ! : ℝ) * ∫ x, U 1 x * iterLaplacian j g x‖ₑ ≤
        ENNReal.ofReal (1 / (j ! : ℝ) * (heatLaplacianConst d j (1 / 2) * Cτ)) * SF := by
    intro j _
    have hsm := iterLaplacian_smooth hg hcg j
    have hc : ‖(-1) ^ j / (j ! : ℝ)‖ₑ = ENNReal.ofReal (1 / (j ! : ℝ)) := by
      rw [Real.enorm_eq_ofReal_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    rw [hsplit j 1 one_pos]
    calc ‖(-1) ^ j / (j ! : ℝ) * ∫ x, U (1 / 2) x * heatSmooth (1 / 2) (iterLaplacian j g) x‖ₑ
        = ‖(-1) ^ j / (j ! : ℝ)‖ₑ *
            ‖∫ x, U (1 / 2) x * heatSmooth (1 / 2) (iterLaplacian j g) x‖ₑ := enorm_mul _ _
      _ ≤ ENNReal.ofReal (1 / (j ! : ℝ)) * (eLpNorm (U (1 / 2)) (ENNReal.ofReal p) volume *
          eLpNorm (heatSmooth (1 / 2) (iterLaplacian j g)) (ENNReal.ofReal q) volume) :=
          mul_le_mul' hc.le (enorm_integral_mul_le_eLpNorm_mul hpq
            (hUL _ (by norm_num)).aestronglyMeasurable
            (memLp_heatSmooth_of_memLp (by norm_num) hq1
              (hsm.1.continuous.memLp_of_hasCompactSupport hsm.2)).1.aestronglyMeasurable)
      _ ≤ ENNReal.ofReal (1 / (j ! : ℝ)) * ((ENNReal.ofReal Cτ * SF) *
            (ENNReal.ofReal (heatLaplacianConst d j (1 / 2)) * 1)) :=
          mul_le_mul' le_rfl (mul_le_mul' hU1
            ((eLpNorm_heatSmooth_iterLaplacian_le hg hcg (by norm_num) hq1 j).trans
              (mul_le_mul' le_rfl hgq)))
      _ = _ := by
          rw [mul_one, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / (j ! : ℝ) by positivity),
            ENNReal.ofReal_mul (hLc j)]
          ring
  -- the remainder `∫_0^1 s^{k-1} ρ^{(k)}(s) ds`
  have hRem : ‖∫ s in (0 : ℝ)..1, (-s) ^ n / (n ! : ℝ) *
      ∫ x, U s x * iterLaplacian (n + 1) g x‖ₑ ≤ ENNReal.ofReal C₃ * SF := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hD : (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (2 * (n + 1) - α) / t) *
        ENNReal.ofReal (heatGradSq (2 * (n + 1)) t g x)) ^ (q / 2)) ^ (1 / q) ≤
        ENNReal.ofReal (C₂ * (d : ℝ) ^ α) := by
      refine (hD2 g _ (isSobolevFamilyLp_of_smooth q α hg hcg)).trans ?_
      calc ENNReal.ofReal C₂ * sobolevSeminormLp α q (fun l => l.foldr coordinateDerivative g)
          ≤ ENNReal.ofReal C₂ * ((d : ℝ≥0∞) ^ α * 1) :=
            mul_le_mul' le_rfl ((sobolevSeminormLp_le_integer hq1.le hg).trans
              (mul_le_mul' le_rfl hgn))
        _ = _ := by
            rw [mul_one, ENNReal.ofReal_mul hC₂, ENNReal.ofReal_pow (Nat.cast_nonneg d),
              ENNReal.ofReal_natCast]
    have hR := lintegral_remainder_heatSquare_le hpq hαn hHUm hHU hg
    calc ∫⁻ s in Ioc (0 : ℝ) 1, ‖(-s) ^ n / (n ! : ℝ) *
          ∫ x, U s x * iterLaplacian (n + 1) g x‖ₑ
        ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1)) *
            (ENNReal.ofReal (s ^ n) * ∫⁻ x, ‖U (s / 2) x‖ₑ *
              ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x))) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hc : ‖(-s) ^ n / (n ! : ℝ)‖ₑ =
              ENNReal.ofReal (s ^ n) * ENNReal.ofReal (1 / (n ! : ℝ)) := by
            rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (pow_nonneg hs.1.le n)]
            congr 1
            rw [abs_div, abs_pow, abs_neg, abs_of_pos hs.1, Nat.abs_cast, mul_one_div]
          rw [enorm_mul, hc, hsplit (n + 1) s hs.1]
          have hin : ‖∫ x, U (s / 2) x * heatSmooth (s / 2) (iterLaplacian (n + 1) g) x‖ₑ ≤
              ENNReal.ofReal ((d : ℝ) ^ (n + 1)) * ∫⁻ x, ‖U (s / 2) x‖ₑ *
                ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
            rw [enorm_mul]
            calc ‖U (s / 2) x‖ₑ * ‖heatSmooth (s / 2) (iterLaplacian (n + 1) g) x‖ₑ
                ≤ ‖U (s / 2) x‖ₑ * (ENNReal.ofReal ((d : ℝ) ^ (n + 1)) *
                    ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x))) := by
                  refine mul_le_mul' le_rfl ?_
                  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
                  exact ENNReal.ofReal_le_ofReal
                    (abs_heatSmooth_iterLaplacian_le hg hcg (half_pos hs.1) (n + 1) x)
              _ = _ := by ring
          calc ENNReal.ofReal (s ^ n) * ENNReal.ofReal (1 / (n ! : ℝ)) *
                ‖∫ x, U (s / 2) x * heatSmooth (s / 2) (iterLaplacian (n + 1) g) x‖ₑ
              ≤ ENNReal.ofReal (s ^ n) * ENNReal.ofReal (1 / (n ! : ℝ)) *
                  (ENNReal.ofReal ((d : ℝ) ^ (n + 1)) * ∫⁻ x, ‖U (s / 2) x‖ₑ *
                    ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x))) :=
                mul_le_mul' le_rfl hin
            _ = _ := by
                rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (n ! : ℝ))]
                ring
      _ = ENNReal.ofReal (1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1)) *
            ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ∫⁻ x, ‖U (s / 2) x‖ₑ *
              ENNReal.ofReal (Real.sqrt (heatGradSq (2 * (n + 1)) (s / 2) g x)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1)) *
            (ENNReal.ofReal (2 ^ (α : ℝ)) ^ (1 / 2 : ℝ) *
              ENNReal.ofReal (2 ^ ((2 * (n + 1) - α : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
              (SF * ENNReal.ofReal (C₂ * (d : ℝ) ^ α))) :=
          mul_le_mul' le_rfl (hR.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hD)))
      _ = ENNReal.ofReal C₃ * SF := by
          have h0 : (0 : ℝ) ≤ 1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1) := by positivity
          have h1 : (0 : ℝ) ≤ 1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1) * (2 ^ (α : ℝ)) ^ (1 / 2 : ℝ) := by
            positivity
          have h2 : (0 : ℝ) ≤ 1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1) * (2 ^ (α : ℝ)) ^ (1 / 2 : ℝ) *
              (2 ^ ((2 * (n + 1) - α : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by positivity
          have eC : ENNReal.ofReal C₃ = ENNReal.ofReal (1 / (n ! : ℝ) * (d : ℝ) ^ (n + 1)) *
              ENNReal.ofReal ((2 ^ (α : ℝ)) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ((2 ^ ((2 * (n + 1) - α : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal (C₂ * (d : ℝ) ^ α) := by
            rw [hC₃_def, ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h0]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), eC]
          ring
  refine (enorm_sub_le).trans ?_
  refine (add_le_add (enorm_sum_le _ _) le_rfl).trans ?_
  refine (add_le_add (Finset.sum_le_sum hT) hRem).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg (by positivity) (mul_nonneg (hLc j) hCτ0)),
    ENNReal.ofReal_add hC₁ hC₃, add_mul, hC₁_def]

/-- The approved statement holds (check). -/
example : propositionD1_integer_lower_statement d := propositionD1_integer_lower

end QSH
