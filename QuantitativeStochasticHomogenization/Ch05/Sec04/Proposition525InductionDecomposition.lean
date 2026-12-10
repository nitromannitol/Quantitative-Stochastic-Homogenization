import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525InductionTiles

/-!
# Proposition 5.25: the decompositions (5.111) and (5.116) into independent blocks

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.25, Steps 2 and 3. The cube `□_{Nρ}(z)` is cut into the `N^d` tiles
`□_ρ(c + ρk)`, `k ∈ {0, …, N-1}^d`; the trimmed tiles `□̃_ρ(c + ρk)` of (5.112) are separated by
more than the range of dependence, so that the normalized trimmed integrals `T_k` at the heat
scale `(Nρ)^{η₁}` are independent; each `T_k` is close to the block of the scale `r₀` at the same
center (`exists_smallCentered_tile`), and the block of the scale `Nρ` is close to
`N^{-d/2} ∑ₖ T_k` by Lemma 5.29 (ii) on the frames removed by the trimming ((5.113)). This is the
`BlockDecomposition` of `Proposition525Induction`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ δ γ α σ θ C₀ : ℝ}

section SmallCenteredSums

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem SmallCentered.congr {X Y : Ω → ℝ} {s θ : ℝ} (h : SmallCentered P X s θ)
    (hXY : ∀ ω, X ω = Y ω) : SmallCentered P Y s θ := by
  have e : X = Y := funext hXY
  subst e
  exact h

/-- **A positive multiple of a small centered error.** -/
theorem SmallCentered.const_mul {X : Ω → ℝ} {s θ c : ℝ} (h : SmallCentered P X s θ)
    (hc : 0 < c) : SmallCentered P (fun ω => c * X ω) s (c * θ) :=
  ⟨h.1.const_mul hc, by simpa only [mul_neg] using h.2.1.const_mul hc,
    by rw [integral_const_mul, h.2.2, mul_zero]⟩

/-- **A finite sum of small centered errors** (`s ≥ 1`). -/
theorem SmallCentered.finset_sum [IsProbabilityMeasure P] {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) {X : ι → Ω → ℝ} {s : ℝ} {θ : ι → ℝ} (hs : 1 ≤ s)
    (h : ∀ i ∈ I, SmallCentered P (X i) s (θ i)) :
    SmallCentered P (fun ω => ∑ i ∈ I, X i ω) s (∑ i ∈ I, θ i) := by
  refine ⟨osBound_finset_sum I hI hs fun i hi => (h i hi).1, ?_, ?_⟩
  · have := osBound_finset_sum I hI hs fun i hi => (h i hi).2.1
    simpa only [Finset.sum_neg_distrib] using this
  · rw [integral_finsetSum I fun i hi =>
      ((h i hi).1.abs_of_neg (h i hi).2.1).integrable_of_abs hs (h i hi).1.1]
    exact Finset.sum_eq_zero fun i hi => (h i hi).2.2

end SmallCenteredSums

/-- The centers of the tiles: `subCubeCenter z (Nρ) N j = c + ρ k(j)` with `c = z - Nρ/2 + ρ/2`
and `k(j) ∈ {0, …, N-1}^d ⊆ ℤ^d`. -/
private theorem subCubeCenter_eq (z : Vec d) {N : ℕ} (hN : 0 < N) (ρ : ℝ) (j : Fin d → Fin N) :
    subCubeCenter z (N * ρ) N j =
      (fun l => z l - N * ρ / 2 + ρ / 2) + ρ • latticeShift (fun l => ((j l : ℕ) : ℤ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  funext l
  simp only [subCubeCenter, Pi.add_apply, Pi.smul_apply, smul_eq_mul, latticeShift,
    Int.cast_natCast]
  rw [mul_div_cancel_left₀ ρ hN0]
  ring

/-- `(Nρ)^{-d/2} = (N^d)^{-1/2} ρ^{-d/2}`. -/
private lemma mul_rpow_neg_half {N ρ : ℝ} (hN : 0 < N) (hρ : 0 < ρ) :
    (N * ρ) ^ (-(d : ℝ) / 2) = (Real.sqrt (N ^ d))⁻¹ * ρ ^ (-(d : ℝ) / 2) := by
  rw [Real.mul_rpow hN.le hρ.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN.le,
    show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hN.le]

/-- **The decomposition of (5.111) and (5.116)**: with `t = (Nρ)^{η}` and the conditions of
`exists_smallCentered_tile`, the block of the scale `Nρ` has a `BlockDecomposition` into `N^d`
independent blocks close to the blocks of the scale `r₀`, with the error
`(n + 1) K (N^{d/2} ρ^{-(1-β_A)/2} + ρ^{-(1-β_B)/2} + r₀^{-ε} + (ρ - r₀)/r₀)`. -/
theorem exists_blockDecomposition_comboBlock {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {βA βB b : ℝ} (hβA0 : 0 ≤ βA) (hβA1 : βA ≤ 1) (hβB0 : 0 ≤ βB)
    (hβB1 : βB ≤ 1) (hb : η ≤ b) (hb1 : b < 1) {C' : ℝ}
    (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d), (∀ k, |c k| ≤ 1) →
      (∀ k, euclideanNorm (p k) < 1) → (∀ k, euclideanNorm (q k) < 1) →
      ∀ (r₀ ρ : ℝ) (N : ℕ), 1 ≤ N → 1 ≤ r₀ → 2 ≤ r₀ ^ η → r₀ ^ η ≤ (N * ρ) ^ η →
      (N * ρ) ^ η ≤ r₀ ^ b → r₀ ≤ ρ →
      ρ ^ (βA * η) ≤ (N * ρ) ^ η → (N * ρ) ^ η ≤ ρ ^ (βA / (1 + δ)) →
      2 * trimWidth δ ((N * ρ) ^ η) ≤ ρ ^ βA →
      ρ ^ (βB * η) ≤ (N * ρ) ^ η → (N * ρ) ^ η ≤ ρ ^ (βB / (1 + δ)) → ρ - r₀ ≤ ρ ^ βB →
      ∀ z : Vec d, BlockDecomposition P (comboBlock P W η c p q) (N ^ d) s
        ((n + 1) * K * (Real.sqrt ((N : ℝ) ^ d) * ρ ^ (-((1 - βA) / 2)) +
          ρ ^ (-((1 - βB) / 2)) + r₀ ^ (-ε) + (ρ - r₀) / r₀)) (N * ρ) r₀ z := by
  obtain ⟨K, ε, hK, hε, hT⟩ := exists_smallCentered_tile hd hΛ hw hβA0 hβA1 hβB0 hβB1 hb hb1 hc
  obtain ⟨CA, hCA, hA⟩ := exists_smallCentered_comboIntegral_frame hd hΛ hw hβA0 hβA1 hc
  refine ⟨K + CA, ε, by positivity, hε, fun P hP W hW n c p q hc1 hp hq r₀ ρ N hN hr₀ hr₀2 ht1
    ht2 hρ hA1 hA2 hA3 hB1 hB2 hB3 z => ?_⟩
  have := hP.1
  obtain ⟨-, -, -, hσ', -, hθ', -, hC₀', -⟩ := hc
  have hs1 : 1 < s := hw.1
  have hΛ0 : 0 ≤ Λ := by linarith
  have hr₀0 : 0 < r₀ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : 1 ≤ ρ := by linarith
  have hNpos : 0 < N := hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR0 : 0 < (N : ℝ) * ρ := mul_pos hN0 hρ0
  have hne : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  obtain ⟨t, htdef⟩ : ∃ t, t = ((N : ℝ) * ρ) ^ η := ⟨_, rfl⟩
  rw [← htdef] at ht1 ht2 hA1 hA2 hA3 hB1 hB2
  have ht : 2 ≤ t := hr₀2.trans ht1
  have hρ' : 0 ≤ localizationOuterRadius δ t := Real.rpow_nonneg (by linarith) _
  have htw : 0 ≤ trimWidth δ t := by rw [trimWidth]; linarith
  -- the tiles
  let e : Fin (N ^ d) ≃ (Fin d → Fin N) := finFunctionFinEquiv.symm
  let k : (Fin d → Fin N) → LatticeIndex d := fun j l => ((j l : ℕ) : ℤ)
  have hk : Function.Injective k := by
    intro j j' h
    funext l
    have h2 : ((j l : ℕ) : ℤ) = ((j' l : ℕ) : ℤ) := congrFun h l
    exact Fin.ext (by exact_mod_cast h2)
  let c0 : Vec d := fun l => z l - N * ρ / 2 + ρ / 2
  let ctr : (Fin d → Fin N) → Vec d := fun j => c0 + ρ • latticeShift (k j)
  let T : Fin (N ^ d) → CoefficientField d Λ → ℝ := fun i a =>
    ρ ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (trimmedCube (ctr (e i)) ρ (trimWidth δ t)) a
  have hCI : ∀ S, MeasurableSet S → Measurable (comboIntegral P W t c p q S) :=
    fun S hS => measurable_comboIntegral hΛ0 hσ' hθ' hC₀' W P t c p q hS
  have hsq : 1 ≤ Real.sqrt ((N : ℝ) ^ d) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_pow₀ hN1)
  have hx := Real.rpow_nonneg hρ0.le (-((1 - βA) / 2))
  have hy := Real.rpow_nonneg hρ0.le (-((1 - βB) / 2))
  have hu : 0 ≤ (ρ - r₀) / r₀ := div_nonneg (by linarith) hr₀0.le
  have hv := (Real.rpow_pos_of_pos hr₀0 (-ε)).le
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  refine ⟨T, fun i => ctr (e i), ?_, fun i => (hCI _ (measurableSet_trimmedCube _ _ _)).const_mul _,
    fun i => ?_, ?_⟩
  · -- independence of the trimmed tiles
    refine iIndepFun_of_localSigma hP (U := fun i => euclideanThickening
      (localizationOuterRadius δ t) (trimmedCube (ctr (e i)) ρ (trimWidth δ t)))
      (fun _ => measurableSet_euclideanThickening _ _) (fun i i' hii => ?_) fun i => ?_
    · exact separatedByUnit_trimmedCube (c := c0) hρ0.le hρ' (hk.ne (e.injective.ne hii))
    · exact (measurable_comboIntegral_localSigma hΛ0 hσ' hθ' hC₀' W P t c p q
        (measurableSet_trimmedCube _ _ _)).const_mul _
  · -- each tile is close to the block of the scale `r₀`
    refine (hT P hP W hW c p q hc1 hp hq r₀ ρ t hr₀ hr₀2 ht1 ht2 hρ hA1 hA2 hA3 hB1 hB2 hB3
      (ctr (e i))).mono ?_
    have h1 : ρ ^ (-((1 - βA) / 2)) ≤ Real.sqrt ((N : ℝ) ^ d) * ρ ^ (-((1 - βA) / 2)) :=
      le_mul_of_one_le_left hx hsq
    have h2 : 0 ≤ Real.sqrt ((N : ℝ) ^ d) * ρ ^ (-((1 - βA) / 2)) + ρ ^ (-((1 - βB) / 2)) +
        r₀ ^ (-ε) + (ρ - r₀) / r₀ := by
      have := mul_nonneg (Real.sqrt_nonneg ((N : ℝ) ^ d)) hx
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hn hK.le)
    have h4 := mul_nonneg (mul_nonneg hn hCA.le) h2
    linarith
  · -- the block of the scale `Nρ` is close to `N^{-d/2} ∑ T`
    have hAj : ∀ j : Fin d → Fin N, SmallCentered P (fun a => ρ ^ (-(d : ℝ) / 2) *
        comboIntegral P W t c p q (cube (ctr j) ρ \ trimmedCube (ctr j) ρ (trimWidth δ t)) a) s
        ((n + 1) * CA * ρ ^ (-((1 - βA) / 2))) := fun j =>
      hA P hP W hW c p q hc1 hp hq ρ t hρ1 ht hA1 hA2 (ctr j) _ (measurableSet_trimmedCube _ _ _)
        (cube_subset_cube_of_le _ (by linarith))
    have hsum := (SmallCentered.finset_sum Finset.univ Finset.univ_nonempty hs1.le
      fun j _ => hAj j).const_mul (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity :
        (0 : ℝ) < (N : ℝ) ^ d)))
    refine (hsum.mono ?_).congr fun a => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
      have hm : ((N ^ d : ℕ) : ℝ) = Real.sqrt ((N : ℝ) ^ d) * Real.sqrt ((N : ℝ) ^ d) := by
        rw [Real.mul_self_sqrt (by positivity)]
        push_cast
        ring
      have hsm : Real.sqrt ((N : ℝ) ^ d) ≠ 0 := by positivity
      rw [hm, mul_assoc (Real.sqrt _) (Real.sqrt _), inv_mul_cancel_left₀ hsm]
      have h2 : 0 ≤ ρ ^ (-((1 - βB) / 2)) + r₀ ^ (-ε) + (ρ - r₀) / r₀ := by linarith
      have h3 := mul_nonneg (mul_nonneg hn hK.le)
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg ((N : ℝ) ^ d)) hx) h2)
      have h4 := mul_nonneg (mul_nonneg hn hCA.le) h2
      linarith
    · -- the algebra of the decomposition
      have htile : comboIntegral P W t c p q (cube z (N * ρ)) a =
          ∑ j, comboIntegral P W t c p q (cube (ctr j) ρ) a := by
        unfold comboIntegral
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun kk _ => ?_
        rw [← Finset.mul_sum, setIntegral_cube_eq_sum_subCube z hR0 hNpos
          (integrableOn_centeredJ1 hΛ0 hσ' hθ' hC₀' W P t (p kk) (q kk) a
            (volume_cube_lt_top z _))]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [subCubeCenter_eq z hNpos ρ j, mul_div_cancel_left₀ ρ hN0.ne']
      have hsplit : ∑ j, comboIntegral P W t c p q (cube (ctr j) ρ) a =
          ∑ j, comboIntegral P W t c p q (trimmedCube (ctr j) ρ (trimWidth δ t)) a +
          ∑ j, comboIntegral P W t c p q (cube (ctr j) ρ \
            trimmedCube (ctr j) ρ (trimWidth δ t)) a := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => comboIntegral_eq_add_diff hΛ0 hσ' hθ' hC₀' W P t c
          p q (measurableSet_cube _ _) (measurableSet_trimmedCube _ _ _)
          (trimmedCube_subset_cube _ htw) (volume_cube_lt_top _ _) a
      have hT' : ∑ i, T i a =
          ∑ j, ρ ^ (-(d : ℝ) / 2) *
            comboIntegral P W t c p q (trimmedCube (ctr j) ρ (trimWidth δ t)) a :=
        e.sum_comp fun j => ρ ^ (-(d : ℝ) / 2) *
          comboIntegral P W t c p q (trimmedCube (ctr j) ρ (trimWidth δ t)) a
      show _ = comboBlock P W η c p q (N * ρ) z a - (Real.sqrt ((N ^ d : ℕ) : ℝ))⁻¹ * ∑ i, T i a
      simp only [comboBlock]
      rw [← htdef, htile, hsplit, hT', mul_rpow_neg_half hN0 hρ0, ← Finset.mul_sum,
        ← Finset.mul_sum]
      push_cast
      ring

end QSH
