import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Law

/-!
# Proposition 5.21: the gradient GFF on `L²`

Armstrong–Kuusi–Mourrat, Section 5.2, Definition 5.8 and Proposition 5.21. From a gradient GFF law
on smooth tests (`IsGradientGFFLaw`), the family `W(F)`, `F ∈ L²(ℝ^d; ℝ^d)`, is the almost sure
and `L²(P)` limit of `∇Ψ(φ_n)` along smooth approximants `φ_n → F` with `‖φ_n − F‖₂ ≤ 2^{-n}`:
`E[∇Ψ(g)²] = ∫ P_ā g · Q P_ā g ≤ |Q| ∫ |g|²` by (5.47).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## Square integrals -/

theorem eLpNorm_two_eq_sqrt_integral_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → ℝ} (hu : MemLp u 2 μ) :
    eLpNorm u 2 μ = ENNReal.ofReal (Real.sqrt (∫ ω, u ω ^ 2 ∂μ)) := by
  rw [hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

/-- `eLpNorm u ≤ β` gives `∫ u² ≤ β²`. -/
theorem integral_sq_le_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → ℝ} (hu : MemLp u 2 μ) {β : ℝ} (hβ : 0 ≤ β)
    (h : eLpNorm u 2 μ ≤ ENNReal.ofReal β) : ∫ ω, u ω ^ 2 ∂μ ≤ β ^ 2 := by
  rw [eLpNorm_two_eq_sqrt_integral_sq_of_memLp hu, ENNReal.ofReal_le_ofReal_iff hβ] at h
  have h0 : 0 ≤ ∫ ω, u ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  calc ∫ ω, u ω ^ 2 ∂μ = Real.sqrt (∫ ω, u ω ^ 2 ∂μ) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ β ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- **Geometric Cauchy bounds** on any measure space (as `eLpNorm_sub_lt_of_integral_sq_le`). -/
theorem eLpNorm_sub_lt_of_integral_sq_le' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} (hF : ∀ n, MemLp (F n) 2 μ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ N n m, N ≤ n → N ≤ m → ∫ x, (F n x - F m x) ^ 2 ∂μ ≤ c * (1 / 4 : ℝ) ^ N) :
    (∑' N, ENNReal.ofReal ((Real.sqrt c + 1) * (1 / 2 : ℝ) ^ N) ≠ ⊤) ∧
    ∀ N n m, N ≤ n → N ≤ m →
      eLpNorm (F n - F m) 2 μ < ENNReal.ofReal ((Real.sqrt c + 1) * (1 / 2 : ℝ) ^ N) := by
  refine ⟨?_, fun N n m hn hm => ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    exact ENNReal.ofReal_ne_top
  · have hmem : MemLp (F n - F m) 2 μ := (hF n).sub (hF m)
    rw [eLpNorm_two_eq_sqrt_integral_sq_of_memLp hmem]
    have hq : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have e4 : c * (1 / 4 : ℝ) ^ N = (Real.sqrt c * (1 / 2 : ℝ) ^ N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc, ← pow_mul, mul_comm N 2, pow_mul]
      norm_num
    have h1 : Real.sqrt (∫ x, (F n - F m) x ^ 2 ∂μ) ≤ Real.sqrt c * (1 / 2 : ℝ) ^ N := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt c * (1 / 2 : ℝ) ^ N), ← e4]
      exact Real.sqrt_le_sqrt (h N n m hn hm)
    nlinarith

/-- **An almost sure limit of variables with vanishing `L²` norms vanishes** (Fatou). -/
theorem ae_eq_zero_of_tendsto_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ} {Z₀ : Ω → ℝ} (hZ : ∀ n, MemLp (Z n) 2 μ) {b : ℕ → ℝ}
    (hb : ∀ n, ∫ ω, Z n ω ^ 2 ∂μ ≤ b n) (hb0 : Tendsto b atTop (𝓝 0))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (Z₀ ω))) : Z₀ =ᵐ[μ] 0 := by
  have hZ₀ : AEStronglyMeasurable Z₀ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hZ n).aestronglyMeasurable) hlim
  have hF := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun n => (hZ n).aestronglyMeasurable)
    Z₀ hZ₀ hlim
  have ht : Tendsto (fun n => eLpNorm (Z n) 2 μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (max (b n) 0))) atTop (𝓝 0) := by
      have hc : Continuous fun t : ℝ => ENNReal.ofReal (Real.sqrt (max t 0)) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_id.max
          continuous_const))
      simpa [Function.comp_def] using (hc.tendsto 0).comp hb0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun n => ?_
    rw [eLpNorm_two_eq_sqrt_integral_sq_of_memLp (hZ n)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ((hb n).trans (le_max_left _ _)))
  rw [ht.liminf_eq, nonpos_iff_eq_zero] at hF
  exact (eLpNorm_eq_zero_iff two_ne_zero).1 hF

/-! ## Second moments of the pairings -/

theorem dot_mulVec_eq_sum_mul_mul (Q : Mat d) (ξ : Vec d) :
    dot ξ (Q.mulVec ξ) = ∑ i, ∑ k, ξ i * Q i k * ξ k := by
  simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem dot_mulVec_nonneg {Q : Mat d} (hQ : Q.PosSemidef) (ξ : Vec d) :
    0 ≤ dot ξ (Q.mulVec ξ) := by
  have h := hQ.dotProduct_mulVec_nonneg ξ
  simpa [dot, dotProduct] using h

/-- The variance `∫ G · QG` of an `L²` field is finite. -/
theorem integrable_dot_mulVec_of_components (Q : Mat d) {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 volume) :
    Integrable fun x => dot (G x) (Q.mulVec (G x)) := by
  have e : (fun x => dot (G x) (Q.mulVec (G x))) =
      fun x => ∑ i, ∑ k, Q i k * (G x i * G x k) := funext fun x => by
    rw [dot_mulVec_eq_sum_mul_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    (by simpa [Pi.mul_def] using (hG i).integrable_mul (hG k) :
      Integrable fun x => G x i * G x k).const_mul _

section Moments

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

include hd hsym ha in
/-- **(5.47) in the variance**: `∫ P_ā f · Q P_ā f ≤ |Q| ∫ |f|²`. -/
theorem integral_dot_mulVec_gradient_le (Q : Mat d) (f : Fin d → NoiseTest d) :
    ∫ x, dot (gradient (constantCoefficientPotential a fun y k => f k y) x)
      (Q.mulVec (gradient (constantCoefficientPotential a fun y k => f k y) x)) ≤
      matrixSize Q * ∫ y, ∑ i, f i y ^ 2 := by
  set G := gradient (constantCoefficientPotential a fun y k => f k y) with hGdef
  have hG := memLp_gradient_constantCoefficientPotential hd hsym ha (contDiff_testField f)
    (hasCompactSupport_testField f)
  have hGi : ∀ i, MemLp (fun x => G x i) 2 volume := fun i => memLp_pi_iff.1 hG i
  have hsq : Integrable fun x => ∑ i, G x i ^ 2 :=
    integrable_finsetSum _ fun i _ => (hGi i).integrable_sq
  have h47 := integral_euclideanSq_gradient_constantCoefficientPotential_le hd hsym ha
    (contDiff_testField f) (hasCompactSupport_testField f)
  have e1 : ∀ x, euclideanSq (G x) = ∑ i, G x i ^ 2 := fun x => by
    simp [euclideanSq, dot, sq]
  have e2 : ∀ y, euclideanSq ((fun y (k : Fin d) => f k y) y) = ∑ i, f i y ^ 2 := fun y => by
    simp [euclideanSq, dot, sq]
  rw [← hGdef] at h47
  simp only [e1, e2] at h47
  have hQ0 : 0 ≤ matrixSize Q := Real.sqrt_nonneg _
  calc ∫ x, dot (G x) (Q.mulVec (G x)) ≤ ∫ x, matrixSize Q * ∑ i, G x i ^ 2 :=
        integral_mono (integrable_dot_mulVec_of_components Q hGi) (hsq.const_mul _) fun x => by
          rw [dot_mulVec_eq_sum_mul_mul]
          exact sum_mul_mul_le_matrixSize_mul Q (G x)
    _ = matrixSize Q * ∫ x, ∑ i, G x i ^ 2 := integral_const_mul _ _
    _ ≤ matrixSize Q * ∫ y, ∑ i, f i y ^ 2 := mul_le_mul_of_nonneg_left h47 hQ0

include hd hsym ha in
/-- **The second moment of `∇Ψ(f)`** under a gradient GFF law: `E[∇Ψ(f)²] ≤ |Q| ∫ |f|²`. -/
theorem IsGradientGFFLaw.memLp_and_integral_sq_le {Q : Mat d} (hQ : Q.PosSemidef)
    {μ : Measure (VecNoiseSample d)} (hμ : IsGradientGFFLaw a Q μ) (f : Fin d → NoiseTest d) :
    MemLp (fun s => vecPairing s f) 2 μ ∧
      ∫ s, vecPairing s f ^ 2 ∂μ ≤ matrixSize Q * ∫ y, ∑ i, f i y ^ 2 := by
  have := hμ.1
  have hm := measurable_vecPairing f
  have hlaw := hμ.2 f
  set v := ∫ x, dot (gradient (constantCoefficientPotential a fun y k => f k y) x)
    (Q.mulVec (gradient (constantCoefficientPotential a fun y k => f k y) x)) with hv
  have hv0 : 0 ≤ v := integral_nonneg fun x => dot_mulVec_nonneg hQ _
  have hmem : MemLp id 2 (μ.map fun s => vecPairing s f) := by
    rw [hlaw]
    exact memLp_id_gaussianReal' 2 (by norm_num)
  refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).1 hmem, ?_⟩
  have h2 : ∫ s, vecPairing s f ^ 2 ∂μ = v := by
    have e := integral_map (μ := μ) hm.aemeasurable (f := fun x : ℝ => x ^ 2)
      (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
    rw [← e, hlaw]
    have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v.toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])]
      at hvar
    simp only [id] at hvar
    rw [hvar, Real.coe_toNNReal _ hv0]
  rw [h2]
  exact integral_dot_mulVec_gradient_le hd hsym ha Q f

end Moments

/-! ## Smooth approximants of `L²` fields -/

/-- A smooth compactly supported function as a test. -/
def noiseTestOf (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    NoiseTest d where
  toFun := φ
  contDiff' := hφ
  hasCompactSupport' := hc
  tsupport_subset' := by simp

theorem exists_noiseTest_eLpNorm_sub_le {g : Vec d → ℝ} (hg : MemLp g 2 volume) {ε : ℝ}
    (hε : 0 < ε) : ∃ φ : NoiseTest d, eLpNorm (fun x => φ x - g x) 2 volume ≤ ENNReal.ofReal ε := by
  have h : ∃ φ : Vec d → ℝ, HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      eLpNorm (g - φ) 2 volume ≤ ENNReal.ofReal ε :=
    hg.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hε
  obtain ⟨φ, hc, hs, hle⟩ := h
  refine ⟨noiseTestOf φ hs hc, ?_⟩
  have e : (fun x => noiseTestOf φ hs hc x - g x) = φ - g := rfl
  rw [e, eLpNorm_sub_comm]
  exact hle

/-- The components of an `L²(ℝ^d; ℝ^d)` field are in `L²`. -/
theorem memLp_lp_apply (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (i : Fin d) : MemLp (fun x => (F x).ofLp i) 2 volume :=
  (Lp.memLp F).of_le (((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable F))) (Eventually.of_forall fun x => PiLp.norm_apply_le (F x) i)

/-- **Fast smooth approximants** `‖φ_n − F‖₂ ≤ 2^{-n}`, componentwise. -/
def lpApprox (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (n : ℕ) :
    Fin d → NoiseTest d := fun i =>
  Classical.choose (exists_noiseTest_eLpNorm_sub_le (memLp_lp_apply F i)
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n))

theorem eLpNorm_lpApprox_sub_le (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (n : ℕ) (i : Fin d) :
    eLpNorm (fun x => lpApprox F n i x - (F x).ofLp i) 2 volume ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
  Classical.choose_spec (exists_noiseTest_eLpNorm_sub_le (memLp_lp_apply F i)
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n))

/-- `∫ |φ_n − φ_m|² ≤ 4 d 4^{-N}` for `n, m ≥ N`. -/
theorem integral_sum_sq_lpApprox_sub_le
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) {N n m : ℕ} (hn : N ≤ n)
    (hm : N ≤ m) :
    ∫ y, ∑ i, (lpApprox F n - lpApprox F m) i y ^ 2 ≤ (4 * d) * (1 / 4 : ℝ) ^ N := by
  have hhalf : ∀ {k : ℕ}, N ≤ k → (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N := fun h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hcomp : ∀ i, ∫ y, (lpApprox F n - lpApprox F m) i y ^ 2 ≤ 4 * (1 / 4 : ℝ) ^ N := by
    intro i
    have hmem : MemLp (fun y => (lpApprox F n - lpApprox F m) i y) 2 volume :=
      memLp_noiseTest _
    have e : (fun y => (lpApprox F n - lpApprox F m) i y) =
        (fun x => lpApprox F n i x - (F x).ofLp i) -
          (fun x => lpApprox F m i x - (F x).ofLp i) := by
      funext x
      simp
    have he : eLpNorm (fun y => (lpApprox F n - lpApprox F m) i y) 2 volume ≤
        ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := by
      rw [e]
      refine (eLpNorm_sub_le (by norm_num)).trans ?_
      have h1 := (eLpNorm_lpApprox_sub_le F n i).trans (ENNReal.ofReal_le_ofReal (hhalf hn))
      have h2 := (eLpNorm_lpApprox_sub_le F m i).trans (ENNReal.ofReal_le_ofReal (hhalf hm))
      calc _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) + ENNReal.ofReal ((1 / 2 : ℝ) ^ N) :=
            add_le_add h1 h2
        _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    have := integral_sq_le_of_eLpNorm_le hmem (by positivity) he
    calc _ ≤ (2 * (1 / 2 : ℝ) ^ N) ^ 2 := this
      _ = 4 * (1 / 4 : ℝ) ^ N := by
          rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul]
          norm_num
  rw [integral_finsetSum _ fun i _ => (memLp_noiseTest _).integrable_sq]
  calc _ ≤ ∑ _i : Fin d, 4 * (1 / 4 : ℝ) ^ N := Finset.sum_le_sum fun i _ => hcomp i
    _ = (4 * d) * (1 / 4 : ℝ) ^ N := by simp; ring

/-! ## The family `W(F)`, `F ∈ L²` -/

/-- `W(F) = lim_n ∇Ψ(φ_n)` along the fast approximants. -/
def gffLimit (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (s : VecNoiseSample d) : ℝ :=
  limUnder atTop fun n => vecPairing s (lpApprox F n)

theorem measurable_gffLimit (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    Measurable (gffLimit F) :=
  (StronglyMeasurable.limUnder fun n =>
    (measurable_vecPairing (lpApprox F n)).stronglyMeasurable).measurable

section Limits

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

include hd hsym ha in
/-- **`∇Ψ(φ_n) → W(F)` almost surely and in `L²(P)`.** -/
theorem IsGradientGFFLaw.tendsto_gffLimit {Q : Mat d} (hQ : Q.PosSemidef)
    {μ : Measure (VecNoiseSample d)} (hμ : IsGradientGFFLaw a Q μ)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    (∀ᵐ s ∂μ, Tendsto (fun n => vecPairing s (lpApprox F n)) atTop (𝓝 (gffLimit F s))) ∧
      Tendsto (fun n => eLpNorm ((fun s => vecPairing s (lpApprox F n)) - gffLimit F) 2 μ)
        atTop (𝓝 0) := by
  set Y : ℕ → VecNoiseSample d → ℝ := fun n s => vecPairing s (lpApprox F n) with hYdef
  have hY : ∀ n, MemLp (Y n) 2 μ := fun n =>
    (hμ.memLp_and_integral_sq_le hd hsym ha hQ _).1
  have hQ0 : 0 ≤ matrixSize Q := Real.sqrt_nonneg _
  have hcau : ∀ N n m, N ≤ n → N ≤ m →
      ∫ s, (Y n s - Y m s) ^ 2 ∂μ ≤ (matrixSize Q * (4 * d)) * (1 / 4 : ℝ) ^ N := by
    intro N n m hn hm
    have e : (fun s => (Y n s - Y m s) ^ 2) =
        fun s => vecPairing s (lpApprox F n - lpApprox F m) ^ 2 := funext fun s => by
      rw [vecPairing_sub]
    rw [e, mul_assoc]
    exact (hμ.memLp_and_integral_sq_le hd hsym ha hQ _).2.trans
      (mul_le_mul_of_nonneg_left (integral_sum_sq_lpApprox_sub_le F hn hm) hQ0)
  obtain ⟨hB, hB'⟩ := eLpNorm_sub_lt_of_integral_sq_le' hY (by positivity) hcau
  have hex := Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (hY n).aestronglyMeasurable) one_le_two
    hB hB'
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun n => Y n s) atTop (𝓝 (gffLimit F s)) :=
    hex.mono fun s ⟨l, hl⟩ => tendsto_nhds_limUnder ⟨l, hl⟩
  exact ⟨hlim, Lp.cauchy_tendsto_of_tendsto (fun n => (hY n).aestronglyMeasurable) _ hB hB'
    hlim⟩

omit hd hsym ha in
theorem integral_sum_sq_le_of_eLpNorm_le {h : Fin d → NoiseTest d} {β : ℝ} (hβ : 0 ≤ β)
    (H : ∀ i, eLpNorm (h i : Vec d → ℝ) 2 volume ≤ ENNReal.ofReal β) :
    ∫ y, ∑ i, h i y ^ 2 ≤ d * β ^ 2 := by
  rw [integral_finsetSum _ fun i _ => (memLp_noiseTest _).integrable_sq]
  calc _ ≤ ∑ _i : Fin d, β ^ 2 := Finset.sum_le_sum fun i _ =>
        integral_sq_le_of_eLpNorm_le (memLp_noiseTest _) hβ (H i)
    _ = d * β ^ 2 := by simp

omit hd hsym ha in
theorem tendsto_const_mul_sq_half_pow (c : ℝ) :
    Tendsto (fun n : ℕ => c * ((1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).pow 2).const_mul c
  simpa using h

include hd hsym ha in
/-- **Agreement with the pairing on smooth tests**: `W(F) = ∇Ψ(f)` almost surely when `F` is the
`L²` class of `f`. -/
theorem IsGradientGFFLaw.gffLimit_ae_eq {Q : Mat d} (hQ : Q.PosSemidef)
    {μ : Measure (VecNoiseSample d)} (hμ : IsGradientGFFLaw a Q μ) (f : Fin d → NoiseTest d)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hF : ∀ᵐ x ∂volume, ∀ i, (F x).ofLp i = f i x) :
    gffLimit F =ᵐ[μ] fun s => vecPairing s f := by
  set Z : ℕ → VecNoiseSample d → ℝ := fun n s => vecPairing s (lpApprox F n - f)
  have hZ : ∀ n, MemLp (Z n) 2 μ := fun n => (hμ.memLp_and_integral_sq_le hd hsym ha hQ _).1
  have hQ0 : 0 ≤ matrixSize Q := Real.sqrt_nonneg _
  have hb : ∀ n, ∫ s, Z n s ^ 2 ∂μ ≤ (matrixSize Q * d) * ((1 / 2 : ℝ) ^ n) ^ 2 := fun n => by
    refine (hμ.memLp_and_integral_sq_le hd hsym ha hQ _).2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (integral_sum_sq_le_of_eLpNorm_le (by positivity)
      fun i => ?_) hQ0
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (eLpNorm_lpApprox_sub_le F n i)
    filter_upwards [hF] with x hx
    simp [hx i]
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun n => Z n s) atTop
      (𝓝 ((gffLimit F - fun s => vecPairing s f) s)) := by
    filter_upwards [(hμ.tendsto_gffLimit hd hsym ha hQ F).1] with s hs
    simp only [Z, vecPairing_sub, Pi.sub_apply]
    exact hs.sub_const _
  have h0 := ae_eq_zero_of_tendsto_of_integral_sq_le hZ hb (tendsto_const_mul_sq_half_pow _) hlim
  filter_upwards [h0] with s hs
  simpa [sub_eq_zero] using hs

include hd hsym ha in
/-- **`W` is linear almost surely**: `W(cF + G) = c W(F) + W(G)`. -/
theorem IsGradientGFFLaw.gffLimit_smul_add {Q : Mat d} (hQ : Q.PosSemidef)
    {μ : Measure (VecNoiseSample d)} (hμ : IsGradientGFFLaw a Q μ) (c : ℝ)
    (F G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    gffLimit (c • F + G) =ᵐ[μ] c • gffLimit F + gffLimit G := by
  set h : ℕ → Fin d → NoiseTest d := fun n =>
    lpApprox (c • F + G) n - c • lpApprox F n - lpApprox G n
  set Z : ℕ → VecNoiseSample d → ℝ := fun n s => vecPairing s (h n)
  have hZ : ∀ n, MemLp (Z n) 2 μ := fun n => (hμ.memLp_and_integral_sq_le hd hsym ha hQ _).1
  have hQ0 : 0 ≤ matrixSize Q := Real.sqrt_nonneg _
  have hcomb : ∀ᵐ x ∂volume, ∀ i, ((c • F + G) x).ofLp i = c * (F x).ofLp i + (G x).ofLp i := by
    filter_upwards [Lp.coeFn_add (c • F) G, Lp.coeFn_smul c F] with x h1 h2 i
    rw [h1, Pi.add_apply, h2, Pi.smul_apply]
    simp
  have hcomp : ∀ n i, eLpNorm (h n i : Vec d → ℝ) 2 volume ≤
      ENNReal.ofReal ((2 + |c|) * (1 / 2 : ℝ) ^ n) := fun n i => by
    set A : Vec d → ℝ := fun x => lpApprox (c • F + G) n i x - ((c • F + G) x).ofLp i
    set B : Vec d → ℝ := fun x => lpApprox F n i x - (F x).ofLp i
    set C : Vec d → ℝ := fun x => lpApprox G n i x - (G x).ofLp i
    have hA := eLpNorm_lpApprox_sub_le (c • F + G) n i
    have hB := eLpNorm_lpApprox_sub_le F n i
    have hC := eLpNorm_lpApprox_sub_le G n i
    have e : (h n i : Vec d → ℝ) =ᵐ[volume] A - c • B - C := by
      filter_upwards [hcomb] with x hx
      simp only [h, A, B, C, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx i]
      simp
      ring
    rw [eLpNorm_congr_ae e]
    calc eLpNorm (A - c • B - C) 2 volume ≤ eLpNorm (A - c • B) 2 volume + eLpNorm C 2 volume :=
          eLpNorm_sub_le one_le_two
      _ ≤ eLpNorm A 2 volume + eLpNorm (c • B) 2 volume + eLpNorm C 2 volume :=
          add_le_add_left (eLpNorm_sub_le one_le_two) _
      _ = eLpNorm A 2 volume + ENNReal.ofReal |c| * eLpNorm B 2 volume + eLpNorm C 2 volume := by
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) + ENNReal.ofReal |c| * ENNReal.ofReal ((1 / 2 : ℝ) ^ n)
            + ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by gcongr
      _ = ENNReal.ofReal ((2 + |c|) * (1 / 2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_mul (abs_nonneg c), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hb : ∀ n, ∫ s, Z n s ^ 2 ∂μ ≤ (matrixSize Q * d * (2 + |c|) ^ 2) *
      ((1 / 2 : ℝ) ^ n) ^ 2 := fun n => by
    refine (hμ.memLp_and_integral_sq_le hd hsym ha hQ _).2.trans ?_
    have := integral_sum_sq_le_of_eLpNorm_le (by positivity) (hcomp n)
    calc matrixSize Q * ∫ y, ∑ i, h n i y ^ 2
        ≤ matrixSize Q * (d * ((2 + |c|) * (1 / 2 : ℝ) ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_left this hQ0
      _ = _ := by ring
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun n => Z n s) atTop
      (𝓝 ((gffLimit (c • F + G) - (c • gffLimit F + gffLimit G)) s)) := by
    filter_upwards [(hμ.tendsto_gffLimit hd hsym ha hQ (c • F + G)).1,
      (hμ.tendsto_gffLimit hd hsym ha hQ F).1, (hμ.tendsto_gffLimit hd hsym ha hQ G).1]
      with s h1 h2 h3
    simp only [Z, h, vecPairing_sub, vecPairing_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have := (h1.sub (h2.const_mul c)).sub h3
    convert this using 2
    ring
  have h0 := ae_eq_zero_of_tendsto_of_integral_sq_le hZ hb (tendsto_const_mul_sq_half_pow _) hlim
  filter_upwards [h0] with s hs
  simpa [sub_eq_zero] using hs

include hd hsym ha in
/-- **The law of `W(F)`** (Definition 5.8): the centred Gaussian of variance `∫ P_ā F · Q P_ā F`,
`P_ā F` the projection of `exists_isHelmholtzProjection_of_memLp`; the variances of `∇Ψ(φ_n)`
converge since `‖P_ā φ_n − P_ā F‖₂ ≤ ‖φ_n − F‖₂` ((5.47) on `L²` and uniqueness). -/
theorem IsGradientGFFLaw.map_gffLimit {Q : Mat d} (hQ : Q.PosSemidef)
    {μ : Measure (VecNoiseSample d)} (hμ : IsGradientGFFLaw a Q μ)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    ∃ G : Vec d → Vec d, IsHelmholtzProjection a (fun x => (F x).ofLp) G ∧
      μ.map (gffLimit F) = gaussianReal 0 (∫ x, dot (G x) (Q.mulVec (G x))).toNNReal := by
  have := hμ.1
  set fF : Vec d → Vec d := fun x => (F x).ofLp with hfF
  have hfFi : ∀ i, MemLp (fun x => fF x i) 2 volume := memLp_lp_apply F
  have hfFL : MemLp fF 2 volume := memLp_pi_iff.2 hfFi
  obtain ⟨G, hG, -⟩ := exists_isHelmholtzProjection_of_memLp hd hsym ha hfFL
  refine ⟨G, hG, ?_⟩
  obtain ⟨_, _, hGL, _⟩ := id hG
  have hGi : ∀ i, MemLp (fun x => G x i) 2 volume := fun i => memLp_pi_iff.1 hGL i
  set φ : ℕ → Fin d → NoiseTest d := lpApprox F with hφ
  set P : ℕ → Vec d → Vec d := fun n =>
    gradient (constantCoefficientPotential a fun y k => φ n k y) with hPdef
  have hPL : ∀ n, MemLp (P n) 2 volume := fun n =>
    memLp_gradient_constantCoefficientPotential hd hsym ha (contDiff_testField _)
      (hasCompactSupport_testField _)
  have hPi : ∀ n i, MemLp (fun x => P n x i) 2 volume := fun n i => memLp_pi_iff.1 (hPL n) i
  -- `‖P φ_n − P F‖₂ → 0`
  have hconv : ∀ i, Tendsto (fun n => eLpNorm (fun x => P n x i - G x i) 2 volume) atTop
      (𝓝 0) := by
    intro i
    have hbound : ∀ n, ∫ x, (P n x i - G x i) ^ 2 ≤ d * ((1 / 2 : ℝ) ^ n) ^ 2 := by
      intro n
      have hH := isHelmholtzProjection_sub
        (isHelmholtzProjection_gradient_constantCoefficientPotential hd hsym ha
          (contDiff_testField (φ n)) (hasCompactSupport_testField (φ n))) hG
      have hdiffi : ∀ k, MemLp (fun x => ((fun y k => φ n k y) - fF) x k) 2 volume := fun k =>
        (memLp_noiseTest _).sub (hfFi k)
      obtain ⟨G', hG', hle⟩ := exists_isHelmholtzProjection_of_memLp hd hsym ha
        (memLp_pi_iff.2 hdiffi)
      have hae := ae_eq_of_isHelmholtzProjection hd hsym ha hH hG'
      have hHi : ∀ k, MemLp (fun x => (P n - G) x k) 2 volume := fun k => (hPi n k).sub (hGi k)
      have hG'i : ∀ k, MemLp (fun x => G' x k) 2 volume := fun k => by
        refine (memLp_congr_ae ?_).1 (hHi k)
        filter_upwards [hae] with x hx
        rw [hx]
      calc ∫ x, (P n x i - G x i) ^ 2 ≤ ∫ x, euclideanSq ((P n - G) x) := by
            have hint : Integrable (fun x => euclideanSq ((P n - G) x)) volume := by
              simp only [euclideanSq, dot]
              exact integrable_finsetSum _ fun k _ => by simpa [sq] using (hHi k).integrable_sq
            refine integral_mono (hHi i).integrable_sq hint fun x => ?_
            simp only [euclideanSq, dot, Pi.sub_apply]
            exact Finset.single_le_sum (f := fun k => (P n x k - G x k) * (P n x k - G x k))
              (fun k _ => mul_self_nonneg _) (Finset.mem_univ i) |>.trans_eq' (by ring)
        _ = ∫ x, euclideanSq (G' x) := integral_congr_ae (hae.mono fun x hx =>
            congrArg euclideanSq hx)
        _ ≤ ∫ x, euclideanSq (((fun y k => φ n k y) - fF) x) := hle
        _ = ∑ k, ∫ x, (((fun y k => φ n k y) - fF) x k) ^ 2 := integral_euclideanSq_eq_sum hdiffi
        _ ≤ ∑ _k : Fin d, ((1 / 2 : ℝ) ^ n) ^ 2 := Finset.sum_le_sum fun k _ =>
            integral_sq_le_of_eLpNorm_le (hdiffi k) (by positivity)
              (eLpNorm_lpApprox_sub_le F n k)
        _ = d * ((1 / 2 : ℝ) ^ n) ^ 2 := by simp
    have h1 : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (d * ((1 / 2 : ℝ) ^ n) ^ 2))) atTop
        (𝓝 0) := by
      have hc : Continuous fun t : ℝ => ENNReal.ofReal (Real.sqrt t) :=
        ENNReal.continuous_ofReal.comp Real.continuous_sqrt
      simpa [Function.comp_def] using (hc.tendsto 0).comp (tendsto_const_mul_sq_half_pow (d : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun n => ?_
    have hm : MemLp (fun x => P n x i - G x i) 2 volume := (hPi n i).sub (hGi i)
    rw [eLpNorm_two_eq_sqrt_integral_sq_of_memLp hm]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hbound n))
  -- the variances converge
  have hvar : Tendsto (fun n => ∫ x, dot (P n x) (Q.mulVec (P n x))) atTop
      (𝓝 (∫ x, dot (G x) (Q.mulVec (G x)))) := by
    have e : ∀ n, ∫ x, dot (P n x) (Q.mulVec (P n x)) =
        ∑ i, ∑ l, Q i l * ∫ x, P n x i * P n x l := fun n =>
      integral_dot_mulVec_eq_sum Q (hPi n)
    simp only [e]
    rw [integral_dot_mulVec_eq_sum Q hGi]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => Tendsto.const_mul _
      (tendsto_integral_mul_of_eLpNorm_sub₂ (fun n => hPi n i) (fun n => hPi n l) (hGi i)
        (hGi l) (hconv i) (hconv l))
  exact map_eq_gaussianReal_of_tendsto (measurable_gffLimit F)
    (fun n => measurable_vecPairing (φ n)) (fun n => hμ.2 (φ n))
    ((continuous_real_toNNReal.tendsto _).comp hvar) (hμ.tendsto_gffLimit hd hsym ha hQ F).1

end Limits

end QSH.WhiteNoise
