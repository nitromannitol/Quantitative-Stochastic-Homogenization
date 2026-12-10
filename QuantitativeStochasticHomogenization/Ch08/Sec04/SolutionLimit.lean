import QuantitativeStochasticHomogenization.Ch08.Sec04.CaloricCompactness
import QuantitativeStochasticHomogenization.Ch08.Sec04.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec03.Remark88
import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma85
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoordinateNormBound
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Section 8.4: the limit of caloric functions in Step 2 of Theorem 8.12

Armstrong–Kuusi–Mourrat, Theorem 8.12 (AKM 19806-19814: the proof of Theorem 3.8 with balls
replaced by parabolic cylinders), Step 2 of the proof of (3.46) (AKM 6118-6156). The caloric
functions `v_n ∈ A(Q_{r_n})`, bounded on each fixed cylinder, have a subsequence converging to
a caloric function on every cylinder: "weak compactness in H¹ and Rellich's theorem", with a
diagonal argument (AKM 6127-6147).

* The diagonal argument: `caloricLimit_diagonal`.
* Rellich's theorem on parabolic cylinders: `caloricCompact_exists_subseq_cauchy`
  (`CaloricCompactness.lean`).

Filled gap: the limit is to be an element of `H¹_par`, whose fields include `sliceL2loc` (every
time slice is in `L²_loc`) and `weakCont` (the pairings `t ↦ ∫ u(t) ψ` are continuous). The print
has no counterpart of these two fields (in the elliptic setting there are no time slices). They
are obtained from Lemma 8.1 applied to the differences `v_n - v_m`, which bounds the slices of
the differences uniformly in time (`caloricLimit_diff_slice_le`); a fast subsequence then
converges in `L²` of every slice, uniformly in time (`caloricLimit_fast_limit`). The gradient
bound of the same lemma is not used for the gradients: their limit is the weak limit of the print
(ruling of 10 Dec, Q-C1).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace QSH

variable {d : ℕ}

/-! ## The diagonal argument -/

/-- **The diagonal argument** (AKM 6141-6147). If every subsequence of `ℕ` has, for each `j`, a
further subsequence along which the quantities `D j` are Cauchy, then one subsequence is Cauchy
for every `j`. -/
theorem caloricLimit_diagonal (D : ℕ → ℕ → ℕ → ℝ)
    (hP : ∀ j (φ : ℕ → ℕ), StrictMono φ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ∀ η > (0 : ℝ), ∃ N, ∀ m ≥ N, ∀ l ≥ N, D j (φ (χ m)) (φ (χ l)) ≤ η) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ j, ∀ η > (0 : ℝ), ∃ N, ∀ m ≥ N, ∀ l ≥ N, D j (ψ m) (ψ l) ≤ η := by
  choose χ hχ hχP using hP
  let Φ : ℕ → {φ : ℕ → ℕ // StrictMono φ} := fun j =>
    Nat.rec (motive := fun _ => {φ : ℕ → ℕ // StrictMono φ})
      ⟨χ 0 id strictMono_id, hχ 0 id strictMono_id⟩
      (fun j ψ => ⟨ψ.1 ∘ χ (j + 1) ψ.1 ψ.2, ψ.2.comp (hχ (j + 1) ψ.1 ψ.2)⟩) j
  have hΦs : ∀ j, (Φ (j + 1)).1 = (Φ j).1 ∘ χ (j + 1) (Φ j).1 (Φ j).2 := fun j => rfl
  have hΦP : ∀ j, ∀ η > (0 : ℝ), ∃ N, ∀ m ≥ N, ∀ l ≥ N, D j ((Φ j).1 m) ((Φ j).1 l) ≤ η := by
    intro j
    cases j with
    | zero => exact hχP 0 id strictMono_id
    | succ j => rw [hΦs j]; exact hχP (j + 1) (Φ j).1 (Φ j).2
  have hdeep : ∀ j i n, ∃ k ≥ n, (Φ (j + i)).1 n = (Φ j).1 k := by
    intro j i
    induction i with
    | zero => exact fun n => ⟨n, le_rfl, rfl⟩
    | succ i ih =>
      intro n
      obtain ⟨k, hk, hk'⟩ := ih (χ (j + i + 1) (Φ (j + i)).1 (Φ (j + i)).2 n)
      refine ⟨k, le_trans ((hχ _ _ _).id_le n) hk, ?_⟩
      rw [← add_assoc, hΦs]
      exact hk'
  refine ⟨fun m => (Φ m).1 m, strictMono_nat_of_lt_succ fun m => ?_, fun j η hη => ?_⟩
  · show (Φ m).1 m < (Φ (m + 1)).1 (m + 1)
    rw [hΦs]
    exact (Φ m).2 (lt_of_lt_of_le (Nat.lt_succ_self m) ((hχ _ _ _).id_le (m + 1)))
  · obtain ⟨N, hN⟩ := hΦP j η hη
    refine ⟨max N j, fun m hm l hl => ?_⟩
    obtain ⟨k, hk, hk'⟩ := hdeep j (m - j) m
    obtain ⟨k', hk2, hk2'⟩ := hdeep j (l - j) l
    rw [Nat.add_sub_cancel' (le_of_max_le_right hm)] at hk'
    rw [Nat.add_sub_cancel' (le_of_max_le_right hl)] at hk2'
    show D j ((Φ m).1 m) ((Φ l).1 l) ≤ η
    rw [hk', hk2']
    exact hN k (le_trans (le_of_max_le_left hm) hk) k' (le_trans (le_of_max_le_left hl) hk2)

/-! ## Lemma 8.1 on differences: the slices -/

private theorem isParabolicFluxSolution_congr_flux {U : Set (Vec d)} {I : Set ℝ}
    {u : PDE.ParH1Function U I} {G G' : Vec d × ℝ → Vec d}
    (h : IsParabolicFluxSolution U I u G) (hG : ∀ z, G z = G' z) :
    IsParabolicFluxSolution U I u G' := by
  rwa [show G' = G from (funext hG).symm]

/-- The difference of two caloric functions on the same cylinder is caloric. -/
theorem isParabolicSolution_parH1Sub {Λ : ℝ} (a : CoefficientField d Λ) {U : Set (Vec d)}
    {I : Set ℝ} {u w : PDE.ParH1Function U I} (hu : IsParabolicSolution a U I u (fun _ => 0))
    (hw : IsParabolicSolution a U I w (fun _ => 0)) :
    IsParabolicSolution a U I (parH1Sub u w) (fun _ => 0) := by
  have hu0 : IsParabolicFluxSolution U I u
      (fun z => (a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) := hu
  have hu' : IsParabolicFluxSolution U I u (fun q => (a q.1).mulVec (u.grad q)) :=
    isParabolicFluxSolution_congr_flux hu0 fun z => by simp
  have h := isParabolicFluxSolution_parH1Sub_sub u w (A := fun q => a q.1)
    (F := fun _ => 0) hu' hw
  exact isParabolicFluxSolution_congr_flux h fun z => by simp

/-- **Lemma 8.1 on differences.** For caloric `w` on `Q_ρ` and `w'` on `Q_ρ'`, `R ≤ ρ, ρ'`,
every slice of `w - w'` at a time of `(-(R/(4d))², 0]` is bounded on `B_{R/(4d)}` by
`C R⁻² ∫_{Q_R} (w - w')²` (the slice bound (a) of `CaloricCompactness.lean` for `w - w'`). -/
theorem caloricLimit_diff_slice_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) {R ρ ρ' : ℝ}, 0 < R → R ≤ ρ → R ≤ ρ' →
      ∀ (w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-ρ ^ 2) 0))
        (w' : PDE.ParH1Function (ball (0 : Vec d) ρ') (Ioc (-ρ' ^ 2) 0)),
      IsParabolicSolution a (ball 0 ρ) (Ioc (-ρ ^ 2) 0) w (fun _ => 0) →
      IsParabolicSolution a (ball 0 ρ') (Ioc (-ρ' ^ 2) 0) w' (fun _ => 0) →
      ∀ s ∈ Ioc (-(R / (4 * d)) ^ 2) (0 : ℝ),
        IntegrableOn (fun x => (w.toFun (x, s) - w'.toFun (x, s)) ^ 2)
          (ball (0 : Vec d) (R / (4 * d))) ∧
        ∫ x in ball (0 : Vec d) (R / (4 * d)), (w.toFun (x, s) - w'.toFun (x, s)) ^ 2 ≤
          C * (R ^ 2)⁻¹ * ∫ z in parabolicCylinder d R, (w.toFun z - w'.toFun z) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := caloricCompact_uniform_bounds (d := d) hΛ hd
  refine ⟨C, hC, fun a R ρ ρ' hR hRρ hRρ' w w' hw hw' s hs => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hU : ball (0 : Vec d) R ⊆ ball 0 ρ := fun x hx => lt_of_lt_of_le hx hRρ
  have hU' : ball (0 : Vec d) R ⊆ ball 0 ρ' := fun x hx => lt_of_lt_of_le hx hRρ'
  have hI : Ioc (-R ^ 2) (0 : ℝ) ⊆ Ioc (-ρ ^ 2) 0 := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg (pow_le_pow_left₀ hR.le hRρ 2)) ht.1, ht.2⟩
  have hI' : Ioc (-R ^ 2) (0 : ℝ) ⊆ Ioc (-ρ' ^ 2) 0 := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg (pow_le_pow_left₀ hR.le hRρ' 2)) ht.1, ht.2⟩
  have hv := isParabolicSolution_restrict a hU hI hw
  have hv' := isParabolicSolution_restrict a hU' hI' hw'
  obtain ⟨hsl, -⟩ := hbd a R hR _ (isParabolicSolution_parH1Sub a hv hv')
  have hs' : s ∈ Ioc (-(R ^ 2 / 4)) (0 : ℝ) := by
    refine ⟨lt_of_le_of_lt ?_ hs.1, hs.2⟩
    rw [neg_le_neg_iff, div_pow, mul_pow]
    have h16 : (4 : ℝ) ≤ 4 ^ 2 * (d : ℝ) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg R]
  obtain ⟨hint, hle⟩ := hsl s hs'
  have hBc : ball (0 : Vec d) (R / (4 * d)) ⊆ cube 0 (R / (2 * d)) := fun x hx i => by
    have h1 : euclideanNorm (x - 0) < R / (4 * d) := hx
    rw [sub_zero] at h1
    have h2 := coordinate_abs_le_euclideanNorm x i
    simp only [Pi.zero_apply, sub_zero]
    have e : R / (2 * d) / 2 = R / (4 * d) := by field_simp; ring
    rw [e]
    exact lt_of_le_of_lt h2 h1
  refine ⟨hint.mono_set hBc, le_trans ?_ hle⟩
  exact setIntegral_mono_set hint (Eventually.of_forall fun x => sq_nonneg _)
    (Eventually.of_forall hBc)

/-! ## A fast subsequence and its limit -/

private theorem pow_inv_two_pos (k : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ k :=
  ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k

private theorem pow_inv_two_ne_top (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)

private theorem ae_exists_tendsto_of_fast {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {j : ℕ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfast : ∀ k m l, k ≤ m → k ≤ l → eLpNorm (f m - f l) 2 μ ≤ 2⁻¹ ^ (k + j)) :
    ∀ᵐ x ∂μ, ∃ c, Tendsto (fun n => f n x) atTop (𝓝 c) := by
  refine Lp.ae_tendsto_of_cauchy_eLpNorm hf one_le_two (B := fun N => 2 * 2⁻¹ ^ (N + j)) ?_ ?_
  · simp_rw [pow_add]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (pow_inv_two_ne_top j))
  · intro N n m hn hm
    refine lt_of_le_of_lt (hfast N n m hn hm) ?_
    rw [two_mul]
    exact ENNReal.lt_add_right (pow_inv_two_ne_top _) (pow_inv_two_pos _).ne'

private theorem eLpNorm_sub_lim_le_of_fast {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {u : α → ℝ} {j : ℕ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfast : ∀ k m l, k ≤ m → k ≤ l → eLpNorm (f m - f l) 2 μ ≤ 2⁻¹ ^ (k + j))
    (hu : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    AEStronglyMeasurable u μ ∧ ∀ k m, k ≤ m → eLpNorm (f m - u) 2 μ ≤ 2⁻¹ ^ (k + j) := by
  have hum : AEStronglyMeasurable u μ := aestronglyMeasurable_of_tendsto_ae atTop hf hu
  refine ⟨hum, fun k m hkm => ?_⟩
  have h := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun l => (hf m).sub (hf l)) (f m - u)
    ((hf m).sub hum) (by
      filter_upwards [hu] with x hx
      exact tendsto_const_nhds.sub hx)
  refine h.trans (liminf_le_of_frequently_le' ?_)
  exact ((eventually_ge_atTop k).mono fun l hl => hfast k m l hkm hl).frequently

/-- **A fast subsequence.** If `F m` is Cauchy in `L²(B_j × I_j)` and in `L²(B_j)` of every slice
of `I_j`, uniformly in the time, then along a subsequence `F` converges a.e., and the pointwise
limit `u` is the limit in `L²(B_j × I_j)` and in `L²(B_j)` of every slice, uniformly in time. -/
theorem caloricLimit_fast_limit {F : ℕ → Vec d × ℝ → ℝ} {B : ℕ → Set (Vec d)}
    {I : ℕ → Set ℝ} (hBm : Monotone B) (hIm : Monotone I)
    (hmeas : ∀ j m, j ≤ m → AEStronglyMeasurable (F m) (volume.restrict (B j ×ˢ I j)))
    (hsmeas : ∀ j m, j ≤ m → ∀ s ∈ I j,
      AEStronglyMeasurable (fun x => F m (x, s)) (volume.restrict (B j)))
    (hcau : ∀ j k : ℕ, ∃ N, ∀ m ≥ N, ∀ l ≥ N,
      eLpNorm (F m - F l) 2 (volume.restrict (B j ×ˢ I j)) ≤ 2⁻¹ ^ k)
    (hscau : ∀ j k : ℕ, ∃ N, ∀ m ≥ N, ∀ l ≥ N, ∀ s ∈ I j,
      eLpNorm (fun x => F m (x, s) - F l (x, s)) 2 (volume.restrict (B j)) ≤ 2⁻¹ ^ k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : Vec d × ℝ → ℝ, ∀ j,
      AEStronglyMeasurable u (volume.restrict (B j ×ˢ I j)) ∧
      (∀ k m, j ≤ k → k ≤ m →
        eLpNorm (F (φ m) - u) 2 (volume.restrict (B j ×ˢ I j)) ≤ 2⁻¹ ^ k) ∧
      ∀ s ∈ I j, AEStronglyMeasurable (fun x => u (x, s)) (volume.restrict (B j)) ∧
        ∀ k m, j ≤ k → k ≤ m →
          eLpNorm (fun x => F (φ m) (x, s) - u (x, s)) 2 (volume.restrict (B j)) ≤ 2⁻¹ ^ k := by
  choose N hN using fun k => hcau k k
  choose N' hN' using fun k => hscau k k
  set φ : ℕ → ℕ := fun k => k + ∑ i ∈ Finset.range (k + 1), (N i + N' i) with hφdef
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    simp only [hφdef, Finset.sum_range_succ _ (k + 1)]
    omega
  have hφN : ∀ k m, k ≤ m → N k ≤ φ m ∧ N' k ≤ φ m := by
    intro k m hkm
    have h : N k + N' k ≤ ∑ i ∈ Finset.range (m + 1), (N i + N' i) :=
      Finset.single_le_sum (f := fun i => N i + N' i) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hkm))
    simp only [hφdef]
    constructor <;> omega
  have hjm : ∀ j n, j ≤ φ (n + j) := fun j n =>
    le_trans (Nat.le_add_left j n) (hφ.id_le (n + j))
  -- the joint and slice fastness at level `j`
  have hjf : ∀ j k m l, k ≤ m → k ≤ l →
      eLpNorm ((fun n => F (φ (n + j))) m - (fun n => F (φ (n + j))) l) 2
        (volume.restrict (B j ×ˢ I j)) ≤ 2⁻¹ ^ (k + j) := by
    intro j k m l hkm hkl
    have h1 := hN (k + j) (φ (m + j)) (hφN _ _ (by omega)).1 (φ (l + j)) (hφN _ _ (by omega)).1
    refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono
      (prod_mono (hBm (Nat.le_add_left j k)) (hIm (Nat.le_add_left j k))) le_rfl)) h1
  have hsf : ∀ j, ∀ s ∈ I j, ∀ k m l, k ≤ m → k ≤ l →
      eLpNorm ((fun n x => F (φ (n + j)) (x, s)) m - (fun n x => F (φ (n + j)) (x, s)) l) 2
        (volume.restrict (B j)) ≤ 2⁻¹ ^ (k + j) := by
    intro j s hs k m l hkm hkl
    have h1 := hN' (k + j) (φ (m + j)) (hφN _ _ (by omega)).2 (φ (l + j))
      (hφN _ _ (by omega)).2 s (hIm (Nat.le_add_left j k) hs)
    exact le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono
      (hBm (Nat.le_add_left j k)) le_rfl)) h1
  set u : Vec d × ℝ → ℝ := fun z => limUnder atTop fun m => F (φ m) z
  have hlim : ∀ (j : ℕ) (z : Vec d × ℝ) (c : ℝ),
      Tendsto (fun n => F (φ (n + j)) z) atTop (𝓝 c) →
      Tendsto (fun m => F (φ m) z) atTop (𝓝 (u z)) := fun j z c h =>
    tendsto_nhds_limUnder ⟨c, (tendsto_add_atTop_iff_nat j).1 h⟩
  have hlim' : ∀ (j : ℕ) (z : Vec d × ℝ) (c : ℝ),
      Tendsto (fun n => F (φ (n + j)) z) atTop (𝓝 c) →
      Tendsto (fun n => F (φ (n + j)) z) atTop (𝓝 (u z)) := fun j z c h =>
    (tendsto_add_atTop_iff_nat j).2 (hlim j z c h)
  refine ⟨φ, hφ, u, fun j => ?_⟩
  have hfm : ∀ n, AEStronglyMeasurable (F (φ (n + j))) (volume.restrict (B j ×ˢ I j)) :=
    fun n => hmeas j _ (hjm j n)
  have hae := ae_exists_tendsto_of_fast hfm (hjf j)
  have hae' : ∀ᵐ z ∂(volume.restrict (B j ×ˢ I j)),
      Tendsto (fun n => F (φ (n + j)) z) atTop (𝓝 (u z)) := by
    filter_upwards [hae] with z ⟨c, hc⟩
    exact hlim' j z c hc
  obtain ⟨humj, hbdj⟩ := eLpNorm_sub_lim_le_of_fast hfm (hjf j) hae'
  refine ⟨humj, fun k m hjk hkm => ?_, fun s hs => ?_⟩
  · have h := hbdj (k - j) (m - j) (by omega)
    rwa [Nat.sub_add_cancel hjk, Nat.sub_add_cancel (le_trans hjk hkm)] at h
  · have hfs : ∀ n, AEStronglyMeasurable (fun x => F (φ (n + j)) (x, s))
        (volume.restrict (B j)) := fun n => hsmeas j _ (hjm j n) s hs
    have haes := ae_exists_tendsto_of_fast hfs (hsf j s hs)
    have haes' : ∀ᵐ x ∂(volume.restrict (B j)),
        Tendsto (fun n => F (φ (n + j)) (x, s)) atTop (𝓝 (u (x, s))) := by
      filter_upwards [haes] with x ⟨c, hc⟩
      exact hlim' j (x, s) c hc
    obtain ⟨hums, hbds⟩ := eLpNorm_sub_lim_le_of_fast (u := fun x => u (x, s)) hfs
      (hsf j s hs) haes'
    refine ⟨hums, fun k m hjk hkm => ?_⟩
    have h := hbds (k - j) (m - j) (by omega)
    rwa [Nat.sub_add_cancel hjk, Nat.sub_add_cancel (le_trans hjk hkm)] at h

/-! ## The strong limit -/

private theorem eLpNorm_two_eq_sqrt_integral_lim {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {g : X → ℝ} (hg : MemLp g 2 ν) :
    eLpNorm g 2 ν = ENNReal.ofReal (Real.sqrt (∫ x, g x ^ 2 ∂ν)) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  have e1 : (fun a => ‖g a‖ ^ (ENNReal.toReal 2)) = fun a => g a ^ 2 := by
    funext a
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
  rw [e1, ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private theorem ofReal_half_pow (k : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ k) = 2⁻¹ ^ k := by
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

/-- From `‖f‖_{L̲²(S)} ≤ η` to `∫_S f² ≤ |S| η²`. -/
private theorem integral_sq_le_of_scalarRms_le_cyl {S : Set (Vec d × ℝ)} {f : Vec d × ℝ → ℝ}
    {η : ℝ} (hS : 0 < volume.real S) (h : scalarRms volume S f ≤ η) :
    ∫ z in S, f z ^ 2 ≤ volume.real S * η ^ 2 := by
  unfold scalarRms at h
  have h0 : 0 ≤ ⨍ z in S, f z ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun z => sq_nonneg _)
  have h1 : ⨍ z in S, f z ^ 2 ≤ η ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hS] at h1
  exact h1

/-- `B_ρ ⊆ □_L` when `2ρ ≤ L`. -/
private theorem ball_subset_cube_of_two_mul_le {ρ L : ℝ} (h : 2 * ρ ≤ L) :
    ball (0 : Vec d) ρ ⊆ cube 0 L := fun x hx i => by
  have h1 : euclideanNorm (x - 0) < ρ := hx
  rw [sub_zero] at h1
  simp only [Pi.zero_apply, sub_zero]
  linarith [coordinate_abs_le_euclideanNorm x i]

/-- `‖f‖ ≤ η` with `η = 2^{-k}/(√V + √K + 1)`: the bound `√V η ≤ 2^{-k}`. -/
private theorem sqrt_mul_half_pow_div_le (V K : ℝ) (k : ℕ) :
    Real.sqrt V * ((1 / 2 : ℝ) ^ k / (Real.sqrt V + Real.sqrt K + 1)) ≤ (1 / 2) ^ k ∧
      Real.sqrt K * ((1 / 2 : ℝ) ^ k / (Real.sqrt V + Real.sqrt K + 1)) ≤ (1 / 2) ^ k := by
  have hD : 0 < Real.sqrt V + Real.sqrt K + 1 := by positivity
  have hp : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hsV := Real.sqrt_nonneg V
  have hsK := Real.sqrt_nonneg K
  constructor
  · rw [mul_div_assoc', div_le_iff₀ hD]
    nlinarith
  · rw [mul_div_assoc', div_le_iff₀ hD]
    nlinarith

/-- **The estimates for one pair.** For caloric `w` on `Q_ρ`, `w'` on `Q_ρ'`, `R ≤ ρ, ρ'` and
`‖w - w'‖_{L̲²(Q_R)} ≤ η`: `‖w - w'‖_{L²(Q_{R/(4d)})} ≤ |Q_R|^{1/2} η`, and every slice of
`(-(R/(4d))², 0]` has `‖w - w'‖_{L²(B_{R/(4d)})} ≤ (C R⁻² |Q_R|)^{1/2} η` (Lemma 8.1 on the
difference). -/
theorem caloricLimit_pair_bounds {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) {R ρ ρ' η : ℝ}, 0 < R → R ≤ ρ → R ≤ ρ' →
      ∀ (w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-ρ ^ 2) 0))
        (w' : PDE.ParH1Function (ball (0 : Vec d) ρ') (Ioc (-ρ' ^ 2) 0)),
      IsParabolicSolution a (ball 0 ρ) (Ioc (-ρ ^ 2) 0) w (fun _ => 0) →
      IsParabolicSolution a (ball 0 ρ') (Ioc (-ρ' ^ 2) 0) w' (fun _ => 0) →
      scalarRms volume (parabolicCylinder d R) (fun z => w.toFun z - w'.toFun z) ≤ η →
      eLpNorm (w.toFun - w'.toFun) 2 (volume.restrict (parabolicCylinder d (R / (4 * d)))) ≤
        ENNReal.ofReal (Real.sqrt (volume.real (parabolicCylinder d R)) * η) ∧
      ∀ s ∈ Ioc (-(R / (4 * d)) ^ 2) (0 : ℝ),
        eLpNorm (fun x => w.toFun (x, s) - w'.toFun (x, s)) 2
          (volume.restrict (ball (0 : Vec d) (R / (4 * d)))) ≤
        ENNReal.ofReal (Real.sqrt (C * (R ^ 2)⁻¹ * volume.real (parabolicCylinder d R)) * η) := by
  obtain ⟨C, hC, hsl⟩ := caloricLimit_diff_slice_le (d := d) hΛ hd
  refine ⟨C, hC, fun a R ρ ρ' η hR hRρ hRρ' w w' hw hw' hη => ?_⟩
  have hd4 : (1 : ℝ) ≤ 4 * d := by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have hτ : R / (4 * d) ≤ R := div_le_self hR.le hd4
  have hτpos : 0 < R / (4 * d) := div_pos hR (by positivity)
  have hη0 : 0 ≤ η := le_trans (Real.sqrt_nonneg _) hη
  have hV : 0 < volume.real (parabolicCylinder d R) := volume_real_parabolicCylinder_pos hR
  have hint := integral_sq_le_of_scalarRms_le_cyl hV hη
  have hIoc : ∀ {σ σ' : ℝ}, 0 < σ → σ ≤ σ' → Ioc (-σ ^ 2) (0 : ℝ) ⊆ Ioc (-σ' ^ 2) 0 :=
    fun hσ h => Ioc_subset_Ioc_left (neg_le_neg (pow_le_pow_left₀ hσ.le h 2))
  have hball : ∀ {σ σ' : ℝ}, σ ≤ σ' → ball (0 : Vec d) σ ⊆ ball 0 σ' :=
    fun h x hx => lt_of_lt_of_le hx h
  constructor
  · have hmem : MemLp (w.toFun - w'.toFun) 2 (volume.restrict (parabolicCylinder d R)) :=
      (w.memL2.mono_measure (Measure.restrict_mono (prod_mono (hball hRρ) (hIoc hR hRρ))
        le_rfl)).sub (w'.memL2.mono_measure (Measure.restrict_mono
          (prod_mono (hball hRρ') (hIoc hR hRρ')) le_rfl))
    have hsub : parabolicCylinder d (R / (4 * d)) ⊆ parabolicCylinder d R :=
      prod_mono (hball hτ) (hIoc hτpos hτ)
    refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)) ?_
    rw [eLpNorm_two_eq_sqrt_integral_lim hmem]
    refine ENNReal.ofReal_le_ofReal (le_trans (Real.sqrt_le_sqrt hint) ?_)
    rw [Real.sqrt_mul hV.le, Real.sqrt_sq hη0]
  · intro s hs
    obtain ⟨hint2, hle⟩ := hsl a hR hRρ hRρ' w w' hw hw' s hs
    have hslice : ∀ {ρ₁ : ℝ}, R ≤ ρ₁ → ∀ v : PDE.ParH1Function (ball (0 : Vec d) ρ₁)
        (Ioc (-ρ₁ ^ 2) 0), AEStronglyMeasurable (fun x => v.toFun (x, s))
          (volume.restrict (ball (0 : Vec d) (R / (4 * d)))) := by
      intro ρ₁ h v
      have hs' : s ∈ Ioc (-ρ₁ ^ 2) 0 := hIoc hτpos (hτ.trans h) hs
      refine ((memLp_slice_cube_caloricCompact hd (hR.trans_le h) v hs').mono_measure
        (Measure.restrict_mono (ball_subset_cube_of_two_mul_le ?_) le_rfl)).aestronglyMeasurable
      rw [show 2 * (R / (4 * d)) = R / (2 * d) by field_simp; ring]
      exact div_le_div_of_nonneg_right h (by positivity)
    have hmem : MemLp (fun x => w.toFun (x, s) - w'.toFun (x, s)) 2
        (volume.restrict (ball (0 : Vec d) (R / (4 * d)))) :=
      (memLp_two_iff_integrable_sq ((hslice hRρ w).sub (hslice hRρ' w'))).2 hint2
    rw [eLpNorm_two_eq_sqrt_integral_lim hmem]
    refine ENNReal.ofReal_le_ofReal (le_trans (Real.sqrt_le_sqrt (le_trans hle
      (mul_le_mul_of_nonneg_left hint (by positivity)))) ?_)
    rw [show C * (R ^ 2)⁻¹ * (volume.real (parabolicCylinder d R) * η ^ 2) =
        C * (R ^ 2)⁻¹ * volume.real (parabolicCylinder d R) * η ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hη0]

/-- **The strong limit.** Caloric `w_n` on `Q_{r_n}` (`r` nondecreasing), bounded on each
`Q_{r_j}` for `n ≥ j`, have a subsequence and a function `u` such that, with
`σ_j = r_j/(4d)/(4d)`, `w_{φ m} → u` in `L²(Q_{σ_j})` and in `L²(B_{σ_j})` of every slice of
`(-σ_j², 0]`, uniformly in time. Rellich's theorem on `Q_{r_j/(4d)}`
(`caloricCompact_exists_subseq_cauchy`) and the diagonal argument give the convergence in
`L²(Q_{r_j/(4d)})`; Lemma 8.1 on differences (`caloricLimit_pair_bounds`) gives the slices. -/
theorem caloricLimit_strong {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) (a : CoefficientField d Λ)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hrm : Monotone r)
    (w : ∀ n, PDE.ParH1Function (ball (0 : Vec d) (r n)) (Ioc (-r n ^ 2) 0))
    (hw : ∀ n, IsParabolicSolution a (ball 0 (r n)) (Ioc (-r n ^ 2) 0) (w n) (fun _ => 0))
    (M : ℕ → ℝ)
    (hM : ∀ j n, j ≤ n → scalarRms volume (parabolicCylinder d (r j)) (w n).toFun ≤ M j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : Vec d × ℝ → ℝ, ∀ j,
      AEStronglyMeasurable u
        (volume.restrict (parabolicCylinder d (r j / (4 * d) / (4 * d)))) ∧
      (∀ k m, j ≤ k → k ≤ m → eLpNorm ((w (φ m)).toFun - u) 2
        (volume.restrict (parabolicCylinder d (r j / (4 * d) / (4 * d)))) ≤ 2⁻¹ ^ k) ∧
      ∀ s ∈ Ioc (-(r j / (4 * d) / (4 * d)) ^ 2) (0 : ℝ),
        AEStronglyMeasurable (fun x => u (x, s))
          (volume.restrict (ball (0 : Vec d) (r j / (4 * d) / (4 * d)))) ∧
        ∀ k m, j ≤ k → k ≤ m → eLpNorm (fun x => (w (φ m)).toFun (x, s) - u (x, s)) 2
          (volume.restrict (ball (0 : Vec d) (r j / (4 * d) / (4 * d)))) ≤ 2⁻¹ ^ k := by
  obtain ⟨Cs, hCs, hpair⟩ := caloricLimit_pair_bounds (d := d) hΛ hd
  have hd4 : (1 : ℝ) ≤ 4 * d := by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have hτpos : ∀ j, 0 < r j / (4 * d) := fun j => div_pos (hr j) (by positivity)
  have hσpos : ∀ j, 0 < r j / (4 * d) / (4 * d) := fun j => div_pos (hτpos j) (by positivity)
  have hτr : ∀ j, r j / (4 * d) ≤ r j := fun j => div_le_self (hr j).le hd4
  have hστ : ∀ j, r j / (4 * d) / (4 * d) ≤ r j / (4 * d) := fun j =>
    div_le_self (hτpos j).le hd4
  have hσm : Monotone fun j => r j / (4 * d) / (4 * d) := fun i j h =>
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hrm h) (by positivity))
      (by positivity)
  have hIoc : ∀ {ρ ρ' : ℝ}, 0 < ρ → ρ ≤ ρ' → Ioc (-ρ ^ 2) (0 : ℝ) ⊆ Ioc (-ρ' ^ 2) 0 :=
    fun hρ h => Ioc_subset_Ioc_left (neg_le_neg (pow_le_pow_left₀ hρ.le h 2))
  have hball : ∀ {ρ ρ' : ℝ}, ρ ≤ ρ' → ball (0 : Vec d) ρ ⊆ ball 0 ρ' :=
    fun h x hx => lt_of_lt_of_le hx h
  -- Rellich's theorem and the diagonal argument
  obtain ⟨ψ, hψ, hψc⟩ := caloricLimit_diagonal (fun j a b => scalarRms volume
    (parabolicCylinder d (r j / (4 * d))) (fun z => (w a).toFun z - (w b).toFun z)) (by
      intro j φ hφ
      have hle : ∀ n, j ≤ φ (n + j) := fun n =>
        le_trans (Nat.le_add_left j n) (hφ.id_le _)
      let v : ℕ → PDE.ParH1Function (ball (0 : Vec d) (r j)) (Ioc (-r j ^ 2) 0) := fun n =>
        PDE.Parabolic.NashLower.restrictParH1 (hball (hrm (hle n))) (hIoc (hr j) (hrm (hle n)))
          (w (φ (n + j)))
      have hv : ∀ n, IsParabolicSolution a (ball 0 (r j)) (Ioc (-r j ^ 2) 0) (v n)
          (fun _ => 0) := fun n => isParabolicSolution_restrict a _ _ (hw _)
      obtain ⟨χ, hχ, hc⟩ := caloricCompact_exists_subseq_cauchy hΛ hd a (hr j) v hv
        (M := M j) fun n => hM j _ (hle n)
      exact ⟨fun n => χ n + j, fun a b h => Nat.add_lt_add_right (hχ h) j, hc⟩)
  have hψj : ∀ j m, j ≤ m → r j / (4 * d) ≤ r (ψ m) := fun j m h =>
    (hτr j).trans (hrm (le_trans h (hψ.id_le m)))
  -- the tolerance `η_k` for level `j`
  have hstep : ∀ j k : ℕ, ∃ N, j ≤ N ∧ ∀ m ≥ N, ∀ l ≥ N,
      eLpNorm ((w (ψ m)).toFun - (w (ψ l)).toFun) 2
          (volume.restrict (parabolicCylinder d (r j / (4 * d) / (4 * d)))) ≤ 2⁻¹ ^ k ∧
      ∀ s ∈ Ioc (-(r j / (4 * d) / (4 * d)) ^ 2) (0 : ℝ),
        eLpNorm (fun x => (w (ψ m)).toFun (x, s) - (w (ψ l)).toFun (x, s)) 2
          (volume.restrict (ball (0 : Vec d) (r j / (4 * d) / (4 * d)))) ≤ 2⁻¹ ^ k := by
    intro j k
    set V := volume.real (parabolicCylinder d (r j / (4 * d)))
    set K2 := Cs * ((r j / (4 * d)) ^ 2)⁻¹ * V
    have hD : 0 < Real.sqrt V + Real.sqrt K2 + 1 := by positivity
    obtain ⟨N, hN⟩ := hψc j _ (div_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k) hD)
    refine ⟨max N j, le_max_right _ _, fun m hm l hl => ?_⟩
    obtain ⟨h1, h2⟩ := hpair a (hτpos j) (hψj j m (le_of_max_le_right hm))
      (hψj j l (le_of_max_le_right hl)) (w (ψ m)) (w (ψ l)) (hw _) (hw _)
      (hN m (le_of_max_le_left hm) l (le_of_max_le_left hl))
    obtain ⟨hb1, hb2⟩ := sqrt_mul_half_pow_div_le V K2 k
    refine ⟨h1.trans ?_, fun s hs => (h2 s hs).trans ?_⟩
    · rw [← ofReal_half_pow]
      exact ENNReal.ofReal_le_ofReal hb1
    · rw [← ofReal_half_pow]
      exact ENNReal.ofReal_le_ofReal hb2
  choose N hNj hN using hstep
  -- the fast subsequence
  obtain ⟨φ, hφ, u, hu⟩ := caloricLimit_fast_limit (F := fun m => (w (ψ m)).toFun)
    (B := fun j => ball (0 : Vec d) (r j / (4 * d) / (4 * d)))
    (I := fun j => Ioc (-(r j / (4 * d) / (4 * d)) ^ 2) 0)
    (fun i j h => hball (hσm h)) (fun i j h => hIoc (hσpos i) (hσm h))
    (fun j m h => ((w (ψ m)).memL2.mono_measure (Measure.restrict_mono
      (prod_mono (hball ((hστ j).trans (hψj j m h)))
        (hIoc (hσpos j) ((hστ j).trans (hψj j m h)))) le_rfl)).aestronglyMeasurable)
    (fun j m h s hs => by
      have hs' : s ∈ Ioc (-r (ψ m) ^ 2) 0 := hIoc (hσpos j) ((hστ j).trans (hψj j m h)) hs
      have hsub : ball (0 : Vec d) (r j / (4 * d) / (4 * d)) ⊆ cube 0 (r (ψ m) / (2 * d)) := by
        refine ball_subset_cube_of_two_mul_le ?_
        rw [show 2 * (r j / (4 * d) / (4 * d)) = r j / (4 * d) / (2 * d) by field_simp; ring]
        exact div_le_div_of_nonneg_right (hψj j m h) (by positivity)
      exact ((memLp_slice_cube_caloricCompact hd (hr (ψ m)) (w (ψ m)) hs').mono_measure
        (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable)
    (fun j k => ⟨N j k, fun m hm l hl => (hN j k m hm l hl).1⟩)
    (fun j k => ⟨N j k, fun m hm l hl => (hN j k m hm l hl).2⟩)
  exact ⟨ψ ∘ φ, hψ.comp hφ, u, hu⟩

/-! ## The fields `memL2`, `sliceL2loc` and `weakCont` of the limit -/

private theorem sq_integral_mul_le_lim {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f h : X → ℝ} (hf : MemLp f 2 ν) (hh : MemLp h 2 ν) :
    (∫ x, f x * h x ∂ν) ^ 2 ≤ (∫ x, f x ^ 2 ∂ν) * ∫ x, h x ^ 2 ∂ν := by
  have hff : Integrable (fun x => f x ^ 2) ν := hf.integrable_sq
  have hhh : Integrable (fun x => h x ^ 2) ν := hh.integrable_sq
  have hfh : Integrable (fun x => f x * h x) ν := hf.integrable_mul hh
  have key : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂ν) * (t * t) + (-2 * ∫ x, f x * h x ∂ν) * t +
      ∫ x, h x ^ 2 ∂ν := by
    intro t
    have e : (fun x => (t * f x - h x) ^ 2) =
        fun x => (t * t) * f x ^ 2 + (-2 * t) * (f x * h x) + h x ^ 2 := by
      funext x; ring
    have hI : ∫ x, (t * f x - h x) ^ 2 ∂ν = (∫ x, f x ^ 2 ∂ν) * (t * t) +
        (-2 * ∫ x, f x * h x ∂ν) * t + ∫ x, h x ^ 2 ∂ν := by
      have i1 : Integrable (fun x => t * t * f x ^ 2) ν := hff.const_mul _
      have i2 : Integrable (fun x => -2 * t * (f x * h x)) ν := hfh.const_mul _
      have i12 : Integrable (fun x => t * t * f x ^ 2 + -2 * t * (f x * h x)) ν := i1.add i2
      rw [e, integral_add i12 hhh, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [← hI]
    exact integral_nonneg fun x => sq_nonneg _
  have hd := discrim_le_zero key
  simp only [discrim] at hd
  nlinarith

/-- A function in `L²` at finite `L²` distance from a measurable `u` makes `u ∈ L²`. -/
theorem memLp_two_of_eLpNorm_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f u : α → ℝ} (hf : MemLp f 2 μ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : eLpNorm (f - u) 2 μ ≤ c) : MemLp u 2 μ := by
  have hg : MemLp (f - u) 2 μ := lt_of_le_of_lt h hc.lt_top
  simpa using hf.sub hg

private theorem measurableSet_ball_lim (x : Vec d) (r : ℝ) : MeasurableSet (ball x r) := by
  have hc : Continuous fun y : Vec d => euclideanNorm (y - x) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact (isOpen_lt hc continuous_const).measurableSet

/-- A function in `L²(S)` vanishing off `K ⊆ S` is in `L²(T)` for every `T ⊇ S`. -/
private theorem memLp_restrict_of_zero_off {S T K : Set (Vec d)} (hS : MeasurableSet S)
    (hKS : K ⊆ S) (hST : S ⊆ T) {ψ : Vec d → ℝ} (hψ0 : ∀ x, x ∉ K → ψ x = 0)
    (hψ : MemLp ψ 2 (volume.restrict S)) : MemLp ψ 2 (volume.restrict T) := by
  have e : S.indicator ψ = ψ := funext fun x => by
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hψ0 x fun h => hx (hKS h)]
  rw [← e, memLp_indicator_iff_restrict hS, Measure.restrict_restrict hS, inter_eq_left.2 hST]
  exact hψ

/-- Every slice of `v ∈ H¹_par(Q_ρ)` at a time of `(-σ², 0]` is in `L²(B_σ)` when `4dσ ≤ ρ`. -/
theorem memLp_slice_ball_of_le (hd : 0 < d) {ρ σ : ℝ} (hσ : 0 < σ) (h : 4 * d * σ ≤ ρ)
    (v : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-ρ ^ 2) 0)) {s : ℝ}
    (hs : s ∈ Ioc (-σ ^ 2) (0 : ℝ)) :
    MemLp (fun x => v.toFun (x, s)) 2 (volume.restrict (ball (0 : Vec d) σ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hσρ : σ ≤ ρ := by nlinarith
  have hρ : 0 < ρ := hσ.trans_le hσρ
  have hs' : s ∈ Ioc (-ρ ^ 2) 0 :=
    Ioc_subset_Ioc_left (neg_le_neg (pow_le_pow_left₀ hσ.le hσρ 2)) hs
  refine (memLp_slice_cube_caloricCompact hd hρ v hs').mono_measure
    (Measure.restrict_mono (ball_subset_cube_of_two_mul_le ?_) le_rfl)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **`weakCont` in the limit**: a uniform limit, in `L²(B)` of the slices, of functions with
continuous pairings `t ↦ ∫_B F_m(t) ψ` has continuous pairings. -/
theorem caloricLimit_pairing_continuousOn {B : Set (Vec d)} {I : Set ℝ}
    {F : ℕ → Vec d × ℝ → ℝ} {u : Vec d × ℝ → ℝ} {ψ : Vec d → ℝ}
    (hψ : MemLp ψ 2 (volume.restrict B))
    (hF : ∀ᶠ m in atTop, ContinuousOn (fun t => ∫ x in B, F m (x, t) * ψ x) I ∧
      ∀ t ∈ I, MemLp (fun x => F m (x, t)) 2 (volume.restrict B))
    (hconv : ∀ k : ℕ, ∀ᶠ m in atTop, ∀ t ∈ I,
      eLpNorm (fun x => F m (x, t) - u (x, t)) 2 (volume.restrict B) ≤ 2⁻¹ ^ k) :
    ContinuousOn (fun t => ∫ x in B, u (x, t) * ψ x) I := by
  refine TendstoUniformlyOn.continuousOn (F := fun m t => ∫ x in B, F m (x, t) * ψ x) ?_
    (hF.mono fun m hm => hm.1).frequently
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set P := Real.sqrt (∫ x in B, ψ x ^ 2) + 1
  have hP : 0 < P := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hP) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [hF, hconv k] with m hm hmk t ht
  have hle := hmk t ht
  have hFm := hm.2 t ht
  have hg : MemLp (fun x => F m (x, t) - u (x, t)) 2 (volume.restrict B) :=
    lt_of_le_of_lt hle (pow_inv_two_ne_top k).lt_top
  have hu2 : MemLp (fun x => u (x, t)) 2 (volume.restrict B) := by
    have e2 : (fun x => u (x, t)) =
        (fun x => F m (x, t)) - fun x => F m (x, t) - u (x, t) := by
      funext x; simp
    rw [e2]
    exact hFm.sub hg
  have h1 : Integrable (fun x => u (x, t) * ψ x) (volume.restrict B) := hu2.integrable_mul hψ
  have h2 : Integrable (fun x => F m (x, t) * ψ x) (volume.restrict B) :=
    hFm.integrable_mul hψ
  rw [dist_eq_norm, Real.norm_eq_abs, ← integral_sub h1 h2]
  have e : (fun x => u (x, t) * ψ x - F m (x, t) * ψ x) =
      fun x => -((F m (x, t) - u (x, t)) * ψ x) := by
    funext x; ring
  rw [e, integral_neg, abs_neg]
  have hcs := sq_integral_mul_le_lim hg hψ
  have hgl : Real.sqrt (∫ x in B, (F m (x, t) - u (x, t)) ^ 2) ≤ (1 / 2) ^ k := by
    rw [eLpNorm_two_eq_sqrt_integral_lim hg, ← ofReal_half_pow] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  calc |∫ x in B, (F m (x, t) - u (x, t)) * ψ x|
      ≤ Real.sqrt ((∫ x in B, (F m (x, t) - u (x, t)) ^ 2) * ∫ x in B, ψ x ^ 2) :=
        Real.abs_le_sqrt hcs
    _ = Real.sqrt (∫ x in B, (F m (x, t) - u (x, t)) ^ 2) *
        Real.sqrt (∫ x in B, ψ x ^ 2) :=
        Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _) _
    _ ≤ (1 / 2) ^ k * P :=
        mul_le_mul hgl (by linarith) (Real.sqrt_nonneg _) (by positivity)
    _ < ε := by rwa [lt_div_iff₀ hP] at hk

/-- **The slice fields of the limit.** In the setting of `caloricLimit_strong`, on
`Q_{σ_j}`, `σ_j = r_j/(4d)/(4d)`: `u ∈ L²(Q_{σ_j})` (`memL2`), every slice of `(-σ_j², 0]` is
in `L²(B_{σ_j})` (`sliceL2loc`), and the pairings `t ↦ ∫_{B_{σ_j}} u(t) ψ`, `ψ ∈ L²_c(B_{σ_j})`,
are continuous on `(-σ_j², 0]` (`weakCont`). -/
theorem caloricLimit_slice_fields (hd : 0 < d) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hrm : Monotone r)
    (w : ∀ n, PDE.ParH1Function (ball (0 : Vec d) (r n)) (Ioc (-r n ^ 2) 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : Vec d × ℝ → ℝ} (j : ℕ)
    (hu : AEStronglyMeasurable u
        (volume.restrict (parabolicCylinder d (r j / (4 * d) / (4 * d)))) ∧
      (∀ k m, j ≤ k → k ≤ m → eLpNorm ((w (φ m)).toFun - u) 2
        (volume.restrict (parabolicCylinder d (r j / (4 * d) / (4 * d)))) ≤ 2⁻¹ ^ k) ∧
      ∀ s ∈ Ioc (-(r j / (4 * d) / (4 * d)) ^ 2) (0 : ℝ),
        AEStronglyMeasurable (fun x => u (x, s))
          (volume.restrict (ball (0 : Vec d) (r j / (4 * d) / (4 * d)))) ∧
        ∀ k m, j ≤ k → k ≤ m → eLpNorm (fun x => (w (φ m)).toFun (x, s) - u (x, s)) 2
          (volume.restrict (ball (0 : Vec d) (r j / (4 * d) / (4 * d)))) ≤ 2⁻¹ ^ k) :
    MemLp u 2 (volume.restrict (parabolicCylinder d (r j / (4 * d) / (4 * d)))) ∧
    (∀ s ∈ Ioc (-(r j / (4 * d) / (4 * d)) ^ 2) (0 : ℝ),
      MemLp (fun x => u (x, s)) 2
        (volume.restrict (ball (0 : Vec d) (r j / (4 * d) / (4 * d))))) ∧
    ∀ ψ : Vec d → ℝ, PDE.IsL2c (ball (0 : Vec d) (r j / (4 * d) / (4 * d))) ψ →
      ContinuousOn (fun t => ∫ x in ball (0 : Vec d) (r j / (4 * d) / (4 * d)), u (x, t) * ψ x)
        (Ioc (-(r j / (4 * d) / (4 * d)) ^ 2) 0) := by
  obtain ⟨-, hjoint, hslice⟩ := hu
  set σ := r j / (4 * d) / (4 * d) with hσdef
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd4 : (1 : ℝ) ≤ 4 * d := by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have hσ : 0 < σ := div_pos (div_pos (hr j) (by positivity)) (by positivity)
  have hσr : ∀ m, j ≤ m → 4 * d * σ ≤ r (φ m) := fun m h => by
    rw [hσdef, mul_div_cancel₀ _ (by positivity : (4 * d : ℝ) ≠ 0)]
    exact (div_le_self (hr j).le hd4).trans (hrm (le_trans h (hφ.id_le m)))
  have hσr' : ∀ m, j ≤ m → σ ≤ r (φ m) := fun m h => by
    have := hσr m h
    nlinarith
  have hball : ∀ m, j ≤ m → ball (0 : Vec d) σ ⊆ ball 0 (r (φ m)) := fun m h x hx =>
    lt_of_lt_of_le hx (hσr' m h)
  have hIoc : ∀ m, j ≤ m → Ioc (-σ ^ 2) (0 : ℝ) ⊆ Ioc (-r (φ m) ^ 2) 0 := fun m h =>
    Ioc_subset_Ioc_left (neg_le_neg (pow_le_pow_left₀ hσ.le (hσr' m h) 2))
  refine ⟨?_, fun s hs => ?_, fun ψ hψ => ?_⟩
  · exact memLp_two_of_eLpNorm_sub_le ((w (φ j)).memL2.mono_measure (Measure.restrict_mono
      (prod_mono (hball j le_rfl) (hIoc j le_rfl)) le_rfl)) (pow_inv_two_ne_top j)
      (hjoint j j le_rfl le_rfl)
  · obtain ⟨-, hbd⟩ := hslice s hs
    exact memLp_two_of_eLpNorm_sub_le (f := fun x => (w (φ j)).toFun (x, s))
      (memLp_slice_ball_of_le hd hσ (hσr j le_rfl) (w (φ j)) hs)
      (pow_inv_two_ne_top j) (hbd j j le_rfl le_rfl)
  · obtain ⟨hψ2, K, hKc, hKU, hK0⟩ := hψ
    have hψ2' : MemLp ψ 2 (volume.restrict (ball (0 : Vec d) σ)) := hψ2
    refine caloricLimit_pairing_continuousOn (F := fun m => (w (φ m)).toFun) hψ2' ?_ ?_
    · filter_upwards [eventually_ge_atTop j] with m hm
      refine ⟨?_, fun t ht => memLp_slice_ball_of_le hd hσ (hσr m hm) (w (φ m)) ht⟩
      have hψr : PDE.IsL2c (ball (0 : Vec d) (r (φ m))) ψ :=
        ⟨memLp_restrict_of_zero_off (measurableSet_ball_lim 0 σ) hKU (hball m hm) hK0 hψ2',
          K, hKc, hKU.trans (hball m hm), hK0⟩
      refine ((w (φ m)).weakCont ψ hψr).mono (hIoc m hm) |>.congr fun t _ => ?_
      exact PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off' (hball m hm)
        hKc.isClosed.measurableSet hKU fun x hx => by simp [hK0 x hx]
    · intro k
      filter_upwards [eventually_ge_atTop (max k j)] with m hm t ht
      exact le_trans ((hslice t ht).2 (max k j) m (le_max_right _ _) hm)
        (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) (le_max_left _ _))

/-! ## Weak compactness in `L²` -/

private theorem inner_toLp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 2 μ) {k : α → ℝ} (hk : MemLp k 2 μ) :
    inner ℝ g (hk.toLp k) = ∫ a, (g : α → ℝ) a * k a ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hk.coeFn_toLp] with a ha
  rw [ha, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Weak compactness in `L²`** (the step "weak compactness in H¹" of the print, AKM 6127-6131,
for the gradients): a bounded sequence of `L²(μ)` has a weakly convergent subsequence. This is
the sequential Banach–Alaoglu theorem in the separable Hilbert space `L²(μ)`
(`WeakDual.isSeqCompact_closedBall`), with the Riesz representation of the limit. -/
theorem exists_subseq_weakLimit_L2 {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [SFinite μ] {f : ℕ → α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ n, eLpNorm (f n) 2 μ ≤ ENNReal.ofReal B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : α → ℝ, MemLp G 2 μ ∧
      ∀ h : α → ℝ, MemLp h 2 μ →
        Tendsto (fun n => ∫ x, f (φ n) x * h x ∂μ) atTop (𝓝 (∫ x, G x * h x ∂μ)) := by
  let x : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n)
  let y : ℕ → WeakDual ℝ (Lp ℝ 2 μ) := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (x n))
  have hy : ∀ n, y n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 μ)) B := by
    intro n
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, y,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map, x, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hB (hfB n)
  obtain ⟨a, -, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 μ) 0 B hy
  refine ⟨φ, hφ, ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (WeakDual.toStrongDual a) :
    Lp ℝ 2 μ), Lp.memLp _, fun h hh => ?_⟩
  have hev := ((WeakDual.eval_continuous (hh.toLp h)).tendsto a).comp hlim
  have e1 : ∀ n, ((fun x' : WeakDual ℝ (Lp ℝ 2 μ) => x' (hh.toLp h)) ∘ (y ∘ φ)) n =
      ∫ z, f (φ n) z * h z ∂μ := by
    intro n
    show InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (x (φ n)) (hh.toLp h) = _
    rw [InnerProductSpace.toDual_apply_apply, inner_toLp_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hf (φ n)).coeFn_toLp] with z hz
    rw [hz]
  have e2 : a (hh.toLp h) = ∫ z, ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm
      (WeakDual.toStrongDual a) : α → ℝ) z * h z ∂μ := by
    rw [← inner_toLp_eq_integral, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← e2]
  exact hev.congr e1

/-- Weak compactness in `L²` for vector fields, one coordinate after the other. -/
theorem exists_subseq_weakLimit_L2_vec {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [SFinite μ] {f : ℕ → α → Vec d}
    (hf : ∀ n i, MemLp (fun x => f n x i) 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ n i, eLpNorm (fun x => f n x i) 2 μ ≤ ENNReal.ofReal B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : α → Vec d, (∀ i, MemLp (fun x => G x i) 2 μ) ∧
      ∀ i (h : α → ℝ), MemLp h 2 μ →
        Tendsto (fun n => ∫ x, f (φ n) x i * h x ∂μ) atTop (𝓝 (∫ x, G x i * h x ∂μ)) := by
  have key : ∀ k : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Gs : Fin d → α → ℝ, ∀ i : Fin d,
      i.val < k → MemLp (Gs i) 2 μ ∧ ∀ h : α → ℝ, MemLp h 2 μ →
        Tendsto (fun n => ∫ x, f (φ n) x i * h x ∂μ) atTop (𝓝 (∫ x, Gs i x * h x ∂μ)) := by
    intro k
    induction k with
    | zero => exact ⟨id, strictMono_id, fun _ _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨φ, hφ, Gs, hGs⟩ := ih
      by_cases hk : k < d
      · obtain ⟨χ, hχ, G0, hG0, hlim⟩ := exists_subseq_weakLimit_L2
          (f := fun n x => f (φ n) x ⟨k, hk⟩) (fun n => hf _ _) hB (fun n => hfB _ _)
        refine ⟨φ ∘ χ, hφ.comp hχ, Function.update Gs ⟨k, hk⟩ G0, fun i hi => ?_⟩
        by_cases hik : i = ⟨k, hk⟩
        · subst hik
          simp only [Function.update_self]
          exact ⟨hG0, hlim⟩
        · have hi' : i.val < k := by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
            · exact h
            · exact absurd (Fin.ext h) hik
          simp only [Function.update_of_ne hik]
          obtain ⟨h1, h2⟩ := hGs i hi'
          exact ⟨h1, fun h hh => (h2 h hh).comp hχ.tendsto_atTop⟩
      · exact ⟨φ, hφ, Gs, fun i hi => hGs i (lt_of_lt_of_le i.isLt (not_lt.1 hk))⟩
  obtain ⟨φ, hφ, Gs, hGs⟩ := key d
  exact ⟨φ, hφ, fun x i => Gs i x, fun i => (hGs i i.isLt).1, fun i => (hGs i i.isLt).2⟩

/-! ## The weak gradient of the limit on almost every slice -/

private theorem restrict_cyl_eq_prod (σ : ℝ) :
    volume.restrict (parabolicCylinder d σ) =
      (volume.restrict (ball (0 : Vec d) σ)).prod (volume.restrict (Ioc (-σ ^ 2) (0 : ℝ))) := by
  show volume.restrict (ball (0 : Vec d) σ ×ˢ Ioc (-σ ^ 2) (0 : ℝ)) = _
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private theorem isFiniteMeasure_cyl {σ : ℝ} (hσ : 0 < σ) :
    IsFiniteMeasure (volume.restrict (parabolicCylinder d σ)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (ENNReal.toReal_pos_iff.1 (volume_real_parabolicCylinder_pos (d := d) hσ)).2⟩

/-- Fubini on `Q_σ = B_σ × (-σ², 0]`, with the time outside. -/
private theorem slices_fubini {σ : ℝ} {f : Vec d × ℝ → ℝ}
    (hf : Integrable f (volume.restrict (parabolicCylinder d σ))) :
    Integrable (fun t => ∫ x in ball (0 : Vec d) σ, f (x, t))
        (volume.restrict (Ioc (-σ ^ 2) 0)) ∧
    ∀ A : Set ℝ, MeasurableSet A →
      ∫ t in A, (∫ x in ball (0 : Vec d) σ, f (x, t)) ∂(volume.restrict (Ioc (-σ ^ 2) 0)) =
        ∫ z in parabolicCylinder d σ, (univ ×ˢ A).indicator f z := by
  rw [restrict_cyl_eq_prod] at hf ⊢
  refine ⟨hf.integral_prod_right, fun A hA => ?_⟩
  rw [integral_prod_symm _ (hf.indicator (MeasurableSet.univ.prod hA)),
    ← integral_indicator hA]
  congr 1
  funext t
  by_cases ht : t ∈ A
  · simp [Set.indicator, ht]
  · simp [Set.indicator, ht]

/-- Strong `L²` convergence passes to the pairings. -/
theorem tendsto_integral_mul_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {u h : α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (hu : MemLp u 2 μ) (hh : MemLp h 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (f n - u) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * h x ∂μ) atTop (𝓝 (∫ x, u x * h x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim' : Tendsto (fun n => (eLpNorm (f n - u) 2 μ).toReal *
      Real.sqrt (∫ x, h x ^ 2 ∂μ)) atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).mul_const
      (Real.sqrt (∫ x, h x ^ 2 ∂μ))
    simpa using this
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim'
  have hg : MemLp (f n - u) 2 μ := (hf n).sub hu
  have i1 : Integrable (fun x => f n x * h x) μ := (hf n).integrable_mul hh
  have i2 : Integrable (fun x => u x * h x) μ := hu.integrable_mul hh
  rw [← integral_sub i1 i2, Real.norm_eq_abs]
  have e : (fun x => f n x * h x - u x * h x) = fun x => (f n - u) x * h x := by
    funext x; simp only [Pi.sub_apply]; ring
  rw [e, eLpNorm_two_eq_sqrt_integral_lim hg, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
  exact Real.abs_le_sqrt (sq_integral_mul_le_lim hg hh)

/-- **The slice identity in the limit.** Caloric-free part of step 2: if `v_n → u` in
`L²(Q_σ)` and `∇v_n → G` weakly in `L²(Q_σ)`, then for each test `ψ ∈ C_c^∞(B_σ)` and
almost every `t ∈ (-σ², 0]`, `∫_{B_σ} u(t) ∂_iψ = -∫_{B_σ} G_i(t) ψ`. The identity of each
`v_n(t)` is integrated against indicators of time sets and passed to the limit (strongly in
`v`, weakly in `∇v`). -/
theorem caloricLimit_slice_identity {σ : ℝ} (hσ : 0 < σ)
    (v : ℕ → PDE.ParH1Function (ball (0 : Vec d) σ) (Ioc (-σ ^ 2) 0))
    {u : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d}
    (hu : MemLp u 2 (volume.restrict (parabolicCylinder d σ)))
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (parabolicCylinder d σ)))
    (hstrong : Tendsto (fun n => eLpNorm ((v n).toFun - u) 2
      (volume.restrict (parabolicCylinder d σ))) atTop (𝓝 0))
    (hweak : ∀ i (h : Vec d × ℝ → ℝ), MemLp h 2 (volume.restrict (parabolicCylinder d σ)) →
      Tendsto (fun n => ∫ z in parabolicCylinder d σ, (v n).grad z i * h z) atTop
        (𝓝 (∫ z in parabolicCylinder d σ, G z i * h z)))
    (i : Fin d) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψB : tsupport ψ ⊆ ball 0 σ) :
    ∀ᵐ t ∂(volume.restrict (Ioc (-σ ^ 2) (0 : ℝ))),
      ∫ x in ball (0 : Vec d) σ, u (x, t) * fderiv ℝ ψ x (PDE.basisVec i) =
        -∫ x in ball (0 : Vec d) σ, G (x, t) i * ψ x := by
  have hfin := isFiniteMeasure_cyl (d := d) hσ
  set D1 : Vec d → ℝ := fun x => fderiv ℝ ψ x (PDE.basisVec i)
  have hD1 : Continuous D1 := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C1, hC1⟩ := (hψc.fderiv_apply (𝕜 := ℝ) (PDE.basisVec i)).exists_bound_of_continuous hD1
  obtain ⟨C0, hC0⟩ := hψc.exists_bound_of_continuous hψ.continuous
  -- the bounded tests on `Q_σ`
  have hH : ∀ (g : Vec d → ℝ), Continuous g → (∀ x, ‖g x‖ ≤ C1 ∨ ‖g x‖ ≤ C0) →
      ∀ A : Set ℝ, MeasurableSet A → MemLp ((univ ×ˢ A).indicator fun z => g z.1) 2
        (volume.restrict (parabolicCylinder d σ)) := by
    intro g hg hgb A hA
    refine MemLp.of_bound (((hg.comp continuous_fst).aestronglyMeasurable).indicator
      (MeasurableSet.univ.prod hA)) (max C1 C0) (Eventually.of_forall fun z => ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rcases hgb z.1 with h | h
    · exact h.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  have hH1 := hH D1 hD1 fun x => Or.inl (hC1 x)
  have hH2 := hH ψ hψ.continuous fun x => Or.inr (hC0 x)
  -- integrability of the two terms
  have hint : ∀ (f : Vec d × ℝ → ℝ) (g : Vec d → ℝ),
      MemLp f 2 (volume.restrict (parabolicCylinder d σ)) → Continuous g →
      (∀ x, ‖g x‖ ≤ C1 ∨ ‖g x‖ ≤ C0) →
      Integrable (fun z => f z * g z.1) (volume.restrict (parabolicCylinder d σ)) := by
    intro f g hf hg hgb
    have h := hf.integrable_mul (hH g hg hgb univ MeasurableSet.univ)
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp
  -- the identity for one function and its gradient, in the form `∫_A (...) = ∫_Q ...`
  have hset : ∀ (f : Vec d × ℝ → ℝ) (g : Vec d × ℝ → ℝ),
      MemLp f 2 (volume.restrict (parabolicCylinder d σ)) →
      MemLp g 2 (volume.restrict (parabolicCylinder d σ)) →
      Integrable (fun t => (∫ x in ball (0 : Vec d) σ, f (x, t) * D1 x) +
        ∫ x in ball (0 : Vec d) σ, g (x, t) * ψ x) (volume.restrict (Ioc (-σ ^ 2) 0)) ∧
      ∀ A : Set ℝ, MeasurableSet A →
        ∫ t in A, ((∫ x in ball (0 : Vec d) σ, f (x, t) * D1 x) +
          ∫ x in ball (0 : Vec d) σ, g (x, t) * ψ x) ∂(volume.restrict (Ioc (-σ ^ 2) 0)) =
        (∫ z in parabolicCylinder d σ, f z * (univ ×ˢ A).indicator (fun z => D1 z.1) z) +
          ∫ z in parabolicCylinder d σ, g z * (univ ×ˢ A).indicator (fun z => ψ z.1) z := by
    intro f g hf hg
    obtain ⟨i1, e1⟩ := slices_fubini (hint f D1 hf hD1 fun x => Or.inl (hC1 x))
    obtain ⟨i2, e2⟩ := slices_fubini (hint g ψ hg hψ.continuous fun x => Or.inr (hC0 x))
    refine ⟨i1.add i2, fun A hA => ?_⟩
    rw [integral_add i1.integrableOn i2.integrableOn, e1 A hA, e2 A hA]
    congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun z => ?_) <;>
      simp only [Set.indicator_mul_right]
  obtain ⟨hFi, hFA⟩ := hset u (fun z => G z i) hu (hG i)
  have hzero : (fun t => (∫ x in ball (0 : Vec d) σ, u (x, t) * D1 x) +
      ∫ x in ball (0 : Vec d) σ, G (x, t) i * ψ x) =ᵐ[volume.restrict (Ioc (-σ ^ 2) 0)] 0 := by
    refine hFi.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ => ?_
    rw [hFA A hA]
    -- the same quantity for `v n` vanishes, and converges
    have hvn : ∀ n, (∫ z in parabolicCylinder d σ,
        (v n).toFun z * (univ ×ˢ A).indicator (fun z => D1 z.1) z) +
        ∫ z in parabolicCylinder d σ,
          (v n).grad z i * (univ ×ˢ A).indicator (fun z => ψ z.1) z = 0 := by
      intro n
      obtain ⟨-, hA'⟩ := hset (v n).toFun (fun z => (v n).grad z i) (v n).memL2
        ((v n).gradMemL2 i)
      rw [← hA' A hA]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae
        (show ∀ᵐ t ∂(volume.restrict (Ioc (-σ ^ 2) (0 : ℝ))),
          PDE.HasWeakGradientOn (ball (0 : Vec d) σ) (PDE.parSlice (v n).toFun t)
            (PDE.parSlice (v n).grad t) from (v n).sliceWeakGradient)] with t ht
      have h := ht i ψ hψ hψc hψB
      simp only [PDE.parSlice] at h
      simp only [Pi.zero_apply, D1, h]
      ring
    have hlim := (tendsto_integral_mul_of_tendsto_eLpNorm (fun n => (v n).memL2) hu
      (hH1 A hA) hstrong).add (hweak i _ (hH2 A hA))
    have hlim0 := hlim.congr hvn
    exact (tendsto_nhds_unique tendsto_const_nhds hlim0).symm
  filter_upwards [hzero] with t ht
  simp only [Pi.zero_apply] at ht
  linarith

/-- The compact sets `E_k = {|x| ≤ σ - σ/(k+2)}` exhausting `B_σ`. -/
private theorem compact_exhaust_ball {σ : ℝ} (hσ : 0 < σ) :
    (∀ k : ℕ, IsCompact {x : Vec d | euclideanNorm x ≤ σ - σ / (k + 2)} ∧
      {x : Vec d | euclideanNorm x ≤ σ - σ / (k + 2)} ⊆ ball 0 σ) ∧
    ∀ K : Set (Vec d), IsCompact K → K ⊆ ball 0 σ →
      ∃ k : ℕ, K ⊆ {x : Vec d | euclideanNorm x ≤ σ - σ / (k + 2)} := by
  have hc : Continuous fun y : Vec d => euclideanNorm y := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  refine ⟨fun k => ⟨?_, fun x hx => ?_⟩, fun K hK hKB => ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨σ, fun x hx => ?_⟩
    have hx' : euclideanNorm x ≤ σ - σ / (k + 2) := hx
    have hk : 0 ≤ σ / ((k : ℝ) + 2) := by positivity
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hσ.le).2 fun i => ?_
    rw [Real.norm_eq_abs]
    linarith [coordinate_abs_le_euclideanNorm x i]
  · have hx' : euclideanNorm x ≤ σ - σ / (k + 2) := hx
    have hk : 0 < σ / ((k : ℝ) + 2) := by positivity
    show euclideanNorm (x - 0) < σ
    rw [sub_zero]
    linarith
  · rcases K.eq_empty_or_nonempty with h | hne
    · exact ⟨0, by simp [h]⟩
    obtain ⟨x0, hx0K, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
    have hx0 : euclideanNorm x0 < σ := by
      have h := hKB hx0K
      have h' : euclideanNorm (x0 - 0) < σ := h
      rwa [sub_zero] at h'
    obtain ⟨k, hk⟩ := exists_nat_gt (σ / (σ - euclideanNorm x0))
    refine ⟨k, fun x hx => ?_⟩
    have h1 : euclideanNorm x ≤ euclideanNorm x0 := hmax hx
    have hpos : 0 < σ - euclideanNorm x0 := sub_pos.2 hx0
    have h2 : σ / ((k : ℝ) + 2) ≤ σ - euclideanNorm x0 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hk
      nlinarith
    show euclideanNorm x ≤ σ - σ / (k + 2)
    linarith

/-- **`sliceWeakGradient` of the limit** (ball version of the countable family of `C¹` jets of
`cauchyClosure_ae_sliceWeakGradient`): if for each test `ψ ∈ C_c^∞(B_σ)` the identity
`∫ u(t) ∂_iψ = -∫ G_i(t) ψ` holds for a.e. `t`, then for a.e. `t` it holds for every test, that
is, `G(·, t)` is the weak gradient of `u(·, t)` on `B_σ`. -/
theorem caloricLimit_ae_hasWeakGradient {σ : ℝ} (hσ : 0 < σ) {ν : Measure ℝ}
    {u : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d}
    (hident : ∀ (i : Fin d) (ψ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball 0 σ → ∀ᵐ t ∂ν,
        ∫ x in ball (0 : Vec d) σ, u (x, t) * fderiv ℝ ψ x (PDE.basisVec i) =
          -∫ x in ball (0 : Vec d) σ, G (x, t) i * ψ x)
    (hint : ∀ᵐ t ∂ν, IntegrableOn (fun x => u (x, t)) (ball (0 : Vec d) σ) ∧
      ∀ i, IntegrableOn (fun x => G (x, t) i) (ball (0 : Vec d) σ)) :
    ∀ᵐ t ∂ν, PDE.HasWeakGradientOn (ball (0 : Vec d) σ) (PDE.parSlice u t)
      (PDE.parSlice G t) := by
  obtain ⟨hE, hexh⟩ := compact_exhaust_ball (d := d) hσ
  set E : ℕ → Set (Vec d) := fun k => {x : Vec d | euclideanNorm x ≤ σ - σ / (k + 2)}
  let jet : ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → C(Vec d, ℝ × Vec d) := fun ψ hψ =>
    ⟨fun x => (ψ x, fun i => fderiv ℝ ψ x (PDE.basisVec i)),
      hψ.continuous.prodMk (continuous_pi fun i =>
        (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)⟩
  let J : ℕ → Set C(Vec d, ℝ × Vec d) := fun k => {j | ∃ ψ : Vec d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ tsupport ψ ⊆ E k ∧
      ∀ x, j x = (ψ x, fun i => fderiv ℝ ψ x (PDE.basisVec i))}
  have hsep := fun k : ℕ => TopologicalSpace.exists_countable_dense (J k)
  choose D hDc hDd using hsep
  have hDcount : ∀ k, Countable (D k) := fun k => (hDc k).to_subtype
  let ψof : ∀ k, J k → Vec d → ℝ := fun k j => Classical.choose j.2
  have hψof : ∀ k (j : J k), ContDiff ℝ (⊤ : ℕ∞) (ψof k j) ∧ tsupport (ψof k j) ⊆ E k ∧
      ∀ x, (j : C(Vec d, ℝ × Vec d)) x =
        (ψof k j x, fun i => fderiv ℝ (ψof k j) x (PDE.basisVec i)) :=
    fun k j => Classical.choose_spec j.2
  have hgood : ∀ᵐ t ∂ν, ∀ k, ∀ j : D k, ∀ i : Fin d,
      ∫ x in ball (0 : Vec d) σ, u (x, t) * fderiv ℝ (ψof k j) x (PDE.basisVec i) =
        -∫ x in ball (0 : Vec d) σ, G (x, t) i * ψof k j x := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro i
    have hs := hψof k (j : J k)
    exact hident i _ hs.1 (HasCompactSupport.of_support_subset_isCompact (hE k).1
      ((subset_tsupport _).trans hs.2.1)) (hs.2.1.trans (hE k).2)
  filter_upwards [hgood, hint] with t ht hti
  intro i ψ hψ hψc hψB
  obtain ⟨huB, hGB⟩ := hti
  obtain ⟨k, hk⟩ := hexh _ hψc hψB
  have hEk := hE k
  set B := E k
  have hBm : MeasurableSet B := hEk.1.isClosed.measurableSet
  have huE : IntegrableOn (fun x => u (x, t)) B := huB.mono_set hEk.2
  have hgE : IntegrableOn (fun x => G (x, t) i) B := (hGB i).mono_set hEk.2
  -- integrals over `B_σ` of functions vanishing off `E_k`
  have hball : ∀ F : Vec d → ℝ, (∀ x, x ∉ B → F x = 0) →
      ∫ x in ball (0 : Vec d) σ, F x = ∫ x in B, F x := fun F hF =>
    (PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off' hEk.2 hBm subset_rfl hF).symm
  have hzero : ∀ φ : Vec d → ℝ, tsupport φ ⊆ B → ∀ x, x ∉ B → φ x = 0 := fun φ h x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (h h')
  have hdzero : ∀ φ : Vec d → ℝ, tsupport φ ⊆ B → ∀ x, x ∉ B →
      fderiv ℝ φ x (PDE.basisVec i) = 0 := fun φ h x hx => by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h' => hx (h h')]
    rfl
  show ∫ x in ball (0 : Vec d) σ, u (x, t) * fderiv ℝ ψ x (PDE.basisVec i) =
    -∫ x in ball (0 : Vec d) σ, G (x, t) i * ψ x
  rw [hball _ fun x hx => by simp [hdzero ψ hk x hx], hball _ fun x hx => by simp [hzero ψ hk x hx]]
  let j₀ : J k := ⟨jet ψ hψ, ψ, hψ, hk, fun x => rfl⟩
  have hcl : j₀ ∈ closure (D k) := (hDd k).closure_eq ▸ Set.mem_univ _
  obtain ⟨js, hjsD, hjs⟩ := mem_closure_iff_seq_limit.1 hcl
  let ψs : ℕ → Vec d → ℝ := fun n => ψof k (js n)
  have hψs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψs n) ∧ tsupport (ψs n) ⊆ B ∧
      ∀ x, ((js n : J k) : C(Vec d, ℝ × Vec d)) x =
        (ψs n x, fun i => fderiv ℝ (ψs n) x (PDE.basisVec i)) := fun n => hψof k (js n)
  have hjsC : Tendsto (fun n => ((js n : J k) : C(Vec d, ℝ × Vec d))) atTop
      (𝓝 (jet ψ hψ)) := (continuous_subtype_val.tendsto j₀).comp hjs
  have hpt : ∀ x, Tendsto (fun n => ((js n : J k) : C(Vec d, ℝ × Vec d)) x) atTop
      (𝓝 (jet ψ hψ x)) := fun x => ((continuous_eval_const x).tendsto _).comp hjsC
  have hpt0 : ∀ x, Tendsto (fun n => ψs n x) atTop (𝓝 (ψ x)) := by
    intro x
    have hx := (continuous_fst.tendsto _).comp (hpt x)
    simpa [Function.comp_def, (hψs _).2.2 x, jet] using hx
  have hpt1 : ∀ x, Tendsto (fun n => fderiv ℝ (ψs n) x (PDE.basisVec i)) atTop
      (𝓝 (fderiv ℝ ψ x (PDE.basisVec i))) := by
    intro x
    have hx := ((continuous_apply i).tendsto _).comp ((continuous_snd.tendsto _).comp (hpt x))
    simpa [Function.comp_def, (hψs _).2.2 x, jet] using hx
  obtain ⟨M, hM⟩ := hEk.1.exists_bound_of_continuousOn (jet ψ hψ).continuous.continuousOn
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hjsC) B hEk.1
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  have hbd : ∀ᶠ n in atTop, ∀ x ∈ B,
      ‖((js n : J k) : C(Vec d, ℝ × Vec d)) x‖ ≤ M + 1 := by
    filter_upwards [hunif 1 one_pos] with n hn x hx
    have hn' := hn x hx
    rw [dist_comm, dist_eq_norm] at hn'
    calc _ = ‖(((js n : J k) : C(Vec d, ℝ × Vec d)) x - jet ψ hψ x) + jet ψ hψ x‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 + M := add_le_add hn'.le (hM x hx)
      _ = M + 1 := add_comm _ _
  have hbd0 : ∀ᶠ n in atTop, ∀ x ∈ B, |ψs n x| ≤ M + 1 := by
    filter_upwards [hbd] with n hn x hx
    have hx' := (norm_fst_le _).trans (hn x hx)
    simpa [(hψs n).2.2 x] using hx'
  have hbd1 : ∀ᶠ n in atTop, ∀ x ∈ B, |fderiv ℝ (ψs n) x (PDE.basisVec i)| ≤ M + 1 := by
    filter_upwards [hbd] with n hn x hx
    have hx' := ((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans (hn x hx)
    simpa [(hψs n).2.2 x] using hx'
  have hseq : ∀ n, (∫ x in B, u (x, t) * fderiv ℝ (ψs n) x (PDE.basisVec i)) +
      ∫ x in B, G (x, t) i * ψs n x = 0 := by
    intro n
    have hn := ht k ⟨js n, hjsD n⟩ i
    rw [hball _ fun x hx => mul_eq_zero.2 (Or.inr (hdzero _ (hψs n).2.1 x hx)),
      hball _ fun x hx => mul_eq_zero.2 (Or.inr (hzero _ (hψs n).2.1 x hx))] at hn
    change (∫ x in B, u (x, t) * fderiv ℝ (ψs n) x (PDE.basisVec i)) =
      -∫ x in B, G (x, t) i * ψs n x at hn
    rw [hn]
    ring
  have hlim1 : Tendsto (fun n => ∫ x in B, u (x, t) * fderiv ℝ (ψs n) x (PDE.basisVec i))
      atTop (𝓝 (∫ x in B, u (x, t) * fderiv ℝ ψ x (PDE.basisVec i))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (M + 1) * ‖u (x, t)‖) ?_ ?_ (huE.norm.const_mul _) ?_
    · exact Eventually.of_forall fun n => huE.aestronglyMeasurable.mul
        ((hψs n).1.continuous_fderiv (by simp) |>.clm_apply
          continuous_const).aestronglyMeasurable
    · filter_upwards [hbd1] with n hn
      filter_upwards [ae_restrict_mem hBm] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa using hn x hx) (norm_nonneg _)
    · exact Eventually.of_forall fun x => (hpt1 x).const_mul _
  have hlim2 : Tendsto (fun n => ∫ x in B, G (x, t) i * ψs n x) atTop
      (𝓝 (∫ x in B, G (x, t) i * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (M + 1) * ‖G (x, t) i‖) ?_ ?_ (hgE.norm.const_mul _) ?_
    · exact Eventually.of_forall fun n => hgE.aestronglyMeasurable.mul
        (hψs n).1.continuous.aestronglyMeasurable
    · filter_upwards [hbd0] with n hn
      filter_upwards [ae_restrict_mem hBm] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa using hn x hx) (norm_nonneg _)
    · exact Eventually.of_forall fun x => (hpt0 x).const_mul _
  have hsum := hlim1.add hlim2
  simp only [hseq] at hsum
  have h0 := tendsto_nhds_unique tendsto_const_nhds hsum
  linarith

end QSH
