import QuantitativeStochasticHomogenization.AppD.HeatSquareHighSteps
import QuantitativeStochasticHomogenization.AppD.RemarkD6Integer
import QuantitativeStochasticHomogenization.AppD.HeatTaylorPairing
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2

/-!
# Proposition D.2, Step 3: (D.8) for `q ∈ [4, ∞)`

The book (Armstrong–Kuusi–Mourrat, Appendix D, Step 3 of the proof of Proposition D.2) proves,
for `v(t) = Φ(t) ∗ f`, the bound (D.12)
`‖(∫_0^∞ t^k |∇^{k+1} v|²)^{1/2}‖_{L^q} ≤ c_k ‖(∫_0^∞ t^{k−1} |∇^k v|²)^{1/2}‖_{L^q} + C ‖f‖_{L^q}`
by duality with `K_p`, `p = q/(q − 2)` ((D.13)–(D.14)), the comparison step (D.15), the energy
identity with `u = Φ ∗ g`, Hölder's inequality, (D.8) at the exponent `p ∈ (1, 2]` (Step 2),
(D.9) and Lemma D.4, and Young's inequality; (D.8) for `q ≥ 4` follows by induction on `k`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Duality (D.14) -/

/-- **(D.14), by duality and density**: for `r > 1` and `S ≥ 0` with `∫ S^r < ∞`,
`‖S‖_{L^r} = sup_{g ∈ K_p} ∫ S g`, `p = r/(r − 1)`, `K_p` the nonnegative smooth compactly
supported `g` with `‖g‖_{L^p} ≤ 1`; we use the inequality `‖S‖_{L^r} ≤ B` from
`∫ S g ≤ B ‖g‖_{L^p}` for all nonnegative smooth compactly supported `g`.

FILL: the book says "by duality and density". The extremal `h = S^{r−1}` (with
`∫ S h = ‖S‖_r^r`, `‖h‖_p = ‖S‖_r^{r−1}`) is approximated in `L^p` by `g = ψ²`, `ψ` smooth
compactly supported with `‖ψ − h^{1/2}‖_{L^{2p}} ≤ ε` (density of `C_c^∞` in `L^{2p}`); then
`‖g − h‖_p ≤ ‖ψ − h^{1/2}‖_{2p} ‖ψ + h^{1/2}‖_{2p}` (Hölder), and `ε → 0`. -/
theorem lintegral_rpow_le_of_dual {r : ℝ} (hr : 1 < r) {S : Vec d → ℝ≥0∞} (hS : Measurable S)
    (hfin : ∫⁻ x, S x ^ r ≠ ⊤) {B : ℝ≥0∞}
    (hB : ∀ g : Vec d → ℝ, IsSmoothCompact g → (∀ x, 0 ≤ g x) →
      ∫⁻ x, S x * ENNReal.ofReal (g x) ≤
        B * (∫⁻ x, ‖g x‖ₑ ^ (r / (r - 1))) ^ ((r - 1) / r)) :
    (∫⁻ x, S x ^ r) ^ (1 / r) ≤ B := by
  set p : ℝ := r / (r - 1) with hp_def
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hp0 : 0 < p := div_pos hr0 hr1
  have hp1 : 1 < p := by rw [hp_def, one_lt_div hr1]; linarith
  have hpinv : 1 / p = (r - 1) / r := by rw [hp_def]; field_simp
  have hrp : (r - 1) / 2 * (2 * p) = r := by rw [hp_def]; field_simp
  have hsum : 1 / r + 1 / p = 1 := by rw [hpinv]; field_simp; ring
  have hconj : r.HolderConjugate p := by
    rw [Real.holderConjugate_iff_eq_conjExponent hr]
  set I := ∫⁻ x, S x ^ r with hI
  by_cases hI0 : I = 0
  · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact bot_le
  by_cases hBt : B = ⊤
  · rw [hBt]; exact le_top
  set P : ℝ := 2 * p with hP
  have hP0 : 0 < P := by positivity
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal P := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  -- `φ = S^{(r−1)/2}`, so that `φ² = S^{r−1}`
  set φ : Vec d → ℝ := fun x => (S x ^ ((r - 1) / 2)).toReal with hφ
  have hmφ : Measurable φ := (hS.pow_const _).ennreal_toReal
  have hSfin : ∀ᵐ x, S x < ⊤ := by
    filter_upwards [ae_lt_top' (hS.pow_const r).aemeasurable hfin] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos hr0).1 hx
  have hφe : ∀ᵐ x, ‖φ x‖ₑ = S x ^ ((r - 1) / 2) := by
    filter_upwards [hSfin] with x hx
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hx.ne).ne]
  have hφP : ∫⁻ x, ‖φ x‖ₑ ^ P = I := by
    refine lintegral_congr_ae ?_
    filter_upwards [hφe] with x hx
    rw [hx, ← ENNReal.rpow_mul, hrp]
  have hnormP : ∀ u : Vec d → ℝ, AEStronglyMeasurable u volume →
      eLpNorm u (ENNReal.ofReal P) volume = (∫⁻ x, ‖u x‖ₑ ^ P) ^ (1 / P) := fun u hu => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hP0) ENNReal.ofReal_ne_top hu,
      ENNReal.toReal_ofReal hP0.le]
  set a := eLpNorm φ (ENNReal.ofReal P) volume with ha
  have ha_eq : a = I ^ (1 / P) := by rw [ha, hnormP φ hmφ.aestronglyMeasurable, hφP]
  have hIt : I ≠ ⊤ := hfin
  have hat : a ≠ ⊤ := by rw [ha_eq]; exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIt).ne
  have hMemLp : MemLp φ (ENNReal.ofReal P) volume := by
    rw [memLp_iff, ← ha]; exact lt_top_iff_ne_top.2 hat
  -- `S^r = S φ²` almost everywhere
  have hSr : ∀ᵐ x, S x ^ r = S x * ENNReal.ofReal (φ x ^ 2) := by
    filter_upwards [hφe] with x hx
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    change S x ^ r = S x * ‖φ x‖ₑ ^ 2
    rw [hx, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
      show (r - 1) / 2 * 2 = r - 1 by ring,
      show r = 1 + (r - 1) by ring, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hr1.le,
      ENNReal.rpow_one]
    ring_nf
  -- the inequality at a fixed approximation
  have hstep : ∀ ε : ℝ, 0 < ε → I ≤ B * (a + ENNReal.ofReal ε) ^ 2 +
      I ^ (1 / r) * (ENNReal.ofReal ε * (2 * a + ENNReal.ofReal ε)) := by
    intro ε hε
    obtain ⟨ψ, hcψ, hψ, hψε⟩ := hMemLp.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hP1 hε
    have hψs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
    set g : Vec d → ℝ := fun x => ψ x * ψ x with hg
    have hgs : IsSmoothCompact g := ⟨hψ.mul hψ, hcψ.mul_left⟩
    have hg0 : ∀ x, 0 ≤ g x := fun x => mul_self_nonneg _
    have hmψ : Measurable ψ := hψ.continuous.measurable
    set e := eLpNorm (φ - ψ) (ENNReal.ofReal P) volume with he
    -- `‖ψ‖_{2p} ≤ a + e` and `‖φ + ψ‖_{2p} ≤ 2a + e`
    have hψn : eLpNorm ψ (ENNReal.ofReal P) volume ≤ a + e := by
      have h := eLpNorm_sub_le (f := φ) (g := φ - ψ) (μ := volume) hP1
      rwa [sub_sub_cancel] at h
    have hφψn : eLpNorm (φ + ψ) (ENNReal.ofReal P) volume ≤ 2 * a + e := by
      refine (eLpNorm_add_le (f := φ) (g := ψ) (μ := volume) hP1).trans ?_
      calc a + eLpNorm ψ (ENNReal.ofReal P) volume ≤ a + (a + e) := add_le_add le_rfl hψn
        _ = 2 * a + e := by ring
    -- the first term: `∫ S g ≤ B ‖g‖_p = B ‖ψ‖_{2p}²`
    have hT1 : ∫⁻ x, S x * ENNReal.ofReal (g x) ≤ B * (a + e) ^ 2 := by
      refine (hB g hgs hg0).trans ?_
      have hgp : ∫⁻ x, ‖g x‖ₑ ^ (r / (r - 1)) = ∫⁻ x, ‖ψ x‖ₑ ^ P := by
        refine lintegral_congr fun x => ?_
        rw [hg, enorm_mul, ← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← hp_def, hP,
          Nat.cast_ofNat]
      rw [hgp, ← hpinv, show 1 / p = 1 / P * 2 by rw [hP]; field_simp, ENNReal.rpow_mul,
        ← hnormP ψ hmψ.aestronglyMeasurable, ENNReal.rpow_two]
      gcongr
    -- the second term: `∫ S |φ² − g| ≤ ‖S‖_r ‖φ² − g‖_p ≤ ‖S‖_r e (2a + e)`
    have hmD : Measurable fun x => ‖φ x ^ 2 - g x‖ₑ :=
      ((hmφ.pow_const 2).sub (hmψ.mul hmψ)).enorm
    have hT2 : ∫⁻ x, S x * ‖φ x ^ 2 - g x‖ₑ ≤ I ^ (1 / r) * (e * (2 * a + e)) := by
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hS.aemeasurable hmD.aemeasurable
      refine hH.trans (mul_le_mul_right ?_ _)
      -- `∫ |φ² − g|^p ≤ (∫ |φ − ψ|^{2p})^{1/2} (∫ |φ + ψ|^{2p})^{1/2}`
      have hfac : ∀ x, ‖φ x ^ 2 - g x‖ₑ ^ p =
          ‖φ x - ψ x‖ₑ ^ p * ‖φ x + ψ x‖ₑ ^ p := fun x => by
        rw [hg, show φ x ^ 2 - ψ x * ψ x = (φ x - ψ x) * (φ x + ψ x) by ring, enorm_mul,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      have hH2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        (f := fun x => ‖φ x - ψ x‖ₑ ^ p) (g := fun x => ‖φ x + ψ x‖ₑ ^ p)
        (((hmφ.sub hmψ).enorm.pow_const p).aemeasurable)
        (((hmφ.add hmψ).enorm.pow_const p).aemeasurable)
      have hsq : ∀ u : Vec d → ℝ, (∫⁻ x, (‖u x‖ₑ ^ p) ^ (2 : ℝ)) = ∫⁻ x, ‖u x‖ₑ ^ P := fun u => by
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.rpow_mul, hP, mul_comm]
      simp only [Pi.mul_apply] at hH2
      rw [hsq (fun x => φ x - ψ x), hsq (fun x => φ x + ψ x)] at hH2
      simp_rw [hfac]
      calc (∫⁻ x, ‖φ x - ψ x‖ₑ ^ p * ‖φ x + ψ x‖ₑ ^ p) ^ (1 / p)
          ≤ ((∫⁻ x, ‖φ x - ψ x‖ₑ ^ P) ^ (1 / 2 : ℝ) *
              (∫⁻ x, ‖φ x + ψ x‖ₑ ^ P) ^ (1 / 2 : ℝ)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hH2 (by positivity)
        _ = e * eLpNorm (φ + ψ) (ENNReal.ofReal P) volume := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, show 1 / 2 * (1 / p) = 1 / P by rw [hP]; field_simp, he,
              hnormP _ (hmφ.sub hmψ).aestronglyMeasurable,
              hnormP _ (hmφ.add hmψ).aestronglyMeasurable]
            rfl
        _ ≤ e * (2 * a + e) := mul_le_mul_right hφψn _
    -- `S^r ≤ S g + S |φ² − g|`
    have hpt : ∀ᵐ x, S x ^ r ≤ S x * ENNReal.ofReal (g x) + S x * ‖φ x ^ 2 - g x‖ₑ := by
      filter_upwards [hSr] with x hx
      rw [hx, ← mul_add]
      refine mul_le_mul_right ?_ _
      rw [Real.enorm_eq_ofReal_abs]
      calc ENNReal.ofReal (φ x ^ 2) ≤ ENNReal.ofReal (g x + |φ x ^ 2 - g x|) :=
            ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (φ x ^ 2 - g x)])
        _ ≤ _ := ENNReal.ofReal_add_le
    calc I ≤ ∫⁻ x, (S x * ENNReal.ofReal (g x) + S x * ‖φ x ^ 2 - g x‖ₑ) := lintegral_mono_ae hpt
      _ = (∫⁻ x, S x * ENNReal.ofReal (g x)) + ∫⁻ x, S x * ‖φ x ^ 2 - g x‖ₑ :=
          lintegral_add_left (hS.mul (ENNReal.measurable_ofReal.comp (hmψ.mul hmψ))) _
      _ ≤ B * (a + e) ^ 2 + I ^ (1 / r) * (e * (2 * a + e)) := add_le_add hT1 hT2
      _ ≤ _ := by gcongr
  -- `ε → 0`
  have hlim : Tendsto (fun ε : ℝ => B * (a + ENNReal.ofReal ε) ^ 2 +
      I ^ (1 / r) * (ENNReal.ofReal ε * (2 * a + ENNReal.ofReal ε))) (𝓝[>] 0)
      (𝓝 (B * (a + ENNReal.ofReal 0) ^ 2 +
        I ^ (1 / r) * (ENNReal.ofReal 0 * (2 * a + ENNReal.ofReal 0)))) := by
    have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.tendsto_ofReal tendsto_id).mono_left nhdsWithin_le_nhds
    have hfinI : I ^ (1 / r) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIt).ne
    have h1 := ((ENNReal.continuous_pow 2).tendsto _).comp (tendsto_const_nhds.add h0 (a := a))
    have h2 : Tendsto (fun ε : ℝ => 2 * a + ENNReal.ofReal ε) (𝓝[>] 0)
        (𝓝 (2 * a + ENNReal.ofReal 0)) := tendsto_const_nhds.add h0
    refine (ENNReal.Tendsto.const_mul h1 (Or.inr hBt)).add
      (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul h0 (Or.inr ?_) h2 (Or.inr ?_)) (Or.inr hfinI))
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hat, ENNReal.ofReal_ne_top⟩
    · exact ENNReal.ofReal_ne_top
  have hIle : I ≤ B * a ^ 2 := by
    have h := ge_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact hstep ε hε)
    simpa only [ENNReal.ofReal_zero, add_zero, zero_mul, mul_zero] using h
  have ha2 : a ^ 2 = I ^ (1 / p) := by
    rw [ha_eq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, hP]
    congr 1
    field_simp
  have hIsplit : I = I ^ (1 / r) * I ^ (1 / p) := by
    rw [← ENNReal.rpow_add _ _ hI0 hIt, hsum, ENNReal.rpow_one]
  have hIp0 : I ^ (1 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hIt).ne'
  have hIpt : I ^ (1 / p) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIt).ne
  rw [ha2] at hIle
  have h2 : I ^ (1 / r) * I ^ (1 / p) ≤ B * I ^ (1 / p) := by
    rw [← hIsplit]; exact hIle
  exact (ENNReal.mul_le_mul_iff_left hIp0 hIpt).1 h2

/-! ## (D.13), first inequality, from the comparison step (D.15) -/

/-- The weight change `t = 2s` in (D.13): `2 (2s)^m/(2s) = 2^m s^m/s`. -/
theorem two_mul_ofReal_two_mul_pow_div (m : ℕ) {s : ℝ} (hs : 0 < s) :
    2 * ENNReal.ofReal ((2 * s) ^ m / (2 * s)) = 2 ^ m * ENNReal.ofReal (s ^ m / s) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow]
  field_simp

/-- `ofReal (∫ F) ≤ ∫ ofReal F` for `F ≥ 0` (both sides `0` if `F` is not integrable). -/
theorem ofReal_integral_le_lintegral_ofReal_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ENNReal.ofReal (∫ x, F x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (F x) ∂μ := by
  by_cases hi : Integrable F μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hF)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

/-- (D.15), in the form used: `|∇^m v(t, x)|² ≤ ∫ Φ(t/2)(y − x) |∇^m v(t/2, y)|² dy`. -/
theorem ofReal_heatGradSq_le_lintegral_half (m : ℕ) {f : Vec d → ℝ} (hf : IsSmoothCompact f)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ENNReal.ofReal (heatGradSq m t f x) ≤ ∫⁻ y, ENNReal.ofReal
      (euclideanHeatKernel (t / 2) (y - x)) * ENNReal.ofReal (heatGradSq m (t / 2) f y) := by
  refine (ENNReal.ofReal_le_ofReal (heatGradSq_le_half_average hf.1 hf.2 m ht x)).trans ?_
  refine (ofReal_integral_le_lintegral_ofReal_of_nonneg fun y => mul_nonneg
    (euclideanHeatKernel_nonneg (half_pos ht).le _) (heatGradSq_nonneg _ _ _ _)).trans
    (le_of_eq (lintegral_congr fun y => ?_))
  exact ENNReal.ofReal_mul (euclideanHeatKernel_nonneg (half_pos ht).le _)

/-- `∫ Φ(s)(y − x) g(x) dx = u(s, y)`, `u(s) = Φ(s) ∗ g`, for `g ≥ 0` smooth compactly
supported. -/
theorem lintegral_heatKernel_mul_eq_heatSmooth {g : Vec d → ℝ} (hg : IsSmoothCompact g)
    (hg0 : ∀ x, 0 ≤ g x) {s : ℝ} (hs : 0 < s) (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal (euclideanHeatKernel s (y - x)) * ENNReal.ofReal (g x) =
      ENNReal.ofReal (heatSmooth s g y) := by
  have hint : Integrable fun x => euclideanHeatKernel s (y - x) * g x :=
    (((continuous_euclideanHeatKernel s).comp (continuous_const.sub continuous_id)).mul
      hg.1.continuous).integrable_of_hasCompactSupport hg.2.mul_left
  rw [heatSmooth_eq_kconv, kconv_apply, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => mul_nonneg (euclideanHeatKernel_nonneg hs.le _) (hg0 x))]
  exact lintegral_congr fun x => (ENNReal.ofReal_mul (euclideanHeatKernel_nonneg hs.le _)).symm

/-- `(a ↦ |∇^m (Φ(τ a) ∗ f)|²(y a))` is measurable for measurable `τ`, `y`. -/
theorem measurable_heatGradSq_comp {α : Type*} [MeasurableSpace α] (m : ℕ) {f : Vec d → ℝ}
    (hf : IsSmoothCompact f) {τ : α → ℝ} {y : α → Vec d} (hτ : Measurable τ)
    (hy : Measurable y) : Measurable fun a => heatGradSq m (τ a) f (y a) := by
  have h := (measurable_heatGradSq_uncurry m hf.1 hf.2).comp (hτ.prodMk hy)
  simp only [Function.comp_def] at h
  exact h

/-- `(a ↦ Φ(τ a)(y a))` is measurable for measurable `τ`, `y`. -/
theorem measurable_euclideanHeatKernel_comp {α : Type*} [MeasurableSpace α] {τ : α → ℝ}
    {y : α → Vec d} (hτ : Measurable τ) (hy : Measurable y) :
    Measurable fun a => euclideanHeatKernel (τ a) (y a) := by
  have h := measurable_euclideanHeatKernel_uncurry.comp (hτ.prodMk hy)
  simp only [Function.comp_def] at h
  exact h

/-- The integrand of (D.15) is jointly measurable in `((t, x), y)`. -/
theorem measurable_heatKernel_half_mul_heatGradSq (m : ℕ) {f : Vec d → ℝ}
    (hf : IsSmoothCompact f) :
    Measurable fun q : (ℝ × Vec d) × Vec d => ENNReal.ofReal
      (euclideanHeatKernel (q.1.1 / 2) (q.2 - q.1.2)) *
        ENNReal.ofReal (heatGradSq m (q.1.1 / 2) f q.2) := by
  have hτ : Measurable fun q : (ℝ × Vec d) × Vec d => q.1.1 / 2 :=
    (measurable_fst.comp measurable_fst).div_const 2
  have hy : Measurable fun q : (ℝ × Vec d) × Vec d => q.2 - q.1.2 :=
    measurable_snd.sub (measurable_snd.comp measurable_fst)
  exact (ENNReal.measurable_ofReal.comp (measurable_euclideanHeatKernel_comp hτ hy)).mul
    (ENNReal.measurable_ofReal.comp (measurable_heatGradSq_comp m hf hτ measurable_snd))

/-- The `x`-integral against `g` of the right side of (D.15): by Fubini and
`∫ Φ(t/2)(y − x) g(x) dx = u(t/2, y)`. -/
theorem lintegral_lintegral_heatKernel_half_mul (m : ℕ) {f g : Vec d → ℝ}
    (hf : IsSmoothCompact f) (hg : IsSmoothCompact g) (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (t / 2) (y - x)) *
        ENNReal.ofReal (heatGradSq m (t / 2) f y)) * ENNReal.ofReal (g x) =
      ∫⁻ y, ENNReal.ofReal (heatSmooth (t / 2) g y) *
        ENNReal.ofReal (heatGradSq m (t / 2) f y) := by
  have hm := (measurable_heatKernel_half_mul_heatGradSq m hf).comp
    (show Measurable fun p : Vec d × Vec d => ((t, p.1), p.2) by fun_prop)
  have hm2 : Measurable fun p : Vec d × Vec d => ENNReal.ofReal
      (euclideanHeatKernel (t / 2) (p.2 - p.1)) * ENNReal.ofReal (heatGradSq m (t / 2) f p.2) *
        ENNReal.ofReal (g p.1) :=
    hm.mul (ENNReal.measurable_ofReal.comp (hg.1.continuous.measurable.comp measurable_fst))
  calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (t / 2) (y - x)) *
          ENNReal.ofReal (heatGradSq m (t / 2) f y)) * ENNReal.ofReal (g x)
      = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (t / 2) (y - x)) *
          ENNReal.ofReal (heatGradSq m (t / 2) f y) * ENNReal.ofReal (g x) :=
        lintegral_congr fun x => (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (euclideanHeatKernel (t / 2) (y - x)) *
          ENNReal.ofReal (heatGradSq m (t / 2) f y) * ENNReal.ofReal (g x) :=
        lintegral_lintegral_swap hm2.aemeasurable
    _ = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (euclideanHeatKernel (t / 2) (y - x)) *
          ENNReal.ofReal (g x)) * ENNReal.ofReal (heatGradSq m (t / 2) f y) := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun x => by ring
    _ = _ := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_heatKernel_mul_eq_heatSmooth hg hg0 (half_pos ht)]

/-- **(D.13), first inequality**: with `u(s) = Φ(s) ∗ g`, by (D.15) and `t = 2s`,
`∫ g ∫_0^∞ t^{m−1} |∇^m v(t)|² ≤ 2^m ∫_0^∞ s^{m−1} ∫ u(s) |∇^m v(s)|²`. -/
theorem lintegral_heatSquare_mul_le (m : ℕ) {f g : Vec d → ℝ} (hf : IsSmoothCompact f)
    (hg : IsSmoothCompact g) (hg0 : ∀ x, 0 ≤ g x) :
    ∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ m / t) * ENNReal.ofReal (heatGradSq m t f x)) *
        ENNReal.ofReal (g x) ≤
      2 ^ m * ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ m / s) *
        ∫⁻ y, ENNReal.ofReal (heatSmooth s g y) * ENNReal.ofReal (heatGradSq m s f y) := by
  have hF := (measurable_heatKernel_half_mul_heatGradSq m hf).lintegral_prod_right'
    (ν := (volume : Measure (Vec d)))
  have hm : Measurable fun p : Vec d × ℝ => ENNReal.ofReal (p.2 ^ m / p.2) *
      ((∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (p.2 / 2) (y - p.1)) *
        ENNReal.ofReal (heatGradSq m (p.2 / 2) f y)) * ENNReal.ofReal (g p.1)) := by
    have hF' := hF.comp (measurable_snd.prodMk measurable_fst :
      Measurable fun p : Vec d × ℝ => (p.2, p.1))
    simp only [Function.comp_def] at hF'
    exact (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const m).div measurable_snd)).mul
      (hF'.mul (ENNReal.measurable_ofReal.comp (hg.1.continuous.measurable.comp measurable_fst)))
  calc ∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ m / t) * ENNReal.ofReal (heatGradSq m t f x)) *
        ENNReal.ofReal (g x)
      ≤ ∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ m / t) *
          ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (t / 2) (y - x)) *
            ENNReal.ofReal (heatGradSq m (t / 2) f y)) * ENNReal.ofReal (g x) := by
        refine lintegral_mono fun x => mul_le_mul_left ?_ _
        exact setLIntegral_mono' measurableSet_Ioi fun t ht =>
          mul_le_mul_right (ofReal_heatGradSq_le_lintegral_half m hf ht x) _
    _ = ∫⁻ x, ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ m / t) *
          ((∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (t / 2) (y - x)) *
            ENNReal.ofReal (heatGradSq m (t / 2) f y)) * ENNReal.ofReal (g x)) := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun t => by ring
    _ = ∫⁻ t in Ioi 0, ∫⁻ x, ENNReal.ofReal (t ^ m / t) *
          ((∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (t / 2) (y - x)) *
            ENNReal.ofReal (heatGradSq m (t / 2) f y)) * ENNReal.ofReal (g x)) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ m / t) * ∫⁻ y,
          ENNReal.ofReal (heatSmooth (t / 2) g y) * ENNReal.ofReal (heatGradSq m (t / 2) f y) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_heatKernel_half_mul m hf hg hg0 ht]
    _ = ∫⁻ t in Ioi 0, (fun s => ENNReal.ofReal ((2 * s) ^ m / (2 * s)) *
          ∫⁻ y, ENNReal.ofReal (heatSmooth s g y) * ENNReal.ofReal (heatGradSq m s f y))
            (t / 2) := by
        refine lintegral_congr fun t => ?_
        simp only [mul_div_cancel₀ t (two_ne_zero' ℝ)]
    _ = 2 * ∫⁻ s in Ioi 0, ENNReal.ofReal ((2 * s) ^ m / (2 * s)) *
          ∫⁻ y, ENNReal.ofReal (heatSmooth s g y) * ENNReal.ofReal (heatGradSq m s f y) :=
        lintegral_Ioi_comp_half (fun s : ℝ => ENNReal.ofReal ((2 * s) ^ m / (2 * s)) *
          ∫⁻ y, ENNReal.ofReal (heatSmooth s g y) * ENNReal.ofReal (heatGradSq m s f y))
    _ = _ := by
        rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by simp)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        rw [← mul_assoc, ← mul_assoc, two_mul_ofReal_two_mul_pow_div m hs]

/-! ## The term `k ∫∫ t^{k−1} |∇^k v|² (Φ(t) ∗ g)` (erratum D2-reverse) -/

/-- The square function `∫_0^∞ t^{m−1} |∇^m v(t, x)|² dt`, `v(t) = Φ(t) ∗ f`, of (D.12)–(D.14). -/
def heatSquareFn (m : ℕ) (f : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ m / t) * ENNReal.ofReal (heatGradSq m t f x)

theorem measurable_heatSquareFn (m : ℕ) {f : Vec d → ℝ} (hf : IsSmoothCompact f) :
    Measurable (heatSquareFn m f) := by
  unfold heatSquareFn
  refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun p : Vec d × ℝ =>
    ENNReal.ofReal (p.2 ^ m / p.2) * ENNReal.ofReal (heatGradSq m p.2 f p.1)) ?_
  refine (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const m).div measurable_snd)).mul
    (ENNReal.measurable_ofReal.comp (measurable_heatGradSq_comp m hf measurable_snd measurable_fst))

/-- `Φ(t) ∗ g ≤ C(d) Mg`, by (D.9) with `k = 0` (`g_0 = Φ`). -/
theorem ofReal_heatSmooth_le_maximal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Vec d → ℝ, AEStronglyMeasurable g volume → ∀ s : ℝ, 0 < s →
      ∀ y : Vec d, ENNReal.ofReal (heatSmooth s g y) ≤ ENNReal.ofReal C * maximalFunction g y := by
  obtain ⟨C, hC0, hC⟩ := heatSquareFunction_maximal_bound (d := d) 0
  refine ⟨C, hC0, fun g hg s hs y => ?_⟩
  refine (Real.ofReal_le_enorm _).trans ((enorm_kconv_le _ g y).trans ?_)
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hC g hg s hs y)
  rw [Real.enorm_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
  simp [heatMaximalKernel]

/-- The constant of Lemma D.4 is nonnegative. -/
theorem maximalConstant_ofReal_nonneg {p : ℝ} (hp : 1 < p) :
    0 ≤ maximalConstant d (ENNReal.ofReal p) := by
  rw [maximalConstant]
  split_ifs
  · norm_num
  · rw [ENNReal.toReal_ofReal (by linarith)]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg (by positivity)
      (by linarith)) _)

/-- **Hölder and Lemma D.4**: `∫ S Mg ≤ C ‖S‖_{L^r} ‖g‖_{L^p}`, `p = r/(r − 1)`. -/
theorem lintegral_mul_maximalFunction_le {r : ℝ} (hr : 1 < r) {S : Vec d → ℝ≥0∞}
    (hS : Measurable S) {g : Vec d → ℝ} (hg : IsSmoothCompact g) :
    ∫⁻ x, S x * maximalFunction g x ≤
      ENNReal.ofReal (maximalConstant d (ENNReal.ofReal (r / (r - 1)))) *
        (∫⁻ x, S x ^ r) ^ (1 / r) * (∫⁻ x, ‖g x‖ₑ ^ (r / (r - 1))) ^ ((r - 1) / r) := by
  set p : ℝ := r / (r - 1) with hp_def
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hp0 : 0 < p := div_pos hr0 hr1
  have hp1 : 1 < p := by rw [hp_def, one_lt_div hr1]; linarith
  have hpinv : (r - 1) / r = 1 / p := by rw [hp_def]; field_simp
  have hconj : r.HolderConjugate p := by
    rw [Real.holderConjugate_iff_eq_conjExponent hr]
  have hMm := measurable_maximalFunction g
  have hp1' : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp1
  have hD4 := lemmaD4 hp1' (hg.1.continuous.memLp_of_hasCompactSupport hg.2)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hMm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hg.1.continuous.measurable.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hD4
  simp only [enorm_eq_self] at hD4
  calc ∫⁻ x, S x * maximalFunction g x
      ≤ (∫⁻ x, S x ^ r) ^ (1 / r) * (∫⁻ x, maximalFunction g x ^ p) ^ (1 / p) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hS.aemeasurable hMm.aemeasurable
    _ ≤ (∫⁻ x, S x ^ r) ^ (1 / r) *
          (ENNReal.ofReal (maximalConstant d (ENNReal.ofReal p)) * (∫⁻ x, ‖g x‖ₑ ^ p) ^ (1 / p)) :=
        mul_le_mul_right hD4 _
    _ = _ := by rw [hpinv]; ring

/-- `∫_0^∞ s^{m−1} ∫ (Φ(s) ∗ g) |∇^m v(s)|² ≤ C(d) ∫ (∫_0^∞ s^{m−1}|∇^m v(s)|²) Mg`, by
`Φ(s) ∗ g ≤ C(d) Mg` ((D.9)) and Fubini. -/
theorem lintegral_heatSmooth_mul_heatGradSq_le_maximal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (f g : Vec d → ℝ), IsSmoothCompact f → IsSmoothCompact g →
      ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ m / s) *
          ∫⁻ y, ENNReal.ofReal (heatSmooth s g y) * ENNReal.ofReal (heatGradSq m s f y) ≤
        ENNReal.ofReal C * ∫⁻ y, heatSquareFn m f y * maximalFunction g y := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := ofReal_heatSmooth_le_maximal (d := d)
  refine ⟨C₀, hC₀0, fun m f g hf hg => ?_⟩
  have hgm : Measurable g := hg.1.continuous.measurable
  have hGm : Measurable fun p : ℝ × Vec d => heatGradSq m p.1 f p.2 :=
    measurable_heatGradSq_uncurry m hf.1 hf.2
  have hMm := measurable_maximalFunction g
  have hm : Measurable fun p : ℝ × Vec d => ENNReal.ofReal C₀ * (maximalFunction g p.2 *
      (ENNReal.ofReal (p.1 ^ m / p.1) * ENNReal.ofReal (heatGradSq m p.1 f p.2))) :=
    measurable_const.mul ((hMm.comp measurable_snd).mul
      ((ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const m).div measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp hGm)))
  calc ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ m / s) *
        ∫⁻ y, ENNReal.ofReal (heatSmooth s g y) * ENNReal.ofReal (heatGradSq m s f y)
      ≤ ∫⁻ s in Ioi 0, ∫⁻ y, ENNReal.ofReal C₀ * (maximalFunction g y *
          (ENNReal.ofReal (s ^ m / s) * ENNReal.ofReal (heatGradSq m s f y))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y => ?_
        have h := hC₀ g hgm.aestronglyMeasurable s hs y
        calc ENNReal.ofReal (s ^ m / s) *
              (ENNReal.ofReal (heatSmooth s g y) * ENNReal.ofReal (heatGradSq m s f y))
            ≤ ENNReal.ofReal (s ^ m / s) *
              ((ENNReal.ofReal C₀ * maximalFunction g y) *
                ENNReal.ofReal (heatGradSq m s f y)) :=
              mul_le_mul_right (mul_le_mul_left h _) _
          _ = _ := by ring
    _ = ∫⁻ y, ∫⁻ s in Ioi 0, ENNReal.ofReal C₀ * (maximalFunction g y *
          (ENNReal.ofReal (s ^ m / s) * ENNReal.ofReal (heatGradSq m s f y))) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ENNReal.ofReal C₀ * ∫⁻ y, heatSquareFn m f y * maximalFunction g y := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        have hm1 : Measurable fun s : ℝ =>
            ENNReal.ofReal (s ^ m / s) * ENNReal.ofReal (heatGradSq m s f y) :=
          (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const m).div measurable_id)).mul
            (ENNReal.measurable_ofReal.comp
              (measurable_heatGradSq_comp m hf measurable_id (measurable_const (a := y))))
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul'' _ hm1.aemeasurable, heatSquareFn, mul_comm (maximalFunction g y)]

/-- ROUTE DEVIATION (erratum D2-reverse): the book (AKM.txt 29586–29597) closes (D.13) by the
"reverse inequality" `sup_g ∫∫ t^{k−1}|∇^k v|² (Φ(t) ∗ g) ≤ sup_g ∫∫ t^{k−1}|∇^k v|² g`, citing
Young's inequality `‖Φ(t) ∗ g‖_p ≤ ‖g‖_p`; since `Φ(t) ∗ g` depends on `t` it is not a competitor
in the right-hand supremum, and the printed reason does not give the inequality. Replacement
(approved by lc-coord): `Φ(t) ∗ g ≤ C(d) Mg` by (D.9), then Hölder and Lemma D.4, as the book
itself does at AKM.txt 29640–29646:
`∫∫ t^{m−1} |∇^m v|² (Φ(t) ∗ g) ≤ C(d, q) ‖∫ t^{m−1}|∇^m v|²‖_{L^{q/2}} ‖g‖_{L^p}`;
the second constant of (D.13) becomes `C(d, q) 2^m`. -/
theorem lintegral_heatSmooth_mul_heatGradSq_le {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (f g : Vec d → ℝ), IsSmoothCompact f → IsSmoothCompact g →
      ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ m / s) *
          ∫⁻ y, ENNReal.ofReal (heatSmooth s g y) * ENNReal.ofReal (heatGradSq m s f y) ≤
        ENNReal.ofReal C * (∫⁻ x, heatSquareFn m f x ^ r) ^ (1 / r) *
          (∫⁻ x, ‖g x‖ₑ ^ (r / (r - 1))) ^ ((r - 1) / r) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := lintegral_heatSmooth_mul_heatGradSq_le_maximal (d := d)
  have hp : 1 < r / (r - 1) := by rw [one_lt_div (by linarith)]; linarith
  have hCM0 := maximalConstant_ofReal_nonneg (d := d) hp
  refine ⟨C₀ * maximalConstant d (ENNReal.ofReal (r / (r - 1))), mul_nonneg hC₀0 hCM0,
    fun m f g hf hg => ?_⟩
  refine (hC₀ m f g hf hg).trans ?_
  refine (mul_le_mul_right (lintegral_mul_maximalFunction_le hr
    (measurable_heatSquareFn m hf) hg) _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hC₀0]
  ring

/-! ## The maximal bound `sup_t t^{k/2} |∇^k v(t)| ≤ C Mf` -/

/-- `t^{k/2} |∇^k v(t, x)| ≤ C Mf(x)`, `v(t) = Φ(t) ∗ f`: the kernel bound
`t^{k/2}|∇^k Φ(t)| ≤ C Φ(2t)` and (D.9) with `k = 0`. -/
theorem ofReal_sqrt_heatGradSq_le_maximal (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, AEStronglyMeasurable f volume → ∀ s : ℝ, 0 < s →
      ∀ x : Vec d, ENNReal.ofReal (√s ^ k * √(heatGradSq k s f x)) ≤
        ENNReal.ofReal C * maximalFunction f x := by
  obtain ⟨Ck, hCk0, hCk⟩ := heatKernelDeriv_half_le (d := d) k
  obtain ⟨C₀, hC₀0, hC₀⟩ := heatSquareFunction_maximal_bound (d := d) 0
  set N : ℝ := (Fintype.card (Fin k → Fin d) : ℝ) with hN
  refine ⟨N * (Ck * C₀), by positivity, fun f hf s hs x => ?_⟩
  set a : (Fin k → Fin d) → ℝ := fun w => kconv (heatKernelDeriv s (List.ofFn w)) f x with ha
  have hsq : √(heatGradSq k s f x) ≤ ∑ w, |a w| := by
    have h1 : heatGradSq k s f x ≤ (∑ w, |a w|) ^ 2 := by
      unfold heatGradSq
      calc ∑ w : Fin k → Fin d, kconv (heatKernelDeriv s (List.ofFn w)) f x ^ 2
          = ∑ w, |a w| ^ 2 := Finset.sum_congr rfl fun w _ => (sq_abs _).symm
        _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun w _ => abs_nonneg _
    calc √(heatGradSq k s f x) ≤ √((∑ w, |a w|) ^ 2) := Real.sqrt_le_sqrt h1
      _ = _ := Real.sqrt_sq (Finset.sum_nonneg fun w _ => abs_nonneg _)
  have hterm : ∀ w, ENNReal.ofReal (√s ^ k * |a w|) ≤
      ENNReal.ofReal (Ck * C₀) * maximalFunction f x := fun w => by
    rw [ENNReal.ofReal_mul (by positivity), ← Real.enorm_eq_ofReal_abs]
    refine (mul_le_mul_right (enorm_kconv_le _ f x) _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ y, ENNReal.ofReal (√s ^ k) *
          (‖heatKernelDeriv s (List.ofFn w) (x - y)‖ₑ * ‖f y‖ₑ)
        ≤ ∫⁻ y, ENNReal.ofReal Ck *
          (ENNReal.ofReal (heatMaximalKernel 0 (2 * s) (x - y)) * ‖f y‖ₑ) := by
          refine lintegral_mono fun y => ?_
          rw [← mul_assoc, ← mul_assoc, Real.enorm_eq_ofReal_abs,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCk0]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hb := hCk (2 * s) (by positivity) w (x - y)
          rw [show 2 * s / 2 = s by ring] at hb
          have hle : √s ^ k ≤ √(2 * s) ^ k := pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (Real.sqrt_le_sqrt (by linarith)) k
          calc √s ^ k * |heatKernelDeriv s (List.ofFn w) (x - y)|
              ≤ √(2 * s) ^ k * |heatKernelDeriv s (List.ofFn w) (x - y)| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ ≤ Ck * euclideanHeatKernel (2 * s) (x - y) := hb
            _ = _ := by simp [heatMaximalKernel]
      _ = ENNReal.ofReal Ck * ∫⁻ y, ENNReal.ofReal (heatMaximalKernel 0 (2 * s) (x - y)) *
            ‖f y‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Ck * (ENNReal.ofReal C₀ * maximalFunction f x) :=
          mul_le_mul_right (hC₀ f hf (2 * s) (by positivity) x) _
      _ = _ := by rw [ENNReal.ofReal_mul hCk0, mul_assoc]
  calc ENNReal.ofReal (√s ^ k * √(heatGradSq k s f x))
      ≤ ENNReal.ofReal (∑ w, √s ^ k * |a w|) := by
        rw [← Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq (by positivity))
    _ = ∑ w, ENNReal.ofReal (√s ^ k * |a w|) :=
        ENNReal.ofReal_sum_of_nonneg fun w _ => by positivity
    _ ≤ ∑ _w : Fin k → Fin d, ENNReal.ofReal (Ck * C₀) * maximalFunction f x :=
        Finset.sum_le_sum fun w _ => hterm w
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        try rw [hN]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-! ## The cross term, by Hölder's inequality -/

/-- **Hölder for three factors** `1/q + 1/q + 1/p = 1`, `q = 2r`, `p = r/(r − 1)`:
`∫ a b c ≤ ‖a‖_{2r} ‖b‖_{2r} ‖c‖_p`. -/
theorem lintegral_mul_mul_le_three {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ}
    (hr : 1 < r) {a b c : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (hc : AEMeasurable c μ) :
    ∫⁻ x, a x * b x * c x ∂μ ≤ (∫⁻ x, a x ^ (2 * r) ∂μ) ^ (1 / (2 * r)) *
      (∫⁻ x, b x ^ (2 * r) ∂μ) ^ (1 / (2 * r)) *
        (∫⁻ x, c x ^ (r / (r - 1)) ∂μ) ^ ((r - 1) / r) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hconj : r.HolderConjugate (r / (r - 1)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent hr]
  have hpinv : (r - 1) / r = 1 / (r / (r - 1)) := by field_simp
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (ha.mul hb) hc
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (ha.pow_const r) (hb.pow_const r)
  have hpow : ∀ u : α → ℝ≥0∞, (∫⁻ x, (u x ^ r) ^ (2 : ℝ) ∂μ) = ∫⁻ x, u x ^ (2 * r) ∂μ :=
    fun u => lintegral_congr fun x => by rw [← ENNReal.rpow_mul, mul_comm]
  simp only [Pi.mul_apply] at h1 h2
  rw [hpow a, hpow b] at h2
  rw [hpinv]
  refine h1.trans (mul_le_mul_left ?_ _)
  calc (∫⁻ x, (a x * b x) ^ r ∂μ) ^ (1 / r)
      = (∫⁻ x, a x ^ r * b x ^ r ∂μ) ^ (1 / r) := by
        congr 1
        exact lintegral_congr fun x => ENNReal.mul_rpow_of_nonneg _ _ hr0.le
    _ ≤ ((∫⁻ x, a x ^ (2 * r) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, b x ^ (2 * r) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / r) :=
        ENNReal.rpow_le_rpow h2 (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        congr 2 <;> field_simp

/-- The cross term at a point, by `t^{k/2}|∇^k v| ≤ C Mf` and Cauchy–Schwarz in `t`:
`∫_0^∞ t^k |∇^k v| |∇^{k+1} v| |∇u| ≤ C Mf (∫_0^∞ t^k|∇^{k+1}v|²)^{1/2} (∫_0^∞ |∇u|²)^{1/2}`. -/
theorem lintegral_heatCross_time_le (k : ℕ) {f g : Vec d → ℝ} (hf : IsSmoothCompact f)
    (hg : IsSmoothCompact g) {Cs : ℝ}
    (hCs : ∀ s : ℝ, 0 < s → ∀ x : Vec d, ENNReal.ofReal (√s ^ k * √(heatGradSq k s f x)) ≤
      ENNReal.ofReal Cs * maximalFunction f x) (x : Vec d) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) * ENNReal.ofReal
        (√(heatGradSq k t f x) * √(heatGradSq (k + 1) t f x) * √(heatGradSq 1 t g x)) ≤
      ENNReal.ofReal Cs * maximalFunction f x *
        (heatSquareFn (k + 1) f x ^ (1 / 2 : ℝ) * heatSquareFn 1 g x ^ (1 / 2 : ℝ)) := by
  have hsqrt := Real.continuous_sqrt.measurable
  have hGf : Measurable fun t : ℝ => heatGradSq (k + 1) t f x :=
    measurable_heatGradSq_comp (k + 1) hf measurable_id (measurable_const (a := x))
  have hGg : Measurable fun t : ℝ => heatGradSq 1 t g x :=
    measurable_heatGradSq_comp 1 hg measurable_id (measurable_const (a := x))
  have hAm : Measurable fun t : ℝ => ENNReal.ofReal (√t ^ k * √(heatGradSq (k + 1) t f x)) :=
    ENNReal.measurable_ofReal.comp ((hsqrt.pow_const k).mul (hsqrt.comp hGf))
  have hBm : Measurable fun t : ℝ => ENNReal.ofReal (√(heatGradSq 1 t g x)) :=
    ENNReal.measurable_ofReal.comp (hsqrt.comp hGg)
  -- Cauchy–Schwarz in `t`
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi (0 : ℝ)))
    Real.HolderConjugate.two_two hAm.aemeasurable hBm.aemeasurable
  simp only [Pi.mul_apply] at hCS
  have e1 : ∫⁻ t in Ioi 0, ENNReal.ofReal (√t ^ k * √(heatGradSq (k + 1) t f x)) ^ (2 : ℝ) =
      heatSquareFn (k + 1) f x := by
    rw [heatSquareFn]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow,
      Real.sq_sqrt (heatGradSq_nonneg _ _ _ _), ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt ht0, ← ENNReal.ofReal_mul (by positivity), pow_succ, mul_div_assoc,
      div_self (ne_of_gt ht), mul_one]
  have e2 : ∫⁻ t in Ioi 0, ENNReal.ofReal (√(heatGradSq 1 t g x)) ^ (2 : ℝ) =
      heatSquareFn 1 g x := by
    rw [heatSquareFn]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt (heatGradSq_nonneg _ _ _ _), pow_one, div_self (ne_of_gt ht),
      ENNReal.ofReal_one, one_mul]
  rw [e1, e2] at hCS
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) * ENNReal.ofReal
        (√(heatGradSq k t f x) * √(heatGradSq (k + 1) t f x) * √(heatGradSq 1 t g x))
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal Cs * maximalFunction f x *
          (ENNReal.ofReal (√t ^ k * √(heatGradSq (k + 1) t f x)) *
            ENNReal.ofReal (√(heatGradSq 1 t g x))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
        have hsplit : t ^ k * (√(heatGradSq k t f x) * √(heatGradSq (k + 1) t f x) *
            √(heatGradSq 1 t g x)) = (√t ^ k * √(heatGradSq k t f x)) *
              ((√t ^ k * √(heatGradSq (k + 1) t f x)) * √(heatGradSq 1 t g x)) := by
          have : t ^ k = √t ^ k * √t ^ k := by
            rw [← mul_pow, Real.mul_self_sqrt ht0]
          rw [this]; ring
        have h1 : 0 ≤ √t ^ k * √(heatGradSq k t f x) := by positivity
        have h2 : 0 ≤ √t ^ k * √(heatGradSq (k + 1) t f x) := by positivity
        rw [← ENNReal.ofReal_mul (pow_nonneg ht0 k), hsplit, ENNReal.ofReal_mul h1,
          ENNReal.ofReal_mul h2]
        exact mul_le_mul_left (hCs t ht x) _
    _ = ENNReal.ofReal Cs * maximalFunction f x *
          ∫⁻ t in Ioi 0, ENNReal.ofReal (√t ^ k * √(heatGradSq (k + 1) t f x)) *
            ENNReal.ofReal (√(heatGradSq 1 t g x)) :=
        lintegral_const_mul _ (hAm.mul hBm)
    _ ≤ _ := mul_le_mul_right hCS _

/-- The cross term after Cauchy–Schwarz, by Hölder (`1/q + 1/q + 1/p = 1`, `q = 2r`), Lemma D.4
for `Mf` and (D.8) at `p ∈ (1, 2]` for `u = Φ ∗ g` (Step 2). -/
theorem lintegral_maximal_mul_sqrt_le {r : ℝ} (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : Vec d → ℝ) (S : Vec d → ℝ≥0∞), IsSmoothCompact f →
      IsSmoothCompact g → Measurable S →
      ∫⁻ x, maximalFunction f x * (S x ^ (1 / 2 : ℝ) * heatSquareFn 1 g x ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r)) *
          (∫⁻ x, S x ^ r) ^ (1 / (2 * r)) * (∫⁻ x, ‖g x‖ₑ ^ (r / (r - 1))) ^ ((r - 1) / r) := by
  set p : ℝ := r / (r - 1) with hp_def
  have hr1' : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hp1 : 1 < p := by rw [hp_def, one_lt_div hr1]; linarith
  have hp2 : p ≤ 2 := by rw [hp_def, div_le_iff₀ hr1]; linarith
  have hpinv : (r - 1) / r = 1 / p := by rw [hp_def]; field_simp
  obtain ⟨Cu, hCu0, hCu⟩ := heatSquareFunction_lq_le_of_le_two (d := d) 1 le_rfl hp1 hp2
  have h2r : 1 < 2 * r := by linarith
  have hCM0 := maximalConstant_ofReal_nonneg (d := d) h2r
  set CM := maximalConstant d (ENNReal.ofReal (2 * r)) with hCM
  refine ⟨CM * Cu, mul_nonneg hCM0 hCu0, fun f g S hf hg hS => ?_⟩
  have hMm := measurable_maximalFunction f
  have hSu := measurable_heatSquareFn 1 hg
  have hU : (∫⁻ x, heatSquareFn 1 g x ^ (p / 2)) ^ (1 / p) ≤ ENNReal.ofReal Cu *
      (∫⁻ x, ‖g x‖ₑ ^ p) ^ (1 / p) := hCu g hg.1 hg.2
  have h2r' : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * r) := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h2r
  have hD4 := lemmaD4 h2r' (hf.1.continuous.memLp_of_hasCompactSupport hf.2)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top
      hMm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top
      hf.1.continuous.measurable.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)] at hD4
  simp only [enorm_eq_self] at hD4
  have e1 : ∀ x, (S x ^ (1 / 2 : ℝ)) ^ (2 * r) = S x ^ r := fun x => by
    rw [← ENNReal.rpow_mul]; congr 1; ring
  have e2 : ∀ x, (heatSquareFn 1 g x ^ (1 / 2 : ℝ)) ^ p = heatSquareFn 1 g x ^ (p / 2) :=
    fun x => by rw [← ENNReal.rpow_mul]; congr 1; ring
  have h3 := lintegral_mul_mul_le_three volume hr1' hMm.aemeasurable
    (hS.pow_const (1 / 2 : ℝ)).aemeasurable (hSu.pow_const (1 / 2 : ℝ)).aemeasurable
  simp only [e1, e2, ← hp_def, hpinv] at h3
  calc ∫⁻ x, maximalFunction f x * (S x ^ (1 / 2 : ℝ) * heatSquareFn 1 g x ^ (1 / 2 : ℝ))
      = ∫⁻ x, maximalFunction f x * S x ^ (1 / 2 : ℝ) * heatSquareFn 1 g x ^ (1 / 2 : ℝ) :=
        lintegral_congr fun x => (mul_assoc _ _ _).symm
    _ ≤ (∫⁻ x, maximalFunction f x ^ (2 * r)) ^ (1 / (2 * r)) *
          (∫⁻ x, S x ^ r) ^ (1 / (2 * r)) * (∫⁻ x, heatSquareFn 1 g x ^ (p / 2)) ^ (1 / p) := h3
    _ ≤ (ENNReal.ofReal CM * (∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r))) *
          (∫⁻ x, S x ^ r) ^ (1 / (2 * r)) *
            (ENNReal.ofReal Cu * (∫⁻ x, ‖g x‖ₑ ^ p) ^ (1 / p)) := by
        gcongr
    _ = _ := by
        rw [hpinv, ENNReal.ofReal_mul hCM0]
        ring

/-- **The cross term** `∫∫ t^k |∇^k v| |∇^{k+1} v| |∇u|`, `u = Φ ∗ g`, by Hölder's inequality
(`1/q + 1/q + 1/p = 1`), `sup_t t^{k/2}|∇^k v| ≤ C Mf` ((D.9), Lemma D.4) and (D.8) at the exponent
`p ∈ (1, 2]` for `u` (Step 2); here `q = 2r`. -/
theorem lintegral_heatCross_le {r : ℝ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : Vec d → ℝ, IsSmoothCompact f → IsSmoothCompact g →
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) * ∫⁻ x, ENNReal.ofReal
          (√(heatGradSq k t f x) * √(heatGradSq (k + 1) t f x) * √(heatGradSq 1 t g x)) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r)) *
          (∫⁻ x, heatSquareFn (k + 1) f x ^ r) ^ (1 / (2 * r)) *
            (∫⁻ x, ‖g x‖ₑ ^ (r / (r - 1))) ^ ((r - 1) / r) := by
  obtain ⟨Cs, hCs0, hCs⟩ := ofReal_sqrt_heatGradSq_le_maximal (d := d) k
  obtain ⟨C₂, hC₂0, hC₂⟩ := lintegral_maximal_mul_sqrt_le (d := d) hr
  refine ⟨Cs * C₂, mul_nonneg hCs0 hC₂0, fun f g hf hg => ?_⟩
  have hsqrt := Real.continuous_sqrt.measurable
  have hm : Measurable fun p : ℝ × Vec d => ENNReal.ofReal (p.1 ^ k) * ENNReal.ofReal
      (√(heatGradSq k p.1 f p.2) * √(heatGradSq (k + 1) p.1 f p.2) * √(heatGradSq 1 p.1 g p.2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const k)).mul
      (ENNReal.measurable_ofReal.comp
        (((hsqrt.comp (measurable_heatGradSq_uncurry k hf.1 hf.2)).mul
          (hsqrt.comp (measurable_heatGradSq_uncurry (k + 1) hf.1 hf.2))).mul
            (hsqrt.comp (measurable_heatGradSq_uncurry 1 hg.1 hg.2))))
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) * ∫⁻ x, ENNReal.ofReal
        (√(heatGradSq k t f x) * √(heatGradSq (k + 1) t f x) * √(heatGradSq 1 t g x))
      = ∫⁻ t in Ioi 0, ∫⁻ x, ENNReal.ofReal (t ^ k) * ENNReal.ofReal
          (√(heatGradSq k t f x) * √(heatGradSq (k + 1) t f x) * √(heatGradSq 1 t g x)) :=
        lintegral_congr fun t => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ x, ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) * ENNReal.ofReal
          (√(heatGradSq k t f x) * √(heatGradSq (k + 1) t f x) * √(heatGradSq 1 t g x)) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ x, ENNReal.ofReal Cs * (maximalFunction f x *
          (heatSquareFn (k + 1) f x ^ (1 / 2 : ℝ) * heatSquareFn 1 g x ^ (1 / 2 : ℝ))) :=
        lintegral_mono fun x => (lintegral_heatCross_time_le k hf hg
          (hCs f hf.1.continuous.measurable.aestronglyMeasurable) x).trans
          (le_of_eq (mul_assoc _ _ _))
    _ = ENNReal.ofReal Cs * ∫⁻ x, maximalFunction f x *
          (heatSquareFn (k + 1) f x ^ (1 / 2 : ℝ) * heatSquareFn 1 g x ^ (1 / 2 : ℝ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal Cs * (ENNReal.ofReal C₂ * (∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r)) *
          (∫⁻ x, heatSquareFn (k + 1) f x ^ r) ^ (1 / (2 * r)) *
            (∫⁻ x, ‖g x‖ₑ ^ (r / (r - 1))) ^ ((r - 1) / r)) :=
        mul_le_mul_right (hC₂ f g _ hf hg (measurable_heatSquareFn (k + 1) hf)) _
    _ = _ := by
        rw [ENNReal.ofReal_mul hCs0]
        ring

/-! ## Finiteness of the left side of (D.12) for smooth compactly supported `f` -/

/-- Small times: `|∇^{k+1} v(t, x)|² ≤ ∑_α sup |∂^α f|²`. -/
theorem heatGradSq_succ_le_small (k : ℕ) {f : Vec d → ℝ} (hf : IsSmoothCompact f) :
    ∃ K : ℝ, ∀ t : ℝ, 0 < t → ∀ x, heatGradSq (k + 1) t f x ≤ K := by
  have hα : ∀ α : Fin (k + 1) → Fin d, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |multiDeriv α f x| ≤ M :=
    fun α => (hf.multiDeriv α).exists_abs_le
  choose Mα hMα0 hMα using hα
  refine ⟨∑ α, Mα α ^ 2, fun t ht x => ?_⟩
  rw [heatGradSq_eq_sum hf]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_heatSmooth_le_of_abs_le ht (hMα α) x) 2

/-- Large times: `t^k |∇^{k+1} v(t, x)|² ≤ C t^{−1−d}`, from
`|∇^{k+1} Φ(t)| ≤ C t^{−(k+1)/2} Φ(2t) ≤ C t^{−(k+1)/2 − d/2}` and `f ∈ L¹`. -/
theorem heatGradSq_succ_le_large (k : ℕ) {f : Vec d → ℝ} (hf : IsSmoothCompact f) :
    ∃ K : ℝ, ∀ t : ℝ, 0 < t → ∀ x, t ^ k * heatGradSq (k + 1) t f x ≤
      K * t ^ (-1 - (d : ℝ)) := by
  obtain ⟨Ck, hCk0, hCk⟩ := heatKernelDeriv_half_le (d := d) (k + 1)
  set F1 : ℝ := ∫ y, |f y| with hF1
  have hfi : Integrable f := hf.1.continuous.integrable_of_hasCompactSupport hf.2
  set N : ℝ := (Fintype.card (Fin (k + 1) → Fin d) : ℝ) with hN
  refine ⟨N * (Ck * F1) ^ 2 * (8 * Real.pi) ^ (-(d : ℝ)) / 2 ^ (k + 1), fun t ht x => ?_⟩
  set b : ℝ := Ck * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) / √(2 * t) ^ (k + 1) with hb
  have hs : 0 < √(2 * t) ^ (k + 1) := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have hK : ∀ (w : Fin (k + 1) → Fin d) z, |heatKernelDeriv t (List.ofFn w) z| ≤ b := by
    intro w z
    have h1 := hCk (2 * t) (by positivity) w z
    rw [show 2 * t / 2 = t by ring] at h1
    have h2 := euclideanHeatKernel_le_const (d := d) (show 0 < 2 * t by positivity) z
    rw [hb, le_div_iff₀ hs, mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCk0)
  have hconv : ∀ (w : Fin (k + 1) → Fin d),
      |kconv (heatKernelDeriv t (List.ofFn w)) f x| ≤ b * F1 := fun w => by
    rw [kconv_apply, ← Real.norm_eq_abs, hF1, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hfi.abs.const_mul _) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK w (x - y)) (abs_nonneg _)
  have hG : heatGradSq (k + 1) t f x ≤ N * (b * F1) ^ 2 := by
    unfold heatGradSq
    calc ∑ w : Fin (k + 1) → Fin d, kconv (heatKernelDeriv t (List.ofFn w)) f x ^ 2
        ≤ ∑ _w : Fin (k + 1) → Fin d, (b * F1) ^ 2 := Finset.sum_le_sum fun w _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hconv w) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ha2 : ((4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2)) ^ 2 =
      (8 * Real.pi) ^ (-(d : ℝ)) * t ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show 4 * Real.pi * (2 * t) = (8 * Real.pi) * t by ring,
      Real.mul_rpow (by positivity) ht.le]
    norm_num
  have hs2 : (√(2 * t) ^ (k + 1)) ^ 2 = 2 ^ (k + 1) * t ^ (k + 1) := by
    rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, Real.sq_sqrt (by positivity), mul_pow]
  have ht1 : t ^ (-1 - (d : ℝ)) = t ^ (-(d : ℝ)) / t := by
    rw [show -1 - (d : ℝ) = -(d : ℝ) - 1 by ring, Real.rpow_sub ht, Real.rpow_one]
  have hbsq : (b * F1) ^ 2 = Ck ^ 2 * F1 ^ 2 * ((8 * Real.pi) ^ (-(d : ℝ)) * t ^ (-(d : ℝ))) /
      (2 ^ (k + 1) * t ^ (k + 1)) := by
    rw [← ha2, ← hs2, hb]
    field_simp
    try ring
  calc t ^ k * heatGradSq (k + 1) t f x ≤ t ^ k * (N * (b * F1) ^ 2) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by
        rw [hbsq, ht1, pow_succ]
        field_simp
        try ring

/-- `∫_0^∞ t^k |∇^{k+1} v(t, x)|² dt` is bounded in `x`: by `heatGradSq_succ_le_small` for
`t ≤ 1` and `heatGradSq_succ_le_large` (an integrand `≤ C t^{−1−d}`) for `t ≥ 1`. -/
theorem heatSquareFn_le_of_smooth (k : ℕ) {f : Vec d → ℝ} (hf : IsSmoothCompact f) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ x, heatSquareFn (k + 1) f x ≤ M := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : IsEmpty (Fin (k + 1) → Fin 0) := ⟨fun w => (w 0).elim0⟩
    exact ⟨0, ENNReal.zero_ne_top, fun x => by simp [heatSquareFn, heatGradSq]⟩
  obtain ⟨K₁, hsmall⟩ := heatGradSq_succ_le_small k hf
  obtain ⟨K₂, hlarge⟩ := heatGradSq_succ_le_large k hf
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hint2 : IntegrableOn (fun t : ℝ => K₂ * t ^ (-1 - (d : ℝ))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul K₂
  refine ⟨ENNReal.ofReal K₁ + ∫⁻ t in Ioi 1, ENNReal.ofReal (K₂ * t ^ (-1 - (d : ℝ))),
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ?_⟩, fun x => ?_⟩
  · exact (lt_of_le_of_lt (lintegral_mono fun t => Real.ofReal_le_enorm _) hint2.2).ne
  have hw : ∀ t : ℝ, 0 < t → ENNReal.ofReal (t ^ (k + 1) / t) *
      ENNReal.ofReal (heatGradSq (k + 1) t f x) =
        ENNReal.ofReal (t ^ k * heatGradSq (k + 1) t f x) := fun t ht => by
    rw [← ENNReal.ofReal_mul (by positivity), pow_succ, mul_div_assoc, div_self ht.ne', mul_one]
  rw [heatSquareFn, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine add_le_add ?_ ?_
  · calc ∫⁻ t in Ioc 0 1, ENNReal.ofReal (t ^ (k + 1) / t) *
          ENNReal.ofReal (heatGradSq (k + 1) t f x)
        ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal K₁ := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          rw [hw t ht.1]
          refine ENNReal.ofReal_le_ofReal ?_
          calc t ^ k * heatGradSq (k + 1) t f x ≤ 1 * K₁ :=
                mul_le_mul (pow_le_one₀ ht.1.le ht.2) (hsmall t ht.1 x)
                  (heatGradSq_nonneg _ _ _ _) zero_le_one
            _ = K₁ := one_mul _
      _ = ENNReal.ofReal K₁ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  · refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [hw t ht0]
    exact ENNReal.ofReal_le_ofReal (hlarge t ht0 x)

/-- FILL: the left side of (D.12) is finite for `f ∈ C_c^∞` (so it can be absorbed):
`∫ (∫_0^∞ t^k |∇^{k+1} v|²)^{q/2} < ∞`, from the bound of `heatSquareFn_le_of_smooth` and
`∫∫ t^k |∇^{k+1} v|² ≤ C ‖f‖²_{L²}`. -/
theorem lintegral_heatSquareFn_rpow_ne_top (k : ℕ) {f : Vec d → ℝ} (hf : IsSmoothCompact f)
    {r : ℝ} (hr : 1 ≤ r) : ∫⁻ x, heatSquareFn (k + 1) f x ^ r ≠ ⊤ := by
  obtain ⟨M, hMt, hM⟩ := heatSquareFn_le_of_smooth k hf
  obtain ⟨C, hC0, hC⟩ := lintegral_heatGradSq_le_of_smooth (d := d) k
  have hf2 : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ≠ ⊤ := by
    have hi : Integrable fun x => f x ^ 2 :=
      (hf.1.continuous.memLp_of_hasCompactSupport (p := 2) hf.2).integrable_sq
    exact (lt_of_le_of_lt (lintegral_mono fun x => Real.ofReal_le_enorm _) hi.2).ne
  have hL1 : ∫⁻ x, heatSquareFn (k + 1) f x ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf2)
      (le_trans (le_of_eq ?_) (hC f hf.1 hf.2))
    unfold heatSquareFn
    rw [lintegral_lintegral_swap (Measurable.aemeasurable ?_)]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      rw [pow_succ, mul_div_assoc, div_self (ne_of_gt ht), mul_one]
    · exact (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const _).div measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp
          (measurable_heatGradSq_comp (k + 1) hf measurable_snd measurable_fst))
  have hle : ∀ x, heatSquareFn (k + 1) f x ^ r ≤ M ^ (r - 1) * heatSquareFn (k + 1) f x :=
    fun x => by
      calc heatSquareFn (k + 1) f x ^ r
          = heatSquareFn (k + 1) f x ^ (r - 1) * heatSquareFn (k + 1) f x ^ (1 : ℝ) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
            ring_nf
        _ ≤ M ^ (r - 1) * heatSquareFn (k + 1) f x := by
            rw [ENNReal.rpow_one]
            exact mul_le_mul_left (ENNReal.rpow_le_rpow (hM x) (by linarith)) _
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hMt)]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hMt) hL1

/-! ## (D.12) and the induction on `k` -/

/-- **Young's inequality** for the absorption in (D.12): `a² ≤ P + Q a`, `a < ∞` give
`a ≤ Q + P^{1/2}`. -/
theorem le_add_rpow_half_of_sq_le {a P Q : ℝ≥0∞} (ha : a ≠ ⊤) (h : a ^ 2 ≤ P + Q * a) :
    a ≤ Q + P ^ (1 / 2 : ℝ) := by
  by_cases hP : P = ⊤
  · rw [hP, ENNReal.top_rpow_of_pos (by norm_num), add_top]; exact le_top
  by_cases hQ : Q = ⊤
  · rw [hQ, top_add]; exact le_top
  lift a to NNReal using ha
  lift P to NNReal using hP
  lift Q to NNReal using hQ
  rw [← ENNReal.coe_rpow_of_nonneg _ (by norm_num), ← ENNReal.coe_add, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_rpow]
  have h' : (a : ℝ) ^ 2 ≤ P + Q * a := by
    have h2 : a ^ 2 ≤ P + Q * a := by exact_mod_cast h
    exact_mod_cast h2
  set s : ℝ := (P : ℝ) ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s * s = P := by
    rw [hs, ← Real.rpow_add' (NNReal.coe_nonneg P) (by norm_num)]
    norm_num
  have ha0 := NNReal.coe_nonneg a
  have hQ0 := NNReal.coe_nonneg Q
  by_contra hc
  rw [not_le] at hc
  have h1 : (a : ℝ) * (Q + s) < a * a := mul_lt_mul_of_pos_left hc (by linarith)
  have h2 : s * s ≤ (a : ℝ) * s := mul_le_mul_of_nonneg_right (by linarith) hs0
  nlinarith

/-- `((∫ S^r)^{1/(2r)})² = (∫ S^r)^{1/r}`. -/
theorem rpow_one_div_two_mul_sq (I : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (I ^ (1 / (2 * r))) ^ 2 = I ^ (1 / r) := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  field_simp
  norm_num

/-- **(D.13) with the energy identity, Hölder, (D.9), Lemma D.4 and (D.8) at `p`**: for every
nonnegative `g ∈ C_c^∞`,
`∫ g ∫_0^∞ t^k|∇^{k+1}v|² ≤ (2^k (δ_{0k}‖f‖_q² + k C ‖∫ t^{k−1}|∇^k v|²‖_{q/2})
  + C ‖f‖_q ‖(∫ t^k|∇^{k+1}v|²)^{1/2}‖_q) ‖g‖_p`, `q = 2r`, `p = r/(r − 1)`. -/
theorem lintegral_heatSquareFn_succ_mul_le {r : ℝ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ f g : Vec d → ℝ, IsSmoothCompact f → IsSmoothCompact g →
      (∀ x, 0 ≤ g x) →
      ∫⁻ x, heatSquareFn (k + 1) f x * ENNReal.ofReal (g x) ≤
        (2 ^ k * (ENNReal.ofReal ((0 : ℝ) ^ k) * ((∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r))) ^ 2 +
            ENNReal.ofReal (k * C₁) * (∫⁻ x, heatSquareFn k f x ^ r) ^ (1 / r)) +
          ENNReal.ofReal C₂ * (∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r)) *
            (∫⁻ x, heatSquareFn (k + 1) f x ^ r) ^ (1 / (2 * r))) *
          (∫⁻ x, ‖g x‖ₑ ^ (r / (r - 1))) ^ ((r - 1) / r) := by
  have hr1' : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  set p : ℝ := r / (r - 1) with hp_def
  have hp0 : 0 < p := div_pos hr0 hr1
  have hpinv : (r - 1) / r = 1 / p := by rw [hp_def]; field_simp
  have hconj : r.HolderConjugate p := by
    rw [Real.holderConjugate_iff_eq_conjExponent hr1']
  obtain ⟨C₁, hC₁0, hC₁⟩ := lintegral_heatSmooth_mul_heatGradSq_le (d := d) hr1'
  obtain ⟨Cx, hCx0, hCx⟩ := lintegral_heatCross_le (d := d) hr k
  refine ⟨C₁, 2 ^ k * 4 * Cx, hC₁0, by positivity, fun f g hf hg hg0 => ?_⟩
  set Nf := (∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r)) with hNf
  set Ng := (∫⁻ x, ‖g x‖ₑ ^ p) ^ ((r - 1) / r) with hNg
  set A₁ := (∫⁻ x, heatSquareFn (k + 1) f x ^ r) ^ (1 / (2 * r)) with hA₁
  set Ak := (∫⁻ x, heatSquareFn k f x ^ r) ^ (1 / r) with hAk
  have hfm : Measurable f := hf.1.continuous.measurable
  have hgm : Measurable g := hg.1.continuous.measurable
  -- (D.13), first inequality
  have h1 := lintegral_heatSquare_mul_le (k + 1) hf hg hg0
  have hE : ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ (k + 1) / s) *
      ∫⁻ y, ENNReal.ofReal (heatSmooth s g y) * ENNReal.ofReal (heatGradSq (k + 1) s f y) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) *
        ∫⁻ x, ENNReal.ofReal (heatSmooth t g x * heatGradSq (k + 1) t f x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [pow_succ, mul_div_assoc, div_self (ne_of_gt ht), mul_one]
    congr 1
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (heatSmooth_nonneg ht hg0 x)).symm
  rw [hE] at h1
  -- the energy identity
  have h3 := lintegral_energy_sum hf hg hg0 k
  -- the boundary term (`k = 0`)
  have hδ : ENNReal.ofReal ((0 : ℝ) ^ k * ∫ x, g x * f x ^ 2) ≤
      ENNReal.ofReal ((0 : ℝ) ^ k) * Nf ^ 2 * Ng := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [pow_zero, one_mul, ENNReal.ofReal_one]
      refine (ofReal_integral_le_lintegral_ofReal_of_nonneg fun x =>
        mul_nonneg (hg0 x) (sq_nonneg _)).trans ?_
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
        (ENNReal.measurable_ofReal.comp (hfm.pow_const 2)).aemeasurable
        (ENNReal.measurable_ofReal.comp hgm).aemeasurable
      simp only [Pi.mul_apply, Function.comp_apply] at hH
      calc ∫⁻ x, ENNReal.ofReal (g x * f x ^ 2)
          = ∫⁻ x, ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (g x) :=
            lintegral_congr fun x => by rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
        _ ≤ _ := hH
        _ = _ := by
            have ef : ∀ x, ENNReal.ofReal (f x ^ 2) ^ r = ‖f x‖ₑ ^ (2 * r) := fun x => by
              rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs,
                ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat]
            have eg : ∀ x, ENNReal.ofReal (g x) ^ p = ‖g x‖ₑ ^ p := fun x => by
              rw [Real.enorm_of_nonneg (hg0 x)]
            simp_rw [ef, eg]
            rw [hNf, rpow_one_div_two_mul_sq _ hr0, hNg, hpinv]
    · rw [zero_pow hk.ne', zero_mul, ENNReal.ofReal_zero]
      exact bot_le
  -- the middle term (erratum D2-reverse)
  have hmid : ∫⁻ t in Ioi 0, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) *
      ∫⁻ x, ENNReal.ofReal (heatSmooth t g x * heatGradSq k t f x) ≤
      ENNReal.ofReal (k * C₁) * Ak * Ng := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
    have e : ∫⁻ t in Ioi 0, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) *
        ∫⁻ x, ENNReal.ofReal (heatSmooth t g x * heatGradSq k t f x) =
        ENNReal.ofReal k * ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ k / s) *
          ∫⁻ y, ENNReal.ofReal (heatSmooth s g y) * ENNReal.ofReal (heatGradSq k s f y) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      have hw : (k : ℝ) * t ^ (k - 1) = k * (t ^ k / t) := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ, mul_div_assoc, div_self (ne_of_gt ht), mul_one]
      rw [hw]
      congr 1
      exact lintegral_congr fun x => ENNReal.ofReal_mul (heatSmooth_nonneg ht hg0 x)
    rw [e, ENNReal.ofReal_mul (Nat.cast_nonneg k), mul_assoc, mul_assoc]
    refine mul_le_mul_right ((hC₁ k f g hf hg).trans (le_of_eq ?_)) _
    rw [hAk, hNg]
    ring
  have hX := hCx f g hf hg
  calc ∫⁻ x, heatSquareFn (k + 1) f x * ENNReal.ofReal (g x)
      ≤ 2 ^ (k + 1) * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) *
          ∫⁻ x, ENNReal.ofReal (heatSmooth t g x * heatGradSq (k + 1) t f x) := h1
    _ = 2 ^ k * (2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) *
          ∫⁻ x, ENNReal.ofReal (heatSmooth t g x * heatGradSq (k + 1) t f x)) := by
        rw [pow_succ, mul_assoc]
    _ ≤ 2 ^ k * (ENNReal.ofReal ((0 : ℝ) ^ k) * Nf ^ 2 * Ng + ENNReal.ofReal (k * C₁) * Ak * Ng +
          4 * (ENNReal.ofReal Cx * Nf * A₁ * Ng)) := by
        refine mul_le_mul_right (h3.trans ?_) _
        gcongr
    _ = _ := by
        have hC2 : ENNReal.ofReal (2 ^ k * 4 * Cx) = 2 ^ k * 4 * ENNReal.ofReal Cx := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ k * 4),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ k),
            ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_ofNat]
        rw [hC2]
        ring

/-- **(D.12)**, `q = 2r ≥ 4`:
`‖(∫ t^k|∇^{k+1}v|²)^{1/2}‖_q² ≤ 2^k (δ_{0k} ‖f‖_q² + k C ‖(∫ t^{k−1}|∇^k v|²)^{1/2}‖_q²)
  + C ‖f‖_q ‖(∫ t^k|∇^{k+1}v|²)^{1/2}‖_q`, by duality (D.14) from
`lintegral_heatSquareFn_succ_mul_le`. -/
theorem heatSquareFn_succ_sq_le {r : ℝ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ f : Vec d → ℝ, IsSmoothCompact f →
      ((∫⁻ x, heatSquareFn (k + 1) f x ^ r) ^ (1 / (2 * r))) ^ 2 ≤
        2 ^ k * (ENNReal.ofReal ((0 : ℝ) ^ k) * ((∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r))) ^ 2 +
            ENNReal.ofReal (k * C₁) * ((∫⁻ x, heatSquareFn k f x ^ r) ^ (1 / (2 * r))) ^ 2) +
          ENNReal.ofReal C₂ * (∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r)) *
            (∫⁻ x, heatSquareFn (k + 1) f x ^ r) ^ (1 / (2 * r)) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨C₁, C₂, hC₁0, hC₂0, hC⟩ := lintegral_heatSquareFn_succ_mul_le (d := d) hr k
  refine ⟨C₁, C₂, hC₁0, hC₂0, fun f hf => ?_⟩
  rw [rpow_one_div_two_mul_sq (∫⁻ x, heatSquareFn (k + 1) f x ^ r) hr0,
    rpow_one_div_two_mul_sq (∫⁻ x, heatSquareFn k f x ^ r) hr0]
  exact lintegral_rpow_le_of_dual (by linarith) (measurable_heatSquareFn (k + 1) hf)
    (lintegral_heatSquareFn_rpow_ne_top k hf (by linarith))
    (fun g hg hg0 => hC f g hf hg hg0)

/-- **(D.8) for `q ∈ [4, ∞)`**, by induction on `k` from (D.12), absorbing the last term
(Young's inequality); `q = 2r`. -/
theorem heatSquareFn_succ_le {r : ℝ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, IsSmoothCompact f →
      (∫⁻ x, heatSquareFn (k + 1) f x ^ r) ^ (1 / (2 * r)) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r)) := by
  have hr0 : 0 < r := by linarith
  have hsq : ∀ (c : ℝ) (N : ℝ≥0∞), 0 ≤ c →
      (ENNReal.ofReal c * N ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (c ^ (1 / 2 : ℝ)) * N :=
    fun c N hc => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hc
        (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
  have hfin : ∀ m (f : Vec d → ℝ), IsSmoothCompact f →
      (∫⁻ x, heatSquareFn (m + 1) f x ^ r) ^ (1 / (2 * r)) ≠ ⊤ := fun m f hf =>
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (lintegral_heatSquareFn_rpow_ne_top m hf (by linarith))
  induction k with
  | zero =>
    obtain ⟨C₁, C₂, -, hC₂0, hC⟩ := heatSquareFn_succ_sq_le (d := d) hr 0
    refine ⟨C₂ + 1, by positivity, fun f hf => ?_⟩
    have h := hC f hf
    simp only [pow_zero, one_mul, ENNReal.ofReal_one, Nat.cast_zero, zero_mul,
      ENNReal.ofReal_zero, add_zero] at h
    refine (le_add_rpow_half_of_sq_le (hfin 0 f hf) h).trans (le_of_eq ?_)
    have e : (((∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r))) ^ 2) ^ (1 / 2 : ℝ) =
        (∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r)) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [e, ENNReal.ofReal_add hC₂0 zero_le_one, ENNReal.ofReal_one]
    ring
  | succ m ih =>
    obtain ⟨Cm, hCm0, hCm⟩ := ih
    obtain ⟨C₁, C₂, hC₁0, hC₂0, hC⟩ := heatSquareFn_succ_sq_le (d := d) hr (m + 1)
    set c : ℝ := 2 ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * C₁) * Cm ^ 2 with hc
    have hc0 : 0 ≤ c := by positivity
    refine ⟨C₂ + c ^ (1 / 2 : ℝ), by positivity, fun f hf => ?_⟩
    set Nf := (∫⁻ x, ‖f x‖ₑ ^ (2 * r)) ^ (1 / (2 * r)) with hNf
    have h := hC f hf
    rw [zero_pow (Nat.succ_ne_zero m), ENNReal.ofReal_zero, zero_mul, zero_add] at h
    have hP : 2 ^ (m + 1) * (ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * C₁) *
        ((∫⁻ x, heatSquareFn (m + 1) f x ^ r) ^ (1 / (2 * r))) ^ 2) ≤
        ENNReal.ofReal c * Nf ^ 2 := by
      calc 2 ^ (m + 1) * (ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * C₁) *
            ((∫⁻ x, heatSquareFn (m + 1) f x ^ r) ^ (1 / (2 * r))) ^ 2)
          ≤ 2 ^ (m + 1) * (ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * C₁) *
            (ENNReal.ofReal Cm * Nf) ^ 2) := by
            gcongr
            exact hCm f hf
        _ = _ := by
            have hcE : ENNReal.ofReal c = 2 ^ (m + 1) *
                ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * C₁) * ENNReal.ofReal Cm ^ 2 := by
              rw [hc, ENNReal.ofReal_mul
                  (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * C₁)),
                ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1)),
                ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
                ENNReal.ofReal_pow hCm0]
            rw [hcE]
            ring
    have h2 : ((∫⁻ x, heatSquareFn (m + 1 + 1) f x ^ r) ^ (1 / (2 * r))) ^ 2 ≤
        ENNReal.ofReal c * Nf ^ 2 + ENNReal.ofReal C₂ * Nf *
          (∫⁻ x, heatSquareFn (m + 1 + 1) f x ^ r) ^ (1 / (2 * r)) :=
      h.trans (add_le_add_left hP _)
    refine (le_add_rpow_half_of_sq_le (hfin (m + 1) f hf) h2).trans (le_of_eq ?_)
    rw [hsq c Nf hc0, ENNReal.ofReal_add hC₂0 (by positivity)]
    ring

/-- **Proposition D.2, (D.8) for `q ∈ [4, ∞)`** (Step 3), on smooth compactly supported `f`:
`‖(∫_0^∞ t^k |∇^k (Φ(t) ∗ f)|² dt/t)^{1/2}‖_{L^q} ≤ C(k, d, q) ‖f‖_{L^q}`, `k ≥ 1`. -/
theorem heatSquareFunction_lq_le_of_four_le (k : ℕ) (hk : 1 ≤ k) {q : ℝ} (hq : 4 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
          ENNReal.ofReal (heatGradSq k t f x)) ^ (q / 2)) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨C, hC0, hC⟩ := heatSquareFn_succ_le (d := d) (r := q / 2) (by linarith) m
  refine ⟨C, hC0, fun f hf hcf => ?_⟩
  have h := hC f ⟨hf, hcf⟩
  rwa [show 2 * (q / 2) = q by ring] at h

end QSH
