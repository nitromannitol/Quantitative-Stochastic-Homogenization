import QuantitativeStochasticHomogenization.Ch06.Sec02.MollifierConv
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Product
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Dimension
import QuantitativeStochasticHomogenization.AppB.W2pBasic

/-!
# The product and quotient rules for `W^{1,1}_loc ∩ L^∞_loc` functions

Armstrong–Kuusi–Mourrat, Appendix B (used for the normalization `P_r = P̃_r / N` of Lemma 9.3).

* `ae_tendsto_mollifierConv`, `tendsto_integral_abs_mollifierConv_sub`: the mollifications
  `ζ_ε ∗ u` converge to `u` almost everywhere (for `u ∈ L¹_loc`) and in `L¹` (for `u ∈ L¹`).
* `HasWeakGradient.mul_of_bounded`: if `f, g ∈ L^∞_loc(V)` have weak gradients `Df, Dg` in an open
  set `V`, then `∇(f g) = f Dg + g Df` weakly in `V`.
* `HasWeakGradient.inv_of_ge`: if `∇N = DN` weakly in `V` and `N ≥ c > 0` a.e. in `V`, then
  `∇(1 / N) = -DN / N²` weakly in `V`.
* `HasWeakGradient.div_of_ge`: the quotient rule `∇(f / N) = Df / N - f DN / N²`.

The proofs mollify one factor (`ζ_ε ∗ ·`, the mollifier of (0.22)) and pass to the limit by
dominated convergence and the `L¹` convergence of mollifications.
-/

open MeasureTheory Set Filter
open scoped Topology Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Convergence of mollifications -/

/-- `ζ_ε ∗ u` is Mathlib's convolution `u ⋆ ζ_ε`. -/
theorem mollifierConv_eq_convolution (ε : ℝ) (u : Vec d → ℝ) :
    mollifierConv ε u =
      u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (scaledMollifier ε : Vec d → ℝ) := by
  funext x
  rw [convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  ring

theorem integrable_mollifierConv {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} (hu : Integrable u) :
    Integrable (mollifierConv ε u) := by
  rw [mollifierConv_eq_convolution]
  exact hu.integrable_convolution _ (integrable_scaledMollifier hε)

/-- `∫ ζ_ε ∗ u = ∫ u`. -/
theorem integral_mollifierConv {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} (hu : Integrable u) :
    ∫ x, mollifierConv ε u x = ∫ x, u x := by
  rw [mollifierConv_eq_convolution, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu (integrable_scaledMollifier hε),
    integral_scaledMollifier hε]
  simp

/-- `|ζ_ε ∗ u| ≤ C` if `|u| ≤ C` almost everywhere. -/
theorem abs_mollifierConv_le {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {C : ℝ}
    (hu : ∀ᵐ y, |u y| ≤ C) (x : Vec d) : |mollifierConv ε u x| ≤ C := by
  have h := norm_integral_le_of_norm_le (f := fun y => scaledMollifier ε (x - y) * u y)
    ((integrable_scaledMollifier_sub hε x).mul_const C)
    (hu.mono fun y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledMollifier_nonneg hε _)]
      exact mul_le_mul_of_nonneg_left hy (scaledMollifier_nonneg hε _))
  rw [integral_mul_const, integral_scaledMollifier_sub hε, one_mul, Real.norm_eq_abs] at h
  exact h

/-- `ζ_ε ∗ u ≥ c` if `u ≥ c` almost everywhere. -/
theorem le_mollifierConv {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} (hu : LocallyIntegrable u volume)
    {c : ℝ} (huc : ∀ᵐ y, c ≤ u y) (x : Vec d) : c ≤ mollifierConv ε u x := by
  have hb : IntegrableOn u (ball x ε) :=
    (hu.integrableOn_isCompact (isCompact_closedBall x ε)).mono_set fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact ((mollifier_norm_le_euclideanNorm _).trans (le_of_lt hy))
  have h := mollifierConv_sub_const hε hb c
  have h0 : 0 ≤ ∫ y, scaledMollifier ε (x - y) * (u y - c) :=
    integral_nonneg_of_ae (huc.mono fun y hy =>
      mul_nonneg (scaledMollifier_nonneg hε _) (sub_nonneg.2 hy))
  linarith

/-- **Lebesgue's differentiation theorem for the mollifier**: `ζ_{ε_n} ∗ u → u` almost everywhere
for `u ∈ L¹_loc` and `ε_n → 0`. -/
theorem ae_tendsto_mollifierConv {u : Vec d → ℝ} (hu : LocallyIntegrable u volume)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ x, Tendsto (fun n => mollifierConv (ε n) u x) atTop (𝓝 (u x)) := by
  obtain ⟨C, -, hC⟩ := exists_abs_scaledMollifier_le (d := d)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hu 1] with x hx
  have hε' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hε⟩
  have h1 := hx (fun _ => x) ε hε' (Eventually.of_forall fun n => by
    simpa using (hε n).le)
  refine tendsto_integral_smul_of_tendsto_average_norm_sub (C * 2 ^ d) h1
    (Eventually.of_forall fun n => hu.integrableOn_isCompact (isCompact_closedBall _ _))
    (tendsto_const_nhds.congr fun n => (integral_scaledMollifier_sub (hε n) x).symm)
    (Eventually.of_forall fun n y hy => ?_) (Eventually.of_forall fun n y => ?_)
  · by_contra h
    apply hy
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
    exact scaledMollifier_sub_eq_zero_of_le (hε n)
      ((le_of_lt h).trans (mollifier_norm_le_euclideanNorm _))
  · rw [measureReal_def, Real.volume_pi_closedBall _ (hε n).le, Fintype.card_fin,
      ENNReal.toReal_ofReal (by have := hε n; positivity)]
    refine (hC (ε n) (hε n) (x - y)).trans_eq ?_
    have := (hε n).ne'
    rw [mul_pow]
    field_simp

/-- **Scheffé's argument**: for `0 ≤ v ∈ L¹`, `ζ_{ε_n} ∗ v → v` in `L¹`. -/
private theorem tendsto_integral_abs_mollifierConv_sub_of_nonneg {v : Vec d → ℝ}
    (hv : Integrable v) (hv0 : ∀ x, 0 ≤ v x) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |mollifierConv (ε n) v x - v x|) atTop (𝓝 0) := by
  set F : ℕ → Vec d → ℝ := fun n => mollifierConv (ε n) v with hF
  have hF0 : ∀ n x, 0 ≤ F n x := fun n x => le_mollifierConv (hε n) hv.locallyIntegrable
    (Eventually.of_forall hv0) x
  have hFi : ∀ n, Integrable (F n) := fun n => integrable_mollifierConv (hε n) hv
  have hm : ∀ n, Integrable fun x => max (v x - F n x) 0 := fun n =>
    (hv.sub (hFi n)).pos_part
  have e : ∀ n, ∫ x, |F n x - v x| = 2 * ∫ x, max (v x - F n x) 0 := fun n => by
    have h1 : ∀ x, |F n x - v x| = (F n x - v x) + 2 * max (v x - F n x) 0 := fun x => by
      rcases le_total (v x) (F n x) with h | h
      · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
      · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
    have hI : ∫ x, F n x = ∫ x, v x := integral_mollifierConv (hε n) hv
    simp_rw [h1]
    have J1 : Integrable fun x => F n x - v x := (hFi n).sub hv
    have J2 : Integrable fun x => 2 * max (v x - F n x) 0 := (hm n).const_mul 2
    rw [integral_add J1 J2, integral_sub (hFi n) hv, hI,
      sub_self, zero_add, integral_const_mul]
  show Tendsto (fun n => ∫ x, |F n x - v x|) atTop (𝓝 0)
  rw [show (fun n => ∫ x, |F n x - v x|) = fun n => 2 * ∫ x, max (v x - F n x) 0 from funext e]
  have hT : Tendsto (fun n => ∫ x, max (v x - F n x) 0) atTop (𝓝 (∫ _ : Vec d, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence v (fun n => (hm n).aestronglyMeasurable) hv
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hF0 n x]) (hv0 x)
    · filter_upwards [ae_tendsto_mollifierConv hv.locallyIntegrable hε hε0] with x hx
      have := ((tendsto_const_nhds (x := v x)).sub hx).max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using this
  simpa using hT.const_mul 2

/-- **`ζ_{ε_n} ∗ u → u` in `L¹`** for `u ∈ L¹` and `ε_n → 0`. -/
theorem tendsto_integral_abs_mollifierConv_sub {u : Vec d → ℝ} (hu : Integrable u)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |mollifierConv (ε n) u x - u x|) atTop (𝓝 0) := by
  set up : Vec d → ℝ := fun x => max (u x) 0 with hup
  set um : Vec d → ℝ := fun x => max (-u x) 0 with hum
  have hupi : Integrable up := hu.pos_part
  have humi : Integrable um := hu.neg.pos_part
  have T := (tendsto_integral_abs_mollifierConv_sub_of_nonneg hupi (fun x => le_max_right _ _)
    hε hε0).add (tendsto_integral_abs_mollifierConv_sub_of_nonneg humi
      (fun x => le_max_right _ _) hε hε0)
  rw [add_zero] at T
  have hsplit : ∀ n x, mollifierConv (ε n) u x =
      mollifierConv (ε n) up x - mollifierConv (ε n) um x := fun n x => by
    have e : u = fun y => up y - um y := funext fun y => by
      simp only [hup, hum]
      rcases le_total 0 (u y) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hi : ∀ w : Vec d → ℝ, Integrable w →
        Integrable fun y => scaledMollifier (ε n) (x - y) * w y := fun w hw =>
      integrable_scaledMollifier_sub_mul (hε n) hw.integrableOn
    conv_lhs => rw [e]
    unfold mollifierConv
    rw [← integral_sub (hi up hupi) (hi um humi)]
    exact integral_congr_ae (Eventually.of_forall fun y => by beta_reduce; ring)
  have hFi : ∀ n, Integrable fun x => |mollifierConv (ε n) u x - u x| := fun n =>
    ((integrable_mollifierConv (hε n) hu).sub hu).abs
  refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_) T
  have J1 : Integrable fun x => |mollifierConv (ε n) up x - up x| :=
    ((integrable_mollifierConv (hε n) hupi).sub hupi).abs
  have J2 : Integrable fun x => |mollifierConv (ε n) um x - um x| :=
    ((integrable_mollifierConv (hε n) humi).sub humi).abs
  rw [← integral_add J1 J2]
  refine integral_mono (hFi n) (J1.add J2) fun x => ?_
  have e : u x = up x - um x := by
    simp only [hup, hum]
    rcases le_total 0 (u x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  show |mollifierConv (ε n) u x - u x| ≤
    |mollifierConv (ε n) up x - up x| + |mollifierConv (ε n) um x - um x|
  rw [hsplit n x, e, show mollifierConv (ε n) up x - mollifierConv (ε n) um x - (up x - um x) =
    (mollifierConv (ε n) up x - up x) - (mollifierConv (ε n) um x - um x) by ring]
  exact abs_sub _ _

/-! ## Integration lemmas -/

/-- Dominated convergence on `V` with a domination `B |a|`. -/
private theorem tendsto_setIntegral_of_le_mul {V : Set (Vec d)} {a : Vec d → ℝ}
    (ha : IntegrableOn a V) {F : ℕ → Vec d → ℝ} {L : Vec d → ℝ} {B : ℝ}
    (hFm : ∀ n, AEStronglyMeasurable (F n) (volume.restrict V))
    (hFB : ∀ n x, |F n x| ≤ B * |a x|)
    (hlim : ∀ᵐ x ∂(volume.restrict V), Tendsto (fun n => F n x) atTop (𝓝 (L x))) :
    Tendsto (fun n => ∫ x in V, F n x) atTop (𝓝 (∫ x in V, L x)) :=
  tendsto_integral_of_dominated_convergence (fun x => B * |a x|) hFm (ha.abs.const_mul B)
    (fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hFB n x) hlim

/-- A bounded factor does not see an `L¹`-small change: if `|a_n| ≤ A` and `b_n → c` in `L¹`,
then `∫_V a_n b_n - ∫_V a_n c → 0`. -/
private theorem tendsto_setIntegral_mul_sub_of_L1 {V : Set (Vec d)} {a : ℕ → Vec d → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (ham : ∀ n, AEStronglyMeasurable (a n) (volume.restrict V))
    (haA : ∀ n, ∀ᵐ x ∂(volume.restrict V), |a n x| ≤ A)
    {b : ℕ → Vec d → ℝ} {c : Vec d → ℝ} (hb : ∀ n, Integrable (b n)) (hc : Integrable c)
    (hlim : Tendsto (fun n => ∫ x, |b n x - c x|) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x in V, a n x * b n x) - ∫ x in V, a n x * c x) atTop (𝓝 0) := by
  have hbd : ∀ n, ∀ᵐ x ∂(volume.restrict V), ‖a n x‖ ≤ A := fun n =>
    (haA n).mono fun x hx => by rwa [Real.norm_eq_abs]
  have I1 : ∀ n, Integrable (fun x => a n x * b n x) (volume.restrict V) := fun n =>
    (hb n).integrableOn.bdd_mul (ham n) (hbd n)
  have I2 : ∀ n, Integrable (fun x => a n x * c x) (volume.restrict V) := fun n =>
    hc.integrableOn.bdd_mul (ham n) (hbd n)
  have T := hlim.const_mul A
  rw [mul_zero] at T
  refine squeeze_zero_norm (fun n => ?_) T
  rw [← integral_sub (I1 n) (I2 n)]
  have hgi : Integrable (fun x => A * |b n x - c x|) := ((hb n).sub hc).abs.const_mul A
  refine (norm_integral_le_of_norm_le hgi.integrableOn ((haA n).mono fun x hx => ?_)).trans ?_
  · rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral ((hb n).sub hc).abs
      (Eventually.of_forall fun x => abs_nonneg _)) hA

/-- A function in `L¹_loc(V)` times a function bounded on compact subsets of `V` is in
`L¹_loc(V)`. -/
private theorem locallyIntegrableOn_mul_of_bounded {V : Set (Vec d)} (hV : IsOpen V)
    {a b : Vec d → ℝ} (ha : LocallyIntegrableOn a V volume)
    (hbm : AEStronglyMeasurable b (volume.restrict V))
    (hb : ∀ K ⊆ V, IsCompact K → ∃ C, ∀ᵐ x ∂(volume.restrict K), |b x| ≤ C) :
    LocallyIntegrableOn (fun x => b x * a x) V volume := by
  rw [locallyIntegrableOn_iff hV.isLocallyClosed]
  intro K hKV hK
  obtain ⟨C, hC⟩ := hb K hKV hK
  exact (ha.integrableOn_compact_subset hKV hK).bdd_mul (hbm.mono_measure
    (Measure.restrict_mono hKV le_rfl)) (hC.mono fun x hx => by rwa [Real.norm_eq_abs])

/-- `a (b φ)` is integrable on `V` for `a ∈ L¹_loc(V)`, `b` bounded on the support of the test
`φ`. -/
private theorem integrableOn_mul_bdd_test {V : Set (Vec d)} (hV : IsOpen V) {a b φ : Vec d → ℝ}
    (ha : LocallyIntegrableOn a V volume) (hbm : AEStronglyMeasurable b (volume.restrict V))
    {C : ℝ} (hbC : ∀ᵐ x ∂(volume.restrict (tsupport φ)), |b x| ≤ C)
    (hφ : IsSpatialTest V φ) : IntegrableOn (fun x => a x * (b x * φ x)) V := by
  obtain ⟨B, hB⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  have h1 : IntegrableOn (fun x => a x * (b x * φ x)) (tsupport φ) :=
    (ha.integrableOn_compact_subset hφ.2.2 hφ.2.1).mul_bdd (c := |C| * B)
      ((hbm.mono_measure (Measure.restrict_mono hφ.2.2 le_rfl)).mul
        hφ.1.continuous.aestronglyMeasurable)
      (hbC.mono fun x hx => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hx.trans (le_abs_self C)) (hB x) (norm_nonneg _) (abs_nonneg _))
  exact h1.of_forall_sdiff_eq_zero hV.measurableSet fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx.2, mul_zero, mul_zero]

/-! ## The localized mollification -/

/-- The radii `ε_n = δ / (2 (n + 1))`. -/
private theorem mollifier_radii {δ : ℝ} (hδ : 0 < δ) :
    (∀ n : ℕ, 0 < δ / (2 * ((n : ℝ) + 1))) ∧ (∀ n : ℕ, δ / (2 * ((n : ℝ) + 1)) < δ) ∧
      Tendsto (fun n : ℕ => δ / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
  refine ⟨fun n => by positivity, fun n => div_lt_self hδ (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith), ?_⟩
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2)
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp

/-- **The derivative of the localized mollification**: if `∇u = Du` weakly in `V`,
`cthickening δ K ⊆ V`, `ut = u` and `ht = ∂_k u` on `cthickening δ K`, then for `0 < ε < δ` and
`x ∈ K`, `∂_k (ζ_ε ∗ ut)(x) = (ζ_ε ∗ h̃)(x)`. -/
private theorem coordinateDerivative_mollifierConv_local {V : Set (Vec d)} {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (hu : HasWeakGradient V u Du) {K : Set (Vec d)} {δ ε : ℝ}
    (hKV : Metric.cthickening δ K ⊆ V) (hε : 0 < ε) (hεδ : ε < δ) {ut ht : Vec d → ℝ}
    (hut : ∀ y ∈ Metric.cthickening δ K, ut y = u y) (k : Fin d)
    (hht : ∀ y ∈ Metric.cthickening δ K, ht y = Du y k) {x : Vec d} (hx : x ∈ K) :
    coordinateDerivative k (mollifierConv ε ut) x = mollifierConv ε ht x := by
  have hV'K : Metric.thickening δ K ⊆ Metric.cthickening δ K :=
    Metric.thickening_subset_cthickening _ _
  have hV' : IsOpen (Metric.thickening δ K) := Metric.isOpen_thickening
  have hw : HasWeakGradient (Metric.thickening δ K) ut Du :=
    (hu.mono (hV'K.trans hKV)).congr_ae ((ae_restrict_mem hV'.measurableSet).mono
      fun y hy => (hut y (hV'K hy)).symm) (ae_of_all _ fun _ => rfl)
  have hball : ∀ y, euclideanNorm (y - x) ≤ ε → y ∈ Metric.thickening δ K := fun y hy =>
    Metric.mem_thickening_iff.2 ⟨x, hx, by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt ((mollifier_norm_le_euclideanNorm _).trans hy) hεδ⟩
  rw [coordinateDerivative_mollifierConv_apply_of_hasWeakGradient hε hV' hw hball k]
  exact mollifierConv_congr_of_eqOn hε fun y hy =>
    (hht y (hV'K (hball y (le_of_lt (show euclideanNorm (y - x) < ε from hy))))).symm

/-! ## The product rule -/

/-- **The product rule in `W^{1,1}_loc ∩ L^∞_loc`**: if `f` and `g` have weak gradients `Df` and
`Dg` in an open set `V` and are bounded on every compact subset of `V`, then
`∇(f g) = f Dg + g Df` weakly in `V`. -/
theorem HasWeakGradient.mul_of_bounded {V : Set (Vec d)} (hV : IsOpen V) {f g : Vec d → ℝ}
    {Df Dg : Vec d → Vec d} (hf : HasWeakGradient V f Df) (hg : HasWeakGradient V g Dg)
    (hfb : ∀ K ⊆ V, IsCompact K → ∃ C, ∀ᵐ x ∂(volume.restrict K), |f x| ≤ C)
    (hgb : ∀ K ⊆ V, IsCompact K → ∃ C, ∀ᵐ x ∂(volume.restrict K), |g x| ≤ C) :
    HasWeakGradient V (fun x => f x * g x) (fun x => f x • Dg x + g x • Df x) := by
  intro k
  have hfm : AEStronglyMeasurable f (volume.restrict V) := (hf k).1.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g (volume.restrict V) := (hg k).1.aestronglyMeasurable
  refine ⟨locallyIntegrableOn_mul_of_bounded hV (hg k).1 hfm hfb, ?_, fun φ hφ => ?_⟩
  · show LocallyIntegrableOn (fun x => f x * Dg x k + g x * Df x k) V volume
    exact (locallyIntegrableOn_mul_of_bounded hV (hg k).2.1 hfm hfb).add
      (locallyIntegrableOn_mul_of_bounded hV (hf k).2.1 hgm hgb)
  show ∫ x in V, f x * g x * coordinateDerivative k φ x =
    -∫ x in V, (f x * Dg x k + g x * Df x k) * φ x
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hφ.2.1
  have hKV : K ⊆ V := hφ.2.2
  obtain ⟨δ, hδ, hK₂V⟩ := hK.exists_cthickening_subset_open hV hKV
  set K₂ := Metric.cthickening δ K with hK₂def
  have hK₂ : IsCompact K₂ := hK.cthickening
  have hK₂m : MeasurableSet K₂ := Metric.isClosed_cthickening.measurableSet
  have hKK₂ : K ⊆ K₂ := Metric.self_subset_cthickening K
  obtain ⟨hεpos, hεδ, hε0⟩ := mollifier_radii hδ
  set ε : ℕ → ℝ := fun n => δ / (2 * ((n : ℝ) + 1)) with hεdef
  -- the localized `f` and `∂_k f`
  set fl : Vec d → ℝ := K₂.indicator f with hfl
  set hl : Vec d → ℝ := K₂.indicator fun y => Df y k with hhl
  have hfli : Integrable fl :=
    (integrable_indicator_iff hK₂m).2 ((hf k).1.integrableOn_compact_subset hK₂V hK₂)
  have hhli : Integrable hl :=
    (integrable_indicator_iff hK₂m).2 ((hf k).2.1.integrableOn_compact_subset hK₂V hK₂)
  obtain ⟨Cf, hCf⟩ := hfb K₂ hK₂V hK₂
  have hflb : ∀ᵐ y, |fl y| ≤ |Cf| := ((ae_restrict_iff' hK₂m).1 hCf).mono fun y hy => by
    by_cases hyK : y ∈ K₂
    · rw [hfl, indicator_of_mem hyK]; exact (hy hyK).trans (le_abs_self _)
    · rw [hfl, indicator_of_notMem hyK, abs_zero]; exact abs_nonneg _
  obtain ⟨Cg, hCg⟩ := hgb K hKV hK
  obtain ⟨Bφ, hBφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  have hBφ' : ∀ x, |φ x| ≤ Bφ := fun x => by rw [← Real.norm_eq_abs]; exact hBφ x
  set fn : ℕ → Vec d → ℝ := fun n => mollifierConv (ε n) fl with hfn
  set mn : ℕ → Vec d → ℝ := fun n => mollifierConv (ε n) hl with hmn
  have hfnc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fn n) := fun n =>
    contDiff_mollifierConv (hεpos n) hfli.locallyIntegrable
  have hmnc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (mn n) := fun n =>
    contDiff_mollifierConv (hεpos n) hhli.locallyIntegrable
  have hfnb : ∀ n x, |fn n x| ≤ |Cf| := fun n x => abs_mollifierConv_le (hεpos n) hflb x
  have hφK : ∀ x ∉ K, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdφK : ∀ x ∉ K, coordinateDerivative k φ x = 0 := fun x hx =>
    coordinateDerivative_eq_zero_of_notMem_tsupport hx k
  have hdφ : IsSpatialTest V (coordinateDerivative k φ) := isSpatialTest_coordinateDerivative hφ k
  -- the identity for the mollified `f`
  have hid : ∀ n, (∫ x in V, g x * (fn n x * coordinateDerivative k φ x)) +
      (∫ x in V, g x * (mn n x * φ x)) = -∫ x in V, Dg x k * (fn n x * φ x) := fun n => by
    have h := (hg k).2.2 _ (isSpatialTest_smooth_mul hφ (hfnc n))
    have e : ∀ x, g x * coordinateDerivative k (fun y => fn n y * φ y) x =
        g x * (fn n x * coordinateDerivative k φ x) + g x * (mn n x * φ x) := fun x => by
      rw [coordinateDerivative_smooth_mul_smooth (hfnc n) hφ.1 k x]
      by_cases hx : x ∈ K
      · rw [coordinateDerivative_mollifierConv_local hf hK₂V (hεpos n) (hεδ n)
          (fun y hy => indicator_of_mem hy f) k (ht := hl) (fun y hy => indicator_of_mem hy _) hx]
        ring
      · rw [hφK x hx]; ring
    simp_rw [e] at h
    rwa [integral_add (integrableOn_mul_spatialTest (hg k).1
      (isSpatialTest_smooth_mul hdφ (hfnc n)))
      (integrableOn_mul_spatialTest (hg k).1 (isSpatialTest_smooth_mul hφ (hmnc n)))] at h
  have hfae := ae_restrict_of_ae (μ := volume) (s := V)
    (ae_tendsto_mollifierConv hfli.locallyIntegrable hεpos hε0)
  -- the three limits
  have TA : Tendsto (fun n => ∫ x in V, g x * (fn n x * coordinateDerivative k φ x)) atTop
      (𝓝 (∫ x in V, g x * (f x * coordinateDerivative k φ x))) := by
    refine tendsto_setIntegral_of_le_mul (integrableOn_mul_spatialTest (hg k).1 hdφ)
      (B := |Cf|) (fun n => hgm.mul ((hfnc n).continuous.mul
        (continuous_coordinateDerivative (hφ.1.of_le (by exact_mod_cast le_top)) k)).aestronglyMeasurable)
      (fun n x => ?_) ?_
    · simp only [abs_mul]
      nlinarith [hfnb n x, abs_nonneg (g x), abs_nonneg (coordinateDerivative k φ x),
        mul_nonneg (abs_nonneg (g x)) (abs_nonneg (coordinateDerivative k φ x))]
    · filter_upwards [hfae] with x hx
      by_cases hxK : x ∈ K₂
      · rw [hfl, indicator_of_mem hxK] at hx
        exact (hx.mul_const _).const_mul _
      · simp only [hdφK x fun h => hxK (hKK₂ h), mul_zero]
        exact tendsto_const_nhds
  have TC : Tendsto (fun n => ∫ x in V, Dg x k * (fn n x * φ x)) atTop
      (𝓝 (∫ x in V, Dg x k * (f x * φ x))) := by
    refine tendsto_setIntegral_of_le_mul (integrableOn_mul_spatialTest (hg k).2.1 hφ)
      (B := |Cf|) (fun n => (hg k).2.1.aestronglyMeasurable.mul ((hfnc n).continuous.mul
        hφ.1.continuous).aestronglyMeasurable) (fun n x => ?_) ?_
    · simp only [abs_mul]
      nlinarith [hfnb n x, abs_nonneg (Dg x k), abs_nonneg (φ x),
        mul_nonneg (abs_nonneg (Dg x k)) (abs_nonneg (φ x))]
    · filter_upwards [hfae] with x hx
      by_cases hxK : x ∈ K₂
      · rw [hfl, indicator_of_mem hxK] at hx
        exact (hx.mul_const _).const_mul _
      · simp only [hφK x fun h => hxK (hKK₂ h), mul_zero]
        exact tendsto_const_nhds
  have hgφb : ∀ᵐ x ∂(volume.restrict V), |g x * φ x| ≤ |Cg| * Bφ :=
    ae_restrict_of_ae (((ae_restrict_iff' hK.isClosed.measurableSet).1 hCg).mono fun x hx => by
      rw [abs_mul]
      by_cases hxK : x ∈ K
      · exact mul_le_mul ((hx hxK).trans (le_abs_self _)) (hBφ' x) (abs_nonneg _)
          (abs_nonneg _)
      · rw [hφK x hxK, abs_zero, mul_zero]
        exact mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hBφ x)))
  have TB0 := tendsto_setIntegral_mul_sub_of_L1 (V := V) (a := fun _ x => g x * φ x)
    (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hBφ 0)))
    (fun _ => hgm.mul hφ.1.continuous.aestronglyMeasurable) (fun _ => hgφb)
    (fun n => integrable_mollifierConv (hεpos n) hhli) hhli
    (tendsto_integral_abs_mollifierConv_sub hhli hεpos hε0)
  have eB : ∀ n, ∫ x in V, g x * (mn n x * φ x) = ∫ x in V, g x * φ x * mn n x := fun n =>
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  have eL : ∫ x in V, g x * φ x * hl x = ∫ x in V, g x * (Df x k * φ x) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hxK : x ∈ K₂
      · simp only [hhl, indicator_of_mem hxK]; ring
      · beta_reduce; rw [hφK x fun h => hxK (hKK₂ h)]; ring)
  have TB : Tendsto (fun n => ∫ x in V, g x * (mn n x * φ x)) atTop
      (𝓝 (∫ x in V, g x * (Df x k * φ x))) := by
    have := TB0.add (tendsto_const_nhds (x := ∫ x in V, g x * φ x * hl x))
    rw [zero_add, eL] at this
    exact this.congr fun n => by rw [eB]; ring
  have hlim := tendsto_nhds_unique (TA.add TB) (TC.neg.congr fun n => (hid n).symm)
  have I1 : IntegrableOn (fun x => Dg x k * (f x * φ x)) V :=
    integrableOn_mul_bdd_test hV (hg k).2.1 hfm (C := Cf)
      (ae_restrict_of_ae_restrict_of_subset hKK₂ hCf) hφ
  have I2 : IntegrableOn (fun x => g x * (Df x k * φ x)) V := by
    have := integrableOn_mul_bdd_test hV (hf k).2.1 hgm (C := Cg) hCg hφ
    exact this.congr_fun (fun x _ => by ring) hV.measurableSet
  have e1 : ∫ x in V, f x * g x * coordinateDerivative k φ x =
      ∫ x in V, g x * (f x * coordinateDerivative k φ x) :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  have e2 : ∫ x in V, (f x * Dg x k + g x * Df x k) * φ x =
      (∫ x in V, Dg x k * (f x * φ x)) + ∫ x in V, g x * (Df x k * φ x) := by
    rw [← integral_add I1 I2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e1, e2]
  linarith

/-! ## The inverse and the quotient -/

/-- **The chain rule for `1 / N`**: if `∇N = DN` weakly in an open set `V` and `N ≥ c > 0` almost
everywhere in `V`, then `∇(1 / N) = -DN / N²` weakly in `V`. -/
theorem HasWeakGradient.inv_of_ge {V : Set (Vec d)} (hV : IsOpen V) {N : Vec d → ℝ}
    {DN : Vec d → Vec d} (hN : HasWeakGradient V N DN) {c : ℝ} (hc : 0 < c)
    (hNc : ∀ᵐ x ∂(volume.restrict V), c ≤ N x) :
    HasWeakGradient V (fun x => (N x)⁻¹) (fun x => -((N x ^ 2)⁻¹) • DN x) := by
  intro k
  have hNm : AEStronglyMeasurable N (volume.restrict V) := (hN k).1.aestronglyMeasurable
  have hinvm : AEStronglyMeasurable (fun x => (N x)⁻¹) (volume.restrict V) :=
    hNm.aemeasurable.inv.aestronglyMeasurable
  have hinvb : ∀ᵐ x ∂(volume.restrict V), |(N x)⁻¹| ≤ c⁻¹ := hNc.mono fun x hx => by
    rw [abs_of_pos (inv_pos.2 (hc.trans_le hx))]
    exact inv_anti₀ hc hx
  have hsqm : AEStronglyMeasurable (fun x => -((N x ^ 2)⁻¹)) (volume.restrict V) :=
    ((hNm.aemeasurable.pow_const 2).inv.neg).aestronglyMeasurable
  have hsqb : ∀ᵐ x ∂(volume.restrict V), |-((N x ^ 2)⁻¹)| ≤ (c ^ 2)⁻¹ := hNc.mono fun x hx => by
    rw [abs_neg, abs_of_pos (inv_pos.2 (pow_pos (hc.trans_le hx) 2))]
    exact inv_anti₀ (pow_pos hc 2) (pow_le_pow_left₀ hc.le hx 2)
  refine ⟨?_, ?_, fun φ hφ => ?_⟩
  · have h := locallyIntegrableOn_mul_of_bounded hV
      ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn V) hinvm
      (fun K hKV _ => ⟨c⁻¹, ae_restrict_of_ae_restrict_of_subset hKV hinvb⟩)
    simpa only [mul_one] using h
  · show LocallyIntegrableOn (fun x => -((N x ^ 2)⁻¹) * DN x k) V volume
    exact locallyIntegrableOn_mul_of_bounded hV (hN k).2.1 hsqm
      (fun K hKV _ => ⟨(c ^ 2)⁻¹, ae_restrict_of_ae_restrict_of_subset hKV hsqb⟩)
  show ∫ x in V, (N x)⁻¹ * coordinateDerivative k φ x =
    -∫ x in V, (-((N x ^ 2)⁻¹) * DN x k) * φ x
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hφ.2.1
  have hKV : K ⊆ V := hφ.2.2
  obtain ⟨δ, hδ, hK₂V⟩ := hK.exists_cthickening_subset_open hV hKV
  set K₂ := Metric.cthickening δ K with hK₂def
  have hK₂ : IsCompact K₂ := hK.cthickening
  have hK₂m : MeasurableSet K₂ := Metric.isClosed_cthickening.measurableSet
  have hKK₂ : K ⊆ K₂ := Metric.self_subset_cthickening K
  obtain ⟨hεpos, hεδ, hε0⟩ := mollifier_radii hδ
  set ε : ℕ → ℝ := fun n => δ / (2 * ((n : ℝ) + 1)) with hεdef
  -- `N` extended by `c` outside `K₂`, and the localized `∂_k N`
  set Nl : Vec d → ℝ := fun y => K₂.indicator (fun z => N z - c) y + c with hNl
  set hl : Vec d → ℝ := K₂.indicator fun y => DN y k with hhl
  have hNlK : ∀ y ∈ K₂, Nl y = N y := fun y hy => by
    simp only [hNl, indicator_of_mem hy]; ring
  have hNli : LocallyIntegrable Nl volume :=
    ((integrable_indicator_iff hK₂m).2 (((hN k).1.integrableOn_compact_subset hK₂V hK₂).sub
      (integrableOn_const hK₂.measure_lt_top.ne))).locallyIntegrable.add
      (locallyIntegrable_const c)
  have hNlc : ∀ᵐ y, c ≤ Nl y :=
    ((ae_restrict_iff' hK₂m).1 (ae_restrict_of_ae_restrict_of_subset hK₂V hNc)).mono
      fun y hy => by
        by_cases hyK : y ∈ K₂
        · rw [hNlK y hyK]; exact hy hyK
        · simp only [hNl, indicator_of_notMem hyK, zero_add, le_refl]
  have hhli : Integrable hl :=
    (integrable_indicator_iff hK₂m).2 ((hN k).2.1.integrableOn_compact_subset hK₂V hK₂)
  set Nn : ℕ → Vec d → ℝ := fun n => mollifierConv (ε n) Nl with hNn
  set mn : ℕ → Vec d → ℝ := fun n => mollifierConv (ε n) hl with hmn
  have hNnc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Nn n) := fun n => contDiff_mollifierConv (hεpos n) hNli
  have hmnc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (mn n) := fun n =>
    contDiff_mollifierConv (hεpos n) hhli.locallyIntegrable
  have hNnge : ∀ n x, c ≤ Nn n x := fun n x => le_mollifierConv (hεpos n) hNli hNlc x
  have hNnpos : ∀ n x, 0 < Nn n x := fun n x => hc.trans_le (hNnge n x)
  have hunc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x => (Nn n x)⁻¹) := fun n =>
    (hNnc n).inv fun x => (hNnpos n x).ne'
  have hφK : ∀ x ∉ K, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdφK : ∀ x ∉ K, coordinateDerivative k φ x = 0 := fun x hx =>
    coordinateDerivative_eq_zero_of_notMem_tsupport hx k
  have hdφ : IsSpatialTest V (coordinateDerivative k φ) := isSpatialTest_coordinateDerivative hφ k
  obtain ⟨Bφ, hBφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  have hBφ' : ∀ x, |φ x| ≤ Bφ := fun x => by rw [← Real.norm_eq_abs]; exact hBφ x
  -- the classical identity for `1 / N_n`
  have hder : ∀ n x, coordinateDerivative k (fun y => (Nn n y)⁻¹) x =
      -((Nn n x ^ 2)⁻¹) * coordinateDerivative k (Nn n) x := fun n x => by
    have h := (hasFDerivAt_inv (𝕜 := ℝ) (hNnpos n x).ne').comp x
      (((hNnc n).differentiable (by simp)) x).hasFDerivAt
    unfold coordinateDerivative
    rw [show (fun y => (Nn n y)⁻¹) = (fun t : ℝ => t⁻¹) ∘ Nn n from rfl, h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    ring
  have hid : ∀ n, ∫ x in V, (Nn n x)⁻¹ * coordinateDerivative k φ x =
      ∫ x in V, φ x * (Nn n x ^ 2)⁻¹ * mn n x := fun n => by
    have h := ((hasWeakGradient_of_contDiff (U := V) (hunc n)) k).2.2 φ hφ
    refine h.trans ?_
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show -(coordinateDerivative k (fun y => (Nn n y)⁻¹) x * φ x) = _
    beta_reduce
    rw [hder]
    by_cases hx : x ∈ K
    · rw [coordinateDerivative_mollifierConv_local hN hK₂V (hεpos n) (hεδ n) hNlK k
        (ht := hl) (fun y hy => indicator_of_mem hy _) hx]
      ring
    · rw [hφK x hx]; ring
  have hNae := ae_restrict_of_ae (μ := volume) (s := V)
    (ae_tendsto_mollifierConv hNli hεpos hε0)
  -- the limit of the left side
  have TL : Tendsto (fun n => ∫ x in V, (Nn n x)⁻¹ * coordinateDerivative k φ x) atTop
      (𝓝 (∫ x in V, (N x)⁻¹ * coordinateDerivative k φ x)) := by
    refine tendsto_setIntegral_of_le_mul
      (hdφ.1.continuous.integrable_of_hasCompactSupport hdφ.2.1).integrableOn (B := c⁻¹)
      (fun n => (((hunc n).continuous.mul (continuous_coordinateDerivative
        (hφ.1.of_le (by exact_mod_cast le_top)) k))).aestronglyMeasurable) (fun n x => ?_) ?_
    · rw [abs_mul, abs_of_pos (inv_pos.2 (hNnpos n x))]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hNnge n x)) (abs_nonneg _)
    · filter_upwards [hNae, hNc] with x hx hxc
      by_cases hxK : x ∈ K₂
      · rw [hNlK x hxK] at hx
        exact (hx.inv₀ (hc.trans_le hxc).ne').mul_const _
      · simp only [hdφK x fun h => hxK (hKK₂ h), mul_zero]
        exact tendsto_const_nhds
  -- the limit of the right side
  have hab : ∀ n x, |φ x * (Nn n x ^ 2)⁻¹| ≤ Bφ * (c ^ 2)⁻¹ := fun n x => by
    rw [abs_mul, abs_of_pos (inv_pos.2 (pow_pos (hNnpos n x) 2))]
    exact mul_le_mul (hBφ' x) (inv_anti₀ (pow_pos hc 2) (pow_le_pow_left₀ hc.le (hNnge n x) 2))
      (inv_nonneg.2 (sq_nonneg _)) ((norm_nonneg _).trans (hBφ x))
  have TR0 := tendsto_setIntegral_mul_sub_of_L1 (V := V)
    (a := fun n x => φ x * (Nn n x ^ 2)⁻¹)
    (mul_nonneg ((norm_nonneg _).trans (hBφ 0)) (inv_nonneg.2 (sq_nonneg _)))
    (fun n => (hφ.1.continuous.mul (((hNnc n).continuous.pow 2).inv₀ fun x =>
      (pow_pos (hNnpos n x) 2).ne')).aestronglyMeasurable)
    (fun n => Eventually.of_forall (hab n))
    (fun n => integrable_mollifierConv (hεpos n) hhli) hhli
    (tendsto_integral_abs_mollifierConv_sub hhli hεpos hε0)
  have TR1 : Tendsto (fun n => ∫ x in V, φ x * (Nn n x ^ 2)⁻¹ * hl x) atTop
      (𝓝 (∫ x in V, φ x * (N x ^ 2)⁻¹ * hl x)) := by
    refine tendsto_setIntegral_of_le_mul hhli.integrableOn (B := Bφ * (c ^ 2)⁻¹)
      (fun n => ((hφ.1.continuous.mul (((hNnc n).continuous.pow 2).inv₀ fun x =>
        (pow_pos (hNnpos n x) 2).ne')).aestronglyMeasurable).mul hhli.aestronglyMeasurable.restrict)
      (fun n x => ?_) ?_
    · rw [abs_mul (φ x * (Nn n x ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hab n x) (abs_nonneg _)
    · filter_upwards [hNae, hNc] with x hx hxc
      by_cases hxK : x ∈ K₂
      · rw [hNlK x hxK] at hx
        exact (((hx.pow 2).inv₀ (pow_pos (hc.trans_le hxc) 2).ne').const_mul _).mul_const _
      · simp only [hφK x fun h => hxK (hKK₂ h), zero_mul]
        exact tendsto_const_nhds
  have TR : Tendsto (fun n => ∫ x in V, φ x * (Nn n x ^ 2)⁻¹ * mn n x) atTop
      (𝓝 (∫ x in V, φ x * (N x ^ 2)⁻¹ * hl x)) := by
    have := TR0.add TR1
    rw [zero_add] at this
    exact this.congr fun n => by ring
  have hlim := tendsto_nhds_unique TL (TR.congr fun n => (hid n).symm)
  rw [hlim, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hxK : x ∈ K₂
  · simp only [hhl, indicator_of_mem hxK]; ring
  · beta_reduce; rw [hφK x fun h => hxK (hKK₂ h)]; ring

/-- **The quotient rule in `W^{1,1}_loc ∩ L^∞_loc`**: if `f` and `N` have weak gradients `Df` and
`DN` in an open set `V`, `f` is bounded on every compact subset of `V` and `N ≥ c > 0` almost
everywhere in `V`, then `∇(f / N) = Df / N - f DN / N²` weakly in `V`. -/
theorem HasWeakGradient.div_of_ge {V : Set (Vec d)} (hV : IsOpen V) {f N : Vec d → ℝ}
    {Df DN : Vec d → Vec d} (hf : HasWeakGradient V f Df)
    (hfb : ∀ K ⊆ V, IsCompact K → ∃ C, ∀ᵐ x ∂(volume.restrict K), |f x| ≤ C)
    (hN : HasWeakGradient V N DN) {c : ℝ} (hc : 0 < c)
    (hNc : ∀ᵐ x ∂(volume.restrict V), c ≤ N x) :
    HasWeakGradient V (fun x => f x / N x) (fun x => (N x)⁻¹ • Df x - (f x / N x ^ 2) • DN x) := by
  have hinvb : ∀ K ⊆ V, IsCompact K → ∃ C, ∀ᵐ x ∂(volume.restrict K), |(N x)⁻¹| ≤ C :=
    fun K hKV _ => ⟨c⁻¹, ae_restrict_of_ae_restrict_of_subset hKV (hNc.mono fun x hx => by
      rw [abs_of_pos (inv_pos.2 (hc.trans_le hx))]
      exact inv_anti₀ hc hx)⟩
  have h := hf.mul_of_bounded hV (hN.inv_of_ge hV hc hNc) hfb hinvb
  have e1 : (fun x => f x / N x) = fun x => f x * (N x)⁻¹ := funext fun x => div_eq_mul_inv _ _
  have e2 : (fun x => (N x)⁻¹ • Df x - (f x / N x ^ 2) • DN x) =
      fun x => f x • (-((N x ^ 2)⁻¹) • DN x) + (N x)⁻¹ • Df x := funext fun x => by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1, e2]
  exact h

end QSH
