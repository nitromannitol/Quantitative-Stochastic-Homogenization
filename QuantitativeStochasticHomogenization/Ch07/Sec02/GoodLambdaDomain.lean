import QuantitativeStochasticHomogenization.Ch07.Sec01.GoodLambda
import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements

/-!
# The good-λ inequality (7.35) in the proof of Lemma 7.8

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, proof of Lemma 7.8, the good-λ inequality (7.35): the global version on a domain `U`
of the inequality (7.10) of the proof of Lemma 7.2 (`cz_goodLambda`). As there, `G` stands for
`ε⁻¹ g` and `η` for `εA + δ`, so that the hypotheses (7.31) and (7.32) read, for every `z ∈ U` and
every `ρ ∈ (0, D]`,
`‖h‖_{L̲^q(B_ρ(z) ∩ U)} ≤ A (‖G‖_{L̲²(B_{2ρ}(z) ∩ U)} + ‖f‖_{L̲²(B_{2ρ}(z) ∩ U)})` and
`‖f - h‖_{L̲²(B_ρ(z) ∩ U)} ≤ η (‖G‖_{L̲²(B_{2ρ}(z) ∩ U)} + ‖f‖_{L̲²(B_{2ρ}(z) ∩ U)})` for some `h`,
where `D` bounds the Euclidean diameter of `U`. With
`λ₀ = C_U² (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)})`, every `λ > λ₀` and `M ≥ 1` give
`∫_{U ∩ {|f| > Mλ}} f² ≤ 16 C_U³ (2 (M/2)^{2-q} A^q + 6 η²)
  (∫_{U ∩ {|f| > λ/4}} f² + ∫_{U ∩ {|G| > λ/4}} G²)` (`cz_goodLambda_domain`).

The proof is the book's ("proceeding as in the proof of Lemma 7.2, by introducing pointwise exit
radii ..., using (7.30) to control volume factors close to the boundary, and finally applying
Vitali's covering theorem"). With `E(z, ρ) = ‖f‖_{L̲²(B_ρ(z) ∩ U)} + ‖G‖_{L̲²(B_ρ(z) ∩ U)}`:

* at almost every `z ∈ U` with `|f(z)| > Mλ`, the balls `B_ρ(z)` are contained in the open set
  `U` for small `ρ`, so Lebesgue differentiation gives `λ < E(z, ρ)` for small `ρ`;
* the stopping radius is taken among the dyadic radii `2D/2^k`; at `k = 0` the ball `B_{2D}(z)`
  contains `U`, so `E(z, 2D) = ‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)}`, and (7.30) gives `E(z, 2D/2^k) ≤ λ₀`
  for `k ≤ 3`. This gives `r` with `λ < E(z, r)`, `E(z, 16r) ≤ λ` and `16r ≤ 2D`
  (`exists_cz_stopping_radius_domain`). The book's `λ₀` (7.34) is `(64^d C_U^8)^{1/2} E(x, R)`,
  `R = diam U`; the constants differ because the stopping radii are dyadic, as in Section 7.1;
* on the ball `B_{8r}(z) ∩ U` the level set estimate (7.15) (`setLIntegral_levelSet_le_of_approx`,
  for any set of finite positive measure) holds, the stopping bound (7.12)
  (`volume_mul_sq_le_levelSets`) holds on `B_r(z) ∩ U`, and (7.30) applied three times compares
  `|B_{8r}(z) ∩ U|` with `|B_r(z) ∩ U|`;
* the Vitali covering lemma (Lemma C.5) sums these bounds over a countable disjoint subfamily; the
  balls `B_r(z) ∩ U` of the subfamily are disjoint subsets of `U`.

The hypotheses are needed only at radii `ρ ≤ D`, which Lemma 7.8's hypotheses (at `r < 8 diam U`)
contain.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A ball centred at a point of an open set meets it in a set of positive measure. -/
theorem volume_ball_inter_ne_zero {U : Set (Vec d)} (hU : IsOpen U) {z : Vec d} (hz : z ∈ U)
    {r : ℝ} (hr : 0 < r) : volume (ball z r ∩ U) ≠ 0 :=
  ((isOpen_ball_vitali z r).inter hU).measure_ne_zero volume ⟨z, mem_ball_self_of_pos z hr, hz⟩

theorem volume_ball_inter_ne_top (U : Set (Vec d)) (z : Vec d) (r : ℝ) :
    volume (ball z r ∩ U) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_ball_ne_top' z r) (measure_mono inter_subset_left)

/-- If the Euclidean diameter of `U` is at most `D < ρ`, every ball of radius `ρ` centred in `U`
contains `U`. -/
theorem ball_inter_eq_of_diam_le {U : Set (Vec d)} {D ρ : ℝ}
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D) (hDρ : D < ρ) {z : Vec d}
    (hz : z ∈ U) : ball z ρ ∩ U = U :=
  inter_eq_right.mpr fun y hy => lt_of_le_of_lt (hdiam y hy z hz) hDρ

/-- The doubling condition (7.30) iterated: `|B_{2^k r}(x) ∩ U| ≤ C_U^k |B_r(x) ∩ U|`. -/
theorem IsRelativelyDoubling.volume_ball_pow_mul_inter_le {U : Set (Vec d)} {CU : ℝ}
    (h : IsRelativelyDoubling U CU) (hCU : 0 ≤ CU) {x : Vec d} (hx : x ∈ U) {r : ℝ}
    (hr : 0 < r) (k : ℕ) :
    volume (ball x (2 ^ k * r) ∩ U) ≤ ENNReal.ofReal (CU ^ k) * volume (ball x r ∩ U) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (2 : ℝ) ^ (k + 1) * r = 2 * (2 ^ k * r) := by ring
    rw [e]
    calc volume (ball x (2 * (2 ^ k * r)) ∩ U)
        ≤ ENNReal.ofReal CU * volume (ball x (2 ^ k * r) ∩ U) := h x hx _ (by positivity)
      _ ≤ ENNReal.ofReal CU * (ENNReal.ofReal (CU ^ k) * volume (ball x r ∩ U)) := by gcongr
      _ = ENNReal.ofReal (CU ^ (k + 1)) * volume (ball x r ∩ U) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCU, pow_succ, mul_comm CU]

/-- `‖h‖_{L̲²(B)} ≤ c ‖h‖_{L̲²(B')}` for `B ⊆ B'` with `|B'| ≤ c² |B|`. -/
theorem eLpMeanNormOn_two_le_of_volume_le {B B' : Set (Vec d)} (hsub : B ⊆ B')
    (hB0 : volume B ≠ 0) (hB't : volume B' ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    (hvol : volume B' ≤ ENNReal.ofReal (c ^ 2) * volume B) {h : Vec d → ℝ} (hh : Measurable h) :
    PDE.eLpMeanNormOn B 2 h ≤ ENNReal.ofReal c * PDE.eLpMeanNormOn B' 2 h := by
  have hBt : volume B ≠ ⊤ := ne_top_of_le_ne_top hB't (measure_mono hsub)
  have hB'0 : volume B' ≠ 0 := fun h0 => hB0 (measure_mono_null hsub h0)
  have e1 := eLpMeanNormOn_rpow_eq (U := B) two_pos hh.aestronglyMeasurable.restrict
  have e2 := eLpMeanNormOn_rpow_eq (U := B') two_pos hh.aestronglyMeasurable.restrict
  rw [ENNReal.ofReal_ofNat] at e1 e2
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg hc zero_le_two, Real.rpow_two, e1, e2]
  have hratio : (volume B)⁻¹ * volume B' ≤ ENNReal.ofReal (c ^ 2) := by
    calc (volume B)⁻¹ * volume B' ≤ (volume B)⁻¹ * (ENNReal.ofReal (c ^ 2) * volume B) := by
          gcongr
      _ = ENNReal.ofReal (c ^ 2) := by
          rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
  calc (volume B)⁻¹ * ∫⁻ x in B, ‖h x‖ₑ ^ (2 : ℝ)
      ≤ (volume B)⁻¹ * ∫⁻ x in B', ‖h x‖ₑ ^ (2 : ℝ) := by gcongr
    _ = (volume B)⁻¹ * volume B' * ((volume B')⁻¹ * ∫⁻ x in B', ‖h x‖ₑ ^ (2 : ℝ)) := by
        rw [mul_assoc, ← mul_assoc (volume B'), ENNReal.mul_inv_cancel hB'0 hB't, one_mul]
    _ ≤ _ := by gcongr

/-- **The stopping radius on `U`.** If `λ > C_U² (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)})`, `z ∈ U` and
`λ < E(z, 2D/2^k)` for some `k`, where `E(z, ρ) = ‖f‖_{L̲²(B_ρ(z) ∩ U)} + ‖G‖_{L̲²(B_ρ(z) ∩ U)}`,
then some `r > 0` with `16r ≤ 2D` has `λ < E(z, r)` and `E(z, 16r) ≤ λ`. -/
theorem exists_cz_stopping_radius_domain {U : Set (Vec d)} (hU : IsOpen U) {D CU : ℝ}
    (hD : 0 < D) (hdiam : ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D) (hCU : 1 ≤ CU)
    (hdoub : IsRelativelyDoubling U CU) {f G : Vec d → ℝ} (hfm : Measurable f)
    (hGm : Measurable G) {l : ℝ}
    (hl₀ : ENNReal.ofReal (CU ^ 2) * (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G) <
      ENNReal.ofReal l)
    {z : Vec d} (hz : z ∈ U)
    (hk : ∃ k : ℕ, ENNReal.ofReal l <
      PDE.eLpMeanNormOn (ball z (2 * D / 2 ^ k) ∩ U) 2 f +
        PDE.eLpMeanNormOn (ball z (2 * D / 2 ^ k) ∩ U) 2 G) :
    ∃ r : ℝ, 0 < r ∧ 16 * r ≤ 2 * D ∧
      ENNReal.ofReal l <
        PDE.eLpMeanNormOn (ball z r ∩ U) 2 f + PDE.eLpMeanNormOn (ball z r ∩ U) 2 G ∧
      PDE.eLpMeanNormOn (ball z (16 * r) ∩ U) 2 f +
          PDE.eLpMeanNormOn (ball z (16 * r) ∩ U) 2 G ≤ ENNReal.ofReal l := by
  classical
  have hρ₁0 : 0 < 2 * D := by positivity
  have hCU0 : 0 ≤ CU := by linarith
  set k₀ := Nat.find hk with hk₀
  have hspec := Nat.find_spec hk
  have h4 : 4 ≤ k₀ := by
    by_contra hlt
    have hle : k₀ ≤ 3 := by omega
    set ρ := 2 * D / 2 ^ k₀ with hρdef
    have hρ : 0 < ρ := by positivity
    have hUeq : ball z (2 ^ k₀ * ρ) ∩ U = U := by
      have e : (2 : ℝ) ^ k₀ * ρ = 2 * D := by rw [hρdef]; field_simp
      rw [e]
      exact ball_inter_eq_of_diam_le hdiam (by linarith) hz
    have hUt : volume U ≠ ⊤ := by
      rw [← hUeq]
      exact volume_ball_inter_ne_top U z _
    have hvol : volume U ≤ ENNReal.ofReal ((CU ^ 2) ^ 2) * volume (ball z ρ ∩ U) := by
      have h1 := hdoub.volume_ball_pow_mul_inter_le hCU0 hz hρ k₀
      rw [hUeq] at h1
      refine h1.trans ?_
      gcongr
      rw [← pow_mul]
      exact pow_le_pow_right₀ hCU (by omega)
    have hsub : ball z ρ ∩ U ⊆ U := inter_subset_right
    have hB0 := volume_ball_inter_ne_zero hU hz hρ
    have hE : PDE.eLpMeanNormOn (ball z ρ ∩ U) 2 f + PDE.eLpMeanNormOn (ball z ρ ∩ U) 2 G ≤
        ENNReal.ofReal (CU ^ 2) * (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G) := by
      rw [mul_add]
      gcongr
      · exact eLpMeanNormOn_two_le_of_volume_le hsub hB0 hUt (by positivity) hvol hfm
      · exact eLpMeanNormOn_two_le_of_volume_le hsub hB0 hUt (by positivity) hvol hGm
    exact absurd (hspec.trans_le (hE.trans hl₀.le)) (lt_irrefl _)
  set r := 2 * D / 2 ^ k₀ with hrdef
  have hr : 0 < r := by positivity
  have h16 : 2 * D / 2 ^ (k₀ - 4) = 16 * r := by
    have e : (2 : ℝ) ^ k₀ = 2 ^ (k₀ - 4) * 16 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, Nat.sub_add_cancel h4]
    rw [hrdef, e]
    field_simp
  refine ⟨r, hr, ?_, hspec, ?_⟩
  · rw [← h16]
    exact div_le_self hρ₁0.le (one_le_pow₀ (by norm_num))
  · have hmin := Nat.find_min hk (show k₀ - 4 < k₀ by omega)
    push Not at hmin
    rwa [h16] at hmin

/-- **The good-λ inequality (7.35)** on a domain `U` satisfying (7.30), with `G = ε⁻¹ g` and
`η = εA + δ`: for `λ > C_U² (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)})` and `M ≥ 1`,
`∫_{U ∩ {|f| > Mλ}} f² ≤ 16 C_U³ (2 (M/2)^{2-q} A^q + 6 η²)
  (∫_{U ∩ {|f| > λ/4}} f² + ∫_{U ∩ {|G| > λ/4}} G²)`. -/
theorem cz_goodLambda_domain {U : Set (Vec d)} (hU : IsOpen U) {D CU q A η M l : ℝ}
    (hD : 0 < D) (hdiam : ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D) (hCU : 1 ≤ CU)
    (hdoub : IsRelativelyDoubling U CU) (hq : 2 < q) (hA : 0 ≤ A) (hη : 0 ≤ η) (hM : 1 ≤ M)
    (hl : 0 < l) {f G : Vec d → ℝ} (hfm : Measurable f) (hGm : Measurable G)
    (hfint : IntegrableOn f U)
    (happrox : ∀ z ∈ U, ∀ ρ : ℝ, 0 < ρ → ρ ≤ D →
      ∃ h : Vec d → ℝ, Measurable h ∧
        PDE.eLpMeanNormOn (ball z ρ ∩ U) (ENNReal.ofReal q) h ≤ ENNReal.ofReal A *
          (PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G +
            PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 f) ∧
        PDE.eLpMeanNormOn (ball z ρ ∩ U) 2 (f - h) ≤ ENNReal.ofReal η *
          (PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G +
            PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 f))
    (hl₀ : ENNReal.ofReal (CU ^ 2) * (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G) <
      ENNReal.ofReal l) :
    ∫⁻ x in U ∩ {x | M * l < |f x|}, ‖f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (16 * CU ^ 3 * (2 * (M / 2) ^ (2 - q) * A ^ q + 6 * η ^ 2)) *
        ((∫⁻ x in U ∩ {x | l / 4 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
          ∫⁻ x in U ∩ {x | l / 4 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ)) := by
  classical
  have hρ₁0 : 0 < 2 * D := by positivity
  have hCU0 : 0 ≤ CU := by linarith
  set c₀ : ℝ := 2 * (M / 2) ^ (2 - q) * A ^ q + 6 * η ^ 2 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set Z : Set (Vec d) := {z | z ∈ U ∧ M * l < |f z| ∧ ∃ k : ℕ, ENNReal.ofReal l <
      PDE.eLpMeanNormOn (ball z (2 * D / 2 ^ k) ∩ U) 2 f +
        PDE.eLpMeanNormOn (ball z (2 * D / 2 ^ k) ∩ U) 2 G} with hZ
  set S := {x | M * l < |f x|} with hS
  -- almost every point of the level set is in `Z`
  have hnull : volume ((U ∩ S) \ Z) = 0 := by
    set F := U.indicator f with hF
    have hFli : LocallyIntegrable F volume :=
      (hfint.integrable_indicator hU.measurableSet).locallyIntegrable
    have hae := ae_eventually_lt_ballAverage_abs hFli
    refine measure_mono_null ?_ (ae_iff.mp hae)
    rintro x ⟨⟨hxU, hxl⟩, hxZ⟩ hP
    apply hxZ
    have hFx : F x = f x := Set.indicator_of_mem hxU f
    have hxl' : l < |f x| := lt_of_le_of_lt (le_mul_of_one_le_left hl.le hM) hxl
    have hev := hP l (by rw [hFx]; exact hxl')
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hxU
    have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ε :=
      nhdsWithin_le_nhds (Iio_mem_nhds hε)
    have htend : Tendsto (fun k : ℕ => 2 * D / 2 ^ k) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k =>
        Set.mem_Ioi.mpr (by positivity)⟩
      have h1 : Tendsto (fun k : ℕ => 2 * D * (1 / 2 : ℝ) ^ k) atTop (𝓝 (2 * D * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
      rw [mul_zero] at h1
      refine h1.congr fun k => ?_
      rw [one_div, inv_pow]
      field_simp
    obtain ⟨k, hk, hkε⟩ := (htend.eventually (hev.and hsmall)).exists
    refine ⟨hxU, hxl, k, ?_⟩
    have hρk : 0 < 2 * D / 2 ^ k := by positivity
    have hsub : ball x (2 * D / 2 ^ k) ⊆ U := fun y hy => hεU (by
      have hy' : euclideanNorm (y - x) < 2 * D / 2 ^ k := hy
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_euclideanNorm _) (hy'.trans hkε))
    have havg : ⨍ y in ball x (2 * D / 2 ^ k), |F y| ∂volume =
        ⨍ y in ball x (2 * D / 2 ^ k), |f y| ∂volume := by
      rw [setAverage_eq, setAverage_eq]
      congr 1
      refine setIntegral_congr_fun (measurableSet_ball x _) fun y hy => ?_
      simp only [hF, Set.indicator_of_mem (hsub hy)]
    rw [havg] at hk
    have h1 : ENNReal.ofReal l <
        ENNReal.ofReal (⨍ y in ball x (2 * D / 2 ^ k), |f y| ∂volume) :=
      (ENNReal.ofReal_lt_ofReal_iff (hl.trans hk)).mpr hk
    have h2 := ofReal_setAverage_abs_le_eLpMeanNormOn_two (volume_ball_ne_zero' x hρk)
      (volume_ball_ne_top' x _) (hfint.mono_set hsub)
    rw [inter_eq_left.mpr hsub]
    exact (h1.trans_le h2).trans_le le_self_add
  -- the stopping radii and the estimate on each ball
  have hstop : ∀ z : Z, ∃ r : ℝ, 0 < r ∧ 16 * r ≤ 2 * D ∧
      ∫⁻ x in ball z.1 (8 * r) ∩ U ∩ S, ‖f x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (16 * CU ^ 3 * c₀) *
          ((∫⁻ x in ball z.1 r ∩ U ∩ {x | l / 4 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
            ∫⁻ x in ball z.1 r ∩ U ∩ {x | l / 4 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ)) := by
    intro z
    obtain ⟨r, hr, hr16, hlow, hup⟩ := exists_cz_stopping_radius_domain hU hD hdiam hCU hdoub
      hfm hGm hl₀ z.2.1 z.2.2.2
    refine ⟨r, hr, hr16, ?_⟩
    have h8 : 0 < 8 * r := by positivity
    obtain ⟨h, hhm, hhq, hfh⟩ := happrox z.1 z.2.1 (8 * r) h8 (by linarith)
    have e16 : 2 * (8 * r) = 16 * r := by ring
    rw [e16] at hhq hfh
    have hup' : PDE.eLpMeanNormOn (ball z.1 (16 * r) ∩ U) 2 G +
        PDE.eLpMeanNormOn (ball z.1 (16 * r) ∩ U) 2 f ≤ ENNReal.ofReal l := by
      rw [add_comm]
      exact hup
    have hhq' : PDE.eLpMeanNormOn (ball z.1 (8 * r) ∩ U) (ENNReal.ofReal q) h ≤
        ENNReal.ofReal (A * l) := by
      rw [ENNReal.ofReal_mul hA]
      exact hhq.trans (by gcongr)
    have hfh' : PDE.eLpMeanNormOn (ball z.1 (8 * r) ∩ U) 2 (f - h) ≤
        ENNReal.ofReal (η * l) := by
      rw [ENNReal.ofReal_mul hη]
      exact hfh.trans (by gcongr)
    have hball := setLIntegral_levelSet_le_of_approx
      ((measurableSet_ball _ _).inter hU.measurableSet)
      (volume_ball_inter_ne_zero hU z.2.1 h8) (volume_ball_inter_ne_top U z.1 _) hfm hhm (M := M)
      hq hA hη (by linarith) hl hhq' hfh'
    have hvol := volume_mul_sq_le_levelSets (volume_ball_inter_ne_top U z.1 r) hfm hGm hl hlow
    have hdb : volume (ball z.1 (8 * r) ∩ U) ≤
        ENNReal.ofReal (CU ^ 3) * volume (ball z.1 r ∩ U) := by
      have h3 := hdoub.volume_ball_pow_mul_inter_le hCU0 z.2.1 hr 3
      rwa [show (2 : ℝ) ^ 3 * r = 8 * r by norm_num] at h3
    calc ∫⁻ x in ball z.1 (8 * r) ∩ U ∩ S, ‖f x‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (c₀ * l ^ 2) * volume (ball z.1 (8 * r) ∩ U) := hball
      _ ≤ ENNReal.ofReal (c₀ * l ^ 2) *
            (ENNReal.ofReal (CU ^ 3) * volume (ball z.1 r ∩ U)) := by gcongr
      _ = ENNReal.ofReal (c₀ * CU ^ 3) *
            (ENNReal.ofReal (l ^ 2) * volume (ball z.1 r ∩ U)) := by
          rw [ENNReal.ofReal_mul hc₀0, ENNReal.ofReal_mul hc₀0]
          ring
      _ ≤ ENNReal.ofReal (c₀ * CU ^ 3) * (ENNReal.ofReal 16 *
            ((∫⁻ x in ball z.1 r ∩ U ∩ {x | l / 4 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
              ∫⁻ x in ball z.1 r ∩ U ∩ {x | l / 4 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ))) := by
          gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  choose r hr using hstop
  obtain ⟨J, hJc, hJd, hJcov⟩ := lemma_C_5 (fun z : Z => z.1) r (2 * D) fun z =>
    le_trans (by linarith [(hr z).1]) (hr z).2.1
  have : Countable J := hJc.to_subtype
  have hZcov : Z ⊆ ⋃ β : J, ball β.1.1 (8 * r β.1) ∩ U ∩ S := by
    intro z hz
    have h1 : z ∈ ⋃ α : Z, ball α.1 (r α) :=
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self z (hr ⟨z, hz⟩).1⟩
    have h2 := hJcov h1
    rw [Set.biUnion_eq_iUnion] at h2
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.mp h2
    refine Set.mem_iUnion.mpr ⟨β, ⟨?_, hz.1⟩, hz.2.1⟩
    have hβ' : euclideanNorm (z - β.1.1) < 5 * r β.1 := hβ
    change euclideanNorm (z - β.1.1) < 8 * r β.1
    linarith [(hr β.1).1]
  set Sf := {x | l / 4 < |f x|} with hSf
  set SG := {x | l / 4 < |G x|} with hSG
  have hSfm : MeasurableSet Sf := measurableSet_lt measurable_const hfm.abs
  have hSGm : MeasurableSet SG := measurableSet_lt measurable_const hGm.abs
  have hdisj : ∀ T : Set (Vec d), Pairwise (Function.onFun Disjoint
      fun β : J => ball β.1.1 (r β.1) ∩ U ∩ T) := by
    intro T β γ hβγ
    have h := hJd β.2 γ.2 (fun h => hβγ (Subtype.ext h))
    exact h.mono (inter_subset_left.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_left)
  have hsum : ∀ (T : Set (Vec d)), MeasurableSet T → ∀ k : Vec d → ℝ,
      ∑' β : J, ∫⁻ x in ball β.1.1 (r β.1) ∩ U ∩ T, ‖k x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ x in U ∩ T, ‖k x‖ₑ ^ (2 : ℝ) := by
    intro T hT k
    rw [← lintegral_iUnion
      (fun β => ((measurableSet_ball _ _).inter hU.measurableSet).inter hT) (hdisj T)]
    refine lintegral_mono_set fun x hx => ?_
    obtain ⟨β, ⟨_, hxU⟩, hxT⟩ := Set.mem_iUnion.mp hx
    exact ⟨hxU, hxT⟩
  calc ∫⁻ x in U ∩ S, ‖f x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in Z ∪ ((U ∩ S) \ Z), ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set fun x hx => by
          by_cases hxZ : x ∈ Z
          · exact Or.inl hxZ
          · exact Or.inr ⟨hx, hxZ⟩
    _ ≤ (∫⁻ x in Z, ‖f x‖ₑ ^ (2 : ℝ)) + ∫⁻ x in (U ∩ S) \ Z, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_union_le _ _ _
    _ = ∫⁻ x in Z, ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [setLIntegral_measure_zero _ _ hnull, add_zero]
    _ ≤ ∫⁻ x in ⋃ β : J, ball β.1.1 (8 * r β.1) ∩ U ∩ S, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set hZcov
    _ ≤ ∑' β : J, ∫⁻ x in ball β.1.1 (8 * r β.1) ∩ U ∩ S, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' β : J, ENNReal.ofReal (16 * CU ^ 3 * c₀) *
          ((∫⁻ x in ball β.1.1 (r β.1) ∩ U ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ)) +
            ∫⁻ x in ball β.1.1 (r β.1) ∩ U ∩ SG, ‖G x‖ₑ ^ (2 : ℝ)) :=
        ENNReal.tsum_le_tsum fun β => (hr β.1).2.2
    _ = ENNReal.ofReal (16 * CU ^ 3 * c₀) *
          ((∑' β : J, ∫⁻ x in ball β.1.1 (r β.1) ∩ U ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ)) +
            ∑' β : J, ∫⁻ x in ball β.1.1 (r β.1) ∩ U ∩ SG, ‖G x‖ₑ ^ (2 : ℝ)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ _ := by
        gcongr
        · exact hsum Sf hSfm f
        · exact hsum SG hSGm G

end QSH
