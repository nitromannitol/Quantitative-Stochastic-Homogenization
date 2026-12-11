import QuantitativeStochasticHomogenization.AppE.LemmaE8Region

/-!
# Appendix E: the interior Hölder gain for the approximants of Lemma E.8 and for their limit

Steps 1-2 of the proof of the interior Hölder gain of the parabolic Green function
(`greenHolderGain_statement`, AppE/GreenHolderGainStatement.lean). The book's tool is the
interior estimate inside the proof of Lemma E.8 (AKM.txt 30671-30672, "by Lemma E.4 and
Proposition E.3 the norm of u_δ in the spaces indicated in (E.28) is uniformly bounded", applied
on interior cylinders where `ψ = 0`). The gain inequality itself is not printed.

* `spaceTimeMeanLpNorm_le_of_ae_bound`: the mean `L²` norm on a set of finite positive measure is
  at most an a.e. bound of the function.
* `uDelta_osc_le` (Step 1): for the approximant `u_δ` (pole `0`) and a cylinder
  `Q_{√s/2}(s, y) ⊆ B_{1/δ} × (3s/4, s)`, Proposition E.3 on balls with the datum cut off in time
  (`uDelta_E3_bound`, `ψ = 0` on `Q_{√s/2}(s, y)`) bounds the Hölder seminorm of `u_δ` on
  `Q_{√s/4}(s, y)` by `C r^{-β}` times its mean `L²` norm on `Q_{√s/2}(s, y)`, hence by
  `C r^{-β}` times a bound `M` of `|u_δ|` there.
* `limit_osc_le` (Step 2): the same inequality for the locally uniform limit `u` of `u_{δ_k}`.
* `limit_gain`: for `ρ ∈ (0, √s/2]`, `osc_{Q_ρ(s, y)} u ⩽ K₀ M (ρ/√s)^β`
  (`ρ ⩽ √s/4` from `limit_osc_le`, `ρ > √s/4` from `2M`).
* `gauss_shift`: the shift of the centre of the Gaussian factor from a point of `B_{√s/2}(y)` to
  `y`, at the cost of lowering the exponent from `α'` to `α < α'`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- The mean `L²` norm on a set of finite positive measure is at most an a.e. bound of the
function. -/
theorem spaceTimeMeanLpNorm_le_of_ae_bound {V : Set (Vec d × ℝ)} {f : Vec d × ℝ → ℝ} {M : ℝ}
    (hV0 : volume V ≠ 0) (hVt : volume V ≠ ⊤) (hm : AEStronglyMeasurable f (volume.restrict V))
    (hf : ∀ᵐ z ∂(volume.restrict V), |f z| ≤ M) :
    spaceTimeMeanLpNorm V 2 f ≤ ENNReal.ofReal M := by
  unfold spaceTimeMeanLpNorm
  have hf' : ∀ᵐ z ∂((volume V)⁻¹ • volume.restrict V), ‖f z‖ ≤ M :=
    Measure.ae_smul_measure (by simpa only [Real.norm_eq_abs] using hf) _
  refine (eLpNorm_le_of_ae_bound (hm.smul_measure _) hf').trans (le_of_eq ?_)
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hV0 hVt, ENNReal.one_rpow, one_mul]

/-- `Q_ρ(s, y) ⊆ Q_{ρ'}(s, y)` for `ρ ⩽ ρ'`. -/
theorem backwardCylinder_mono {y : Vec d} {s ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') :
    backwardCylinder y s ρ ⊆ backwardCylinder y s ρ' := by
  rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
  refine ⟨lt_of_lt_of_le hx h, lt_of_le_of_lt ?_ ht1, ht2⟩
  have := pow_le_pow_left₀ hρ h 2
  linarith

/-- The cylinder `Q_{√s/2}(s, y)` lies in `{t > 3s/4}` (`(√s/2)² = s/4`). -/
theorem sqrt_half_sq {s : ℝ} (hs : 0 ≤ s) : (Real.sqrt s / 2) ^ 2 = s / 4 := by
  rw [div_pow, Real.sq_sqrt hs]; norm_num

/-- **Step 1: the oscillation of `u_δ` on an interior cylinder** (AKM.txt 30671-30672: "by
Lemma E.4 and Proposition E.3 the norm of u_δ in the spaces indicated in (E.28) is uniformly
bounded", on a cylinder where the datum `ψ` vanishes). For `r = √s/4`, if
`Q_{2r}(s, y) ⊆ B_{1/δ} × (3s/4, s)` and `M` bounds `|u_δ|` (its continuous representative) on
`Q_{2r}(s, y)`, then on `Q_r(s, y)`
`|u_δ(z) − u_δ(w)| ⩽ C M r^{-β} d_par(z, w)^β`, with `β = min γ₃ 1` and `C = max C_{E.3} 0`. -/
theorem uDelta_osc_le {Λ γ₃ CE α C : ℝ} (hE3 : propositionE3_balls_statement d Λ)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) (hγ₃ : 0 < γ₃) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (a : CoefficientField d Λ) (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0))
    (hU : IsUDelta Λ α C hδ a u) {s : ℝ} (hs : 0 < s) {y : Vec d}
    (hy : euclideanNorm y + Real.sqrt s / 2 < 1 / δ) {M : ℝ}
    (hM : ∀ p ∈ backwardCylinder y s (Real.sqrt s / 2), |HolderRep.holderRep u.toFun p| ≤ M)
    {z w : Vec d × ℝ} (hz : z ∈ backwardCylinder y s (Real.sqrt s / 4))
    (hw : w ∈ backwardCylinder y s (Real.sqrt s / 4)) :
    |HolderRep.holderRep u.toFun z - HolderRep.holderRep u.toFun w| ≤
      max CE 0 * M / (Real.sqrt s / 4) ^ min γ₃ 1 * parabolicDist z w ^ min γ₃ 1 := by
  obtain ⟨hu, hH01, hinit, -⟩ := hU
  set β := min γ₃ 1 with hβdef
  have hβ : 0 < β := lt_min hγ₃ one_pos
  set r : ℝ := Real.sqrt s / 4 with hrdef
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hr : 0 < r := by have := Real.sqrt_pos.2 hs; positivity
  have h2r : 2 * r = Real.sqrt s / 2 := by rw [hrdef]; ring
  have hr2 : 4 * r ^ 2 = s / 4 := by rw [hrdef]; nlinarith
  have hy0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
  have hball : ball y (2 * r) ⊆ ball (0 : Vec d) (1 / δ) := fun p hp => by
    have hp' : euclideanNorm (p - y) < 2 * r := hp
    show euclideanNorm (p - 0) < 1 / δ
    rw [sub_zero]
    have h := euclideanNorm_add_le (p - y) y
    rw [sub_add_cancel] at h
    linarith
  have hyc : y ∈ ball y (2 * r) := by
    show euclideanNorm (y - y) < 2 * r
    rw [sub_self, euclideanNorm_eq_norm_toLp]
    simpa using (by positivity : (0 : ℝ) < 2 * r)
  have hyδ : y ∈ ball (0 : Vec d) (1 / δ) := hball hyc
  have hrR : r ≤ 1 / δ := by
    have := Real.sqrt_nonneg s
    linarith
  have hst : 3 * s / 4 ≤ s - 4 * r ^ 2 := by rw [hr2]; linarith
  have hb := uDelta_E3_bound hC δ hδ hδ1 a u hu hH01 hinit (3 * s / 4) (by positivity) y hyδ s r
    hr hrR hst
  set D := ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 (s + 4 * r ^ 2) with hD
  have hQD : ∀ ρ, 0 < ρ → ρ ≤ 2 * r → backwardCylinder y s ρ ∩ D = backwardCylinder y s ρ := by
    intro ρ hρ hρ2
    refine inter_eq_left.2 fun p hp => ⟨hball (lt_of_lt_of_le hp.1 hρ2), ?_, ?_⟩
    · have := pow_le_pow_left₀ hρ.le hρ2 2
      have := hp.2.1
      nlinarith
    · have := hp.2.2
      nlinarith
  rw [hQD r hr (by linarith), hQD (2 * r) (by positivity) le_rfl] at hb
  -- the mean `L²` norm on `Q_{2r}` is at most `M`
  set Q2 := backwardCylinder y s (2 * r) with hQ2
  have hQ2sub : Q2 ⊆ ball (0 : Vec d) (1 / δ) ×ˢ Ioi 0 := fun p hp =>
    ⟨hball hp.1, show (0 : ℝ) < p.2 by have := hp.2.1; nlinarith⟩
  have hQ2m : MeasurableSet Q2 := (isOpen_ball' y _).measurableSet.prod measurableSet_Ioo
  have hvol : volume Q2 = volume (ball y (2 * r)) * ENNReal.ofReal (s - (s - (2 * r) ^ 2)) := by
    rw [hQ2, backwardCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have hQ20 : volume Q2 ≠ 0 := by
    rw [hvol, volume_ball_center y (by positivity)]
    refine mul_ne_zero (volume_ball_ne_zero' (by positivity)) ?_
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    nlinarith
  have hQ2t : volume Q2 ≠ ⊤ := by
    rw [hvol, volume_ball_center y (by positivity)]
    exact ENNReal.mul_ne_top (volume_ball_zero_lt_top _).ne ENNReal.ofReal_ne_top
  have hrep := (uDelta_continuous hδ hE3 hδ1 a hu hH01 hinit).2
  have hae : ∀ᵐ p ∂(volume.restrict Q2), |u.toFun p| ≤ M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ2sub hrep,
      ae_restrict_mem hQ2m] with p hp hpQ
    rw [← hp]
    exact hM p (by rw [← h2r]; exact hpQ)
  have hmean := spaceTimeMeanLpNorm_le_of_ae_bound hQ20 hQ2t
    (u.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono
      (hQ2sub.trans (prod_mono subset_rfl Ioi_subset_Ici_self)) le_rfl)) hae
  -- the Hölder seminorm on `Q_r`
  have hzQ : z ∈ Q2 := backwardCylinder_mono hr.le (by linarith) hz
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (by rw [← h2r]; exact hzQ))
  set CE' := max CE 0
  have hCE' : 0 ≤ CE' := le_max_right _ _
  have h1 : ENNReal.ofReal (r ^ β) * essParabolicHolderSeminorm β (backwardCylinder y s r)
      u.toFun ≤ ENNReal.ofReal (CE' * M) := by
    refine le_add_self.trans (hb.trans ?_)
    rw [ENNReal.ofReal_mul hCE']
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hmean
  have hrβ : 0 < r ^ β := Real.rpow_pos_of_pos hr β
  have hfin : essParabolicHolderSeminorm β (backwardCylinder y s r) u.toFun ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hrβ).ne'] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
  have h2 : r ^ β * (essParabolicHolderSeminorm β (backwardCylinder y s r) u.toFun).toReal ≤
      CE' * M := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrβ.le,
      ENNReal.toReal_ofReal (mul_nonneg hCE' hM0)] at this
  have hWsub : backwardCylinder y s r ⊆ ball (0 : Vec d) (1 / δ) ×ˢ Ici 0 := fun p hp =>
    ⟨(hQ2sub (backwardCylinder_mono hr.le (by linarith) hp)).1,
      mem_Ici.2 (hQ2sub (backwardCylinder_mono hr.le (by linarith) hp)).2.le⟩
  have hWt : volume (backwardCylinder y s r) ≠ ⊤ :=
    ne_top_of_le_ne_top hQ2t (measure_mono (backwardCylinder_mono hr.le (by linarith)))
  have : IsFiniteMeasure (volume.restrict (backwardCylinder y s r)) :=
    isFiniteMeasure_restrict.2 hWt
  have hWi : IntegrableOn u.toFun (backwardCylinder y s r) :=
    (u.memL2.mono_measure (Measure.restrict_mono hWsub le_rfl)).integrable one_le_two
  have hWo : IsOpen (backwardCylinder y s r) := (isOpen_ball' y r).prod isOpen_Ioo
  refine (HolderRep.abs_holderRep_sub_le hWo hβ hWi hfin hz hw).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (HolderRep.parabolicDist_nonneg z w) _)
  rw [le_div_iff₀ hrβ, mul_comm]
  exact h2

/-- **Step 2: the oscillation of the limit** (AKM.txt 30672-30676, the locally uniform limit
of `u_{δ_k}`): the inequality of `uDelta_osc_le` passes to the limit `u`, for a bound `M` of `|u|`
on `Q_{√s/2}(s, y)`. -/
theorem limit_osc_le {Λ γ₃ CE α C : ℝ} (hE3 : propositionE3_balls_statement d Λ)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) (hγ₃ : 0 < γ₃) (a : CoefficientField d Λ)
    (δs : ℕ → ℝ) (hδs : ∀ k, 0 < δs k)
    (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0)) (u : Vec d × ℝ → ℝ)
    (hl : Tendsto δs atTop (𝓝 0)) (hδ2 : ∀ k, δs k ≤ 1 / 2)
    (hU : ∀ k, IsUDelta Λ α C (hδs k) a (us k))
    (hconv : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
      TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K)
    {s : ℝ} (hs : 0 < s) (y : Vec d) {M : ℝ}
    (hM : ∀ p ∈ backwardCylinder y s (Real.sqrt s / 2), |u p| ≤ M)
    {z w : Vec d × ℝ} (hz : z ∈ backwardCylinder y s (Real.sqrt s / 4))
    (hw : w ∈ backwardCylinder y s (Real.sqrt s / 4)) :
    |u z - u w| ≤
      max CE 0 * M / (Real.sqrt s / 4) ^ min γ₃ 1 * parabolicDist z w ^ min γ₃ 1 := by
  set β := min γ₃ 1
  set r : ℝ := Real.sqrt s / 4 with hrdef
  have hr : 0 < r := by have := Real.sqrt_pos.2 hs; positivity
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hrβ : 0 < r ^ β := Real.rpow_pos_of_pos hr β
  set L : ℝ := max CE 0 / r ^ β * parabolicDist z w ^ β with hLdef
  have hL : 0 ≤ L := mul_nonneg (div_nonneg (le_max_right _ _) hrβ.le)
    (Real.rpow_nonneg (HolderRep.parabolicDist_nonneg z w) _)
  -- the compact set `K ⊇ Q_{√s/2}(s, y)`
  set K : Set (Vec d × ℝ) := Metric.closedBall y (Real.sqrt s / 2) ×ˢ Icc (3 * s / 4) s
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKsub : K ⊆ univ ×ˢ Ioi (0 : ℝ) := fun p hp =>
    ⟨mem_univ _, show (0 : ℝ) < p.2 by have := hp.2.1; linarith⟩
  have hQK : backwardCylinder y s (Real.sqrt s / 2) ⊆ K := by
    rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
    refine ⟨?_, ?_, ht2.le⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_euclideanNorm _).trans (le_of_lt hx)
    · rw [sqrt_half_sq hs.le] at ht1
      show 3 * s / 4 ≤ t
      linarith
  have hQ4 : backwardCylinder y s r ⊆ backwardCylinder y s (Real.sqrt s / 2) :=
    backwardCylinder_mono hr.le (by have := Real.sqrt_nonneg s; linarith)
  have hzK := hQK (hQ4 hz)
  have hwK := hQK (hQ4 hw)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε' : ℝ := ε / (L + 2) with hε'def
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have hunif := Metric.tendstoUniformlyOn_iff.1 (hconv K hKsub hKc) ε' hε'
  set c : ℝ := 1 / (euclideanNorm y + Real.sqrt s / 2 + 1) with hcdef
  have hy0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
  have hc : 0 < c := one_div_pos.2 (by have := Real.sqrt_nonneg s; linarith)
  have hsmall : ∀ᶠ k in atTop, δs k < c := hl.eventually (Iio_mem_nhds hc)
  obtain ⟨k, hk1, hk2⟩ := (hunif.and hsmall).exists
  have hδk1 : δs k < 1 := (hδ2 k).trans_lt (by norm_num)
  have hyk : euclideanNorm y + Real.sqrt s / 2 < 1 / δs k := by
    have h := one_div_lt_one_div_of_lt (hδs k) hk2
    rw [hcdef, one_div_one_div] at h
    linarith
  have hMk : ∀ p ∈ backwardCylinder y s (Real.sqrt s / 2),
      |HolderRep.holderRep (us k).toFun p| ≤ M + ε' := by
    intro p hp
    have h1 := hk1 p (hQK hp)
    rw [Real.dist_eq] at h1
    have h2 := hM p hp
    have h3 := abs_sub_abs_le_abs_sub (HolderRep.holderRep (us k).toFun p) (u p)
    rw [abs_sub_comm] at h3
    linarith
  have hosc := uDelta_osc_le hE3 hC hγ₃ (hδs k) hδk1 a (us k) (hU k) hs hyk hMk hz hw
  have hz1 := hk1 z hzK
  have hw1 := hk1 w hwK
  rw [Real.dist_eq] at hz1 hw1
  have htri : |u z - u w| ≤ |u z - HolderRep.holderRep (us k).toFun z| +
      |HolderRep.holderRep (us k).toFun z - HolderRep.holderRep (us k).toFun w| +
      |HolderRep.holderRep (us k).toFun w - u w| := by
    have := abs_sub_le (u z) (HolderRep.holderRep (us k).toFun z) (u w)
    have := abs_sub_le (HolderRep.holderRep (us k).toFun z) (HolderRep.holderRep (us k).toFun w)
      (u w)
    linarith
  rw [abs_sub_comm (HolderRep.holderRep (us k).toFun w)] at htri
  have hosc' : max CE 0 * (M + ε') / r ^ β * parabolicDist z w ^ β = (M + ε') * L := by
    rw [hLdef]; ring
  rw [hosc'] at hosc
  have hgoal : max CE 0 * M / r ^ β * parabolicDist z w ^ β = M * L := by rw [hLdef]; ring
  rw [hgoal]
  have hεL : ε' * (L + 2) = ε := by rw [hε'def]; field_simp
  nlinarith

/-- **The gain for the limit**: for `ρ ∈ (0, √s/2]` and `z, w ∈ Q_ρ(s, y)`,
`|u(z) − u(w)| ⩽ K₀ M (ρ/√s)^β`, `K₀ = max (12^β max C_{E.3} 0) (2 · 4^β)`, for a bound `M` of
`|u|` on `Q_{√s/2}(s, y)`. For `ρ ⩽ √s/4` by `limit_osc_le` and `d_par(z, w) ⩽ 3ρ`; for
`ρ > √s/4` by `2M ⩽ 2 · 4^β (ρ/√s)^β M`. -/
theorem limit_gain {Λ γ₃ CE α C : ℝ} (hE3 : propositionE3_balls_statement d Λ)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) (hγ₃ : 0 < γ₃) (a : CoefficientField d Λ)
    (δs : ℕ → ℝ) (hδs : ∀ k, 0 < δs k)
    (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0)) (u : Vec d × ℝ → ℝ)
    (hl : Tendsto δs atTop (𝓝 0)) (hδ2 : ∀ k, δs k ≤ 1 / 2)
    (hU : ∀ k, IsUDelta Λ α C (hδs k) a (us k))
    (hconv : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
      TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K)
    {s : ℝ} (hs : 0 < s) (y : Vec d) {M : ℝ}
    (hM : ∀ p ∈ backwardCylinder y s (Real.sqrt s / 2), |u p| ≤ M)
    {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (Real.sqrt s / 2))
    {z w : Vec d × ℝ} (hz : z ∈ backwardCylinder y s ρ) (hw : w ∈ backwardCylinder y s ρ) :
    |u z - u w| ≤ max (12 ^ min γ₃ 1 * max CE 0) (2 * 4 ^ min γ₃ 1) * M *
      (ρ / Real.sqrt s) ^ min γ₃ 1 := by
  set β := min γ₃ 1 with hβdef
  have hβ : 0 < β := lt_min hγ₃ one_pos
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hQ2 : backwardCylinder y s ρ ⊆ backwardCylinder y s (Real.sqrt s / 2) :=
    backwardCylinder_mono hρ.1.le hρ.2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (hQ2 hz))
  have hq : 0 ≤ (ρ / Real.sqrt s) ^ β := Real.rpow_nonneg (div_nonneg hρ.1.le hsqrt.le) _
  by_cases hρ4 : ρ ≤ Real.sqrt s / 4
  · have hQ4 := backwardCylinder_mono (y := y) (s := s) hρ.1.le hρ4
    have h := limit_osc_le hE3 hC hγ₃ a δs hδs us u hl hδ2 hU hconv hs y hM (hQ4 hz) (hQ4 hw)
    -- `d_par(z, w) < 3ρ`
    have hpd : parabolicDist z w ≤ 3 * ρ := by
      obtain ⟨hz1, hz2, hz3⟩ := hz
      obtain ⟨hw1, hw2, hw3⟩ := hw
      have hzw : euclideanNorm (z.1 - w.1) ≤ euclideanNorm (z.1 - y) + euclideanNorm (y - w.1) := by
        have := euclideanNorm_add_le (z.1 - y) (y - w.1)
        rwa [sub_add_sub_cancel] at this
      have hw1' : euclideanNorm (y - w.1) < ρ := by
        rw [HolderRep.euclideanNorm_sub_comm]; exact hw1
      have hz1' : euclideanNorm (z.1 - y) < ρ := hz1
      have ht : Real.sqrt |z.2 - w.2| ≤ ρ := by
        rw [Real.sqrt_le_left hρ.1.le]
        rw [abs_le]
        constructor <;> nlinarith
      unfold parabolicDist
      linarith
    have hr4 : 0 < Real.sqrt s / 4 := by positivity
    have hpow : parabolicDist z w ^ β / (Real.sqrt s / 4) ^ β ≤ 12 ^ β * (ρ / Real.sqrt s) ^ β := by
      rw [← Real.div_rpow (HolderRep.parabolicDist_nonneg z w) hr4.le,
        ← Real.mul_rpow (by norm_num) (div_nonneg hρ.1.le hsqrt.le)]
      refine Real.rpow_le_rpow (div_nonneg (HolderRep.parabolicDist_nonneg z w) hr4.le) ?_ hβ.le
      rw [div_le_iff₀ hr4]
      calc parabolicDist z w ≤ 3 * ρ := hpd
        _ = 12 * (ρ / Real.sqrt s) * (Real.sqrt s / 4) := by field_simp; ring
    calc |u z - u w| ≤ max CE 0 * M / (Real.sqrt s / 4) ^ β * parabolicDist z w ^ β := h
      _ = max CE 0 * M * (parabolicDist z w ^ β / (Real.sqrt s / 4) ^ β) := by ring
      _ ≤ max CE 0 * M * (12 ^ β * (ρ / Real.sqrt s) ^ β) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (le_max_right _ _) hM0)
      _ = 12 ^ β * max CE 0 * M * (ρ / Real.sqrt s) ^ β := by ring
      _ ≤ max (12 ^ β * max CE 0) (2 * 4 ^ β) * M * (ρ / Real.sqrt s) ^ β := by
          gcongr; exact le_max_left _ _
  · replace hρ4 := not_le.1 hρ4
    have h1 : 1 ≤ 4 ^ β * (ρ / Real.sqrt s) ^ β := by
      rw [← Real.mul_rpow (by norm_num) (div_nonneg hρ.1.le hsqrt.le)]
      refine Real.one_le_rpow ?_ hβ.le
      rw [mul_div_assoc', le_div_iff₀ hsqrt]
      linarith
    have h2 : |u z - u w| ≤ 2 * M := by
      have := abs_sub (u z) (u w)
      linarith [hM z (hQ2 hz), hM w (hQ2 hw)]
    calc |u z - u w| ≤ 2 * M := h2
      _ ≤ 2 * M * (4 ^ β * (ρ / Real.sqrt s) ^ β) := le_mul_of_one_le_right (by positivity) h1
      _ = 2 * 4 ^ β * M * (ρ / Real.sqrt s) ^ β := by ring
      _ ≤ max (12 ^ β * max CE 0) (2 * 4 ^ β) * M * (ρ / Real.sqrt s) ^ β := by
          gcongr; exact le_max_right _ _

/-- **The shift of the Gaussian centre**: for `0 < α < α'` and `|w − y| < √s/2`,
`−α'|w|²/(4s) ⩽ αα'/(16(α' − α)) − α|y|²/(4s)`, from
`α|y|² ⩽ α'|w|² + αα'/(α' − α) |y − w|²` (convexity). -/
theorem gauss_shift {α α' s : ℝ} (hα : 0 < α) (hαα' : α < α') (hs : 0 < s) {y w : Vec d}
    (hyw : euclideanNorm (w - y) < Real.sqrt s / 2) :
    -α' * euclideanSq w / (4 * s) ≤
      α * α' / (16 * (α' - α)) + -α * euclideanSq y / (4 * s) := by
  set Ny := euclideanNorm y
  set Nw := euclideanNorm w
  set E := euclideanNorm (y - w)
  have hNy : 0 ≤ Ny := Real.sqrt_nonneg _
  have hNw : 0 ≤ Nw := Real.sqrt_nonneg _
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have htri : Ny ≤ Nw + E := by
    have := euclideanNorm_add_le w (y - w)
    rwa [add_sub_cancel] at this
  have hE2 : E ^ 2 ≤ s / 4 := by
    have h : E < Real.sqrt s / 2 := by
      show euclideanNorm (y - w) < _
      rw [HolderRep.euclideanNorm_sub_comm]; exact hyw
    have := pow_le_pow_left₀ hE h.le 2
    rwa [sqrt_half_sq hs.le] at this
  have hd : 0 < α' - α := by linarith
  have hsq : Ny ^ 2 ≤ (Nw + E) ^ 2 := pow_le_pow_left₀ hNy htri 2
  have hkey : (α * Ny ^ 2 - α' * Nw ^ 2) * (α' - α) ≤ α * α' * (s / 4) := by
    nlinarith [sq_nonneg ((α' - α) * Nw - α * E), mul_le_mul_of_nonneg_left hsq
      (mul_nonneg hα.le hd.le), mul_le_mul_of_nonneg_left hE2 (mul_nonneg hα.le (by linarith :
        (0 : ℝ) ≤ α'))]
  rw [← sq_euclideanNorm y, ← sq_euclideanNorm w]
  rw [← sub_nonneg]
  have hexp : α * α' / (16 * (α' - α)) + -α * Ny ^ 2 / (4 * s) - -α' * Nw ^ 2 / (4 * s) =
      (α * α' * (s / 4) - (α * Ny ^ 2 - α' * Nw ^ 2) * (α' - α)) / (4 * s * (α' - α)) := by
    field_simp
    ring
  rw [hexp]
  exact div_nonneg (by linarith) (by positivity)

end E8

end QSH
