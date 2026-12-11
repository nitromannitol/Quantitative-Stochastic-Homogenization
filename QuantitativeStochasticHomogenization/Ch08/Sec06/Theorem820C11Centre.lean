import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820LipschitzScale
import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication346
import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812
import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication348Tools
import QuantitativeStochasticHomogenization.Ch08.Sec04.CauchyDirichletFieldSource
import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma811
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineImprovement
import QuantitativeStochasticHomogenization.Ch08.Sec03.Remark88
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38RoundIII

/-!
# Theorem 8.12 `(iii)_1` at every centre above the lattice scale

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 3 (AKM 21290-21300, (8.93)): "by Theorem 8.12
(applied with `k = 1`)" at the centre `(t, x)`, above the scale `X(x)` of Remark 8.14. Theorem 8.12
is stated at the origin and at the final time `0` (`parabolicStatementI`, `parabolicStatementIII`).
The passage to every centre is the parabolic copy of Remark 3.13 (`Theorem38RoundIII.lean`), with the
nearest lattice point of the Remark 8.14 family in place of the stationary extension, as in
`Theorem820LipschitzScale.lean`:

* translations: `preimage_spaceTimeShift_backwardCylinder`, `memLp_comp_spaceTimeShift`,
  `ae_comp_spaceTimeShift`, and the spatial translate of `A_k(Q_∞)`
  (`comp_sub_mem_caloricGrowthSpace_translate`: `Φ ∈ A_k(Q_∞)` for `a(v + ·)` gives
  `Φ(· - v, ·) ∈ A_k(Q_∞)` for `a`, using `Q_r(-v) ⊆ Q_{r+|v|}`);
* the doubling estimate for `A_1(Q_∞)` from `(i)_1` (`scalarRms_caloric_growth_of_close`), with the
  growth of the caloric polynomials (`caloricPolys_scalarRms_growth`);
* the comparison of centres (`scalarRms_caloric_iii_two_cylinder`): with `2|x - v| ≤ r`, `(iii)_1`
  at `(t₀, v)` on `Q_{R/2}(t₀, v) ⊆ Q_R(t₀, x)` gives `(iii)_1` on `Q_r(t₀, x) ⊆ Q_{2r}(t₀, v)` for
  `4r ≤ R` (the volume factors of the cylinders), and for `R < 4r` the triangle inequality and the
  doubling estimate;
* `ae_caloric_iii_one_near_lattice`: stationarity of the law at the lattice point `v`, the
  space-time translation of the solution, `(iii)_1` and `(i)_1` at the origin for `a(v + ·)`;
* `caloric_iii_one_above_lattice_of_8_3`: Theorem 8.12 `(iii)_1` at every centre `(t₀, x)` above
  `latticeSupScale Y x`, for every lattice family `Y` above `X₀(a(z + ·))`, where
  `X₀ = max(X_{(i)}, X_{(iii)}, c₀)` and `X₀ ≤ O_s(C)`, from Theorem 8.3 (random form).

Filled gap (the book applies Theorem 8.12 at every centre without comment): the equation and the
law are invariant under the lattice translations and the coefficients do not depend on time, so
`(iii)_1` and `(i)_1` hold at `(t₀, v)` for every lattice point `v` and every final time `t₀`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Backward cylinders and the space-time translation -/

/-- The preimage of `Q_ρ(t, y)` under `(x, s) ↦ (x₀ + x, s + t₀)` is `Q_ρ(t - t₀, y - x₀)`. -/
theorem preimage_spaceTimeShift_backwardCylinder (x₀ : Vec d) (t₀ : ℝ) (y : Vec d) (t ρ : ℝ) :
    spaceTimeShift x₀ t₀ ⁻¹' backwardCylinder y t ρ = backwardCylinder (y - x₀) (t - t₀) ρ := by
  ext z
  simp only [mem_preimage, backwardCylinder, mem_prod, mem_Ioo, spaceTimeShift, ball,
    mem_ofPred_eq]
  have e : x₀ + z.1 - y = z.1 - (y - x₀) := by abel
  rw [e]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- `Q_ρ` and `Q_ρ(0, 0)` differ by a null set. -/
theorem restrict_parabolicCylinder_eq_backwardCylinder (ρ : ℝ) :
    (volume : Measure (Vec d × ℝ)).restrict (parabolicCylinder d ρ) =
      volume.restrict (backwardCylinder 0 0 ρ) := by
  have h := restrict_prod_Ioc_eq_Ioo (ball (0 : Vec d) ρ) (-ρ ^ 2) 0
  simpa only [backwardCylinder, parabolicCylinder, zero_sub] using h

/-- Square integrability is carried by the space-time translation. -/
theorem memLp_comp_spaceTimeShift {f : Vec d × ℝ → ℝ} {S : Set (Vec d × ℝ)} (x₀ : Vec d)
    (t₀ : ℝ) (hf : MemLp f 2 (volume.restrict S)) :
    MemLp (fun z => f (spaceTimeShift x₀ t₀ z)) 2
      (volume.restrict (spaceTimeShift x₀ t₀ ⁻¹' S)) :=
  hf.comp_measurePreserving ((measurePreserving_spaceTimeShift x₀ t₀).restrict_preimage_emb
    (measurableEmbedding_spaceTimeShift x₀ t₀) S)

/-- Almost everywhere statements are carried by the space-time translation. -/
theorem ae_comp_spaceTimeShift {p : Vec d × ℝ → Prop} {S : Set (Vec d × ℝ)} (x₀ : Vec d)
    (t₀ : ℝ) (h : ∀ᵐ z ∂(volume.restrict S), p z) :
    ∀ᵐ z ∂(volume.restrict (spaceTimeShift x₀ t₀ ⁻¹' S)), p (spaceTimeShift x₀ t₀ z) :=
  ((measurePreserving_spaceTimeShift x₀ t₀).restrict_preimage_emb
    (measurableEmbedding_spaceTimeShift x₀ t₀) S).quasiMeasurePreserving.ae h

/-- `Q_{ρ₁}(t, x) ⊆ Q_{ρ₂}(t, y)` for `|x - y| + ρ₁ ≤ ρ₂`. -/
theorem backwardCylinder_subset_of_add_le {x y : Vec d} {t ρ₁ ρ₂ : ℝ}
    (h : euclideanNorm (x - y) + ρ₁ ≤ ρ₂) (hρ : 0 ≤ ρ₁) :
    backwardCylinder x t ρ₁ ⊆ backwardCylinder y t ρ₂ := by
  have hn : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
  have h12 : ρ₁ ≤ ρ₂ := by linarith
  exact prod_mono (ball_subset_ball_of_add_le h)
    (Ioo_subset_Ioo_left (by nlinarith [mul_le_mul h12 h12 hρ (hρ.trans h12)]))

/-- For `Q_r(t, x) ⊆ Q_ρ(t, y)`, `‖f‖_{L̲²(Q_r(t,x))} ≤ (ρ/r)^{d+2} ‖f‖_{L̲²(Q_ρ(t,y))}` (the
volume ratio is `(ρ/r)^{d+2} ≥ 1`, which bounds its square root). -/
theorem scalarRms_backwardCylinder_le_of_subset {x y : Vec d} {t r ρ : ℝ} (hr : 0 < r)
    (hrρ : r ≤ ρ) (hsub : backwardCylinder x t r ⊆ backwardCylinder y t ρ)
    {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (backwardCylinder y t ρ))) :
    scalarRms volume (backwardCylinder x t r) f ≤
      (ρ / r) ^ (d + 2) * scalarRms volume (backwardCylinder y t ρ) f := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hω := volume_real_ball_pos (0 : Vec d) one_pos
  set ω := volume.real (ball (0 : Vec d) 1) with hωdef
  have hM1 : 1 ≤ (ρ / r) ^ (d + 2) := one_le_pow₀ ((one_le_div hr).2 hrρ)
  have hint : IntegrableOn (fun z => f z ^ 2) (backwardCylinder y t ρ) volume :=
    hf.integrable_sq
  have h2 : ∫ z in backwardCylinder x t r, f z ^ 2 ≤ ∫ z in backwardCylinder y t ρ, f z ^ 2 :=
    setIntegral_mono_set hint (ae_of_all _ fun z => sq_nonneg _) hsub.eventuallyLE
  have hA : ⨍ z in backwardCylinder x t r, f z ^ 2 ≤
      (ρ / r) ^ (d + 2) * ⨍ z in backwardCylinder y t ρ, f z ^ 2 := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      volume_real_backwardCylinder x t hr, volume_real_backwardCylinder y t hρ]
    have hr' := hr.ne'
    have hρ' := hρ.ne'
    have hω' := hω.ne'
    have e : (ρ / r) ^ (d + 2) *
        ((ρ ^ (d + 2) * ω)⁻¹ * ∫ z in backwardCylinder y t ρ, f z ^ 2) =
        (r ^ (d + 2) * ω)⁻¹ * ∫ z in backwardCylinder y t ρ, f z ^ 2 := by
      rw [div_pow]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (mul_pos (pow_pos hr _) hω).le)
  have hM0 : 0 ≤ (ρ / r) ^ (d + 2) := by linarith
  have hs : Real.sqrt ((ρ / r) ^ (d + 2)) ≤ (ρ / r) ^ (d + 2) :=
    Real.sqrt_le_iff.2 ⟨hM0, by nlinarith⟩
  unfold scalarRms
  refine (Real.sqrt_le_sqrt hA).trans ?_
  rw [Real.sqrt_mul hM0]
  exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)

/-! ## The spatial translate of `A_k(Q_∞)` -/

/-- `|-v| = |v|`. -/
private theorem euclideanNorm_neg_c11 (v : Vec d) : euclideanNorm (-v) = euclideanNorm v := by
  rw [← zero_sub, euclideanNorm_sub_comm, sub_zero]

/-- **The spatial translate of `A_k(Q_∞)`**: if `Φ ∈ A_k(Q_∞)` for the coefficient field
`a(v + ·)`, then `(x, t) ↦ Φ(x - v, t)` belongs to `A_k(Q_∞)` for `a`. A solution on `Q_{R+|v|}`
restricts to `B_R(-v) × (-R², 0]` and translates to `Q_R` (`exists_translate_solution`,
`translate_neg_translate`); the growth condition uses `Q_r(0, -v) ⊆ Q_{r+|v|}` and
`r + |v| ≤ 2r` for `r ≥ |v|`. -/
theorem comp_sub_mem_caloricGrowthSpace_translate {Λ : ℝ} {a : CoefficientField d Λ} {k : ℕ}
    {v : Vec d} {Φ : Vec d × ℝ → ℝ} (hΦ : Φ ∈ caloricGrowthSpace (translate v a) k) :
    (fun z : Vec d × ℝ => Φ (spaceTimeShift (-v) 0 z)) ∈ caloricGrowthSpace a k := by
  have hv0 := zero_le_euclideanNorm v
  have hnv : euclideanNorm (-v - 0) = euclideanNorm v := by
    rw [sub_zero, euclideanNorm_neg_c11]
  refine ⟨fun R hR => ?_, ?_⟩
  · set R' := R + euclideanNorm v with hR'
    have hR'0 : 0 < R' := by linarith
    obtain ⟨w, hw, hwΦ⟩ := hΦ.1 R' hR'0
    have hVU : ball (-v) R ⊆ ball (0 : Vec d) R' :=
      ball_subset_ball_of_add_le (by rw [hnv]; linarith)
    have hJI : Ioc (0 - R ^ 2) 0 ⊆ Ioc (-R' ^ 2) 0 := Ioc_subset_Ioc_left (by nlinarith)
    have hw1 := isParabolicSolution_restrict (translate v a) hVU hJI hw
    obtain ⟨w', hw'f, -, hw'eq⟩ := exists_translate_solution (translate v a) (-v) 0 R (R ^ 2)
      (PDE.Parabolic.NashLower.restrictParH1 hVU hJI w) (fun _ => 0) hw1
    rw [translate_neg_translate] at hw'eq
    refine ⟨w', hw'eq, ?_⟩
    have hsub : parabolicCylinder d R ⊆ spaceTimeShift (-v) 0 ⁻¹' parabolicCylinder d R' := by
      rintro z ⟨hz1, hz2⟩
      refine ⟨?_, ?_⟩
      · show euclideanNorm (-v + z.1 - 0) < R'
        have h1 := euclideanNorm_add_le_add (-v) z.1
        have h3 : euclideanNorm (z.1 - 0) < R := hz1
        rw [sub_zero] at h3 ⊢
        rw [euclideanNorm_neg_c11] at h1
        linarith
      · show z.2 + 0 ∈ Ioc (-R' ^ 2) 0
        rw [add_zero]
        exact ⟨lt_of_le_of_lt (by nlinarith) hz2.1, hz2.2⟩
    have hae := ae_comp_spaceTimeShift (-v) 0 hwΦ
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae] with z hz
    rw [hw'f z]
    exact hz
  · have hg := (hΦ.2.comp (tendsto_atTop_add_const_right atTop (euclideanNorm v)
      tendsto_id)).const_mul ((2 : ℝ) ^ (k + 1) * 2 ^ (d + 2))
    rw [mul_zero] at hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with r hr
      exact mul_nonneg (inv_nonneg.2 (pow_nonneg hr _)) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_ge_atTop (max 1 (euclideanNorm v))] with r hr
      have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
      have hrv : euclideanNorm v ≤ r := (le_max_right _ _).trans hr
      have hr0 : 0 < r := by linarith
      have hρ0 : 0 < r + euclideanNorm v := by linarith
      have hsub : backwardCylinder (-v) 0 r ⊆ backwardCylinder 0 0 (r + euclideanNorm v) :=
        backwardCylinder_subset_of_add_le (by rw [hnv]; linarith) hr0.le
      have hmem : MemLp Φ 2 (volume.restrict (backwardCylinder 0 0 (r + euclideanNorm v))) := by
        rw [← restrict_parabolicCylinder_eq_backwardCylinder]
        obtain ⟨w, -, hw⟩ := hΦ.1 _ hρ0
        exact w.memL2.ae_eq hw
      have h1 := scalarRms_backwardCylinder_le_of_subset hr0 (by linarith) hsub hmem
      rw [← scalarRms_cylinder_translate (-v) 0 r Φ] at h1
      have e2 : scalarRms volume (backwardCylinder 0 0 (r + euclideanNorm v)) Φ =
          scalarRms volume (parabolicCylinder d (r + euclideanNorm v)) Φ := by
        unfold scalarRms
        rw [restrict_parabolicCylinder_eq_backwardCylinder]
      rw [e2] at h1
      have hq : ((r + euclideanNorm v) / r) ^ (d + 2) ≤ 2 ^ (d + 2) :=
        pow_le_pow_left₀ (div_nonneg hρ0.le hr0.le) ((div_le_iff₀ hr0).2 (by linarith)) _
      have hpow : (r + euclideanNorm v) ^ (k + 1) ≤ 2 ^ (k + 1) * r ^ (k + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hρ0.le (by linarith) _
      have hinv : (r ^ (k + 1))⁻¹ ≤ 2 ^ (k + 1) * ((r + euclideanNorm v) ^ (k + 1))⁻¹ := by
        have e : (r ^ (k + 1))⁻¹ = 2 ^ (k + 1) * (2 ^ (k + 1) * r ^ (k + 1))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        rw [e]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hρ0 _) hpow) (by positivity)
      have hb0 : 0 ≤ 2 ^ (k + 1) * ((r + euclideanNorm v) ^ (k + 1))⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.2 (pow_nonneg hρ0.le _))
      calc (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r)
            (fun z => Φ (spaceTimeShift (-v) 0 z))
          ≤ (2 ^ (k + 1) * ((r + euclideanNorm v) ^ (k + 1))⁻¹) *
              (((r + euclideanNorm v) / r) ^ (d + 2) *
                scalarRms volume (parabolicCylinder d (r + euclideanNorm v)) Φ) :=
            mul_le_mul hinv h1 (Real.sqrt_nonneg _) hb0
        _ ≤ (2 ^ (k + 1) * ((r + euclideanNorm v) ^ (k + 1))⁻¹) *
              (2 ^ (d + 2) * scalarRms volume (parabolicCylinder d (r + euclideanNorm v)) Φ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)) hb0
        _ = 2 ^ (k + 1) * 2 ^ (d + 2) * (((r + euclideanNorm v) ^ (k + 1))⁻¹ *
              scalarRms volume (parabolicCylinder d (r + euclideanNorm v)) Φ) := by ring

/-! ## Doubling for `A_1(Q_∞)` -/

/-- **Doubling for `A_1(Q_∞)`** (the parabolic copy of `scalarRms_growth_of_close`): if `Φ` is
`(i)_1`-close to some `p ∈ Ā_1(Q_∞)` on all cylinders `Q_t`, `t ≥ ρ`, with `C₀ ρ^{-δ} ≤ 1/2`, then
`‖Φ‖_{L̲²(Q_s)} ≤ K (s/ρ) ‖Φ‖_{L̲²(Q_ρ)}` for `s ≥ ρ`. -/
theorem scalarRms_caloric_growth_of_close {Λ' : ℝ} (hΛ' : 1 ≤ Λ') : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {A : Mat d}, A.transpose = A → HomogenizedMatrixBounds A Λ' →
    ∀ {Φ p : Vec d × ℝ → ℝ} {δ C₀ ρ s : ℝ},
    (∀ t : ℝ, 0 < t → MemLp Φ 2 (volume.restrict (parabolicCylinder d t))) →
    p ∈ caloricPolys A 1 → 0 ≤ δ → 0 ≤ C₀ → C₀ * ρ ^ (-δ) ≤ 1 / 2 → 0 < ρ → ρ ≤ s →
    (∀ t : ℝ, ρ ≤ t → scalarRms volume (parabolicCylinder d t) (fun z => Φ z - p z) ≤
      C₀ * t ^ (-δ) * scalarRms volume (parabolicCylinder d t) p) →
    scalarRms volume (parabolicCylinder d s) Φ ≤
      K * (s / ρ) * scalarRms volume (parabolicCylinder d ρ) Φ := by
  obtain ⟨C, hC, hgr⟩ := caloricPolys_scalarRms_growth d hΛ' 1
  refine ⟨3 * C, by positivity, ?_⟩
  intro A hAs hAb Φ p δ C₀ ρ s hΦ hp hδ hC₀ hρ2 hρ hρs hcl
  have hs0 : 0 < s := hρ.trans_le hρs
  have hmp : ∀ t, MemLp p 2 (volume.restrict (parabolicCylinder d t)) := fun t =>
    memLp_parabolicCylinder_of_mem_caloricPolys hp t
  have hs2 : C₀ * s ^ (-δ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ hρs (by linarith)) hC₀).trans hρ2
  have hN : ∀ t, 0 ≤ scalarRms volume (parabolicCylinder d t) p := fun t => Real.sqrt_nonneg _
  have T1 : scalarRms volume (parabolicCylinder d s) Φ ≤
      scalarRms volume (parabolicCylinder d s) (fun z => Φ z - p z) +
        scalarRms volume (parabolicCylinder d s) p := by
    have h : scalarRms volume (parabolicCylinder d s) (fun x => (Φ x - p x) + p x) ≤
        scalarRms volume (parabolicCylinder d s) (fun z => Φ z - p z) +
          scalarRms volume (parabolicCylinder d s) p :=
      scalarRms_add_le_of_memLp ((hΦ s hs0).sub (hmp s)) (hmp s)
    have e : (fun x => (Φ x - p x) + p x) = Φ := by
      funext x
      ring
    rw [e] at h
    exact h
  have T2 : scalarRms volume (parabolicCylinder d ρ) p ≤
      scalarRms volume (parabolicCylinder d ρ) Φ +
        scalarRms volume (parabolicCylinder d ρ) (fun z => Φ z - p z) :=
    scalarRms_le_add_of_sub_gen (hΦ ρ hρ) (hmp ρ)
  have D1 : scalarRms volume (parabolicCylinder d s) (fun z => Φ z - p z) ≤
      1 / 2 * scalarRms volume (parabolicCylinder d s) p :=
    (hcl s hρs).trans (mul_le_mul_of_nonneg_right hs2 (hN s))
  have D2 : scalarRms volume (parabolicCylinder d ρ) (fun z => Φ z - p z) ≤
      1 / 2 * scalarRms volume (parabolicCylinder d ρ) p :=
    (hcl ρ le_rfl).trans (mul_le_mul_of_nonneg_right hρ2 (hN ρ))
  have ht : 1 ≤ s / ρ := (one_le_div hρ).2 hρs
  have G := hgr A hAs hAb p hp (s / ρ) ρ hρ ht
  rw [div_mul_cancel₀ s hρ.ne', pow_one] at G
  have hw : 0 ≤ C * (s / ρ) := mul_nonneg hC (by linarith)
  have hq2 : scalarRms volume (parabolicCylinder d ρ) p ≤
      2 * scalarRms volume (parabolicCylinder d ρ) Φ := by linarith
  have := mul_le_mul_of_nonneg_left hq2 hw
  nlinarith

/-! ## The comparison of centres -/

/-- **The comparison of centres for `(iii)_1`** (the parabolic copy of `scalarRms_iii_two_ball`).
Let `u` be square integrable on `Q_R(t₀, x)`, `2|x - v| ≤ r ≤ R`, and suppose that `φ` approximates
`u` on the cylinders `Q_t(t₀, v)`, `X₃ ≤ t ≤ R/2`, as in `(iii)_1` (on `Q_{R/2}(t₀, v) ⊆
Q_R(t₀, x)`), and, for `R < 4r`, satisfies the doubling estimate between `R/2` and `2r`. Then
`‖u - φ‖_{L̲²(Q_r(t₀,x))} ≤ 16 · 4^{d+2} (1 + 4K₀)(1 + C₃) (r/R)² ‖u‖_{L̲²(Q_R(t₀,x))}`. For
`4r ≤ R`, `Q_r(t₀, x) ⊆ Q_{2r}(t₀, v)`; for `R < 4r`, the triangle inequality and the doubling. -/
theorem scalarRms_caloric_iii_two_cylinder {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {u φ : Vec d × ℝ → ℝ}
    {x v : Vec d} {t₀ R r C₃ X₃ : ℝ}
    (hu : MemLp u 2 (volume.restrict (backwardCylinder x t₀ R)))
    (hφ : ∀ ρ : ℝ, 0 < ρ → MemLp φ 2 (volume.restrict (backwardCylinder v t₀ ρ)))
    (hC₃ : 0 ≤ C₃) (hxv : 2 * euclideanNorm (x - v) ≤ r) (hr0 : 0 < r) (hrR : r ≤ R)
    (hX₃r : X₃ ≤ 2 * r) (hX₃R : X₃ ≤ R / 2)
    (hiii : ∀ t : ℝ, X₃ ≤ t → t ≤ R / 2 →
      scalarRms volume (backwardCylinder v t₀ t) (fun z => u z - φ z) ≤
        C₃ * (t / (R / 2)) ^ 2 * scalarRms volume (backwardCylinder v t₀ (R / 2)) u)
    (G : R < 4 * r → scalarRms volume (backwardCylinder v t₀ (2 * r)) φ ≤
      K₀ * (2 * r / (R / 2)) * scalarRms volume (backwardCylinder v t₀ (R / 2)) φ) :
    scalarRms volume (backwardCylinder x t₀ r) (fun z => u z - φ z) ≤
      16 * (2 ^ (d + 2)) ^ 2 * (1 + 4 * K₀) * (1 + C₃) * (r / R) ^ 2 *
        scalarRms volume (backwardCylinder x t₀ R) u := by
  have hR0 : 0 < R := hr0.trans_le hrR
  have hn : 0 ≤ euclideanNorm (x - v) := zero_le_euclideanNorm _
  have hnv : euclideanNorm (v - x) = euclideanNorm (x - v) := euclideanNorm_sub_comm _ _
  set N := scalarRms volume (backwardCylinder x t₀ R) u with hNdef
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  set E := (r / R) ^ 2 with hEdef
  have hE0 : 0 ≤ E := sq_nonneg _
  set s : ℝ := 2 ^ (d + 2) with hsdef
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hC₃1 : 0 ≤ 1 + C₃ := by linarith
  have hK1 : 0 ≤ 1 + 4 * K₀ := by linarith
  have hsub1 : backwardCylinder x t₀ r ⊆ backwardCylinder v t₀ (2 * r) :=
    backwardCylinder_subset_of_add_le (by linarith) hr0.le
  have hsub2 : backwardCylinder v t₀ (R / 2) ⊆ backwardCylinder x t₀ R :=
    backwardCylinder_subset_of_add_le (by rw [hnv]; linarith) (by linarith)
  have huv : MemLp u 2 (volume.restrict (backwardCylinder v t₀ (R / 2))) :=
    hu.mono_measure (Measure.restrict_mono hsub2 le_rfl)
  have hUρ : scalarRms volume (backwardCylinder v t₀ (R / 2)) u ≤ s * N := by
    have h := scalarRms_backwardCylinder_le_of_subset (by linarith) (by linarith) hsub2 hu
    rwa [show R / (R / 2) = 2 by field_simp] at h
  by_cases h4 : 4 * r ≤ R
  · have hsub3 : backwardCylinder v t₀ (2 * r) ⊆ backwardCylinder x t₀ R :=
      backwardCylinder_subset_of_add_le (by rw [hnv]; linarith) (by linarith)
    have hmem : MemLp (fun z => u z - φ z) 2
        (volume.restrict (backwardCylinder v t₀ (2 * r))) :=
      (hu.mono_measure (Measure.restrict_mono hsub3 le_rfl)).sub (hφ _ (by linarith))
    have S1 := scalarRms_backwardCylinder_le_of_subset hr0 (by linarith) hsub1 hmem
    rw [show 2 * r / r = 2 by field_simp] at S1
    have I := hiii (2 * r) hX₃r (by linarith)
    have a2 : (2 * r / (R / 2)) ^ 2 = 16 * E := by
      rw [hEdef]
      field_simp
      ring
    rw [a2] at I
    have hc : C₃ ≤ (1 + 4 * K₀) * (1 + C₃) := by nlinarith [mul_nonneg hK₀ hC₃]
    have h0 : 0 ≤ 16 * s ^ 2 * E * N := by positivity
    calc scalarRms volume (backwardCylinder x t₀ r) (fun z => u z - φ z)
        ≤ s * (C₃ * (16 * E) * scalarRms volume (backwardCylinder v t₀ (R / 2)) u) :=
          S1.trans (mul_le_mul_of_nonneg_left I (by positivity))
      _ ≤ s * (C₃ * (16 * E) * (s * N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUρ (by positivity))
            (by positivity)
      _ = (16 * s ^ 2 * E * N) * C₃ := by ring
      _ ≤ (16 * s ^ 2 * E * N) * ((1 + 4 * K₀) * (1 + C₃)) :=
          mul_le_mul_of_nonneg_left hc h0
      _ = 16 * s ^ 2 * (1 + 4 * K₀) * (1 + C₃) * E * N := by ring
  · have h4' : R < 4 * r := not_le.mp h4
    have hsubR : backwardCylinder x t₀ r ⊆ backwardCylinder x t₀ R :=
      prod_mono (fun y (hy : euclideanNorm (y - x) < r) =>
        (show euclideanNorm (y - x) < R from lt_of_lt_of_le hy hrR))
        (Ioo_subset_Ioo_left (by nlinarith))
    have hux : MemLp u 2 (volume.restrict (backwardCylinder x t₀ r)) :=
      hu.mono_measure (Measure.restrict_mono hsubR le_rfl)
    have hφx : MemLp φ 2 (volume.restrict (backwardCylinder x t₀ r)) :=
      (hφ _ (by linarith)).mono_measure (Measure.restrict_mono hsub1 le_rfl)
    have T := scalarRms_sub_le_of_memLp hux hφx
    have hs2 : s ^ 2 = 4 ^ (d + 2) := by
      rw [hsdef, ← pow_mul, mul_comm, pow_mul]
      norm_num
    have A1 : scalarRms volume (backwardCylinder x t₀ r) u ≤ s ^ 2 * N := by
      have h := scalarRms_backwardCylinder_le_of_subset hr0 hrR hsubR hu
      have hq : (R / r) ^ (d + 2) ≤ s ^ 2 := by
        rw [hs2]
        exact pow_le_pow_left₀ (div_nonneg hR0.le hr0.le) ((div_le_iff₀ hr0).2 (by linarith)) _
      exact h.trans (mul_le_mul_of_nonneg_right hq hN0)
    have A2 : scalarRms volume (backwardCylinder x t₀ r) φ ≤
        s * scalarRms volume (backwardCylinder v t₀ (2 * r)) φ := by
      have h := scalarRms_backwardCylinder_le_of_subset hr0 (by linarith) hsub1
        (hφ _ (by linarith))
      rwa [show 2 * r / r = 2 by field_simp] at h
    have a3 : 2 * r / (R / 2) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have Iuv := hiii (R / 2) hX₃R le_rfl
    rw [div_self (by linarith : R / 2 ≠ 0), one_pow, mul_one] at Iuv
    have B := scalarRms_le_add_of_sub_gen huv (hφ _ (by linarith))
    have B' : scalarRms volume (backwardCylinder v t₀ (R / 2)) φ ≤ (1 + C₃) * (s * N) := by
      have := mul_le_mul_of_nonneg_left hUρ hC₃1
      nlinarith
    have hφ2 : scalarRms volume (backwardCylinder v t₀ (2 * r)) φ ≤
        K₀ * 4 * ((1 + C₃) * (s * N)) :=
      (G h4').trans (mul_le_mul (mul_le_mul_of_nonneg_left a3 hK₀) B' (Real.sqrt_nonneg _)
        (by positivity))
    have hq : 1 ≤ 16 * E := by
      have hh : 1 / 4 ≤ r / R := by rw [le_div_iff₀ hR0]; linarith
      rw [hEdef]
      nlinarith
    have hP0 : 0 ≤ (1 + 4 * K₀) * (1 + C₃) * (s ^ 2 * N) := by positivity
    calc scalarRms volume (backwardCylinder x t₀ r) (fun z => u z - φ z)
        ≤ s ^ 2 * N + s * (K₀ * 4 * ((1 + C₃) * (s * N))) :=
          T.trans (add_le_add A1 (A2.trans (mul_le_mul_of_nonneg_left hφ2 (by positivity))))
      _ = (1 + 4 * K₀ * (1 + C₃)) * (s ^ 2 * N) := by ring
      _ ≤ (1 + 4 * K₀) * (1 + C₃) * (s ^ 2 * N) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ ≤ (16 * E) * ((1 + 4 * K₀) * (1 + C₃) * (s ^ 2 * N)) :=
          le_mul_of_one_le_left hP0 hq
      _ = 16 * s ^ 2 * (1 + 4 * K₀) * (1 + C₃) * E * N := by ring

/-! ## `(iii)_1` at the centres near a lattice point -/

/-- **`(iii)_1` at every centre near a lattice point, from `(i)_1` and `(iii)_1` at the origin**
(the parabolic copy of `ae_iii_at_stationaryScale`). Let `X₀ ≥ X_{(i)}, X_{(iii)}, c₀` with
`C₁ c₀^{-δ} ≤ 1/2`. Almost surely, for every lattice point `v = m`, every centre `(t₀, x)` and every
`r₀ ≤ R` with `2|x - v| ≤ r₀` and `2 X₀(a(v + ·)) ≤ r₀`, every solution `u` in
`B_R(x) × (t₀ - R², t₀]` has an element `ψ ∈ A_1(Q_∞)` (for `a`) with
`‖u - ψ(·, · - t₀)‖_{L̲²(Q_r(t₀,x))} ≤ K (1 + C₃) (r/R)² ‖u‖_{L̲²(Q_R(t₀,x))}` for `r ∈ [r₀, R]`.
The law is invariant under `a ↦ a(v + ·)`; the space-time translate of `u` restricted to
`Q_{R/2}(t₀, v)` is an element of `A(Q_{R/2})` for `a(v + ·)`, `(iii)_1` gives `Φ`, `(i)_1` gives the
doubling of `Φ`, and `ψ = Φ(· - v, ·)` (`comp_sub_mem_caloricGrowthSpace_translate`). -/
theorem ae_caloric_iii_one_near_lattice {Λ : ℝ} (hΛ : 1 < Λ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {P : Measure (CoefficientField d Λ)}, LawHypotheses P →
    ∀ {X₁ X₃ X₀ : CoefficientField d Λ → ℝ} {δ C₁ C₃ c₀ : ℝ}, 0 ≤ δ → 0 ≤ C₁ → 0 ≤ C₃ →
    0 < c₀ → C₁ * c₀ ^ (-δ) ≤ 1 / 2 →
    (∀ a, X₁ a ≤ X₀ a) → (∀ a, X₃ a ≤ X₀ a) → (∀ a, c₀ ≤ X₀ a) →
    (∀ᵐ a ∂P, ∀ u ∈ caloricGrowthSpace a 1, ∃ p ∈ caloricPolys (homogenizedMatrix P) 1,
      ∀ R : ℝ, X₁ a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
        C₁ * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) →
    (∀ᵐ a ∂P, ∀ R : ℝ, X₃ a ≤ R → ∀ u, IsCaloricCylinder a R u →
      ∃ φ ∈ caloricGrowthSpace a 1, ∀ r : ℝ, X₃ a ≤ r → r ≤ R →
        scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
          C₃ * (r / R) ^ 2 * scalarRms volume (parabolicCylinder d R) u) →
    ∀ᵐ a ∂P, ∀ (m : LatticeIndex d) (x : Vec d) (t₀ r₀ R : ℝ),
      2 * euclideanNorm (x - latticeShift m) ≤ r₀ →
      2 * X₀ (translate (latticeShift m) a) ≤ r₀ → r₀ ≤ R →
      ∀ u : PDE.ParH1Function (ball x R) (Ioc (t₀ - R ^ 2) t₀),
      IsParabolicSolution a (ball x R) (Ioc (t₀ - R ^ 2) t₀) u (fun _ => 0) →
      ∃ ψ ∈ caloricGrowthSpace a 1, ∀ r : ℝ, r₀ ≤ r → r ≤ R →
        scalarRms volume (backwardCylinder x t₀ r) (fun w => u.toFun w - ψ (w.1, w.2 - t₀)) ≤
          K * (1 + C₃) * (r / R) ^ 2 * scalarRms volume (backwardCylinder x t₀ R) u.toFun := by
  obtain ⟨K₀, hK₀, hgrowth⟩ := scalarRms_caloric_growth_of_close (d := d) hΛ.le
  refine ⟨16 * (2 ^ (d + 2)) ^ 2 * (1 + 4 * K₀), by positivity, ?_⟩
  intro P hP X₁ X₃ X₀ δ C₁ C₃ c₀ hδ hC₁ hC₃ hc₀ hc₀s h1 h3 hc hae₁ hae₃
  obtain ⟨hsym, hbd⟩ := homogenizedMatrix_symm_bounds hΛ hP
  have hTmp : ∀ m : LatticeIndex d, MeasurePreserving (translate (latticeShift m)) P P :=
    fun m => ⟨measurable_translateCoefficient _, hP.2.1 m⟩
  have hall₁ := ae_all_iff.2 fun m => (hTmp m).quasiMeasurePreserving.ae hae₁
  have hall₃ := ae_all_iff.2 fun m => (hTmp m).quasiMeasurePreserving.ae hae₃
  filter_upwards [hall₁, hall₃] with a ha₁ ha₃ m x t₀ r₀ R hxv hX hr₀R u hu
  set v := latticeShift m with hv
  set b := translate v a with hb
  have hn := zero_le_euclideanNorm (x - v)
  have hX1 := h1 b
  have hX3 := h3 b
  have hXc := hc b
  have hR0 : 0 < R := by linarith
  have hvx : euclideanNorm (v - x) + R / 2 ≤ R := by rw [euclideanNorm_sub_comm]; linarith
  have hVU : ball v (R / 2) ⊆ ball x R := ball_subset_ball_of_add_le hvx
  have hJI : Ioc (t₀ - (R / 2) ^ 2) t₀ ⊆ Ioc (t₀ - R ^ 2) t₀ :=
    Ioc_subset_Ioc_left (by nlinarith)
  have hu1 := isParabolicSolution_restrict a hVU hJI hu
  obtain ⟨w, hwf, -, hwpar⟩ := exists_translate_solution a v t₀ (R / 2) ((R / 2) ^ 2)
    (PDE.Parabolic.NashLower.restrictParH1 hVU hJI u) (fun _ => 0) hu1
  have hcal : IsCaloricCylinder b (R / 2) (fun z => u.toFun (spaceTimeShift v t₀ z)) :=
    ⟨w, hwpar, ae_of_all _ fun z => hwf z⟩
  obtain ⟨Φ, hΦ, hbdΦ⟩ := ha₃ m (R / 2) (by linarith) _ hcal
  obtain ⟨p, hp, hcl⟩ := ha₁ m Φ hΦ
  refine ⟨fun z => Φ (spaceTimeShift (-v) 0 z), comp_sub_mem_caloricGrowthSpace_translate hΦ,
    fun r hr hrR => ?_⟩
  have hr0 : 0 < r := by linarith
  set φ : Vec d × ℝ → ℝ := fun w => Φ (spaceTimeShift (-v) (-t₀) w) with hφdef
  have eφ : ∀ z, φ (spaceTimeShift v t₀ z) = Φ z := fun z => by
    simp only [hφdef, spaceTimeShift, neg_add_cancel_left, add_neg_cancel_right]
  have eψ : (fun w : Vec d × ℝ => u.toFun w - (fun z => Φ (spaceTimeShift (-v) 0 z))
      (w.1, w.2 - t₀)) = fun w => u.toFun w - φ w := by
    funext w
    simp only [hφdef, spaceTimeShift, add_zero, sub_eq_add_neg]
  rw [eψ]
  have hΦm : ∀ ρ : ℝ, 0 < ρ → MemLp Φ 2 (volume.restrict (parabolicCylinder d ρ)) :=
    fun ρ hρ => by
      obtain ⟨w', -, hw'⟩ := hΦ.1 ρ hρ
      exact w'.memL2.ae_eq hw'
  have hφm : ∀ ρ : ℝ, 0 < ρ → MemLp φ 2 (volume.restrict (backwardCylinder v t₀ ρ)) :=
    fun ρ hρ => by
      have h0 : MemLp Φ 2 (volume.restrict (backwardCylinder 0 0 ρ)) := by
        rw [← restrict_parabolicCylinder_eq_backwardCylinder]
        exact hΦm ρ hρ
      have h := memLp_comp_spaceTimeShift (-v) (-t₀) h0
      rw [preimage_spaceTimeShift_backwardCylinder] at h
      simpa only [zero_sub, neg_neg] using h
  have hum : MemLp u.toFun 2 (volume.restrict (backwardCylinder x t₀ R)) := by
    have h := u.memL2
    rw [restrict_prod_Ioc_eq_Ioo] at h
    exact h
  have key1 : ∀ ρ : ℝ, scalarRms volume (parabolicCylinder d ρ)
      (fun z => u.toFun (spaceTimeShift v t₀ z) - Φ z) =
      scalarRms volume (backwardCylinder v t₀ ρ) (fun w => u.toFun w - φ w) := fun ρ => by
    rw [← scalarRms_cylinder_translate v t₀ ρ]
    simp only [eφ]
  have key2 : ∀ ρ : ℝ, scalarRms volume (parabolicCylinder d ρ)
      (fun z => u.toFun (spaceTimeShift v t₀ z)) =
      scalarRms volume (backwardCylinder v t₀ ρ) u.toFun := fun ρ =>
    scalarRms_cylinder_translate v t₀ ρ u.toFun
  have key3 : ∀ ρ : ℝ, scalarRms volume (parabolicCylinder d ρ) Φ =
      scalarRms volume (backwardCylinder v t₀ ρ) φ := fun ρ => by
    rw [← scalarRms_cylinder_translate v t₀ ρ φ]
    simp only [eφ]
  have hiii : ∀ t : ℝ, X₃ b ≤ t → t ≤ R / 2 →
      scalarRms volume (backwardCylinder v t₀ t) (fun w => u.toFun w - φ w) ≤
        C₃ * (t / (R / 2)) ^ 2 * scalarRms volume (backwardCylinder v t₀ (R / 2)) u.toFun :=
    fun t ht1 ht2 => by
      have h := hbdΦ t ht1 ht2
      rwa [key1, key2] at h
  have hsmall : C₁ * (R / 2) ^ (-δ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc₀ (by linarith) (by linarith))
      hC₁).trans hc₀s
  have G : R < 4 * r → scalarRms volume (backwardCylinder v t₀ (2 * r)) φ ≤
      K₀ * (2 * r / (R / 2)) * scalarRms volume (backwardCylinder v t₀ (R / 2)) φ := by
    intro h4
    have h := hgrowth (ρ := R / 2) (s := 2 * r) hsym hbd hΦm hp hδ hC₁ hsmall (by linarith)
      (by linarith)
      (fun t ht => hcl t (by linarith))
    rwa [key3, key3] at h
  exact scalarRms_caloric_iii_two_cylinder hK₀ hum hφm hC₃ (by linarith) hr0 hrR
    (by linarith) (by linarith) hiii G

/-! ## `(iii)_1` at every centre above the lattice scale -/

/-- **Theorem 8.12 `(iii)_1` at every centre above the lattice scale, from Theorem 8.3 (random
form)** (AKM 21290-21300, (8.93), with Remark 8.14): for `d ≥ 2`, `Λ > 1`, `s ∈ (0, d)` there are
`C` and `C_Z` such that for every law there is a random variable `X₀ ≥ 2` with `X₀ ≤ O_s(C_Z)`
(the maximum of the scales of `(i)_1`, `(iii)_1` of `theorem_8_12_per_k_of_8_3` and a constant) such
that, almost surely, for every lattice family `Y ≥ X₀(a(z + ·))` whose Remark 8.14 supremum is
finite, every centre `(t₀, x)` and every `R ≥ latticeSupScale Y x`, every solution `u` in
`B_R(x) × (t₀ - R², t₀]` has an element `ψ ∈ A_1(Q_∞)` with
`‖u - ψ(·, · - t₀)‖_{L̲²(Q_r(t₀,x))} ≤ C (r/R)² ‖u‖_{L̲²(Q_R(t₀,x))}` for
`r ∈ [latticeSupScale Y x, R]`. The nearest lattice point `v` of `x`
(`exists_latticeShift_near_le_scale`) has `2|x - v| ≤ latticeSupScale Y x` and
`2 X₀(a(v + ·)) ≤ latticeSupScale Y x`. -/
theorem caloric_iii_one_above_lattice_of_8_3 (h83 : theorem_8_3_random_statement) (hd : 2 ≤ d)
    {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C CZ : ℝ, 0 ≤ C ∧ 0 < CZ ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X₀ : CoefficientField d Λ → ℝ, OsBound P X₀ s CZ ∧ (∀ a, 2 ≤ X₀ a) ∧
    ∀ᵐ a ∂P, ∀ Y : LatticeIndex d → ℝ, (∀ z, X₀ (translate (latticeShift z) a) ≤ Y z) →
      BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z)) →
      ∀ (x : Vec d) (t₀ R : ℝ), latticeSupScale Y x ≤ R →
      ∀ u : PDE.ParH1Function (ball x R) (Ioc (t₀ - R ^ 2) t₀),
      IsParabolicSolution a (ball x R) (Ioc (t₀ - R ^ 2) t₀) u (fun _ => 0) →
      ∃ ψ ∈ caloricGrowthSpace a 1, ∀ r : ℝ, latticeSupScale Y x ≤ r → r ≤ R →
        scalarRms volume (backwardCylinder x t₀ r) (fun w => u.toFun w - ψ (w.1, w.2 - t₀)) ≤
          C * (r / R) ^ 2 * scalarRms volume (backwardCylinder x t₀ R) u.toFun := by
  obtain ⟨hI, -, hIII⟩ := theorem_8_12_per_k_of_8_3 (d := d) h83 (Λ := Λ) (s := s) 1
  obtain ⟨δ, hδ0, -, C₁, CX₁, hC₁, hCX₁, hi⟩ := hI hd hΛ hs hsd
  obtain ⟨C₃, CX₃, hC₃, hCX₃, hiii⟩ := hIII hd hΛ hs hsd
  obtain ⟨K, hK, hat⟩ := ae_caloric_iii_one_near_lattice (d := d) hΛ
  set c₀ : ℝ := max 2 ((2 * C₁) ^ δ⁻¹) with hc₀
  have hc₀0 : 0 < c₀ := lt_max_of_lt_left two_pos
  have hc₀s : C₁ * c₀ ^ (-δ) ≤ 1 / 2 :=
    mul_rpow_neg_le_half_of_le hC₁ hδ0 (le_max_right _ _) hc₀0
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨K * (1 + C₃), 2 ^ s⁻¹ * max (2 ^ s⁻¹ * max CX₁ CX₃) (c₀ / Real.log 2 ^ s⁻¹),
    mul_nonneg hK (by linarith),
    mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_right (div_pos hc₀0 hl)),
    fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X₁, hX₁, -, hae₁⟩ := hi P hP
  obtain ⟨X₃, hX₃, -, hae₃⟩ := hiii P hP
  have h2 : OsBound P (fun _ : CoefficientField d Λ => c₀) s (c₀ / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs hc₀0 (Filter.Eventually.of_forall fun _ => le_rfl)
  set X₀ : CoefficientField d Λ → ℝ := fun a => max (max (X₁ a) (X₃ a)) c₀ with hX₀
  have h2X : ∀ a, 2 ≤ X₀ a := fun a => (le_max_left 2 _).trans (le_max_right _ _)
  refine ⟨X₀, osBound_max (osBound_max hX₁ hX₃) h2, h2X, ?_⟩
  filter_upwards [hat (X₀ := X₀) hP hδ0.le hC₁ hC₃ hc₀0 hc₀s
    (fun a => (le_max_left _ _).trans (le_max_left _ _))
    (fun a => (le_max_right _ _).trans (le_max_left _ _)) (fun a => le_max_right _ _)
    hae₁ hae₃] with a ha Y hY hb x t₀ R hR u hu
  have hY1 : ∀ z, 1 ≤ Y z := fun z => by linarith [hY z, h2X (translate (latticeShift z) a)]
  obtain ⟨m, hm, -, -, hm2⟩ :=
    exists_latticeShift_near_le_scale hd hY1 hb (le_refl (latticeSupScale Y x))
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hYm := hY m
  have hZ := h2X (translate (latticeShift m) a)
  refine ha m x t₀ (latticeSupScale Y x) R ?_ ?_ hR u hu
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) (by linarith : (0 : ℝ) ≤ Y m - 2)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d - 1) (by linarith : (0 : ℝ) ≤ Y m - 2)]

end QSH
