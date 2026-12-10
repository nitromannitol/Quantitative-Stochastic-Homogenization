import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Step3

/-!
# Proposition 5.21, Step 3: the maximum over the mesh

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21, Step 3 (AKM 13481-13497):
"Moreover, using Green's representation formula again, we have, for every `x ∈ ℝ^d`, `t ∈ (0, 1]`
and `z ∈ ℝ^d \ B₃`, `|∇u_{x,t}(z)| ≤ C|z|^{-d}`, and therefore,
`|W((χ_{2r} − χ_r)∇u_{x,t})| ≤ O₂(C ‖(χ_{2r} − χ_r)∇u_{x,t}‖_{L²}) ≤ O₂(C r^{-d/2})`. From this, we
deduce as before that the supremum on the right-hand side of (5.57) is bounded by
`O₂(C r^{-d/2} log^{1/2}(1 + t^{-1}))`."

"As before" is Step 2.a of Proposition 5.14 as used in Step 1 (`exists_osBound_iSup_mesh`): a union
bound over the mesh, each point carrying the Gaussian tail of its test in `x`. Here:
* `exists_osBound_iSup_mesh_of_tail`: the union bound of Step 1, written for any family whose
  values at `z` are `O₂(√32 τ e^{-(|z| − 2)₊²/(8t)})`, on a mesh `δ ℤ^d` with
  `δ^{-d} ≤ e^{B L}`; the maximum is `O₂(K τ L^{1/2})`;
* `integral_euclideanNorm_cutoffHeatVecTest_le`:
  `‖χ Φ(t, · − x) e_j‖₁ ≤ 2^{d/2} e^{-(|x| − 2)₊²/(8t)}`,
  the tail in `x` (the `L¹` form of the second inequality of (5.53));
* `exists_integral_sq_annulus_le`: `‖(χ_{2r} − χ_r)P_ā F‖²_{L²} ≤ C r^{-d} ‖F‖₁²` for `F`
  supported in `B̄₂`, by the Green bound `|∇u(z)| ≤ C|z|^{-d}‖F‖₁`
  (`exists_abs_foldr_annulusGradient_le` at order
  `0`) on the annulus `{r ≤ |z| ≤ 4r}` of volume `≤ (8r)^d`;
* `exists_osBound_iSup_annulus_mesh`: the maximum over the mesh `t r^{-d/2} ℤ^d` (ruling R3 item 4)
  is `O₂(K r^{-d/2} (log(1 + t^{-1}) + log r)^{1/2})`, and finite almost surely. The number of mesh
  points that matter is `δ^{-d} = t^{-d} r^{d²/2}`, whence the level `log(1 + t^{-1}) + log r`; the
  `log^{1/2} r` is that of (5.51).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- **The union bound over a mesh** (Step 2.a of Proposition 5.14, as in Step 1 of
Proposition 5.21): there is `K(d, B)` such that, for every family `F z` of random variables with
`F z ≤ O₂(σ_z)`, `σ_z² ≤ 32 τ² e^{-(|z| − 2)₊²/(4t)}`, `t ∈ (0, 1]`, and every mesh `δ ℤ^d`,
`δ ∈ (0, 1]`, with `δ^{-d} ≤ e^{B L}`, `L > 2/3`, the maximum over the mesh is `O₂(√8 K τ L^{1/2})`
and is finite almost surely. -/
theorem exists_osBound_iSup_mesh_of_tail (hd : 0 < d) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Vec d → Ω → ℝ), (∀ z, Measurable (F z)) → ∀ t τ δ L : ℝ, 0 < t → t ≤ 1 → 0 < τ →
      0 < δ → δ ≤ 1 → 2 / 3 < L → δ⁻¹ ^ d ≤ Real.exp (B * L) →
      (∀ z, ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 ≤ 32 * (τ ^ 2 *
        Real.exp (-(max (euclideanNorm z - 2) 0 ^ 2 / (4 * t)))) ∧ OsBound P (F z) 2 σ) →
        OsBound P (fun ω => ⨆ k : LatticeIndex d, F (δ • latticeShift k) ω) 2
          ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (K * (τ * Real.sqrt L))) ∧
        ∀ᵐ ω ∂P, BddAbove (range fun k : LatticeIndex d => F (δ • latticeShift k) ω) := by
  obtain ⟨Cg, hCg, hgs⟩ := exists_tsum_exp_neg_sq_mesh_le hd
  set c' : ℝ := max (Real.log (2 * Cg)) 0
  have hc' : 0 ≤ c' := le_max_right _ _
  set A : ℝ := B + 6 + 2 * (1 + c')
  have hA : 6 ≤ A := by linarith
  refine ⟨Real.sqrt (128 * A), Real.sqrt_pos.2 (by linarith), ?_⟩
  intro Ω _ P _ F hmeas t τ δ L ht ht1 hτ hδ hδ1 hL hδL hFz
  set θ : ℝ := Real.sqrt (128 * A) * (τ * Real.sqrt L)
  have hθ : 0 < θ := by
    have : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
    positivity
  have hθ2 : θ ^ 2 = 128 * A * τ ^ 2 * L := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  -- the tail at one point
  have hpt : ∀ z (s : ℝ), 1 ≤ s → P {ω | s * θ / 2 ≤ F z ω} ≤ ENNReal.ofReal
      (2 * Real.exp (-(s ^ 2 * A * L)) *
        Real.exp (-(max (euclideanNorm z - 2) 0 ^ 2))) := by
    intro z s hs
    obtain ⟨σ, hσ, hσ2, hos⟩ := hFz z
    set ρ := max (euclideanNorm z - 2) 0
    set u : ℝ := s * θ / 2 / σ
    have hu : 0 ≤ u := by positivity
    have htail := hos.measureReal_ge_le hu
    have hsu : σ * u = s * θ / 2 := by simp only [u]; field_simp
    rw [hsu, Real.rpow_two] at htail
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    set E : ℝ := Real.exp (ρ ^ 2 / (4 * t))
    have hE : 0 < E := Real.exp_pos _
    have hEinv : Real.exp (-(ρ ^ 2 / (4 * t))) = E⁻¹ := Real.exp_neg _
    rw [hEinv] at hσ2
    have hE1 : 1 + ρ ^ 2 / 4 ≤ E := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have : ρ ^ 2 / 4 ≤ ρ ^ 2 / (4 * t) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      linarith
    have hu2 : u ^ 2 = s ^ 2 * θ ^ 2 / (4 * σ ^ 2) := by
      simp only [u]; rw [div_pow, div_pow, mul_pow]; ring
    have hkey : s ^ 2 * A * L + ρ ^ 2 ≤ s ^ 2 * A * L * E := by
      have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
      have hAL : 4 ≤ A * L := by
        have := mul_le_mul hA hL.le (by norm_num) (by linarith)
        linarith
      have hρ : 0 ≤ ρ ^ 2 := sq_nonneg _
      have h4 : 4 ≤ s ^ 2 * A * L := by
        have := mul_le_mul hs2 hAL (by norm_num) (by positivity)
        rw [mul_assoc]; linarith
      have h5 := mul_le_mul_of_nonneg_left hE1 (by positivity : 0 ≤ s ^ 2 * A * L)
      have h6 := mul_le_mul_of_nonneg_right h4 hρ
      calc s ^ 2 * A * L + ρ ^ 2 ≤ s ^ 2 * A * L * (1 + ρ ^ 2 / 4) := by
            have e : s ^ 2 * A * L * (1 + ρ ^ 2 / 4) =
              s ^ 2 * A * L + s ^ 2 * A * L * ρ ^ 2 / 4 := by ring
            rw [e]; linarith
        _ ≤ s ^ 2 * A * L * E := h5
    rw [hu2, hθ2, ← neg_add, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have hpos : 0 ≤ s ^ 2 * A * L + ρ ^ 2 := by positivity
    have hτ2 : 0 < τ ^ 2 := by positivity
    calc (s ^ 2 * A * L + ρ ^ 2) * (4 * σ ^ 2)
        ≤ (s ^ 2 * A * L + ρ ^ 2) * (4 * (32 * (τ ^ 2 * E⁻¹))) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = 128 * τ ^ 2 * ((s ^ 2 * A * L + ρ ^ 2) * E⁻¹) := by ring
      _ ≤ 128 * τ ^ 2 * (s ^ 2 * A * L) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← div_eq_mul_inv, div_le_iff₀ hE]; exact hkey
      _ = s ^ 2 * (128 * A * τ ^ 2 * L) := by ring
  -- the union bound over the mesh
  have hunion : ∀ s : ℝ, 1 ≤ s →
      P (⋃ k : LatticeIndex d, {ω | s * θ / 2 ≤ F (δ • latticeShift k) ω}) ≤
        ENNReal.ofReal (Real.exp (-(s ^ 2))) := by
    intro s hs
    obtain ⟨hsum, hb⟩ := hgs δ hδ hδ1
    set g : LatticeIndex d → ℝ := fun k =>
      Real.exp (-(max (euclideanNorm (δ • latticeShift k) - 2) 0 ^ 2))
    have hg0 : ∀ k, 0 ≤ g k := fun k => (Real.exp_pos _).le
    set c : ℝ := 2 * Real.exp (-(s ^ 2 * A * L))
    calc P (⋃ k : LatticeIndex d, {ω | s * θ / 2 ≤ F (δ • latticeShift k) ω})
        ≤ ∑' k, ENNReal.ofReal (c * g k) :=
          (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => hpt _ s hs)
      _ = ENNReal.ofReal (c * ∑' k, g k) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (hg0 k))
            (hsum.mul_left c), tsum_mul_left]
      _ ≤ ENNReal.ofReal (Real.exp (-(s ^ 2))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2C : 2 * Cg ≤ Real.exp c' := by
            rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * Cg)]
            exact Real.exp_le_exp.2 (le_max_left _ _)
          have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
          calc c * ∑' k, g k ≤ c * (Cg * δ⁻¹ ^ d) := mul_le_mul_of_nonneg_left hb (by positivity)
            _ = 2 * Cg * Real.exp (-(s ^ 2 * A * L)) * δ⁻¹ ^ d := by ring
            _ ≤ Real.exp c' * Real.exp (-(s ^ 2 * A * L)) * Real.exp (B * L) := by
                gcongr
            _ = Real.exp (c' - s ^ 2 * A * L + B * L) := by
                rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            _ ≤ Real.exp (-(s ^ 2)) := by
                refine Real.exp_le_exp.2 ?_
                have h1 : B * L ≤ s ^ 2 * B * L := by
                  have := mul_le_mul_of_nonneg_right hs2 (by positivity : 0 ≤ B * L)
                  linarith
                have h2 : s ^ 2 + c' ≤ s ^ 2 * (2 * (1 + c')) * L := by
                  have hL1 : 1 ≤ 2 * L := by linarith
                  have ha : s ^ 2 * (1 + c') ≤ s ^ 2 * (1 + c') * (2 * L) :=
                    le_mul_of_one_le_right (by positivity) hL1
                  have hb : c' ≤ s ^ 2 * c' := le_mul_of_one_le_left hc' hs2
                  nlinarith
                have h3 : 0 ≤ s ^ 2 * 6 * L := by
                  have : 0 < L := by linarith
                  positivity
                have e : s ^ 2 * A * L = s ^ 2 * B * L + s ^ 2 * 6 * L +
                    s ^ 2 * (2 * (1 + c')) * L := by simp only [A]; ring
                linarith
  refine ⟨?_, ?_⟩
  · -- the `O₂` bound
    have hY : Measurable fun ω => ⨆ k : LatticeIndex d, F (δ • latticeShift k) ω :=
      Measurable.iSup fun k => hmeas _
    have := osBound_of_tail (μ := P) hY two_pos le_rfl hθ fun s hs => by
      refine (measure_mono fun ω hω => ?_).trans
        ((hunion s hs).trans_eq (by rw [Real.rpow_two]))
      have hlt : s * θ / 2 < ⨆ k : LatticeIndex d, F (δ • latticeShift k) ω := by
        have : 0 < s * θ := by positivity
        exact lt_of_lt_of_le (by linarith) hω
      obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hlt
      exact mem_iUnion.2 ⟨k, le_of_lt hk⟩
    simpa only [θ, mul_assoc] using this
  · -- the values on the mesh are bounded almost surely
    rw [ae_iff]
    have hsub : ∀ n : ℕ, {ω | ¬BddAbove (range fun k : LatticeIndex d =>
        F (δ • latticeShift k) ω)} ⊆
          ⋃ k : LatticeIndex d, {ω | ((n : ℝ) + 1) * θ / 2 ≤ F (δ • latticeShift k) ω} := by
      intro n ω hω
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (not_bddAbove_iff.1 hω) (((n : ℝ) + 1) * θ / 2)
      exact mem_iUnion.2 ⟨k, le_of_lt hk⟩
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1) ^ 2))))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
      refine tendsto_neg_atTop_atBot.comp ?_
      refine (tendsto_pow_atTop two_ne_zero).comp ?_
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine le_antisymm (ge_of_tendsto' hlim fun n =>
      (measure_mono (hsub n)).trans (hunion _ (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))) zero_le

/-! ## The tail of `χ Φ(t, · − x)` in `L¹` -/

/-- `Φ(t, v) ≤ 2^{d/2} e^{-|v|²/(8t)} Φ(2t, v)`. -/
theorem euclideanHeatKernel_le_two_rpow_mul {t : ℝ} (ht : 0 < t) (v : Vec d) :
    euclideanHeatKernel t v ≤ 2 ^ ((d : ℝ) / 2) *
      Real.exp (-(euclideanSq v) / (8 * t)) * euclideanHeatKernel (2 * t) v := by
  have h2 : (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
      Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc, ← Real.rpow_add (by norm_num),
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have he : Real.exp (-(euclideanSq v) / (4 * t)) =
      Real.exp (-(euclideanSq v) / (8 * t)) * Real.exp (-(euclideanSq v) / (4 * (2 * t))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  refine le_of_eq ?_
  rw [euclideanHeatKernel, euclideanHeatKernel, ← h2, he]
  ring

/-- **The tail of the test in `L¹`**: `‖χ Φ(t, · − x) e_j‖₁ ≤ 2^{d/2} e^{-(|x| − 2)₊²/(8t)}`. -/
theorem integral_euclideanNorm_cutoffHeatVecTest_le {t : ℝ} (ht : 0 < t) (x : Vec d)
    (j : Fin d) :
    ∫ y, euclideanNorm (fun k => cutoffHeatVecTest t x j k y) ≤
      2 ^ ((d : ℝ) / 2) * Real.exp (-(max (euclideanNorm x - 2) 0 ^ 2 / (8 * t))) := by
  set ρ := max (euclideanNorm x - 2) 0
  set c := 2 ^ ((d : ℝ) / 2) * Real.exp (-(ρ ^ 2 / (8 * t)))
  have hpt : ∀ y, euclideanNorm (fun k => cutoffHeatVecTest t x j k y) ≤
      c * euclideanHeatKernel (2 * t) (y - x) := fun y => by
    have e : (fun k => cutoffHeatVecTest t x j k y) =
        (Pi.single j (cutoffHeatTest t x y) : Vec d) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [cutoffHeatVecTest]
      · simp [cutoffHeatVecTest, hk]
    rw [e, euclideanNorm_pi_single, cutoffHeatTest_apply, abs_mul,
      abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _),
      abs_of_nonneg (euclideanCutoff_nonneg 1 y)]
    by_cases hy : 2 ≤ euclideanNorm y
    · rw [euclideanCutoff_eq_zero one_pos (by linarith), zero_mul]
      exact mul_nonneg (by positivity) (euclideanHeatKernel_nonneg (by positivity) _)
    · refine (mul_le_of_le_one_left (euclideanHeatKernel_nonneg ht.le _)
        (euclideanCutoff_le_one 1 y)).trans ((euclideanHeatKernel_le_two_rpow_mul ht _).trans ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by positivity)) (euclideanHeatKernel_nonneg (by positivity) _)
      -- `ρ ≤ |y − x|`
      have htri : euclideanNorm x ≤ euclideanNorm y + euclideanNorm (y - x) := by
        have h1 : euclideanSq x ≤ (euclideanNorm y + euclideanNorm (y - x)) ^ 2 := by
          have := euclideanNorm_add_le y (x - y)
          rw [add_sub_cancel] at this
          have hxy : euclideanNorm (x - y) = euclideanNorm (y - x) := by
            unfold euclideanNorm euclideanSq dot
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.sub_apply]
            ring
          rw [hxy] at this
          have hs := Real.sq_sqrt (euclideanSq_nonneg x)
          rw [euclideanNorm] at this
          nlinarith [Real.sqrt_nonneg (euclideanSq x)]
        have h0 : 0 ≤ euclideanNorm y + euclideanNorm (y - x) :=
          add_nonneg (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)
        rw [euclideanNorm]
        exact Real.sqrt_le_iff.2 ⟨h0, h1⟩
      have hm : ρ ^ 2 ≤ euclideanSq (y - x) := by
        have hn0 := euclideanNorm_nonneg (y - x)
        rw [show euclideanSq (y - x) = euclideanNorm (y - x) ^ 2 from
          (Real.sq_sqrt (euclideanSq_nonneg (y - x))).symm]
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hn0) 2
      rw [neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hm (by positivity))
  calc ∫ y, euclideanNorm (fun k => cutoffHeatVecTest t x j k y)
      ≤ ∫ y, c * euclideanHeatKernel (2 * t) (y - x) :=
        integral_mono_of_nonneg (ae_of_all _ fun y => euclideanNorm_nonneg _)
          ((integrable_euclideanHeatKernel_sub_right (by positivity) x).const_mul _)
          (ae_of_all _ hpt)
    _ = c := by rw [integral_const_mul, integral_euclideanHeatKernel_sub' (by positivity) x,
          mul_one]

section Annulus

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- **The `L²` bound on the annulus** (AKM 13481-13486): for a vector test `F` supported in the
Euclidean ball `B̄₂` and `r ≥ 4`, `‖(χ_{2r} − χ_r) P_ā F‖²_{L²} ≤ C r^{-d} ‖F‖₁²`, `C = C(d, ā)`. -/
theorem exists_integral_sq_annulus_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Fin d → NoiseTest d,
      (∀ k, tsupport (F k : Vec d → ℝ) ⊆ {y | euclideanNorm y ≤ 2}) → ∀ r : ℝ, ∀ hr : 4 ≤ r,
        ∫ z, ∑ i, (cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < 2 * r) F -
          cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < r) F) i z ^ 2 ≤
            C * (r ^ d)⁻¹ * (∫ y, euclideanNorm (fun k => F k y)) ^ 2 := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_abs_foldr_annulusGradient_le hd hsym ha (d := d) 0
  obtain ⟨_C₁, _hC₁, hS⟩ := exists_vecSmoothSobolevOneNorm_annulus_le hd hsym ha (d := d)
  refine ⟨d * C₀ ^ 2 * 8 ^ d, by positivity, fun F hF r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := by linarith
  set Fv : Vec d → Vec d := fun y k => F k y
  have hFv : ContDiff ℝ (⊤ : ℕ∞) Fv := contDiff_pi.2 fun k => (F k).contDiff
  have hFvc : HasCompactSupport Fv :=
    HasCompactSupport.intro (Finset.univ.isCompact_biUnion fun k _ =>
      (F k).hasCompactSupport.isCompact) fun y hy => funext fun k =>
        image_eq_zero_of_notMem_tsupport (f := (F k : Vec d → ℝ)) fun h =>
          hy (Set.mem_iUnion₂.2 ⟨k, Finset.mem_univ k, h⟩)
  have hF2 : ∀ y, Fv y ≠ 0 → euclideanNorm y ≤ 2 := fun y hy => by
    by_contra h
    apply hy
    funext k
    exact image_eq_zero_of_notMem_tsupport (f := (F k : Vec d → ℝ)) fun hk => h (hF k hk)
  set N : ℝ := ∫ y, euclideanNorm (Fv y)
  have hN : 0 ≤ N := integral_nonneg fun _ => PDE.vecEuclideanNorm_nonneg _
  set T := cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < 2 * r) F -
    cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < r) F
  have hsupp := (hS F hF r hr).1
  set b : ℝ := C₀ * (r ^ d)⁻¹ * N
  have hb : ∀ i z, |T i z| ≤ b := fun i z => by
    have h := hC₀ Fv hFv hFvc hF2 r hr i [] rfl z
    have e : (T i : Vec d → ℝ) z = (euclideanCutoff (2 * r) z - euclideanCutoff r z) *
        coordinateDerivative i (constantCoefficientPotential a Fv) z := by
      simp only [T, Pi.sub_apply, FunLike.coe_sub, cutoffProjection_apply]
      ring
    simp only [List.foldr_nil, CharP.cast_eq_zero, sub_zero] at h
    rw [e]
    refine h.trans_eq ?_
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast]
  set K : Set (Vec d) := Metric.closedBall 0 (4 * r)
  have hvol : volume.real K = (2 * (4 * r)) ^ d := by
    rw [measureReal_def, Real.volume_pi_closedBall _ (by linarith), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  have hint : Integrable (K.indicator fun _ => (d : ℝ) * b ^ 2) :=
    (integrableOn_const (by
      rw [Real.volume_pi_closedBall _ (by linarith)]
      exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_closedBall
  calc ∫ z, ∑ i, T i z ^ 2 ≤ ∫ z, K.indicator (fun _ => (d : ℝ) * b ^ 2) z := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) hint
          (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ K
        · rw [Set.indicator_of_mem hz]
          calc ∑ i, T i z ^ 2 ≤ ∑ _i : Fin d, b ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hb i z) 2
            _ = (d : ℝ) * b ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        · rw [Set.indicator_of_notMem hz]
          refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
          rw [image_eq_zero_of_notMem_tsupport fun h => hz (hsupp i h)]
          ring
    _ = (2 * (4 * r)) ^ d * ((d : ℝ) * b ^ 2) := by
        rw [integral_indicator_const _ measurableSet_closedBall, hvol, smul_eq_mul]
    _ = d * C₀ ^ 2 * 8 ^ d * (r ^ d)⁻¹ * N ^ 2 := by
        have hrd : (r ^ d : ℝ) ≠ 0 := by positivity
        simp only [b]
        field_simp
        ring

/-- **The maximum over the mesh** (AKM 13486-13497): there is `K(d, ā)` such that, for a vector
white noise `W` of covariance `Q` with `|Q| ≤ 1`, every `r ≥ 4`, `t ∈ (0, 1]` and direction `j`,
the maximum over the mesh `t r^{-d/2} ℤ^d` (ruling R3 item 4) of
`|W((χ_{2r} − χ_r) P_ā(χ Φ(t, · − z) e_j))|` is
`O₂(√8 K r^{-d/2} (log(1 + t^{-1}) + log r)^{1/2})`, and finite almost surely. -/
theorem exists_osBound_iSup_annulus_mesh :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {Q : Mat d}, Q.PosSemidef → matrixSize Q ≤ 1 → ∀ W : Ω → VecNoiseSample d, Measurable W →
      IsVectorWhiteNoiseLaw Q (P.map W) → ∀ (r : ℝ) (hr : 4 ≤ r) (t : ℝ), 0 < t → t ≤ 1 →
      ∀ j : Fin d,
        OsBound P (fun ω => ⨆ k : LatticeIndex d,
            |annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) (W ω)
              (cutoffHeatVecTest t ((t * r ^ (-(d : ℝ) / 2)) • latticeShift k) j)|) 2
          ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (K * (r ^ (-(d : ℝ) / 2) *
            Real.sqrt (Real.log (1 + t⁻¹) + Real.log r)))) ∧
        ∀ᵐ ω ∂P, BddAbove (range fun k : LatticeIndex d =>
          |annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) (W ω)
            (cutoffHeatVecTest t ((t * r ^ (-(d : ℝ) / 2)) • latticeShift k) j)|) := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_sq_annulus_le hd hsym ha (d := d)
  set B : ℝ := (d : ℝ) * d + d
  obtain ⟨K₀, hK₀, hK₀'⟩ := exists_osBound_iSup_mesh_of_tail hd (B := B) (by positivity)
  set c : ℝ := Real.sqrt ((C + 1) * 2 ^ d)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  refine ⟨K₀ * c, mul_pos hK₀ hc, ?_⟩
  intro Ω _ P _ Q hQ hQ1 W hW hlaw r hr t ht ht1 j
  have hr0 : (0 : ℝ) < r := by linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
  set ρr : ℝ := r ^ (-(d : ℝ) / 2)
  have hρr : 0 < ρr := Real.rpow_pos_of_pos hr0 _
  have hρr1 : ρr ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith)
  have hρr2 : ρr ^ 2 = (r ^ d)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast, ← Real.rpow_neg hr0.le]
    congr 1
    push_cast
    ring
  set δ : ℝ := t * ρr
  have hδ : 0 < δ := mul_pos ht hρr
  have hδ1 : δ ≤ 1 := by
    calc δ ≤ 1 * 1 := mul_le_mul ht1 hρr1 hρr.le zero_le_one
      _ = 1 := one_mul 1
  set L : ℝ := Real.log (1 + t⁻¹) + Real.log r
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hLt : Real.log 2 ≤ Real.log (1 + t⁻¹) := Real.log_le_log (by norm_num) (by
    have : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
    linarith)
  have hlr : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hL : 2 / 3 < L := by linarith
  have hδL : δ⁻¹ ^ d ≤ Real.exp (B * L) := by
    have h1 : δ⁻¹ ^ d = (t⁻¹) ^ d * (ρr⁻¹) ^ d := by
      simp only [δ]; rw [mul_inv, mul_pow]
    have h2 : (t⁻¹) ^ d ≤ Real.exp (d * Real.log (1 + t⁻¹)) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h3 : (ρr⁻¹) ^ d ≤ Real.exp ((d : ℝ) * d * Real.log r) := by
      have e : (ρr⁻¹) ^ d = Real.exp ((d : ℝ) * d / 2 * Real.log r) := by
        rw [← Real.rpow_natCast, Real.inv_rpow hρr.le, ← Real.rpow_mul hr0.le, ← Real.rpow_neg_one,
          ← Real.rpow_mul hr0.le, Real.rpow_def_of_pos hr0]
        congr 1
        ring
      rw [e]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by
        have : (0 : ℝ) ≤ (d : ℝ) * d := by positivity
        linarith) hlr)
    rw [h1, show B * L = d * Real.log (1 + t⁻¹) + (d * d * Real.log r +
      ((d : ℝ) * Real.log r + (d : ℝ) * d * Real.log (1 + t⁻¹))) by simp only [B, L]; ring,
      Real.exp_add, Real.exp_add]
    have h4 : 1 ≤ Real.exp ((d : ℝ) * Real.log r + (d : ℝ) * d * Real.log (1 + t⁻¹)) :=
      Real.one_le_exp (add_nonneg (mul_nonneg (Nat.cast_nonneg d) hlr)
        (mul_nonneg (by positivity) ((Real.log_nonneg (by norm_num)).trans hLt)))
    calc (t⁻¹) ^ d * (ρr⁻¹) ^ d
        ≤ Real.exp (d * Real.log (1 + t⁻¹)) * (Real.exp ((d : ℝ) * d * Real.log r) * 1) := by
          rw [mul_one]
          exact mul_le_mul h2 h3 (by positivity) (by positivity)
      _ ≤ _ := by gcongr
  set F : Vec d → Ω → ℝ := fun z ω =>
    |annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) (W ω) (cutoffHeatVecTest t z j)|
  have hT : ∀ z (w : VecNoiseSample d),
      annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) w (cutoffHeatVecTest t z j) =
        vecPairing w (cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < 2 * r)
          (cutoffHeatVecTest t z j) - cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < r)
            (cutoffHeatVecTest t z j)) := fun z w => by
    rw [vecPairing_sub]
    rfl
  have hmeas : ∀ z, Measurable (F z) := fun z => by
    simp only [F, hT]
    exact ((measurable_vecPairing _).comp hW).abs
  set τ : ℝ := c * ρr
  have hτ : 0 < τ := mul_pos hc hρr
  have hFz : ∀ z, ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 ≤ 32 * (τ ^ 2 *
      Real.exp (-(max (euclideanNorm z - 2) 0 ^ 2 / (4 * t)))) ∧ OsBound P (F z) 2 σ := by
    intro z
    set ρ := max (euclideanNorm z - 2) 0
    set Bz : ℝ := τ * Real.exp (-(ρ ^ 2 / (8 * t)))
    have hBz : 0 < Bz := mul_pos hτ (Real.exp_pos _)
    have he : Real.exp (-(ρ ^ 2 / (8 * t))) ^ 2 = Real.exp (-(ρ ^ 2 / (4 * t))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
      ring
    refine ⟨(8 : ℝ) ^ (2 : ℝ)⁻¹ * (2 * Bz), by positivity, ?_, ?_⟩
    · have h8 : ((8 : ℝ) ^ (2 : ℝ)⁻¹) ^ 2 = 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      refine le_of_eq ?_
      rw [mul_pow, mul_pow, h8, mul_pow, he]
      ring
    · have hG : ∀ k, tsupport (cutoffHeatVecTest t z j k : Vec d → ℝ) ⊆
          {y | euclideanNorm y ≤ 2} := fun k => by
        refine closure_minimal (fun y hy => ?_)
          (isClosed_le continuous_euclideanNorm_on_vec continuous_const)
        by_contra h
        apply hy
        have h0 : euclideanCutoff 1 y = 0 :=
          euclideanCutoff_eq_zero one_pos (by
            have h' : 2 < euclideanNorm y := lt_of_not_ge h
            linarith)
        by_cases hk : k = j
        · subst hk
          simp [cutoffHeatVecTest, cutoffHeatTest_apply, h0]
        · simp [cutoffHeatVecTest, hk]
      have hv := hC (cutoffHeatVecTest t z j) hG r hr
      have hN := integral_euclideanNorm_cutoffHeatVecTest_le ht z j
      have hN0 : 0 ≤ ∫ y, euclideanNorm (fun k => cutoffHeatVecTest t z j k y) :=
        integral_nonneg fun _ => euclideanNorm_nonneg _
      have hos := osBound_abs_vecPairing_of_le hQ hlaw _ hBz (le_trans
        (mul_le_of_le_one_left (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
          sq_nonneg _) hQ1) (hv.trans ?_))
      · have h := hos.comp_of_measurePreserving ⟨hW, rfl⟩
        simpa only [F, hT] using h
      · -- `C r^{-d} ‖F‖₁² ≤ τ² e^{-ρ²/(4t)}`
        have hN2 : (∫ y, euclideanNorm (fun k => cutoffHeatVecTest t z j k y)) ^ 2 ≤
            2 ^ d * Real.exp (-(ρ ^ 2 / (4 * t))) := by
          refine (pow_le_pow_left₀ hN0 hN 2).trans_eq ?_
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), he,
            show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℕ) by push_cast; ring, Real.rpow_natCast]
        have hc2 : c ^ 2 = (C + 1) * 2 ^ d := Real.sq_sqrt (by positivity)
        calc C * (r ^ d)⁻¹ * (∫ y, euclideanNorm (fun k => cutoffHeatVecTest t z j k y)) ^ 2
            ≤ (C + 1) * (r ^ d)⁻¹ * (2 ^ d * Real.exp (-(ρ ^ 2 / (4 * t)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hN2
                (by positivity) (by positivity)
          _ = Bz ^ 2 := by
              simp only [Bz, τ]
              rw [mul_pow, mul_pow, hc2, hρr2, he]
              ring
  obtain ⟨h1, h2⟩ := hK₀' P F hmeas t τ δ L ht ht1 hτ hδ hδ1 hL hδL hFz
  refine ⟨?_, h2⟩
  have e : (8 : ℝ) ^ (2 : ℝ)⁻¹ * (K₀ * c * (ρr * Real.sqrt L)) =
      (8 : ℝ) ^ (2 : ℝ)⁻¹ * (K₀ * (τ * Real.sqrt L)) := by simp only [τ]; ring
  rw [e]
  exact h1

end Annulus

end QSH.WhiteNoise
