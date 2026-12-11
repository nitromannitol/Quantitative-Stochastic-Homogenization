import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Increment
import QuantitativeStochasticHomogenization.Ch05.Sec02.SpatialGaussianSum

/-!
# Proposition 5.21, Step 1: the mesh and the maximum over the mesh

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21, Step 1 (AKM 13400-13418):
"We thus deduce that `sup_{x ∈ ℝ^d} |W(χ₄ P_ā(χ Φ(t, · - x)))| ≤
sup_{x ∈ t^{-d} ℤ^d} |W(χ₄ P_ā(χ Φ(t, · - x)))| + O₂(C)`. Arguing as in Step 2.a of the proof of
Proposition 5.14, one can check using (5.53) that the supremum on the right-hand side above is
bounded by `O₂(C t^{-d/4} log^{1/2}(1 + t^{-1}))`."

FORM (checked lc-chk3 2026-12-09T23:34Z): with (5.54) in the `C^N` form (`N = ⌊α⌋ + 2`,
`Proposition521Increment`), the mesh is `t^M ℤ^d`, `M = ⌈(d + N + 1)/2⌉`. The printed mesh
`t^{-d} ℤ^d` (13404) is read `t^d ℤ^d` (erratum E-5.21-mesh, approved lc-coord 04:55Z; spacing
`≤ t^{(d+1)/2}`); in the `C^N` form the mesh is `t^M ℤ^d`.

* `exists_abs_cutoffGradientField_cutoffHeat_le_mesh` (the first display): every `x` is within
  `t^M` of a mesh point, and by (5.54) the field moves by at most `C X t^{-(d+N+1)/2} t^M ≤ C X`;
* `exists_osBound_iSup_mesh` (the second display, Step 2.a with (5.53)): the maximum over the mesh
  `t^M ℤ^d` (any `M`) is `O₂(C t^{-d/4} log^{1/2}(1 + t^{-1}))`, and is finite almost surely. The
  union bound runs over all of `t^M ℤ^d`: the tail of the point `z` carries the Gaussian factor
  `exp(-(|z| - 2)₊²/(4t))` of (5.53), whose sum over the mesh is `≤ C t^{-dM}`
  (`summable_spatialGaussian_and_tsum_le`), and `t^{-dM} ≤ (1 + t^{-1})^{dM}` is absorbed by the
  level `log^{1/2}(1 + t^{-1})`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The mesh -/

/-- Every point is within `δ` (sup norm) of the mesh `δ ℤ^d`. -/
theorem exists_norm_sub_smul_latticeShift_le {δ : ℝ} (hδ : 0 < δ) (x : Vec d) :
    ∃ k : LatticeIndex d, ‖x - δ • latticeShift k‖ ≤ δ := by
  refine ⟨fun i => round (x i / δ), (pi_norm_le_iff_of_nonneg hδ.le).2 fun i => ?_⟩
  have h := abs_sub_round (x i / δ)
  have e : (x - δ • latticeShift fun i => round (x i / δ)) i = δ * (x i / δ - round (x i / δ)) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, latticeShift]
    field_simp
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
  nlinarith

/-- `e^{-(r-2)₊²} ≤ e · e^{-(r-1)₊²/4}`. -/
theorem exp_neg_sq_sub_two_le (r : ℝ) :
    Real.exp (-(max (r - 2) 0 ^ 2)) ≤ Real.exp 1 * Real.exp (-(1 / 4) * max (r - 1) 0 ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 ≤ max (r - 2) 0 ^ 2 := sq_nonneg _
  rcases le_or_gt r 1 with h | h
  · rw [max_eq_right (by linarith : r - 1 ≤ 0)]
    nlinarith
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ r - 1)]
  rcases le_or_gt 2 r with h2 | h2
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ r - 2)]
    nlinarith [sq_nonneg (r - 7 / 3)]
  · nlinarith

/-- **The Gaussian sum over the mesh**: `∑_{k ∈ ℤ^d} e^{-(|δk| - 2)₊²} ≤ C δ^{-d}` for
`δ ∈ (0, 1]`. -/
theorem exists_tsum_exp_neg_sq_mesh_le (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Summable (fun k : LatticeIndex d =>
        Real.exp (-(max (euclideanNorm (δ • latticeShift k) - 2) 0 ^ 2))) ∧
      ∑' k : LatticeIndex d, Real.exp (-(max (euclideanNorm (δ • latticeShift k) - 2) 0 ^ 2)) ≤
        C * δ⁻¹ ^ d := by
  set C₀ : ℝ := (2 * Real.exp (3 * ((1 / 4 : ℝ) / d)) /
    (2 * ((1 / 4 : ℝ) / d) * Real.exp (-(2 * ((1 / 4 : ℝ) / d))))) ^ d
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨Real.exp 1 * C₀ + 1, by positivity, fun δ hδ hδ₁ => ?_⟩
  obtain ⟨hs, hb⟩ := summable_spatialGaussian_and_tsum_le hd (by norm_num : (0 : ℝ) < 1 / 4)
    hδ hδ₁
  have hle : ∀ k : LatticeIndex d,
      Real.exp (-(max (euclideanNorm (δ • latticeShift k) - 2) 0 ^ 2)) ≤
        Real.exp 1 * Real.exp (-(1 / 4) * (max (‖δ • latticeShift k‖ - 1) 0) ^ 2) := by
    intro k
    refine le_trans ?_ (exp_neg_sq_sub_two_le _)
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hn := norm_le_euclideanNorm' (δ • latticeShift k)
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
  have hs' : Summable fun k : LatticeIndex d =>
      Real.exp 1 * Real.exp (-(1 / 4) * (max (‖δ • latticeShift k‖ - 1) 0) ^ 2) :=
    hs.mul_left _
  have hsum : Summable fun k : LatticeIndex d =>
      Real.exp (-(max (euclideanNorm (δ • latticeShift k) - 2) 0 ^ 2)) :=
    Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) hle hs'
  refine ⟨hsum, (hsum.tsum_le_tsum hle hs').trans ?_⟩
  rw [tsum_mul_left]
  calc Real.exp 1 * ∑' k : LatticeIndex d,
        Real.exp (-(1 / 4) * (max (‖δ • latticeShift k‖ - 1) 0) ^ 2)
      ≤ Real.exp 1 * (C₀ * δ⁻¹ ^ d) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ ≤ (Real.exp 1 * C₀ + 1) * δ⁻¹ ^ d := by
        have : 0 ≤ δ⁻¹ ^ d := by positivity
        nlinarith

section Mesh

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

/-- **The first display after (5.54)**, `C^N` form: with `N = ⌊α⌋ + 2` and
`M = ⌈(d + N + 1)/2⌉`, for every sample `W` and `X` as in (5.54) (the majorant on `B̄₈`), every
`t ∈ (0, 1]` and direction `j`, if the values on the mesh `t^M ℤ^d` are bounded, then
`|∇₄(χ Φ(t, · - x) e_j)| ≤ sup_{z ∈ t^M ℤ^d} |∇₄(χ Φ(t, · - z) e_j)| + C X` for every `x`. -/
theorem exists_abs_cutoffGradientField_cutoffHeat_le_mesh (α : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : VecNoiseSample d) (X : ℝ),
      (∀ f : Fin d → NoiseTest d, (∀ i, tsupport (f i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8}) →
        |vecPairing w f| ≤ X * (vecSmoothSobolevOneNorm α f).toReal) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ j : Fin d,
        BddAbove (range fun k : LatticeIndex d =>
          |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w (cutoffHeatVecTest t
            (t ^ ⌈((d : ℝ) + (⌊(α : ℝ)⌋₊ + 2 : ℕ) + 1) / 2⌉₊ • latticeShift k) j)|) →
        ∀ x : Vec d,
          |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w (cutoffHeatVecTest t x j)| ≤
            (⨆ k : LatticeIndex d,
              |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w (cutoffHeatVecTest t
                (t ^ ⌈((d : ℝ) + (⌊(α : ℝ)⌋₊ + 2 : ℕ) + 1) / 2⌉₊ • latticeShift k) j)|) +
              C * max X 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_cutoffGradientField_cutoffHeat_sub_le hd hsym ha (d := d) α
  refine ⟨C, hC0, fun w X hX t ht ht1 j hbdd x => ?_⟩
  set e : ℝ := -((d : ℝ) + (⌊(α : ℝ)⌋₊ + 2 : ℕ) + 1) / 2
  set M : ℕ := ⌈((d : ℝ) + (⌊(α : ℝ)⌋₊ + 2 : ℕ) + 1) / 2⌉₊
  set δ : ℝ := t ^ M
  have hδ : 0 < δ := pow_pos ht M
  obtain ⟨k, hk⟩ := exists_norm_sub_smul_latticeShift_le hδ x
  have hmesh : t ^ e * ‖δ • latticeShift k - x‖ ≤ 1 := by
    rw [norm_sub_rev]
    have hδe : δ ≤ t ^ (-e) := by
      change t ^ M ≤ t ^ (-e)
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge ht ht1 ?_
      have := Nat.le_ceil (((d : ℝ) + (⌊(α : ℝ)⌋₊ + 2 : ℕ) + 1) / 2)
      simp only [e]
      linarith
    calc t ^ e * ‖x - δ • latticeShift k‖ ≤ t ^ e * t ^ (-e) :=
          mul_le_mul_of_nonneg_left (hk.trans hδe) (Real.rpow_nonneg ht.le _)
      _ = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have hinc := hC w X hX t ht ht1 (δ • latticeShift k) x j
  have hle : |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w
      (cutoffHeatVecTest t (δ • latticeShift k) j)| ≤
        ⨆ k : LatticeIndex d, |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w
          (cutoffHeatVecTest t (δ • latticeShift k) j)| :=
    le_ciSup hbdd k
  have hX0 : 0 ≤ C * max X 0 := mul_nonneg hC0 (le_max_right _ _)
  calc _ ≤ |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w
        (cutoffHeatVecTest t (δ • latticeShift k) j)| +
        |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w (cutoffHeatVecTest t x j) -
          cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w
            (cutoffHeatVecTest t (δ • latticeShift k) j)| := by
        have := abs_sub_abs_le_abs_sub
          (cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w (cutoffHeatVecTest t x j))
          (cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w
            (cutoffHeatVecTest t (δ • latticeShift k) j))
        linarith
    _ ≤ _ + C * max X 0 * (t ^ e * ‖δ • latticeShift k - x‖) := by linarith
    _ ≤ _ + C * max X 0 * 1 := by
        have := mul_le_mul_of_nonneg_left hmesh hX0
        linarith
    _ ≤ _ := by linarith

/-- **The maximum over the mesh** (Step 2.a of Proposition 5.14 with (5.53)): there is `K(d, M)`
such that, for a vector white noise `W` of covariance `Q` with `|Q| ≤ 1`, every `t ∈ (0, 1]` and
direction `j`, `sup_{z ∈ t^M ℤ^d} |∇₄(χ Φ(t, · - z) e_j)| ≤ O₂(K t^{-d/4} log^{1/2}(1 + t^{-1}))`
(the scale written `√8 K …`, as given by `osBound_of_tail`), and the values on the mesh are
bounded almost surely. -/
theorem exists_osBound_iSup_mesh (M : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {Q : Mat d}, Q.PosSemidef → matrixSize Q ≤ 1 → ∀ W : Ω → VecNoiseSample d, Measurable W →
      IsVectorWhiteNoiseLaw Q (P.map W) → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ j : Fin d,
        OsBound P (fun ω => ⨆ k : LatticeIndex d,
            |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) (W ω)
              (cutoffHeatVecTest t (t ^ M • latticeShift k) j)|) 2
          ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (K * (t ^ (-(d : ℝ) / 4) * Real.sqrt (Real.log (1 + t⁻¹))))) ∧
        ∀ᵐ ω ∂P, BddAbove (range fun k : LatticeIndex d =>
          |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) (W ω)
            (cutoffHeatVecTest t (t ^ M • latticeShift k) j)|) := by
  obtain ⟨Cg, hCg, hgs⟩ := exists_tsum_exp_neg_sq_mesh_le hd
  set c' : ℝ := max (Real.log (2 * Cg)) 0
  have hc' : 0 ≤ c' := le_max_right _ _
  set A : ℝ := M * d + 6 + 2 * (1 + c')
  have hA : 6 ≤ A := by have : (0 : ℝ) ≤ M * d := by positivity
                        linarith
  refine ⟨Real.sqrt (128 * A), Real.sqrt_pos.2 (by linarith), ?_⟩
  intro Ω _ P _ Q hQ hQ1 W hW hlaw t ht ht1 j
  set h4 : (0 : ℝ) < 4 := by norm_num
  set F : Vec d → Ω → ℝ := fun z ω =>
    |cutoffGradientField hd hsym ha h4 (W ω) (cutoffHeatVecTest t z j)|
  set δ : ℝ := t ^ M
  have hδ : 0 < δ := pow_pos ht M
  have hδ1 : δ ≤ 1 := pow_le_one₀ ht.le ht1
  set L : ℝ := Real.log (1 + t⁻¹) with hLdef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by
    have : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
    linarith)
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL : 2 / 3 < L := hlog2.trans_le hL2
  set T : ℝ := t ^ (-(d : ℝ) / 4)
  have hT : 0 < T := Real.rpow_pos_of_pos ht _
  have hT2 : T ^ 2 = t ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  set θ : ℝ := Real.sqrt (128 * A) * (T * Real.sqrt L)
  have hθ : 0 < θ := by
    have : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
    positivity
  have hθ2 : θ ^ 2 = 128 * A * T ^ 2 * L := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  have hmeas : ∀ z, Measurable (F z) := fun z =>
    ((measurable_vecPairing _).comp hW).abs
  -- the tail at one point, from (5.53)
  have hpt : ∀ z (s : ℝ), 1 ≤ s → P {ω | s * θ / 2 ≤ F z ω} ≤ ENNReal.ofReal
      (2 * Real.exp (-(s ^ 2 * A * L)) *
        Real.exp (-(max (euclideanNorm z - 2) 0 ^ 2))) := by
    intro z s hs
    set ρ := max (euclideanNorm z - 2) 0
    set V : ℝ := (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(ρ ^ 2 / (4 * t)))
    have hV : 0 < V := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
    set σ : ℝ := (8 : ℝ) ^ (2 : ℝ)⁻¹ * (2 * Real.sqrt V)
    have hσ : 0 < σ := by positivity
    have hσ2 : σ ^ 2 = 32 * V := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Real.sq_sqrt hV.le]
      norm_num
      ring
    have hos : OsBound P (F z) 2 σ := by
      have h53 := osBound_abs_cutoffGradientField_cutoffHeat hd hsym ha hQ hQ1 hlaw ht z j
      exact h53.comp_of_measurePreserving ⟨hW, rfl⟩
    set u : ℝ := s * θ / 2 / σ
    have hu : 0 ≤ u := by positivity
    have htail := hos.measureReal_ge_le hu
    have hsu : σ * u = s * θ / 2 := by simp only [u]; field_simp
    rw [hsu, Real.rpow_two] at htail
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    -- `s² A L + ρ² ≤ u²`
    have hVle : V ≤ t ^ (-(d : ℝ) / 2) * Real.exp (-(ρ ^ 2 / (4 * t))) := by
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht ?_ ?_) (Real.exp_pos _).le
      · nlinarith [Real.pi_gt_three]
      · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    set E : ℝ := Real.exp (ρ ^ 2 / (4 * t))
    have hE : 0 < E := Real.exp_pos _
    have hEinv : Real.exp (-(ρ ^ 2 / (4 * t))) = E⁻¹ := Real.exp_neg _
    have hE1 : 1 + ρ ^ 2 / 4 ≤ E := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have : ρ ^ 2 / 4 ≤ ρ ^ 2 / (4 * t) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      linarith
    have hu2 : u ^ 2 = s ^ 2 * θ ^ 2 / (4 * σ ^ 2) := by
      simp only [u]; rw [div_pow, div_pow, mul_pow]; ring
    have hT2' : 0 < T ^ 2 := by positivity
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
    rw [hu2, hσ2, hθ2, ← neg_add, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have hV' : V ≤ T ^ 2 * E⁻¹ := by rw [hT2, ← hEinv]; exact hVle
    have hpos : 0 ≤ s ^ 2 * A * L + ρ ^ 2 := by positivity
    calc (s ^ 2 * A * L + ρ ^ 2) * (4 * (32 * V))
        ≤ (s ^ 2 * A * L + ρ ^ 2) * (4 * (32 * (T ^ 2 * E⁻¹))) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = 128 * T ^ 2 * ((s ^ 2 * A * L + ρ ^ 2) * E⁻¹) := by ring
      _ ≤ 128 * T ^ 2 * (s ^ 2 * A * L) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← div_eq_mul_inv, div_le_iff₀ hE]; exact hkey
      _ = s ^ 2 * (128 * A * T ^ 2 * L) := by ring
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
          have hδd : δ⁻¹ ^ d ≤ Real.exp (M * d * L) := by
            have h1 : δ⁻¹ ^ d = (t⁻¹) ^ (M * d) := by
              simp only [δ]; rw [inv_pow, inv_pow, ← pow_mul]
            have h2 : (t⁻¹) ^ (M * d) ≤ (1 + t⁻¹) ^ (M * d) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
            have h3 : (1 + t⁻¹) ^ (M * d) = Real.exp (M * d * L) := by
              have hp : 0 < (1 + t⁻¹) ^ (M * d) := by positivity
              rw [← Real.exp_log hp, Real.log_pow, hLdef]
              push_cast; ring
            rw [h1]; exact h2.trans h3.le
          have h2C : 2 * Cg ≤ Real.exp c' := by
            rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * Cg)]
            exact Real.exp_le_exp.2 (le_max_left _ _)
          have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
          calc c * ∑' k, g k ≤ c * (Cg * δ⁻¹ ^ d) := mul_le_mul_of_nonneg_left hb (by positivity)
            _ = 2 * Cg * Real.exp (-(s ^ 2 * A * L)) * δ⁻¹ ^ d := by ring
            _ ≤ Real.exp c' * Real.exp (-(s ^ 2 * A * L)) * Real.exp (M * d * L) := by
                gcongr
            _ = Real.exp (c' - s ^ 2 * A * L + M * d * L) := by
                rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            _ ≤ Real.exp (-(s ^ 2)) := by
                refine Real.exp_le_exp.2 ?_
                have hMd : (0 : ℝ) ≤ M * d := by positivity
                -- `s² A L ≥ s² (M d) L + 2 s² (1 + c') L ≥ M d L + s² + c'`
                have h1 : M * d * L ≤ s ^ 2 * (M * d) * L := by
                  have := mul_le_mul_of_nonneg_right hs2 (by positivity : 0 ≤ M * d * L)
                  linarith
                have h2 : s ^ 2 + c' ≤ s ^ 2 * (2 * (1 + c')) * L := by
                  have hL1 : 1 ≤ 2 * L := by linarith
                  have ha : s ^ 2 * (1 + c') ≤ s ^ 2 * (1 + c') * (2 * L) :=
                    le_mul_of_one_le_right (by positivity) hL1
                  have hb : c' ≤ s ^ 2 * c' := le_mul_of_one_le_left hc' hs2
                  nlinarith
                have h3 : 0 ≤ s ^ 2 * 6 * L := by positivity
                have e : s ^ 2 * A * L = s ^ 2 * (M * d) * L + s ^ 2 * 6 * L +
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

end Mesh

end QSH.WhiteNoise
