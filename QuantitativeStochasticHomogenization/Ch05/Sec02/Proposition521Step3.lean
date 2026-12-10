import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Green
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521CellMajorant

/-!
# Proposition 5.21, Step 3: the test norms on the annulus with the radius explicit

Armstrong–Kuusi–Mourrat, proof of Proposition 5.21, Step 3 (AKM 13456-13497). The increment
`(χ_{2r} − χ_r)∇(u_{x,t} − u_{y,t})` is measured in `W^{d,1}` on the annulus `r ≤ |z| ≤ 4r`,
`r ≥ 4`, and the constant must not depend on `r`: the derivatives of order `k` are
`O(r^{−(d+k)})` there and the volume is `O(r^d)`.

The library's `exists_smoothSobolevOneNorm_le` hides the dependence on the support radius. At the
integral exponent `d` of (5.55) the test norm has no fractional part, and this file records:

* `smoothSobolevOneNorm_natCast_le_of_foldr_le`: `‖f‖_{W^{n,1}} ≤ (n + 1)^d (2R)^d B` for `f`
  supported in the cube `{‖x‖ ≤ R}` with all derivatives of order `≤ n` bounded by `B`;
* `exists_abs_foldr_annulusGradient_le`: the derivatives of order `m` of `(χ_{2r} − χ_r) ∂ᵢu` are
  `≤ C r^{−d−m} ‖F‖₁`;
* `exists_vecSmoothSobolevOneNorm_annulus_le`: `‖(χ_{2r} − χ_r) P_ā F‖_{W^{d,1}} ≤ C ‖F‖₁`;
* `exists_norm_iteratedFDeriv_euclideanCutoff_le`: `‖∇^m χ_r‖ ≤ C r^{−m}`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- **The `W^{n,1}` norm with the volume explicit.** For an integer exponent `n` and a test `f`
supported in the cube `{‖x‖ ≤ R}` whose coordinate derivatives of order `≤ n` are bounded by `B`,
`‖f‖_{W^{n,1}} ≤ (n + 1)^d (2R)^d B`. -/
theorem smoothSobolevOneNorm_natCast_le_of_foldr_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (f : NoiseTest d)
    (hfR : tsupport (f : Vec d → ℝ) ⊆ Metric.closedBall 0 R) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ l : List (Fin d), l.length ≤ n → ∀ x,
      |l.foldr coordinateDerivative (f : Vec d → ℝ) x| ≤ B) :
    smoothSobolevOneNorm (n : ℝ≥0) f ≤ ENNReal.ofReal ((n + 1) ^ d * ((2 * R) ^ d * B)) := by
  have hm : ⌊((n : ℝ≥0) : ℝ)⌋₊ = n := by simp
  have hβ : ((n : ℝ≥0) : ℝ) - (⌊((n : ℝ≥0) : ℝ)⌋₊ : ℝ) = 0 := by rw [hm]; simp
  set K : Set (Vec d) := Metric.closedBall 0 R
  have hKm : MeasurableSet K := measurableSet_closedBall
  have hvol : volume K = ENNReal.ofReal ((2 * R) ^ d) := by
    rw [Real.volume_pi_closedBall _ hR, Fintype.card_fin]
  have hf : ContDiff ℝ ∞ (f : Vec d → ℝ) := f.contDiff
  have hvan : ∀ (l : List (Fin d)) x, x ∉ K → l.foldr coordinateDerivative (f : Vec d → ℝ) x = 0 :=
    fun l x hx => image_eq_zero_of_notMem_tsupport fun h =>
      hx (hfR (tsupport_foldr_coordinateDerivative_subset _ l h))
  have hL1 : ∀ {m : ℕ} (w : Fin d → Fin (m + 1)), ∑ j, (w j).val ≤ n →
      eLpNorm (multiIndexDerivative w (f : Vec d → ℝ)) 1 volume ≤
        ENNReal.ofReal ((2 * R) ^ d * B) := by
    intro m w hw
    have hlen : (multiIndexList w).length ≤ n := by rw [length_multiIndexList]; exact hw
    rw [eLpNorm_one_eq_lintegral_enorm (by
      exact (foldr_coordinateDerivative_contDiff hf
        (multiIndexList w)).continuous.aestronglyMeasurable :
        AEStronglyMeasurable (multiIndexDerivative w (f : Vec d → ℝ)) volume)]
    calc ∫⁻ x, ‖multiIndexDerivative w (f : Vec d → ℝ) x‖ₑ
        ≤ ∫⁻ x, K.indicator (fun _ => ENNReal.ofReal B) x := lintegral_mono fun x => by
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx, ← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hfB (multiIndexList w) hlen x)
          · rw [Set.indicator_of_notMem hx]
            have : multiIndexDerivative w (f : Vec d → ℝ) x = 0 := hvan (multiIndexList w) x hx
            simp [this]
      _ = ENNReal.ofReal B * volume K := by rw [lintegral_indicator_const hKm]
      _ = ENNReal.ofReal ((2 * R) ^ d * B) := by
          rw [hvol, ← ENNReal.ofReal_mul hB, mul_comm]
  simp only [smoothSobolevOneNorm, hβ, ite_true, add_zero]
  calc _ ≤ ∑ _w : Fin d → Fin (⌊((n : ℝ≥0) : ℝ)⌋₊ + 1), ENNReal.ofReal ((2 * R) ^ d * B) := by
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · exact hL1 w (hw.trans hm.le)
        · exact zero_le
    _ = ENNReal.ofReal ((n + 1) ^ d * ((2 * R) ^ d * B)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, hm, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ d)]
        congr 1
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl

/-- **The derivatives of the cutoff `χ_r`**: `‖∇^m χ_r(x)‖ ≤ C r^{−m}` with `C = C(m, d)`. -/
theorem exists_norm_iteratedFDeriv_euclideanCutoff_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ x : Vec d,
      ‖iteratedFDeriv ℝ m (euclideanCutoff (d := d) r) x‖ ≤ C * r⁻¹ ^ m := by
  set E : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((EuclideanSpace.equiv (Fin d) ℝ).symm : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hb : ContDiff ℝ ∞ (euclideanCutoffBump d) := (euclideanCutoffBump d).contDiff
  obtain ⟨M, hM⟩ := ((hb.continuous_iteratedFDeriv (m := m) (by simp)).norm
    ).bounded_above_of_compact_support
    ((euclideanCutoffBump d).hasCompactSupport.iteratedFDeriv m).norm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * ‖E‖ ^ m, by positivity, fun r hr x => ?_⟩
  set L : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d) := r⁻¹ • E
  have hfun : euclideanCutoff (d := d) r = (euclideanCutoffBump d) ∘ L := by
    funext y
    simp [euclideanCutoff, L, E, map_smul]
  rw [hfun, L.iteratedFDeriv_comp_right hb x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ r⁻¹ * ‖E‖ := by
    refine (norm_smul_le r⁻¹ E).trans_eq ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖iteratedFDeriv ℝ m (euclideanCutoffBump d) (L x)‖ * ‖L‖ ^ m
      ≤ M * (r⁻¹ * ‖E‖) ^ m := by
        have := hM (L x)
        rw [norm_norm] at this
        exact mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) hL m) (by positivity) hM0
    _ = M * ‖E‖ ^ m * r⁻¹ ^ m := by ring

section Annulus

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- **The derivatives of `(χ_{2r} − χ_r) ∂ᵢu` on the annulus** (AKM 13462-13470 with the
cutoff): for `F` supported in `B₂`, `u = u_F` and `r ≥ 4`, every coordinate derivative of order `m`
of `(χ_{2r} − χ_r) ∂ᵢu` is at most `C r^{−d−m} ‖F‖₁`, `C = C(m, d, ā)`. -/
theorem exists_abs_foldr_annulusGradient_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      (∀ y, F y ≠ 0 → euclideanNorm y ≤ 2) → ∀ r : ℝ, 4 ≤ r → ∀ (i : Fin d) (l : List (Fin d)),
        l.length = m → ∀ z : Vec d,
          |l.foldr coordinateDerivative (fun z => (euclideanCutoff (2 * r) z -
            euclideanCutoff r z) * coordinateDerivative i (constantCoefficientPotential a F) z) z| ≤
            C * r ^ (-(d : ℝ) - m) * ∫ y, euclideanNorm (F y) := by
  choose Cχ hCχ0 hCχ using fun k : ℕ => exists_norm_iteratedFDeriv_euclideanCutoff_le (d := d) k
  choose CG hCG0 hCG using fun l' : List (Fin d) =>
    exists_abs_foldr_constantCoefficientPotential_le hd hsym ha l'
  set S : Finset (List (Fin d)) := (List.finite_length_le (Fin d) (m + 1)).toFinset
  set G : ℝ := ∑ l' ∈ S, CG l'
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun l' _ => hCG0 l'
  have hGle : ∀ l' : List (Fin d), l'.length ≤ m + 1 → CG l' ≤ G := fun l' hl' =>
    Finset.single_le_sum (f := CG) (fun l' _ => hCG0 l')
      ((List.finite_length_le (Fin d) (m + 1)).mem_toFinset.2 hl')
  refine ⟨∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (2 * Cχ k) * ((d : ℝ) ^ (m - k) * G),
    Finset.sum_nonneg fun k _ => by have := hCχ0 k; positivity,
    fun F hF hFc hF2 r hr i l hl z => ?_⟩
  have hr0 : 0 < r := by linarith
  set u := constantCoefficientPotential a F
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_constantCoefficientPotential hd hsym ha hF hFc
  have hdu : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i u) := by
    simpa using foldr_coordinateDerivative_contDiff hu [i]
  have hχ : ∀ ρ : ℝ, ContDiff ℝ (⊤ : ℕ∞) (euclideanCutoff (d := d) ρ) := contDiff_euclideanCutoff
  set g : Vec d → ℝ := fun z => (euclideanCutoff (2 * r) z - euclideanCutoff r z) *
    coordinateDerivative i u z
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := ((hχ _).sub (hχ _)).mul hdu
  set N : ℝ := ∫ y, euclideanNorm (F y)
  have hN : 0 ≤ N := integral_nonneg fun _ => PDE.vecEuclideanNorm_nonneg _
  refine (abs_foldr_le_norm_iteratedFDeriv l hg z).trans ?_
  rw [hl]
  by_cases hz : euclideanNorm z < r
  · -- inside `B_r` both cutoffs are `1`: `g` vanishes near `z`
    have hev : g =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_euclideanNorm_on_vec continuous_const).mem_nhds hz]
        with z' hz'
      simp only [g, euclideanCutoff_eq_one hr0 (le_of_lt hz'),
        euclideanCutoff_eq_one (by linarith : (0 : ℝ) < 2 * r)
          (by linarith : euclideanNorm z' ≤ 2 * r), sub_self, zero_mul]
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
      norm_zero]
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (m + 1)) =>
      (by have := hCχ0 k; positivity :
        (0 : ℝ) ≤ (m.choose k : ℝ) * (2 * Cχ k) * ((d : ℝ) ^ (m - k) * G))
    positivity
  rw [not_lt] at hz
  have hzpos : 0 < euclideanNorm z := lt_of_lt_of_le hr0 hz
  -- the Green factor
  have hgreen : ∀ n ≤ m, ‖iteratedFDeriv ℝ n (coordinateDerivative i u) z‖ ≤
      (d : ℝ) ^ n * (G * r ^ (-(d : ℝ) - n) * N) := fun n hn => by
    refine norm_iteratedFDeriv_le_of_foldr_le n hdu z fun l' hl' => ?_
    have e : l'.foldr coordinateDerivative (coordinateDerivative i u) =
        (l' ++ [i]).foldr coordinateDerivative u := by
      rw [List.foldr_append]
      rfl
    rw [e]
    have hlen : (l' ++ [i]).length = n + 1 := by simp [hl']
    refine (hCG (l' ++ [i]) F hF.continuous hFc 2 two_pos hF2 z (by linarith)).trans ?_
    rw [hlen]
    have hexp : (1 : ℝ) - d - ((n + 1 : ℕ) : ℝ) = -(d : ℝ) - n := by push_cast; ring
    rw [hexp]
    have h1 : euclideanNorm z ^ (-(d : ℝ) - n) ≤ r ^ (-(d : ℝ) - n) :=
      Real.rpow_le_rpow_of_nonpos hr0 hz (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith)
    have h2 := hGle (l' ++ [i]) (by rw [hlen]; omega)
    have h3 : 0 ≤ euclideanNorm z ^ (-(d : ℝ) - n) := Real.rpow_nonneg hzpos.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 h3 hG0) hN
  -- the cutoff factor
  have hcut : ∀ k, ‖iteratedFDeriv ℝ k (fun z => euclideanCutoff (d := d) (2 * r) z -
      euclideanCutoff r z) z‖ ≤ 2 * Cχ k * r⁻¹ ^ k := fun k => by
    change ‖iteratedFDeriv ℝ k (euclideanCutoff (d := d) (2 * r) - euclideanCutoff r) z‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((hχ _).contDiffAt.of_le (by simp))
      ((hχ _).contDiffAt.of_le (by simp))]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hCχ k (2 * r) (by linarith) z
    have h2 := hCχ k r hr0 z
    have h3 : (2 * r)⁻¹ ^ k ≤ r⁻¹ ^ k := pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hr0 (by linarith)) k
    have h4 := mul_le_mul_of_nonneg_left h3 (hCχ0 k)
    linarith
  refine (norm_iteratedFDeriv_mul_le ((hχ _).sub (hχ _)) hdu z (by simp)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hpow : r⁻¹ ^ k * r ^ (-(d : ℝ) - ((m - k : ℕ) : ℝ)) = r ^ (-(d : ℝ) - m) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr0.le, ← Real.rpow_add hr0,
      Nat.cast_sub hkm]
    ring_nf
  have hc0 := hCχ0 k
  calc (m.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun z => euclideanCutoff (d := d) (2 * r) z -
        euclideanCutoff r z) z‖ * ‖iteratedFDeriv ℝ (m - k) (coordinateDerivative i u) z‖
      ≤ (m.choose k : ℝ) * (2 * Cχ k * r⁻¹ ^ k) *
          ((d : ℝ) ^ (m - k) * (G * r ^ (-(d : ℝ) - ((m - k : ℕ) : ℝ)) * N)) := by
        gcongr
        · exact hcut k
        · exact hgreen (m - k) (Nat.sub_le m k)
    _ = (m.choose k : ℝ) * (2 * Cχ k) * ((d : ℝ) ^ (m - k) * G) *
          (r⁻¹ ^ k * r ^ (-(d : ℝ) - ((m - k : ℕ) : ℝ))) * N := by ring
    _ = (m.choose k : ℝ) * (2 * Cχ k) * ((d : ℝ) ^ (m - k) * G) * r ^ (-(d : ℝ) - m) * N := by
        rw [hpow]

/-- **The `W^{d,1}` norm of the annulus increment** (AKM 13471-13476, "Combining this with
(5.55)"): for a vector test `F` supported in the Euclidean ball `B̄₂` and `r ≥ 4`,
`‖(χ_{2r} − χ_r) P_ā F‖_{W^{d,1}} ≤ C ‖F‖₁` with `C = C(d, ā)` independent of `r`; the test is
supported in `{‖z‖ ≤ 4r}`. -/
theorem exists_vecSmoothSobolevOneNorm_annulus_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Fin d → NoiseTest d,
      (∀ k, tsupport (F k : Vec d → ℝ) ⊆ {y | euclideanNorm y ≤ 2}) → ∀ r : ℝ, ∀ hr : 4 ≤ r,
        (∀ i, tsupport ((cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < 2 * r) F -
          cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < r) F) i : Vec d → ℝ) ⊆
            Metric.closedBall 0 (4 * r)) ∧
        vecSmoothSobolevOneNorm (d : ℝ≥0) (cutoffProjection hd hsym ha
          (by linarith : (0 : ℝ) < 2 * r) F - cutoffProjection hd hsym ha
            (by linarith : (0 : ℝ) < r) F) ≤
          ENNReal.ofReal (C * ∫ y, euclideanNorm (fun k => F k y)) := by
  choose Cm hCm0 hCm using fun m : ℕ => exists_abs_foldr_annulusGradient_le hd hsym ha (d := d) m
  set C' : ℝ := ∑ m ∈ Finset.range (d + 1), Cm m
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun m _ => hCm0 m
  refine ⟨d * (((d : ℝ) + 1) ^ d * ((8 : ℝ) ^ d * C')), by positivity, fun F hF r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := by linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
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
  set u := constantCoefficientPotential a Fv
  set T := cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < 2 * r) F -
    cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < r) F
  have hT : ∀ i, (T i : Vec d → ℝ) = fun z => (euclideanCutoff (2 * r) z - euclideanCutoff r z) *
      coordinateDerivative i u z := fun i => by
    funext z
    simp only [T, Pi.sub_apply, FunLike.coe_sub, cutoffProjection_apply]
    ring
  have hsupp : ∀ i, tsupport (T i : Vec d → ℝ) ⊆ Metric.closedBall 0 (4 * r) := fun i => by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_euclideanNorm z).trans ?_
    by_contra h
    push Not at h
    apply hz
    rw [hT i]
    simp only [euclideanCutoff_eq_zero (by linarith : (0 : ℝ) < 2 * r)
        (by linarith : 2 * (2 * r) ≤ euclideanNorm z),
      euclideanCutoff_eq_zero hr0 (by linarith : 2 * r ≤ euclideanNorm z), sub_self, zero_mul]
  refine ⟨hsupp, ?_⟩
  -- the derivative bound `B = C' r^{-d} ‖F‖₁` of every order `≤ d`
  set B : ℝ := C' * r ^ (-(d : ℝ)) * N
  have hB : 0 ≤ B := by positivity
  have hder : ∀ i (l : List (Fin d)), l.length ≤ d → ∀ z,
      |l.foldr coordinateDerivative (T i : Vec d → ℝ) z| ≤ B := fun i l hl z => by
    rw [hT i]
    refine (hCm l.length Fv hFv hFvc hF2 r hr i l rfl z).trans ?_
    have h1 : r ^ (-(d : ℝ) - l.length) ≤ r ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by
        have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
        linarith)
    have h2 : Cm l.length ≤ C' := Finset.single_le_sum (f := Cm) (fun m _ => hCm0 m)
      (Finset.mem_range.2 (by omega))
    have h3 : 0 ≤ r ^ (-(d : ℝ) - l.length) := Real.rpow_nonneg hr0.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 h3 hC'0) hN
  have hcomp : ∀ i, smoothSobolevOneNorm (d : ℝ≥0) (T i) ≤
      ENNReal.ofReal (((d : ℝ) + 1) ^ d * ((8 : ℝ) ^ d * C') * N) := fun i => by
    refine (smoothSobolevOneNorm_natCast_le_of_foldr_le d (by linarith) (T i) (hsupp i) hB
      (hder i)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hrr : r ^ d * r ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
    calc ((d : ℝ) + 1) ^ d * ((2 * (4 * r)) ^ d * B)
        = ((d : ℝ) + 1) ^ d * ((8 : ℝ) ^ d * C') * N * (r ^ d * r ^ (-(d : ℝ))) := by
          have h8 : (2 : ℝ) ^ d * 4 ^ d = 8 ^ d := by rw [← mul_pow]; norm_num
          simp only [B, mul_pow]
          rw [← h8]
          ring
      _ = _ := by rw [hrr, mul_one]
  calc vecSmoothSobolevOneNorm (d : ℝ≥0) T
      = ∑ i, smoothSobolevOneNorm (d : ℝ≥0) (T i) := rfl
    _ ≤ ∑ _i : Fin d, ENNReal.ofReal (((d : ℝ) + 1) ^ d * ((8 : ℝ) ^ d * C') * N) :=
        Finset.sum_le_sum fun i _ => hcomp i
    _ = ENNReal.ofReal (d * (((d : ℝ) + 1) ^ d * ((8 : ℝ) ^ d * C')) * N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        ring_nf

end Annulus

end QSH.WhiteNoise
