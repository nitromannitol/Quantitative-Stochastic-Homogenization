import QuantitativeStochasticHomogenization.Ch11.Sec01.Lemma111
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyTranslation
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition115
import QuantitativeStochasticHomogenization.Ch06.Sec01.HighContrastEnergyBounds
import QuantitativeStochasticHomogenization.AppC.VitaliCovering
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound

/-!
# The Caccioppoli inequality from `□ₙ₊₁` to `□ₙ`

Armstrong–Kuusi–Mourrat, Chapter 11, Section 11.3, proof of Lemma 11.7: the Caccioppoli
inequality, Lemma 11.1, from the triadic cube `□ₙ₊₁` to its central subcube `□ₙ`, in mean squares.
For `u, v ∈ L(□ₙ₊₁)` and every constant `c`,
`⨍_{□ₙ} |∇u - ∇v|² ≤ C 3^{-2n} ⨍_{□ₙ₊₁} (u - v - c)²`
(`exists_setAverage_euclideanSq_sub_le_of_isSolution`), with `C(d, Λ) < ∞`.

Lemma 11.1 is stated on Euclidean balls centered at the origin. A solution in `□ₙ₊₁` is a solution
in the ball `B_{3ⁿ}(z)` for every `z` in the closure of `□ₙ`; translating `L` by `z`, Lemma 11.1
bounds `∫_{B_{3ⁿ/2}(z)} |∇u - ∇v|²` by `C 3^{-2n} ∫_{B_{3ⁿ}(z)} (u - v - c)²`, the mean being
replaced by an arbitrary constant. The cube `□ₙ` is covered by `N^d` such small balls,
`N = ⌊√d⌋ + 1`, centered at the centers of the cells of a regular grid.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- Translation of the weak divergence to the translated open set. -/
private theorem hasWeakDivergence_comp_sub {U : Set (Vec d)} (hU : IsOpen U) (y : Vec d)
    {F : Vec d → Vec d} {h : Vec d → ℝ} (H : HasWeakDivergence U F h) :
    HasWeakDivergence {x | x - y ∈ U} (fun x => F (x - y)) (fun x => h (x - y)) := by
  obtain ⟨hF, hh, hibp⟩ := H
  refine ⟨fun i => locallyIntegrableOn_comp_sub_of_isOpen y hU (hF i),
    locallyIntegrableOn_comp_sub_of_isOpen y hU hh, fun ψ hψ => ?_⟩
  have hψ' : IsSpatialTest U (fun u => ψ (u - -y)) := by
    have h := hψ.comp_sub (-y)
    rwa [preimage_sub_neg_preimage_sub] at h
  have h1 := hibp _ hψ'
  simp only [IsSpatialTest.gradient_comp_sub ψ (-y)] at h1
  have e1 := setIntegral_preimage_sub y U (fun u => dot (F u) (gradient ψ (u - -y)))
  have e2 := setIntegral_preimage_sub y U (fun u => h u * ψ (u - -y))
  simp only [sub_neg_eq_add, sub_add_cancel] at e1 e2
  rw [e1, e2]
  simpa only [sub_neg_eq_add] using h1

/-- The set `{x | x + z ∈ B_ρ(z)}` is the ball `B_ρ(0)`. -/
private theorem preimage_add_ball_cube (z : Vec d) (ρ : ℝ) :
    {x : Vec d | x - -z ∈ ball z ρ} = ball 0 ρ := by
  ext x
  simp [ball]

/-- A solution in `B_ρ(z)` gives, after translation, a solution in `B_ρ(0)` of the translated
Lagrangian. -/
private theorem isSolution_translate_ball {L : Lagrangian d Λ K} {z : Vec d} {ρ : ℝ}
    {u : Vec d → ℝ} {g : Vec d → Vec d} (h : L.IsSolution (ball z ρ) u g) :
    (L.translate z).IsSolution (ball 0 ρ) (fun x => u (x + z)) (fun x => g (x + z)) := by
  obtain ⟨⟨hgrad, hloc⟩, hdiv⟩ := h
  have hopen : IsOpen (ball z ρ) := isOpen_ball_vitali z ρ
  have hgrad' := hgrad.comp_sub_of_isOpen (-z) hopen
  have hdiv' := hasWeakDivergence_comp_sub hopen (-z) hdiv
  rw [preimage_add_ball_cube] at hgrad' hdiv'
  simp only [sub_neg_eq_add] at hgrad' hdiv'
  refine ⟨⟨hgrad', fun V hV hVs => ?_⟩, hdiv'⟩
  have hV' : IsCompact ((fun x : Vec d => x + z) '' V) :=
    hV.image (continuous_id.add continuous_const)
  have hsub : (fun x : Vec d => x + z) '' V ⊆ ball z ρ := by
    rintro _ ⟨x, hx, rfl⟩
    have := hVs hx
    simpa [ball] using this
  obtain ⟨hu, hg⟩ := hloc _ hV' hsub
  have hVs' : V ⊆ {x | x + z ∈ (fun x : Vec d => x + z) '' V} := fun x hx => ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · have := memLp_comp_sub_restrict (-z) hu
    simp only [sub_neg_eq_add] at this
    exact this.mono_measure (Measure.restrict_mono hVs' le_rfl)
  · have := memLp_comp_sub_restrict (-z) hg
    simp only [sub_neg_eq_add] at this
    exact this.mono_measure (Measure.restrict_mono hVs' le_rfl)

/-- A solution in `U` is a solution in every subset of `U`. -/
private theorem isSolution_mono {L : Lagrangian d Λ K} {U V : Set (Vec d)} (hVU : V ⊆ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (h : L.IsSolution U u g) : L.IsSolution V u g :=
  ⟨⟨h.1.1.mono hVU, fun W hW hWV => h.1.2 W hW (hWV.trans hVU)⟩, h.2.mono' hVU⟩

/-- The integral over `B_r(0)` of a translate is the integral over `B_r(z)`. -/
private theorem setIntegral_ball_zero_add (z : Vec d) (r : ℝ) (F : Vec d → ℝ) :
    ∫ x in ball (0 : Vec d) r, F (x + z) = ∫ x in ball z r, F x := by
  have h := setIntegral_preimage_sub (-z) (ball z r) F
  rw [preimage_add_ball_cube] at h
  simpa only [sub_neg_eq_add] using h

/-- On a set of finite volume, the normalized `L²` norm is the `L²` norm of the normalized
measure. -/
private theorem volume_inv_rpow_mul_eLpNorm_eq {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    (f : Vec d → ℝ) :
    (volume U)⁻¹ ^ (1 / 2 : ℝ) * eLpNorm f 2 (volume.restrict U) =
      PDE.eLpMeanNormOn U 2 f := by
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hUt)]
  simp
  rfl

/-- Balls with the same center are monotone in the radius. -/
private theorem ball_subset_ball_center (z : Vec d) {r r' : ℝ} (h : r ≤ r') :
    ball z r ⊆ ball z r' := fun x hx =>
  lt_of_lt_of_le (show euclideanNorm (x - z) < r from hx) h

/-- **The Caccioppoli inequality on a ball** `B_ρ(z)`, for the square integral over `B_{ρ/2}(z)`
and an arbitrary constant in place of the mean. -/
private theorem exists_setIntegral_ball_le (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ) (L : Lagrangian d Λ K) (z : Vec d) (ρ : ℝ), 0 < ρ →
      ∀ (u v : Vec d → ℝ) (gu gv : Vec d → Vec d) (c : ℝ),
      L.IsSolution (ball z ρ) u gu → L.IsSolution (ball z ρ) v gv →
      MemLp (fun x => u x - v x) 2 (volume.restrict (ball z ρ)) →
      MemLp (fun x => gu x - gv x) 2 (volume.restrict (ball z ρ)) →
      ∫ x in ball z (ρ / 2), euclideanSq (gu x - gv x) ≤
        (C / ρ) ^ 2 * ∫ x in ball z ρ, (u x - v x - c) ^ 2 := by
  obtain ⟨C, hC, h11⟩ := lemma_11_1 (d := d) hΛ
  refine ⟨C, hC, fun K L z ρ hρ u v gu gv c hu hv hw hg => ?_⟩
  have hρ2 : 0 < ρ / 2 := by positivity
  have h := h11 K (L.translate z) ρ hρ _ _ _ _ (isSolution_translate_ball hu)
    (isSolution_translate_ball hv)
  have hw' : MemLp (fun x => u (x + z) - v (x + z)) 2 (volume.restrict (ball 0 ρ)) := by
    have := memLp_comp_sub_restrict (-z) hw
    rw [preimage_add_ball_cube] at this
    simpa only [sub_neg_eq_add] using this
  have hg' : MemLp (fun x => gu (x + z) - gv (x + z)) 2 (volume.restrict (ball 0 ρ)) := by
    have := memLp_comp_sub_restrict (-z) hg
    rw [preimage_add_ball_cube] at this
    simpa only [sub_neg_eq_add] using this
  have hg2 : MemLp (fun x => gu (x + z) - gv (x + z)) 2 (volume.restrict (ball 0 (ρ / 2))) :=
    hg'.mono_measure (Measure.restrict_mono (ball_subset_ball_center 0 (by linarith)) le_rfl)
  have hmem : MemLp (fun x => u (x + z) - v (x + z) -
      ⨍ y in ball 0 ρ, (u (y + z) - v (y + z))) 2 (volume.restrict (ball 0 ρ)) :=
    hw'.sub (memLp_const _)
  rw [volume_inv_rpow_mul_eLpNorm_eq (volume_ball_ne_top hρ2),
    volume_inv_rpow_mul_eLpNorm_eq (volume_ball_ne_top hρ)] at h
  rw [eLpMeanNormOn_two_euclideanNorm_eq_vectorRms (volume_ball_ne_zero hρ2) hg2,
    eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero hρ) hmem,
    ← ENNReal.ofReal_mul (by positivity)] at h
  replace h := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (div_nonneg hC.le hρ.le) (Real.sqrt_nonneg _))).1 h
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [mul_pow,
    Real.sq_sqrt (average_nonneg fun x => by exact PDE.vecNormSq_nonneg _),
    Real.sq_sqrt (average_nonneg fun x => sq_nonneg _)] at hsq
  have hmin : ⨍ x in ball (0 : Vec d) ρ, (u (x + z) - v (x + z) -
      ⨍ y in ball 0 ρ, (u (y + z) - v (y + z))) ^ 2 ≤
      ⨍ x in ball (0 : Vec d) ρ, (u (x + z) - v (x + z) - c) ^ 2 :=
    setAverage_sq_sub_setAverage_le (volume_ball_ne_zero hρ) (volume_ball_ne_top hρ) hw' c
  have h2 := hsq.trans (mul_le_mul_of_nonneg_left hmin (by positivity))
  have ha : 0 < volume.real (ball (0 : Vec d) (ρ / 2)) :=
    ENNReal.toReal_pos (volume_ball_ne_zero hρ2) (volume_ball_ne_top hρ2)
  have hab : volume.real (ball (0 : Vec d) (ρ / 2)) ≤ volume.real (ball (0 : Vec d) ρ) :=
    measureReal_mono (ball_subset_ball_center 0 (by linarith)) (volume_ball_ne_top hρ)
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul] at h2
  rw [← setIntegral_ball_zero_add z (ρ / 2) (fun x => euclideanSq (gu x - gv x)),
    ← setIntegral_ball_zero_add z ρ (fun x => (u x - v x - c) ^ 2)]
  have hB : 0 ≤ ∫ x in ball (0 : Vec d) ρ, (u (x + z) - v (x + z) - c) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_left h2 ha.le
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at h3
  refine h3.trans ?_
  have hb : 0 < volume.real (ball (0 : Vec d) ρ) := ha.trans_le hab
  have hr : volume.real (ball (0 : Vec d) (ρ / 2)) *
      (volume.real (ball (0 : Vec d) ρ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hb]
    exact hab
  calc _ = (C / ρ) ^ 2 * (∫ x in ball (0 : Vec d) ρ, (u (x + z) - v (x + z) - c) ^ 2) *
        (volume.real (ball (0 : Vec d) (ρ / 2)) * (volume.real (ball (0 : Vec d) ρ))⁻¹) := by
        ring
    _ ≤ (C / ρ) ^ 2 * (∫ x in ball (0 : Vec d) ρ, (u (x + z) - v (x + z) - c) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hr (mul_nonneg (by positivity) hB)
    _ = _ := mul_one _

/-- The cube `□ₙ` is contained in `□ₙ₊₁`. -/
private theorem triadicCube_subset_succ (n : ℕ) : triadicCube d n ⊆ triadicCube d (n + 1) := by
  intro x hx
  rw [mem_triadicCube_iff] at hx ⊢
  intro i
  have h3 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [hx i]

/-- The ball of radius `3ⁿ` around a point of the closed cube `□̄ₙ` lies in `□ₙ₊₁`. -/
private theorem ball_subset_triadicCube_succ {n : ℕ} {z : Vec d}
    (hz : ∀ i, |z i| ≤ (3 : ℝ) ^ n / 2) :
    ball z ((3 : ℝ) ^ n) ⊆ triadicCube d (n + 1) := by
  intro x hx
  rw [mem_triadicCube_iff]
  intro i
  have h1 : |x i - z i| ≤ euclideanNorm (x - z) := abs_apply_le_euclideanNorm (x - z) i
  have h2 : euclideanNorm (x - z) < (3 : ℝ) ^ n := hx
  have h3 : |x i| ≤ |x i - z i| + |z i| := by
    simpa using abs_add_le (x i - z i) (z i)
  have h4 : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by ring
  linarith [hz i]

/-- **A cover of `□ₙ` by `(⌊√d⌋ + 1)^d` balls** of radius `3ⁿ / 2` centered at points of the closed
cube `□̄ₙ`: the centers of the cells of a regular grid. -/
private theorem exists_grid_cover (n : ℕ) :
    ∃ z : (Fin d → Fin (Nat.sqrt d + 1)) → Vec d, (∀ k i, |z k i| ≤ (3 : ℝ) ^ n / 2) ∧
      ∀ x ∈ triadicCube d n, ∃ k, x ∈ ball (z k) ((3 : ℝ) ^ n / 2) := by
  set N : ℕ := Nat.sqrt d + 1 with hNdef
  have hN : (0 : ℝ) < N := by positivity
  have hdN : (d : ℝ) < (N : ℝ) ^ 2 := by
    have := Nat.lt_succ_sqrt' d
    exact_mod_cast this
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  refine ⟨fun k i => (3 : ℝ) ^ n * (((k i : ℕ) + 1 / 2) / N - 1 / 2), fun k i => ?_, ?_⟩
  · have hk : ((k i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (k i).isLt
    have hk0 : (0 : ℝ) ≤ ((k i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((k i : ℕ) + 1 / 2 : ℝ) / N ≤ 1 := by
      rw [div_le_one hN]
      linarith
    have h2 : 0 ≤ ((k i : ℕ) + 1 / 2 : ℝ) / N := by positivity
    have h5 : |((k i : ℕ) + 1 / 2 : ℝ) / N - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos h3]
    calc _ ≤ (3 : ℝ) ^ n * (1 / 2) := mul_le_mul_of_nonneg_left h5 h3.le
      _ = _ := by ring
  · intro x hx
    rw [mem_triadicCube_iff] at hx
    obtain ⟨t, ht⟩ : ∃ t : Fin d → ℝ, ∀ i, t i = (x i / (3 : ℝ) ^ n + 1 / 2) * N :=
      ⟨_, fun _ => rfl⟩
    have hq : ∀ i, |x i / (3 : ℝ) ^ n| < 1 / 2 := fun i => by
      rw [abs_div, abs_of_pos h3, div_lt_iff₀ h3]
      linarith [hx i]
    have ht0 : ∀ i, 0 ≤ t i := fun i => by
      rw [ht]
      exact mul_nonneg (by linarith [(abs_lt.1 (hq i)).1]) hN.le
    have htN : ∀ i, t i < N := fun i => by
      rw [ht]
      nlinarith [(abs_lt.1 (hq i)).2]
    refine ⟨fun i => ⟨⌊t i⌋₊, (Nat.floor_lt (ht0 i)).2 (htN i)⟩, ?_⟩
    have hcoord : ∀ i, |x i - (3 : ℝ) ^ n * (((⌊t i⌋₊ : ℕ) + 1 / 2) / N - 1 / 2)| ≤
        (3 : ℝ) ^ n / (2 * N) := fun i => by
      have e : x i - (3 : ℝ) ^ n * (((⌊t i⌋₊ : ℕ) + 1 / 2) / N - 1 / 2) =
          (3 : ℝ) ^ n / N * (t i - (⌊t i⌋₊ : ℕ) - 1 / 2) := by
        rw [ht]
        field_simp
        ring
      have hfl1 := Nat.floor_le (ht0 i)
      have hfl2 := Nat.lt_floor_add_one (t i)
      have h6 : |t i - (⌊t i⌋₊ : ℕ) - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith
      rw [e, abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ (3 : ℝ) ^ n / N * (1 / 2) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by field_simp
    show euclideanNorm (x - _) < (3 : ℝ) ^ n / 2
    rw [euclideanNorm, Real.sqrt_lt' (by positivity)]
    have hM : (3 : ℝ) ^ n / (2 * N) * N = (3 : ℝ) ^ n / 2 := by field_simp
    calc euclideanSq _ = ∑ i, (x i - (3 : ℝ) ^ n * (((⌊t i⌋₊ : ℕ) + 1 / 2) / N - 1 / 2)) ^ 2 := by
          simp [euclideanSq, dot, sq]
      _ ≤ ∑ _i : Fin d, ((3 : ℝ) ^ n / (2 * N)) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = d * ((3 : ℝ) ^ n / (2 * N)) ^ 2 := by simp
      _ < (N : ℝ) ^ 2 * ((3 : ℝ) ^ n / (2 * N)) ^ 2 :=
          mul_lt_mul_of_pos_right hdN (by positivity)
      _ = ((3 : ℝ) ^ n / 2) ^ 2 := by rw [← hM]; ring

/-- **The Caccioppoli inequality (Lemma 11.1) on triadic cubes**: there is `C(d, Λ) < ∞` such that,
for `u, v ∈ L(□ₙ₊₁)` and every constant `c`,
`⨍_{□ₙ} |∇u - ∇v|² ≤ C 3^{-2n} ⨍_{□ₙ₊₁} (u - v - c)²`. -/
theorem exists_setAverage_euclideanSq_sub_le_of_isSolution {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℝ) (L : Lagrangian d Λ K) (n : ℕ) (u v : Vec d → ℝ)
      (gu gv : Vec d → Vec d) (c : ℝ),
      H1 (triadicCube d (n + 1)) u gu → H1 (triadicCube d (n + 1)) v gv →
      L.IsSolution (triadicCube d (n + 1)) u gu → L.IsSolution (triadicCube d (n + 1)) v gv →
      ⨍ x in triadicCube d n, euclideanSq (gu x - gv x) ≤
        C * (((3 : ℝ) ^ n) ^ 2)⁻¹ * ⨍ x in triadicCube d (n + 1), (u x - v x - c) ^ 2 := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_setIntegral_ball_le (d := d) hΛ
  refine ⟨C₁ ^ 2 * ((Nat.sqrt d + 1 : ℕ) : ℝ) ^ d * 3 ^ d, by positivity, ?_⟩
  intro K L n u v gu gv c hus hvs hLu hLv
  obtain ⟨z, hz, hcov⟩ := exists_grid_cover (d := d) n
  have hρ0 : 0 < (3 : ℝ) ^ n := by positivity
  have hgm : MemLp (fun x => gu x - gv x) 2 (volume.restrict (triadicCube d (n + 1))) :=
    hus.2.1.sub hvs.2.1
  have hum : MemLp (fun x => u x - v x) 2 (volume.restrict (triadicCube d (n + 1))) :=
    hus.1.sub hvs.1
  have hFi : IntegrableOn (fun x => euclideanSq (gu x - gv x)) (triadicCube d (n + 1)) := by
    refine (memLp_two_euclideanNorm hgm).integrable_sq.congr
      (Filter.Eventually.of_forall fun x => ?_)
    exact Real.sq_sqrt (euclideanSq_nonneg_of_vec _)
  have : IsFiniteMeasure (volume.restrict (triadicCube d (n + 1))) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d (n + 1))
  have hQi : IntegrableOn (fun x => (u x - v x - c) ^ 2) (triadicCube d (n + 1)) :=
    (hum.sub (memLp_const c)).integrable_sq
  have hball : ∀ k, ball (z k) ((3 : ℝ) ^ n) ⊆ triadicCube d (n + 1) := fun k =>
    ball_subset_triadicCube_succ (hz k)
  have hk : ∀ k, ∫ x in ball (z k) ((3 : ℝ) ^ n / 2), euclideanSq (gu x - gv x) ≤
      (C₁ / (3 : ℝ) ^ n) ^ 2 * ∫ x in triadicCube d (n + 1), (u x - v x - c) ^ 2 := fun k => by
    refine (hloc K L (z k) _ hρ0 u v gu gv c (isSolution_mono (hball k) hLu)
      (isSolution_mono (hball k) hLv) (hum.mono_measure (Measure.restrict_mono (hball k) le_rfl))
      (hgm.mono_measure (Measure.restrict_mono (hball k) le_rfl))).trans ?_
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hQi
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall (hball k))) (by positivity)
  have hF0 : ∀ x, 0 ≤ euclideanSq (gu x - gv x) := fun x => euclideanSq_nonneg_of_vec _
  have hBi : ∀ k, IntegrableOn (fun x => euclideanSq (gu x - gv x))
      (ball (z k) ((3 : ℝ) ^ n / 2)) := fun k =>
    hFi.mono_set ((ball_subset_ball_center _ (by linarith)).trans (hball k))
  have hcube : ∫ x in triadicCube d n, euclideanSq (gu x - gv x) ≤
      ∑ k, ∫ x in ball (z k) ((3 : ℝ) ^ n / 2), euclideanSq (gu x - gv x) := by
    have hmeas : ∀ k, MeasurableSet (ball (z k) ((3 : ℝ) ^ n / 2)) := fun k =>
      (isOpen_ball_vitali _ _).measurableSet
    calc ∫ x in triadicCube d n, euclideanSq (gu x - gv x)
        = ∫ x, (triadicCube d n).indicator (fun x => euclideanSq (gu x - gv x)) x :=
          (integral_indicator (isOpen_triadicCube n).measurableSet).symm
      _ ≤ ∫ x, ∑ k, (ball (z k) ((3 : ℝ) ^ n / 2)).indicator
            (fun x => euclideanSq (gu x - gv x)) x := by
          refine integral_mono ((integrable_indicator_iff (isOpen_triadicCube n).measurableSet).2
            (hFi.mono_set (triadicCube_subset_succ n))) (integrable_finsetSum _ fun k _ =>
            (integrable_indicator_iff (hmeas k)).2 (hBi k)) fun x => ?_
          by_cases hx : x ∈ triadicCube d n
          · obtain ⟨k, hk⟩ := hcov x hx
            rw [indicator_of_mem hx]
            calc euclideanSq (gu x - gv x)
                = (ball (z k) ((3 : ℝ) ^ n / 2)).indicator
                    (fun x => euclideanSq (gu x - gv x)) x :=
                  (indicator_of_mem hk fun x => euclideanSq (gu x - gv x)).symm
              _ ≤ _ := Finset.single_le_sum (f := fun k => (ball (z k) ((3 : ℝ) ^ n / 2)).indicator
                    (fun x => euclideanSq (gu x - gv x)) x)
                    (fun k _ => indicator_nonneg (fun y _ => hF0 y) x) (Finset.mem_univ k)
          · rw [indicator_of_notMem hx]
            exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun y _ => hF0 y) x
      _ = ∑ k, ∫ x in ball (z k) ((3 : ℝ) ^ n / 2), euclideanSq (gu x - gv x) := by
          rw [integral_finsetSum _ fun k _ =>
            (integrable_indicator_iff (hmeas k)).2 (hBi k)]
          exact Finset.sum_congr rfl fun k _ => integral_indicator (hmeas k)
  have hsum : ∫ x in triadicCube d n, euclideanSq (gu x - gv x) ≤
      ((Nat.sqrt d + 1 : ℕ) : ℝ) ^ d * ((C₁ / (3 : ℝ) ^ n) ^ 2 *
        ∫ x in triadicCube d (n + 1), (u x - v x - c) ^ 2) := by
    refine hcube.trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k).trans ?_)
    simp
  have hJ : 0 ≤ ∫ x in triadicCube d (n + 1), (u x - v x - c) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, volumeReal_triadicCube,
    volumeReal_triadicCube]
  calc (((3 : ℝ) ^ n) ^ d)⁻¹ * ∫ x in triadicCube d n, euclideanSq (gu x - gv x)
      ≤ (((3 : ℝ) ^ n) ^ d)⁻¹ * (((Nat.sqrt d + 1 : ℕ) : ℝ) ^ d * ((C₁ / (3 : ℝ) ^ n) ^ 2 *
        ∫ x in triadicCube d (n + 1), (u x - v x - c) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
        rw [pow_succ (3 : ℝ) n, mul_pow]
        field_simp

end QSH
