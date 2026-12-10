import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallSobolev
import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallSmooth
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma

/-!
# Lemma 3.30 for `e = e_i` and symmetric `ā`

Armstrong–Kuusi–Mourrat, Section 3.5, the proof of Lemma 3.30, assembled for the half balls
`E_R = B_R ∩ {x_i > 0}` and a symmetric `ā` with `Id ≤ ā ≤ Λ Id`: the smooth representative `v`
of `u` (`exists_contDiffOn_of_constant`); the tangential derivatives of order `n ≤ k + d` and their
gradients in `L²(E_{3R/4})` by the iteration (3.123) and the Caccioppoli estimate; all
derivatives of order `n` by the equation; and the pointwise bound at `x ∈ E_{R/2}` by the Sobolev
inequality on a box of side `ℓ = R/(8d)` inside `E_{3R/4}`:
`|∂_L v(x)| ≤ C R^{-k} ‖u‖_{L̲²(E_R)}` for every `L` of length `k`.
-/

open MeasureTheory Filter Set Topology
open scoped Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Volumes and normalized norms -/

theorem halfBall_eq_smul {t : ℝ} (ht : 0 < t) (r : ℝ) (i : Fin d) :
    ball (0 : Vec d) (t * r) ∩ {x | 0 < x i} = t • (ball (0 : Vec d) r ∩ {x | 0 < x i}) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  simp only [mem_inter_iff, mem_ofPred_eq, ball, sub_zero, Pi.smul_apply, smul_eq_mul]
  rw [euclideanNorm_smul_of_zero_le _ (inv_nonneg.2 ht.le)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, mul_pos (inv_pos.2 ht) h2⟩
    rw [inv_mul_lt_iff₀ ht]; exact h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [inv_mul_lt_iff₀ ht] at h1; exact h1
    · exact (pos_iff_pos_of_mul_pos (show 0 < t⁻¹ * x i from h2)).1 (inv_pos.2 ht)

theorem volume_halfBall_smul {t : ℝ} (ht : 0 < t) (r : ℝ) (i : Fin d) :
    volume (ball (0 : Vec d) (t * r) ∩ {x | 0 < x i}) =
      ENNReal.ofReal (t ^ d) * volume (ball (0 : Vec d) r ∩ {x | 0 < x i}) := by
  rw [halfBall_eq_smul ht, Measure.addHaar_smul, Module.finrank_fin_fun,
    abs_of_pos (pow_pos ht d)]

theorem volume_halfBall_pos {R : ℝ} (hR : 0 < R) (i : Fin d) :
    0 < volume (ball (0 : Vec d) R ∩ {x | 0 < x i}) := by
  refine (isOpen_halfBall R i).measure_pos volume ⟨(R / 2) • unitVector i, ?_, ?_⟩
  · show euclideanNorm ((R / 2) • unitVector i - 0) < R
    rw [sub_zero, euclideanNorm_smul_of_zero_le _ (by positivity), euclideanNorm_unitVector]
    linarith
  · show 0 < ((R / 2) • unitVector i) i
    simp [unitVector]
    positivity

theorem measureReal_halfBall_pos {R : ℝ} (hR : 0 < R) (i : Fin d) :
    0 < volume.real (ball (0 : Vec d) R ∩ {x | 0 < x i}) :=
  ENNReal.toReal_pos (volume_halfBall_pos hR i).ne' (volume_halfBall_lt_top hR i).ne

theorem measureReal_halfBall_le {R : ℝ} (hR : 0 < R) (i : Fin d) :
    volume.real (ball (0 : Vec d) R ∩ {x | 0 < x i}) ≤ (2 * R) ^ d := by
  have hsub : ball (0 : Vec d) R ∩ {x | 0 < x i} ⊆ Metric.ball 0 R := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right]
    have h : euclideanNorm (x - 0) < R := hx.1
    rw [sub_zero] at h
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_) h
    rw [Real.norm_eq_abs]
    exact abs_apply_le_euclideanNorm x j
  have h := measure_mono (μ := volume) hsub
  rw [Real.volume_pi_ball 0 hR, Fintype.card_fin] at h
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

/-- The normalized norm on a smaller set. -/
theorem scalarRms_le_of_subset {V W : Set (Vec d)} (hVW : V ⊆ W) (hWt : volume W < ⊤)
    (hV0 : 0 < volume.real V) {f : Vec d → ℝ} (hf : IntegrableOn (fun x => f x ^ 2) W) :
    scalarRms volume V f ≤
      Real.sqrt (volume.real W / volume.real V) * scalarRms volume W f := by
  unfold scalarRms
  have hW0 : 0 < volume.real W := lt_of_lt_of_le hV0 (measureReal_mono hVW hWt.ne)
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    ← Real.sqrt_mul (div_nonneg hW0.le hV0.le)]
  refine Real.sqrt_le_sqrt ?_
  have hle : ∫ x in V, f x ^ 2 ≤ ∫ x in W, f x ^ 2 :=
    setIntegral_mono_set hf (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall hVW)
  calc (volume.real V)⁻¹ * ∫ x in V, f x ^ 2 ≤ (volume.real V)⁻¹ * ∫ x in W, f x ^ 2 :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hV0.le)
    _ = volume.real W / volume.real V * ((volume.real W)⁻¹ * ∫ x in W, f x ^ 2) := by
        field_simp

/-- `∫_V |h| ≤ |V| ‖h‖_{L̲²(V)}`. -/
theorem setIntegral_abs_le_measureReal_mul_scalarRms {V : Set (Vec d)}
    (hV0 : 0 < volume.real V) (hVt : volume V < ⊤) {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict V)) :
    ∫ x in V, |h x| ≤ volume.real V * scalarRms volume V h := by
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVt.ne
  have h1 := abs_integral_mul_le_sqrt_mul_sqrt hh.abs (memLp_const (1 : ℝ))
  simp only [Pi.abs_apply, mul_one, one_pow, integral_const, smul_eq_mul, sq_abs] at h1
  rw [show (volume.restrict V).real univ = volume.real V by
    simp [Measure.real]] at h1
  have hI : 0 ≤ ∫ x in V, |h x| := setIntegral_nonneg_of_ae (Eventually.of_forall fun x =>
    abs_nonneg _)
  rw [abs_of_nonneg hI] at h1
  refine h1.trans (le_of_eq ?_)
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul, Real.sqrt_mul (inv_nonneg.2 hV0.le), Real.sqrt_inv]
  rw [← mul_assoc, ← div_eq_mul_inv, Real.div_sqrt, mul_comm]

/-! ## Entries of `ā` -/

theorem one_le_diag_of_bounds {A : Mat d} {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ)
    (i : Fin d) : 1 ≤ A i i := by
  have h := (hA (unitVector i)).1
  have e1 : euclideanSq (unitVector (d := d) i) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  have e2 : dot (unitVector i) (A.mulVec (unitVector i)) = A i i := by
    simp [dot, unitVector, Pi.single_apply, Matrix.mulVec, dotProduct]
  rwa [e1, e2] at h

theorem abs_entry_le_of_bounds {A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hAt : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) (l m : Fin d) : |A l m| ≤ Λ := by
  have h := euclideanNorm_mulVec_le_mul_of_bounds hΛ hAt hA (unitVector m)
  rw [euclideanNorm_unitVector, mul_one] at h
  have e : (A.mulVec (unitVector m)) l = A l m := by
    simp [unitVector, Pi.single_apply, Matrix.mulVec, dotProduct]
  rw [← e]
  exact (abs_apply_le_euclideanNorm _ l).trans h

/-! ## The bound -/

/-- **The pointwise bound from the `L²` bounds** (the Morrey step, AKM 7508, filled by the
Sobolev inequality on boxes): if every `∂_L v` of order at most `k + d` is in `L²(E_{3R/4})` with
`‖∂_L v‖_{L̲²(E_{3R/4})} ≤ M |L|`, then for `x ∈ E_{R/2}` and `|L| = k`,
`|∂_L v(x)| ≤ ∑_{S ⊆ \{1, …, d\}} ℓ^{|S| - d} (2R)^d M(|S| + k)` with `ℓ = R/(8d)`. -/
theorem abs_tangentialDeriv_le_box_sum (hd : 0 < d) {R : ℝ} (hR : 0 < R) (i : Fin d)
    {v : Vec d → ℝ} (hvs : ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 R ∩ {x | 0 < x i})) (k : ℕ)
    (M : ℕ → ℝ)
    (hall : ∀ L : List (Fin d), L.length ≤ k + d →
      MemLp (tangentialDeriv L v) 2 (volume.restrict (ball 0 (3 * R / 4) ∩ {x | 0 < x i})) ∧
        scalarRms volume (ball 0 (3 * R / 4) ∩ {x | 0 < x i}) (tangentialDeriv L v) ≤
          M L.length) :
    ∀ x ∈ ball 0 (R / 2) ∩ {x | 0 < x i}, ∀ L : List (Fin d), L.length = k →
      |tangentialDeriv L v x| ≤ ∑ S' ∈ (Finset.univ : Finset (Fin d)).powerset,
        (R / (8 * d))⁻¹ ^ (d - S'.card) * ((2 * R) ^ d * M (S'.card + k)) := by
  classical
  set E := ball (0 : Vec d) R ∩ {x | 0 < x i} with hEdef
  set V := ball (0 : Vec d) (3 * R / 4) ∩ {x | 0 < x i} with hVdef
  have hEo : IsOpen E := isOpen_halfBall R i
  have hVE : V ⊆ E := halfBall_subset (by linarith) i
  have hV0 : 0 < volume.real V := measureReal_halfBall_pos (by positivity) i
  have hVt : volume V < ⊤ := volume_halfBall_lt_top (by positivity) i
  have hfin : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVt.ne
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  intro x hx L hL
  set ℓ : ℝ := R / (8 * d) with hℓdef
  have hℓ : 0 < ℓ := by positivity
  set a : Vec d := fun j => if j = i then x i else x j - ℓ / 2 with hadef
  have hxQ : x ∈ box a ℓ := by
    intro j _
    by_cases hj : j = i
    · subst hj; simp [hadef, hℓ.le]
    · simp only [hadef, hj, ↓reduceIte, mem_Icc]; constructor <;> linarith
  have hQV : box a ℓ ⊆ V := by
    intro z hz
    have hcoord : ∀ j, |z j - x j| ≤ ℓ := by
      intro j
      have := hz j (mem_univ j)
      by_cases hj : j = i
      · subst hj; simp only [hadef, ↓reduceIte, mem_Icc] at this
        rw [abs_le]; constructor <;> linarith
      · simp only [hadef, hj, ↓reduceIte, mem_Icc] at this
        rw [abs_le]; constructor <;> linarith
    have hnorm : euclideanNorm (z - x) ≤ R / 8 := by
      unfold euclideanNorm
      rw [Real.sqrt_le_left (by positivity)]
      calc euclideanSq (z - x) = ∑ j, (z - x) j * (z - x) j := rfl
        _ ≤ ∑ _j : Fin d, ℓ ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [← sq, Pi.sub_apply, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
        _ = d * ℓ ^ 2 := by simp
        _ ≤ (R / 8) ^ 2 := by
            rw [hℓdef, div_pow, div_pow, mul_pow]
            field_simp
            nlinarith
    have hxn : euclideanNorm (x - 0) < R / 2 := hx.1
    rw [sub_zero] at hxn
    refine ⟨?_, ?_⟩
    · show euclideanNorm (z - 0) < 3 * R / 4
      rw [sub_zero]
      calc euclideanNorm z = euclideanNorm ((z - x) + x) := by rw [sub_add_cancel]
        _ ≤ euclideanNorm (z - x) + euclideanNorm x := euclideanNorm_add_le' _ _
        _ < 3 * R / 4 := by linarith
    · have := hz i (mem_univ i)
      simp only [hadef, ↓reduceIte, mem_Icc] at this
      exact lt_of_lt_of_le hx.2 this.1
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) (tangentialDeriv L v) E := contDiffOn_tangentialDeriv hEo hvs L
  refine (abs_le_box hEo hfs hℓ (hQV.trans hVE) hxQ).trans (Finset.sum_le_sum fun S' _ => ?_)
  set m := S'.card with hm
  have hmix : mixedDeriv S' (tangentialDeriv L v) = tangentialDeriv (S'.sort (· ≤ ·) ++ L) v := by
    unfold mixedDeriv; rw [tangentialDeriv_append]
  have hlen : (S'.sort (· ≤ ·) ++ L).length = m + k := by simp [hm, hL]
  have hmd : m ≤ d := by rw [hm]; simpa using Finset.card_le_univ S'
  obtain ⟨hmem, hbd⟩ := hall (S'.sort (· ≤ ·) ++ L) (by rw [hlen]; omega)
  rw [hlen] at hbd
  rw [hmix]
  have hI1 : ∫ y in box a ℓ, |tangentialDeriv (S'.sort (· ≤ ·) ++ L) v y| ≤
      ∫ y in V, |tangentialDeriv (S'.sort (· ≤ ·) ++ L) v y| :=
    setIntegral_mono_set (hmem.integrable one_le_two).abs
      (Eventually.of_forall fun y => abs_nonneg _) (Eventually.of_forall hQV)
  have hI2 := setIntegral_abs_le_measureReal_mul_scalarRms hV0 hVt hmem
  have hVle : volume.real V ≤ (2 * R) ^ d := measureReal_halfBall_le (by positivity) i |>.trans
    (pow_le_pow_left₀ (by positivity) (by linarith) d)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine hI1.trans (hI2.trans ?_)
  exact mul_le_mul hVle hbd (scalarRms_nonneg _ _) (by positivity)

/-- **Lemma 3.30 for `e = e_i` and symmetric `ā`**: there is `C(k, d, Λ)` such that every
`HalfBallZeroSolution` `(u, g)` on `E_R` has a representative `v` smooth in `E_R` with
`|∂_L v(x)| ≤ C R^{-k} ‖u‖_{L̲²(E_R)}` for `x ∈ E_{R/2}` and every list `L` of `k` directions. -/
theorem halfBall_derivative_bound (hd : 0 < d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Mat d), A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (i : Fin d) (R : ℝ), 0 < R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      HalfBallZeroSolution A i R u g →
      ∃ v : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 R ∩ {x | 0 < x i}) ∧
        (∀ᵐ x ∂(volume.restrict (ball 0 R ∩ {x | 0 < x i})), v x = u x) ∧
        ∀ x ∈ ball 0 (R / 2) ∩ {x | 0 < x i}, ∀ L : List (Fin d), L.length = k →
          |tangentialDeriv L v x| ≤
            C * (R ^ k)⁻¹ * scalarRms volume (ball 0 R ∩ {x | 0 < x i}) u := by
  classical
  set N : ℕ := k + d + 1 with hNdef
  obtain ⟨C1, hC1, hit⟩ := halfBall_tangential_iterate (d := d) hΛ N
  obtain ⟨C0, hC0, hcac⟩ := HalfBallZeroSolution.exists_caccioppoli (d := d) hΛ
  set Kc : ℝ := 1 + C1 + 4 * N * C0 with hKcdef
  have h4NC0 : 0 ≤ 4 * (N : ℝ) * C0 := by positivity
  have hKc1 : 1 ≤ Kc := by rw [hKcdef]; linarith
  set B : ℝ := 2 ^ d with hBdef
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  set c : ℝ := (d : ℝ) ^ 2 * Λ with hcdef
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc1 : 1 ≤ c := by rw [hcdef]; nlinarith [sq_nonneg ((d : ℝ) - 1)]
  set T : ℝ := (8 * d) ^ d * 2 ^ d * c ^ (d + k) * (B * Kc ^ (d + k)) with hTdef
  refine ⟨2 ^ d * T, by positivity, fun A hAt hA i R hR u g hsol => ?_⟩
  set E := ball (0 : Vec d) R ∩ {x | 0 < x i} with hEdef
  set V := ball (0 : Vec d) (3 * R / 4) ∩ {x | 0 < x i} with hVdef
  have hEo : IsOpen E := isOpen_halfBall R i
  have hVE : V ⊆ E := halfBall_subset (by linarith) i
  have hVm : MeasurableSet V := measurableSet_halfBall _ i
  have hV0 : 0 < volume.real V := measureReal_halfBall_pos (by positivity) i
  have hVt : volume V < ⊤ := volume_halfBall_lt_top (by positivity) i
  -- the smooth representative
  obtain ⟨hu, hg, hw, hdiv, hext⟩ := hsol
  obtain ⟨v, hvs, hvu⟩ := exists_contDiffOn_of_constant hd hAt (fun ξ => (hA ξ).1) hEo hu hg hw
    hdiv
  have hgv := ae_eq_gradient_of_contDiffOn hEo hw (hvu.mono fun x hx => hx.symm) hvs
  have hs : HalfBallZeroSolution A i R v (gradient v) :=
    HalfBallZeroSolution.congr_ae ⟨hu, hg, hw, hdiv, hext⟩ (hvu.mono fun x hx => hx.symm) hgv
  refine ⟨v, hvs, hvu, ?_⟩
  set nu := scalarRms volume E u with hnu
  have hnu0 : 0 ≤ nu := Real.sqrt_nonneg _
  have hnv : scalarRms volume E v = nu := scalarRms_congr_ae hvu
  set S : ℕ → ℝ := fun n => B * Kc ^ n * (R ^ n)⁻¹ * nu with hSdef
  have hS0 : ∀ n, 0 ≤ S n := fun n => by positivity
  have hN0 : (0 : ℝ) < N := by rw [hNdef]; positivity
  -- the gradients of the tangential derivatives on `E_{3R/4}`
  have htan' : ∀ n ≤ k + d, ∀ K : List (Fin d), i ∉ K → K.length + 1 = n → ∀ j,
      MemLp (tangentialDeriv (j :: K) v) 2 (volume.restrict V) ∧
        scalarRms volume V (tangentialDeriv (j :: K) v) ≤ S n := by
    intro n hn K hiK hlen j
    set m := K.length with hm
    have hmN : m < N := by omega
    have hmN' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hmN
    have hKt : ∀ k' ∈ K, k' ≠ i := fun k' hk' h => hiK (h ▸ hk')
    obtain ⟨hsolK, hbdK⟩ := hit A hAt hA i R hR v hvs hs K hmN.le hKt
    set r := R * (1 - (m : ℝ) / (4 * N)) with hr
    have hfrac : (m : ℝ) / (4 * N) + 1 / (4 * N) ≤ 1 / 4 := by
      rw [← add_div, div_le_iff₀ (by positivity)]; linarith
    have hr34 : 3 * R / 4 + R / (4 * N) ≤ r := by
      rw [hr]
      have : R * ((m : ℝ) / (4 * N)) + R * (1 / (4 * N)) ≤ R * (1 / 4) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hfrac hR.le
      have e : R / (4 * N) = R * (1 / (4 * N)) := by ring
      rw [e]; nlinarith
    have hRN : 0 < R / (4 * N) := by positivity
    have hrpos : 0 < r := by linarith
    have hrR : r ≤ R := by
      rw [hr]
      have : 0 ≤ (m : ℝ) / (4 * N) := by positivity
      nlinarith
    set σ := (3 * R / 4) / r with hσ
    have hσr : σ * r = 3 * R / 4 := by rw [hσ]; field_simp
    have hσ2 : 1 / 2 ≤ σ := by
      rw [hσ, le_div_iff₀ hrpos]; linarith
    have hσ1 : σ < 1 := by rw [hσ, div_lt_one hrpos]; linarith
    have hcK := hcac A hAt hA i r (tangentialDeriv K v) (gradient (tangentialDeriv K v)) hsolK
      r σ hrpos le_rfl hσ2 hσ1
    rw [hσr] at hcK
    have h1σ : R / (4 * N) ≤ (1 - σ) * r := by
      rw [sub_mul, one_mul, hσr]; linarith
    have hVr : V ⊆ ball 0 r ∩ {x | 0 < x i} := halfBall_subset (by linarith) i
    have hmem : ∀ j', MemLp (fun x => gradient (tangentialDeriv K v) x j') 2
        (volume.restrict V) := fun j' =>
      (hsolK.2.1 j').mono_measure (Measure.restrict_mono hVr le_rfl)
    refine ⟨hmem j, ?_⟩
    have hc := scalarRms_coord_le_vectorRms hmem j
    change scalarRms volume V (fun x => gradient (tangentialDeriv K v) x j) ≤ S n
    refine hc.trans (hcK.trans ?_)
    rw [hnv] at hbdK
    have hinv : ((1 - σ) * r)⁻¹ ≤ (R / (4 * N))⁻¹ := inv_anti₀ hRN h1σ
    calc C0 * ((1 - σ) * r)⁻¹ * scalarRms volume (ball 0 r ∩ {x | 0 < x i})
          (tangentialDeriv K v)
        ≤ C0 * (R / (4 * N))⁻¹ * (C1 ^ m * (R ^ m)⁻¹ * nu) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hinv hC0) hbdK
            (scalarRms_nonneg _ _) (by positivity)
      _ = (4 * N * C0) * C1 ^ m * (R ^ (m + 1))⁻¹ * nu := by
          rw [pow_succ]; field_simp
      _ ≤ Kc * Kc ^ m * (R ^ (m + 1))⁻¹ * nu := by
          have hk1 : 4 * N * C0 ≤ Kc := by rw [hKcdef]; linarith
          have hk2 : C1 ≤ Kc := by rw [hKcdef]; linarith
          have := mul_le_mul hk1 (pow_le_pow_left₀ hC1 hk2 m) (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hnu0
      _ ≤ S n := by
          subst hlen
          show Kc * Kc ^ m * (R ^ (m + 1))⁻¹ * nu ≤ B * Kc ^ (m + 1) * (R ^ (m + 1))⁻¹ * nu
          have hpos : 0 ≤ Kc * Kc ^ m * (R ^ (m + 1))⁻¹ * nu := by positivity
          calc Kc * Kc ^ m * (R ^ (m + 1))⁻¹ * nu = 1 * (Kc * Kc ^ m * (R ^ (m + 1))⁻¹ * nu) :=
                (one_mul _).symm
            _ ≤ B * (Kc * Kc ^ m * (R ^ (m + 1))⁻¹ * nu) := mul_le_mul_of_nonneg_right hB1 hpos
            _ = B * Kc ^ (m + 1) * (R ^ (m + 1))⁻¹ * nu := by rw [pow_succ]; ring
  -- the tangential derivatives on `E_{3R/4}`
  have htan : ∀ n ≤ k + d, ∀ K : List (Fin d), i ∉ K → K.length = n →
      MemLp (tangentialDeriv K v) 2 (volume.restrict V) ∧
        scalarRms volume V (tangentialDeriv K v) ≤ S n := by
    intro n hn K hiK hlen
    cases K with
    | nil =>
      subst hlen
      refine ⟨hs.1.mono_measure (Measure.restrict_mono hVE le_rfl), ?_⟩
      have hint : IntegrableOn (fun x => v x ^ 2) E := hs.1.integrable_sq
      have h := scalarRms_le_of_subset hVE (volume_halfBall_lt_top hR i) hV0 hint
      rw [hnv] at h
      have hratio : volume.real E / volume.real V = (4 / 3) ^ d := by
        have e := volume_halfBall_smul (show (0 : ℝ) < 4 / 3 by norm_num) (3 * R / 4) i
        rw [show (4 / 3 : ℝ) * (3 * R / 4) = R by ring] at e
        simp only [Measure.real]
        rw [e, ← hVdef, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        have hV0' : (volume V).toReal ≠ 0 := hV0.ne'
        field_simp
      rw [hratio] at h
      have hsq : Real.sqrt ((4 / 3 : ℝ) ^ d) ≤ B := by
        rw [hBdef, Real.sqrt_le_left (by positivity), ← pow_mul, mul_comm, pow_mul]
        refine pow_le_pow_left₀ (by norm_num) (by norm_num) d
      simp only [hSdef, tangentialDeriv_nil, List.length_nil, pow_zero, inv_one, mul_one]
      calc scalarRms volume V v ≤ Real.sqrt ((4 / 3 : ℝ) ^ d) * nu := h
        _ ≤ B * nu := mul_le_mul_of_nonneg_right hsq hnu0
    | cons j K =>
      have hiK' : i ∉ K := fun h => hiK (List.mem_cons_of_mem j h)
      exact htan' n hn K hiK' (by simpa using hlen) j
  -- all derivatives on `E_{3R/4}` by the equation
  have heq := HasWeakDivergence.classical_of_contDiffOn hEo hvs hs.2.2.2.1
  have hall : ∀ L : List (Fin d), L.length ≤ k + d →
      MemLp (tangentialDeriv L v) 2 (volume.restrict V) ∧
        scalarRms volume V (tangentialDeriv L v) ≤ c ^ L.length * S L.length := by
    intro L hL
    obtain ⟨h1, h2⟩ := scalarRms_tangentialDeriv_le_of_tangential hEo hVE hVm hΛ
      (one_le_diag_of_bounds hA i) (abs_entry_le_of_bounds (by linarith) hAt hA) hvs heq
      (hS0 L.length) (htan L.length hL) (htan' L.length hL) L rfl
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hc1 (List.count_le_length)) (hS0 _))⟩
  -- the pointwise bound by the Sobolev inequality on a box
  intro x hx L hL
  refine (abs_tangentialDeriv_le_box_sum hd hR i hvs k (fun n => c ^ n * S n) hall x hx L
    hL).trans ?_
  have hterm : ∀ S' ∈ (Finset.univ : Finset (Fin d)).powerset,
      (R / (8 * d))⁻¹ ^ (d - S'.card) * ((2 * R) ^ d * (c ^ (S'.card + k) * S (S'.card + k))) ≤
        T * (R ^ k)⁻¹ * nu := by
    intro S' _
    set m := S'.card with hm
    have hmd : m ≤ d := by
      rw [hm]; simpa using Finset.card_le_univ S'
    have hRd : R ^ d = R ^ (d - m) * R ^ m := by rw [← pow_add, Nat.sub_add_cancel hmd]
    have h8 : (1 : ℝ) ≤ 8 * d := by linarith
    calc _ = (8 * d) ^ (d - m) * 2 ^ d * c ^ (m + k) * (B * Kc ^ (m + k)) * (R ^ k)⁻¹ * nu := by
          rw [hSdef]
          simp only
          rw [inv_div, div_pow, mul_pow, mul_pow (2 : ℝ) R d, hRd, pow_add]
          field_simp
          ring
      _ ≤ T * (R ^ k)⁻¹ * nu := by
          rw [hTdef]
          gcongr
          first | exact h8 | exact hc1 | exact hKc1 | exact Nat.sub_le d m
  calc ∑ S' ∈ (Finset.univ : Finset (Fin d)).powerset,
        (R / (8 * d))⁻¹ ^ (d - S'.card) * ((2 * R) ^ d * (c ^ (S'.card + k) * S (S'.card + k)))
      ≤ ∑ _S' ∈ (Finset.univ : Finset (Fin d)).powerset, T * (R ^ k)⁻¹ * nu :=
        Finset.sum_le_sum hterm
    _ = 2 ^ d * T * (R ^ k)⁻¹ * nu := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

end QSH
