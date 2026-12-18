import QuantitativeStochasticHomogenization.AppB.BoundaryCoarea
import QuantitativeStochasticHomogenization.AppB.BesovBoundary
import QuantitativeStochasticHomogenization.AppB.TheoremB8
import PDEFoundation.Sobolev.Trace.Extension.FlatPointwise

/-!
# Localization of boundary data for the Lipschitz trace lift

Projection of the graph controls the Lebesgue measure of its coordinates by
the Hausdorff surface measure on the boundary. The flat Gagliardo norm of a
localized datum is then bounded by its surface Gagliardo norm and its surface
Lp norm. The extra cutoff terms are controlled by the integrable radial
kernel already proved in the flat model.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Matrix
noncomputable section
namespace QSH
open PDE.TraceLane

variable {n : ℕ}

/-- Surface measure dominates the pushforward of the parameter measure, by
the Lipschitz projection back onto the horizontal coordinates. -/
theorem map_levelGraph_restrict_le_hausdorff
    {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (Γ : Set (Vec (n+1))) :
    Measure.map (levelGraph Q i γ 0) (volume.restrict (levelGraph Q i γ 0 ⁻¹' Γ)) ≤
      (projConst n : ℝ≥0∞) ^ (n : ℝ) • (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict Γ := by
  have hΦ := measurable_levelGraph hQ hγ (t := 0) le_rfl
  have hvol : (μH[(n : ℝ)] : Measure (Vec n)) = volume := by
    have h := hausdorffMeasure_pi_real (ι := Fin n)
    rwa [Fintype.card_fin] at h
  refine Measure.le_iff.2 fun E hE => ?_
  rw [Measure.map_apply hΦ hE, Measure.restrict_apply (hΦ hE),
    Measure.smul_apply, Measure.restrict_apply hE, smul_eq_mul, ← hvol]
  calc μH[(n : ℝ)] (levelGraph Q i γ 0 ⁻¹' E ∩ levelGraph Q i γ 0 ⁻¹' Γ)
      ≤ μH[(n : ℝ)] (levelProj Q i '' (E ∩ Γ)) := by
        apply measure_mono
        intro v hv
        exact ⟨levelGraph Q i γ 0 v, hv, levelProj_levelGraph hQ 0 v⟩
    _ ≤ _ := (lipschitzWith_levelProj hQ).hausdorffMeasure_image_le (Nat.cast_nonneg n) _

/-- The corresponding product measure estimate for the two-point boundary
integrals. The statement applies to any measurable parameterization with a
dominated pushforward. -/
theorem lintegral_chartPair_le {Φ : Vec n → Vec (n+1)}
    (hΦ : Measurable Φ) {A : Set (Vec n)} {σ : Measure (Vec (n+1))} [SFinite σ]
    {K : ℝ≥0∞} (hμ : Measure.map Φ (volume.restrict A) ≤ K • σ)
    {F : Vec (n+1) × Vec (n+1) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in A, ∫⁻ y in A, F (Φ x, Φ y) ≤ K * K * ∫⁻ X, ∫⁻ Y, F (X,Y) ∂σ ∂σ := by
  let μ := Measure.map Φ (volume.restrict A)
  have hFy (X : Vec (n+1)) : Measurable fun Y => F (X,Y) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hFm : Measurable fun X => ∫⁻ Y, F (X,Y) ∂μ := hF.lintegral_prod_right'
  have hmap (x : Vec n) : (∫⁻ y in A, F (Φ x, Φ y)) = ∫⁻ Y, F (Φ x,Y) ∂μ :=
    (lintegral_map (hFy (Φ x)) hΦ).symm
  simp_rw [hmap]
  rw [← lintegral_map hFm hΦ]
  calc ∫⁻ X, ∫⁻ Y, F (X,Y) ∂μ ∂μ
      ≤ ∫⁻ X, ∫⁻ Y, F (X,Y) ∂(K • σ) ∂(K • σ) := by
        exact lintegral_mono' hμ fun X => lintegral_mono' hμ le_rfl
    _ = _ := by
      simp_rw [lintegral_smul_measure, smul_eq_mul]
      rw [lintegral_const_mul'' _ (hF.lintegral_prod_right').aemeasurable]
      ring

/-- The localized pullback, with the boundary function evaluated only in the
chart. The cutoff vanishes outside the chart. -/
def localizedTracePullback (Φ : Vec n → Vec (n+1)) (A : Set (Vec n))
    (χ : Vec n → ℝ) (g : Vec (n+1) → ℝ) : Vec n → ℝ :=
  fun x => χ x * A.indicator (g ∘ Φ) x

/-- The cutoff-weighted localized density on the chart. -/
def tracePullbackDensity (Φ : Vec n → Vec (n+1)) (A : Set (Vec n)) (p : ℝ)
    (g : Vec (n+1) → ℝ) : Vec n → ℝ≥0∞ :=
  A.indicator fun x => ENNReal.ofReal (|g (Φ x)| ^ p)

/-- The pointwise bound when both points lie in the chart. -/
theorem tracePullback_pair_inside {Φ : Vec n → Vec (n+1)} {A : Set (Vec n)}
    {χ : Vec n → ℝ} {M B C p : ℝ} (hp : 1 < p) (hM : 0 ≤ M)
    (hχ : ∀ x, |χ x| ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hLip : ∀ x y, |χ x - χ y| ≤ B * PDE.vecEuclideanNorm (x-y))
    (hDist : ∀ x y, PDE.vecEuclideanNorm (x-y) ≤ PDE.vecEuclideanNorm (Φ x-Φ y) ∧
      PDE.vecEuclideanNorm (Φ x-Φ y) ≤ C * PDE.vecEuclideanNorm (x-y))
    (g : Vec (n+1) → ℝ) {x y : Vec n} (hx : x ∈ A) (hy : y ∈ A) :
    flatKerF p ((n : ℝ)+p-1) (localizedTracePullback Φ A χ g) x y ≤
      ENNReal.ofReal (2^(p-1)*M^p*C^((n : ℝ)+p-1)) *
        flatKerF p ((n : ℝ)+p-1) g (Φ x) (Φ y) +
      ENNReal.ofReal (2^(p-1)) *
        ((tracePullbackDensity Φ A p g x + tracePullbackDensity Φ A p g y) *
          flatRadKer n p (2*M) B (PDE.vecEuclideanNorm (x-y))) := by
  let s := PDE.vecEuclideanNorm (x-y)
  let t := PDE.vecEuclideanNorm (Φ x-Φ y)
  let q : ℝ := (n : ℝ)+p-1
  let m := min (2*M) (B*s)
  have hp0 : 0 < p := by linarith
  have hq : 0 < q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : 0 ≤ s := PDE.vecEuclideanNorm_nonneg _
  have ht : 0 ≤ t := PDE.vecEuclideanNorm_nonneg _
  have hm : 0 ≤ m := le_min (by positivity) (mul_nonneg hB hs)
  have hχxy : |χ x - χ y| ≤ m :=
    le_min ((abs_sub _ _).trans (by linarith [hχ x, hχ y])) (hLip x y)
  have hdiff : |localizedTracePullback Φ A χ g x - localizedTracePullback Φ A χ g y| ≤
      M * |g (Φ x)-g (Φ y)| + m * |g (Φ y)| := by
    have he : localizedTracePullback Φ A χ g x - localizedTracePullback Φ A χ g y =
        χ x * (g (Φ x)-g (Φ y)) + (χ x-χ y)*g (Φ y) := by
      simp only [localizedTracePullback, indicator_of_mem hx, indicator_of_mem hy, Function.comp_apply]
      ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hχ _) (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hχxy (abs_nonneg _)
  have hpow : |localizedTracePullback Φ A χ g x - localizedTracePullback Φ A χ g y|^p ≤
      2^(p-1)*(M^p*|g (Φ x)-g (Φ y)|^p + m^p*|g (Φ y)|^p) := by
    refine (Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le).trans ?_
    refine (real_add_rpow_le (mul_nonneg hM (abs_nonneg _)) (mul_nonneg hm (abs_nonneg _)) hp.le).trans_eq ?_
    rw [Real.mul_rpow hM (abs_nonneg _), Real.mul_rpow hm (abs_nonneg _)]
  have hdiv := div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hs q)
  have hd := div_rpow_le_of_le_mul (Real.rpow_nonneg (abs_nonneg (g (Φ x)-g (Φ y))) p)
    hq hs (hDist x y).1 (hDist x y).2
  have hA := Real.rpow_nonneg hM p
  have hD := Real.rpow_nonneg hC q
  have htwo : 0 ≤ (2 : ℝ)^(p-1) := Real.rpow_nonneg (by norm_num) _
  have hR : 0 ≤ m^p / s^q := div_nonneg (Real.rpow_nonneg hm p) (Real.rpow_nonneg hs q)
  have hgx := Real.rpow_nonneg (abs_nonneg (g (Φ x))) p
  have hgy := Real.rpow_nonneg (abs_nonneg (g (Φ y))) p
  have hreal : |localizedTracePullback Φ A χ g x - localizedTracePullback Φ A χ g y|^p / s^q ≤
      2^(p-1)*M^p*C^q*(|g (Φ x)-g (Φ y)|^p/t^q) +
        2^(p-1)*((|g (Φ x)|^p+|g (Φ y)|^p)*(m^p/s^q)) := by
    calc _ ≤ 2^(p-1)*(M^p*(|g (Φ x)-g (Φ y)|^p/s^q) +
          |g (Φ y)|^p*(m^p/s^q)) := by
            refine hdiv.trans_eq ?_
            ring
      _ ≤ 2^(p-1)*(M^p*(C^q*(|g (Φ x)-g (Φ y)|^p/t^q)) +
          (|g (Φ x)|^p+|g (Φ y)|^p)*(m^p/s^q)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hd hA)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hgx) hR)) htwo
      _ = _ := by ring
  simp only [flatKerF, tracePullbackDensity, indicator_of_mem hx, indicator_of_mem hy,
    flatRadKer]
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg htwo (mul_nonneg (add_nonneg hgx hgy) hR)),
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg htwo hA) hD),
    ENNReal.ofReal_mul htwo, ENNReal.ofReal_mul (add_nonneg hgx hgy), ENNReal.ofReal_add hgx hgy]


/-- The kernel term on one side of the chart. Since the cutoff is zero at
the other point, its Lipschitz bound directly controls the entire difference. -/
theorem tracePullback_pair_outside {Φ : Vec n → Vec (n+1)} {A : Set (Vec n)}
    {χ : Vec n → ℝ} {M B p : ℝ} (hp : 1 < p) (hM : 0 ≤ M)
    (hχ : ∀ x, |χ x| ≤ M) (hB : 0 ≤ B)
    (hzero : ∀ y ∉ A, χ y = 0)
    (hLip : ∀ x y, |χ x - χ y| ≤ B * PDE.vecEuclideanNorm (x-y))
    (g : Vec (n+1) → ℝ) {x y : Vec n} (hx : x ∈ A) (hy : y ∉ A) :
    flatKerF p ((n : ℝ)+p-1) (localizedTracePullback Φ A χ g) x y ≤
      ENNReal.ofReal (2^(p-1)) * (tracePullbackDensity Φ A p g x *
        flatRadKer n p (2*M) B (PDE.vecEuclideanNorm (x-y))) := by
  let s := PDE.vecEuclideanNorm (x-y)
  let q : ℝ := (n : ℝ)+p-1
  let m := min (2*M) (B*s)
  have hp0 : 0 < p := by linarith
  have hm : 0 ≤ m := le_min (by positivity) (mul_nonneg hB (PDE.vecEuclideanNorm_nonneg _))
  have hχx : |χ x| ≤ m := le_min ((hχ x).trans (by linarith))
    (by simpa [hzero y hy] using hLip x y)
  have hpow : |χ x * g (Φ x)|^p ≤ m^p * |g (Φ x)|^p := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hχx hp0.le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hD : 0 ≤ s^q := Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _
  have hG := Real.rpow_nonneg (abs_nonneg (g (Φ x))) p
  have hR : 0 ≤ m^p/s^q := div_nonneg (Real.rpow_nonneg hm _) hD
  simp only [flatKerF, localizedTracePullback, indicator_of_mem hx, indicator_of_notMem hy,
    Function.comp_apply, mul_zero, sub_zero, tracePullbackDensity, flatRadKer]
  calc ENNReal.ofReal (|χ x * g (Φ x)|^p / s^q)
      ≤ ENNReal.ofReal (m^p * |g (Φ x)|^p / s^q) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hpow hD)
    _ = ENNReal.ofReal (|g (Φ x)|^p) * ENNReal.ofReal (m^p/s^q) := by
      rw [← ENNReal.ofReal_mul hG]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (2^(p-1)) * (ENNReal.ofReal (|g (Φ x)|^p) *
          ENNReal.ofReal (m^p/s^q)) := by
      refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
      exact Real.one_le_rpow (by norm_num) (by linarith)

theorem tracePullback_pair_bound {Φ : Vec n → Vec (n+1)} {A : Set (Vec n)}
    {χ : Vec n → ℝ} {M B C p : ℝ} (hp : 1 < p) (hM : 0 ≤ M)
    (hχ : ∀ x, |χ x| ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hzero : ∀ y ∉ A, χ y = 0)
    (hLip : ∀ x y, |χ x - χ y| ≤ B * PDE.vecEuclideanNorm (x-y))
    (hDist : ∀ x y, PDE.vecEuclideanNorm (x-y) ≤ PDE.vecEuclideanNorm (Φ x-Φ y) ∧
      PDE.vecEuclideanNorm (Φ x-Φ y) ≤ C * PDE.vecEuclideanNorm (x-y))
    (g : Vec (n+1) → ℝ) (x y : Vec n) :
    flatKerF p ((n : ℝ)+p-1) (localizedTracePullback Φ A χ g) x y ≤
      (A ×ˢ A).indicator
        (fun z => ENNReal.ofReal (2^(p-1)*M^p*C^((n : ℝ)+p-1)) *
          flatKerF p ((n : ℝ)+p-1) g (Φ z.1) (Φ z.2)) (x,y) +
      ENNReal.ofReal (2^(p-1)) *
        ((tracePullbackDensity Φ A p g x + tracePullbackDensity Φ A p g y) *
          flatRadKer n p (2*M) B (PDE.vecEuclideanNorm (x-y))) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · rw [indicator_of_mem (show (x,y) ∈ A ×ˢ A from ⟨hx,hy⟩)]
    exact tracePullback_pair_inside hp hM hχ hB hC hLip hDist g hx hy
  · rw [indicator_of_notMem (show (x,y) ∉ A ×ˢ A from fun h => hy h.2), zero_add]
    simpa [tracePullbackDensity, hy] using tracePullback_pair_outside hp hM hχ hB hzero hLip g hx hy
  · rw [indicator_of_notMem (show (x,y) ∉ A ×ˢ A from fun h => hx h.1), zero_add]
    have h := tracePullback_pair_outside (Φ := Φ) hp hM hχ hB hzero hLip g hy hx
    rw [show flatKerF p ((n : ℝ)+p-1) (localizedTracePullback Φ A χ g) x y =
      flatKerF p ((n : ℝ)+p-1) (localizedTracePullback Φ A χ g) y x by
        simp only [flatKerF, abs_sub_comm, PDE.vecEuclideanNorm_sub_comm]]
    simpa [tracePullbackDensity, hx, PDE.vecEuclideanNorm_sub_comm y x] using h
  · simp [flatKerF, localizedTracePullback, hx, hy, Real.zero_rpow (by linarith : p ≠ 0)]

/-- The chart-pair estimate after multiplying by a finite constant and
extending the pair integrand by zero outside the chart. -/
private theorem lintegral_scaled_chartPair_indicator_le
    {Φ : Vec n → Vec (n+1)} (hΦ : Measurable Φ)
    {A : Set (Vec n)} (hA : MeasurableSet A) {σ : Measure (Vec (n+1))} [SFinite σ]
    {K : ℝ≥0∞} (hμ : Measure.map Φ (volume.restrict A) ≤ K • σ)
    {F : Vec (n+1) × Vec (n+1) → ℝ≥0∞} (hF : Measurable F)
    (D : ℝ≥0∞) (hD : D ≠ ⊤) :
    (∫⁻ x : Vec n, ∫⁻ y : Vec n, (A ×ˢ A).indicator
        (fun z => D*F (Φ z.1,Φ z.2)) (x,y)) ≤
      D*K*K*∫⁻ X, ∫⁻ Y, F (X,Y) ∂σ ∂σ := by
  have he (x : Vec n) : (∫⁻ y : Vec n, (A ×ˢ A).indicator
      (fun z => D*F (Φ z.1,Φ z.2)) (x,y)) =
      A.indicator (fun x => ∫⁻ y in A, D*F (Φ x,Φ y)) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, ← lintegral_indicator hA]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ A
      · rw [indicator_of_mem (show (x,y) ∈ A ×ˢ A from ⟨hx,hy⟩), indicator_of_mem hy]
      · rw [indicator_of_notMem (show (x,y) ∉ A ×ˢ A from fun h => hy h.2), indicator_of_notMem hy]
    · rw [indicator_of_notMem hx]
      exact (lintegral_congr fun y => indicator_of_notMem (fun h => hx h.1) _).trans lintegral_zero
  simp_rw [he]
  rw [lintegral_indicator hA]
  have hinner (x : Vec n) : (∫⁻ y in A, D*F (Φ x,Φ y)) =
      D*∫⁻ y in A, F (Φ x,Φ y) := lintegral_const_mul' D _ hD
  simp_rw [hinner]
  rw [lintegral_const_mul' D _ hD]
  calc _ ≤ D*(K*K*∫⁻ X, ∫⁻ Y, F (X,Y) ∂σ ∂σ) :=
      mul_le_mul' le_rfl (lintegral_chartPair_le hΦ hμ hF)
    _ = _ := by ring

/-- The integrable radial kernel acts on the two densities with the same
total mass, after adding their contributions. -/
private theorem lintegral_scaled_flatRadKer_pair_eq (n : ℕ) (p a b : ℝ)
    {P : Vec n → ℝ≥0∞} (hP : Measurable P) (D : ℝ≥0∞) (hD : D ≠ ⊤) :
    (∫⁻ x : Vec n, ∫⁻ y : Vec n, D*((P x+P y)*flatRadKer n p a b
        (PDE.vecEuclideanNorm (x-y)))) =
      2*D*(∫⁻ x, P x)*(∫⁻ z : Vec n, flatRadKer n p a b (PDE.vecEuclideanNorm z)) := by
  let R (x y : Vec n) := flatRadKer n p a b (PDE.vecEuclideanNorm (x-y))
  have he (x : Vec n) : (∫⁻ y : Vec n, D*((P x+P y)*R x y)) =
      D*((∫⁻ y, P x*R x y) + ∫⁻ y, P y*R x y) := by
    have hm : Measurable (fun y : Vec n => P x*R x y) :=
      measurable_const.mul (measurable_flatRadKer_sub_left n p a b x)
    simp only [add_mul]
    rw [lintegral_const_mul' D _ hD, lintegral_add_left hm]
  change (∫⁻ x, ∫⁻ y, D*((P x + P y)*R x y)) = _
  simp_rw [he]
  rw [lintegral_const_mul' D _ hD]
  have hPm : Measurable fun z : Vec n × Vec n => P z.1*R z.1 z.2 :=
    (hP.comp measurable_fst).mul (measurable_flatRadKer_sub n p a b)
  rw [lintegral_add_left hPm.lintegral_prod_right']
  simp only [R]
  rw [lintegral_lintegral_mul_flatRadKer_left n p a b hP,
    lintegral_lintegral_mul_flatRadKer_right n p a b hP]
  ring

/-- The radial cutoff energy is bounded by the Lp boundary density, via the
translation-invariant integrable kernel. The surface part is bounded by the
two-point pushforward inequality. -/
theorem flatGagliardo_localizedTracePullback_le [NeZero n]
    {Φ : Vec n → Vec (n+1)} (hΦ : Measurable Φ)
    {A : Set (Vec n)} (hA : MeasurableSet A) {σ : Measure (Vec (n+1))} [SFinite σ]
    {K : ℝ≥0} (hμ : Measure.map Φ (volume.restrict A) ≤ (K : ℝ≥0∞) • σ)
    {χ : Vec n → ℝ} {M B C p : ℝ} (hp : 1 < p) (hM : 0 ≤ M)
    (hχ : ∀ x, |χ x| ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hzero : ∀ y ∉ A, χ y = 0)
    (hLip : ∀ x y, |χ x - χ y| ≤ B * PDE.vecEuclideanNorm (x-y))
    (hDist : ∀ x y, PDE.vecEuclideanNorm (x-y) ≤ PDE.vecEuclideanNorm (Φ x-Φ y) ∧
      PDE.vecEuclideanNorm (Φ x-Φ y) ≤ C * PDE.vecEuclideanNorm (x-y)) :
    ∃ D : ℝ≥0, ∀ g : Vec (n+1) → ℝ, Measurable g →
      flatGagliardo n ((n : ℝ)+p-1) p (localizedTracePullback Φ A χ g) ≤
        D * ((∫⁻ X, ENNReal.ofReal (|g X|^p) ∂σ) +
          ∫⁻ X, ∫⁻ Y, flatKerF p ((n : ℝ)+p-1) g X Y ∂σ ∂σ) := by
  let H := ∫⁻ z : Vec n, flatRadKer n p (2*M) B (PDE.vecEuclideanNorm z)
  have hH : H ≠ ⊤ := (lintegral_flatRadKer_lt_top n hp (by positivity) hB).ne
  let D₀ := ENNReal.ofReal (2^(p-1)*M^p*C^((n : ℝ)+p-1))
  let D₁ := ENNReal.ofReal (2^(p-1))
  let J : ℝ≥0∞ := D₀*K*K + 2*D₁*K*H
  have hJ : J ≠ ⊤ := by dsimp [J,D₀,D₁]; finiteness
  refine ⟨J.toNNReal, fun g hg => ?_⟩
  rw [ENNReal.coe_toNNReal hJ]
  let T₁ (x y : Vec n) := (A ×ˢ A).indicator
    (fun z => D₀ * flatKerF p ((n : ℝ)+p-1) g (Φ z.1) (Φ z.2)) (x,y)
  let P := tracePullbackDensity Φ A p g
  let R (x y : Vec n) := flatRadKer n p (2*M) B (PDE.vecEuclideanNorm (x-y))
  let T₂ (x y : Vec n) := D₁ * ((P x+P y)*R x y)
  let G := ∫⁻ X, ENNReal.ofReal (|g X|^p) ∂σ
  let S := ∫⁻ X, ∫⁻ Y, flatKerF p ((n : ℝ)+p-1) g X Y ∂σ ∂σ
  have hGm : Measurable fun X => ENNReal.ofReal (|g X|^p) :=
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hg).pow_const p)
  have hP : Measurable P := (hGm.comp hΦ).indicator hA
  have hK : Measurable fun z : Vec n × Vec n => R z.1 z.2 :=
    measurable_flatRadKer_sub n p (2*M) B
  have hFm := measurable_flatKerF p ((n : ℝ)+p-1) hg
  have hT₁ : Measurable fun z : Vec n × Vec n => T₁ z.1 z.2 :=
    (Measurable.const_mul (hFm.comp ((hΦ.comp measurable_fst).prodMk (hΦ.comp measurable_snd))) D₀).indicator
      (hA.prod hA)
  have hT₂ : Measurable fun z : Vec n × Vec n => T₂ z.1 z.2 :=
    Measurable.const_mul (((hP.comp measurable_fst).add (hP.comp measurable_snd)).mul hK) D₁
  have hmain : flatGagliardo n ((n : ℝ)+p-1) p (localizedTracePullback Φ A χ g) ≤
      ∫⁻ x, ∫⁻ y, T₁ x y + T₂ x y := by
    exact lintegral_mono fun x => lintegral_mono fun y =>
      tracePullback_pair_bound hp hM hχ hB hC hzero hLip hDist g x y
  have hsplit (x : Vec n) : (∫⁻ y, T₁ x y + T₂ x y) =
      (∫⁻ y, T₁ x y) + ∫⁻ y, T₂ x y :=
    lintegral_add_left (hT₁.comp (measurable_const.prodMk measurable_id)) _
  have hsurface : (∫⁻ x, ∫⁻ y, T₁ x y) ≤ D₀*K*K*S :=
    lintegral_scaled_chartPair_indicator_le hΦ hA hμ hFm D₀ ENNReal.ofReal_ne_top
  have hmass : (∫⁻ x, P x) ≤ K*G := by
    dsimp [P, tracePullbackDensity]
    rw [lintegral_indicator hA, ← lintegral_map hGm hΦ]
    exact (lintegral_mono' hμ le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])
  have hcutoff : (∫⁻ x, ∫⁻ y, T₂ x y) ≤ 2*D₁*K*H*G := by
    calc _ = 2*D₁*(∫⁻ x, P x)*H :=
        lintegral_scaled_flatRadKer_pair_eq n p (2*M) B hP D₁ ENNReal.ofReal_ne_top
      _ ≤ 2*D₁*(K*G)*H := mul_le_mul' (mul_le_mul' le_rfl hmass) le_rfl
      _ = _ := by ring
  refine hmain.trans ?_
  simp_rw [hsplit]
  rw [lintegral_add_left hT₁.lintegral_prod_right']
  calc _ ≤ D₀*K*K*S + 2*D₁*K*H*G := add_le_add hsurface hcutoff
    _ ≤ J*(G+S) := by
      dsimp [J]
      calc _ ≤ (D₀*K*K*S + 2*D₁*K*H*G) +
          (D₀*K*K*G + 2*D₁*K*H*S) := le_self_add
        _ = _ := by ring

end QSH
