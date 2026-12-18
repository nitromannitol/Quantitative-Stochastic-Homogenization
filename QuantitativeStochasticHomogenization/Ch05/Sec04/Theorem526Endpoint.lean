import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525Endpoint
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526

/-!
# The quadratic limit at unit ellipticity

Every centered energy fluctuation is zero. Any symmetric Gaussian quadratic
form with the specified joint limit law is therefore zero at each of the
finite polarization tests, hence has zero matrix covariance. The vector
white noise with this covariance also vanishes on each test.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace QSH
universe u
variable {d : ℕ}

/-- An almost everywhere vanishing limiting variable and a family eventually
identically zero give convergence in distribution. -/
theorem tendstoInDistribution_of_eventually_zero {ι Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [Zero E] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {l : Filter ι}
    {X : ι → Ω → E} {Z : Ω' → E}
    (hm : ∀ r, AEMeasurable (X r) P) (hX : ∀ᶠ r in l, ∀ a, X r a = 0)
    (hZ : Z =ᵐ[P'] fun _ => 0) :
    TendstoInDistribution X l Z (fun _ => P) P' := by
  have hZm := aemeasurable_const.congr hZ.symm
  refine ⟨hm, hZm, ?_⟩
  have hmap : P'.map Z = Measure.dirac (0 : E) := by
    rw [Measure.map_congr hZ, Measure.map_const, measure_univ, one_smul]
  let μ : ProbabilityMeasure E := ⟨Measure.dirac 0, inferInstance⟩
  have hlim : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure E) = μ := Subtype.ext hmap
  rw [hlim]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hX] with r hr
  apply Subtype.ext
  have he : X r = fun _ => 0 := funext hr
  simp [he, μ, Measure.map_const]

/-- Every quadratic test of a unit-coefficient limit vanishes almost surely. -/
theorem IsJ1QuadraticLimit.ae_quadFormValue_zero_of_unit_ellipticity
    {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P]
    {η₁ : ℝ} (hη₁ : η₁ < 1)
    {μ : ProbabilityMeasure (Fin (d+d) → Fin (d+d) → ℝ)}
    (hμ : IsJ1QuadraticLimit P η₁ μ) (p q : Vec d) :
    ∀ᵐ M ∂(μ : Measure (Fin (d+d) → Fin (d+d) → ℝ)), quadFormValue M p q = 0 := by
  have h := hμ η₁ le_rfl hη₁ 0 1 (fun _ => p) (fun _ => q)
  let X (r : ℝ) (a : CoefficientField d 1) : Fin 1 → ℝ :=
    fun _ => j1CubeFluctuation P η₁ r 0 p q a
  let Y (M : Fin (d+d) → Fin (d+d) → ℝ) : Fin 1 → ℝ := fun _ => quadFormValue M p q
  have hX : ∀ r a, X r a = 0 := by
    intro r a
    funext i
    exact j1CubeFluctuation_eq_zero_of_unit_ellipticity P η₁ r 0 p q a
  have hzero : TendstoInDistribution X atTop (fun _ : CoefficientField d 1 => (0 : Fin 1 → ℝ))
      (fun _ => P) P :=
    tendstoInDistribution_of_eventually_zero h.forall_aemeasurable (Eventually.of_forall hX) EventuallyEq.rfl
  have he := tendstoInDistribution_unique X h hzero
  rw [Measure.map_const, measure_univ, one_smul] at he
  have he' : ∀ᵐ v ∂((μ : Measure _).map Y), v = 0 := by
    change ∀ᵐ v ∂((μ : Measure _).map (fun M (i : Fin 1) => quadFormValue M p q)), v = 0
    rw [he, ae_dirac_eq]
    simp
  filter_upwards [ae_of_ae_map h.aemeasurable_limit he'] with M hM
  exact congrFun hM 0

private theorem pairVec_split (v : Fin (d+d) → ℝ) :
    pairVec (pairFst v) (pairSnd v) = v := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [pairVec, pairFst]
  · simp only [pairVec,Fin.append_right,pairSnd]

private def unitQuadratic (M : Fin (d+d) → Fin (d+d) → ℝ) (v : Fin (d+d) → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ i, ∑ j, v i * M i j * v j

/-- The polarization values on a basis determine the entries. -/
private theorem unitQuadratic_basis (M : Fin (d+d) → Fin (d+d) → ℝ) (i : Fin (d+d)) :
    unitQuadratic M (unitVector i) = (1/2 : ℝ) * M i i := by
  simp [unitQuadratic, unitVector, Pi.single_apply]

private theorem unitQuadratic_add_basis (M : Fin (d+d) → Fin (d+d) → ℝ) (i j : Fin (d+d)) :
    unitQuadratic M (unitVector i + unitVector j) =
      (1/2 : ℝ) * (M i i + M i j + M j i + M j j) := by
  simp only [unitQuadratic, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  simp [unitVector, Pi.single_apply]
  ring

/-- A symmetric quadratic limit at unit ellipticity has zero covariance. -/
theorem quadFormCovariance_eq_zero_of_unit_ellipticity
    {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P]
    {η₁ : ℝ} (hη₁ : η₁ < 1)
    {μ : ProbabilityMeasure (Fin (d+d) → Fin (d+d) → ℝ)}
    (hμG : IsGaussianQuadraticForm μ) (hμ : IsJ1QuadraticLimit P η₁ μ) :
    quadFormCovariance μ = 0 := by
  have hz (v : Fin (d+d) → ℝ) : ∀ᵐ M ∂(μ : Measure _), unitQuadratic M v = 0 := by
    filter_upwards [hμ.ae_quadFormValue_zero_of_unit_ellipticity hη₁ (pairFst v) (pairSnd v)] with M hM
    simpa only [quadFormValue, pairVec_split, unitQuadratic] using hM
  have hentry (i j : Fin (d+d)) : ∀ᵐ M ∂(μ : Measure (Fin (d+d) → Fin (d+d) → ℝ)), M i j = 0 := by
    filter_upwards [hz (unitVector i), hz (unitVector j), hz (unitVector i + unitVector j), hμG.2.2]
      with M hi hj hij hs
    rw [unitQuadratic_basis] at hi hj
    rw [unitQuadratic_add_basis, hs j i] at hij
    linarith
  ext k l
  unfold quadFormCovariance
  rw [integral_congr_ae ((hentry (quadIndex k).1 (quadIndex k).2).mono fun M hM => by rw [hM, zero_mul]),
    integral_zero]
  rfl

/-- Every scalar observation of zero-covariance vector white noise is zero. -/
theorem WhiteNoise.IsVectorWhiteNoise.ae_eq_zero_of_covariance_zero
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : WhiteNoise.IsVectorWhiteNoise d n P 0 W)
    (f : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Vec d))) :
    W f =ᵐ[P] fun _ => 0 := by
  have hmap := hW.2.2 f
  simp [gaussianReal_zero_var] at hmap
  have he : ∀ᵐ v ∂(P.map (W f)), v = 0 := by rw [hmap, ae_dirac_eq]; simp
  exact ae_of_ae_map (hW.1 f).aemeasurable he

/-- Centered weighted and point fluctuations vanish at every radius at unit
ellipticity. -/
theorem j1WeightedFluctuation_eq_zero_of_unit_ellipticity
    (P : Measure (CoefficientField d 1)) [IsProbabilityMeasure P]
    (η r : ℝ) (f : Vec d → ℝ) (p q : Vec d) (a : CoefficientField d 1) :
    j1WeightedFluctuation P η r f p q a = 0 := by
  unfold j1WeightedFluctuation
  have he : ∀ x, (∫ a', J1Heat a' (r • x) (r ^ η) p q ∂P) = J1Heat a (r • x) (r ^ η) p q :=
    fun _ => integral_eq_apply_of_unit_ellipticity _ a
  simp [he]

theorem j1PointFluctuation_eq_zero_of_unit_ellipticity
    (P : Measure (CoefficientField d 1)) [IsProbabilityMeasure P]
    (r : ℝ) (z p q : Vec d) (a : CoefficientField d 1) :
    j1PointFluctuation P r z p q a = 0 := by
  unfold j1PointFluctuation
  rw [integral_eq_apply_of_unit_ellipticity _ a, sub_self, mul_zero]

/-- Theorem 5.26 including the unit coefficient law. -/
theorem theorem_5_26_of_one_le (hd : 2 ≤ d) :
    ∃ η' : ℝ, 1 / 2 < η' ∧ η' < 1 ∧
      ∀ (Λ : ℝ), 1 ≤ Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P),
        haveI := hP.1;
        ∀ (η₁ : ℝ), η₁ < 1 → ∀ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
          IsGaussianQuadraticForm μ → IsJ1QuadraticLimit P η₁ μ →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
          (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) →
            Ω → ℝ),
          WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) W →
        ∀ η : ℝ, η' < η → η < 1 →
        ∀ (m n : ℕ) (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ k, Integrable (f k : Vec d → ℝ) ∧ MemLp (f k : Vec d → ℝ) ⊤ volume) →
        ∀ (pf qf : Fin m → Vec d) (z pz qz : Fin n → Vec d)
          (φ : Fin n → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ l, (φ l : Vec d → ℝ) =ᵐ[volume] heatKernel (z l) 1) →
        TendstoInDistribution
          (fun (r : ℝ) (a : CoefficientField d Λ) =>
            Sum.elim (fun k => j1WeightedFluctuation P η r (f k) (pf k) (qf k) a)
              (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a))
          atTop
          (fun o => Sum.elim (fun k => W (quadNoiseTest (f k) (pf k) (qf k)) o)
            (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
          (fun _ => P) Pw := by
  obtain ⟨η', hη₀, hη₁, hstrict⟩ := theorem_5_26.{u} (d := d) hd
  refine ⟨η', hη₀, hη₁, fun Λ hΛ P hP => ?_⟩
  have := hP.1
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    intro η₁ hη₁ μ hμG hμ Ω _ Pw _ W hW η hη' hη1 m n f hf pf qf z pz qz φ hφ
    rw [quadFormCovariance_eq_zero_of_unit_ellipticity hη₁ hμG hμ] at hW
    refine tendstoInDistribution_of_eventually_zero (fun r => ?_) (Eventually.of_forall fun r a => ?_) ?_
    · have he : (fun a : CoefficientField d 1 => Sum.elim
          (fun k => j1WeightedFluctuation P η r (f k) (pf k) (qf k) a)
          (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a)) = fun _ => 0 := by
        funext a k
        cases k <;> simp [j1WeightedFluctuation_eq_zero_of_unit_ellipticity,
          j1PointFluctuation_eq_zero_of_unit_ellipticity]
      rw [he]
      exact aemeasurable_const
    · funext k
      cases k <;> simp [j1WeightedFluctuation_eq_zero_of_unit_ellipticity,
        j1PointFluctuation_eq_zero_of_unit_ellipticity]
    · filter_upwards [ae_all_iff.2 fun i => hW.ae_eq_zero_of_covariance_zero (quadNoiseTest (f i) (pf i) (qf i)),
        ae_all_iff.2 fun l => hW.ae_eq_zero_of_covariance_zero (quadNoiseTest (φ l) (pz l) (qz l))]
        with o ho1 ho2
      funext k
      cases k with
      | inl i => exact ho1 i
      | inr j => exact ho2 j
  · exact hstrict Λ hΛ P hP

end QSH
