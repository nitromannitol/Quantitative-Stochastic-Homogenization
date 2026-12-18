import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Convergence
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Endpoint
import QuantitativeStochasticHomogenization.Ch05.Sec05.CorrectorFluctuationEndpoint

/-!
# Theorem 5.32 at unit ellipticity

Every version of the rescaled corrector field is the zero distribution
under the unit-coefficient law. The same is true of the limiting
distribution because each white-noise evaluation has zero variance.
Countably many separating tests suffice to identify the latter random
element simultaneously. The conclusion includes every version, all the
weighted and point observations, and the full order range.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace QSH
universe u
variable {d : ℕ}

local instance zeroHMinusLoc (γ : ℝ) (d : ℕ) : Zero (HMinusLoc γ d) :=
  ⟨⟨0, fun n => by rw [negSobolevBallNorm_zero]; exact ENNReal.zero_ne_top⟩⟩

local instance zeroT32JointSpace (γ : ℝ) (d k : ℕ) (ι : Type) :
    Zero (T32JointSpace γ d k ι) :=
  inferInstanceAs (Zero ((Fin k → HMinusLoc γ d) × (ι → ℝ)))

/-- The zero distribution is a representative of every rescaled corrector
at unit ellipticity. -/
theorem isRescaledCorrectorField_zero_of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P]
    (S : HomogenizationData P) (γ : ℝ) (e : Vec d) (r : ℝ) :
    IsRescaledCorrectorField S γ e r (fun _ => 0) := by
  exact Eventually.of_forall fun a G => by
    change (0 : TestVecField d →ₗ[ℝ] ℝ) G = _
    simp [correctorFluctuation_eq_zero_of_unit_ellipticity hd]

/-- Since every coefficient field is the same at the endpoint, the common
almost-sure pairing identity identifies every version at every field. -/
theorem IsRescaledCorrectorField.eq_zero_of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P]
    {S : HomogenizationData P} {γ : ℝ} {e : Vec d} {r : ℝ}
    {X : CoefficientField d 1 → HMinusLoc γ d} (hX : IsRescaledCorrectorField S γ e r X) :
    X = fun _ => 0 := by
  obtain ⟨a₀, ha₀⟩ := hX.exists
  funext a
  rw [a.eq_of_unit_ellipticity a₀]
  apply Subtype.ext
  ext G
  rw [ha₀ G, correctorFluctuation_eq_zero_of_unit_ellipticity hd]
  rfl

/-- The zero distribution is a GFF version on a zero-covariance noise space. -/
theorem isCorrectorGFFField_zero_of_covariance_zero
    {Λ : ℝ} {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (γ : ℝ) {Ω : Type u} [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
    {W : Lp (EuclideanSpace ℝ (Fin ((d+d)*(d+d)))) 2 (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw 0 W) (e : Vec d) :
    IsCorrectorGFFField S γ Pw W e (fun _ => 0) := by
  intro G H hH
  filter_upwards [hW.ae_eq_zero_of_covariance_zero ((correctorNoiseMap S.homogenized e).compLp H)] with o ho
  change (0 : TestVecField d →ₗ[ℝ] ℝ) G = _
  simp [ho]

/-- Any GFF version vanishes almost surely, by countably many separating
test fields and the zero-variance identities on their Helmholtz projections. -/
theorem IsCorrectorGFFField.ae_eq_zero_of_covariance_zero (hd : 0 < d)
    {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P}
    {γ : ℝ} (hγ : 0 ≤ γ)
    (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ))
    {Ω : Type u} [MeasurableSpace Ω] {Pw : Measure Ω} [IsProbabilityMeasure Pw]
    {W : Lp (EuclideanSpace ℝ (Fin ((d+d)*(d+d)))) 2 (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : WhiteNoise.IsVectorWhiteNoise d _ Pw 0 W) {e : Vec d}
    {Y : Ω → HMinusLoc γ d} (hY : IsCorrectorGFFField S γ Pw W e Y) :
    Y =ᵐ[Pw] fun _ => 0 := by
  obtain ⟨G, hG⟩ := exists_hMinusLoc_measurableEmbedding hd hγ
  choose H hH using fun i => exists_lp_isHelmholtzProjection hd S.symmetric ha (G i)
  have hz (i : ℕ) : ∀ᵐ o ∂Pw, (Y o).1 (G i) = 0 := by
    filter_upwards [hY (G i) (H i) (hH i),
      hW.ae_eq_zero_of_covariance_zero ((correctorNoiseMap S.homogenized e).compLp (H i))]
      with o hy hz
    simpa [hz] using hy
  filter_upwards [ae_all_iff.2 hz] with o ho
  apply hG.injective
  funext i
  exact ho i

/-- The complete local negative Sobolev version of Theorem 5.32, including unit ellipticity. -/
def Theorem532HMinusLocAtOfOneLe (d : ℕ) (γ : ℝ) : Prop :=
  ∃ η' : ℝ, 1 / 2 < η' ∧ η' < 1 ∧
    ∀ (Λ : ℝ), 1 ≤ Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
      (S : HomogenizationData P), haveI := hP.1;
      ∀ (η₁ : ℝ), η₁ < 1 → ∀ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
        IsGaussianQuadraticForm μ → IsJ1QuadraticLimit P η₁ μ →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
        (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) →
          Ω → ℝ),
        WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) W →
      ∀ η : ℝ, η' < η → η < 1 →
      ∀ (m n k : ℕ) (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d))),
        (∀ i, Integrable (f i : Vec d → ℝ) ∧ MemLp (f i : Vec d → ℝ) ⊤ volume) →
      ∀ (pf qf : Fin m → Vec d) (z pz qz : Fin n → Vec d)
        (φ : Fin n → Lp ℝ 2 (volume : Measure (Vec d))),
        (∀ l, (φ l : Vec d → ℝ) =ᵐ[volume] heatKernel (z l) 1) →
      ∀ e : Fin k → Vec d,
        ((∀ j r, ∃ X : CoefficientField d Λ → HMinusLoc γ d,
            IsRescaledCorrectorField S γ (e j) r X ∧ AEMeasurable X P) ∧
          (∀ j, ∃ Y : Ω → HMinusLoc γ d,
            IsCorrectorGFFField S γ Pw W (e j) Y ∧ AEMeasurable Y Pw)) ∧
        ∀ (X : Fin k → ℝ → CoefficientField d Λ → HMinusLoc γ d)
          (Y : Fin k → Ω → HMinusLoc γ d),
          (∀ j r, IsRescaledCorrectorField S γ (e j) r (X j r)) →
          (∀ j, IsCorrectorGFFField S γ Pw W (e j) (Y j)) →
          TendstoInDistribution (E := T32JointSpace γ d k (Fin m ⊕ Fin n))
            (fun (r : ℝ) (a : CoefficientField d Λ) =>
              ((fun j => X j r a),
                Sum.elim (fun i => j1WeightedFluctuation P η r (f i) (pf i) (qf i) a)
                  (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a)))
            atTop
            (fun o =>
              ((fun j => Y j o),
                Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
                  (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o)))
            (fun _ => P) Pw

/-- Theorem 5.32, including unit ellipticity at each allowed order. -/
theorem theorem_5_32_of_one_le (hd : 2 ≤ d) {γ : ℝ} (hγ : (d : ℝ) / 2 < γ) :
    Theorem532HMinusLocAtOfOneLe.{u} d γ := by
  obtain ⟨η', hη'0, hη'1, H⟩ := theorem_5_32.{u} (d := d) hd γ hγ
  refine ⟨η', hη'0, hη'1, fun Λ hΛ P hP S => ?_⟩
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    have := hP.1
    intro η₁ hη₁ μ hμ hQ Ω _ Pw _ W hW η hη hη1 m n k f hf pf qf z pz qz φ hφ e
    have hd0 : 0 < d := by omega
    have hγ0 : 0 ≤ γ := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hK := quadFormCovariance_eq_zero_of_unit_ellipticity hη₁ hμ hQ
    rw [hK] at hW
    have ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ) := fun ξ => by
      rw [S.homogenized_eq_one_of_unit_ellipticity, Matrix.one_mulVec, euclideanSq]
    refine ⟨⟨fun j r => ⟨fun _ => 0, isRescaledCorrectorField_zero_of_unit_ellipticity hd S γ
      (e j) r, aemeasurable_const⟩, fun j => ⟨fun _ => 0,
      isCorrectorGFFField_zero_of_covariance_zero S γ Pw hW (e j), aemeasurable_const⟩⟩, ?_⟩
    intro X Y hX hY
    let V (r : ℝ) (a : CoefficientField d 1) : T32JointSpace γ d k (Fin m ⊕ Fin n) :=
      ((fun j => X j r a), Sum.elim (fun i => j1WeightedFluctuation P η r (f i) (pf i) (qf i) a)
        (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a))
    let V₀ (o : Ω) : T32JointSpace γ d k (Fin m ⊕ Fin n) :=
      ((fun j => Y j o), Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
        (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
    have hV (r : ℝ) (a : CoefficientField d 1) : V r a = 0 := by
      apply Prod.ext
      · funext j
        exact congrFun ((hX j r).eq_zero_of_unit_ellipticity hd) a
      · funext i
        rcases i with i | l
        · exact j1WeightedFluctuation_eq_zero_of_unit_ellipticity P η r (f i) (pf i) (qf i) a
        · exact j1PointFluctuation_eq_zero_of_unit_ellipticity P r (z l) (pz l) (qz l) a
    have hY0 (j : Fin k) : Y j =ᵐ[Pw] fun _ => 0 :=
      (hY j).ae_eq_zero_of_covariance_zero hd0 hγ0 ha hW
    have hWf (i : Fin m) : ∀ᵐ o ∂Pw, W (quadNoiseTest (f i) (pf i) (qf i)) o = 0 :=
      hW.ae_eq_zero_of_covariance_zero _
    have hWz (i : Fin n) : ∀ᵐ o ∂Pw, W (quadNoiseTest (φ i) (pz i) (qz i)) o = 0 :=
      hW.ae_eq_zero_of_covariance_zero _
    have hV₀ : V₀ =ᵐ[Pw] fun _ => 0 := by
      filter_upwards [ae_all_iff.2 hY0, ae_all_iff.2 hWf, ae_all_iff.2 hWz] with o ho hf0 hz0
      apply Prod.ext
      · funext j; exact ho j
      · funext i
        rcases i with i | l
        · exact hf0 i
        · exact hz0 l
    have hVm (r : ℝ) : AEMeasurable (V r) P :=
      aemeasurable_const.congr (Eventually.of_forall (fun a => (hV r a).symm))
    exact tendstoInDistribution_of_eventually_zero hVm (Eventually.of_forall hV) hV₀
  · exact H Λ hΛ P hP S

end QSH
