import QuantitativeStochasticHomogenization.Ch08.Sec06.UnitGreen

/-!
# Theorem 8.20 and Corollary 8.21 including unit ellipticity

The single scale Y = 1 works for all admissible exponents. Corrector
potentials can be arbitrary constants. Their heat averages equal those
same constants, so the two-scale terms vanish simultaneously.
-/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace QSH
namespace UnitGreen

variable {d : ℕ} {Pr : Measure (CoefficientField d 1)}

def TrivialCorrectors (S : HomogenizationData Pr) (a : CoefficientField d 1) : Prop :=
  (∀ k : Fin d, ∃ c : ℝ, (S.corrector (unitVector k)).potential a = fun _ => c) ∧
  ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ k : Fin d, (S.corrector (unitVector k)).grad a x = 0

theorem trivialCorrectors (hd : 2 ≤ d) (S : HomogenizationData Pr)
    (hc : ∀ e, ∀ᵐ a ∂Pr, Continuous ((S.corrector e).potential a)) :
    ∀ᵐ a ∂Pr, TrivialCorrectors S a := by
  have hz := ae_all_iff.2 fun k : Fin d =>
    (S.corrector (unitVector k)).ae_grad_eq_zero_of_unit_ellipticity hd
  filter_upwards [hz, ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).weak_gradient,
    ae_all_iff.2 fun k : Fin d => hc (unitVector k)] with a h1 h2 h3
  refine ⟨fun k => ?_, ae_all_iff.2 h1⟩
  obtain ⟨c,hc'⟩ := exists_ae_eq_comp_sub_add_const (by omega) (h2 k)
    Remark319Stationary.hasWeakGradient_zero 0 ((h1 k).mono fun x hx => by simp [hx])
  refine ⟨c, (Continuous.ae_eq_iff_eq volume (h3 k) continuous_const).1 ?_⟩
  simpa only [zero_add] using hc'

variable {S : HomogenizationData Pr} {a : CoefficientField d 1}

theorem TrivialCorrectors.average (h : TrivialCorrectors S a) {t : ℝ} (ht : 0 < t)
    (y : Vec d) (k : Fin d) : HasHeatAverage ((S.corrector (unitVector k)).potential a) t y := by
  obtain ⟨c,hc⟩ := h.1 k
  rw [hc]
  exact ((integrable_euclideanHeatKernel ht).comp_sub_right y).const_mul c

theorem TrivialCorrectors.cancel (h : TrivialCorrectors S a) (t : ℝ) (x y : Vec d)
    (k : Fin d) (ht : 0 ≤ t) :
    (S.corrector (unitVector k)).potential a x -
      heatKernelConvolution t ((S.corrector (unitVector k)).potential a) y = 0 := by
  obtain ⟨c,hc⟩ := h.1 k
  rw [hc, heatKernelConvolution]
  split
  · exact sub_self _
  · rename_i hn
    rw [integral_const_mul, integral_sub_right_eq_self (fun z => euclideanHeatKernel t z) y,
      integral_euclideanHeatKernel (lt_of_le_of_ne ht (Ne.symm hn)), mul_one, sub_self]

theorem zero_error {g : Vec d → Vec d} (h : ∀ᵐ z ∂volume, g z = 0)
    (U : Set (Vec d)) {C : ℝ} (hC : 0 ≤ C) :
    MemLp g 2 (volume.restrict U) ∧ vectorRms volume U g ≤ C := by
  have he : g =ᵐ[volume.restrict U] (0 : Vec d → Vec d) := ae_restrict_of_ae h
  refine ⟨MemLp.ae_eq he.symm MemLp.zero, ?_⟩
  have he' : (fun x => euclideanSq (g x)) =ᵐ[volume.restrict U] fun _ => (0 : ℝ) :=
    he.mono fun x hx => by simp [hx, euclideanSq, dot]
  rw [vectorRms, setAverage_eq, integral_congr_ae he', integral_zero, smul_zero, Real.sqrt_zero]
  exact hC

variable {P : ℝ → Vec d → Vec d → ℝ} {Dx Dy : ℝ → Vec d → Vec d → Vec d}

theorem parabolic_error (hPr : LawHypotheses Pr) (hP : IsParabolicGreenFunction a P Dx Dy)
    (h : TrivialCorrectors S a) {t : ℝ} (ht : 0 < t) (x y : Vec d)
    (hw : HasWeakGradient univ (fun z => P t z y) (fun z => Dx t z y))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) :
    (∀ k : Fin d, HasHeatAverage ((S.corrector (unitVector k)).potential a) t y) ∧
    ((1 : ℝ) ≤ Real.sqrt t →
      |greenTwoScaleExpansion (homogenizedMatrix Pr)
        (fun e => (S.corrector e).potential a) t x y - P t x y| +
        |P t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤ C) ∧
    ((1 : ℝ) ≤ Real.sqrt t → ∀ r : ℝ, 1 ≤ r → r ≤ Real.sqrt t / 2 →
      MemLp (fun z => Dx t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
        (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
        (volume.restrict (ball x r)) ∧
      vectorRms volume (ball x r) (fun z => Dx t z y - greenTwoScaleExpansionGrad
        (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
        (fun e => (S.corrector e).grad a) t z y) ≤ B) ∧
    (min 1 1 ≤ Real.sqrt t →
      |P t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤ C) := by
  refine ⟨h.average ht y, fun _ => ?_, fun _ r _ _ => zero_error ?_ _ hB, fun _ => ?_⟩
  · simpa [greenTwoScaleExpansion, fun k => h.cancel t x y k ht.le, kernel hPr hP ht] using hC
  · filter_upwards [h.2, kernel_gradient hPr hP ht y hw] with z hz hg
    simp [hg, greenTwoScaleExpansionGrad, hz, fun k => h.cancel t z y k ht.le]
  · simpa [kernel hPr hP ht] using hC

end UnitGreen

def theorem_8_20_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < d →
  ∃ C₀ θ : ℝ, 0 < C₀ ∧ 0 < θ ∧ ∀ CA : ℝ → ℝ, ∃ C : ℝ → ℝ, (∀ α, 0 < C α) ∧
  ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (S : HomogenizationData Pr) (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    (∀ e, ∀ᵐ a ∂Pr, Continuous ((S.corrector e).potential a)) →
    (∀ a, IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a)) →
    (∀ a t, 0 < t → ∀ y, HasWeakGradient univ (fun x => Pg a t x y) (fun x => DPg a t x y)) →
    (∀ a, HasGreenSemigroupProperty (Pg a)) →
    (∀ a, IsNashAronsonBounded Λ (Pg a) CA) →
  ∃ Y : Vec d → CoefficientField d Λ → ℝ,
    Measurable (fun p : Vec d × CoefficientField d Λ => Y p.1 p.2) ∧
    (∀ a, Continuous (fun y => Y y a)) ∧ (∀ y, OsBound Pr (Y y) σ C₀) ∧
    (∀ y a, 1 ≤ Y y a) ∧
    (∀ a (x x' : Vec d), |Y x a ^ (1 / (1 + θ)) - Y x' a ^ (1 / (1 + θ))| ≤ euclideanNorm (x - x')) ∧
    ∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ᵐ a ∂Pr,
      ∀ (x y : Vec d) (t : ℝ), 0 < t →
        (∀ k : Fin d, HasHeatAverage ((S.corrector (unitVector k)).potential a) t y) ∧
        (Y y a ≤ Real.sqrt t →
          |greenTwoScaleExpansion (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) t x y - Pg a t x y| +
            |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y)) ∧
        (Y y a ≤ Real.sqrt t → ∀ r : ℝ, Y x a ≤ r → r ≤ Real.sqrt t / 2 →
          MemLp (fun z => DPg a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DPg a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y)) ∧
        (min (Y x a) (Y y a) ≤ Real.sqrt t →
          |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y))

theorem theorem_8_20_of_one_le : theorem_8_20_statement_of_one_le := by
  intro d Λ hd hΛ
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact theorem_8_20 d Λ hd hlt
  refine ⟨1, one_pos, fun σ hσ _ => ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / Real.log 2 ^ σ⁻¹, 1, by positivity, one_pos,
    fun _ => ⟨fun _ => 1, fun _ => one_pos, ?_⟩⟩
  intro Pr hPr S Pg DPg DyPg hc hP hw _ hNA
  have : IsProbabilityMeasure Pr := hPr.1
  have ht := UnitGreen.trivialCorrectors hd S hc
  refine ⟨fun _ _ => 1, measurable_const, fun _ => continuous_const,
    fun _ => osBound_of_le_const measurable_const hσ one_pos
      (Eventually.of_forall fun _ => le_rfl), fun _ _ => le_rfl, ?_, ?_⟩
  · intro a x y
    simp only [sub_self, abs_zero]
    exact Real.sqrt_nonneg _
  · intro α _ _
    filter_upwards [ht] with a ha
    intro x y t ht'
    have hg := gaussianDecay_nonneg (α := α) ht' (x - y)
    exact UnitGreen.parabolic_error hPr (hP a) ha ht' x y (hw a t ht' y)
      (by positivity) (by positivity)

def corollary_8_21_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < d →
  ∃ δ' C₀ : ℝ, 0 < δ' ∧ 0 < C₀ ∧ ∀ CA : ℝ → ℝ, ∃ C : ℝ → ℝ, (∀ α, 0 < C α) ∧
  ∃ C' : ℝ, 0 < C' ∧
  ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (S : HomogenizationData Pr) (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    (∀ e, ∀ᵐ a ∂Pr, Continuous ((S.corrector e).potential a)) →
    (∀ a, IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a)) →
    (∀ a t, 0 < t → ∀ y, HasWeakGradient univ (fun x => Pg a t x y) (fun x => DPg a t x y)) →
    (∀ a, HasGreenSemigroupProperty (Pg a)) →
    (∀ a, IsNashAronsonBounded Λ (Pg a) CA) →
  ∃ Y : Vec d → CoefficientField d Λ → ℝ,
    Measurable (fun p : Vec d × CoefficientField d Λ => Y p.1 p.2) ∧
    (∀ a, Continuous (fun y => Y y a)) ∧ (∀ y, OsBound Pr (Y y) σ C₀) ∧
    (∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ᵐ a ∂Pr,
      ∀ (x y : Vec d) (t : ℝ), 0 < t →
        (∀ k : Fin d, HasHeatAverage ((S.corrector (unitVector k)).potential a) t y) ∧
        (Y y a ≤ Real.sqrt t →
          |greenTwoScaleExpansion (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) t x y - Pg a t x y| +
            |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y)) ∧
        (Y y a ≤ Real.sqrt t → ∀ r : ℝ, Y x a ≤ r → r ≤ Real.sqrt t / 2 →
          MemLp (fun z => DPg a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DPg a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y)) ∧
        (min (Y x a) (Y y a) ≤ Real.sqrt t →
          |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y))) ∧
    ∀ᵐ a ∂Pr,
      ∀ DG : Vec d → Vec d → Vec d,
      (∀ y : Vec d, HasWeakGradient ({y}ᶜ) (fun x => ellipticGreenOf (Pg a) x y)
        (fun x => DG x y)) →
      ∀ y : Vec d, (∀ t : ℝ, 0 < t → ∀ k : Fin d,
        HasHeatAverage ((S.corrector (unitVector k)).potential a) t y) ∧
      ∃ c : ℝ, (2 < d → c = 0) ∧ ∀ x : Vec d, Y y a ≤ euclideanNorm (x - y) →
        HasEllipticGreenOf (Pg a) x y ∧
        HasHomogenizedEllipticGreen (homogenizedMatrix Pr) (x - y) ∧
        |ellipticGreenOf (Pg a) x y - c - homogenizedEllipticGreen (homogenizedMatrix Pr) (x - y)| ≤
          C' * euclideanNorm (x - y) ^ (-δ') * euclideanNorm (x - y) ^ (2 - (d : ℝ)) ∧
        ∀ r : ℝ, Y x a ≤ r → r ≤ euclideanNorm (x - y) / 2 →
          MemLp (fun z => DG z y -
            ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DG z y -
            ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) ≤
          C' * euclideanNorm (x - y) ^ (-δ') * euclideanNorm (x - y) ^ (1 - (d : ℝ))

theorem corollary_8_21_of_one_le : corollary_8_21_statement_of_one_le := by
  intro d Λ hd hΛ
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact corollary_8_21 d Λ hd hlt
  refine ⟨1, one_pos, fun σ hσ _ => ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1, 1 / Real.log 2 ^ σ⁻¹, one_pos, by positivity,
    fun _ => ⟨fun _ => 1, fun _ => one_pos, 1, one_pos, ?_⟩⟩
  intro Pr hPr S Pg DPg DyPg hc hP hw _ hNA
  have : IsProbabilityMeasure Pr := hPr.1
  have ht := UnitGreen.trivialCorrectors hd S hc
  refine ⟨fun _ _ => 1, measurable_const, fun _ => continuous_const,
    fun _ => osBound_of_le_const measurable_const hσ one_pos
      (Eventually.of_forall fun _ => le_rfl), ?_, ?_⟩
  · intro α _ _
    filter_upwards [ht] with a ha
    intro x y t ht'
    have hg := gaussianDecay_nonneg (α := α) ht' (x - y)
    exact UnitGreen.parabolic_error hPr (hP a) ha ht' x y (hw a t ht' y)
      (by positivity) (by positivity)
  · filter_upwards [ht] with a ha
    intro DG hDG y
    obtain ⟨c,hc',he⟩ := UnitGreen.elliptic hd hPr (hP a) (hNA a) y
    have hg := UnitGreen.elliptic_gradient hd hPr (hDG y) (c := c)
      (fun x hx => (he x hx).2.2)
    refine ⟨fun _ ht' => ha.average ht' y, c, hc', fun x hx => ?_⟩
    have hx' : 0 < euclideanNorm (x - y) := one_pos.trans_le hx
    obtain ⟨h1,h2,h3⟩ := he x hx'
    refine ⟨h1,h2,?_,fun r _ _ => UnitGreen.zero_error ?_ _ (by positivity)⟩
    · rw [h3, sub_self, abs_zero]
      positivity
    · filter_upwards [hg,ha.2] with z hz hz'
      have hp : 0 ≤ euclideanSq (z - y) := euclideanSq_nonneg _
      simp [ellipticGreenTwoScaleExpansionGrad, hz, hz',
        fun k => ha.cancel _ z y k hp]

end QSH
