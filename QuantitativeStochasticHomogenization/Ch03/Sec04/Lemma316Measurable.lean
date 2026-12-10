import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability

/-!
# Lemma 3.16: the jointly measurable version of the correctors

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Definitions 3.14-3.15 and Lemma 3.16 (AKM 6900-6969).

FILL (joint measurability, lc-chk3 qa-228 item 1). Filled gap: B × F-measurability of
Definition 3.14, asserted in Lemma 3.16 (AKM 6929-6933), not proved in the print.

The printed corrector of slope `e` is fixed, for each coefficient field `a`, by step S3 of the proof
of Lemma 3.16: `e + ∇φ_e` is the gradient of the element of `A₁` whose difference with `e·x` is
sublinear, and that element exists and is unique (Theorem 3.8 (i)_1, (ii)_1). The property is
`IsS3CorrectorGradient e a g`:

* existence: some `w ∈ A₁(a)` has gradient `g` and `w - e·x` sublinear;
* uniqueness: every `w ∈ A₁(a)` with `w - e·x` sublinear has gradient `g`.

`exists_measurable_version_of_S3`: if `g a` has this property for almost every `a`, then
`(a, x) ↦ g a x - e` has a jointly measurable version, equal to it for almost every `a` and almost
every `x`. This is the measurable version of Definition 3.14 for the printed correctors. The
statement is for any field with the S3 properties, so it does not depend on how the S3 corrector is
built. The proof is the argument of `highContrastCorrectorMeasurable`, with the two uses of the
external theorem (existence and uniqueness on the fiber) replaced by the S3 properties.

* The coefficient field is encoded in the Polish space `∏ₙ L²([−n, n]^d)`
  (`coarseGaussian_hencoding`; `Metric.closedBall 0 n` is the cube `[−n, n]^d` for the sup norm
  of `Vec d`).
* The pairs of a field and an element of `A₁` with sublinear part form a Borel set `Γ`
  (`coarseGaussian_hgraph`, `coarseGaussian_hfiber`).
* By S3, `{g ∈ B}` is, up to a null set, the preimage of the projection of `Γ ∩ {v ∈ B}`, an
  analytic set, hence null measurable.
* A jointly measurable representative comes from `coarseGaussian_hrepresentative`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `w - e·x` is sublinear: `R⁻¹ ‖w - e·x‖_{L̲²(B_R)} → 0`. -/
def HarmonicA1.SublinearFrom {Λ : ℝ} {a : CoefficientField d Λ} (w : HarmonicA1 a)
    (e : Vec d) : Prop :=
  Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (⨍ x in ball 0 R, (w.potential x - dot e x) ^ 2))
    atTop (𝓝 0)

/-- (fill) An analytic set in a Polish Borel space is null measurable for every finite measure:
its indicator has analytic strict upper level sets
(`aestronglyMeasurable_of_analyticSet_upperCuts`). -/
theorem nullMeasurableSet_of_analyticSet_lemma316 {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {T : Set X} (hT : AnalyticSet T) :
    NullMeasurableSet T ν := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let J : X → ℝ := T.indicator fun _ => 1
  have hJ : ∀ t : ℝ, AnalyticSet {x | t < J x} := by
    intro t
    by_cases h0 : t < 0
    · have : {x | t < J x} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, J]
        by_cases hx : x ∈ T
        · rw [Set.indicator_of_mem hx]; linarith
        · rw [Set.indicator_of_notMem hx]; exact h0
      rw [this]
      exact MeasurableSet.univ.analyticSet
    · by_cases h1 : t < 1
      · have : {x | t < J x} = T := by
          ext x
          simp only [Set.mem_ofPred_eq, J]
          by_cases hx : x ∈ T
          · rw [Set.indicator_of_mem hx]; exact ⟨fun _ => hx, fun _ => h1⟩
          · rw [Set.indicator_of_notMem hx]
            exact ⟨fun h => absurd h (by linarith), fun h => absurd h hx⟩
        rw [this]
        exact hT
      · have : {x | t < J x} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, J]
          by_cases hx : x ∈ T
          · rw [Set.indicator_of_mem hx]; linarith
          · rw [Set.indicator_of_notMem hx]; linarith
        rw [this]
        exact MeasurableSet.empty.analyticSet
  have hJm := aestronglyMeasurable_of_analyticSet_upperCuts ν J hJ
  have hpre : {x | (1 / 2 : ℝ) < J x} = T := by
    ext x
    simp only [Set.mem_ofPred_eq, J]
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx]
      exact ⟨fun _ => hx, fun _ => by norm_num⟩
    · rw [Set.indicator_of_notMem hx]
      exact ⟨fun h => absurd h (by norm_num), fun h => absurd h hx⟩
  rw [← hpre]
  exact hJm.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi

/-- **Step S3 of the proof of Lemma 3.16** (AKM 6939-6947) for one coefficient field: `g` is the
gradient of the element of `A₁(a)` with sublinear difference to `e·x`, and that element exists and
its gradient is unique. -/
def IsS3CorrectorGradient {Λ : ℝ} (e : Vec d) (a : CoefficientField d Λ) (g : Vec d → Vec d) :
    Prop :=
  (∃ w : HarmonicA1 a, (∀ᵐ x ∂volume, w.grad x = g x) ∧ w.SublinearFrom e) ∧
    ∀ w : HarmonicA1 a, w.SublinearFrom e → ∀ᵐ x ∂volume, w.grad x = g x

/-- FILL (joint measurability, lc-chk3 qa-228 item 1). Filled gap: B × F-measurability of
Definition 3.14, asserted in Lemma 3.16 (AKM 6929-6933), not proved in the print.

**The S3 corrector gradients have a jointly measurable version**: if, for almost every `a`,
`g a = e + ∇φ_e(a)` is fixed by step S3 (membership in `A₁` and sublinearity, with existence and
uniqueness), then there is a jointly measurable `G` with `G(a, x) = g a x - e` for almost every `a`
and almost every `x`. -/
theorem exists_measurable_version_of_S3 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (e : Vec d)
    (gfull : CoefficientField d Λ → Vec d → Vec d)
    (hS3 : ∀ᵐ a ∂P, IsS3CorrectorGradient e a (gfull a)) :
    ∃ G : CoefficientField d Λ × Vec d → Vec d, Measurable G ∧
      ∀ᵐ a ∂P, ∀ᵐ x ∂volume, G (a, x) = gfull a x - e := by
  classical
  have : NeZero d := ⟨by omega⟩
  let μ := fun n : ℕ => volume.restrict (Metric.closedBall (0 : Vec d) (n : ℝ))
  let E := ∀ n : ℕ, Fin d → Fin d → Lp ℝ 2 (μ n)
  let F := ∀ n : ℕ, Lp ℝ 2 (μ n) × (Fin d → Lp ℝ 2 (μ n))
  let Fg := ∀ n : ℕ, Fin d → Lp ℝ 2 (μ n)
  let W := ∀ n : ℕ, Lp ℝ 2 (μ n)
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let (n : ℕ) : IsSeparable (μ n) := by dsimp [μ]; infer_instance
  let (n : ℕ) : SecondCountableTopology (Lp ℝ 2 (μ n)) := inferInstance
  let : SecondCountableTopology E := inferInstance
  let : SecondCountableTopology F := inferInstance
  let : SecondCountableTopology Fg := inferInstance
  let : SecondCountableTopology W := inferInstance
  let : MeasurableSpace E := borel E
  let : MeasurableSpace F := borel F
  let : MeasurableSpace Fg := borel Fg
  let : MeasurableSpace W := borel W
  let : BorelSpace E := ⟨rfl⟩
  let : BorelSpace F := ⟨rfl⟩
  let : BorelSpace Fg := ⟨rfl⟩
  let : BorelSpace W := ⟨rfl⟩
  obtain ⟨Cenc, hPolish, hCm, hCa⟩ := coarseGaussian_hencoding (d := d) (K := Λ) (by linarith)
  let : PolishSpace E := hPolish
  let : PolishSpace F := inferInstance
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  let G := {s : E × F |
    (∀ (n : ℕ) (φ : Vec d → ℝ), IsSpatialTest Set.univ φ →
      tsupport φ ⊆ Metric.closedBall (0 : Vec d) n →
      (∀ i : Fin d,
        (∫ x in Metric.closedBall (0 : Vec d) n, (s.2 n).1 x * coordinateDerivative i φ x) =
          -(∫ x in Metric.closedBall (0 : Vec d) n, (s.2 n).2 i x * φ x)) ∧
      (∑ i, ∑ j, ∫ x in Metric.closedBall (0 : Vec d) n,
        coordinateDerivative i φ x * s.1 n i j x * (s.2 n).2 j x) = 0) ∧
    (∀ n m : ℕ, ((s.2 n).1 : Vec d → ℝ) =ᵐ[volume.restrict
      (Metric.closedBall (0 : Vec d) n ∩ Metric.closedBall (0 : Vec d) m)] (s.2 m).1) ∧
    (∀ (n m : ℕ) (i : Fin d), ((s.2 n).2 i : Vec d → ℝ) =ᵐ[volume.restrict
      (Metric.closedBall (0 : Vec d) n ∩ Metric.closedBall (0 : Vec d) m)] (s.2 m).2 i) ∧
    Tendsto (fun n : ℕ => ‖(s.2 n).1‖ ^ 2 / (n : ℝ) ^ (d + 4)) atTop (𝓝 0)}
  obtain ⟨hG, -⟩ : MeasurableSet G ∧ ∀ A : E, (A, fun _ => (0, fun _ => 0)) ∈ G :=
    coarseGaussian_hgraph d
  have hfiber (a : CoefficientField d Λ) (v : F) : (Cenc a, v) ∈ G ↔
      ∃ w : HarmonicA1 a, ∀ n, (v n).1 =ᵐ[μ n] w.potential ∧
        ∀ i, (v n).2 i =ᵐ[μ n] (fun x => w.grad x i) :=
    coarseGaussian_hfiber (by linarith) a (Cenc a) (hCa a) (fun n => (v n).1) (fun n => (v n).2)
  -- the linear function of slope `e` on the cubes `[−n, n]^d`
  have hℓ (n : ℕ) : MemLp (fun x : Vec d => dot e x) 2 (μ n) :=
    (memLp_dot_ball e (((d : ℝ) + 1) * ((n : ℝ) + 1))).mono_measure
      (Measure.restrict_mono (closedBall_subset_ball_dimension n) le_rfl)
  let ℓ : ∀ n : ℕ, Lp ℝ 2 (μ n) := fun n => (hℓ n).toLp (fun x => dot e x)
  let S := {v : F | Tendsto (fun n : ℕ => ‖(v n).1 - ℓ n‖ ^ 2 / (n : ℝ) ^ (d + 2)) atTop (𝓝 0)}
  have hS : MeasurableSet S := by
    apply measurableSet_tendsto_fun (g := fun _ => (0 : ℝ))
    · intro n
      have hn : Continuous (fun v : F => ‖(v n).1 - ℓ n‖ ^ 2 / (n : ℝ) ^ (d + 2)) := by fun_prop
      exact hn.measurable
    · exact measurable_const
  let Γ := G ∩ Prod.snd ⁻¹' S
  have hΓ : MeasurableSet Γ := hG.inter (hS.preimage measurable_snd)
  -- the norm of `v n - ℓ n` for a potential `e·x + u`
  have hnorm (n : ℕ) (f : Lp ℝ 2 (μ n)) (u : Vec d → ℝ)
      (hf : f =ᵐ[μ n] fun x => dot e x + u x) :
      ‖f - ℓ n‖ ^ 2 = ∫ x in Metric.closedBall (0 : Vec d) n, u x ^ 2 := by
    refine norm_sq_eq_integral_of_ae_eq ?_
    filter_upwards [Lp.coeFn_sub f (ℓ n), hf, (hℓ n).coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    ring
  -- uniqueness on the fiber: step S3
  have hunique (a : CoefficientField d Λ) (hb : IsS3CorrectorGradient e a (gfull a)) (v : F)
      (hv : (Cenc a, v) ∈ Γ) :
      ∀ n i, (v n).2 i =ᵐ[μ n] fun x => gfull a x i := by
    obtain ⟨hvG, hvS⟩ := hv
    obtain ⟨w, hw⟩ := (hfiber a v).mp hvG
    have hloc : ∀ R : ℝ, 0 < R →
        MemLp (fun x => w.potential x - dot e x) 2 (volume.restrict (ball 0 R)) := fun R hR =>
      (w.memLp_sub_dot e hR).1
    have hA : Tendsto (fun n : ℕ => (∫ x in Metric.closedBall (0 : Vec d) n,
        (w.potential x - dot e x) ^ 2) / (n : ℝ) ^ (d + 2)) atTop (𝓝 0) := by
      refine hvS.congr fun n => ?_
      rw [hnorm n (v n).1 (fun x => w.potential x - dot e x) ?_]
      filter_upwards [(hw n).1] with x hx
      simp only [hx]
      ring
    have hsub : w.SublinearFrom e :=
      sublinear_uncentered_of_centered _ hloc (tendsto_sublinear_of_closedBall hloc hA)
    have hg_eq := hb.2 w hsub
    intro n i
    filter_upwards [(hw n).2 i, ae_restrict_of_ae hg_eq] with x h1 h2
    rw [h1, h2]
  -- existence on the fiber: step S3
  have hexists (a : CoefficientField d Λ) (hb : IsS3CorrectorGradient e a (gfull a)) :
      ∃ v : F, (Cenc a, v) ∈ Γ ∧ ∀ n i, (v n).2 i =ᵐ[μ n] fun x => gfull a x i := by
    obtain ⟨w, hwg, hsub⟩ := hb.1
    have hu : ∀ R : ℝ, 0 < R →
        MemLp (fun x => w.potential x - dot e x) 2 (volume.restrict (ball 0 R)) := fun R hR =>
      (w.memLp_sub_dot e hR).1
    obtain ⟨U, H, hUH⟩ := coarseGaussian_hclasses w
    let v : F := fun n => (U n, H n)
    have hvG : (Cenc a, v) ∈ G := (hfiber a v).mpr ⟨w, hUH⟩
    have hvS : v ∈ S := by
      have h := tendsto_closedBall_of_sublinear hu hsub
      refine h.congr fun n => ?_
      rw [hnorm n (U n) (fun x => w.potential x - dot e x) ?_]
      filter_upwards [(hUH n).1] with x hx
      simp only [hx]
      ring
    refine ⟨v, ⟨hvG, hvS⟩, fun n i => ?_⟩
    filter_upwards [(hUH n).2 i, ae_restrict_of_ae hwg] with x hx hx'
    rw [hx, hx']
  -- the gradient as an element of `∏ₙ L²([−n, n]^d)^d`
  let ĝ : CoefficientField d Λ → Fg := fun a =>
    if h : ∀ n i, MemLp (fun x => gfull a x i) 2 (μ n) then
      fun n i => (h n i).toLp (fun x => gfull a x i)
    else 0
  have hĝ (a : CoefficientField d Λ) (hb : IsS3CorrectorGradient e a (gfull a)) :
      ∀ n i, ĝ a n i =ᵐ[μ n] fun x => gfull a x i := by
    obtain ⟨v, -, hv⟩ := hexists a hb
    have hm : ∀ n i, MemLp (fun x => gfull a x i) 2 (μ n) := fun n i =>
      (Lp.memLp ((v n).2 i)).ae_eq (hv n i)
    have hĝa : ĝ a = fun n i => (hm n i).toLp (fun x => gfull a x i) :=
      dite_eq_left_of_eq_true (eq_true hm)
    intro n i
    rw [hĝa]
    exact (hm n i).coeFn_toLp
  -- the events `{ĝ ∈ B}` are null measurable
  have hnull : NullMeasurable ĝ P := by
    intro B hB
    let B' : Set F := {v | (fun n i => (v n).2 i : Fg) ∈ B}
    have hB' : MeasurableSet B' := by
      have hc : Continuous (fun v : F => (fun n i => (v n).2 i : Fg)) := by fun_prop
      exact hc.measurable hB
    let T : Set E := Prod.fst '' (Γ ∩ Prod.snd ⁻¹' B')
    have hT : AnalyticSet T := (hΓ.inter (hB'.preimage measurable_snd)).analyticSet_image
      measurable_fst
    have hTnull : NullMeasurableSet T (P.map Cenc) :=
      nullMeasurableSet_of_analyticSet_lemma316 (P.map Cenc) hT
    have hqmp : Measure.QuasiMeasurePreserving Cenc P (P.map Cenc) :=
      ⟨hCm, Measure.AbsolutelyContinuous.rfl⟩
    refine (hTnull.preimage hqmp).congr ?_
    filter_upwards [hS3] with a hb
    apply propext
    constructor
    · rintro ⟨⟨A, v⟩, ⟨hAv, hvB⟩, hA⟩
      change A = Cenc a at hA
      subst hA
      have hv := hunique a hb v hAv
      change ĝ a ∈ B
      have heq : (fun n i => (v n).2 i : Fg) = ĝ a := by
        funext n i
        exact Lp.ext ((hv n i).trans (hĝ a hb n i).symm)
      change (fun n i => (v n).2 i : Fg) ∈ B at hvB
      rwa [← heq]
    · intro ha
      obtain ⟨v, hvΓ, hv⟩ := hexists a hb
      refine ⟨(Cenc a, v), ⟨hvΓ, ?_⟩, rfl⟩
      change (fun n i => (v n).2 i : Fg) ∈ B
      have heq : (fun n i => (v n).2 i : Fg) = ĝ a := by
        funext n i
        exact Lp.ext ((hv n i).trans (hĝ a hb n i).symm)
      rw [heq]
      exact ha
  have hae : AEMeasurable ĝ P := hnull.aemeasurable
  -- a jointly measurable representative
  obtain ⟨Rep, hRep, hRepa⟩ := coarseGaussian_hrepresentative d
  let Gm : CoefficientField d Λ × Vec d → Vec d := fun p i =>
    Rep (fun n => hae.mk ĝ p.1 n i) p.2 - e i
  refine ⟨Gm, ?_, ?_⟩
  · refine measurable_pi_iff.mpr fun i => ?_
    have hproj : Continuous (fun f : Fg => (fun n => f n i : W)) := by fun_prop
    have hm : Measurable (fun p : CoefficientField d Λ × Vec d =>
        ((fun n => hae.mk ĝ p.1 n i : W), p.2)) :=
      ((hproj.measurable.comp hae.measurable_mk).comp measurable_fst).prodMk measurable_snd
    exact (hRep.comp hm).sub measurable_const
  · filter_upwards [hS3, hae.ae_eq_mk] with a hb hmk
    have hrep : ∀ i, (fun x => Rep (fun n => hae.mk ĝ a n i) x) =ᵐ[volume]
        fun x => gfull a x i := by
      intro i
      refine hRepa _ _ fun n => ?_
      rw [← hmk]
      exact hĝ a hb n i
    filter_upwards [ae_all_iff.mpr hrep] with x hx
    funext i
    simp only [Gm, hx i, Pi.sub_apply]

end QSH
