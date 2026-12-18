import QuantitativeStochasticHomogenization.AppB.SteinLipschitzDensity
import PDEFoundation.Sobolev.W1p.Closure
import PDEFoundation.Measure.LpTendsto

/-!
# Passing the special-domain extension to Sobolev inputs

The smooth operator bound controls differences of approximants, so each
weak derivative has an Lᵖ limit. Weak differentiation is closed under
this convergence. The zeroth-order limit is identified with the integral
formula: on the interior it is the original input in Lᵖ, and on the
exterior the kernel has bounded compact support in the interior domain,
so convergence in L¹ on that sampling region gives pointwise convergence.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH.SteinLipschitz

variable {d k : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

private theorem family_sub {u v : Vec d → ℝ} {g h : List (Fin d) → Vec d → ℝ}
    (hu : IsWkp U p k u g) (hv : IsWkp U p k v h) :
    IsWkp U p k (fun x => u x-v x) (fun l x => g l x-h l x) := by
  refine ⟨?_,fun l hl => (hu.memLp l hl).sub (hv.memLp l hl), fun l i hl =>
    hasWeakPartialDerivative_sub (hu.weak l i hl) (hv.weak l i hl)⟩
  simp [hu.nil,hv.nil]

/-- Weak derivative families are unique up to almost-everywhere equality. -/
theorem family_ae_eq (hU : IsOpen U) {u v : Vec d → ℝ} {g h : List (Fin d) → Vec d → ℝ}
    (hu : IsWkp U p k u g) (hv : IsWkp U p k v h) (he : u =ᵐ[volume.restrict U] v) :
    ∀ l : List (Fin d), l.length ≤ k → g l =ᵐ[volume.restrict U] h l := by
  intro l
  induction l with
  | nil => simpa [hu.nil,hv.nil] using he
  | cons i l ih =>
    intro hl
    have hlt : l.length < k := by simp only [List.length_cons] at hl; omega
    have hh := HasWeakPartialDerivative.ae_eq hU (hu.weak l i hlt)
      (hasWeakPartialDerivative_congr_ae hU (hv.weak l i hlt) (ih hlt.le).symm EventuallyEq.rfl)
    exact (ae_restrict_iff' hU.measurableSet).2 hh

private theorem family_norm_congr {g h : List (Fin d) → Vec d → ℝ}
    (he : ∀ l : List (Fin d), l.length ≤ k → g l =ᵐ[volume.restrict U] h l) :
    wkpNorm U p k g = wkpNorm U p k h := by
  unfold wkpNorm
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun w _ => ?_
  exact eLpNorm_congr_ae (he _ (by simp; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

private theorem family_norm_tendsto (hp : 1 ≤ p) {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    {uSeq : ℕ → Vec d → ℝ} {gSeq : ℕ → List (Fin d) → Vec d → ℝ}
    (hu : IsWkp U p k u g) (hs : ∀ n, IsWkp U p k (uSeq n) (gSeq n))
    (ht : ∀ l : List (Fin d), l.length ≤ k →
      Tendsto (fun n => eLpNorm (fun x => gSeq n l x-g l x) p (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun n => wkpNorm U p k (gSeq n)) atTop (𝓝 (wkpNorm U p k g)) := by
  unfold wkpNorm
  refine tendsto_finsetSum _ fun j hj => tendsto_finsetSum _ fun w _ => ?_
  have hl : (List.ofFn (w : Fin j → Fin d)).length ≤ k := by simp; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact PDE.tendsto_eLpNorm_of_tendsto_sub hp (fun n => ((hs n).memLp _ hl).aestronglyMeasurable)
    (hu.memLp _ hl).aestronglyMeasurable (hu.memLp _ hl).eLpNorm_ne_top (ht _ hl)

/-- Weak differentiation is closed under convergence of all the members of
a Sobolev family. -/
theorem family_strongClosure (hp : 1 ≤ p) {g : List (Fin d) → Vec d → ℝ}
    {uSeq : ℕ → Vec d → ℝ} {gSeq : ℕ → List (Fin d) → Vec d → ℝ}
    (hs : ∀ n, IsWkp U p k (uSeq n) (gSeq n))
    (hg : ∀ l : List (Fin d), l.length ≤ k → MemLp (g l) p (volume.restrict U))
    (ht : ∀ l : List (Fin d), l.length ≤ k →
      Tendsto (fun n => eLpNorm (fun x => gSeq n l x-g l x) p (volume.restrict U)) atTop (𝓝 0)) :
    IsWkp U p k (g []) g := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  refine ⟨rfl,hg,fun l i hl => ?_⟩
  have hi (i : Fin d) : (i::l).length ≤ k := by simp; omega
  have H := PDE.HasWeakGradientOn.of_tendsto_eLpNorm (u := g l) (Du := fun x j => g (j::l) x)
    (uSeq := fun n => gSeq n l) (DuSeq := fun n x j => gSeq n (j::l) x)
    (hg l hl.le) (fun j => hg _ (hi j)) (fun n => (hs n).memLp l hl.le)
    (fun n j => (hs n).memLp _ (hi j))
    (fun n j ψ hsψ hcψ htψ => ((hs n).weak l j hl).2.2 ψ ⟨hsψ,hcψ,htψ⟩)
    (ht l hl.le) (fun j => ht _ (hi j))
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict ((hg l hl.le).locallyIntegrable hp),
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hg _ (hi i)).locallyIntegrable hp),
    fun ψ hψ => H i ψ hψ.1 hψ.2.1 hψ.2.2⟩

private theorem specialExtensionLinear_ae_sub (H : Depth d) {k : ℕ}
    {p : ℝ} (hp : 1 < p) {f g : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (l : List (Fin d)) (hl : l.length ≤ k) :
    smoothExtensionFamily H k (fun x => f x-g x) l =ᵐ[volume]
      fun x => smoothExtensionFamily H k f l x-smoothExtensionFamily H k g l x := by
  obtain ⟨C,hC,hb⟩ := specialExtension_smooth_bound H (le_rfl : k ≤ k) hp
  have hf1 := (hb hf hfc).1
  have hg1 := (hb hg hgc).1
  have hfg := (hb (hf.sub hg) (hfc.sub hgc)).1
  obtain ⟨E,hE⟩ := exists_specialExtensionLinear H k
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp.le
  have hfA := admissible_of_memLp H hq ((hf.continuous.memLp_of_hasCompactSupport hfc).restrict H.interior)
  have hgA := admissible_of_memLp H hq ((hg.continuous.memLp_of_hasCompactSupport hgc).restrict H.interior)
  have he : specialExtension H k (fun x => f x-g x) =
      fun x => specialExtension H k f x-specialExtension H k g x := by
    change specialExtension H k (f-g) = specialExtension H k f - specialExtension H k g
    rw [← hE _ ((admissibleFunctions H).sub_mem hfA hgA),← hE f hfA,← hE g hgA]
    exact map_sub E f g
  simpa only [Measure.restrict_univ] using (family_ae_eq isOpen_univ hfg (family_sub hf1 hg1)
    (Eventually.of_forall fun x => congrFun he x) l hl)

/-- Differences of extended approximants converge in every derivative
seminorm, hence each derivative sequence is Cauchy in Lᵖ. -/
private theorem smoothExtension_cauchy (H : Depth d) {k m : ℕ} (hm : m ≤ k) {p : ℝ} (hp : 1 < p)
    {φ : ℕ → Vec d → ℝ} (hφ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) (hφc : ∀ n, HasCompactSupport (φ n))
    {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} (_hu : IsWkp H.interior (ENNReal.ofReal p) m u g)
    (hT : ∀ l : List (Fin d), l.length ≤ m → Tendsto (fun n => eLpNorm (fun x => listDerivative l (φ n) x-g l x)
      (ENNReal.ofReal p) (volume.restrict H.interior)) atTop (𝓝 0)) :
    ∃ G : List (Fin d) → Vec d → ℝ, (∀ l, l.length ≤ m → MemLp (G l) (ENNReal.ofReal p) volume) ∧
      (∀ l, l.length ≤ m → Tendsto (fun n => eLpNorm (fun x => smoothExtensionFamily H k (φ n) l x-G l x)
        (ENNReal.ofReal p) volume) atTop (𝓝 0)) := by
  classical
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp.le
  let : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨C,hC,hb⟩ := specialExtension_smooth_bound H hm hp
  let F := fun n => smoothExtensionFamily H k (φ n)
  have hFM (n : ℕ) (l : List (Fin d)) (hl : l.length ≤ m) : MemLp (F n l) q volume := by
    simpa using ((hb (hφ n) (hφc n)).1.memLp l hl)
  let a := fun n => wkpNorm H.interior q m (fun l x => listDerivative l (φ n) x-g l x)
  have ha : Tendsto a atTop (𝓝 0) := by
    unfold a wkpNorm
    have h := tendsto_finsetSum (Finset.range (m+1)) fun j hj =>
      tendsto_finsetSum (Finset.univ : Finset (Fin j → Fin d)) fun w _ =>
        hT (List.ofFn w) (by simp; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    simpa using h
  have hdist (l : List (Fin d)) (hl : l.length ≤ m) (n n' : ℕ) :
      edist ((hFM n l hl).toLp (F n l)) ((hFM n' l hl).toLp (F n' l)) ≤ ENNReal.ofReal C * (a n + a n') := by
    rw [Lp.edist_toLp_toLp]
    have he := specialExtensionLinear_ae_sub H hp (hφ n) (hφ n') (hφc n) (hφc n') l (hl.trans hm)
    change eLpNorm (fun x => F n l x - F n' l x) q volume ≤ _
    rw [eLpNorm_congr_ae he.symm]
    have hcomponent := component_le_norm (U := univ) (p := q)
      (smoothExtensionFamily H k (fun x => φ n x-φ n' x)) l hl
    rw [Measure.restrict_univ] at hcomponent
    refine hcomponent.trans ?_
    refine ((hb ((hφ n).sub (hφ n')) ((hφc n).sub (hφc n'))).2.trans (mul_le_mul_right ?_ _))
    unfold a wkpNorm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    change eLpNorm (listDerivative (List.ofFn w) (fun x => φ n x - φ n' x)) q (volume.restrict H.interior) ≤ _
    rw [listDerivative_sub_smooth (hφ n) (hφ n')]
    let A := fun x => listDerivative (List.ofFn w) (φ n) x-g (List.ofFn w) x
    let B := fun x => listDerivative (List.ofFn w) (φ n') x-g (List.ofFn w) x
    have he : (fun x => listDerivative (List.ofFn w) (φ n) x-listDerivative (List.ofFn w) (φ n') x) =
        A + (-B) := by
      funext x
      change listDerivative (List.ofFn w) (φ n) x-listDerivative (List.ofFn w) (φ n') x = A x + (-B x)
      dsimp [A,B]
      ring
    rw [he]
    change eLpNorm (A+(-B)) q (volume.restrict H.interior) ≤ eLpNorm A q _ + eLpNorm B q _
    exact (eLpNorm_add_le hq).trans_eq (by rw [eLpNorm_neg])
  have hLimits (l : List (Fin d)) (hl : l.length ≤ m) : ∃ G : Vec d → ℝ, MemLp G q volume ∧
      Tendsto (fun n => eLpNorm (fun x => F n l x-G x) q volume) atTop (𝓝 0) := by
    let v := fun n => (hFM n l hl).toLp (F n l)
    have hc : CauchySeq v := by
      refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
      have ht : Tendsto (fun n => ENNReal.ofReal C * a n) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul ha (Or.inr ENNReal.ofReal_ne_top)
      obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (Iio_mem_nhds (ENNReal.half_pos hε.ne')))
      refine ⟨N,fun n hn m hm => (hdist l hl n m).trans_lt ?_⟩
      rw [mul_add]
      exact (ENNReal.add_lt_add (hN n hn) (hN m hm)).trans_le (ENNReal.add_halves ε).le
    obtain ⟨v0,hv0⟩ := cauchySeq_tendsto_of_complete hc
    have hvM := Lp.memLp v0
    refine ⟨v0,hvM,?_⟩
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => hFM n l hl) _ hvM).1
      (by rw [Lp.toLp_coeFn v0 hvM]; exact hv0)
  have hLimits' (l : List (Fin d)) : ∃ G : Vec d → ℝ, l.length ≤ m →
      MemLp G q volume ∧ Tendsto (fun n => eLpNorm (fun x => F n l x-G x) q volume) atTop (𝓝 0) := by
    by_cases h : l.length ≤ m
    · obtain ⟨G,hG,hGt⟩ := hLimits l h
      exact ⟨G,fun _ => ⟨hG,hGt⟩⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose G hG using hLimits'
  exact ⟨G,fun l hl => (hG l hl).1,fun l hl => (hG l hl).2⟩

/-- A sampling cube is a finite-volume subset of the interior. Thus Lᵖ
convergence on the interior implies L¹ convergence on each such cube. -/
private theorem sampling_L1_tendsto (H : Depth d) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : Vec d → ℝ} {φ : ℕ → Vec d → ℝ}
    (hf : MemLp f q (volume.restrict H.interior)) (hφ : ∀ n, MemLp (φ n) q (volume.restrict H.interior))
    (ht : Tendsto (fun n => eLpNorm (fun x => φ n x-f x) q (volume.restrict H.interior)) atTop (𝓝 0))
    {y : Vec d} (hy : y ∈ H.exterior) :
    Tendsto (fun n => ∫ z in H.sampleCube y, |φ n z-f z|) atTop (𝓝 0) := by
  let U := H.sampleCube y
  let μ := volume.restrict U
  have hμ := Measure.restrict_mono (H.sample_inside hy) (le_rfl : (volume : Measure (Vec d)) ≤ volume)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hM (n : ℕ) : MemLp (fun x => φ n x-f x) q μ := ((hφ n).sub hf).mono_measure hμ
  have h1 (n : ℕ) : Integrable (fun x => φ n x-f x) μ := (hM n).integrable hq
  let V := μ univ ^ (1 / (1:ℝ≥0∞).toReal-1/q.toReal)
  have hV : V ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    simp only [ENNReal.toReal_one,div_one]
    by_cases hqT : q = ⊤
    · simp [hqT]
    · have hqr : 1 ≤ q.toReal := by
        have := ENNReal.toReal_mono hqT hq
        simpa using this
      exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hqr)).2 hqr)
  have hB (n : ℕ) : ∫ z in U, |φ n z-f z| ≤
      (eLpNorm (fun x => φ n x-f x) q (volume.restrict H.interior) * V).toReal := by
    have he : ENNReal.ofReal (∫ z in U, |φ n z-f z|) = eLpNorm (fun x => φ n x-f x) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm (h1 n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm (h1 n)]
      rfl
    refine le_trans ?_ (ENNReal.toReal_mono (ENNReal.mul_ne_top ((hφ n).sub hf).eLpNorm_ne_top hV)
      ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (hM n).aestronglyMeasurable).trans
        (mul_le_mul_left (eLpNorm_mono_measure _ hμ) _)))
    rw [← he,ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]
  have hVt := ENNReal.Tendsto.mul_const ht (Or.inr hV)
  have hR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by simpa using hVt)
  exact squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) hB hR

/-- The limit of the raw exterior values is the exterior integral of the
limit datum. No global pointwise representative assumption is used. -/
private theorem specialExtension_exterior_tendsto (H : Depth d) (k : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : Vec d → ℝ} {φ : ℕ → Vec d → ℝ}
    (hf : MemLp f q (volume.restrict H.interior)) (hφ : ∀ n, MemLp (φ n) q (volume.restrict H.interior))
    (ht : Tendsto (fun n => eLpNorm (fun x => φ n x-f x) q (volume.restrict H.interior)) atTop (𝓝 0))
    {y : Vec d} (hy : y ∈ H.exterior) : Tendsto (fun n => specialExtension H k (φ n) y) atTop
      (𝓝 (specialExtension H k f y)) := by
  obtain ⟨C,hC,hb⟩ := exteriorIntegral_deriv_bound H k 0
  have hI (n : ℕ) : LocallyIntegrable (H.interior.indicator (φ n)) volume := admissible_of_memLp H hq (hφ n)
  have hfI : LocallyIntegrable (H.interior.indicator f) volume := admissible_of_memLp H hq hf
  have hB (n : ℕ) : ‖specialExtension H k (φ n) y-specialExtension H k f y‖ ≤
      C * (H.h y)⁻¹^d * ∫ z in H.sampleCube y, |φ n z-f z| := by
    rw [specialExtension,ite_eq_left hy,specialExtension,ite_eq_left hy,
      ← exteriorIntegral_sub H k (hI n) hfI hy]
    have h := hb ((hI n).sub hfI) y hy
    rw [norm_iteratedFDeriv_zero,add_zero] at h
    refine h.trans_eq ?_
    congr 1
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
    simp [indicator_of_mem (H.sample_inside hy hz)]
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hB
    (by simpa using (sampling_L1_tendsto H hq hf hφ ht hy).const_mul (C*(H.h y)⁻¹^d)))

/-- Exact special-domain extension theorem for compactly supported data. -/
theorem specialExtension_supported_bound (H : Depth d) {k m : ℕ} (hm : m ≤ k) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ},
      IsWkp H.interior (ENNReal.ofReal p) m u g →
      (∃ K : Set (Vec d), IsCompact K ∧ ∀ x ∉ K, u x = 0) →
      ∃ G : List (Fin d) → Vec d → ℝ, IsWkp univ (ENNReal.ofReal p) m (specialExtension H k u) G ∧
        wkpNorm univ (ENNReal.ofReal p) m G ≤ ENNReal.ofReal C * wkpNorm H.interior (ENNReal.ofReal p) m g := by
  obtain ⟨C,hC,hb⟩ := specialExtension_smooth_bound H hm hp
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp.le
  refine ⟨C,hC,fun {u} {g} hu hK => ?_⟩
  obtain ⟨K,hKc,huK⟩ := hK
  obtain ⟨φ,hφ,hφc,hT⟩ := exists_smoothApprox_special H hq ENNReal.ofReal_ne_top hu hKc huK
  obtain ⟨G,hG,hGt⟩ := smoothExtension_cauchy H hm hp hφ hφc hu hT
  let F := fun n => smoothExtensionFamily H k (φ n)
  have hF (n : ℕ) : IsWkp univ q m (specialExtension H k (φ n)) (F n) := (hb (hφ n) (hφc n)).1
  have hWu : IsWkp univ q m (G []) G := family_strongClosure hq hF
    (fun l hl => by simpa using hG l hl) (fun l hl => by simpa using hGt l hl)
  have hB : wkpNorm univ q m G ≤ ENNReal.ofReal C * wkpNorm H.interior q m g := by
    have hA := family_norm_tendsto hq hWu hF (fun l hl => by simpa using hGt l hl)
    have hTn := family_norm_tendsto hq hu (fun n => smooth_family (hφ n) (hφc n) H.interior q m) hT
    exact le_of_tendsto_of_tendsto' hA (ENNReal.Tendsto.const_mul hTn (Or.inr ENNReal.ofReal_ne_top))
      (fun n => (hb (hφ n) (hφc n)).2)
  have h0 : Tendsto (fun n => eLpNorm (fun x => specialExtension H k (φ n) x-G [] x) q volume) atTop (𝓝 0) := by
    simpa [F,smoothExtensionFamily_nil] using hGt [] (by simp)
  have hTu : Tendsto (fun n => eLpNorm (fun x => φ n x-u x) q (volume.restrict H.interior)) atTop (𝓝 0) := by
    simpa [hu.nil,listDerivative] using hT [] (by simp)
  have hI : G [] =ᵐ[volume.restrict H.interior] u := by
    have hR : Tendsto (fun n => eLpNorm (fun x => φ n x-G [] x) q (volume.restrict H.interior)) atTop (𝓝 0) := by
      have he (n : ℕ) : (fun x => φ n x-G [] x) =ᵐ[volume.restrict H.interior]
          fun x => specialExtension H k (φ n) x-G [] x :=
        (ae_restrict_mem H.interior_open.measurableSet).mono fun x hx => by
          change φ n x - G [] x = specialExtension H k (φ n) x - G [] x
          rw [specialExtension_on_interior H k (φ n) hx]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
      rw [eLpNorm_congr_ae (he n)]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    exact PDE.ae_eq_of_tendsto_eLpNorm_sub hq (fun n => (hφ n).continuous.aestronglyMeasurable)
      ((hG [] (by simp)).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (by simpa [hu.nil] using (hu.memLp [] (by simp)).aestronglyMeasurable) hR hTu
  obtain ⟨ns,hns,hAE⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le hq).ne' h0).exists_seq_tendsto_ae
  have hEq : G [] =ᵐ[volume] specialExtension H k u := by
    have hz : ∀ᵐ y ∂(volume : Measure (Vec d)), H.h y ≠ 0 := ae_iff.2 (by simpa using H.zero_level_null)
    filter_upwards [hAE,hz,(ae_restrict_iff' H.interior_open.measurableSet).1 hI] with y hy hz hiy
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · rw [specialExtension_on_interior H k u hneg]
      exact hiy hneg
    · exact tendsto_nhds_unique hy ((specialExtension_exterior_tendsto H k hq
        (by simpa [hu.nil] using hu.memLp [] (by simp))
        (fun n => (hφ n).continuous.memLp_of_hasCompactSupport (hφc n) |>.restrict H.interior) hTu hpos).comp
        hns.tendsto_atTop)
  let G' := fun l => if l = [] then specialExtension H k u else G l
  have he' (l : List (Fin d)) : G l =ᵐ[volume] G' l := by
    by_cases hl : l = []
    · subst l; simpa [G'] using hEq
    · simp [G',hl]
  refine ⟨G',⟨by simp [G'],fun l hl => (hWu.memLp l hl).ae_eq (ae_restrict_of_ae (he' l)),
    fun l i hl => (hWu.weak l i hl).congr_ae (ae_restrict_of_ae (he' l)) (ae_restrict_of_ae (he' (i::l)))⟩,?_⟩
  rw [← family_norm_congr (fun l _ => ae_restrict_of_ae (he' l))]
  exact hB

end QSH.SteinLipschitz
