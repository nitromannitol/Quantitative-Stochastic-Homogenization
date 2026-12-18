import QuantitativeStochasticHomogenization.AppB.HigherFractionalSampling
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub

/-!
# The common-order extension interpolation estimate

Use the same linear operator on an order-m difference and on the order
m+1 approximant. Equality of their weak derivative families identifies
the order-m derivative of the extended datum. A translation estimate is
then controlled by the two adjacent integer Sobolev bounds.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH
open SteinLipschitz
variable {d : ℕ}

theorem eLpNorm_family_le_wkpNorm {U : Set (Vec d)} {p : ℝ≥0∞} {k : ℕ}
    (G : List (Fin d) → Vec d → ℝ) {l : List (Fin d)} (hl : l.length ≤ k) :
    eLpNorm (G l) p (volume.restrict U) ≤ wkpNorm U p k G := by
  unfold wkpNorm
  refine (show eLpNorm (G l) p (volume.restrict U) ≤
      ∑ w : Fin l.length → Fin d,eLpNorm (G (List.ofFn w)) p (volume.restrict U) by
    simpa only [List.ofFn_get] using (Finset.single_le_sum
      (f := fun w : Fin l.length → Fin d => eLpNorm (G (List.ofFn w)) p (volume.restrict U))
      (fun _ _ => bot_le) (Finset.mem_univ l.get))).trans ?_
  exact Finset.single_le_sum
    (f := fun j : ℕ => ∑ w : Fin j → Fin d, eLpNorm (G (List.ofFn w)) p (volume.restrict U))
    (fun _ _ => bot_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))

/-- Weak derivative family for subtraction. -/
theorem IsWkp.sub_family {U : Set (Vec d)} {p : ℝ≥0∞} {k : ℕ}
    {u v : Vec d → ℝ} {G H : List (Fin d) → Vec d → ℝ}
    (hu : IsWkp U p k u G) (hv : IsWkp U p k v H) :
    IsWkp U p k (u-v) (fun l => G l-H l) :=
  ⟨by rw [hu.nil,hv.nil],fun l hl => (hu.memLp l hl).sub (hv.memLp l hl),
    fun l i hl => hasWeakPartialDerivative_sub (hu.weak l i hl) (hv.weak l i hl)⟩

/-- Whole-space translation preserves the Lp norm and hence its difference
is bounded by twice the original Lp norm. -/
theorem eLpNorm_translate_sub_le_two {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) (z : Vec d) :
    eLpNorm (fun x => f (x+z)-f x) p volume ≤ 2*eLpNorm f p volume := by
  have h : eLpNorm (fun x => f (x+z)) p volume = eLpNorm f p volume := by
    simpa only [Function.comp_def] using
      eLpNorm_comp_measurePreserving (p := p) hf (measurePreserving_add_right volume z)
  calc _ ≤ eLpNorm (fun x => f (x+z)) p volume + eLpNorm f p volume := eLpNorm_sub_le hp
    _ = _ := by rw [h,two_mul]

/-- The coordinate sum of the first derivatives of a list derivative
of length m is bounded by the integer Sobolev norm of order m+1. -/
theorem sum_nextDerivative_le_wkpNorm {U : Set (Vec d)} {p : ℝ≥0∞}
    {m : ℕ} (G : List (Fin d) → Vec d → ℝ) {l : List (Fin d)} (hl : l.length = m) :
    ∑ i : Fin d, eLpNorm (G (i::l)) p (volume.restrict U) ≤ wkpNorm U p (m+1) G := by
  subst m
  classical
  calc
    _ ≤ ∑ w : Fin (l.length+1) → Fin d,
        eLpNorm (G (List.ofFn w)) p (volume.restrict U) := by
      refine Finset.sum_le_sum_of_injOn (fun i : Fin d => (i::l).get) ?_ ?_ ?_ ?_
      · intro a _ b _ h
        exact congrArg (fun w => w 0) h
      · exact Finset.subset_univ _
      · intro j hj
        simp
      · exact fun _ _ _ => bot_le
    _ ≤ _ := by
      unfold wkpNorm
      exact Finset.single_le_sum
        (f := fun j : ℕ => ∑ w : Fin j → Fin d, eLpNorm (G (List.ofFn w)) p (volume.restrict U))
        (fun _ _ => bot_le) (Finset.mem_range.2 (Nat.lt_succ_self (l.length+1)))

/-- One-scale translated order-m derivatives of the extended datum are
bounded by its order-m approximation error and the order-(m+1) norm of
the approximant. The two bounds use the *same* extension map. -/
theorem eLpNorm_extendedDerivative_increment_le
    {U : Set (Vec d)} {p : ℝ} (hp : 1 < p) (m : ℕ)
    (E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)) {C₀ C₁ : ℝ≥0}
    (hE₀ : ∀ u g, IsWkp U (ENNReal.ofReal p) m u g →
      ∃ G, IsWkp univ (ENNReal.ofReal p) m (E u) G ∧
        wkpNorm univ (ENNReal.ofReal p) m G ≤ C₀*wkpNorm U (ENNReal.ofReal p) m g)
    (hE₁ : ∀ u g, IsWkp U (ENNReal.ofReal p) (m+1) u g →
      ∃ G, IsWkp univ (ENNReal.ofReal p) (m+1) (E u) G ∧
        wkpNorm univ (ENNReal.ofReal p) (m+1) G ≤ C₁*wkpNorm U (ENNReal.ofReal p) (m+1) g)
    {u v : Vec d → ℝ} {g h G : List (Fin d) → Vec d → ℝ}
    (hu : IsWkp U (ENNReal.ofReal p) m u g)
    (hv : IsWkp U (ENNReal.ofReal p) (m+1) v h)
    (hG : IsWkp univ (ENNReal.ofReal p) m (E u) G)
    {l : List (Fin d)} (hl : l.length = m) (z : Vec d) :
    eLpNorm (fun x => G l (x+z)-G l x) (ENNReal.ofReal p) volume ≤
      (2*(C₀ : ℝ≥0∞))*wkpNorm U (ENNReal.ofReal p) m (fun l => g l-h l) +
      ENNReal.ofReal (euclideanNorm z)*(C₁ : ℝ≥0∞)*wkpNorm U (ENNReal.ofReal p) (m+1) h := by
  let q := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 hp.le
  obtain ⟨D,hD,hDb⟩ := hE₀ (u-v) (fun l => g l-h l) (hu.sub_family (hv.mono_order (Nat.le_succ _)))
  obtain ⟨K,hK,hKb⟩ := hE₁ v h hv
  have hGK : IsWkp univ q m (E u-E v) (fun l => G l-K l) := hG.sub_family (hK.mono_order (Nat.le_succ _))
  have he : D l =ᵐ[volume] G l-K l := by
    have hEq : E (u-v) =ᵐ[volume.restrict (univ : Set (Vec d))] E u-E v :=
      Eventually.of_forall fun x => by rw [map_sub]
    simpa only [Measure.restrict_univ] using hD.ae_eq_family isOpen_univ hGK hEq l hl.le hl.le
  have he' : G l =ᵐ[volume] D l+K l := he.mono fun x hx => by simp [Pi.sub_apply] at hx; rw [Pi.add_apply,hx]; ring
  have htr := (measurePreserving_add_right (volume : Measure (Vec d)) z).quasiMeasurePreserving.ae_eq_comp he'
  have hinc : (fun x => G l (x+z)-G l x) =ᵐ[volume]
      (fun x => D l (x+z)-D l x)+(fun x => K l (x+z)-K l x) := by
    filter_upwards [he',htr] with x hx hzx
    simp only [Function.comp_apply,Pi.add_apply] at hzx hx ⊢
    rw [hx,hzx]
    ring
  have hDm : AEStronglyMeasurable (D l) volume := by simpa using (hD.memLp l hl.le).aestronglyMeasurable
  have hDnorm := (eLpNorm_family_le_wkpNorm (U := (univ : Set (Vec d))) (p := q) (k := m) D hl.le).trans hDb
  have hKsum := (sum_nextDerivative_le_wkpNorm (U := (univ : Set (Vec d))) (p := q) K hl).trans hKb
  rw [Measure.restrict_univ] at hDnorm hKsum
  have hKW : IsW1p univ q (K l) (fun x i => K (i::l) x) :=
    hK.isW1p (by rw [hl]; omega)
  rw [eLpNorm_congr_ae hinc]
  calc _ ≤ eLpNorm (fun x => D l (x+z)-D l x) q volume +
        eLpNorm (fun x => K l (x+z)-K l x) q volume := eLpNorm_add_le hq1
    _ ≤ 2*(C₀*wkpNorm U q m (fun l => g l-h l)) +
        ENNReal.ofReal ‖z‖*(C₁*wkpNorm U q (m+1) h) :=
      add_le_add ((eLpNorm_translate_sub_le_two hq1 hDm z).trans (mul_le_mul_right hDnorm _))
        ((weakTranslationLp hp hKW z).trans (mul_le_mul_right hKsum _))
    _ ≤ _ := by
      simp only [mul_assoc]
      gcongr
      exact norm_le_euclideanNorm_lift z

end QSH

namespace QSH
open MeasureTheory Set Filter
open scoped ENNReal NNReal
open SteinLipschitz
variable {d : ℕ}

/-- Integrate the common-map estimate once the one-scale approximants
have the explicit kernel bound supplied by the sampling proof. The same
constant bounds every order-m derivative of the output. -/
theorem exists_extendedDerivative_fractional_bound
    {U : Set (Vec d)} (hd : 0 < d) {α p L : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hp : 1 < p) (hL : 0 < L) (m : ℕ)
    (E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)) {C₀ C₁ C₂ : ℝ≥0}
    (hE₀ : ∀ u g, IsWkp U (ENNReal.ofReal p) m u g →
      ∃ G, IsWkp univ (ENNReal.ofReal p) m (E u) G ∧
        wkpNorm univ (ENNReal.ofReal p) m G ≤ C₀*wkpNorm U (ENNReal.ofReal p) m g)
    (hE₁ : ∀ u g, IsWkp U (ENNReal.ofReal p) (m+1) u g →
      ∃ G, IsWkp univ (ENNReal.ofReal p) (m+1) (E u) G ∧
        wkpNorm univ (ENNReal.ofReal p) (m+1) G ≤ C₁*wkpNorm U (ENNReal.ofReal p) (m+1) g) :
    ∃ C : ℝ≥0, ∀ (u : Vec d → ℝ) (g G : List (Fin d) → Vec d → ℝ)
      (A : Vec d × Vec d → ℝ≥0∞) (B : ℝ≥0∞),
      IsWkp U (ENNReal.ofReal p) m u g → IsWkp univ (ENNReal.ofReal p) m (E u) G →
      wkpNorm univ (ENNReal.ofReal p) m G ≤ C₀*wkpNorm U (ENNReal.ofReal p) m g →
      (wkpNorm U (ENNReal.ofReal p) m g)^p ≤ B →
      Measurable A → (∀ x,A (x,x) = 0) →
      (∀ t : ℝ, 0 < t → t < 1 → ∃ (v : Vec d → ℝ) (h : List (Fin d) → Vec d → ℝ),
        IsWkp U (ENNReal.ofReal p) (m+1) v h ∧
        (wkpNorm U (ENNReal.ofReal p) m (fun l => g l-h l))^p +
          ENNReal.ofReal (t^p)*(wkpNorm U (ENNReal.ofReal p) (m+1) h)^p ≤
          (C₂ : ℝ≥0∞)*(ENNReal.ofReal (t^p)*B +
          ENNReal.ofReal (t^(-(d : ℝ))) * ∫⁻ q : Vec d × Vec d,
            if euclideanNorm (q.1-q.2) ≤ L*t then A q else 0 ∂(volume.prod volume))) →
      ∀ l : List (Fin d), l.length = m →
        (fractionalSeminormOn α (ENNReal.ofReal p) univ (G l))^p ≤
          C*(B + ∫⁻ q : Vec d × Vec d, ENNReal.ofReal
            (euclideanNorm (q.1-q.2)^(-((d : ℝ)+α*p)))*A q ∂(volume.prod volume)) := by
  let K : ℝ≥0∞ := 2*C₀+C₁
  let F : ℝ≥0∞ := K^p*2^(p-1)*C₂
  let T : ℝ≥0∞ := F+(2*(C₀ : ℝ≥0∞))^p
  have hp0 : 0 < p := by linarith
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top,ENNReal.coe_ne_top⟩
  have hF : F ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hK)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))) ENNReal.coe_ne_top
  have hT : T ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨hF,ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top)⟩
  obtain ⟨D,hD,hDbd⟩ := exists_fractionalSeminorm_le_of_average_increments hd hα hα1 hp hL
  let C' := ENNReal.ofReal D*T
  have hC' : C' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT
  refine ⟨C'.toNNReal,fun u g G A B hu hG hGb hB hA hA0 happ l hl => ?_⟩
  have hGm : MemLp (G l) (ENNReal.ofReal p) volume := by
    simpa using hG.memLp l hl.le
  let f := hGm.aemeasurable.mk (G l)
  have hf : Measurable f := hGm.aemeasurable.measurable_mk
  have he : G l =ᵐ[volume] f := hGm.aemeasurable.ae_eq_mk
  have hinc (z : Vec d) : incrementEnergy p f z =
      (eLpNorm (fun x => G l (x+z)-G l x) (ENNReal.ofReal p) volume)^p := by
    unfold incrementEnergy
    have hz := (measurePreserving_add_right (volume : Measure (Vec d)) z).quasiMeasurePreserving.ae_eq_comp he
    have heq : (fun x => G l (x+z)-G l x) =ᵐ[volume] fun x => f (x+z)-f x := by
      filter_upwards [he,hz] with x hx hz'
      change G l (x+z) = f (x+z) at hz'
      rw [hx,hz']
    rw [eLpNorm_congr_ae heq]
    exact lintegral_enorm_rpow_eq_eLpNorm_rpow
      ((hf.comp (measurable_id.add measurable_const)).sub hf).aestronglyMeasurable hp0
  let A' := fun q => F*A q
  let B' := T*B
  have hsmall (z : Vec d) (hz : 0 < euclideanNorm z) (hz1 : euclideanNorm z < 1) :
      incrementEnergy p f z ≤ ENNReal.ofReal (euclideanNorm z^p)*B' +
        ENNReal.ofReal (euclideanNorm z^(-(d : ℝ))) *
          ∫⁻ q : Vec d × Vec d, if euclideanNorm (q.1-q.2) ≤ L*euclideanNorm z then A' q else 0
            ∂(volume.prod volume) := by
    let t := euclideanNorm z
    obtain ⟨v,h,hv,hbd⟩ := happ t hz hz1
    let X := wkpNorm U (ENNReal.ofReal p) m (fun l => g l-h l)
    let Y := wkpNorm U (ENNReal.ofReal p) (m+1) h
    have htrans := eLpNorm_extendedDerivative_increment_le hp m E hE₀ hE₁ hu hv hG hl z
    have hK₀ : 2*(C₀ : ℝ≥0∞) ≤ K := le_self_add
    have hK₁ : (C₁ : ℝ≥0∞) ≤ K := le_add_self
    have hroot : eLpNorm (fun x => G l (x+z)-G l x) (ENNReal.ofReal p) volume ≤
        K*(X+ENNReal.ofReal t*Y) := by
      refine htrans.trans ?_
      calc
        _ ≤ K*X + ENNReal.ofReal t*(K*Y) := by
          rw [mul_assoc (ENNReal.ofReal t)]
          exact add_le_add (mul_le_mul_left hK₀ _) (mul_le_mul_right (mul_le_mul_left hK₁ _) _)
        _ = _ := by ring
    have hpow := ENNReal.rpow_le_rpow hroot hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at hpow
    have hpow' := hpow.trans (mul_le_mul_right
      (ENNReal.rpow_add_le_mul_rpow_add_rpow X (ENNReal.ofReal t*Y) hp.le) _)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hz.le hp0.le] at hpow'
    rw [hinc]
    refine hpow'.trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_right hbd _).trans ?_
    dsimp only [A',B']
    rw [← mul_assoc, show K^p*2^(p-1)*C₂ = F from rfl,mul_add]
    have hpair : (∫⁻ q : Vec d × Vec d, if euclideanNorm (q.1-q.2) ≤ L*t then
        F*A q else 0 ∂(volume.prod volume)) =
        F*∫⁻ q : Vec d × Vec d, if euclideanNorm (q.1-q.2) ≤ L*t then A q else 0
          ∂(volume.prod volume) := by
      rw [← lintegral_const_mul' _ _ hF]
      exact lintegral_congr fun q => by
        split_ifs <;> simp
    rw [hpair]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm F]
      exact mul_le_mul_right (mul_le_mul_left le_self_add _) _
    · dsimp only [t]
      rw [mul_left_comm F]
  have hlarge (z : Vec d) (hz : 1 ≤ euclideanNorm z) : incrementEnergy p f z ≤ B' := by
    have hnorm := (eLpNorm_family_le_wkpNorm (U := (univ : Set (Vec d))) (p := ENNReal.ofReal p)
      (k := m) G hl.le).trans hGb
    rw [Measure.restrict_univ] at hnorm
    have hlarge := (eLpNorm_translate_sub_le_two (ENNReal.one_le_ofReal.2 hp.le)
      hGm.aestronglyMeasurable z).trans (mul_le_mul_right hnorm _)
    rw [hinc]
    refine (ENNReal.rpow_le_rpow hlarge hp0.le).trans ?_
    rw [← mul_assoc,ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact mul_le_mul' le_add_self hB
  have h := hDbd f A' B' hf (hA.const_mul F) (fun x => by simp [A',hA0]) hsmall hlarge
  have heq := fractionalSeminormOn_congr_ae (α := α) (p := ENNReal.ofReal p) (U := (univ : Set (Vec d))) ENNReal.ofReal_ne_top he
  rw [heq,ENNReal.coe_toNNReal hC']
  refine h.trans ?_
  dsimp only [A',B',C']
  rw [show (∫⁻ q : Vec d × Vec d, ENNReal.ofReal
    (euclideanNorm (q.1-q.2)^(-((d : ℝ)+α*p)))*(F*A q) ∂(volume.prod volume)) =
      F*∫⁻ q : Vec d × Vec d, ENNReal.ofReal
        (euclideanNorm (q.1-q.2)^(-((d : ℝ)+α*p)))*A q ∂(volume.prod volume) by
    simp_rw [mul_left_comm _ F]
    rw [lintegral_const_mul' _ _ hF]]
  let J := ∫⁻ q : Vec d × Vec d, ENNReal.ofReal
    (euclideanNorm (q.1-q.2)^(-((d : ℝ)+α*p)))*A q ∂(volume.prod volume)
  change ENNReal.ofReal D * (T*B+F*J) ≤ ENNReal.ofReal D*T*(B+J)
  calc
    _ ≤ ENNReal.ofReal D * (T*B+T*J) :=
      mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul_left (show F ≤ T from le_self_add) J))
    _ = _ := by ring

end QSH
