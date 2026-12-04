import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import PDEFoundation.Monotonicity.Core.TaylorPoly

/-!
# Spatial Taylor and time estimates on a backward cylinder

The fixed-time spatial Taylor remainder and the time Lipschitz estimate hold throughout an
open backward cylinder.
-/

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace QSH

/-- The spatial Taylor remainder at a fixed interior time is controlled by the Hessian. -/
private theorem abs_sub_spatial_taylor_le {d : ℕ} {r M : ℝ}
    (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (hxx : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0),
      ‖iteratedFDeriv ℝ 2 (fun x => u (x, z.2)) z.1‖ ≤ M)
    {x : Vec d} {t : ℝ} (hx : x ∈ ball (0 : Vec d) r)
    (ht : t ∈ Ioo (-(r ^ 2)) 0) :
    |u (x, t) - (u (0, t) + fderiv ℝ (fun y => u (y, t)) 0 x)| ≤
      M * (euclideanNorm x) ^ 2 / 2 := by
  have hopen : IsOpen (ball (0 : Vec d) r) := by
    unfold ball euclideanNorm euclideanSq dot
    exact isOpen_lt (by fun_prop) continuous_const
  have hstar : ∀ y ∈ ball (0 : Vec d) r, ∀ s ∈ Icc (0 : ℝ) 1,
      s • y ∈ ball (0 : Vec d) r := by
    intro y hy s hs
    change euclideanNorm (s • y - 0) < r
    rw [sub_zero, euclideanNorm_smul_abs, abs_of_nonneg hs.1]
    have hy' : euclideanNorm y < r := by simpa [ball] using hy
    have hn : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
    have hsbound := mul_le_mul_of_nonneg_right hs.2 hn
    nlinarith
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec d => u (y, t)) (ball 0 r) := by
    intro y hy
    exact ((hu (y, t) ⟨hy, ht⟩).comp y (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  obtain ⟨ξ, hξ, hTaylor⟩ := PDE.taylor_line hopen hstar hfs hx 1
  have hξball : ξ • x ∈ ball (0 : Vec d) r := hstar x hx ξ (Ioo_subset_Icc_self hξ)
  have hnorm : ‖x‖ ≤ euclideanNorm x := PDE.norm_le_vecEuclideanNorm x
  have hmult := (iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, t)) (ξ • x)).le_opNorm
    (fun _ => x)
  have hrem : |iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, t)) (ξ • x) (fun _ => x)| ≤
      M * (euclideanNorm x) ^ 2 := by
    have hb := hxx (ξ • x, t) ⟨hξball, ht⟩
    have hprod : (∏ _ : Fin 2, ‖x‖) = ‖x‖ ^ 2 := by simp
    rw [hprod, Real.norm_eq_abs] at hmult
    exact hmult.trans (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (sq_nonneg _) hM)
  have hT : u (x, t) = u (0, t) + fderiv ℝ (fun y => u (y, t)) 0 x +
      iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, t)) (ξ • x) (fun _ => x) / 2 := by
    simpa [Finset.sum_range_succ, iteratedFDeriv_zero_apply] using hTaylor
  rw [hT]
  have heq : (u (0, t) + fderiv ℝ (fun y => u (y, t)) 0 x +
      iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, t)) (ξ • x) (fun _ => x) / 2) -
      (u (0, t) + fderiv ℝ (fun y => u (y, t)) 0 x) =
      iteratedFDeriv ℝ 2 (fun y : Vec d => u (y, t)) (ξ • x) (fun _ => x) / 2 := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right hrem (by norm_num)

/-- A bound on the time derivative gives a time Lipschitz estimate at each interior point. -/
private theorem abs_sub_time_le {d : ℕ} {r M : ℝ} {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (ht : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), |PDE.parTimeDeriv u z| ≤ M)
    {x : Vec d} {t t' : ℝ} (hx : x ∈ ball (0 : Vec d) r)
    (ht₁ : t ∈ Ioo (-(r ^ 2)) 0) (ht₂ : t' ∈ Ioo (-(r ^ 2)) 0) :
    |u (x, t) - u (x, t')| ≤ M * |t - t'| := by
  have hqt : ∀ s ∈ uIcc t t',
      (x, s) ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0 := by
    intro s hs
    exact ⟨hx, (ordConnected_Ioo.uIcc_subset ht₁ ht₂) hs⟩
  have hmvt : ‖u (x, t') - u (x, t)‖ ≤ M * ‖t' - t‖ := by
    apply (convex_uIcc t t').norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => u (x, s)) (f' := fun s => PDE.parTimeDeriv u (x, s))
      (x := t) (y := t') (C := M)
    · intro s hs
      have hd : HasFDerivAt u (fderiv ℝ u (x, s)) (x, s) :=
        (((hu (x, s) (hqt s hs)).of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hpath : HasDerivAt (fun a : ℝ => ((x, a) : Vec d × ℝ)) ((0 : Vec d), 1) s :=
        (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
      exact (hd.comp_hasDerivAt s hpath).hasDerivWithinAt
    · intro s hs
      simpa only [Real.norm_eq_abs] using ht (x, s) (hqt s hs)
    · exact left_mem_uIcc
    · exact right_mem_uIcc
  simpa only [Real.norm_eq_abs, abs_sub_comm] using hmvt

/-- The difference of two interior spatial tangents is controlled by a spatial quadratic error
and the time separation. -/
private theorem abs_sub_spatial_derivatives_le {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (hxx : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0),
      ‖iteratedFDeriv ℝ 2 (fun x => u (x, z.2)) z.1‖ ≤ M)
    (ht : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), |PDE.parTimeDeriv u z| ≤ M)
    {x : Vec d} {t t' : ℝ} (hx : x ∈ ball (0 : Vec d) r)
    (ht₁ : t ∈ Ioo (-(r ^ 2)) 0) (ht₂ : t' ∈ Ioo (-(r ^ 2)) 0) :
    |fderiv ℝ (fun y => u (y, t)) 0 x - fderiv ℝ (fun y => u (y, t')) 0 x| ≤
      M * euclideanNorm x ^ 2 + 2 * M * |t - t'| := by
  have hz : (0 : Vec d) ∈ ball (0 : Vec d) r := by
    simpa [ball, euclideanNorm, euclideanSq, dot] using hr
  have hs₁ := abs_le.mp (abs_sub_spatial_taylor_le hM hu hxx hx ht₁)
  have hs₂ := abs_le.mp (abs_sub_spatial_taylor_le hM hu hxx hx ht₂)
  have ha := abs_le.mp (abs_sub_time_le hu ht hx ht₁ ht₂)
  have hb := abs_le.mp (abs_sub_time_le hu ht hz ht₁ ht₂)
  apply abs_le.mpr
  constructor <;> linarith

/-- Each spatial point has a top-time trace, with a quantitative one-sided error bound. -/
private theorem exists_top_time_trace {d : ℕ} {r M : ℝ}
    (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (ht : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), |PDE.parTimeDeriv u z| ≤ M)
    {x : Vec d} (hx : x ∈ ball (0 : Vec d) r) :
    ∃ c : ℝ, Filter.Tendsto (fun t => u (x, t)) (𝓝[Ioo (-(r ^ 2)) 0] 0) (𝓝 c) ∧
      ∀ t ∈ Ioo (-(r ^ 2)) 0, |u (x, t) - c| ≤ M * |t| := by
  let K : NNReal := NNReal.mk M hM
  have hLip : LipschitzOnWith K (fun t => u (x, t)) (Ioo (-(r ^ 2)) 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht₁ t' ht₂
    simpa [Real.dist_eq, K] using abs_sub_time_le hu ht hx ht₁ ht₂
  obtain ⟨g, hg, heq⟩ := hLip.extend_real
  refine ⟨g 0, ?_, ?_⟩
  · exact (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.eventuallyEq_nhdsWithin.symm
  · intro t htime
    have h := hg.dist_le_mul t 0
    rw [← heq htime] at h
    simpa [Real.dist_eq, K] using h

/-- A pointwise quadratic affine estimate gives the same affine approximation at every smaller
parabolic scale. -/
private theorem abs_sub_affine_le_on_smaller_cylinder {d : ℕ} {r s M c : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    {L : Vec d →L[ℝ] ℝ}
    (h : ∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0,
      |u z - (c + L z.1)| ≤ M * (euclideanNorm z.1 ^ 2 / 2 + |z.2|)) :
    ∀ z ∈ ball (0 : Vec d) s ×ˢ Ioo (-(s ^ 2)) 0,
      |u z - (c + L z.1)| ≤ (3 / 2 : ℝ) * M * s ^ 2 := by
  intro ⟨x, t⟩ hz
  have hx : euclideanNorm x < s := by simpa [ball] using hz.1
  have hn : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  have hsqr : s ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hs hsr 2
  have hxball : x ∈ ball (0 : Vec d) r := by
    simpa [ball] using hx.trans_le hsr
  have htball : t ∈ Ioo (-(r ^ 2)) 0 := by
    constructor <;> linarith [hz.2.1, hz.2.2]
  have hxsq : euclideanNorm x ^ 2 ≤ s ^ 2 :=
    pow_le_pow_left₀ hn hx.le 2
  have ht : |t| ≤ s ^ 2 := by
    apply abs_le.mpr
    constructor <;> linarith [hz.2.1, hz.2.2, sq_nonneg s]
  calc
    |u (x, t) - (c + L x)| ≤ M * (euclideanNorm x ^ 2 / 2 + |t|) := h (x, t) ⟨hxball, htball⟩
    _ ≤ M * (s ^ 2 / 2 + s ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hM
    _ = (3 / 2 : ℝ) * M * s ^ 2 := by ring

/-- Scaling the spatial argument yields a two-time estimate for each tangent coefficient. -/
private theorem abs_sub_spatial_derivatives_le_scaled {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (hxx : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0),
      ‖iteratedFDeriv ℝ 2 (fun x => u (x, z.2)) z.1‖ ≤ M)
    (ht : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), |PDE.parTimeDeriv u z| ≤ M)
    {x : Vec d} {a t t' : ℝ} (ha : 0 < a) (hx : a • x ∈ ball (0 : Vec d) r)
    (ht₁ : t ∈ Ioo (-(r ^ 2)) 0) (ht₂ : t' ∈ Ioo (-(r ^ 2)) 0) :
    |fderiv ℝ (fun y => u (y, t)) 0 x - fderiv ℝ (fun y => u (y, t')) 0 x| ≤
      M * a * euclideanNorm x ^ 2 + 2 * M * |t - t'| / a := by
  have hb := abs_sub_spatial_derivatives_le hr hM hu hxx ht hx ht₁ ht₂
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos ha, euclideanNorm_smul_abs, abs_of_pos ha] at hb
  apply le_of_mul_le_mul_left ?_ ha
  calc
    a * |fderiv ℝ (fun y => u (y, t)) 0 x - fderiv ℝ (fun y => u (y, t')) 0 x| ≤
        M * (a * euclideanNorm x) ^ 2 + 2 * M * |t - t'| := hb
    _ = a * (M * a * euclideanNorm x ^ 2 + 2 * M * |t - t'| / a) := by
      field_simp [ne_of_gt ha]

/-- A convergent family of interior spatial tangents gives a top-time affine approximation. -/
private theorem exists_top_time_affine_of_tendsto {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (hxx : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0),
      ‖iteratedFDeriv ℝ 2 (fun x => u (x, z.2)) z.1‖ ≤ M)
    (ht : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), |PDE.parTimeDeriv u z| ≤ M)
    {L : Vec d →L[ℝ] ℝ}
    (hL : ∀ x, Filter.Tendsto (fun t => fderiv ℝ (fun y => u (y, t)) 0 x)
      (𝓝[Ioo (-(r ^ 2)) 0] 0) (𝓝 (L x))) :
    ∃ c : ℝ, ∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0,
      |u z - (c + L z.1)| ≤ M * (euclideanNorm z.1 ^ 2 / 2 + |z.2|) := by
  have hz : (0 : Vec d) ∈ ball (0 : Vec d) r := by
    simpa [ball, euclideanNorm, euclideanSq, dot] using hr
  obtain ⟨c, hc, _⟩ := exists_top_time_trace hM hu ht hz
  refine ⟨c, ?_⟩
  rintro ⟨x, t⟩ ⟨hx, htime⟩
  have : NeBot (𝓝[Ioo (-(r ^ 2)) 0] (0 : ℝ)) :=
    right_nhdsWithin_Ioo_neBot (neg_neg_of_pos (sq_pos_of_pos hr))
  have hleft : Filter.Tendsto
      (fun s => |u (x, t) - (u (0, s) + fderiv ℝ (fun y => u (y, s)) 0 x)|)
      (𝓝[Ioo (-(r ^ 2)) 0] 0) (𝓝 |u (x, t) - (c + L x)|) :=
    (tendsto_const_nhds.sub (hc.add (hL x))).abs
  have hid : Filter.Tendsto (fun s : ℝ => s) (𝓝[Ioo (-(r ^ 2)) 0] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hright : Filter.Tendsto
      (fun s => M * |t - s| + M * euclideanNorm x ^ 2 / 2)
      (𝓝[Ioo (-(r ^ 2)) 0] 0) (𝓝 (M * |t| + M * euclideanNorm x ^ 2 / 2)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hid).abs)).add tendsto_const_nhds
  have hbound : ∀ᶠ s in 𝓝[Ioo (-(r ^ 2)) 0] (0 : ℝ),
      |u (x, t) - (u (0, s) + fderiv ℝ (fun y => u (y, s)) 0 x)| ≤
        M * |t - s| + M * euclideanNorm x ^ 2 / 2 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 := abs_sub_time_le hu ht hx htime hs
    have h2 := abs_sub_spatial_taylor_le hM hu hxx hx hs
    have htri := abs_add_le (u (x, t) - u (x, s))
      (u (x, s) - (u (0, s) + fderiv ℝ (fun y => u (y, s)) 0 x))
    have heq : u (x, t) - (u (0, s) + fderiv ℝ (fun y => u (y, s)) 0 x) =
        (u (x, t) - u (x, s)) +
          (u (x, s) - (u (0, s) + fderiv ℝ (fun y => u (y, s)) 0 x)) := by ring
    rw [← heq] at htri
    linarith
  have h := le_of_tendsto_of_tendsto hleft hright hbound
  nlinarith

/-- Pointwise limits of the interior spatial derivatives assemble into an affine approximation. -/
private theorem exists_top_time_affine_of_pointwise_tendsto {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (hxx : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0),
      ‖iteratedFDeriv ℝ 2 (fun x => u (x, z.2)) z.1‖ ≤ M)
    (ht : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), |PDE.parTimeDeriv u z| ≤ M)
    (hlim : ∀ x : Vec d, ∃ a : ℝ,
      Tendsto (fun t => fderiv ℝ (fun y => u (y, t)) 0 x)
        (𝓝[Ioo (-(r ^ 2)) 0] 0) (𝓝 a)) :
    ∃ (c : ℝ) (L : Vec d →L[ℝ] ℝ),
      ∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0,
        |u z - (c + L z.1)| ≤ M * (euclideanNorm z.1 ^ 2 / 2 + |z.2|) := by
  have : NeBot (𝓝[Ioo (-(r ^ 2)) 0] (0 : ℝ)) :=
    right_nhdsWithin_Ioo_neBot (neg_neg_of_pos (sq_pos_of_pos hr))
  choose g hg using hlim
  let A : Vec d →ₗ[ℝ] ℝ :=
    { toFun := g
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (hg (x + y))
        simpa only [map_add] using (hg x).add (hg y)
      map_smul' := by
        intro a x
        apply tendsto_nhds_unique (hg (a • x))
        simpa only [map_smul, RingHom.id_apply] using (tendsto_const_nhds.smul (hg x)) }
  let L : Vec d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap A
  obtain ⟨c, hc⟩ := exists_top_time_affine_of_tendsto hr hM hu hxx ht
    (L := L) (by intro x; exact hg x)
  exact ⟨c, L, hc⟩

/-- Each interior spatial derivative has a limit at the top time. -/
private theorem exists_spatial_derivative_top_limit {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (hxx : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0),
      ‖iteratedFDeriv ℝ 2 (fun x => u (x, z.2)) z.1‖ ≤ M)
    (ht : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), |PDE.parTimeDeriv u z| ≤ M)
    (x : Vec d) : ∃ a : ℝ,
      Tendsto (fun t => fderiv ℝ (fun y => u (y, t)) 0 x)
        (𝓝[Ioo (-(r ^ 2)) 0] 0) (𝓝 a) := by
  have : NeBot (𝓝[Ioo (-(r ^ 2)) 0] (0 : ℝ)) :=
    right_nhdsWithin_Ioo_neBot (neg_neg_of_pos (sq_pos_of_pos hr))
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance, ?_⟩
  intro ε hε
  let A := euclideanNorm x
  let C := (M + 1) * (A + 1) ^ 2 + A
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hCA : A ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg _))
  have hCM : M * A ^ 2 ≤ C := by
    dsimp [C]
    have hs : A ^ 2 ≤ (A + 1) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hs hM
    nlinarith [sq_nonneg (A + 1)]
  obtain ⟨a, ha, haC⟩ := exists_pos_mul_lt (lt_min hr (by positivity : 0 < ε / 4)) C
  have haC' : a * C < min r (ε / 4) := by simpa only [mul_comm] using haC
  have haA := mul_le_mul_of_nonneg_left hCA ha.le
  have haM := mul_le_mul_of_nonneg_left hCM ha.le
  have haR : a * A < r := lt_of_le_of_lt haA (haC'.trans_le (min_le_left _ _))
  have haE : a * (M * A ^ 2) < ε / 4 :=
    lt_of_le_of_lt haM (haC'.trans_le (min_le_right _ _))
  have hx : a • x ∈ ball (0 : Vec d) r := by
    change euclideanNorm (a • x - 0) < r
    rw [sub_zero, euclideanNorm_smul_abs, abs_of_pos ha]
    exact haR
  obtain ⟨δ, hδ, hδM⟩ := exists_pos_mul_lt (show 0 < ε * a / 2 by positivity) (4 * M + 1)
  have htiny : ∀ᶠ t : ℝ in 𝓝[Ioo (-(r ^ 2)) 0] (0 : ℝ), |t| < δ := by
    have h : Tendsto (fun t : ℝ => |t|) (𝓝[Ioo (-(r ^ 2)) 0] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact h (Iio_mem_nhds hδ)
  let f : ℝ → ℝ := fun t => fderiv ℝ (fun y => u (y, t)) 0 x
  let S : Set ℝ := {t | t ∈ Ioo (-(r ^ 2)) 0 ∧ |t| < δ}
  refine ⟨f '' S, ?_, ?_⟩
  · change f ⁻¹' (f '' S) ∈ 𝓝[Ioo (-(r ^ 2)) 0] (0 : ℝ)
    filter_upwards [self_mem_nhdsWithin, htiny] with t ht hsmall
    exact ⟨t, ⟨ht, hsmall⟩, rfl⟩
  · rintro _ ⟨t, ⟨htime, hts⟩, rfl⟩ _ ⟨s, ⟨hstime, hss⟩, rfl⟩
    rw [Real.dist_eq]
    have hdiff : |t - s| ≤ 2 * δ := by
      have h := abs_add_le t (-s)
      rw [abs_neg] at h
      change |t - s| ≤ |t| + |s| at h
      linarith
    have hsmall := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 * M by positivity)
    have hb := abs_sub_spatial_derivatives_le_scaled hr hM hu hxx ht ha hx htime hstime
    change |f t - f s| ≤ M * a * A ^ 2 + 2 * M * |t - s| / a at hb
    have haE' := mul_lt_mul_of_pos_left haE ha
    have hb' := mul_le_mul_of_nonneg_left hb ha.le
    have hnon : 0 ≤ δ := hδ.le
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp [ha0] at hb'
    apply lt_of_mul_lt_mul_left ?_ ha.le
    nlinarith only [hb', haE', hδM, hsmall, hδ, mul_pos hε ha]

/-- A single affine function approximates the solution at the top time at every smaller scale. -/
theorem exists_top_time_affine {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) {u : Vec d × ℝ → ℝ}
    (hu : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), ContDiffAt ℝ (⊤ : ℕ∞) u z)
    (hxx : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0),
      ‖iteratedFDeriv ℝ 2 (fun x => u (x, z.2)) z.1‖ ≤ M)
    (ht : ∀ z ∈ (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0), |PDE.parTimeDeriv u z| ≤ M) :
    ∃ (c : ℝ) (L : Vec d →L[ℝ] ℝ),
      (∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0,
        |u z - (c + L z.1)| ≤ M * (euclideanNorm z.1 ^ 2 / 2 + |z.2|)) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ r →
        ∀ z ∈ ball (0 : Vec d) s ×ˢ Ioo (-(s ^ 2)) 0,
          |u z - (c + L z.1)| ≤ (3 / 2 : ℝ) * M * s ^ 2) := by
  obtain ⟨c, L, h⟩ := exists_top_time_affine_of_pointwise_tendsto hr hM hu hxx ht
    (exists_spatial_derivative_top_limit hr hM hu hxx ht)
  refine ⟨c, L, h, ?_⟩
  intro s hs hsr
  exact abs_sub_affine_le_on_smaller_cylinder hs hsr hM h

/-- A smooth interior representative transfers its top-time affine estimate to the
parabolic energy function on every smaller cylinder. -/
theorem exists_top_time_affine_ae {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0))
    {v : Vec d × ℝ → ℝ}
    (hv : ∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0,
      ContDiffAt ℝ (⊤ : ℕ∞) v z)
    (hxx : ∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0,
      ‖iteratedFDeriv ℝ 2 (fun x => v (x, z.2)) z.1‖ ≤ M)
    (ht : ∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0,
      |PDE.parTimeDeriv v z| ≤ M)
    (heq : v =ᵐ[volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0)] w.toFun) :
    ∃ (c : ℝ) (L : Vec d →L[ℝ] ℝ), ∀ s : ℝ, 0 < s → s ≤ r →
      (∀ᵐ z ∂(volume.restrict (parabolicCylinder d s)),
        |w.toFun z - (c + L z.1)| ≤ (3 / 2 : ℝ) * M * s ^ 2) ∧
      eLpNorm (fun z => w.toFun z - (c + L z.1)) ⊤
        (volume.restrict (parabolicCylinder d s)) ≤
          ENNReal.ofReal ((3 / 2 : ℝ) * M * s ^ 2) := by
  obtain ⟨c, L, _, hsmall⟩ := exists_top_time_affine hr hM hv hxx ht
  refine ⟨c, L, ?_⟩
  intro s hs hsr
  have hsub : ball (0 : Vec d) s ×ˢ Ioo (-(s ^ 2)) 0 ⊆
      ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0 := by
    rintro ⟨x, t⟩ ⟨hx, ht'⟩
    have hx' : euclideanNorm x < s := by simpa [ball] using hx
    have hsqr : s ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hs.le hsr 2
    constructor
    · simpa [ball] using hx'.trans_le hsr
    · constructor <;> linarith [ht'.1, ht'.2]
  have hmeas : volume.restrict (ball (0 : Vec d) s ×ˢ Ioo (-(s ^ 2)) 0) =
      volume.restrict (parabolicCylinder d s) := by
    apply Measure.restrict_congr_set
    rw [parabolicCylinder, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEq.rfl Ioo_ae_eq_Ioc
  have hae : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d s)),
      |w.toFun z - (c + L z.1)| ≤ (3 / 2 : ℝ) * M * s ^ 2 := by
    rw [← hmeas]
    have heq' := heq.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl))
    have hball : IsOpen (ball (0 : Vec d) s) := by
      unfold ball euclideanNorm euclideanSq dot
      exact isOpen_lt (by fun_prop) continuous_const
    filter_upwards [heq', ae_restrict_mem (hball.measurableSet.prod measurableSet_Ioo)]
      with z hz hmem
    rw [← hz]
    exact hsmall s hs.le hsr z hmem
  refine ⟨hae, ?_⟩
  have hsub' : parabolicCylinder d s ⊆ parabolicCylinder d r := by
    rintro ⟨x, t⟩ ⟨hx, ht'⟩
    have hx' : euclideanNorm x < s := by simpa [ball] using hx
    have hsqr : s ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hs.le hsr 2
    constructor
    · simpa [ball] using hx'.trans_le hsr
    · constructor <;> linarith [ht'.1, ht'.2]
  have hw := w.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub' le_rfl)
  have haff : AEStronglyMeasurable (fun z : Vec d × ℝ => c + L z.1)
      (volume.restrict (parabolicCylinder d s)) := by
    exact (continuous_const.add (L.continuous.comp continuous_fst)).aestronglyMeasurable
  change eLpNorm (w.toFun - fun z => c + L z.1) ⊤
    (volume.restrict (parabolicCylinder d s)) ≤ _
  rw [eLpNorm_exponent_top (hw.sub haff)]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hae] with z hz
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using hz

end QSH
