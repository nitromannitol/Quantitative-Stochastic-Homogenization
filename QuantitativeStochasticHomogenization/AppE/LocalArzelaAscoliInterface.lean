import QuantitativeStochasticHomogenization.AppE.LemmaE8Interfaces
import QuantitativeStochasticHomogenization.AppE.LocalArzelaAscoli

/-!
# Local Arzelà–Ascoli on an open set of `ℝ^d × ℝ`: the interface `localArzelaAscoli_statement`

Library FILL (no book statement) for the limit `δ → 0` in the proof of Lemma E.8 (AKM.txt
30667–30700, the extraction at 30672–30676): the approximations are, on every compact subset of
the open set, bounded and parabolic `β`-Hölder for all large indices, and a subsequence converges
uniformly on every compact subset.

* `exists_subseq_tendstoUniformlyOn_of_monotone`: Arzelà–Ascoli along an increasing sequence of
  compacts `t n` (pointwise bounds and equicontinuity on each `t n`), as in
  AppE/LocalArzelaAscoli.lean but with the classes of sets `range t`.
* `openExhaustion Ω n`: the compacts `{z | ‖z‖ ≤ n + 1, dist(z, Ωᶜ) ≥ 1/(n+1)}` exhausting an
  open set `Ω`.
* `localArzelaAscoli`: the proof of `localArzelaAscoli_statement d`.

The bounds of the statement hold on a compact `K` only for `k ≥ k₀(K)`. The proof therefore works
on `ℕ × (ℝ^d × ℝ)`: on the fibre `{n} × T n` (with `T n` the exhaustion) it uses `f k` for
`k ≥ k₀(T n)` and `0` before. This family is bounded and equicontinuous on each compact
`⋃_{n ≤ m} {n} × T n`, the extracted subsequence converges on each fibre, and the limits agree on
the overlaps.
-/

open Set Filter Topology Metric
open scoped Uniformity UniformConvergence

noncomputable section

namespace QSH

/-- **Equicontinuity from a modulus.** If `|F i x - F i y| ≤ ω y` for all `i` and all `y` near
`x` in `s`, and `ω y → 0` as `y → x` in `s`, then the family `F` is equicontinuous at `x` within
`s`. -/
theorem equicontinuousWithinAt_of_eventually_abs_sub_le {X ι : Type*} [TopologicalSpace X]
    (F : ι → X → ℝ) {s : Set X} {x : X} (ω : X → ℝ) (hω : Tendsto ω (𝓝[s] x) (𝓝 0))
    (h : ∀ᶠ y in 𝓝[s] x, ∀ i, |F i x - F i y| ≤ ω y) : EquicontinuousWithinAt F s x := by
  intro U hU
  obtain ⟨ε, hε, hU'⟩ := Metric.mem_uniformity_dist.1 hU
  filter_upwards [hω (Iio_mem_nhds hε), h] with y hy hy' i
  have hy2 : ω y < ε := hy
  apply hU'
  rw [Real.dist_eq]
  exact (hy' i).trans_lt hy2

/-- **Arzelà–Ascoli along an increasing sequence of compacts.** If `t n` is an increasing
sequence of compact sets, and `f k : X → ℝ` is pointwise bounded and equicontinuous on every `t n`,
then a subsequence `f (φ k)` converges uniformly on every `t n`. -/
theorem exists_subseq_tendstoUniformlyOn_of_monotone {X : Type*} [TopologicalSpace X]
    (t : ℕ → Set X) (ht : ∀ n, IsCompact (t n)) (hmono : Monotone t) (f : ℕ → X → ℝ)
    (hbdd : ∀ n, ∀ x ∈ t n, ∃ C : ℝ, ∀ k, |f k x| ≤ C)
    (hequi : ∀ n, EquicontinuousOn f (t n)) :
    ∃ (φ : ℕ → ℕ) (g : X → ℝ), StrictMono φ ∧
      ∀ n, TendstoUniformlyOn (fun k => f (φ k)) g atTop (t n) := by
  set 𝔖 : Set (Set X) := range t
  have ht𝔖 : ∀ n, t n ∈ 𝔖 := fun n => ⟨n, rfl⟩
  have : IsCountablyGenerated (𝓤 (X →ᵤ[𝔖] ℝ)) :=
    UniformOnFun.isCountablyGenerated_uniformity 𝔖 ht𝔖 hmono (by
      rintro K ⟨n, rfl⟩
      exact ⟨n, subset_rfl⟩)
  let F : (X →ᵤ[𝔖] ℝ) → X → ℝ := UniformOnFun.toFun 𝔖
  have hemb : IsClosedEmbedding (UniformOnFun.ofFun 𝔖 ∘ F) := by
    have hid : UniformOnFun.ofFun 𝔖 ∘ F = id := funext fun _ => rfl
    rw [hid]
    exact IsClosedEmbedding.id
  let xs : ℕ → (X →ᵤ[𝔖] ℝ) := fun n => UniformOnFun.ofFun 𝔖 (f n)
  let s : Set (X →ᵤ[𝔖] ℝ) := range xs
  have hs_eq : ∀ K ∈ 𝔖, EquicontinuousOn (F ∘ ((↑) : s → (X →ᵤ[𝔖] ℝ))) K := by
    rintro K ⟨n, rfl⟩ x hx U hU
    filter_upwards [hequi n x hx U hU] with y hy
    rintro ⟨_, k, rfl⟩
    exact hy k
  have hs_pt : ∀ K ∈ 𝔖, ∀ x ∈ K, ∃ Q, IsCompact Q ∧ ∀ i ∈ s, F i x ∈ Q := by
    rintro K ⟨n, rfl⟩ x hx
    obtain ⟨C, hC⟩ := hbdd n x hx
    refine ⟨Icc (-C) C, isCompact_Icc, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact abs_le.1 (hC k)
  have hcomp : IsCompact (closure s) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (by rintro K ⟨n, rfl⟩; exact ht n) hemb hs_eq hs_pt
  have hxs : ∀ n, xs n ∈ closure s := fun n => subset_closure ⟨n, rfl⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hxs
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at hlim
  exact ⟨φ, UniformOnFun.toFun 𝔖 a, hφ, fun n => hlim (t n) (ht𝔖 n)⟩

section Exhaustion

variable {E : Type*} [NormedAddCommGroup E]

/-- The compacts `{z | ‖z‖ ≤ n + 1, dist(z, w) ≥ 1/(n+1) for every w ∉ Ω}` exhausting an open
set `Ω`. -/
def openExhaustion (Ω : Set E) (n : ℕ) : Set E :=
  closedBall (0 : E) ((n : ℝ) + 1) ∩ ⋂ w ∈ Ωᶜ, {z | 1 / ((n : ℝ) + 1) ≤ dist z w}

/-- The sets `openExhaustion Ω n` are compact. -/
theorem isCompact_openExhaustion [ProperSpace E] (Ω : Set E) (n : ℕ) :
    IsCompact (openExhaustion Ω n) := by
  unfold openExhaustion
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun w _ => isClosed_le continuous_const (continuous_id.dist continuous_const))

/-- The sets `openExhaustion Ω n` lie in `Ω`. -/
theorem openExhaustion_subset (Ω : Set E) (n : ℕ) : openExhaustion Ω n ⊆ Ω := by
  intro z hz
  by_contra hzΩ
  have h : 1 / ((n : ℝ) + 1) ≤ dist z z := mem_iInter₂.1 hz.2 z hzΩ
  rw [dist_self] at h
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The sets `openExhaustion Ω n` increase with `n`. -/
theorem openExhaustion_mono (Ω : Set E) : Monotone (openExhaustion Ω) := by
  intro m m' hmm' z hz
  have h : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
  refine ⟨closedBall_subset_closedBall (by linarith) hz.1, mem_iInter₂.2 fun w hw => ?_⟩
  have hw' : 1 / ((m : ℝ) + 1) ≤ dist z w := mem_iInter₂.1 hz.2 w hw
  have hle : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hle.trans hw'

/-- Every compact subset of an open set `Ω` lies in some `openExhaustion Ω n`. -/
theorem exists_subset_openExhaustion {Ω : Set E} (hΩ : IsOpen Ω) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∃ n, K ⊆ openExhaustion Ω n := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨n, hn1, hn2⟩ := exists_nat_one_div_lt_and_lt (R := R) hδ
  refine ⟨n, fun z hz => ⟨closedBall_subset_closedBall hn2.le (hR hz),
    mem_iInter₂.2 fun w hw => ?_⟩⟩
  show 1 / ((n : ℝ) + 1) ≤ dist z w
  refine not_lt.1 fun hlt => ?_
  exact hw (hsub (mem_thickening_iff.2 ⟨z, hz, by rw [dist_comm]; linarith⟩))

/-- Every point of an open set `Ω` has some `openExhaustion Ω n` as a neighbourhood. -/
theorem exists_openExhaustion_mem_nhds [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {z : E}
    (hz : z ∈ Ω) : ∃ n, openExhaustion Ω n ∈ 𝓝 z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
  have hsub : closedBall z (ε / 2) ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  obtain ⟨n, hn⟩ := exists_subset_openExhaustion hΩ (isCompact_closedBall z (ε / 2)) hsub
  exact ⟨n, mem_of_superset (closedBall_mem_nhds z (half_pos hε)) hn⟩

end Exhaustion

section Parabolic

variable {d : ℕ}

/-- The parabolic distance is nonnegative. -/
theorem parabolicDist_nonneg (z w : Vec d × ℝ) : 0 ≤ parabolicDist z w := by
  unfold parabolicDist euclideanNorm
  positivity

/-- The parabolic distance of a point to itself is zero. -/
theorem parabolicDist_self (z : Vec d × ℝ) : parabolicDist z z = 0 := by
  simp [parabolicDist, euclideanNorm, euclideanSq, dot]

/-- The parabolic distance to a fixed point is continuous. -/
theorem continuous_parabolicDist (z : Vec d × ℝ) : Continuous fun w => parabolicDist z w := by
  unfold parabolicDist euclideanNorm euclideanSq dot
  fun_prop

/-- The Hölder modulus `M · d_par(z, w)^β` tends to `0` as `w → z`, for `β > 0`. -/
theorem tendsto_holderModulus (z : Vec d × ℝ) (M β : ℝ) (hβ : 0 < β) :
    Tendsto (fun w => M * parabolicDist z w ^ β) (𝓝 z) (𝓝 0) := by
  have hc : Continuous fun w => M * parabolicDist z w ^ β :=
    continuous_const.mul ((continuous_parabolicDist z).rpow_const fun _ => Or.inr hβ.le)
  have h0 : M * parabolicDist z z ^ β = 0 := by
    rw [parabolicDist_self, Real.zero_rpow hβ.ne', mul_zero]
  convert hc.tendsto z using 2
  exact h0.symm

end Parabolic

/-- **Local Arzelà–Ascoli** (`localArzelaAscoli_statement`, the extraction of AKM.txt
30672–30676 in the proof of Lemma E.8). Let `Ω ⊆ ℝ^d × ℝ` be open and `β > 0`. If on every
compact `K ⊆ Ω` the functions `f k` are, for `k` large, bounded by `M` and parabolic `β`-Hölder
with constant `M`, then a subsequence converges uniformly on every compact subset of `Ω` to a
function continuous on `Ω`. -/
theorem localArzelaAscoli (d : ℕ) : localArzelaAscoli_statement d := by
  intro Ω hΩ β hβ f hf
  set T : ℕ → Set (Vec d × ℝ) := openExhaustion Ω
  have hTc : ∀ n, IsCompact (T n) := fun n => isCompact_openExhaustion Ω n
  have hTΩ : ∀ n, T n ⊆ Ω := fun n => openExhaustion_subset Ω n
  choose M κ hMκ using fun n => hf (T n) (hTΩ n) (hTc n)
  -- the family on `ℕ × (ℝ^d × ℝ)`: `f k` on the fibre `n` once `k ≥ κ n`, and `0` before
  let F : ℕ → ℕ × (Vec d × ℝ) → ℝ := fun k p => if κ p.1 ≤ k then f k p.2 else 0
  let t : ℕ → Set (ℕ × (Vec d × ℝ)) := fun m => ⋃ n ∈ Iic m, ({n} : Set ℕ) ×ˢ T n
  have ht : ∀ m, IsCompact (t m) := fun m =>
    (finite_Iic m).isCompact_biUnion fun n _ => isCompact_singleton.prod (hTc n)
  have htmono : Monotone t := by
    intro m m' hmm' p hp
    simp only [t, mem_iUnion, mem_Iic] at hp ⊢
    obtain ⟨n, hn, hpn⟩ := hp
    exact ⟨n, hn.trans hmm', hpn⟩
  have hmem : ∀ m p, p ∈ t m → p.2 ∈ T p.1 := by
    intro m p hp
    simp only [t, mem_iUnion, mem_Iic] at hp
    obtain ⟨n, -, hpn⟩ := hp
    obtain ⟨h1, h2⟩ := mem_prod.1 hpn
    rw [mem_singleton_iff.1 h1]
    exact h2
  have hbdd : ∀ m, ∀ p ∈ t m, ∃ C : ℝ, ∀ k, |F k p| ≤ C := by
    intro m p hp
    refine ⟨|M p.1|, fun k => ?_⟩
    simp only [F]
    split_ifs with hk
    · exact (hMκ p.1 k hk p.2 (hmem m p hp) p.2 (hmem m p hp)).1.trans (le_abs_self _)
    · simp
  have hequi : ∀ m, EquicontinuousOn F (t m) := by
    intro m p hp
    obtain ⟨n, z⟩ := p
    have hz : z ∈ T n := hmem m (n, z) hp
    refine equicontinuousWithinAt_of_eventually_abs_sub_le F
      (fun q => |M n| * parabolicDist z q.2 ^ β) ?_ ?_
    · exact ((tendsto_holderModulus z |M n| β hβ).comp
        (continuous_snd.tendsto (n, z))).mono_left nhdsWithin_le_nhds
    · have hfib : Prod.fst ⁻¹' ({n} : Set ℕ) ∈ 𝓝 ((n, z) : ℕ × (Vec d × ℝ)) :=
        ((isOpen_discrete ({n} : Set ℕ)).preimage continuous_fst).mem_nhds (mem_singleton n)
      filter_upwards [nhdsWithin_le_nhds hfib, self_mem_nhdsWithin] with q hq1 hq2 k
      have hq : q.1 = n := hq1
      have hw : q.2 ∈ T n := by rw [← hq]; exact hmem m q hq2
      have hnn : 0 ≤ parabolicDist z q.2 ^ β := Real.rpow_nonneg (parabolicDist_nonneg z q.2) β
      simp only [F, hq]
      split_ifs with hk
      · exact (hMκ n k hk z hz q.2 hw).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hnn)
      · simp only [sub_self, abs_zero]
        exact mul_nonneg (abs_nonneg _) hnn
  obtain ⟨φ, G, hφ, hG⟩ := exists_subseq_tendstoUniformlyOn_of_monotone t ht htmono F hbdd hequi
  -- on each `T n`, `f (φ k)` converges uniformly to `G (n, ·)`
  have hGn : ∀ n, TendstoUniformlyOn (fun k => f (φ k)) (fun z => G (n, z)) atTop (T n) := by
    intro n
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hG n) ε hε,
      hφ.tendsto_atTop.eventually_ge_atTop (κ n)] with k hk hkκ z hz
    have hzt : ((n, z) : ℕ × (Vec d × ℝ)) ∈ t n := by
      simp only [t, mem_iUnion, mem_Iic]
      exact ⟨n, le_rfl, mem_prod.2 ⟨mem_singleton n, hz⟩⟩
    have h := hk (n, z) hzt
    simp only [F, hkκ, ↓reduceIte] at h
    exact h
  -- the limits on the fibres agree on the overlaps
  let g : Vec d × ℝ → ℝ := fun z => G (Classical.epsilon (fun n => z ∈ T n), z)
  have hgeq : ∀ n, ∀ z ∈ T n, g z = G (n, z) := by
    intro n z hz
    have h : ∃ n, z ∈ T n := ⟨n, hz⟩
    exact tendsto_nhds_unique ((hGn _).tendsto_at (Classical.epsilon_spec h))
      ((hGn n).tendsto_at hz)
  have hgT : ∀ n, TendstoUniformlyOn (fun k => f (φ k)) g atTop (T n) := by
    intro n
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hGn n) ε hε] with k hk z hz
    rw [hgeq n z hz]
    exact hk z hz
  -- `f k` is continuous on `T n` once `k ≥ κ n`
  have hfcont : ∀ n k, κ n ≤ k → ContinuousOn (f k) (T n) := by
    intro n k hk z hz
    have he : EquicontinuousWithinAt (fun _ : Unit => f k) (T n) z :=
      equicontinuousWithinAt_of_eventually_abs_sub_le _ (fun w => |M n| * parabolicDist z w ^ β)
        ((tendsto_holderModulus z |M n| β hβ).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun w hw _ =>
          (hMκ n k hk z hz w hw).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
            (Real.rpow_nonneg (parabolicDist_nonneg z w) β)))
    exact he.continuousWithinAt ()
  refine ⟨φ, g, hφ, fun z hz => ?_, fun K hKΩ hK => ?_⟩
  · obtain ⟨n, hn⟩ := exists_openExhaustion_mem_nhds hΩ hz
    have hgc : ContinuousOn g (T n) :=
      (hgT n).continuousOn ((hφ.tendsto_atTop.eventually_ge_atTop (κ n)).mono
        fun k hk => hfcont n (φ k) hk).frequently
    exact (hgc.continuousAt hn).continuousWithinAt
  · obtain ⟨n, hn⟩ := exists_subset_openExhaustion hΩ hK hKΩ
    exact (hgT n).mono hn

end QSH
