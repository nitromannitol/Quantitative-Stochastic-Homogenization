import Mathlib

/-!
# Arzelà–Ascoli on the compacts of a set with a compact exhaustion

Library FILL (no book statement) for the limit `δ → 0` in the proof of Lemma E.8 (AKM.txt
30667–30700): the approximations `u^δ` are uniformly bounded and equicontinuous on every compact
subset of `(0, ∞) × ℝ^d` (Proposition E.3 on balls), and a subsequence converges locally uniformly.

* `exists_subseq_tendstoUniformlyOn_of_exhaustion`: for a set `S` of a topological space with an
  increasing sequence of compacts `t n ⊆ S` that absorbs every compact subset of `S` and gives a
  neighbourhood of each point of `S`, a sequence `f n : X → ℝ` that is uniformly bounded and
  equicontinuous on every compact subset of `S` has a subsequence converging uniformly on every
  compact subset of `S` (hence locally uniformly on `S`) to a function continuous on `S`.
* `exists_subseq_tendstoUniformlyOn_Ioi_prod`: the case `S = (0, ∞) × E`, `E` a proper normed
  group (for instance `ℝ^d`), with `t n = [1/(n+1), n+1] × closedBall 0 (n+1)`.

The proof is Mathlib's Arzelà–Ascoli theorem
(`ArzelaAscoli.isCompact_closure_of_isClosedEmbedding`) in the space
`X →ᵤ[𝔖] ℝ` of uniform convergence on the compact subsets of `S`. The exhaustion makes
its uniformity countably generated (`UniformOnFun.isCountablyGenerated_uniformity`), so the compact
closure of the sequence is sequentially compact; this replaces the diagonal extraction.
-/

open Set Filter Topology Metric
open scoped Uniformity UniformConvergence

noncomputable section

namespace QSH

/-- **Arzelà–Ascoli with an exhaustion by compacts.** Let `t n` be an increasing sequence of
compact subsets of `S` such that every compact `K ⊆ S` lies in some `t n` and every point of `S`
has some `t n` as a neighbourhood. If `f n : X → ℝ` is uniformly bounded and equicontinuous on
every compact `K ⊆ S`, then a subsequence `f (φ n)` converges uniformly on every compact `K ⊆ S`,
and locally uniformly on `S`, to a function `g` continuous on `S`. -/
theorem exists_subseq_tendstoUniformlyOn_of_exhaustion {X : Type*} [TopologicalSpace X]
    {S : Set X} (t : ℕ → Set X) (ht : ∀ n, IsCompact (t n)) (htS : ∀ n, t n ⊆ S)
    (hmono : Monotone t) (hex : ∀ K, IsCompact K → K ⊆ S → ∃ n, K ⊆ t n)
    (hnhds : ∀ x ∈ S, ∃ n, t n ∈ 𝓝 x) (f : ℕ → X → ℝ)
    (hbdd : ∀ K, IsCompact K → K ⊆ S → ∃ C : ℝ, ∀ n, ∀ x ∈ K, |f n x| ≤ C)
    (hequi : ∀ K, IsCompact K → K ⊆ S → EquicontinuousOn f K) :
    ∃ (φ : ℕ → ℕ) (g : X → ℝ), StrictMono φ ∧ ContinuousOn g S ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop S ∧
      ∀ K, IsCompact K → K ⊆ S → TendstoUniformlyOn (fun n => f (φ n)) g atTop K := by
  set 𝔖 : Set (Set X) := {K | IsCompact K ∧ K ⊆ S}
  have ht𝔖 : ∀ n, t n ∈ 𝔖 := fun n => ⟨ht n, htS n⟩
  have : IsCountablyGenerated (𝓤 (X →ᵤ[𝔖] ℝ)) :=
    UniformOnFun.isCountablyGenerated_uniformity 𝔖 ht𝔖 hmono fun K hK => hex K hK.1 hK.2
  let F : (X →ᵤ[𝔖] ℝ) → X → ℝ := UniformOnFun.toFun 𝔖
  have hemb : IsClosedEmbedding (UniformOnFun.ofFun 𝔖 ∘ F) := by
    have hid : UniformOnFun.ofFun 𝔖 ∘ F = id := funext fun _ => rfl
    rw [hid]
    exact IsClosedEmbedding.id
  let xs : ℕ → (X →ᵤ[𝔖] ℝ) := fun n => UniformOnFun.ofFun 𝔖 (f n)
  let s : Set (X →ᵤ[𝔖] ℝ) := range xs
  have hs_eq : ∀ K ∈ 𝔖, EquicontinuousOn (F ∘ ((↑) : s → (X →ᵤ[𝔖] ℝ))) K := by
    intro K hK x hx U hU
    filter_upwards [hequi K hK.1 hK.2 x hx U hU] with y hy
    rintro ⟨_, n, rfl⟩
    exact hy n
  have hs_pt : ∀ K ∈ 𝔖, ∀ x ∈ K, ∃ Q, IsCompact Q ∧ ∀ i ∈ s, F i x ∈ Q := by
    intro K hK x hx
    obtain ⟨C, hC⟩ := hbdd K hK.1 hK.2
    refine ⟨Icc (-C) C, isCompact_Icc, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact abs_le.1 (hC n x hx)
  have hcomp : IsCompact (closure s) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK => hK.1) hemb hs_eq hs_pt
  have hxs : ∀ n, xs n ∈ closure s := fun n => subset_closure ⟨n, rfl⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hxs
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at hlim
  set g : X → ℝ := UniformOnFun.toFun 𝔖 a
  have hunif : ∀ K, IsCompact K → K ⊆ S → TendstoUniformlyOn (fun n => f (φ n)) g atTop K :=
    fun K hK hKS => hlim K ⟨hK, hKS⟩
  have hcont : ∀ n K, IsCompact K → K ⊆ S → ContinuousOn (f n) K :=
    fun n K hK hKS x hx => (hequi K hK hKS x hx).continuousWithinAt n
  have hgK : ∀ K, IsCompact K → K ⊆ S → ContinuousOn g K := fun K hK hKS =>
    (hunif K hK hKS).continuousOn
      (Filter.Eventually.of_forall fun n => hcont (φ n) K hK hKS).frequently
  refine ⟨φ, g, hφ, fun x hx => ?_, fun u hu x hx => ?_, hunif⟩
  · obtain ⟨n, hn⟩ := hnhds x hx
    exact ((hgK (t n) (ht n) (htS n)).continuousAt hn).continuousWithinAt
  · obtain ⟨n, hn⟩ := hnhds x hx
    exact ⟨t n, nhdsWithin_le_nhds hn, hunif (t n) (ht n) (htS n) u hu⟩

/-- The compacts `[1/(n+1), n+1] × closedBall 0 (n+1)` of `(0, ∞) × E`. -/
abbrev ioiProdExhaustion (E : Type*) [NormedAddCommGroup E] (n : ℕ) : Set (ℝ × E) :=
  Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ closedBall (0 : E) ((n : ℝ) + 1)

/-- For `0 < δ`, `0 ≤ R` there is `n` with `1/(n+1) < δ` and `R < n + 1`. -/
theorem exists_nat_one_div_lt_and_lt {δ R : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) < δ ∧ R < (n : ℝ) + 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max R (1 / δ))
  refine ⟨n, ?_, by linarith [le_max_left R (1 / δ)]⟩
  have h1 : 1 / δ < (n : ℝ) + 1 := by linarith [le_max_right R (1 / δ)]
  have h2 : 1 < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ).1 h1
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- The compacts `ioiProdExhaustion E n` exhaust `(0, ∞) × E`: they are compact, contained in
`(0, ∞) × E` and increasing, every compact subset of `(0, ∞) × E` lies in one of them, and every
point of `(0, ∞) × E` has one of them as a neighbourhood. -/
theorem ioiProdExhaustion_props (E : Type*) [NormedAddCommGroup E] [ProperSpace E] :
    (∀ n, IsCompact (ioiProdExhaustion E n)) ∧
      (∀ n, ioiProdExhaustion E n ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set E)) ∧
      Monotone (ioiProdExhaustion E) ∧
      (∀ K, IsCompact K → K ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set E) → ∃ n, K ⊆ ioiProdExhaustion E n) ∧
      ∀ z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set E), ∃ n, ioiProdExhaustion E n ∈ 𝓝 z := by
  refine ⟨fun n => isCompact_Icc.prod (isCompact_closedBall _ _), fun n z hz => ?_,
    fun m m' hmm' => ?_, fun K hK hKS => ?_, fun z hz => ?_⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨lt_of_lt_of_le hpos hz.1.1, mem_univ _⟩
  · have h : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
    exact prod_mono (Icc_subset_Icc (one_div_le_one_div_of_le (by positivity) (by linarith))
      (by linarith)) (closedBall_subset_closedBall (by linarith))
  · rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, empty_subset _⟩
    obtain ⟨z0, hz0K, hmin⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
    have hδ : 0 < z0.1 := (hKS hz0K).1
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × E)
    obtain ⟨n, hn1, hn2⟩ := exists_nat_one_div_lt_and_lt (R := R) hδ
    refine ⟨n, fun z hz => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact hn1.le.trans (isMinOn_iff.1 hmin z hz)
    · have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hR hz)
      have h1 : |z.1| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le z
      linarith [le_abs_self z.1]
    · have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hR hz)
      exact mem_closedBall_zero_iff.2 ((norm_snd_le z).trans (by linarith))
  · obtain ⟨τ, y⟩ := z
    have hτ : 0 < τ := hz.1
    obtain ⟨n, hn1, hn2⟩ := exists_nat_one_div_lt_and_lt (R := max τ ‖y‖) hτ
    refine ⟨n, prod_mem_nhds (Icc_mem_nhds hn1 (by linarith [le_max_left τ ‖y‖])) ?_⟩
    have hy : y ∈ ball (0 : E) ((n : ℝ) + 1) :=
      mem_ball_zero_iff.2 (by linarith [le_max_right τ ‖y‖])
    exact mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall

/-- **Arzelà–Ascoli on `(0, ∞) × E`** (for Lemma E.8, `E = Vec d`, time first: compose with
`Prod.swap` for functions on `Vec d × ℝ`): a sequence `f n : ℝ × E → ℝ` that is uniformly bounded
and equicontinuous on every compact subset of `(0, ∞) × E` has a subsequence converging uniformly
on every compact subset, and locally uniformly on `(0, ∞) × E`, to a function continuous on
`(0, ∞) × E`. -/
theorem exists_subseq_tendstoUniformlyOn_Ioi_prod {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (f : ℕ → ℝ × E → ℝ)
    (hbdd : ∀ K, IsCompact K → K ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set E) →
      ∃ C : ℝ, ∀ n, ∀ z ∈ K, |f n z| ≤ C)
    (hequi : ∀ K, IsCompact K → K ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set E) → EquicontinuousOn f K) :
    ∃ (φ : ℕ → ℕ) (g : ℝ × E → ℝ), StrictMono φ ∧
      ContinuousOn g (Ioi (0 : ℝ) ×ˢ (univ : Set E)) ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop (Ioi (0 : ℝ) ×ˢ (univ : Set E)) ∧
      ∀ K, IsCompact K → K ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set E) →
        TendstoUniformlyOn (fun n => f (φ n)) g atTop K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ioiProdExhaustion_props E
  exact exists_subseq_tendstoUniformlyOn_of_exhaustion (ioiProdExhaustion E) h1 h2 h3 h4 h5 f
    hbdd hequi

end QSH
