import QuantitativeStochasticHomogenization.AppE.WeakGradientLimit

/-!
# The glued weak limit of the gradients (part 2 of the proof of `weakL2Compactness_statement`)

Library FILL (no book statement) for the limit `δ → 0` in the proof of Lemma E.8 (AKM.txt
30672–30676: "u_δ → u weakly in H¹par((ε², ∞) × Rd)").

* `WeakL2Glue.IsSpaceGradOn u G O`: `G` is the spatial weak gradient of `u` in the open set
  `O ⊆ ℝ^d × ℝ` (smooth tests with compact support in `O`, integrals over `ℝ^d × ℝ`).
* `WeakL2Glue.ae_eq_of_isSpaceGradOn`: such a `G` is unique a.e. in `O`.
* `WeakL2Glue.exists_subseq_weakTendsto_cyl`: on a cylinder `C = B_R × [t₀, t₁]` (`0 < t₀`),
  every subsequence of the gradients has a further subsequence converging weakly in `L²(C)` to a
  spatial weak gradient of `u` in `B_R × (t₀, t₁)`.
* `WeakL2Glue.exists_glued_gradient`: one `Du` on `ℝ^d × (0, ∞)`, in `L²` of every cylinder, the
  spatial weak gradient of `u` in every open cylinder, and the weak `L²(C)` limit of a further
  subsequence of every subsequence of the gradients.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

namespace WeakL2Glue

open WeakL2Interface WeakGradientLimit

variable {d : ℕ}

/-- `G` is the spatial weak gradient of `u` in the open set `O ⊆ ℝ^d × ℝ`:
`∫ u ∂ᵢζ = -∫ Gᵢ ζ` for every smooth `ζ` with compact support in `O`. -/
def IsSpaceGradOn (u : Vec d × ℝ → ℝ) (G : Vec d × ℝ → Vec d) (O : Set (Vec d × ℝ)) : Prop :=
  ∀ (i : Fin d) (ζ : Vec d × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
    tsupport ζ ⊆ O → ∫ z, u z * PDE.parSpaceGrad ζ z i = -∫ z, G z i * ζ z

/-- The weak gradient in `O` is a weak gradient in every `O' ⊆ O`. -/
theorem IsSpaceGradOn.mono {u : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d}
    {O O' : Set (Vec d × ℝ)} (h : IsSpaceGradOn u G O) (hO : O' ⊆ O) : IsSpaceGradOn u G O' :=
  fun i ζ h1 h2 h3 => h i ζ h1 h2 (h3.trans hO)

/-- An integral over `S ⊇ tsupport ζ` of a function vanishing off `tsupport ζ` is the integral
over `ℝ^d × ℝ`. -/
theorem setIntegral_eq_of_tsupport {S : Set (Vec d × ℝ)} {ζ F : Vec d × ℝ → ℝ}
    (hS : tsupport ζ ⊆ S) (hF : ∀ z ∉ tsupport ζ, F z = 0) : ∫ z in S, F z = ∫ z, F z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hF z fun h => hz (hS h)

/-- **Uniqueness of the spatial weak gradient.** Filled gap for AKM.txt 30672–30676: two fields
`G`, `G'`, integrable on the open set `O`, which are both spatial weak gradients of `u` in `O`,
agree a.e. in `O`. -/
theorem ae_eq_of_isSpaceGradOn {u : Vec d × ℝ → ℝ} {G G' : Vec d × ℝ → Vec d}
    {O : Set (Vec d × ℝ)} (hO : IsOpen O)
    (hG : ∀ i, IntegrableOn (fun z => G z i) O) (hG' : ∀ i, IntegrableOn (fun z => G' z i) O)
    (h : IsSpaceGradOn u G O) (h' : IsSpaceGradOn u G' O) :
    ∀ᵐ z, z ∈ O → G z = G' z := by
  have hcomp : ∀ i : Fin d, ∀ᵐ z, z ∈ O → G z i - G' z i = 0 := by
    intro i
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hG i).sub (hG' i)).locallyIntegrableOn) fun φ hφ hφc hφU => ?_
    obtain ⟨C, -, hC⟩ := exists_abs_le_of_isCompact hφ.continuous hφc.isCompact
      fun z hz => image_eq_zero_of_notMem_tsupport hz
    have hφ0 : ∀ z ∉ O, φ z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hφU h)
    have hzero : ∀ z ∉ O, φ z • (G z i - G' z i) = 0 := fun z hz => by simp [hφ0 z hz]
    have hz1 : ∀ z ∉ O, G z i * φ z = 0 := fun z hz => by rw [hφ0 z hz, mul_zero]
    have hz2 : ∀ z ∉ O, G' z i * φ z = 0 := fun z hz => by rw [hφ0 z hz, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have i1 := integrable_mul_bdd (hG i) hφ.continuous.aestronglyMeasurable hC
    have i2 := integrable_mul_bdd (hG' i) hφ.continuous.aestronglyMeasurable hC
    have e : ∫ z in O, φ z • (G z i - G' z i) =
        (∫ z in O, G z i * φ z) - ∫ z in O, G' z i * φ z := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [smul_eq_mul]
      ring
    have a1 := h i φ hφ hφc hφU
    have a2 := h' i φ hφ hφc hφU
    rw [e, setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
      setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
    linarith
  filter_upwards [ae_all_iff.2 hcomp] with z hz hzO
  funext i
  exact sub_eq_zero.1 (hz i hzO)

/-- The identity of `integral_mul_parSpaceGrad_of_weakTendsto` (integrals over the cylinder)
gives the spatial weak gradient in the open cylinder. -/
theorem isSpaceGradOn_of_cyl {R t₀ t₁ : ℝ} {u : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d}
    (h : ∀ (i : Fin d) (ζ : Vec d × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ ball (0 : Vec d) R ×ˢ Ioo t₀ t₁ →
      ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, u z * PDE.parSpaceGrad ζ z i =
        -∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, G z i * ζ z) :
    IsSpaceGradOn u G (ball (0 : Vec d) R ×ˢ Ioo t₀ t₁) := by
  intro i ζ hζ hζc hζO
  have hOC : tsupport ζ ⊆ ball (0 : Vec d) R ×ˢ Icc t₀ t₁ :=
    hζO.trans (prod_mono subset_rfl Ioo_subset_Icc_self)
  have e1 : ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, u z * PDE.parSpaceGrad ζ z i =
      ∫ z, u z * PDE.parSpaceGrad ζ z i :=
    setIntegral_eq_of_tsupport hOC fun z hz => by rw [parSpaceGrad_eq_zero hz i, mul_zero]
  have e2 : ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, G z i * ζ z = ∫ z, G z i * ζ z :=
    setIntegral_eq_of_tsupport hOC fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  rw [← e1, ← e2]
  exact h i ζ hζ hζc hζO

/-- The boundary `B_R × {t₀, t₁}` of the cylinder is a null set. -/
theorem ae_mem_Ioo_of_mem_Icc (R t₀ t₁ : ℝ) :
    ∀ᵐ z : Vec d × ℝ, z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁ →
      z ∈ ball (0 : Vec d) R ×ˢ Ioo t₀ t₁ := by
  have h0 : ∀ s : ℝ, volume ((univ : Set (Vec d)) ×ˢ ({s} : Set ℝ)) = 0 := fun s => by
    rw [Measure.volume_eq_prod (Vec d) ℝ, Measure.prod_prod]
    simp
  filter_upwards [compl_mem_ae_iff.2 (h0 t₀), compl_mem_ae_iff.2 (h0 t₁)] with z h1 h2 hz
  refine ⟨hz.1, lt_of_le_of_ne hz.2.1 fun he => h1 ⟨mem_univ _, he.symm⟩,
    lt_of_le_of_ne hz.2.2 fun he => h2 ⟨mem_univ _, he⟩⟩

/-- On a cylinder, the gradient of an `H¹_par` function equal to `Dw` there is in `L²`. -/
theorem memLp_of_grad_eq {R t₀ t₁ : ℝ} (v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁))
    {F : Vec d × ℝ → Vec d} (hv : ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.grad z = F z) :
    MemLp F 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
  (MemLp.of_eval v.gradMemL2).ae_eq
    ((ae_restrict_iff' (measurableSet_cyl R t₀ t₁)).2 (Eventually.of_forall hv))

/-- **Weak limits on a cylinder along subsequences.** Filled gap for AKM.txt 30672–30676: on
`C = B_R × [t₀, t₁]` (`0 < t₀`), every subsequence `Dw ∘ σ` has a further subsequence converging
weakly in `L²(C)` to some `G ∈ L²(C)` which is the spatial weak gradient of `u` in
`B_R × (t₀, t₁)`. -/
theorem exists_subseq_weakTendsto_cyl {w : ℕ → Vec d × ℝ → ℝ} {Dw : ℕ → Vec d × ℝ → Vec d}
    {u : Vec d × ℝ → ℝ} {R t₀ t₁ : ℝ} (ht₀ : 0 < t₀)
    (hsol : ∀ᶠ k in atTop, ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
      v.toFun =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] w k ∧
      ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.grad z = Dw k z)
    (hE : ∃ M : ℝ, ∀ᶠ k in atTop, ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁,
      ENNReal.ofReal (euclideanSq (Dw k z)) ≤ ENNReal.ofReal M)
    (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    (hunif : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K → TendstoUniformlyOn w u atTop K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ (s : ℕ → ℕ) (G : Vec d × ℝ → Vec d), StrictMono s ∧
      MemLp G 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) ∧
      WeakTendsto (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁))
        (fun k => Dw (σ (s k))) G ∧
      IsSpaceGradOn u G (ball (0 : Vec d) R ×ˢ Ioo t₀ t₁) := by
  obtain ⟨M, hM⟩ := hE
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hsol.and hM)
  have hk : ∀ k, k₀ ≤ σ (k + k₀) := fun k =>
    le_trans (Nat.le_add_left k₀ k) (hσ.id_le _)
  have hF : ∀ k, MemLp (Dw (σ (k + k₀))) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) := fun k => by
    obtain ⟨⟨v, -, hv⟩, -⟩ := hk₀ _ (hk k)
    exact memLp_of_grad_eq v hv
  have hFb : ∀ k, ∫ z, euclideanSq (Dw (σ (k + k₀)) z)
      ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) ≤ max M 0 := fun k =>
    integral_le_of_lintegral_le (fun z => zero_le_euclideanSq _)
      (integrable_euclideanSq (hF k)).aestronglyMeasurable (hk₀ _ (hk k)).2
  obtain ⟨s, G, hs, hG, hlim⟩ := exists_subseq_weakTendsto (fun k => Dw (σ (k + k₀))) hF hFb
  have hs' : StrictMono fun k => s k + k₀ := fun a b hab => Nat.add_lt_add_right (hs hab) _
  refine ⟨fun k => s k + k₀, G, hs', hG, hlim, ?_⟩
  refine isSpaceGradOn_of_cyl fun i ζ hζ hζc hζO => ?_
  exact integral_mul_parSpaceGrad_of_weakTendsto ht₀ hsol hu hunif
    (φ := fun k => σ (s k + k₀)) (hσ.comp hs') hlim i hζ hζc hζO

/-! ### Gluing over the cylinders `C_n = B_{n+1} × [1/(n+2), n+2]` -/

/-- The index of a point `(x, t)`, `t > 0`: `⌈max(|x|, t, 1/t)⌉`. -/
def cylIndex (z : Vec d × ℝ) : ℕ := ⌈max (euclideanNorm z.1) (max z.2 z.2⁻¹)⌉₊

/-- The open cylinder `O_n = B_{n+1} × (1/(n+2), n+2)`. -/
def openCyl (d n : ℕ) : Set (Vec d × ℝ) :=
  ball (0 : Vec d) ((n : ℝ) + 1) ×ˢ Ioo (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)

/-- The parameters of `C_n`: `n + 1 > 0` and `0 < 1/(n+2) < n+2`. -/
theorem cyl_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 ∧ (0 : ℝ) < ((n : ℝ) + 2)⁻¹ ∧
    ((n : ℝ) + 2)⁻¹ < (n : ℝ) + 2 := by
  have hn := n.cast_nonneg (α := ℝ)
  refine ⟨by linarith, by positivity, ?_⟩
  have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
  exact (inv_lt_one_of_one_lt₀ h1).trans h1

/-- A point `(x, t)` with `t > 0` lies in `O_{cylIndex (x, t)}`. -/
theorem mem_openCyl_cylIndex {z : Vec d × ℝ} (hz : 0 < z.2) : z ∈ openCyl d (cylIndex z) := by
  have hN := Nat.le_ceil (max (euclideanNorm z.1) (max z.2 z.2⁻¹))
  have h1 := le_max_left (euclideanNorm z.1) (max z.2 z.2⁻¹)
  have h2 := le_max_left z.2 z.2⁻¹
  have h3 := le_max_right z.2 z.2⁻¹
  have h4 := le_max_right (euclideanNorm z.1) (max z.2 z.2⁻¹)
  set N : ℝ := (cylIndex z : ℝ) with hNdef
  have hN' : max (euclideanNorm z.1) (max z.2 z.2⁻¹) ≤ N := hN
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_ball_zero]
    linarith
  · exact inv_lt_of_inv_lt₀ hz (by linarith)
  · linarith

/-- `O_n` is open. -/
theorem isOpen_openCyl (n : ℕ) : IsOpen (openCyl d n) :=
  (isOpen_ball 0 _).prod isOpen_Ioo

/-- **The glued gradient.** Filled gap for AKM.txt 30672–30676: there is one `Du` such that on
every cylinder `C = B_R × [t₀, t₁]` (`0 < t₀ < t₁`), `Du ∈ L²(C)`, `Du` is the spatial weak
gradient of `u` in `B_R × (t₀, t₁)`, and every subsequence of `Dw` has a further subsequence
converging weakly in `L²(C)` to `Du`. Construction: weak limits `G_n` on the cylinders
`C_n = B_{n+1} × [1/(n+2), n+2]`, and `Du(z) = G_{n(z)}(z)` with `z ∈ B_{n(z)+1} × (1/(n(z)+2),
n(z)+2)`; by uniqueness every weak limit on `C` agrees with `Du` a.e. -/
theorem exists_glued_gradient {w : ℕ → Vec d × ℝ → ℝ} {Dw : ℕ → Vec d × ℝ → Vec d}
    {u : Vec d × ℝ → ℝ}
    (hsol : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ → ∀ᶠ k in atTop,
      ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
        v.toFun =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] w k ∧
        ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.grad z = Dw k z)
    (hE : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ → ∃ M : ℝ, ∀ᶠ k in atTop,
      ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Dw k z)) ≤
        ENNReal.ofReal M)
    (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    (hunif : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K → TendstoUniformlyOn w u atTop K) :
    ∃ Du : Vec d × ℝ → Vec d, ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ →
      MemLp Du 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) ∧
      IsSpaceGradOn u Du (ball (0 : Vec d) R ×ˢ Ioo t₀ t₁) ∧
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ s : ℕ → ℕ, StrictMono s ∧
        WeakTendsto (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁))
          (fun k => Dw (σ (s k))) Du := by
  -- the limits on the cylinders `C_n`
  have hlimn : ∀ n : ℕ, ∃ G : Vec d × ℝ → Vec d,
      MemLp G 2 (volume.restrict (ball (0 : Vec d) ((n : ℝ) + 1) ×ˢ
        Icc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2))) ∧ IsSpaceGradOn u G (openCyl d n) := by
    intro n
    obtain ⟨h1, h2, h3⟩ := cyl_pos n
    obtain ⟨-, G, -, hG, -, hGs⟩ := exists_subseq_weakTendsto_cyl h2 (hsol _ h1 _ _ h2 h3)
      (hE _ h1 _ _ h2 h3) hu hunif strictMono_id
    exact ⟨G, hG, hGs⟩
  choose G hGmem hGgrad using hlimn
  refine ⟨fun z => G (cylIndex z) z, ?_⟩
  -- every spatial weak gradient in an open `O ⊆ ℝ^d × (0, ∞)` agrees a.e. with the glued one
  have hkey : ∀ (O : Set (Vec d × ℝ)) (G' : Vec d × ℝ → Vec d), IsOpen O →
      O ⊆ univ ×ˢ Ioi 0 → (∀ i, IntegrableOn (fun z => G' z i) O) → IsSpaceGradOn u G' O →
      ∀ᵐ z, z ∈ O → G (cylIndex z) z = G' z := by
    intro O G' hO hOpos hG'i hG'
    have hn : ∀ n : ℕ, ∀ᵐ z, z ∈ O ∩ openCyl d n → G n z = G' z := by
      intro n
      have hfin := isFiniteMeasure_cyl (d := d) ((n : ℝ) + 1) (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)
      have hsub : O ∩ openCyl d n ⊆ ball (0 : Vec d) ((n : ℝ) + 1) ×ˢ
          Icc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) :=
        inter_subset_right.trans (prod_mono subset_rfl Ioo_subset_Icc_self)
      exact ae_eq_of_isSpaceGradOn (hO.inter (isOpen_openCyl n))
        (fun i => IntegrableOn.mono_set ((memLp_pi_iff.1 (hGmem n) i).integrable one_le_two)
          hsub)
        (fun i => (hG'i i).mono_set inter_subset_left)
        ((hGgrad n).mono inter_subset_right) (hG'.mono inter_subset_left)
    filter_upwards [ae_all_iff.2 hn] with z hz hzO
    exact hz _ ⟨hzO, mem_openCyl_cylIndex (hOpos hzO).2⟩
  intro R hR t₀ t₁ ht₀ ht₁
  have hfin := isFiniteMeasure_cyl (d := d) R t₀ t₁
  have hOpos : ball (0 : Vec d) R ×ˢ Ioo t₀ t₁ ⊆ univ ×ˢ Ioi 0 := fun z hz =>
    ⟨mem_univ _, lt_trans ht₀ hz.2.1⟩
  have hOC : ball (0 : Vec d) R ×ˢ Ioo t₀ t₁ ⊆ ball (0 : Vec d) R ×ˢ Icc t₀ t₁ :=
    prod_mono subset_rfl Ioo_subset_Icc_self
  -- along any subsequence: a further subsequence and a weak limit equal to the glued one a.e.
  have hsub : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ (s : ℕ → ℕ) (G' : Vec d × ℝ → Vec d),
      StrictMono s ∧ MemLp G' 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) ∧
      WeakTendsto (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁))
        (fun k => Dw (σ (s k))) G' ∧
      IsSpaceGradOn u G' (ball (0 : Vec d) R ×ˢ Ioo t₀ t₁) ∧
      (fun z => G (cylIndex z) z) =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] G' := by
    intro σ hσ
    obtain ⟨s, G', hs, hG', hlim, hG'g⟩ := exists_subseq_weakTendsto_cyl ht₀
      (hsol R hR t₀ t₁ ht₀ ht₁) (hE R hR t₀ t₁ ht₀ ht₁) hu hunif hσ
    have hae := hkey _ G' ((isOpen_ball 0 R).prod isOpen_Ioo) hOpos
      (fun i => IntegrableOn.mono_set ((memLp_pi_iff.1 hG' i).integrable one_le_two) hOC) hG'g
    refine ⟨s, G', hs, hG', hlim, hG'g, ?_⟩
    refine (ae_restrict_iff' (measurableSet_cyl R t₀ t₁)).2 ?_
    filter_upwards [hae, ae_mem_Ioo_of_mem_Icc (d := d) R t₀ t₁] with z h1 h2 hz
    exact h1 (h2 hz)
  obtain ⟨-, G', -, hG', -, hG'g, hae⟩ := hsub id strictMono_id
  refine ⟨hG'.ae_eq hae.symm, ?_, fun σ hσ => ?_⟩
  · intro i ζ hζ hζc hζO
    rw [hG'g i ζ hζ hζc hζO]
    congr 1
    refine integral_congr_ae ?_
    have hae' := (ae_restrict_iff' (measurableSet_cyl R t₀ t₁)).1 hae
    filter_upwards [hae'] with z hz
    by_cases hzC : z ∈ tsupport ζ
    · rw [hz (hOC (hζO hzC))]
    · rw [image_eq_zero_of_notMem_tsupport hzC, mul_zero, mul_zero]
  · obtain ⟨s, G'', hs, -, hlim, -, hae''⟩ := hsub σ hσ
    refine ⟨s, hs, fun ψ hψ => ?_⟩
    have e : ∫ z, dot (G'' z) (ψ z) ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) =
        ∫ z, dot (G (cylIndex z) z) (ψ z) ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
      integral_congr_ae (hae''.mono fun z hz => by simp only at hz ⊢; rw [hz])
    rw [← e]
    exact hlim ψ hψ

end WeakL2Glue

end QSH
