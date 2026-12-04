import QuantitativeStochasticHomogenization.Front.Notation

/-!
# Midpoint bounds and `C^{1,1}` regularity

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.1.

For a function `f : ℝ^d → ℝ` satisfying the two-sided midpoint bound (11.10)
`¼|p₁ - p₂|² ≤ f(p₁) + f(p₂) - 2 f((p₁ + p₂)/2) ≤ (Λ/4)|p₁ - p₂|²`
and bounded above on every ball, we prove that `f` is differentiable and that its gradient
satisfies the strong monotonicity (11.6)
`(∇f(p₁) - ∇f(p₂)) · (p₁ - p₂) ≥ |p₁ - p₂|²` and the Lipschitz bound (11.7)
`|∇f(p₁) - ∇f(p₂)| ≤ Λ |p₁ - p₂|`.

The proof shows that `f - ½|·|²` and `Λ/2 |·|² - f` are midpoint convex and continuous, hence
convex, and combines their subgradients into a quadratic two-sided bound around every point.
-/

namespace QSH

variable {d : ℕ}

private lemma dot_comm (x y : Vec d) : dot x y = dot y x := by
  simp [dot, mul_comm]

private lemma dot_add_left (x y z : Vec d) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private lemma dot_add_right (x y z : Vec d) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_left (x y z : Vec d) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

private lemma dot_sub_right (x y z : Vec d) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private lemma dot_smul_left (c : ℝ) (x y : Vec d) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

private lemma dot_smul_right (c : ℝ) (x y : Vec d) : dot x (c • y) = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_left_comm]

private lemma euclideanSq_nonneg (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma euclideanSq_pos {x : Vec d} (hx : x ≠ 0) : 0 < euclideanSq x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  exact lt_of_lt_of_le (mul_self_pos.2 hi)
    (Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i))

private lemma euclideanSq_add (x y : Vec d) :
    euclideanSq (x + y) = euclideanSq x + 2 * dot x y + euclideanSq y := by
  simp only [euclideanSq, dot_add_left, dot_add_right, dot_comm y x]
  ring

private lemma euclideanSq_smul (c : ℝ) (x : Vec d) :
    euclideanSq (c • x) = c ^ 2 * euclideanSq x := by
  simp only [euclideanSq, dot_smul_left, dot_smul_right]
  ring

private lemma euclideanSq_neg (x : Vec d) : euclideanSq (-x) = euclideanSq x := by
  have : -x = (-1 : ℝ) • x := by simp
  rw [this, euclideanSq_smul]
  ring

private lemma euclideanSq_midpoint (a b : Vec d) :
    euclideanSq ((1 / 2 : ℝ) • (a + b)) =
      (euclideanSq a + euclideanSq b) / 2 - euclideanSq (a - b) / 4 := by
  have h : a - b = a + (-1 : ℝ) • b := by simp [sub_eq_add_neg]
  rw [euclideanSq_smul, euclideanSq_add, h, euclideanSq_add, euclideanSq_smul, dot_smul_right]
  ring

private lemma euclideanNorm_nonneg (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private lemma euclideanNorm_sq (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg x)

private lemma euclideanNorm_eq (x : Vec d) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclideanNorm, euclideanSq, dot, sq]

private lemma dot_eq_inner (x y : Vec d) :
    dot x y = inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) := by
  simp [dot, PiLp.inner_apply, mul_comm]

private lemma dot_le_euclideanNorm_mul (x y : Vec d) :
    dot x y ≤ euclideanNorm x * euclideanNorm y := by
  rw [dot_eq_inner, euclideanNorm_eq, euclideanNorm_eq]
  exact real_inner_le_norm _ _

private lemma euclideanNorm_add_le (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  simp only [euclideanNorm_eq]
  exact norm_add_le _ _


section MidpointConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma midpoint_iterate {F : E → ℝ}
    (h : ∀ a b, F ((1 / 2 : ℝ) • (a + b)) ≤ (F a + F b) / 2) (m u : E) {M : ℝ}
    (hu : F (m + u) ≤ M) (n : ℕ) :
    F (m + (1 / 2 : ℝ) ^ n • u) ≤ F m + (1 / 2 : ℝ) ^ n * (M - F m) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    have e : m + (1 / 2 : ℝ) ^ (n + 1) • u =
        (1 / 2 : ℝ) • (m + (m + (1 / 2 : ℝ) ^ n • u)) := by
      rw [pow_succ]; module
    rw [e]
    have := h m (m + (1 / 2 : ℝ) ^ n • u)
    rw [pow_succ]
    linarith

private lemma continuousAt_of_midpoint {F : E → ℝ}
    (h : ∀ a b, F ((1 / 2 : ℝ) • (a + b)) ≤ (F a + F b) / 2) (m : E)
    (hb : ∃ M, ∀ᶠ y in nhds m, F y ≤ M) : ContinuousAt F m := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hM
  have hbd : ∀ u : E, ‖u‖ < r → F (m + u) ≤ M := fun u hu =>
    hball (m + u) (by simpa [dist_eq_norm] using hu)
  have hmM : F m ≤ M := by simpa using hbd 0 (by simpa using hr)
  have key : ∀ u : E, ‖u‖ < r → ∀ n : ℕ,
      |F (m + (1 / 2 : ℝ) ^ n • u) - F m| ≤ (1 / 2 : ℝ) ^ n * (M - F m) := by
    intro u hu n
    have h1 := midpoint_iterate h m u (hbd u hu) n
    have h2 := midpoint_iterate h m (-u) (hbd (-u) (by simpa using hu)) n
    have h3 := h (m + (1 / 2 : ℝ) ^ n • u) (m + (1 / 2 : ℝ) ^ n • (-u))
    have e : (1 / 2 : ℝ) • ((m + (1 / 2 : ℝ) ^ n • u) + (m + (1 / 2 : ℝ) ^ n • (-u))) = m := by
      module
    rw [e] at h3
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hpos : 0 < M - F m + 1 := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hn' : (1 / 2 : ℝ) ^ n * (M - F m + 1) < ε := (lt_div_iff₀ hpos).1 hn
  have h2n : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  refine ⟨(1 / 2 : ℝ) ^ n * r, by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  have hu : ‖(2 : ℝ) ^ n • (y - m)‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * r) = r := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [← this]
    exact mul_lt_mul_of_pos_left hy (by positivity)
  have e : m + (1 / 2 : ℝ) ^ n • ((2 : ℝ) ^ n • (y - m)) = y := by
    rw [smul_smul, ← mul_pow]; norm_num
  have := key _ hu n
  rw [e] at this
  rw [Real.dist_eq]
  nlinarith

private lemma convexOn_of_midpoint {F : E → ℝ}
    (h : ∀ a b, F ((1 / 2 : ℝ) • (a + b)) ≤ (F a + F b) / 2) (hc : Continuous F) :
    ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  set φ : ℝ → ℝ := fun τ => F (a + τ • (b - a)) - ((1 - τ) * F a + τ * F b) with hφ
  have hφc : Continuous φ :=
    (hc.comp (continuous_const.add (continuous_id.smul continuous_const))).sub (by fun_prop)
  have hφmid : ∀ σ τ, φ ((σ + τ) / 2) ≤ (φ σ + φ τ) / 2 := by
    intro σ τ
    have h1 := h (a + σ • (b - a)) (a + τ • (b - a))
    have e : (1 / 2 : ℝ) • ((a + σ • (b - a)) + (a + τ • (b - a))) =
        a + ((σ + τ) / 2) • (b - a) := by module
    rw [e] at h1
    simp only [hφ]
    linarith
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφ1 : φ 1 = 0 := by simp [hφ]
  have claim : ∀ τ ∈ Set.Icc (0 : ℝ) 1, φ τ ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨τ₁, hτ₁, hpos⟩ := hcon
    obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 zero_le_one) hφc.continuousOn
    have hM : ∀ τ ∈ Set.Icc (0 : ℝ) 1, φ τ ≤ φ t₁ := fun τ hτ => isMaxOn_iff.1 hmax τ hτ
    have hMpos : 0 < φ t₁ := lt_of_lt_of_le hpos (hM τ₁ hτ₁)
    set T : Set ℝ := Set.Icc 0 1 ∩ φ ⁻¹' {φ t₁} with hT
    have hTc : IsCompact T :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage hφc)
    have hTne : T.Nonempty := ⟨t₁, ht₁, rfl⟩
    have ht₀ : sInf T ∈ T := hTc.sInf_mem hTne
    have hle : ∀ τ ∈ T, sInf T ≤ τ := fun τ hτ => csInf_le hTc.bddBelow hτ
    set t₀ := sInf T with ht₀def
    obtain ⟨⟨h0, h1⟩, hφt₀⟩ := ht₀
    have hφt₀' : φ t₀ = φ t₁ := hφt₀
    have hne0 : t₀ ≠ 0 := by
      intro h; rw [h, hφ0] at hφt₀'; linarith
    have hne1 : t₀ ≠ 1 := by
      intro h; rw [h, hφ1] at hφt₀'; linarith
    have hlt0 : 0 < t₀ := lt_of_le_of_ne h0 (Ne.symm hne0)
    have hlt1 : t₀ < 1 := lt_of_le_of_ne h1 hne1
    set s := min t₀ (1 - t₀) with hs
    have hspos : 0 < s := lt_min hlt0 (by linarith)
    have hs1 : s ≤ t₀ := min_le_left _ _
    have hs2 : s ≤ 1 - t₀ := min_le_right _ _
    have hA : φ (t₀ - s) < φ t₁ := by
      refine lt_of_le_of_ne (hM _ ⟨by linarith, by linarith⟩) fun heq => ?_
      have := hle (t₀ - s) ⟨⟨by linarith, by linarith⟩, heq⟩
      linarith
    have hB : φ (t₀ + s) ≤ φ t₁ := hM _ ⟨by linarith, by linarith⟩
    have hmid := hφmid (t₀ - s) (t₀ + s)
    have e : (t₀ - s + (t₀ + s)) / 2 = t₀ := by ring
    rw [e] at hmid
    linarith
  have hts : s = 1 - t := by linarith
  subst hts
  have e : (1 - t) • a + t • b = a + t • (b - a) := by module
  have := claim t ⟨ht, by linarith⟩
  simp only [hφ] at this
  rw [e]
  simp only [smul_eq_mul]
  linarith

end MidpointConvex

section Subgradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_subgradient {F : E → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (hc : Continuous F) (m : E) : ∃ ℓ : E →L[ℝ] ℝ, ∀ y, F m + ℓ (y - m) ≤ F y := by
  set s : Set (E × ℝ) := {p | F p.1 < p.2} with hs
  have hconv : Convex ℝ s := by
    intro p hp q hq a b ha hb hab
    simp only [hs, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    have h1 := hF.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at h1
    have hpos : 0 < a ∨ 0 < b := by
      by_contra hh
      push Not at hh
      linarith [hh.1, hh.2]
    rcases hpos with h | h
    · nlinarith [mul_pos h (sub_pos.2 hp), mul_nonneg hb (sub_nonneg.2 hq.le)]
    · nlinarith [mul_pos h (sub_pos.2 hq), mul_nonneg ha (sub_nonneg.2 hp.le)]
  have hopen : IsOpen s := isOpen_lt (hc.comp continuous_fst) continuous_snd
  have hm : (m, F m) ∉ s := by simp [hs]
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hconv hopen hm
  set ℓ0 : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ E ℝ) with hℓ0
  set c : ℝ := φ (0, 1) with hcdef
  have hsplit : ∀ y r, φ (y, r) = ℓ0 y + r * c := by
    intro y r
    have : (y, r) = (y, 0) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
    simp [hℓ0, hcdef]
  have key : ∀ y r, F y < r → ℓ0 y + r * c < ℓ0 m + F m * c := fun y r hr => by
    have := hφ (y, r) hr
    rwa [hsplit, hsplit] at this
  have hcneg : c < 0 := by
    have := key m (F m + 1) (by linarith)
    nlinarith
  have hmax : ∀ y, ℓ0 y + F y * c ≤ ℓ0 m + F m * c := by
    intro y
    by_contra hlt
    push Not at hlt
    set ε := (ℓ0 y + F y * c - (ℓ0 m + F m * c)) / (-c) with hε
    have hεpos : 0 < ε := div_pos (by linarith) (by linarith)
    have h1 := key y (F y + ε) (by linarith)
    have hcε : ε * c = -(ℓ0 y + F y * c - (ℓ0 m + F m * c)) := by
      have hc0 : c ≠ 0 := hcneg.ne
      rw [hε]; field_simp
    nlinarith
  refine ⟨(-c)⁻¹ • ℓ0, fun y => ?_⟩
  have h1 := hmax y
  simp only [smul_apply, map_sub, smul_eq_mul]
  have : (-c)⁻¹ * (ℓ0 y - ℓ0 m) ≤ F y - F m := by
    rw [inv_mul_le_iff₀ (by linarith)]
    nlinarith
  linarith

end Subgradient

private lemma dot_neg_right (x y : Vec d) : dot x (-y) = -dot x y := by
  simp [dot, Finset.sum_neg_distrib]

private lemma le_zero_of_forall_le_mul {w B : ℝ} (h : ∀ t : ℝ, 0 < t → w ≤ t * B) : w ≤ 0 := by
  have hlim : Filter.Tendsto (fun t : ℝ => t * B) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun t : ℝ => t * B) (nhds 0) (nhds (0 * B)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => h t ht)

private lemma dotCLM_apply (m u : Vec d) :
    (∑ i, m i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) u = dot m u := by
  simp [dot]

section QuadraticSandwich

variable {Λ : ℝ} {f : Vec d → ℝ}

private lemma exists_quadratic_sandwich
    (hlow : ∀ p₁ p₂ : Vec d, (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤
      f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)))
    (hup : ∀ p₁ p₂ : Vec d, f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)) ≤
      Λ / 4 * euclideanSq (p₁ - p₂))
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p : Vec d, euclideanNorm p ≤ R → f p ≤ M) (m : Vec d) :
    ∃ L : Vec d →L[ℝ] ℝ, ∀ u : Vec d,
      f m + L u + (1 / 2 : ℝ) * euclideanSq u ≤ f (m + u) ∧
      f (m + u) ≤ f m + L u + Λ / 2 * euclideanSq u := by
  set g : Vec d → ℝ := fun p => f p - (1 / 2 : ℝ) * euclideanSq p with hg
  set k : Vec d → ℝ := fun p => Λ / 2 * euclideanSq p - f p with hk
  have hg_mid : ∀ a b, g ((1 / 2 : ℝ) • (a + b)) ≤ (g a + g b) / 2 := by
    intro a b
    have := hlow a b
    simp only [hg, euclideanSq_midpoint]
    linarith
  have hk_mid : ∀ a b, k ((1 / 2 : ℝ) • (a + b)) ≤ (k a + k b) / 2 := by
    intro a b
    have := hup a b
    simp only [hk, euclideanSq_midpoint]
    linarith
  have hq : Continuous fun p : Vec d => euclideanSq p := by
    unfold euclideanSq dot; fun_prop
  have hn : Continuous fun p : Vec d => euclideanNorm p := by
    unfold euclideanNorm; exact Real.continuous_sqrt.comp hq
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun m => continuousAt_of_midpoint hg_mid m ?_
    obtain ⟨M, hM⟩ := hbdd (euclideanNorm m + 1)
    refine ⟨M, ?_⟩
    have hopen : IsOpen {p : Vec d | euclideanNorm p < euclideanNorm m + 1} :=
      isOpen_lt hn continuous_const
    have hmem : m ∈ {p : Vec d | euclideanNorm p < euclideanNorm m + 1} := by
      show euclideanNorm m < euclideanNorm m + 1
      exact lt_add_one _
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have h1 := hM p hp.le
    have h2 := euclideanSq_nonneg p
    simp only [hg]
    linarith
  have hfc : Continuous f := by
    have := hgc.add
      (continuous_const.mul hq : Continuous fun p : Vec d => (1 / 2 : ℝ) * euclideanSq p)
    convert this using 1
    ext p; simp [hg]
  have hkc : Continuous k := (continuous_const.mul hq).sub hfc
  have hgconv := convexOn_of_midpoint hg_mid hgc
  have hkconv := convexOn_of_midpoint hk_mid hkc
  obtain ⟨ℓ, hℓ⟩ := exists_subgradient hgconv hgc m
  obtain ⟨ℓ', hℓ'⟩ := exists_subgradient hkconv hkc m
  have hsum : ∀ u, ℓ u + ℓ' u ≤ (Λ - 1) * dot m u + (Λ - 1) / 2 * euclideanSq u := by
    intro u
    have h1 := hℓ (m + u)
    have h2 := hℓ' (m + u)
    rw [add_sub_cancel_left] at h1 h2
    have h3 := euclideanSq_add m u
    simp only [hg, hk] at h1 h2
    rw [h3] at h1 h2
    linarith
  have hzero : ∀ u, ℓ u + ℓ' u ≤ (Λ - 1) * dot m u := by
    intro u
    have : ℓ u + ℓ' u - (Λ - 1) * dot m u ≤ 0 := by
      refine le_zero_of_forall_le_mul (B := (Λ - 1) / 2 * euclideanSq u) fun t ht => ?_
      have h := hsum (t • u)
      rw [map_smul, map_smul, dot_smul_right, euclideanSq_smul] at h
      simp only [smul_eq_mul] at h
      have h' : t * (ℓ u + ℓ' u - (Λ - 1) * dot m u) ≤
          t * (t * ((Λ - 1) / 2 * euclideanSq u)) := by nlinarith
      exact le_of_mul_le_mul_left h' ht
    linarith
  have hlin : ∀ u, ℓ u + ℓ' u = (Λ - 1) * dot m u := by
    intro u
    refine le_antisymm (hzero u) ?_
    have := hzero (-u)
    rw [map_neg, map_neg, dot_neg_right] at this
    linarith
  refine ⟨ℓ + ∑ i, m i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ), fun u => ?_⟩
  rw [add_apply, dotCLM_apply]
  have h1 := hℓ (m + u)
  have h2 := hℓ' (m + u)
  rw [add_sub_cancel_left] at h1 h2
  have h3 := euclideanSq_add m u
  have h4 := hlin u
  simp only [hg, hk] at h1 h2
  rw [h3] at h1 h2
  constructor <;> linarith

end QuadraticSandwich

private lemma hasFDerivAt_of_quadratic_bound {f : Vec d → ℝ} {L : Vec d →L[ℝ] ℝ} {m : Vec d}
    {C : ℝ} (h : ∀ u, |f (m + u) - f m - L u| ≤ C * euclideanSq u) : HasFDerivAt f L m := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := |C| * d + 1 with hK
  have hKpos : 0 < K := by positivity
  have hsq : ∀ u : Vec d, euclideanSq u ≤ d * ‖u‖ ^ 2 := by
    intro u
    calc euclideanSq u = ∑ i, u i * u i := rfl
      _ ≤ ∑ _i : Fin d, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm u i
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (u i), sq_abs (u i)]
      _ = d * ‖u‖ ^ 2 := by simp
  filter_upwards [Metric.ball_mem_nhds (0 : Vec d) (div_pos hc hKpos)] with u hu
  rw [mem_ball_zero_iff, lt_div_iff₀ hKpos] at hu
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : ‖f (m + u) - f m - L u‖ ≤ |C| * (d * ‖u‖ ^ 2) :=
    calc ‖f (m + u) - f m - L u‖ = |f (m + u) - f m - L u| := Real.norm_eq_abs _
      _ ≤ C * euclideanSq u := h u
      _ ≤ |C| * euclideanSq u := mul_le_mul_of_nonneg_right (le_abs_self C) (euclideanSq_nonneg u)
      _ ≤ |C| * (d * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left (hsq u) (abs_nonneg C)
  have h2 : |C| * (d * ‖u‖ ^ 2) ≤ K * ‖u‖ ^ 2 := by
    rw [hK]; nlinarith [sq_nonneg ‖u‖]
  have h3 : K * ‖u‖ ^ 2 ≤ c * ‖u‖ := by
    have : K * ‖u‖ ^ 2 = (‖u‖ * K) * ‖u‖ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hu.le (norm_nonneg u)
  linarith

private lemma clm_apply_eq_dot_gradient {f : Vec d → ℝ} {L : Vec d →L[ℝ] ℝ} {m : Vec d}
    (h : HasFDerivAt f L m) (u : Vec d) : L u = dot (gradient f m) u := by
  have hg : ∀ i, gradient f m i = L (unitVector i) := fun i => by
    simp [gradient, coordinateDerivative, h.fderiv]
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum, dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (u i) : Vec d) = u i • unitVector i := by
    ext j; simp [unitVector, Pi.single_apply]
  rw [this, map_smul, hg, smul_eq_mul, mul_comm]

section Derivative

variable {Λ : ℝ} {f : Vec d → ℝ}

private lemma exists_hasFDerivAt_and_bounds
    (hlow : ∀ p₁ p₂ : Vec d, (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤
      f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)))
    (hup : ∀ p₁ p₂ : Vec d, f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)) ≤
      Λ / 4 * euclideanSq (p₁ - p₂))
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p : Vec d, euclideanNorm p ≤ R → f p ≤ M) (m : Vec d) :
    ∃ L : Vec d →L[ℝ] ℝ, HasFDerivAt f L m ∧ ∀ u : Vec d,
      f m + dot (gradient f m) u + (1 / 2 : ℝ) * euclideanSq u ≤ f (m + u) ∧
      f (m + u) ≤ f m + dot (gradient f m) u + Λ / 2 * euclideanSq u := by
  obtain ⟨L, hL⟩ := exists_quadratic_sandwich hlow hup hbdd m
  have hd : HasFDerivAt f L m := by
    refine hasFDerivAt_of_quadratic_bound (C := (1 + |Λ|) / 2) fun u => ?_
    obtain ⟨h1, h2⟩ := hL u
    have h3 := euclideanSq_nonneg u
    rw [abs_le]
    constructor <;> nlinarith [le_abs_self Λ, abs_nonneg Λ]
  refine ⟨L, hd, fun u => ?_⟩
  rw [← clm_apply_eq_dot_gradient hd]
  exact hL u

end Derivative

private lemma cocoercive_aux {a : Vec d → ℝ} {G : Vec d → Vec d} {c : ℝ}
    (hlow : ∀ x y, a x + dot (G x) (y - x) ≤ a y)
    (hup : ∀ x y, a y ≤ a x + dot (G x) (y - x) + c / 2 * euclideanSq (y - x)) (x z : Vec d)
    (t : ℝ) :
    (t - c * t ^ 2 / 2) * euclideanSq (G z - G x) ≤ a z - a x - dot (G x) (z - x) := by
  have h1 := hlow x (z - t • (G z - G x))
  have h2 := hup z (z - t • (G z - G x))
  have e1 : z - t • (G z - G x) - x = (z - x) - t • (G z - G x) := by abel
  have e2 : z - t • (G z - G x) - z = (-t) • (G z - G x) := by module
  rw [e1, dot_sub_right, dot_smul_right] at h1
  rw [e2, dot_smul_right, euclideanSq_smul] at h2
  have e3 : euclideanSq (G z - G x) = dot (G z) (G z - G x) - dot (G x) (G z - G x) := by
    rw [← dot_sub_left]; rfl
  have e4 : t * euclideanSq (G z - G x) =
      t * dot (G z) (G z - G x) - t * dot (G x) (G z - G x) := by rw [e3]; ring
  nlinarith

private lemma cocoercive_key {a : Vec d → ℝ} {G : Vec d → Vec d} {c : ℝ}
    (hlow : ∀ x y, a x + dot (G x) (y - x) ≤ a y)
    (hup : ∀ x y, a y ≤ a x + dot (G x) (y - x) + c / 2 * euclideanSq (y - x)) (x z : Vec d)
    (t : ℝ) :
    (2 * t - c * t ^ 2) * euclideanSq (G z - G x) ≤ dot (G z - G x) (z - x) := by
  have h1 := cocoercive_aux hlow hup x z t
  have h2 := cocoercive_aux hlow hup z x t
  have e : euclideanSq (G x - G z) = euclideanSq (G z - G x) := by
    rw [← euclideanSq_neg, neg_sub]
  rw [e] at h2
  have e2 : x - z = -(z - x) := by abel
  rw [e2, dot_neg_right] at h2
  rw [dot_sub_left]
  nlinarith

private lemma euclideanSq_sub_le_mul_dot {a : Vec d → ℝ} {G : Vec d → Vec d} {c : ℝ}
    (hlow : ∀ x y, a x + dot (G x) (y - x) ≤ a y)
    (hup : ∀ x y, a y ≤ a x + dot (G x) (y - x) + c / 2 * euclideanSq (y - x)) (hc : 0 ≤ c)
    (x z : Vec d) :
    euclideanSq (G z - G x) ≤ c * dot (G z - G x) (z - x) := by
  have key := cocoercive_key hlow hup x z
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    by_contra hcon
    push Not at hcon
    have hS : 0 < euclideanSq (G z - G x) := by linarith
    have := key ((dot (G z - G x) (z - x) + 1) / (2 * euclideanSq (G z - G x)))
    field_simp at this
    linarith
  · have := key (1 / c)
    have e : 2 * (1 / c) - c * (1 / c) ^ 2 = 1 / c := by field_simp; ring
    rw [e] at this
    calc euclideanSq (G z - G x) = c * ((1 / c) * euclideanSq (G z - G x)) := by
          field_simp
      _ ≤ c * dot (G z - G x) (z - x) := mul_le_mul_of_nonneg_left this hpos.le

section GradientBounds

variable {Λ : ℝ} {f : Vec d → ℝ}

/-- Differentiability of `f` from the two-sided midpoint bound (11.10) and local boundedness
above: the first-order statement behind (11.6) and (11.7) of Section 11.1. -/
theorem differentiable_of_midpoint_bounds
    (hlow : ∀ p₁ p₂ : Vec d, (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤
      f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)))
    (hup : ∀ p₁ p₂ : Vec d, f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)) ≤
      Λ / 4 * euclideanSq (p₁ - p₂))
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p : Vec d, euclideanNorm p ≤ R → f p ≤ M) :
    Differentiable ℝ f := fun m => by
  obtain ⟨L, hL, -⟩ := exists_hasFDerivAt_and_bounds hlow hup hbdd m
  exact hL.differentiableAt

/-- The lower first-order bound `f(p₁) + ∇f(p₁)·(p₂ - p₁) + ½|p₂ - p₁|² ≤ f(p₂)` obtained from
(11.10). -/
theorem add_dot_gradient_add_le_of_midpoint_bounds
    (hlow : ∀ p₁ p₂ : Vec d, (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤
      f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)))
    (hup : ∀ p₁ p₂ : Vec d, f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)) ≤
      Λ / 4 * euclideanSq (p₁ - p₂))
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p : Vec d, euclideanNorm p ≤ R → f p ≤ M) (p₁ p₂ : Vec d) :
    f p₁ + dot (gradient f p₁) (p₂ - p₁) + (1 / 2 : ℝ) * euclideanSq (p₂ - p₁) ≤ f p₂ := by
  obtain ⟨-, -, hb⟩ := exists_hasFDerivAt_and_bounds hlow hup hbdd p₁
  have := (hb (p₂ - p₁)).1
  rwa [add_sub_cancel] at this

/-- The upper first-order bound `f(p₂) ≤ f(p₁) + ∇f(p₁)·(p₂ - p₁) + (Λ/2)|p₂ - p₁|²` obtained
from (11.10). -/
theorem le_add_dot_gradient_add_of_midpoint_bounds
    (hlow : ∀ p₁ p₂ : Vec d, (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤
      f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)))
    (hup : ∀ p₁ p₂ : Vec d, f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)) ≤
      Λ / 4 * euclideanSq (p₁ - p₂))
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p : Vec d, euclideanNorm p ≤ R → f p ≤ M) (p₁ p₂ : Vec d) :
    f p₂ ≤ f p₁ + dot (gradient f p₁) (p₂ - p₁) + Λ / 2 * euclideanSq (p₂ - p₁) := by
  obtain ⟨-, -, hb⟩ := exists_hasFDerivAt_and_bounds hlow hup hbdd p₁
  have := (hb (p₂ - p₁)).2
  rwa [add_sub_cancel] at this

/-- Strong monotonicity (11.6) of the gradient: `|p₁ - p₂|² ≤ (∇f(p₁) - ∇f(p₂))·(p₁ - p₂)`. -/
theorem euclideanSq_le_dot_gradient_sub_of_midpoint_bounds
    (hlow : ∀ p₁ p₂ : Vec d, (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤
      f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)))
    (hup : ∀ p₁ p₂ : Vec d, f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)) ≤
      Λ / 4 * euclideanSq (p₁ - p₂))
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p : Vec d, euclideanNorm p ≤ R → f p ≤ M) (p₁ p₂ : Vec d) :
    euclideanSq (p₁ - p₂) ≤ dot (gradient f p₁ - gradient f p₂) (p₁ - p₂) := by
  have h1 := add_dot_gradient_add_le_of_midpoint_bounds hlow hup hbdd p₁ p₂
  have h2 := add_dot_gradient_add_le_of_midpoint_bounds hlow hup hbdd p₂ p₁
  have e : p₂ - p₁ = -(p₁ - p₂) := by abel
  rw [e, dot_neg_right, euclideanSq_neg] at h1
  rw [dot_sub_left]
  linarith

/-- Lipschitz bound (11.7) of the gradient: `|∇f(p₁) - ∇f(p₂)| ≤ Λ |p₁ - p₂|`. -/
theorem euclideanNorm_gradient_sub_le_of_midpoint_bounds
    (hlow : ∀ p₁ p₂ : Vec d, (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤
      f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)))
    (hup : ∀ p₁ p₂ : Vec d, f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)) ≤
      Λ / 4 * euclideanSq (p₁ - p₂))
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p : Vec d, euclideanNorm p ≤ R → f p ≤ M) (p₁ p₂ : Vec d) :
    euclideanNorm (gradient f p₁ - gradient f p₂) ≤ Λ * euclideanNorm (p₁ - p₂) := by
  by_cases h : p₁ = p₂
  · subst h
    have : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    simp [this]
  have hΛ : 1 ≤ Λ := by
    have h1 := add_dot_gradient_add_le_of_midpoint_bounds hlow hup hbdd p₁ p₂
    have h2 := le_add_dot_gradient_add_of_midpoint_bounds hlow hup hbdd p₁ p₂
    have hu : p₂ - p₁ ≠ 0 := fun h0 => h (sub_eq_zero.1 h0).symm
    have := euclideanSq_pos hu
    by_contra hcon
    push Not at hcon
    nlinarith
  set a : Vec d → ℝ := fun p => f p - (1 / 2 : ℝ) * euclideanSq p with ha
  set G : Vec d → Vec d := fun p => gradient f p - p with hG
  have hsplit : ∀ x y : Vec d, euclideanSq y = euclideanSq x + 2 * dot x (y - x) +
      euclideanSq (y - x) := fun x y => by
    have := euclideanSq_add x (y - x)
    rwa [add_sub_cancel] at this
  have hlow' : ∀ x y, a x + dot (G x) (y - x) ≤ a y := by
    intro x y
    have h1 := add_dot_gradient_add_le_of_midpoint_bounds hlow hup hbdd x y
    have h2 := hsplit x y
    simp only [ha, hG, dot_sub_left]
    linarith
  have hup' : ∀ x y, a y ≤ a x + dot (G x) (y - x) + (Λ - 1) / 2 * euclideanSq (y - x) := by
    intro x y
    have h1 := le_add_dot_gradient_add_of_midpoint_bounds hlow hup hbdd x y
    have h2 := hsplit x y
    simp only [ha, hG, dot_sub_left]
    linarith
  have hBH := euclideanSq_sub_le_mul_dot hlow' hup' (sub_nonneg.2 hΛ) p₂ p₁
  set v : Vec d := G p₁ - G p₂ with hv
  have hvd : gradient f p₁ - gradient f p₂ = v + (p₁ - p₂) := by
    simp only [hv, hG]; abel
  have hN : euclideanNorm v ≤ (Λ - 1) * euclideanNorm (p₁ - p₂) := by
    have hcs := dot_le_euclideanNorm_mul v (p₁ - p₂)
    have hsq := euclideanNorm_sq v
    have hn0 := euclideanNorm_nonneg v
    have hn1 := euclideanNorm_nonneg (p₁ - p₂)
    have hΛ' : 0 ≤ Λ - 1 := sub_nonneg.2 hΛ
    rcases hn0.eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg hΛ' hn1
    · have : euclideanNorm v * euclideanNorm v ≤
          euclideanNorm v * ((Λ - 1) * euclideanNorm (p₁ - p₂)) := by
        nlinarith [mul_nonneg hΛ' (sub_nonneg.2 hcs)]
      exact le_of_mul_le_mul_left this hpos
  rw [hvd]
  calc euclideanNorm (v + (p₁ - p₂)) ≤ euclideanNorm v + euclideanNorm (p₁ - p₂) :=
        euclideanNorm_add_le _ _
    _ ≤ Λ * euclideanNorm (p₁ - p₂) := by linarith

end GradientBounds

end QSH
