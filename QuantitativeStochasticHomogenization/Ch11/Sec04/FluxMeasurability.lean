import QuantitativeStochasticHomogenization.Ch11.Sec03.LocalMeasurability

/-!
# Measurability of the pairings of the flux with test functions

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, in preparation for Lemma 11.11.

The pairings `∫_U D_pL(q(x), x)·ψ(x) dx` of the flux of a Lagrangian `L` with fixed test
functions are measurable functions of `L`; this is what makes the random `Ĥ⁻¹` norms of
Lemma 11.11 measurable.

* `measurable_setIntegral_flux_mul`: for an open bounded `U`, a measurable field `q` and a
  measurable function `ψ`, both bounded on `U`, and a coordinate `i`, the map
  `L ↦ ∫_U D_pL(q(x), x)_i ψ(x) dx` is measurable (already for the σ-algebra `F_U`). It is the
  limit of the difference quotients `t⁻¹ (∫_U L(q + tψe_i, x) dx - ∫_U L(q, x) dx)`, which are
  measurable by the measurability of the energies; the convergence follows from the first-order
  lower and upper bounds of `L(·, x)`, which are uniform in `x`.
* `measurable_setIntegral_mul_of_memLp`: if the pairings `ω ↦ ∫_U F_ω ψ` with the bounded
  measurable `ψ` are measurable, then so are those with every `ψ ∈ L²(U)`, when each `F_ω` lies
  in `L²(U)`: truncate `ψ` and pass to the limit by dominated convergence.
* `measurable_setIntegral_flux_sub_const_mul`: the pairings
  `L ↦ ∫_U (D_pL(q(x), x) - c)_i ψ(x) dx` with `ψ ∈ L²(U)` are measurable.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

namespace FluxMeasurability

private lemma euclideanNorm_eq_toLp (x : Vec d) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclideanNorm, euclideanSq, dot, sq]

private lemma euclideanNorm_add_le (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  simp only [euclideanNorm_eq_toLp]
  exact norm_add_le _ _

private lemma euclideanNorm_nonneg (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private lemma euclideanNorm_sq (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

private lemma abs_apply_le_euclideanNorm (x : Vec d) (i : Fin d) : |x i| ≤ euclideanNorm x := by
  refine Real.abs_le_sqrt ?_
  calc x i ^ 2 = x i * x i := sq _
    _ ≤ ∑ j, x j * x j :=
        Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
          (Finset.mem_univ i)

private lemma norm_le_euclideanNorm (x : Vec d) : ‖x‖ ≤ euclideanNorm x :=
  (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg x)).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm x i

private lemma euclideanSq_smul_unitVector (c : ℝ) (i : Fin d) :
    euclideanSq (c • (unitVector i : Vec d)) = c ^ 2 := by
  simp [euclideanSq, dot, unitVector, Pi.single_apply, sq]

private lemma euclideanNorm_smul_unitVector (c : ℝ) (i : Fin d) :
    euclideanNorm (c • (unitVector i : Vec d)) = |c| := by
  rw [euclideanNorm, euclideanSq_smul_unitVector, Real.sqrt_sq_eq_abs]

private lemma dot_smul_unitVector (v : Vec d) (c : ℝ) (i : Fin d) :
    dot v (c • (unitVector i : Vec d)) = c * v i := by
  simp [dot, unitVector, Pi.single_apply, mul_comm]

/-- A bound on `|L(p, x)|` for `|p| ≤ R`, from (11.11). -/
private lemma abs_toFun_le (L : Lagrangian d Λ K) {R : ℝ} {p : Vec d}
    (hp : euclideanNorm p ≤ R) (x : Vec d) : |L.toFun p x| ≤ |Λ| / 2 * R ^ 2 + |K| * R := by
  have h0 : 0 ≤ euclideanNorm p := euclideanNorm_nonneg p
  have h2 : euclideanNorm p ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hp 2
  have hu := L.growth_upper p x
  have hl := L.growth_lower p x
  rw [← euclideanNorm_sq] at hu hl
  have e1 : Λ / 2 * euclideanNorm p ^ 2 ≤ |Λ| / 2 * R ^ 2 :=
    calc Λ / 2 * euclideanNorm p ^ 2 ≤ |Λ| / 2 * euclideanNorm p ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self Λ]) (by positivity)
      _ ≤ |Λ| / 2 * R ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : K * euclideanNorm p ≤ |K| * R :=
    calc K * euclideanNorm p ≤ |K| * euclideanNorm p :=
          mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * R := mul_le_mul_of_nonneg_left hp (abs_nonneg K)
  have e3 : -(|K| * R) ≤ K * euclideanNorm p := by
    have : -(|K| * euclideanNorm p) ≤ K * euclideanNorm p := by
      nlinarith [neg_abs_le K, mul_nonneg (abs_nonneg K) h0, abs_nonneg K]
    exact (neg_le_neg (mul_le_mul_of_nonneg_left hp (abs_nonneg K))).trans this
  have hR : 0 ≤ |Λ| / 2 * R ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (euclideanNorm p)]

/-- The energy density `x ↦ L(G(x), x)` is integrable on a set of finite measure when `G` is
measurable and bounded on it. -/
private lemma integrableOn_toFun_comp (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUf : volume U ≠ ⊤) {G : Vec d → Vec d} (hG : Measurable G) {R : ℝ}
    (hR : ∀ x ∈ U, euclideanNorm (G x) ≤ R) :
    IntegrableOn (fun x => L.toFun (G x) x) U := by
  refine Measure.integrableOn_of_bounded (M := |Λ| / 2 * R ^ 2 + |K| * R) hUf
    (L.measurable.comp (hG.prodMk measurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact abs_toFun_le L (hR x hx) x

/-- The difference quotient of `L(·, x)` in the direction `e_i` at `p` with increment `t a`
differs from `D_pL(p, x)_i a` by at most `(1 + |Λ|)/2 · t a²`, by the first-order lower and
upper bounds. -/
private lemma abs_quotient_sub_le (L : Lagrangian d Λ K) (p : Vec d) (x : Vec d) (i : Fin d)
    {t : ℝ} (ht : 0 < t) (a : ℝ) :
    |(L.toFun (p + (t * a) • unitVector i) x - L.toFun p x) / t - L.flux p x i * a| ≤
      (1 + |Λ|) / 2 * (t * a ^ 2) := by
  have hlow := L.add_dot_flux_add_le p (p + (t * a) • unitVector i) x
  have hup := L.le_add_dot_flux_add p (p + (t * a) • unitVector i) x
  rw [add_sub_cancel_left, dot_smul_unitVector, euclideanSq_smul_unitVector] at hlow hup
  have e : (L.toFun (p + (t * a) • unitVector i) x - L.toFun p x) / t - L.flux p x i * a =
      (L.toFun (p + (t * a) • unitVector i) x - L.toFun p x - t * a * L.flux p x i) / t := by
    field_simp
  rw [e, abs_le]
  have hΛ : Λ ≤ |Λ| := le_abs_self Λ
  have hsq : 0 ≤ (t * a) ^ 2 := sq_nonneg _
  have hc : (1 + |Λ|) / 2 * (t * a ^ 2) * t = (1 + |Λ|) / 2 * (t * a) ^ 2 := by ring
  constructor
  · rw [le_div_iff₀ ht]
    nlinarith [abs_nonneg Λ]
  · rw [div_le_iff₀ ht, hc]
    nlinarith [mul_le_mul_of_nonneg_right hΛ hsq]

/-- The directional perturbation `q + t ψ e_i` of a field. -/
private def perturb (q : Vec d → Vec d) (ψ : Vec d → ℝ) (i : Fin d) (t : ℝ) (x : Vec d) :
    Vec d :=
  q x + (t * ψ x) • unitVector i

private lemma measurable_perturb {q : Vec d → Vec d} {ψ : Vec d → ℝ} (hq : Measurable q)
    (hψ : Measurable ψ) (i : Fin d) (t : ℝ) : Measurable (perturb q ψ i t) :=
  hq.add ((measurable_const.mul hψ).smul_const _)

private lemma euclideanNorm_perturb_le {U : Set (Vec d)} {q : Vec d → Vec d} {ψ : Vec d → ℝ}
    {R M : ℝ} (hR : ∀ x ∈ U, euclideanNorm (q x) ≤ R) (hM : ∀ x ∈ U, |ψ x| ≤ M) (i : Fin d)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {x : Vec d} (hx : x ∈ U) :
    euclideanNorm (perturb q ψ i t x) ≤ R + M := by
  refine (euclideanNorm_add_le _ _).trans ?_
  rw [euclideanNorm_smul_unitVector, abs_mul, abs_of_pos ht0]
  have h0 : 0 ≤ |ψ x| := abs_nonneg _
  have := hM x hx
  nlinarith [hR x hx]

end FluxMeasurability

open FluxMeasurability

/-- **Measurability of the flux pairing**: for an open bounded `U`, a measurable field `q` and a
measurable function `ψ`, both bounded on `U`, and a coordinate `i`, the map
`L ↦ ∫_U D_pL(q(x), x)_i ψ(x) dx` is `F_U`-measurable. -/
theorem measurable_setIntegral_flux_mul {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {q : Vec d → Vec d} (hq : Measurable q)
    (hqb : ∃ R : ℝ, ∀ x ∈ U, euclideanNorm (q x) ≤ R) {ψ : Vec d → ℝ} (hψ : Measurable ψ)
    (hψb : ∃ M : ℝ, ∀ x ∈ U, |ψ x| ≤ M) (i : Fin d) :
    Measurable[lagrangianLocalSigma U]
      (fun L : Lagrangian d Λ K => ∫ x in U, L.flux (q x) x i * ψ x) := by
  obtain ⟨R, hR⟩ := hqb
  obtain ⟨M, hM⟩ := hψb
  have hUf : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have ht1 : ∀ n, t n ≤ 1 := fun n => by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (div_le_one (by positivity)).2 this
  have hR0 : ∀ x ∈ U, 0 ≤ R := fun x hx => (euclideanNorm_nonneg _).trans (hR x hx)
  have hM0 : ∀ x ∈ U, 0 ≤ M := fun x hx => (abs_nonneg _).trans (hM x hx)
  have hEnergy : ∀ n, Measurable[lagrangianLocalSigma U]
      (fun L : Lagrangian d Λ K => ∫ x in U, L.toFun (perturb q ψ i (t n) x) x) := fun n =>
    measurable_setIntegral_toFun_comp hUo hUb (measurable_perturb hq hψ i (t n))
      ⟨R + M, fun x hx => euclideanNorm_perturb_le hR hM i (ht0 n) (ht1 n) hx⟩
  have hEnergy0 : Measurable[lagrangianLocalSigma U]
      (fun L : Lagrangian d Λ K => ∫ x in U, L.toFun (q x) x) :=
    measurable_setIntegral_toFun_comp hUo hUb hq ⟨R, hR⟩
  let : MeasurableSpace (Lagrangian d Λ K) := lagrangianLocalSigma U
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (L : Lagrangian d Λ K) =>
      ((∫ x in U, L.toFun (perturb q ψ i (t n) x) x) - ∫ x in U, L.toFun (q x) x) / t n)
    (fun n => by exact ((hEnergy n).sub hEnergy0).div_const (t n))
    (tendsto_pi_nhds.2 fun L => ?_)
  have hI : ∀ n, IntegrableOn (fun x => L.toFun (perturb q ψ i (t n) x) x) U := fun n =>
    integrableOn_toFun_comp L hUo hUf (measurable_perturb hq hψ i (t n))
      (fun x hx => euclideanNorm_perturb_le hR hM i (ht0 n) (ht1 n) hx)
  have hI0 : IntegrableOn (fun x => L.toFun (q x) x) U :=
    integrableOn_toFun_comp L hUo hUf hq hR
  have hrw : ∀ n, ((∫ x in U, L.toFun (perturb q ψ i (t n) x) x) -
      ∫ x in U, L.toFun (q x) x) / t n =
      ∫ x in U, (L.toFun (perturb q ψ i (t n) x) x - L.toFun (q x) x) / t n := by
    intro n
    rw [integral_div, integral_sub (hI n) hI0]
  simp_rw [hrw]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => (|K| + |Λ| * R + (1 + |Λ|) / 2 * M) * M) (fun n => ?_) (integrable_const _)
    (fun n => ?_) (ae_of_all _ fun x => ?_)
  · exact (((hI n).sub hI0).div_const _).aestronglyMeasurable
  · filter_upwards [ae_restrict_of_ae L.ae_euclideanNorm_flux_le,
      ae_restrict_mem hUo.measurableSet] with x hx hxU
    have h1 := abs_quotient_sub_le L (q x) x i (ht0 n) (ψ x)
    have hf : |L.flux (q x) x i| ≤ |K| + |Λ| * R := by
      refine (abs_apply_le_euclideanNorm _ i).trans ((hx (q x)).trans ?_)
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self Λ) (euclideanNorm_nonneg (q x))
      have h3 := mul_le_mul_of_nonneg_left (hR x hxU) (abs_nonneg Λ)
      linarith [le_abs_self K]
    have hψx := hM x hxU
    have hψ0 := abs_nonneg (ψ x)
    have hM0' := hM0 x hxU
    have hpsq : ψ x ^ 2 = |ψ x| * |ψ x| := by rw [← sq_abs, sq]
    rw [Real.norm_eq_abs]
    have h3 : |(L.toFun (perturb q ψ i (t n) x) x - L.toFun (q x) x) / t n| ≤
        |L.flux (q x) x i * ψ x| + (1 + |Λ|) / 2 * (t n * ψ x ^ 2) := by
      have := abs_sub_abs_le_abs_sub
        ((L.toFun (perturb q ψ i (t n) x) x - L.toFun (q x) x) / t n) (L.flux (q x) x i * ψ x)
      have e : perturb q ψ i (t n) x = q x + (t n * ψ x) • unitVector i := rfl
      rw [e] at this ⊢
      linarith
    refine h3.trans ?_
    rw [abs_mul, hpsq]
    have h4 : |L.flux (q x) x i| * |ψ x| ≤ (|K| + |Λ| * R) * M :=
      mul_le_mul hf hψx hψ0 (by have := hR0 x hxU; positivity)
    have h5 : t n * (|ψ x| * |ψ x|) ≤ M * M := by
      calc t n * (|ψ x| * |ψ x|) ≤ 1 * (|ψ x| * |ψ x|) :=
            mul_le_mul_of_nonneg_right (ht1 n) (mul_self_nonneg _)
        _ ≤ M * M := by nlinarith
    have h6 : (1 + |Λ|) / 2 * (t n * (|ψ x| * |ψ x|)) ≤ (1 + |Λ|) / 2 * (M * M) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    nlinarith
  · have hlim : Tendsto (fun n : ℕ => (1 + |Λ|) / 2 * (t n * ψ x ^ 2)) atTop (𝓝 0) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (ψ x ^ 2)).const_mul
        ((1 + |Λ|) / 2)
      simpa [t] using this
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hlim)
    rw [Real.norm_eq_abs]
    exact abs_quotient_sub_le L (q x) x i (ht0 n) (ψ x)

/-- The flux pairing of `measurable_setIntegral_flux_mul` is measurable for the σ-algebra `F`. -/
theorem measurable_setIntegral_flux_mul' {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {q : Vec d → Vec d} (hq : Measurable q)
    (hqb : ∃ R : ℝ, ∀ x ∈ U, euclideanNorm (q x) ≤ R) {ψ : Vec d → ℝ} (hψ : Measurable ψ)
    (hψb : ∃ M : ℝ, ∀ x ∈ U, |ψ x| ≤ M) (i : Fin d) :
    Measurable (fun L : Lagrangian d Λ K => ∫ x in U, L.flux (q x) x i * ψ x) :=
  (measurable_setIntegral_flux_mul hUo hUb hq hqb hψ hψb i).mono
    (lagrangianLocalSigma_le U) le_rfl

/-- **Extension of measurable pairings from bounded to `L²` test functions**: let `F_ω ∈ L²(U)`
for every `ω`. If `ω ↦ ∫_U F_ω ψ` is measurable for every measurable `ψ` bounded on `U`, then it
is measurable for every `ψ ∈ L²(U)`. -/
theorem measurable_setIntegral_mul_of_memLp {Ω : Type*} [MeasurableSpace Ω] {U : Set (Vec d)}
    {F : Ω → Vec d → ℝ} (hF : ∀ ω, MemLp (F ω) 2 (volume.restrict U))
    (hbdd : ∀ ψ : Vec d → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x ∈ U, |ψ x| ≤ M) →
      Measurable (fun ω => ∫ x in U, F ω x * ψ x))
    {ψ : Vec d → ℝ} (hψ : MemLp ψ 2 (volume.restrict U)) :
    Measurable (fun ω => ∫ x in U, F ω x * ψ x) := by
  obtain ⟨ψ', hψ'm, hψ'ae⟩ := hψ.aestronglyMeasurable
  have hψ'm' : Measurable ψ' := hψ'm.measurable
  have hψ'L : MemLp ψ' 2 (volume.restrict U) := hψ.ae_eq hψ'ae
  have hrw : ∀ ω, ∫ x in U, F ω x * ψ x = ∫ x in U, F ω x * ψ' x := fun ω =>
    integral_congr_ae (by filter_upwards [hψ'ae] with x hx using by rw [hx])
  simp_rw [hrw]
  let T : ℕ → Vec d → ℝ := fun N x => max (min (ψ' x) (N : ℝ)) (-(N : ℝ))
  have hTm : ∀ N, Measurable (T N) := fun N =>
    ((hψ'm'.min measurable_const).max measurable_const)
  have hTb : ∀ N : ℕ, ∃ M : ℝ, ∀ x ∈ U, |T N x| ≤ M := fun N =>
    ⟨N, fun x _ => by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rw [abs_le]
      exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩⟩
  have hTle : ∀ N x, |T N x| ≤ |ψ' x| := fun N x => by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [abs_le]
    refine ⟨le_max_of_le_left (le_min (neg_abs_le _) (by linarith [abs_nonneg (ψ' x)])),
      max_le ((min_le_left _ _).trans (le_abs_self _)) (by linarith [abs_nonneg (ψ' x)])⟩
  refine measurable_of_tendsto_metrizable
    (f := fun (N : ℕ) ω => ∫ x in U, F ω x * T N x) (fun N => hbdd (T N) (hTm N) (hTb N))
    (tendsto_pi_nhds.2 fun ω => ?_)
  refine tendsto_integral_of_dominated_convergence (fun x => |F ω x * ψ' x|) (fun N => ?_)
    ((((hF ω).integrable_mul hψ'L)).abs) (fun N => ?_) (ae_of_all _ fun x => ?_)
  · exact (hF ω).aestronglyMeasurable.mul (hTm N).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hTle N x) (abs_nonneg _)
  · refine ((tendsto_const_nhds (x := F ω x)).mul ?_)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨⌈|ψ' x|⌉₊, fun N hN => ?_⟩)
    have h1 : |ψ' x| ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.2 hN)
    have h2 := abs_le.1 h1
    simp only [T]
    rw [min_eq_left h2.2, max_eq_left h2.1]

/-- **Measurability of the pairings of the shifted flux with `L²` test functions**: for an open
bounded `U`, a measurable field `q` bounded on `U`, a vector `c`, a coordinate `i` and
`ψ ∈ L²(U)`, the map `L ↦ ∫_U (D_pL(q(x), x) - c)_i ψ(x) dx` is `F_U`-measurable. -/
theorem measurable_setIntegral_flux_sub_const_mul {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {q : Vec d → Vec d} (hq : Measurable q)
    (hqb : ∃ R : ℝ, ∀ x ∈ U, euclideanNorm (q x) ≤ R) (c : Vec d) (i : Fin d) {ψ : Vec d → ℝ}
    (hψ : MemLp ψ 2 (volume.restrict U)) :
    Measurable[lagrangianLocalSigma U]
      (fun L : Lagrangian d Λ K => ∫ x in U, (L.flux (q x) x - c) i * ψ x) := by
  obtain ⟨R, hR⟩ := hqb
  have hUf : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  let : MeasurableSpace (Lagrangian d Λ K) := lagrangianLocalSigma U
  have hqL : MemLp q 2 (volume.restrict U) := by
    refine MemLp.of_bound hq.aestronglyMeasurable R ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact (norm_le_euclideanNorm _).trans (hR x hx)
  have hcomp : ∀ L : Lagrangian d Λ K,
      MemLp (fun x => (L.flux (q x) x - c) i) 2 (volume.restrict U) := fun L => by
    have h1 : MemLp (fun x => L.flux (q x) x i) 2 (volume.restrict U) := by
      refine (L.memLp_flux_comp hUf hqL).norm.mono'
        ((measurable_pi_apply i).comp (L.measurable_flux.comp
          (hq.prodMk measurable_id))).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      exact norm_le_pi_norm (L.flux (q x) x) i
    exact h1.sub (memLp_const (c i))
  refine measurable_setIntegral_mul_of_memLp
    (F := fun (L : Lagrangian d Λ K) x => (L.flux (q x) x - c) i) hcomp ?_ hψ
  intro ψ' hψ'm ⟨M, hM⟩
  have hψ'L : MemLp ψ' 2 (volume.restrict U) := by
    refine MemLp.of_bound hψ'm.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact hM x hx
  have hrw : ∀ L : Lagrangian d Λ K, ∫ x in U, (L.flux (q x) x - c) i * ψ' x =
      (∫ x in U, L.flux (q x) x i * ψ' x) - c i * ∫ x in U, ψ' x := by
    intro L
    have h1 : Integrable (fun x => L.flux (q x) x i * ψ' x) (volume.restrict U) := by
      have h := (hcomp L).integrable_mul hψ'L
      have h2 := (memLp_const (c i) : MemLp (fun _ : Vec d => c i) 2 (volume.restrict U))
        |>.integrable_mul hψ'L
      have := h.add h2
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      ring
    have h2 : Integrable (fun x => c i * ψ' x) (volume.restrict U) :=
      (hψ'L.integrable one_le_two).const_mul _
    rw [← integral_const_mul, ← integral_sub h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  simp_rw [hrw]
  exact (measurable_setIntegral_flux_mul hUo hUb hq ⟨R, hR⟩ hψ'm ⟨M, hM⟩ i).sub measurable_const

/-- The shifted flux pairing of `measurable_setIntegral_flux_sub_const_mul` is measurable for the
σ-algebra `F`. -/
theorem measurable_setIntegral_flux_sub_const_mul' {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {q : Vec d → Vec d} (hq : Measurable q)
    (hqb : ∃ R : ℝ, ∀ x ∈ U, euclideanNorm (q x) ≤ R) (c : Vec d) (i : Fin d) {ψ : Vec d → ℝ}
    (hψ : MemLp ψ 2 (volume.restrict U)) :
    Measurable (fun L : Lagrangian d Λ K => ∫ x in U, (L.flux (q x) x - c) i * ψ x) :=
  (measurable_setIntegral_flux_sub_const_mul hUo hUb hq hqb c i hψ).mono
    (lagrangianLocalSigma_le U) le_rfl

end QSH
