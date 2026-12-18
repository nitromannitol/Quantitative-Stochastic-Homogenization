import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532FractionalRellich

/-!
# Finite nets of Sobolev test functions

A finite discretization of each derivative in L² is a finite discretization
of the entire lower-order test norm, provided the highest derivative has a
uniform stronger fractional bound. Representatives can be taken from the
original test family because the codes are finite.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace QSH
variable {d : ℕ}

/-- Finite labels for elements of a totally bounded family. -/
theorem exists_finite_code_of_totallyBounded {ι E : Type*} [PseudoMetricSpace E]
    {f : ι → E} (h : TotallyBounded (range f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set E), S.Finite ∧ ∃ code : ι → S, ∀ i j, code i = code j → dist (f i) (f j) < ε := by
  obtain ⟨S, hS, hc⟩ := Metric.totallyBounded_iff.1 h (ε / 2) (half_pos hε)
  have hex (i : ι) : ∃ y : S, dist (f i) y < ε / 2 := by
    obtain ⟨y, hy, hi⟩ := mem_iUnion₂.1 (hc (mem_range_self i))
    exact ⟨⟨y, hy⟩, Metric.mem_ball.1 hi⟩
  choose c hc using hex
  refine ⟨S, hS, c, fun i j hij => ?_⟩
  have h1 := hc i
  have h2 := hc j
  rw [hij] at h1
  calc dist (f i) (f j) ≤ dist (f i) (c j : E) + dist (c j : E) (f j) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (by rw [dist_comm]; exact h2)
    _ = ε := by ring

/-- A finite family of derivative positions through order `m`. -/
abbrev SobolevDerivativeIndex (d m : ℕ) := Σ j : Fin (m+1), Fin j → Fin d

/-- Small errors in each derivative, with a uniform upper bound on the
stronger highest-order seminorm, control the full lower-order test norm. -/
theorem exists_sobolevTestNormOn_sub_le_of_small_derivatives {m : ℕ} {a b R ε : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hR : 0 < R) (hε : 0 < ε) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f g : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      (∀ w : Fin m → Fin d, fractionalSeminormOn b 2 (ball 0 R) (listDerivative (List.ofFn w) f) ≤ M) →
      (∀ w : Fin m → Fin d, fractionalSeminormOn b 2 (ball 0 R) (listDerivative (List.ofFn w) g) ≤ M) →
      (∀ j ≤ m, ∀ w : Fin j → Fin d,
        eLpNorm (fun x => listDerivative (List.ofFn w) f x - listDerivative (List.ofFn w) g x)
          2 (volume.restrict (ball 0 R)) ≤ ENNReal.ofReal δ) →
      sobolevTestNormOn ((m : ℝ)+a) 2 (ball 0 R) (fun x => f x - g x) ≤ ENNReal.ofReal ε := by
  classical
  let N : ℕ := (∑ j ∈ Finset.range (m+1), Fintype.card (Fin j → Fin d)) + Fintype.card (Fin m → Fin d)
  let e := ε / ((N : ℝ) + 1)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, hsmall⟩ := exists_fractionalSeminormOn_two_le_of_small_eLpNorm
    (d := d) ha hab hb hR he (M := 2 * (M ^ (2 : ℝ) + M ^ (2 : ℝ))) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM,
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM⟩))
  refine ⟨min δ e, lt_min hδ he, fun f g hf hg hfB hgB hdif => ?_⟩
  have hfloor : ⌊(m : ℝ) + a⌋₊ = m := (Nat.floor_eq_iff (by positivity)).2
    ⟨by linarith, by linarith⟩
  have hne : (m : ℝ) + a ≠ m := by linarith
  have hDer (l : List (Fin d)) : listDerivative l (fun x => f x - g x) =
      fun x => listDerivative l f x - listDerivative l g x := foldr_coordinateDerivative_sub hf hg l
  have hl (j : ℕ) (hj : j ≤ m) (w : Fin j → Fin d) :
      eLpNorm (listDerivative (List.ofFn w) (fun x => f x - g x)) 2
        (volume.restrict (ball 0 R)) ≤ ENNReal.ofReal e := by
    rw [hDer]
    exact (hdif j hj w).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have ht (w : Fin m → Fin d) : fractionalSeminormOn a 2 (ball 0 R)
      (listDerivative (List.ofFn w) (fun x => f x - g x)) ≤ ENNReal.ofReal e := by
    rw [hDer]
    let f' := listDerivative (List.ofFn w) f
    let g' := listDerivative (List.ofFn w) g
    have hf' : Measurable f' := (foldr_coordinateDerivative_contDiff hf _).continuous.measurable
    have hg' : Measurable g' := (foldr_coordinateDerivative_contDiff hg _).continuous.measurable
    apply hsmall _ (hf'.sub hg')
    · refine (fractionalSeminormOn_two_sub_sq_le _ hf' hg').trans ?_
      have h1 := ENNReal.rpow_le_rpow (hfB w) (by norm_num : (0 : ℝ) ≤ 2)
      have h2 := ENNReal.rpow_le_rpow (hgB w) (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul' le_rfl (add_le_add h1 h2)
    · exact (hdif m le_rfl w).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  rw [sobolevTestNormOn, hfloor, ite_eq_right hne, add_sub_cancel_left, fractionalSobolevNormOn, wkpNorm]
  calc _ ≤ (∑ j ∈ Finset.range (m+1), ∑ _w : Fin j → Fin d, ENNReal.ofReal e) +
        ∑ _w : Fin m → Fin d, ENNReal.ofReal e :=
      add_le_add (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ =>
        hl j (by simpa using Finset.mem_range.1 hj) w) (Finset.sum_le_sum fun w _ => ht w)
    _ = (N : ℝ≥0∞) * ENNReal.ofReal e := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, Nat.cast_add,
        Nat.cast_sum, add_mul, Finset.sum_mul]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [e]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith

/-- A finite net from the test family itself, provided the derivative images
are totally bounded in L² and the highest derivatives are bounded at order `b`. -/
theorem exists_finite_sobolevTestNet {ι : Type*} [Nonempty ι] {m : ℕ} {a b R ε : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hR : 0 < R) (hε : 0 < ε) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (f : ι → Vec d → ℝ) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hB : ∀ i (w : Fin m → Fin d), fractionalSeminormOn b 2 (ball 0 R)
      (listDerivative (List.ofFn w) (f i)) ≤ M)
    (hLp : ∀ (i : ι) (k : SobolevDerivativeIndex d m),
      MemLp (listDerivative (List.ofFn k.2) (f i)) 2 (volume.restrict (ball 0 R)))
    (hTB : ∀ k, TotallyBounded (range fun i => (hLp i k).toLp (listDerivative (List.ofFn k.2) (f i)))) :
    ∃ F : Finset ι, ∀ i, ∃ j ∈ F,
      sobolevTestNormOn ((m : ℝ)+a) 2 (ball 0 R) (fun x => f i x - f j x) ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨δ, hδ, hnorm⟩ := exists_sobolevTestNormOn_sub_le_of_small_derivatives (d := d) (m := m)
    ha hab hb hR hε hM
  choose S hS c hc using fun k => exists_finite_code_of_totallyBounded (hTB k) hδ
  let (k : SobolevDerivativeIndex d m) : Fintype (S k) := (hS k).fintype
  let code : ι → ∀ k, S k := fun i k => c k i
  let rep := Function.invFun code
  refine ⟨Finset.univ.image rep, fun i => ?_⟩
  let j := rep (code i)
  have hij : code j = code i := Function.invFun_eq (mem_range_self i)
  refine ⟨j, Finset.mem_image.2 ⟨code i, Finset.mem_univ _, rfl⟩,
    hnorm (f i) (f j) (hf i) (hf j) (hB i) (hB j) ?_⟩
  intro n hn w
  let k : SobolevDerivativeIndex d m := ⟨⟨n, Nat.lt_succ_of_le hn⟩, w⟩
  have h := hc k i j ((congrFun hij k).symm)
  rw [Lp.dist_def] at h
  have hAE : (fun x => listDerivative (List.ofFn w) (f i) x - listDerivative (List.ofFn w) (f j) x) =ᵐ[
      volume.restrict (ball 0 R)] ⇑((hLp i k).toLp _) - ⇑((hLp j k).toLp _) := by
    filter_upwards [(hLp i k).coeFn_toLp, (hLp j k).coeFn_toLp] with x h1 h2
    rw [Pi.sub_apply, h1, h2]
  rw [← eLpNorm_congr_ae hAE] at h
  have hfinite := ((hLp i k).sub (hLp j k)).eLpNorm_ne_top
  exact ((ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).1
    (by rw [ENNReal.toReal_ofReal hδ.le]; exact h.le))

end QSH
