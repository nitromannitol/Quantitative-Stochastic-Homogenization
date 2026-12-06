import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements

/-!
# Section 6.2: cubes of the lattice `εℤ^d`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2 (proofs of Lemmas 6.8 and 6.9).

The proofs of Lemmas 6.8 and 6.9 cut a bounded set `U` into the cubes `z + ε □₀`, `z ∈ εℤ^d ∩
(U + ε □₀)`, and estimate the pieces on the enlarged cubes `z + κ ε □₀`. The combinatorics are
collected here, for every side length `κ ε` and with no hypothesis relating `κ` to the cubes of the
cut. In the notation of `Statements.lean`, `z + κ ε □₀ = cube z (κ * ε)` and
`U + r □₀ = cubeThickening U r`.

* elementary facts on cubes: monotonicity, measurability, openness, convexity, volume;
* the thickening `cubeThickening U r`: monotonicity, `cube z s ⊆ cubeThickening U (r + s)` for
  `z ∈ cubeThickening U r` (so `z + 2ε □₀ ⊆ U + 3ε □₀` for `z ∈ U + ε □₀`);
* the cover: the cubes `z + ε □₀`, `z ∈ εℤ^d ∩ (U + ε □₀)`, cover `U` up to a null set
  (`volume_restrict_le_sum_cubes`, `lintegral_le_tsum_lintegral_cubes`);
* the overlap: a point lies in at most `⌈κ⌉₊ ^ d` of the cubes `z + κ ε □₀`, `z ∈ εℤ^d`
  (`tsum_indicator_cube_le`), hence for sets `W z ⊆ (z + κ ε □₀) ∩ V` the measures
  `volume.restrict (W z)` add up to at most `⌈κ⌉₊ ^ d` times `volume.restrict V`
  (`measureSum_restrict_le_of_subset_cube`), with the consequences for integrals,
  double integrals, `L^p` norms and the seminorms `sobolevSeminorm` of `Statements.lean`
  (`tsum_sobolevSeminorm_rpow_le`);
* monotonicity of the seminorms in the set.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts on cubes -/

theorem cube_subset_cube_of_le (z : Vec d) {R R' : ℝ} (h : R ≤ R') : cube z R ⊆ cube z R' :=
  fun _ hx i => (hx i).trans_le (by linarith)

theorem mem_cube_comm {x y : Vec d} {R : ℝ} : x ∈ cube y R ↔ y ∈ cube x R :=
  forall_congr' fun i => by rw [abs_sub_comm]

theorem cube_eq_pi_Ioo (z : Vec d) (R : ℝ) :
    cube z R = Set.pi Set.univ fun i => Set.Ioo (z i - R / 2) (z i + R / 2) := by
  ext x
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
  change (∀ i, |x i - z i| < R / 2) ↔ _
  refine forall_congr' fun i => ?_
  rw [abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem measurableSet_cube_eq (z : Vec d) (R : ℝ) : MeasurableSet (cube z R) := by
  rw [cube_eq_pi_Ioo]
  exact MeasurableSet.univ_pi fun i => measurableSet_Ioo

theorem isOpen_cube_eq (z : Vec d) (R : ℝ) : IsOpen (cube z R) := by
  rw [cube_eq_pi_Ioo]
  exact isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo

theorem convex_cube_eq (z : Vec d) (R : ℝ) : Convex ℝ (cube z R) := by
  rw [cube_eq_pi_Ioo]
  exact convex_pi fun i _ => convex_Ioo _ _

theorem volume_cube_eq_ofReal_pow (z : Vec d) (R : ℝ) :
    volume (cube z R) = ENNReal.ofReal R ^ d := by
  rw [cube_eq_pi_Ioo, volume_pi_pi]
  have h : ∀ i : Fin d, volume (Set.Ioo (z i - R / 2) (z i + R / 2)) = ENNReal.ofReal R := fun i => by
    rw [Real.volume_Ioo]
    congr 1
    ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem volume_cube_lt_top (z : Vec d) (R : ℝ) : volume (cube z R) < ⊤ := by
  rw [volume_cube_eq_ofReal_pow]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

theorem volume_cube_ne_zero (z : Vec d) {R : ℝ} (hR : 0 < R) : volume (cube z R) ≠ 0 := by
  rw [volume_cube_eq_ofReal_pow]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.2 hR).ne'

theorem toReal_volume_cube (z : Vec d) {R : ℝ} (hR : 0 ≤ R) : (volume (cube z R)).toReal = R ^ d := by
  rw [volume_cube_eq_ofReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]

/-- The sup-norm distance between two points of a cube of side `R` is less than `R`. -/
theorem abs_sub_lt_of_mem_cube {x y z : Vec d} {R : ℝ} (hx : x ∈ cube z R) (hy : y ∈ cube z R)
    (i : Fin d) : |x i - y i| < R := by
  have h1 := hx i
  have h2 := hy i
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Thickenings -/

theorem cubeThickening_mono_radius {U : Set (Vec d)} {r r' : ℝ} (h : r ≤ r') :
    cubeThickening U r ⊆ cubeThickening U r' := by
  rintro x ⟨y, hy, hx⟩
  exact ⟨y, hy, cube_subset_cube_of_le y h hx⟩

theorem cubeThickening_mono_set {U V : Set (Vec d)} {r : ℝ} (h : U ⊆ V) :
    cubeThickening U r ⊆ cubeThickening V r := by
  rintro x ⟨y, hy, hx⟩
  exact ⟨y, h hy, hx⟩

theorem cube_subset_cubeThickening_of_mem {U : Set (Vec d)} {y : Vec d} (hy : y ∈ U) (r : ℝ) :
    cube y r ⊆ cubeThickening U r :=
  fun _ hx => ⟨y, hy, hx⟩

/-- `z + s □₀ ⊆ U + (r + s) □₀` for `z ∈ U + r □₀`; for `z ∈ εℤ^d ∩ (U + ε □₀)` and `s = 2 ε`
this is `z + 2ε □₀ ⊆ U + 3ε □₀`. -/
theorem cube_subset_cubeThickening_add {U : Set (Vec d)} {z : Vec d} {r : ℝ}
    (hz : z ∈ cubeThickening U r) (s : ℝ) : cube z s ⊆ cubeThickening U (r + s) := by
  obtain ⟨y, hy, hzy⟩ := hz
  intro x hx
  refine ⟨y, hy, fun i => ?_⟩
  have h1 := hx i
  have h2 := hzy i
  calc |x i - y i| = |(x i - z i) + (z i - y i)| := by ring_nf
    _ ≤ |x i - z i| + |z i - y i| := abs_add_le _ _
    _ < (r + s) / 2 := by linarith

theorem isOpen_cubeThickening (U : Set (Vec d)) (r : ℝ) : IsOpen (cubeThickening U r) := by
  have h : cubeThickening U r = ⋃ y ∈ U, cube y r := by
    ext x
    simp [cubeThickening]
  rw [h]
  exact isOpen_biUnion fun y _ => isOpen_cube_eq y r

theorem measurableSet_cubeThickening (U : Set (Vec d)) (r : ℝ) :
    MeasurableSet (cubeThickening U r) :=
  (isOpen_cubeThickening U r).measurableSet

/-! ## The cubes of the lattice cover -/

/-- The union of the boundaries of the cubes `z + ε □₀`, `z ∈ εℤ^d`: the points with a coordinate
in `ε (ℤ + 1/2)`. -/
def latticeCubeBoundary (d : ℕ) (ε : ℝ) : Set (Vec d) :=
  ⋃ (i : Fin d) (m : ℤ), {x | x i = ε * ((m : ℝ) + 1 / 2)}

theorem volume_latticeCubeBoundary (d : ℕ) (ε : ℝ) : volume (latticeCubeBoundary d ε) = 0 :=
  measure_iUnion_null fun i => measure_iUnion_null fun _ =>
    Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i _

/-- Every point off the boundaries lies in one of the open cubes `z + ε □₀`, `z ∈ εℤ^d`. -/
theorem exists_lattice_cube_of_notMem {ε : ℝ} (hε : 0 < ε) {x : Vec d}
    (hx : x ∉ latticeCubeBoundary d ε) :
    ∃ n : LatticeIndex d, x ∈ cube (ε • latticeShift n) ε := by
  refine ⟨fun i => ⌊x i / ε + 1 / 2⌋, fun i => ?_⟩
  have h1 : ((⌊x i / ε + 1 / 2⌋ : ℤ) : ℝ) ≤ x i / ε + 1 / 2 := Int.floor_le _
  have h2 : x i / ε + 1 / 2 < ((⌊x i / ε + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hne : x i ≠ ε * ((((⌊x i / ε + 1 / 2⌋ - 1 : ℤ)) : ℝ) + 1 / 2) := by
    intro h
    apply hx
    simp only [latticeCubeBoundary, Set.mem_iUnion]
    exact ⟨i, _, h⟩
  have hxe : x i = ε * (x i / ε) := (mul_div_cancel₀ _ hε.ne').symm
  have h3 : ((⌊x i / ε + 1 / 2⌋ : ℤ) : ℝ) - 1 / 2 < x i / ε := by
    refine lt_of_le_of_ne (by linarith) fun h => hne ?_
    calc x i = ε * (x i / ε) := hxe
      _ = ε * (((⌊x i / ε + 1 / 2⌋ : ℤ) : ℝ) - 1 / 2) := by rw [h]
      _ = ε * ((((⌊x i / ε + 1 / 2⌋ - 1 : ℤ)) : ℝ) + 1 / 2) := by push_cast; ring
  have h4 : x i / ε < ((⌊x i / ε + 1 / 2⌋ : ℤ) : ℝ) + 1 / 2 := by linarith
  show |x i - (ε • latticeShift (fun i => ⌊x i / ε + 1 / 2⌋)) i| < ε / 2
  simp only [Pi.smul_apply, latticeShift, smul_eq_mul]
  rw [abs_lt]
  constructor
  · nlinarith
  · nlinarith

/-- The finite set of indices of the cubes `z + κ ε □₀`, `z ∈ εℤ^d`, through a given point has at
most `⌈κ⌉₊ ^ d` elements. -/
theorem exists_finset_lattice_cube_card_le {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Vec d) :
    ∃ s : Finset (LatticeIndex d), s.card ≤ ⌈κ⌉₊ ^ d ∧
      ∀ n : LatticeIndex d, x ∈ cube (ε • latticeShift n) (κ * ε) → n ∈ s := by
  have key : ∀ i : Fin d, ∃ t : Finset ℤ, t.card ≤ ⌈κ⌉₊ ∧
      ∀ m : ℤ, |x i - ε * m| < κ * ε / 2 → m ∈ t := by
    intro i
    set c : ℝ := x i / ε with hc
    refine ⟨Finset.Ioo ⌊c - κ / 2⌋ ⌈c + κ / 2⌉, ?_, fun m hm => ?_⟩
    · rw [Int.card_Ioo, Int.toNat_le]
      by_contra hcon
      rw [not_le] at hcon
      have h5 : (⌈κ⌉₊ : ℤ) + 1 ≤ ⌈c + κ / 2⌉ - ⌊c - κ / 2⌋ - 1 := hcon
      have h6 : (((⌈κ⌉₊ : ℤ) : ℝ)) + 1 ≤ ((⌈c + κ / 2⌉ : ℤ) : ℝ) - (⌊c - κ / 2⌋ : ℤ) - 1 := by
        exact_mod_cast h5
      have h7 := Int.ceil_lt_add_one (c + κ / 2)
      have h8 := Int.sub_one_lt_floor (c - κ / 2)
      have h9 := Nat.le_ceil κ
      push_cast at h6
      linarith
    · have hm' : |c - m| < κ / 2 := by
        have : |x i - ε * m| = ε * |c - m| := by
          rw [hc, ← abs_of_pos hε, ← abs_mul, abs_of_pos hε]
          congr 1
          field_simp
        rw [this] at hm
        nlinarith
      rw [abs_lt] at hm'
      rw [Finset.mem_Ioo]
      constructor
      · have := Int.floor_le (c - κ / 2)
        have h : ((⌊c - κ / 2⌋ : ℤ) : ℝ) < m := by linarith
        exact_mod_cast h
      · have := Int.le_ceil (c + κ / 2)
        have h : (m : ℝ) < ((⌈c + κ / 2⌉ : ℤ) : ℝ) := by linarith
        exact_mod_cast h
  choose t ht1 ht2 using key
  refine ⟨Fintype.piFinset t, ?_, fun n hn => ?_⟩
  · rw [Fintype.card_piFinset]
    calc ∏ i, (t i).card ≤ ∏ _i : Fin d, ⌈κ⌉₊ := Finset.prod_le_prod fun i _ => ht1 i
      _ = ⌈κ⌉₊ ^ d := by simp
  · rw [Fintype.mem_piFinset]
    intro i
    apply ht2 i
    have := hn i
    simpa [latticeShift] using this

/-- **Overlap bound**: a point lies in at most `⌈κ⌉₊ ^ d` of the cubes `z + κ ε □₀`, `z ∈ εℤ^d`
(for `κ = 2`, at most `2 ^ d`). -/
theorem tsum_indicator_cube_le {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (S : Set (LatticeIndex d))
    (x : Vec d) :
    ∑' n : S, (cube (ε • latticeShift n.1) (κ * ε)).indicator (fun _ => (1 : ℝ≥0∞)) x ≤
      ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) := by
  classical
  obtain ⟨s, hs1, hs2⟩ := exists_finset_lattice_cube_card_le hε κ x
  rw [tsum_subtype S fun n => (cube (ε • latticeShift n) (κ * ε)).indicator (fun _ => (1 : ℝ≥0∞)) x]
  rw [tsum_eq_sum (s := s)]
  · calc ∑ n ∈ s, S.indicator
          (fun n => (cube (ε • latticeShift n) (κ * ε)).indicator (fun _ => (1 : ℝ≥0∞)) x) n
        ≤ ∑ _n ∈ s, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact Set.indicator_apply_le' (fun _ => Set.indicator_apply_le' (fun _ => le_rfl)
            (fun _ => zero_le)) (fun _ => zero_le)
      _ = (s.card : ℝ≥0∞) := by simp
      _ ≤ ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) := by exact_mod_cast hs1
  · intro n hn
    by_cases hS : n ∈ S
    · rw [Set.indicator_of_mem hS]
      exact Set.indicator_of_notMem (fun hc => hn (hs2 n hc)) _
    · rw [Set.indicator_of_notMem hS]

/-- **Bounded overlap for measures.** If `W z ⊆ (z + κ ε □₀) ∩ V` for the lattice points `z` of
`S`, then the measures `volume.restrict (W z)` add up to at most `⌈κ⌉₊ ^ d` times
`volume.restrict V`. -/
theorem measureSum_restrict_le_of_subset_cube {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {S : Set (LatticeIndex d)} {V : Set (Vec d)} (W : S → Set (Vec d))
    (hW : ∀ n : S, W n ⊆ cube (ε • latticeShift n.1) (κ * ε) ∩ V) :
    Measure.sum (fun n : S => volume.restrict (W n)) ≤
      ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) • (volume.restrict V) := by
  rw [Measure.le_iff]
  intro t ht
  rw [Measure.sum_apply _ ht, Measure.smul_apply, Measure.restrict_apply ht, smul_eq_mul]
  calc ∑' n : S, volume.restrict (W n) t
      ≤ ∑' n : S, (volume.restrict (t ∩ V)) (cube (ε • latticeShift n.1) (κ * ε)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [Measure.restrict_apply ht, Measure.restrict_apply (measurableSet_cube_eq _ _),
          Set.inter_comm (cube _ _) (t ∩ V)]
        refine measure_mono ?_
        intro y hy
        exact ⟨⟨hy.1, (hW n hy.2).2⟩, (hW n hy.2).1⟩
    _ = ∑' n : S, ∫⁻ x in t ∩ V,
          (cube (ε • latticeShift n.1) (κ * ε)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
        refine tsum_congr fun n => ?_
        rw [lintegral_indicator_const (measurableSet_cube_eq _ _), one_mul]
    _ = ∫⁻ x in t ∩ V, ∑' n : S,
          (cube (ε • latticeShift n.1) (κ * ε)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
        rw [lintegral_tsum]
        intro n
        exact (measurable_const.indicator (measurableSet_cube_eq _ _)).aemeasurable
    _ ≤ ∫⁻ _x in t ∩ V, ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) :=
        lintegral_mono fun x => tsum_indicator_cube_le hε κ S x
    _ = ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) * volume (t ∩ V) := by
        rw [lintegral_const, Measure.restrict_apply_univ]

/-- Sum of integrals over sets with bounded overlap:
`∑_z ∫_{W z} h ≤ ⌈κ⌉₊ ^ d ∫_V h`, for `W z ⊆ (z + κ ε □₀) ∩ V`. -/
theorem tsum_lintegral_restrict_le {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {S : Set (LatticeIndex d)} {V : Set (Vec d)} (W : S → Set (Vec d))
    (hW : ∀ n : S, W n ⊆ cube (ε • latticeShift n.1) (κ * ε) ∩ V) (h : Vec d → ℝ≥0∞) :
    ∑' n : S, ∫⁻ x in W n, h x ≤ ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) * ∫⁻ x in V, h x := by
  have := lintegral_mono' (measureSum_restrict_le_of_subset_cube hε κ W hW) (le_refl h)
  rwa [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul] at this

/-- The same for iterated integrals over a product `W z × W z`, as in the fractional seminorm:
`∑_z ∫_{W z} ∫_{W z} H ≤ ⌈κ⌉₊ ^ d ∫_V ∫_V H`. -/
theorem tsum_lintegral_lintegral_restrict_le {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {S : Set (LatticeIndex d)} {V : Set (Vec d)} (W : S → Set (Vec d))
    (hW : ∀ n : S, W n ⊆ cube (ε • latticeShift n.1) (κ * ε) ∩ V) (H : Vec d → Vec d → ℝ≥0∞) :
    ∑' n : S, ∫⁻ x in W n, ∫⁻ y in W n, H x y ≤
      ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) * ∫⁻ x in V, ∫⁻ y in V, H x y := by
  refine (ENNReal.tsum_le_tsum fun n => lintegral_mono fun x =>
    lintegral_mono_set (fun y hy => (hW n hy).2)).trans ?_
  exact tsum_lintegral_restrict_le hε κ W hW (fun x => ∫⁻ y in V, H x y)

/-- **The cover.** The cubes `z + ε □₀`, `z ∈ εℤ^d ∩ (U + ε □₀)`, cover `U` up to a null set:
`volume.restrict U` is at most the sum of the `volume.restrict (U ∩ (z + ε □₀))`. -/
theorem volume_restrict_le_sum_cubes {ε : ℝ} (hε : 0 < ε) (U : Set (Vec d)) :
    volume.restrict U ≤
      Measure.sum (fun n : {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening U ε} =>
        volume.restrict (U ∩ cube (ε • latticeShift n.1) ε)) := by
  have hae : U ≤ᵐ[volume] ⋃ n : {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening U ε},
      (U ∩ cube (ε • latticeShift n.1) ε) := by
    have h0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ latticeCubeBoundary d ε :=
      measure_eq_zero_iff_ae_notMem.1 (volume_latticeCubeBoundary d ε)
    filter_upwards [h0] with x hx hxU
    obtain ⟨n, hn⟩ := exists_lattice_cube_of_notMem hε hx
    refine Set.mem_iUnion.2 ⟨⟨n, ⟨x, hxU, mem_cube_comm.1 hn⟩⟩, hxU, hn⟩
  exact (Measure.restrict_mono_ae hae).trans Measure.restrict_iUnion_le

/-- **The cover, for integrals**: `∫_U h ≤ ∑_{z ∈ εℤ^d ∩ (U + ε □₀)} ∫_{U ∩ (z + ε □₀)} h`. -/
theorem lintegral_le_tsum_lintegral_cubes {ε : ℝ} (hε : 0 < ε) (U : Set (Vec d))
    (h : Vec d → ℝ≥0∞) :
    ∫⁻ x in U, h x ≤
      ∑' n : {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening U ε},
        ∫⁻ x in U ∩ cube (ε • latticeShift n.1) ε, h x := by
  have := lintegral_mono' (volume_restrict_le_sum_cubes hε U) (le_refl h)
  rwa [lintegral_sum_measure] at this

/-! ## Integrals and seminorms over sets with bounded overlap -/

theorem eLpNorm_toReal_rpow_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 0 < p.toReal) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hptop : p ≠ ⊤ := fun h => by simp [h] at hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

/-- `∑_z ‖f‖_{L^p(W z)}^p ≤ ⌈κ⌉₊ ^ d ‖f‖_{L^p(V)}^p` for `0 < p < ∞`. -/
theorem tsum_eLpNorm_restrict_rpow_le {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {S : Set (LatticeIndex d)} {V : Set (Vec d)} (W : S → Set (Vec d))
    (hW : ∀ n : S, W n ⊆ cube (ε • latticeShift n.1) (κ * ε) ∩ V) {p : ℝ≥0∞}
    (hp : 0 < p.toReal) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict V)) :
    ∑' n : S, eLpNorm f p (volume.restrict (W n)) ^ p.toReal ≤
      ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) * eLpNorm f p (volume.restrict V) ^ p.toReal := by
  rw [eLpNorm_toReal_rpow_eq_lintegral hp hf]
  have h : ∀ n : S, eLpNorm f p (volume.restrict (W n)) ^ p.toReal =
      ∫⁻ x in W n, ‖f x‖ₑ ^ p.toReal := fun n =>
    eLpNorm_toReal_rpow_eq_lintegral hp
      (hf.mono_measure (Measure.restrict_mono (fun _ hx => (hW n hx).2) le_rfl))
  simp only [h]
  exact tsum_lintegral_restrict_le hε κ W hW _

theorem fractionalSeminormOn_of_eq_top {α : ℝ} {U : Set (Vec d)} {p : ℝ≥0∞} (hp : p = ⊤)
    (g : Vec d → ℝ) :
    fractionalSeminormOn α p U g =
      essSup (fun q : Vec d × Vec d =>
        ENNReal.ofReal (|g q.1 - g q.2| / euclideanNorm (q.1 - q.2) ^ α))
        ((volume.restrict U).prod (volume.restrict U)) := by
  simp [fractionalSeminormOn, hp]

theorem fractionalSeminormOn_of_ne_top {α : ℝ} {U : Set (Vec d)} {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (g : Vec d → ℝ) :
    fractionalSeminormOn α p U g =
      (ENNReal.ofReal (1 - α) * ∫⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (|g x - g y| ^ p.toReal /
          euclideanNorm (x - y) ^ ((d : ℝ) + α * p.toReal))) ^ (1 / p.toReal) := by
  simp [fractionalSeminormOn, hp]

theorem fractionalSeminormOn_rpow_eq {α : ℝ} {p : ℝ≥0∞} (hp : 0 < p.toReal) (U : Set (Vec d))
    (g : Vec d → ℝ) :
    fractionalSeminormOn α p U g ^ p.toReal =
      ENNReal.ofReal (1 - α) * ∫⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (|g x - g y| ^ p.toReal /
          euclideanNorm (x - y) ^ ((d : ℝ) + α * p.toReal)) := by
  have hptop : p ≠ ⊤ := fun h => by simp [h] at hp
  rw [fractionalSeminormOn_of_ne_top hptop, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one]

theorem sobolevSeminorm_of_eq_zero {α : ℝ} (h : α = 0) (p : ℝ≥0∞) (U : Set (Vec d))
    (g : Vec d → ℝ) (Dg : Vec d → Vec d) :
    sobolevSeminorm α p U g Dg = eLpNorm g p (volume.restrict U) := by
  simp [sobolevSeminorm, h]

theorem sobolevSeminorm_of_pos_of_lt_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (p : ℝ≥0∞)
    (U : Set (Vec d)) (g : Vec d → ℝ) (Dg : Vec d → Vec d) :
    sobolevSeminorm α p U g Dg = fractionalSeminormOn α p U g := by
  simp [sobolevSeminorm, h0.ne', h1]

theorem sobolevSeminorm_of_one_le {α : ℝ} (h : 1 ≤ α) (p : ℝ≥0∞) (U : Set (Vec d))
    (g : Vec d → ℝ) (Dg : Vec d → Vec d) :
    sobolevSeminorm α p U g Dg = eLpNorm (fun x => euclideanNorm (Dg x)) p (volume.restrict U) := by
  have h0 : α ≠ 0 := by
    rintro rfl
    norm_num at h
  simp [sobolevSeminorm, h0, not_lt.2 h]

/-- **Sum of the seminorms over sets with bounded overlap**: for `0 < p < ∞` and `0 ≤ α`,
`∑_z [g]_{W^{α,p}(W z)}^p ≤ ⌈κ⌉₊ ^ d [g]_{W^{α,p}(V)}^p`, where `W z ⊆ (z + κ ε □₀) ∩ V`
(`g` is measurable if `α = 0`, the weak gradient `Dg` is measurable if `α ≥ 1`). -/
theorem tsum_sobolevSeminorm_rpow_le {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {S : Set (LatticeIndex d)} {V : Set (Vec d)} (W : S → Set (Vec d))
    (hW : ∀ n : S, W n ⊆ cube (ε • latticeShift n.1) (κ * ε) ∩ V) {p : ℝ≥0∞}
    (hp : 0 < p.toReal) {α : ℝ} (hα : 0 ≤ α) (g : Vec d → ℝ) (Dg : Vec d → Vec d)
    (hg : α = 0 → AEStronglyMeasurable g (volume.restrict V))
    (hDg : 1 ≤ α → AEStronglyMeasurable (fun x => euclideanNorm (Dg x)) (volume.restrict V)) :
    ∑' n : S, sobolevSeminorm α p (W n) g Dg ^ p.toReal ≤
      ((⌈κ⌉₊ ^ d : ℕ) : ℝ≥0∞) * sobolevSeminorm α p V g Dg ^ p.toReal := by
  rcases hα.eq_or_lt with h0 | h0
  · simp only [sobolevSeminorm_of_eq_zero h0.symm]
    exact tsum_eLpNorm_restrict_rpow_le hε κ W hW hp (hg h0.symm)
  · rcases lt_or_ge α 1 with h1 | h1
    · simp only [sobolevSeminorm_of_pos_of_lt_one h0 h1, fractionalSeminormOn_rpow_eq hp]
      rw [ENNReal.tsum_mul_left, mul_left_comm]
      gcongr
      exact tsum_lintegral_lintegral_restrict_le hε κ W hW _
    · simp only [sobolevSeminorm_of_one_le h1]
      exact tsum_eLpNorm_restrict_rpow_le hε κ W hW hp (hDg h1)

/-! ## Monotonicity of the seminorms in the set -/

theorem fractionalSeminormOn_mono {α : ℝ} {p : ℝ≥0∞} {U V : Set (Vec d)} (h : U ⊆ V)
    (g : Vec d → ℝ) : fractionalSeminormOn α p U g ≤ fractionalSeminormOn α p V g := by
  by_cases hp : p = ⊤
  · rw [fractionalSeminormOn_of_eq_top hp, fractionalSeminormOn_of_eq_top hp]
    refine essSup_mono_measure' ?_
    exact Measure.prod_mono (Measure.restrict_mono h le_rfl) (Measure.restrict_mono h le_rfl)
  · rw [fractionalSeminormOn_of_ne_top hp, fractionalSeminormOn_of_ne_top hp]
    gcongr

theorem sobolevSeminorm_mono {α : ℝ} {p : ℝ≥0∞} {U V : Set (Vec d)} (h : U ⊆ V)
    (g : Vec d → ℝ) (Dg : Vec d → Vec d) :
    sobolevSeminorm α p U g Dg ≤ sobolevSeminorm α p V g Dg := by
  unfold sobolevSeminorm
  split_ifs
  · exact eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)
  · exact fractionalSeminormOn_mono h g
  · exact eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)

end QSH
