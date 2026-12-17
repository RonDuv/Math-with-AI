import KLP.Arithmetic.Residue
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-! Cocompactness of the norm-one group, from a single use of Minkowski's theorem. -/
noncomputable section
namespace KLP.Arithmetic
open Matrix Module MeasureTheory Set
open scoped Matrix.Norms.Elementwise QuotientGroup ENNReal

private theorem large_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {t : ℝ≥0∞} (ht : t < ∞) :
    ∃ n : ℕ, t < μ (Metric.closedBall 0 (n : ℝ)) := by
  have hm : Monotone (fun n : ℕ => Metric.closedBall (0 : E) (n : ℝ)) :=
    fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  have hv := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [Metric.iUnion_closedBall_nat, measure_univ_of_isAddLeftInvariant] at hv
  exact (hv.eventually (lt_mem_nhds ht)).exists

private theorem short_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (b : Basis J ℝ E) :
    ∃ K : Set E, IsCompact K ∧ ∀ L : E →ₗ[ℝ] E, L.det = 1 →
      ∃ A ∈ Submodule.span ℤ (Set.range b), A ≠ 0 ∧ L A ∈ K := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have : μ.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure E).IsAddHaarMeasure
  have hf : μ (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ E < ∞ :=
    ENNReal.mul_lt_top (ZSpan.fundamentalDomain_isBounded b).measure_lt_top (by finiteness)
  obtain ⟨n, hn⟩ := large_ball μ hf
  let K := Metric.closedBall (0 : E) n
  refine ⟨K, isCompact_closedBall _ _, ?_⟩
  intro L hd
  have hvol : μ (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ E < μ (L ⁻¹' K) := by
    rw [Measure.addHaar_preimage_linearMap μ (by rw [hd]; exact one_ne_zero : L.det ≠ 0), hd,
      inv_one, abs_one, ENNReal.ofReal_one, one_mul]
    exact hn
  have hg := ZSpan.isAddFundamentalDomain' b μ
  have hsym : ∀ x ∈ L ⁻¹' K, -x ∈ L ⁻¹' K := by
    intro x hx
    simpa [K] using hx
  have hconv : Convex ℝ (L ⁻¹' K) := (convex_closedBall (0 : E) (n : ℝ)).linear_preimage L
  have : Countable ↥(Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable ↥(Submodule.span ℤ (Set.range b)))
  obtain ⟨A, ha, hk⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hg hsym hconv hvol
  exact ⟨A.val, A.property, fun h => ha (Subtype.ext h), hk⟩

/-- An arbitrary basis lattice in the matrix algebra has a nonzero vector of uniformly
bounded norm after left translation by any determinant-one matrix. -/
theorem short_vector (b : Basis J ℝ M) :
    ∃ K : Set M, IsCompact K ∧ ∀ g : G 7, ∃ A ∈ integral b, A ≠ 0 ∧ (g : M) * A ∈ K := by
  obtain ⟨K, hk, h⟩ := short_aux b
  refine ⟨K, hk, fun g => h (LinearMap.mulLeft ℝ g.val) ?_⟩
  rw [det_lmul, SpecialLinearGroup.det_coe, one_pow]

theorem finite_stamps (K : Set M) (hk : IsCompact K) :
    ∃ T : Set Stamp, T.Finite ∧ ∀ C : ZM, C.det ≠ 0 →
      (C.det : ℝ) ∈ (fun A : M => A.det ^ 7) '' K → stamp C ∈ T := by
  have hu : IsCompact ((fun A : M => |A.det ^ 7|) '' K) :=
    hk.image (continuous_id.matrix_det.pow 7).abs
  obtain ⟨r, hr⟩ := hu.bddAbove
  obtain ⟨n, hn⟩ := exists_int_gt r
  let S := Set.Icc (-n) n
  have hs : S.Finite := Set.finite_Icc _ _
  let V := {f : J → ℤ | ∀ j, f j ∈ S}
  have hv : V.Finite := Set.Finite.pi' fun _ => hs
  let W := {f : J → J → ℤ | ∀ i, f i ∈ V}
  have hw : W.Finite := Set.Finite.pi' fun _ => hv
  refine ⟨S ×ˢ W, hs.prod hw, ?_⟩
  rintro C hc ⟨X, hx, he⟩
  have hl : |C.det| ≤ n := by
    have hb : |(C.det : ℝ)| ≤ r := hr ⟨X, hx, congrArg abs he⟩
    exact_mod_cast hb.trans hn.le
  obtain ⟨h1,h2⟩ := abs_le.mp hl
  refine ⟨⟨h1,h2⟩, fun i j => ?_⟩
  have h0 := Int.emod_nonneg (C i j) hc
  have h3 := Int.emod_lt (C i j) hc
  rw [Int.natCast_natAbs] at h3
  change -n ≤ C i j % C.det ∧ C i j % C.det ≤ n
  exact ⟨(neg_nonpos.mpr ((abs_nonneg _).trans hl)).trans h0, h3.le.trans hl⟩

namespace FullOrder
variable (O : FullOrder)

/-- A fixed stamp gives a single compact set of possible representatives. -/
private theorem compact_stamp (K : Set M) (hk : IsCompact K) (u : Stamp) :
    ∃ Q : Set M, IsCompact Q ∧ ∀ (g : G 7) (A : M) (C : ZM),
    (Int.castRingHom ℝ).mapMatrix C = Algebra.leftMulMatrix O.basis A →
    A.det ≠ 0 → stamp C = u → (g : M) * A ∈ K →
    ∃ γ ∈ O.group, ((g * γ : G 7) : M) ∈ Q := by
  by_cases h : ∃ (B : M) (D : ZM),
      (Int.castRingHom ℝ).mapMatrix D = Algebra.leftMulMatrix O.basis B ∧
        B.det ≠ 0 ∧ stamp D = u
  · obtain ⟨B, D, hd, hb, hu⟩ := h
    have hmul : Continuous (fun X : M => X * B⁻¹) :=
      (continuous_id : Continuous (id : M → M)).matrix_mul (continuous_const (y := B⁻¹))
    refine ⟨(fun X => X * B⁻¹) '' K, hk.image hmul, ?_⟩
    intro g A C hc ha hs hga
    obtain ⟨γ, hm, he⟩ := O.group_of_stamp hc hd ha hb (hs.trans hu.symm)
    exact ⟨γ, hm, (g : M) * A, hga, by dsimp only; rw [SpecialLinearGroup.coe_mul, he, mul_assoc]⟩
  · refine ⟨∅, isCompact_empty, ?_⟩
    intro g A C hc ha hs
    exact (h ⟨A,C,hc,ha,hs⟩).elim

theorem compact_cover :
    ∃ L : Set (G 7), IsCompact L ∧ ∀ g : G 7, ∃ γ ∈ O.group, g * γ ∈ L := by
  obtain ⟨K, hk, hs⟩ := short_vector O.basis
  obtain ⟨T, ht, hT⟩ := finite_stamps K hk
  choose Q hQ hQ' using O.compact_stamp K hk
  have hU : IsCompact (⋃ u ∈ T, Q u) := ht.isCompact_biUnion fun u _ => hQ u
  refine ⟨Subtype.val ⁻¹' (⋃ u ∈ T, Q u),
    SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hU, ?_⟩
  intro g
  obtain ⟨A, ha, hn, hga⟩ := hs g
  obtain ⟨C, hc⟩ := O.integral_reg ha
  have hd := O.det_ne_zero ha hn
  have hc' : C.det ≠ 0 := by
    intro hz
    have he := det_of_integral hc
    rw [hz, Int.cast_zero] at he
    exact pow_ne_zero 7 hd he.symm
  have hm : stamp C ∈ T := by
    refine hT C hc' ⟨(g : M) * A, hga, ?_⟩
    change ((g : M) * A).det ^ 7 = _
    rw [det_mul, SpecialLinearGroup.det_coe, one_mul, det_of_integral hc]
  obtain ⟨γ, hγ, hx⟩ := hQ' (stamp C) g A C hc hd rfl hga
  exact ⟨γ, hγ, Set.mem_biUnion hm hx⟩

theorem compact : CompactSpace ((G 7) ⧸ O.group) := by
  obtain ⟨L, hL, hl⟩ := O.compact_cover
  have hh : (QuotientGroup.mk : G 7 → (G 7) ⧸ O.group) '' L = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine QuotientGroup.induction_on x ?_
    intro g
    obtain ⟨γ, hγ, h⟩ := hl g
    exact ⟨g * γ, h, (QuotientGroup.eq.mpr (by simpa using hγ : g⁻¹ * (g * γ) ∈ O.group)).symm⟩
  exact ⟨hh ▸ hL.image QuotientGroup.continuous_mk⟩

end FullOrder
end KLP.Arithmetic
