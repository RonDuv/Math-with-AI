import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Lengths.Cylinder

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology Set
namespace Lengths.Hyp.Tube
open scoped Lengths.Curv.Cached
open Lengths.Curv (pullback jet)

/-! A chart around a whole compact axis segment. -/

abbrev axis (t : ℝ) : V := vec t 0 0
abbrev line (t : ℝ) : V := cyl t 0 0

theorem axis_cont : Continuous axis :=
  (smooth_vec (n := ∞) contDiff_id contDiff_const contDiff_const).continuous

theorem line_cont : Continuous line := by
  have h : line = fun t => vec (Real.sinh t) 0 0 := by funext t; simp [line, cyl]
  rw [h]
  exact (smooth_vec (n := ∞) Real.contDiff_sinh contDiff_const contDiff_const).continuous

theorem invertible_of_orthogonal {f : V → V} {p : V}
    (h : ∀ u v : V, pullback base f p u v = u ⬝ᵥ v) :
    (fderiv ℝ f p).IsInvertible := by
  have hi : Function.Injective (fderiv ℝ f p) := by
    intro u v huv
    have hz : fderiv ℝ f p (u-v) = 0 := by rw [map_sub, huv, sub_self]
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [← h, Curv.pullback_apply, hz, map_zero]
  have hsur := (LinearMap.injective_iff_surjective (f := (fderiv ℝ f p).toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ f p).toLinearMap ⟨hi, hsur⟩).toContinuousLinearEquiv,
    rfl⟩

theorem local_inj {f : V → V} {p : V} (hf : ContDiffAt ℝ ∞ f p)
    (hi : (fderiv ℝ f p).IsInvertible) :
    ∃ s ∈ 𝓝 p, InjOn f s := by
  obtain ⟨e, he⟩ := hi
  have hd : HasFDerivAt f (e : V →L[ℝ] V) p := by
    rw [he]
    exact (Curv.diffAt_of_smooth hf).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let m := hf.toOpenPartialHomeomorph f hd hn
  exact ⟨m.source, m.open_source.mem_nhds (hf.mem_toOpenPartialHomeomorph_source hd hn),
    m.injOn⟩

/-- A local diffeomorphism injective on a compact set is injective on
a common open neighborhood of that set. -/
theorem inj_near_compact {f : V → V} {K : Set V} (hk : IsCompact K) (hinj : InjOn f K)
    (hf : ∀ p ∈ K, ContDiffAt ℝ ∞ f p)
    (hi : ∀ p ∈ K, (fderiv ℝ f p).IsInvertible) :
    ∃ s : Set V, IsOpen s ∧ K ⊆ s ∧ InjOn f s := by
  let G : Set (V × V) := {z | f z.1 = f z.2 → z.1 = z.2}
  have hs : K ×ˢ K ⊆ interior G := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ z : V × V in 𝓝 (x, y), f z.1 = f z.2 → z.1 = z.2
    by_cases he : x = y
    · subst y
      obtain ⟨s, hs, hj⟩ := local_inj (hf x hx) (hi x hx)
      have ha : ∀ᶠ z : V × V in 𝓝 (x,x), z.1 ∈ s := continuousAt_fst.preimage_mem_nhds hs
      have hb : ∀ᶠ z : V × V in 𝓝 (x,x), z.2 ∈ s := continuousAt_snd.preimage_mem_nhds hs
      exact (ha.and hb).mono fun _ hz => hj hz.1 hz.2
    · have ha : ContinuousAt (fun z : V × V => f z.1) (x,y) :=
        (hf x hx).continuousAt.comp continuousAt_fst
      have hb : ContinuousAt (fun z : V × V => f z.2) (x,y) :=
        (hf y hy).continuousAt.comp continuousAt_snd
      have hne : f x ≠ f y := fun h => he (hinj hx hy h)
      exact ((ha.ne_iff_eventually_ne hb).mp hne).mono fun _ hz h => (hz h).elim
  obtain ⟨s,t,hs',ht',hks,hkt,hst⟩ := generalized_tube_lemma hk hk isOpen_interior hs
  refine ⟨s ∩ t, hs'.inter ht', subset_inter hks hkt, ?_⟩
  intro x hx y hy
  exact interior_subset (hst (show (x,y) ∈ s ×ˢ t from ⟨hx.1,hy.2⟩))

theorem smooth_inverse_at {f ψ : V → V} {p : V} (hf : ContDiffAt ℝ ∞ f p)
    (hi : (fderiv ℝ f p).IsInvertible) (hl : ∀ᶠ x in 𝓝 p, ψ (f x) = x) :
    ContDiffAt ℝ ∞ ψ (f p) ∧ ∀ᶠ y in 𝓝 (f p), f (ψ y) = y := by
  obtain ⟨e, he⟩ := hi
  have hd : HasFDerivAt f (e : V →L[ℝ] V) p := by
    rw [he]
    exact (Curv.diffAt_of_smooth hf).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hst := hf.hasStrictFDerivAt hd hn
  have eg := hst.localInverse_unique hl
  refine ⟨(hf.to_localInverse hd hn).congr_of_eventuallyEq eg, ?_⟩
  filter_upwards [eg, hst.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'

structure GermInverse (f ψ : V → V) (p : V) : Prop where
  left : ∀ᶠ x in 𝓝 p, ψ (f x) = x
  right : ∀ᶠ y in 𝓝 (f p), f (ψ y) = y
  smooth : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x
  invSmooth : ∀ᶠ y in 𝓝 (f p), ContDiffAt ℝ ∞ ψ y

theorem germ_inverse {f ψ : V → V} {p : V}
    (hf : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (hi : (fderiv ℝ f p).IsInvertible) (hl : ∀ᶠ x in 𝓝 p, ψ (f x) = x) :
    GermInverse f ψ p := by
  obtain ⟨hd,hr⟩ := smooth_inverse_at hf.self_of_nhds hi hl
  refine ⟨hl, hr, hf, ?_⟩
  have hψ : Tendsto ψ (𝓝 (f p)) (𝓝 p) := by
    simpa only [hl.self_of_nhds] using hd.continuousAt.tendsto
  have hei := (Curv.smoothAt_deriv hf.self_of_nhds).continuousAt.eventually hi.eventually_nhds
  filter_upwards [hr, hψ.eventually hf, hψ.eventually hei, hψ.eventually hl.eventually_nhds]
    with y hy hfy hiy hly
  have hs := (smooth_inverse_at hfy hiy hly).1
  rwa [hy] at hs

theorem common_inverse {a : ℝ} {f : V → V}
    (he : ∀ t, |t| ≤ a → f (axis t) = line t)
    (hf : ∀ t, |t| ≤ a → ∀ᶠ x in 𝓝 (axis t), ContDiffAt ℝ ∞ f x)
    (ho : ∀ t, |t| ≤ a → ∀ u v : V, pullback base f (axis t) u v = u ⬝ᵥ v) :
    ∃ ψ : V → V, ∀ t, |t| ≤ a → GermInverse f ψ (axis t) := by
  let K := axis '' Icc (-a) a
  have hk : IsCompact K := isCompact_Icc.image axis_cont
  have hinj : InjOn f K := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
    rw [he s (abs_le.mpr hs), he t (abs_le.mpr ht)] at h
    have heq : s = t := by simpa [line] using congrArg tau h
    rw [heq]
  have hs : ∀ p ∈ K, ContDiffAt ℝ ∞ f p := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hf t (abs_le.mpr ht)).self_of_nhds
  have hi : ∀ p ∈ K, (fderiv ℝ f p).IsInvertible := by
    rintro _ ⟨t,ht,rfl⟩
    exact invertible_of_orthogonal (ho t (abs_le.mpr ht))
  obtain ⟨s,hs',hks,hj⟩ := inj_near_compact hk hinj hs hi
  refine ⟨Function.invFunOn f s, fun t ht => ?_⟩
  have ht' : axis t ∈ K := ⟨t, abs_le.mp ht, rfl⟩
  apply germ_inverse (hf t ht) (hi _ ht')
  filter_upwards [hs'.mem_nhds (hks ht')] with x hx
  exact hj.leftInvOn_invFunOn hx

end Lengths.Hyp.Tube

