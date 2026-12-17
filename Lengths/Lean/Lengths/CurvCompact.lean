import Lengths.CurvNormalize

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Curv
open scoped Cached

/-! Compactness and continuity give one neighborhood for every two-plane. -/

theorem compact_frames : IsCompact frames := by
  have h₁ : Continuous (fun q : V × V => q.1 ⬝ᵥ q.1) :=
    (Hyp.smooth_dot (n := ∞) contDiff_fst contDiff_fst).continuous
  have h₂ : Continuous (fun q : V × V => q.2 ⬝ᵥ q.2) :=
    (Hyp.smooth_dot (n := ∞) contDiff_snd contDiff_snd).continuous
  have h₃ : Continuous (fun q : V × V => q.1 ⬝ᵥ q.2) :=
    (Hyp.smooth_dot (n := ∞) contDiff_fst contDiff_snd).continuous
  have hc : IsClosed frames :=
    (isClosed_eq h₁ continuous_const).inter
      ((isClosed_eq h₂ continuous_const).inter (isClosed_eq h₃ continuous_const))
  have hu : ∀ u : V, u ⬝ᵥ u = 1 → u ∈ Metric.closedBall (0 : V) 1 := by
    intro u h
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [Hyp.norm_sq_le_dot u]
  have hb := isCompact_closedBall (0 : V) 1
  exact (hb.prod hb).of_isClosed_subset hc fun q hq => ⟨hu _ hq.1, hu _ hq.2.1⟩

theorem StandardJet.invertible {j : Jet} (hj : StandardJet j) : j.1.IsInvertible := by
  apply Positive.invertible
  intro v hv
  rw [hj.1]
  exact Hyp.dot_pos hv

theorem StandardJet.area_eq {j : Jet} (hj : StandardJet j) {q : V × V}
    (hq : q ∈ frames) : area j.1 q.1 q.2 = 1 := by
  simp [area, hj.1, hq.1, hq.2.1, hq.2.2]

theorem StandardJet.num_eq {j : Jet} (hj : StandardJet j) {q : V × V}
    (hq : q ∈ frames) : numerator j q.1 q.2 = -1 := by
  have hzero (u v : V) : raise j.1 j.2.1 u v = 0 := by
    have hk : koszul j.2.1 u v = 0 := by
      ext a
      simp [koszul_apply, hj.2.1]
    rw [raise_apply, hk, map_zero]
  have hz : q.2 ⬝ᵥ q.1 = 0 := (dotProduct_comm _ _).trans hq.2.2
  norm_num [numerator, firstPart, secondPart, hzero, hj.2.2, hq.1, hq.2.1, hq.2.2, hz]



section Continuity

variable {E : Type} [TopologicalSpace E] {x : E}

theorem continuousAt_area {b : E → Form} {u v : E → V}
    (hb : ContinuousAt b x) (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun z => area (b z) (u z) (v z)) x :=
  (((hb.clm_apply hu).clm_apply hu).mul ((hb.clm_apply hv).clm_apply hv)).sub
    (((hb.clm_apply hu).clm_apply hv).pow 2)

theorem continuousAt_secondPart {h : E → DDForm} {u v : E → V}
    (hh : ContinuousAt h x) (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun z => secondPart (h z) (u z) (v z)) x := by
  have ev {a b c d : E → V} (ha : ContinuousAt a x) (hb : ContinuousAt b x)
      (hc : ContinuousAt c x) (hd : ContinuousAt d x) :
      ContinuousAt (fun z => h z (a z) (b z) (c z) (d z)) x :=
    (((hh.clm_apply ha).clm_apply hb).clm_apply hc).clm_apply hd
  exact continuousAt_const.mul
    ((((ev hu hv hv hu).add (ev hv hu hu hv)).sub (ev hu hu hv hv)).sub (ev hv hv hu hu))

theorem continuousAt_firstPart {b : E → Form} {d : E → DForm} {u v : E → V}
    (hb : ContinuousAt b x) (hd : ContinuousAt d x) (hi : (b x).IsInvertible)
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun z => firstPart (b z) (raise (b z) (d z)) (u z) (v z)) x := by
  have hk : ContinuousAt koszul (d x) :=
    (smoothAt_koszul (f := id) (x := d x) contDiffAt_id).continuousAt
  have hinv : ContinuousAt ContinuousLinearMap.inverse (b x) :=
    (hi.contDiffAt_map_inverse (n := ∞)).continuousAt
  have ev {a c : E → V} (ha : ContinuousAt a x) (hc : ContinuousAt c x) :
      ContinuousAt (fun z => raise (b z) (d z) (a z) (c z)) x :=
    (hinv.comp hb).clm_apply (((hk.comp hd).clm_apply ha).clm_apply hc)
  exact ((hb.clm_apply (ev hu hv)).clm_apply (ev hv hu)).sub
    ((hb.clm_apply (ev hu hu)).clm_apply (ev hv hv))

theorem continuousAt_numerator {j : E → Jet} {u v : E → V}
    (hj : ContinuousAt j x) (hi : (j x).1.IsInvertible)
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun z => numerator (j z) (u z) (v z)) x :=
  (continuousAt_secondPart hj.snd.snd hu hv).add
    (continuousAt_firstPart hj.fst hj.snd.fst hi hu hv)

end Continuity

/-- A single fixed two-jet neighborhood, independent of the base point. -/
def neighborhood : Set Jet := {j | ∀ q ∈ frames, JetBound j q.1 q.2}

theorem neighborhood_mem_nhds {j : Jet} (hj : StandardJet j) :
    neighborhood ∈ 𝓝 j := by
  change ∀ᶠ k in 𝓝 j, ∀ q ∈ frames, JetBound k q.1 q.2
  refine compact_frames.eventually_forall_of_forall_eventually
    (P := fun k q => JetBound k q.1 q.2) ?_
  intro q hq
  have hj' : ContinuousAt (fun z : Jet × (V × V) => z.1) (j, q) := continuousAt_fst
  have hu : ContinuousAt (fun z : Jet × (V × V) => z.2.1) (j, q) := continuousAt_snd.fst
  have hv : ContinuousAt (fun z : Jet × (V × V) => z.2.2) (j, q) := continuousAt_snd.snd
  have ha := continuousAt_area hj'.fst hu hv
  have hn := continuousAt_numerator hj' hj.invertible hu hv
  have hl := ((continuousAt_const (y := -(2^2 : ℝ))).mul ha).eventually_lt hn
    (by change -(2^2 : ℝ) * area j.1 q.1 q.2 < numerator j q.1 q.2
        rw [hj.area_eq hq, hj.num_eq hq]
        norm_num)
  have hr := hn.eventually_lt ((continuousAt_const (y := -((1/2 : ℝ)^2))).mul ha)
    (by change numerator j q.1 q.2 < -((1/2 : ℝ)^2) * area j.1 q.1 q.2
        rw [hj.area_eq hq, hj.num_eq hq]
        norm_num)
  exact (hl.and hr).mono fun _ h => ⟨h.1.le, h.2.le⟩

end Lengths.Curv
