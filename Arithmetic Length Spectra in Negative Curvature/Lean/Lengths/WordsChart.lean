import Lengths.WordsCollars
import Lengths.Develop
import Lengths.Distance
import Lengths.CalibGerm

/-!
# Passage criterion on the metric induced by the chart

The isometries on the metric space of points are built from coordinate frames.
The local condition on each germ is the actual unit geodesic equation there.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology

namespace Lengths.Words
open scoped Curv.Cached

variable (M : ChartMetric 3) {g : Curv.Field} {R : Letter → Hyp.Frame}

/-- The three frame actions on the point space for the induced metric. -/
def chartAction (hM : ∀ x u v, M.g x u v = g x u v)
    (hR : ∀ i, Curv.pullback g (R i).act = g) (i : Letter) : Iso M.Point :=
  M.iso (R i).equiv (R i).smooth (R i).symm.smooth (by
    intro x u v
    rw [hM, hM]
    change Curv.pullback g (R i).act x u v = g x u v
    rw [hR])

variable (hM : ∀ x u v, M.g x u v = g x u v)
  (hR : ∀ i, Curv.pullback g (R i).act = g)

theorem chartAction_apply (i : Letter) (x : M.Point) :
    chartAction M hM hR i x = M.point ((R i).act x.coord) := rfl

theorem chartAction_invol (hi : ∀ i, Function.Involutive (R i).act) (i : Letter) :
    chartAction M hM hR i * chartAction M hM hR i = 1 := by
  apply IsometryEquiv.ext
  intro x
  exact congrArg M.point (hi i x.coord)

def chartCriterion (hg : Curv.SmoothMetric g)
    (hmin : ∀ γ, Calib.UnitGeodesic g γ → Isometry (fun t => M.point (γ t))) :
    LineCriterion (chartAction M hM hR) where
  good α t := Calib.UnitGeodesicAt g (fun s => (α s).coord) t
  congr {_ _ _} he hb := hb.congr (he.fun_comp ChartMetric.Point.coord)
  shift {_} t r h := Calib.UnitGeodesicAt.shift t r h
  flip {_} t r h := Calib.UnitGeodesicAt.flip t r h
  act i {_ _} h := h.map_isometry hg (R i).smooth (R i).invertible (hR i)
  minimizes α h := hmin (fun s => (α s).coord) h

/-- Coordinate-only version of the local arc checks. -/
def UnitArcs (g : Curv.Field) (E : Ends Hyp.V) (C : Passages Hyp.V)
    (D : Transfer) (B L T S : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ u v, |u| ≤ B → |v| ≤ B →
    (∀ s ∈ Set.Icc (-L) L, Calib.UnitGeodesicAt g (C i j u v) s) ∧
    ∀ s ∈ Set.Icc 0 S, Calib.UnitGeodesicAt g (radial E T i (D.input i j v) u) s ∧
      Calib.UnitGeodesicAt g (radial E T j (D.output i j u) v) s

def chartEnds (E : Ends Hyp.V) : Ends M.Point := fun i t x y => M.point (E i t x y)

def chartPassages (C : Passages Hyp.V) : Passages M.Point :=
  fun i j u v s => M.point (C i j u v s)

variable {E : Ends Hyp.V} {C : Passages Hyp.V} {D : Transfer} {B L T S : ℝ}

theorem chartCollars (hc : CollarsAgree E C D B L T) :
    CollarsAgree (chartEnds M E) (chartPassages M C) D B L T := by
  intro i j h u v hu hv
  obtain ⟨hl, hr⟩ := hc i j h u v hu hv
  constructor
  · filter_upwards [hl] with s hs
    exact congrArg M.point hs
  · filter_upwards [hr] with s hs
    exact congrArg M.point hs

theorem chartReflects (hr : ∀ i t x y, (R i).act (E i t x y) = E i (2 * (T + S) - t) y x) :
    Reflects (chartAction M hM hR) (chartEnds M E) (T + S) :=
  fun i t x y => congrArg M.point (hr i t x y)

variable (hg : Curv.SmoothMetric g)
  (hmin : ∀ γ, Calib.UnitGeodesic g γ → Isometry (fun t => M.point (γ t)))

theorem chartGoodArcs (ha : UnitArcs g E C D B L T S) :
    (chartCriterion M hM hR hg hmin).GoodArcs (chartEnds M E) (chartPassages M C) D B L T S :=
  ha

/-- Region check for the base-cell arc calculations. -/
def ArcsInside (τ : Letter → Hyp.V → ℝ) (H : ℝ)
    (E : Ends Hyp.V) (C : Passages Hyp.V) (D : Transfer) (B L T S : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ u v, |u| ≤ B → |v| ≤ B →
    (∀ s ∈ Set.Icc (-L) L, ∀ k, τ k (C i j u v s) < H + 1) ∧
    ∀ s ∈ Set.Icc 0 S, (∀ k, τ k (radial E T i (D.input i j v) u s) < H + 1) ∧
      ∀ k, τ k (radial E T j (D.output i j u) v s) < H + 1

theorem UnitArcs.extend {τ : Letter → Hyp.V → ℝ} {H : ℝ} {k : Curv.Field}
    (ha : UnitArcs k E C D B L T S) (hd : Hyp.Developed R τ H k g)
    (hin : ArcsInside τ H E C D B L T S) : UnitArcs g E C D B L T S := by
  intro i j h u v hu hv
  obtain ⟨hc, he⟩ := ha i j h u v hu hv
  obtain ⟨hci, hei⟩ := hin i j h u v hu hv
  refine ⟨fun s hs => (hc s hs).congr_metric (hd.source _ (hci s hs)), fun s hs => ?_⟩
  exact ⟨(he s hs).1.congr_metric (hd.source _ (hei s hs).1),
    (he s hs).2.congr_metric (hd.source _ (hei s hs).2)⟩

include hM hR hg hmin in
theorem refute_of_chart_arcs (hP : Pinched M.Point)
    (hi : ∀ i, Function.Involutive (R i).act)
    (hL : 0 < L) (hS : 0 < S) (hB : 0 ≤ B)
    (hr : ∀ i t x y, (R i).act (E i t x y) = E i (2 * (T + S) - t) y x)
    (hvalid : D.Valid (Real.exp (-2 * S)) B)
    (hc : CollarsAgree E C D B L T) (ha : UnitArcs g E C D B L T S) : ¬ Question :=
  (chartCriterion M hM hR hg hmin).refute_of_arcs M.complete M.simplyConnected hP
    (chartAction_invol M hM hR hi) hL hS hB (chartReflects M hM hR hr) hvalid
    (chartCollars M hc) (chartGoodArcs M hM hR hg hmin ha)

end Lengths.Words
