import Ray.Dirichlet
import Ray.Stop

/-! Excursions observed from the root of the labeled graph, with all write rates
normalized to one. The initial negative ray and holds have been eliminated exactly. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray
open Tensor

variable {J Y : Type}

namespace Geometry
variable (G : Geometry J) (W : Charge)

def records : Rates Path where
  wt u := G.mass W 1 u / W.ε
  total := 1 / W.ε
  nn u := div_nonneg (G.mass_nonneg W 1 u) W.pos.le
  hs := (G.hs_mass W 1).div_const W.ε

theorem records_pos : 0 < (G.records W).total := one_div_pos.mpr W.pos

end Geometry
namespace Machine
variable (M : Machine J Y) (G : Geometry J) (W : Charge)

def events : Flow Y (Option Path) where
  r := (G.records W).write
  pos := add_pos (G.records_pos W) zero_lt_one
  step := M.event (G.read 1)
  pay := M.pay
  nn := M.nonneg
  bound := M.le_one
  dec := by
    rintro y (_|u)
    · exact M.decrease y
    · exact (M.apply_pay _ _).le

theorem events_run (y : Y) (l : List (Option Path)) :
    (M.events G W).run y l = M.runEvents (G.read 1) y l := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    rw [Flow.run, runEvents, ih]
    rfl


theorem event_sum {f : Y → ℝ} (ho : (M.events G W).Ok f) (y : Y) :
    HasSum (fun a => (M.events G W).r.wt a * f ((M.events G W).step y a))
      (M.solve G W f 1 y / W.ε + f (M.write y)) := by
  have h := G.hs_avg W 1 (fun u => f (M.applyMarks y (G.read 1 u)))
    (fun u => ⟨(ho _).1, (ho _).2.trans (M.le_one _)⟩)
  let v (a : Option Path) := (M.events G W).r.wt a * f ((M.events G W).step y a)
  have hv : HasSum (fun u => v (some u)) (M.solve G W f 1 y / W.ε) := by
    apply (h.div_const W.ε).congr_fun
    intro u
    change G.mass W 1 u / W.ε * f (M.applyMarks y (G.read 1 u)) = _
    ring
  have hn : v none = f (M.write y) := one_mul _
  simpa only [hn] using hs_option (f := v) hv

theorem events_iff {f : Y → ℝ} (ho : (M.events G W).Ok f) :
    (M.events G W).Harmonic f ↔ M.AtRoot W (M.solve G W f) := by
  have he := W.pos
  constructor
  · intro h y
    rw [solve_zero, solve_zero]
    have hh : (1/W.ε + 1) * f y = M.solve G W f 1 y / W.ε + f (M.write y) :=
      (h y).unique (M.event_sum G W ho y)
    field_simp at hh
    linarith only [hh]
  · intro h y
    have hh := h y
    rw [solve_zero, solve_zero] at hh
    have ha : (M.events G W).r.total * f y =
        M.solve G W f 1 y / W.ε + f (M.write y) := by
      change (1/W.ε + 1) * f y = _
      field_simp
      linarith only [hh]
    rw [ha]
    exact M.event_sum G W ho y

theorem project_fixed {f : Vertex J × Y → ℝ}
    (ho : (M.physical G W).Ok f) (hf : (M.physical G W).Harmonic f) :
    (M.events G W).Ok (line f 0) ∧ (M.events G W).Harmonic (line f 0) := by
  obtain ⟨hv,hi,h0⟩ := M.restrict_fixed G W f ho hf
  have hu : (M.events G W).Ok (line f 0) := hv 0
  refine ⟨hu, (M.events_iff G W hu).mpr ?_⟩
  rw [← M.unique G W hv hi]
  exact h0

theorem lift_fixed {f : Y → ℝ}
    (ho : (M.events G W).Ok f) (hf : (M.events G W).Harmonic f) :
    ∃ v, (M.physical G W).Ok v ∧ (M.physical G W).Harmonic v ∧
      ∀ y, v (root,y) = f y := by
  have ho' : ∀ y, 0 ≤ f y ∧ f y ≤ M.pay y := ho
  obtain ⟨hv,h⟩ := M.extend_fixed G W (M.solve_valid G W ho') (M.solve_inside G W ho')
    ((M.events_iff G W ho).mp hf)
  exact ⟨_,hv,h,fun y => M.solve_zero G W f y⟩

theorem same_limit (y : Y) : (M.physical G W).limit (root,y) = (M.events G W).limit y := by
  let p := M.physical G W
  let q := M.events G W
  obtain ⟨ho,hh⟩ := M.project_fixed G W p.limit_ok p.harmonic
  obtain ⟨v, hv, hv', e⟩ := M.lift_fixed G W q.limit_ok q.harmonic
  exact le_antisymm (q.greatest ho hh y) ((e y).ge.trans (p.greatest hv hv' (root,y)))

/-- The root-particle survival test for the eight physical symbols is exactly
the infimum of the stopped tests for the effective excursion rates. -/
theorem excursion_equivalence (y : Y) :
    (⨅ n, W.law.E n (M.run G root y)) =
    ⨅ s : {s : ℝ // 0 < s}, ∑' u, (G.records W).write.stop s u *
      M.runEvents (G.read 1) y u := by
  have h := M.same_limit G W y
  rw [Flow.limit_eq (M.events G W), Flow.limit] at h
  simp only [M.value_eq G W, Flow.stopped, M.events_run G W] at h
  exact h

end Machine
end LiouvilleProblem.Ray
