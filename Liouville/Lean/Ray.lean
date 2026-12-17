import Ray.Trace
import Boundary.Particle

/-! The graph and record escape criteria agree for every choice of reversible labels. -/
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Ray
open RankTest Bank Tensor Boundary

variable {C : ℕ → Alphabet} {U : Type} [AddCommGroup U] [Module F U]
variable (d : Tensor.Geometry C) (g : Letter C → Tensor.Aut U)
variable (hr : ∀ a, g (Tensor.reverse a) = (g a)⁻¹) (v : U)

def mark (j : Cycle C) (b : Bool) : Tensor.Aut U := g (oriented j b)

include hr in
theorem rev (j : Cycle C) (b : Bool) :
    mark g j (!b) = (mark g j b)⁻¹ := hr (oriented j b)

def colors := colorAction d.ray (mark g) (rev g hr)

def readProd (u : Path) := ((TraceCalc.out d 1 u).map g).prod

theorem escape (W : Charge) :
    (⨅ n, W.law.E n (survives (colors d g hr) (atOrigin v))) =
      ⨅ s : {s : ℝ // 0 < s}, (d.ray.records W).pivot (readProd d g) v s := by
  have he := (pivotMachine (mark g) (rev g hr) v).excursion_equivalence
    d.ray W (initial v)
  have eq := funext (survives_run d.ray (mark g) (rev g hr) v)
  unfold colors
  rw [eq, he]
  unfold readProd
  simp only [events_initial, Rates.pivot, TraceCalc.out, List.map_map,
    Function.comp_def, mark]

theorem escape_nn (W : Charge) :
    BddBelow (Set.range fun n => W.law.E n (survives (colors d g hr) (atOrigin v))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (W.law.const n 0).symm.le.trans
    (W.law.mono n (fun l _ => survives_nonneg _ _ l))

theorem escape_zero (W : Charge)
    (h : (⨅ s : {s : ℝ // 0 < s}, (d.ray.records W).pivot (readProd d g) v s) = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ n, W.law.E n (survives (colors d g hr) (atOrigin v)) < ε := by
  intro ε hε
  exact exists_lt_of_ciInf_lt (by rw [escape d g hr v W, h]; exact hε)

theorem escape_pos (W : Charge)
    (h : 0 < ⨅ s : {s : ℝ // 0 < s}, (d.ray.records W).pivot (readProd d g) v s) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ W.law.E n (survives (colors d g hr) (atOrigin v)) := by
  rw [← escape d g hr v W] at h
  exact ⟨_, h, fun n => ciInf_le (escape_nn d g hr v W) n⟩

end LiouvilleProblem.Ray
