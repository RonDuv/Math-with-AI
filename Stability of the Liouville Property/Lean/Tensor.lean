import Tensor.Limit
import Tensor.Sparse

/-!
# Contrasting pivots for two excursion laws

A single sequence of rotation tables simultaneously gives sparse labels,
the inverse relation on reversed cycles and opposite limiting pivot behavior
for the two laws.
-/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Plan

theorem labels {X : Type} (p : Plan) {read : X → List (Letter p.C)} {rP rQ : Rates X}
    (hP : p.TrP read rP) (hQ : p.TrQ read rQ) :
    ∃ T : p.Tables, (∀ a, p.label T (reverse a) = (p.label T a)⁻¹) ∧
      smallLabels p.d (p.label T) ∧
      (⨅ s : {s : ℝ // 0 < s}, rP.pivot (word read (p.label T)) p.star s) = 0 ∧
      0 < ⨅ s : {s : ℝ // 0 < s}, rQ.pivot (word read (p.label T)) p.star s := by
  obtain ⟨T,hT⟩ := p.safe_all hQ
  exact ⟨T, p.label_inv T, p.labels_small T, p.inf_P T hP, p.inf_Q T hQ hT⟩

end LiouvilleProblem.Tensor.Plan
