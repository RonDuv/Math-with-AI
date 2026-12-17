import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Katok's question about ordinary interval exchanges. -/
set_option autoImplicit false
namespace IET35

abbrev Point := {x : ℝ // 0 ≤ x ∧ x < 1}

/-- Only the first n + 1 cuts and the first n shifts matter.
The permutation already certifies bijectivity on the half-open interval. -/
def IsIET (T : Equiv.Perm Point) : Prop :=
  ∃ (n : ℕ) (cuts shifts : ℕ → ℝ),
    0 < n ∧ cuts 0 = 0 ∧ cuts n = 1 ∧
    (∀ i : ℕ, i < n → cuts i < cuts (i+1)) ∧
    (∀ i : ℕ, i < n → ∀ x : Point, cuts i ≤ x.val → x.val < cuts (i+1) →
      (T x).val = x.val + shifts i)

/-- false and true name the two free generators. -/
noncomputable def evaluate (p : Bool → Equiv.Perm Point) :
    FreeGroup Bool →* Equiv.Perm Point := FreeGroup.lift p

/-- Does one pair of finite, ordinary IETs freely generate a copy of F₂? -/
def Question : Prop :=
  ∃ p : Bool → Equiv.Perm Point,
    (∀ i : Bool, IsIET (p i)) ∧ Function.Injective (evaluate p)

end IET35
