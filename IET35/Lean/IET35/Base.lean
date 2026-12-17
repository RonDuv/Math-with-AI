import Problem
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace IET35

abbrev Word := FreeGroup Bool
abbrev Action := Word →* Equiv.Perm Point

def wl (w : Word) : ℕ := w.toWord.length

def mov (ρ : Action) (w : Word) : Set Point := {x | ρ w x ≠ x}

def shift (f : Equiv.Perm Point) (x : Point) : ℝ := (f x).val - x.val

/-- Two arguments lie on the same side of every listed cut, including the cut on the right. -/
def Same (s : Finset Point) (x y : Point) : Prop :=
  ∀ c ∈ s, c ≤ x ↔ c ≤ y

def OnCells {α : Type*} (s : Finset Point) (f : Point → α) : Prop :=
  ∀ ⦃x y : Point⦄, Same s x y → f x = f y

def CutFor (f : Equiv.Perm Point) (s : Finset Point) : Prop :=
  OnCells s (shift f)

def CutsSet (s : Finset Point) (E : Set Point) : Prop :=
  ∀ ⦃x y : Point⦄, Same s x y → (x ∈ E ↔ y ∈ E)

structure Mean where
  mass : Set Point → ℝ
  nonneg : ∀ E, 0 ≤ mass E
  univ : mass Set.univ = 1
  add : ∀ {E F}, Disjoint E F → mass (E ∪ F) = mass E + mass F

instance : CoeFun Mean (fun _ => Set Point → ℝ) := ⟨Mean.mass⟩

def Invariant (μ : Mean) (ρ : Action) : Prop :=
  ∀ (w : Word) (E : Set Point), μ (ρ w ⁻¹' E) = μ E

def Gap (μ : Mean) (ρ : Action) : Prop :=
  ∀ w : Word, w ≠ 1 → (1 : ℝ) / 10 ≤ μ (mov ρ w)

/-- A fixed action has linear individual cut counts and polynomial joint dictionaries. -/
structure Book (ρ : Action) where
  C : ℕ
  d : ℕ
  Cpos : 0 < C
  cuts : Word → Finset Point
  correct : ∀ w, CutFor (ρ w) (cuts w)
  size : ∀ w, (cuts w).card ≤ C * (wl w + 1)
  points : ℕ → Finset Point
  offsets : ℕ → Finset ℝ
  points_bound : ∀ n, (points n).card ≤ (n+2)^d
  offsets_bound : ∀ n, (offsets n).card ≤ (n+2)^d
  has_point : ∀ (w : Word) (n : ℕ), wl w ≤ n → cuts w ⊆ points n
  has_offset : ∀ (w : Word) (n : ℕ), wl w ≤ n → ∀ x, shift (ρ w) x ∈ offsets n

def PolyAction (ρ : Action) : Prop :=
  ∃ d : ℕ, ∀ n : ℕ,
    (∃ s : Finset Point, s.card ≤ (n+2)^d ∧
      ∀ w : Word, wl w ≤ n → (∀ x ∈ s, ρ w x = x) → ρ w = 1) ∧
    (∀ x : Point, ∃ s : Finset Point, s.card ≤ (n+2)^d ∧
      ∀ w : Word, wl w ≤ n → ρ w x ∈ s)

def PickComm : Prop :=
  ∀ u v : Word, u ≠ 1 → v ≠ 1 →
    ∃ g ∈ ({1, FreeGroup.of false, FreeGroup.of true} : Finset Word),
      ¬ Commute (g * u * g⁻¹) v

end IET35
