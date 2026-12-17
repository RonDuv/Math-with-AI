import Tensor.Records

/-! Injective maps of record alphabets with pointwise nondecreasing rates. -/
open scoped BigOperators
open LiouvilleProblem.RankTest
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical
variable {X Y Z V : Type} {C : ℕ → Alphabet} [AddCommGroup V] [Module F V]

structure Inclusion (r : Rates X) (b : Rates Y) where
  f : X → Y
  inj : Function.Injective f
  wt : ∀ x, r.wt x ≤ b.wt (f x)

namespace Inclusion
variable {r : Rates X} {b : Rates Y} {q : Rates Z} (e : Inclusion r b)

def refl (r : Rates X) : Inclusion r r where
  f := id
  inj := Function.injective_id
  wt := fun _ => le_rfl

def trans (l : Inclusion b q) : Inclusion r q where
  f := l.f ∘ e.f
  inj := l.inj.comp e.inj
  wt := fun _ => (e.wt _).trans (l.wt _)

def union (q : Rates Z) : Inclusion (q.union r) (q.union b) where
  f := Sum.map id e.f
  inj := by
    rintro (x | x) (y | y) <;> simp [e.inj.eq_iff]
  wt := by
    rintro (x | x)
    · exact le_rfl
    · exact e.wt x

include e in
theorem total : r.total ≤ b.total :=
  hasSum_le_inj e.f e.inj (fun _ _ => b.nn _) e.wt r.hs b.hs

theorem perturb (g : X → Aut V) (h : Y → Aut V) (v : V) (hv : v ≠ 0)
    (hg : ∀ x, g x = h (e.f x)) {s : ℝ} (hs : 0 < s) {d : ℝ}
    (hd : 0 ≤ d) (hadd : b.total ≤ r.total + d) :
    |b.pivot h v s - r.pivot g v s| ≤ d/s :=
  r.perturb b g v h hv e.f e.inj e.wt LinearMap.id Function.injective_id
    (by intro x u; rw [hg]; rfl) hs hd hadd

theorem pivot_eq (g : X → Aut V) (h : Y → Aut V) (v : V) (hv : v ≠ 0)
    (hg : ∀ x, g x = h (e.f x)) {s : ℝ} (hs : 0 < s) (hadd : b.total = r.total) :
    b.pivot h v s = r.pivot g v s := by
  have hp := e.perturb g h v hv hg hs (d := 0) le_rfl (by rw [hadd,add_zero])
  rw [zero_div, abs_nonpos_iff, sub_eq_zero] at hp
  exact hp

theorem hs_image [Fintype Z] (r : Rates X) (hr : 0 < r.total) (f : X → Z) (z : Z) :
    HasSum (fun x => r.wt x * flag (f x = z))
      (r.total * ((r.normal hr).image f).wt z) := by
  apply (HasSum.mul_left r.total (((r.normal hr).tracks_image f) z)).congr_fun
  intro x
  change _ = r.total * (r.wt x/r.total * flag (f x = z))
  rw [← mul_assoc, mul_div_cancel₀ _ hr.ne']

theorem image_le [Fintype Z] (hr : 0 < r.total) (hb : 0 < b.total)
    (f : X → Z) (g : Y → Z) (hg : ∀ x, f x = g (e.f x)) (z : Z) :
    r.total * ((r.normal hr).image f).wt z ≤ b.total * ((b.normal hb).image g).wt z := by
  refine hasSum_le_inj e.f e.inj (fun _ _ => mul_nonneg (b.nn _) (flag_nonneg _)) ?_
    (hs_image r hr f z) (hs_image b hb g z)
  intro x
  rw [hg]
  exact mul_le_mul_of_nonneg_right (e.wt x) (flag_nonneg _)

end Inclusion

variable (r : Rates X) (read : X → List (Letter C)) (c : ℕ)

def belowNext (x : Below read c) : Below read (c+1) :=
  ⟨x, (high_nil _ _).mpr (Nat.le_succ_of_le ((high_nil _ _).mp x.property))⟩

def levelNext (x : Level read c) : Below read (c+1) := ⟨x, x.property.2⟩

def expand : Inclusion ((r.below read c).union (r.level read c)) (r.below read (c+1)) where
  f := Sum.elim (belowNext read c) (levelNext read c)
  inj := by
    rintro (x | x) (y | y) he
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun a : Below read (c+1) => a.val) he))
    · have h : (x:X) = (y:X) := congrArg (fun a : Below read (c+1) => a.val) he
      exact (y.property.1 (h ▸ x.property)).elim
    · have h : (x:X) = (y:X) := congrArg (fun a : Below read (c+1) => a.val) he
      exact (x.property.1 (h.symm ▸ y.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun a : Below read (c+1) => a.val) he))
  wt := by rintro (x | y) <;> exact le_rfl

def includeBelow : Inclusion (r.below read c) r where
  f := Subtype.val
  inj := Subtype.val_injective
  wt := fun _ => le_rfl

end LiouvilleProblem.Tensor
