import Boundary.Mixture
import Boundary.Walk
import Tensor.Space
import Mathlib.GroupTheory.Perm.Basic

/-!
# Conditioning on a word of colors and writes

The walk generates a subgroup of the permutation group of a binary vector
space. This concrete representation gives an affine multiplication rule
without choosing coordinates or assuming the space finite dimensional.
Each step uses an independent fair bit, ignored at the colors.
-/

open scoped BigOperators
open Finset Equiv
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical Bank RankTest Tensor

variable {A V : Type} [AddCommGroup V] [Module F V]

def fair : Law Bool where
  val _ := 1/2
  nonneg _ := by norm_num
  norm := by norm_num [Fintype.sum_bool]

theorem fair_pos (b : Bool) : 0 < fair.val b := by norm_num [fair]

def shift (v : V) : Perm V := Equiv.addLeft v

omit [Module F V] in
@[simp] theorem shift_apply (v u : V) : shift v u = v + u := rfl

omit [Module F V] in
@[simp] theorem shift_zero : shift (0 : V) = 1 :=
  Perm.ext fun _ => zero_add _

omit [Module F V] in
theorem shift_add (v u : V) : shift (v + u) = shift v * shift u :=
  Perm.ext fun _ => add_assoc _ _ _

theorem binary_add (v : V) : v + v = 0 := by
  have h : (1 : F) + 1 = 0 := by decide
  simpa [add_smul] using congrArg (fun a : F => a • v) h

theorem shift_sq (v : V) : shift v * shift v = 1 := by
  rw [← shift_add, binary_add, shift_zero]

@[simp] theorem shift_inv (v : V) : (shift v)⁻¹ = shift v :=
  inv_eq_of_mul_eq_one_left (shift_sq v)

def linear (g : Tensor.Aut V) : Perm V := g.toEquiv

@[simp] theorem linear_apply (g : Tensor.Aut V) (x : V) : linear g x = g x := rfl

@[simp] theorem linear_one : linear (1 : Tensor.Aut V) = 1 := rfl

theorem linear_mul (g h : Tensor.Aut V) : linear (g * h) = linear g * linear h := rfl

theorem shift_linear (g : Tensor.Aut V) (v : V) :
    shift (g v) * linear g = linear g * shift v :=
  Perm.ext fun x => (map_add g v x).symm

variable (g : A → Tensor.Aut V) (v : V)

/-- The alphabet of group increments. -/
def symbol : Option A × Bool → Perm V
  | (none,false) => 1
  | (none,true) => shift v
  | (some a,_) => linear (g a)

theorem symbol_sq (hs : ∀ a, g a * g a = 1) (ab : Option A × Bool) :
    symbol g v ab * symbol g v ab = 1 := by
  rcases ab with ⟨_|a,b⟩
  · cases b <;> simp [symbol, shift_sq]
  · rw [symbol, ← linear_mul, hs, linear_one]

def projection : Option A → Tensor.Aut V
  | none => 1
  | some a => g a

theorem endpoint_projection (l : List (Option A)) :
    endpoint (projection g) l = motion g l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [projection, motion, ih]

def written (l : List (Option A)) (b : List Bool) : Perm V :=
  endpoint (symbol g v) (l.zip b)

def givenWord (l : List (Option A)) (φ : Perm V → ℝ) : ℝ :=
  fair.E l.length fun b => φ (written g v l b)

@[simp] theorem given_nil (φ : Perm V → ℝ) :
    givenWord g v [] φ = φ 1 := by simp [givenWord, Law.zero, written]

theorem given_write (l : List (Option A)) (φ : Perm V → ℝ) :
    givenWord g v (none::l) φ =
    (givenWord g v l (fun y => φ (shift v * y)) + givenWord g v l φ) / 2 := by
  rw [givenWord, List.length_cons, Law.cons, Fintype.sum_bool]
  simp only [givenWord, written, List.zip_cons_cons, endpoint_cons, symbol, one_mul]
  change (1/2 : ℝ) * _ + 1/2 * _ = _
  ring

theorem given_move (l : List (Option A)) (a : A) (φ : Perm V → ℝ) :
    givenWord g v (some a::l) φ =
    givenWord g v l (fun y => φ (linear (g a) * y)) := by
  rw [givenWord, List.length_cons, Law.cons, Fintype.sum_bool]
  simp only [givenWord, written, List.zip_cons_cons, endpoint_cons, symbol]
  change (1/2 : ℝ) * _ + 1/2 * _ = _
  ring

theorem given_bound (l : List (Option A)) {φ : Perm V → ℝ} {C : ℝ}
    (h : ∀ y, |φ y| ≤ C) : |givenWord g v l φ| ≤ C := by
  unfold givenWord
  refine abs_le.mpr ⟨?_, fair.le _ fun _ _ => (abs_le.mp (h _)).2⟩
  rw [← fair.const l.length (-C)]
  exact fair.mono _ fun _ _ => (abs_le.mp (h _)).1

theorem given_initial_shift (l : List (Option A)) (φ : Perm V → ℝ) :
    givenWord g v (none::l) (fun y => φ (shift v * y)) = givenWord g v (none::l) φ := by
  rw [given_write, given_write]
  simp only [← mul_assoc, shift_sq, one_mul, add_comm]

omit [Module F V] in
theorem shift_commute (u : V) (y : Perm V) :
    shift u * (shift v * y) = shift v * (shift u * y) := by
  rw [← mul_assoc, ← mul_assoc, ← shift_add, ← shift_add, add_comm]

theorem given_tail_shift (l : List (Option A)) (u : V)
    (h : ∀ ψ : Perm V → ℝ, givenWord g v l (fun y => ψ (shift u * y)) =
      givenWord g v l ψ) (φ : Perm V → ℝ) :
    givenWord g v (none::l) (fun y => φ (shift u * y)) = givenWord g v (none::l) φ := by
  rw [given_write, given_write, h]
  simp_rw [shift_commute v u]
  rw [h (fun z => φ (shift v * z))]

theorem binary_scalar (t : F) : t = 0 ∨ t = 1 := by
  have h := ZMod.val_lt t
  have ht : t.val = 0 ∨ t.val = 1 := by omega
  rw [← ZMod.natCast_zmod_val t]
  rcases ht with h|h <;> simp [h]

/-- The conditional law is invariant under any translation in the write span. -/
theorem given_shift (l : List (Option A)) {u : V} (hu : u ∈ space g v l)
    (φ : Perm V → ℝ) :
    givenWord g v l (fun y => φ (shift u * y)) = givenWord g v l φ := by
  induction l generalizing u φ with
  | nil =>
    rw [space, Submodule.mem_bot] at hu
    simp [hu]
  | cons a l ih =>
    cases a with
    | some a =>
      rw [space] at hu
      obtain ⟨w,hw,rfl⟩ := hu
      rw [given_move, given_move]
      simp only [LinearEquiv.coe_coe, ← mul_assoc, shift_linear]
      simpa only [mul_assoc] using ih hw (fun y => φ (linear (g a) * y))
    | none =>
      rw [space] at hu
      obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
      have h := given_tail_shift g v l w (ih hw) (fun y => φ (shift z * y))
      simp only [← mul_assoc, ← shift_add] at h
      rw [h]
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
      rcases binary_scalar t with rfl|rfl
      · simp
      · rw [one_smul]
        exact given_initial_shift g v l φ

end LiouvilleProblem.Boundary
