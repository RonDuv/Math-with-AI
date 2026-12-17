import Tensor.Block
import Tensor.Track

/-! The history of a test stage before assigning a table. Each upper record
has arbitrary old factors. Its action on the previous last factor depends
injectively on one table entry. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical

structure Gate (t : Test) (X Y A E J : Type) [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] where
  ga : X → Aut A
  ge : X → Aut E
  ha : Y → Aut A
  he : Y → Aut E → Aut E
  he_inj : ∀ y, Function.Injective (he y)
  index : Y → J
  code : Y → t.A

namespace Gate
variable {t : Test} {X Y A E J : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] (q : Gate t X Y A E J)
    (z : A ⊗[F] E) {n : ℕ}

def lower (x : X) : Aut (A ⊗[F] E) := tensor (q.ga x) (q.ge x)

def upper (T : J → Aut E) (y : Y) : Aut (A ⊗[F] E) :=
  tensor (q.ha y) (q.he y (T (q.index y)))

def action (T : J → Aut E) : X ⊕ Y → Aut ((A ⊗[F] E) ⊗[F] t.V) :=
  lift q.lower (q.upper T) (t.g ∘ q.code)

def span (T : J → Aut E) (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) :=
  space (q.action T) (z ⊗ₜ[F] t.v) (assemble y u)

def rank (T : J → Aut E) (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) : ℝ :=
  size (q.action T) (z ⊗ₜ[F] t.v) (assemble y u)

def localSpace (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) (i : Fin (n+1)) :=
  (space q.lower z (u i)).map (tensor (past q.ga q.ha y u i) (1 : Aut E)).toLinearMap

def step (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) (i : Fin n) (M : Aut E) : Aut E :=
  motion q.ge (u i.castSucc) * q.he (y i) M

def rotations (T : J → Aut E) (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) :=
  products fun i => q.step y u i (T (q.index (y i)))

def cols (y : Fin n → Y) := path t.g t.v (q.code ∘ y)

theorem injective_step (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) (i : Fin n) :
    Function.Injective (q.step y u i) :=
  fun _ _ h => q.he_inj _ (mul_left_cancel h)

theorem local_size (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) (i : Fin (n+1)) :
    finrank F (q.localSpace z y u i) = size q.lower z (u i) :=
  LinearEquiv.finrank_map_eq _ _

theorem past_formula (T : J → Aut E) (y : Fin n → Y) (u : Fin (n+1) → LowerWord X)
    (i : Fin (n+1)) :
    past q.lower (q.upper T) y u i =
      tensor (past q.ga q.ha y u i) (q.rotations T y u i) := by
  unfold past lower upper rotations step
  simp_rw [motion_tensor, ← tensor_mul]
  exact products_tensor _ _ _

theorem rotate_tensor (a : Aut A) (e : Aut E) (x : A ⊗[F] E) :
    rotate A e (tensor a 1 x) = tensor a e x := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rotated_member (T : J → Aut E) (y : Fin n → Y) (u : Fin (n+1) → LowerWord X)
    (i : Fin (n+1)) (x : A ⊗[F] E) (hx : x ∈ q.localSpace z y u i) :
    rotate A (q.rotations T y u i) x ⊗ₜ[F] q.cols y i.val ∈ q.span z T y u := by
  obtain ⟨w,hw,rfl⟩ := hx
  change rotate A _ (tensor _ _ _) ⊗ₜ[F] _ ∈ _
  rw [rotate_tensor, ← q.past_formula]
  exact lift_member _ _ _ _ _ _ _ _ _ hw

variable [FiniteDimensional F A] [FiniteDimensional F E]

theorem retained_rank (T : J → Aut E) (y : Fin n → Y) (u : Fin (n+1) → LowerWord X)
    (s : Finset (Fin (n+1)))
    (h : independentSum s (fun i => q.cols y i.val) (q.localSpace z y u) (q.rotations T y u)) :
    (∑ i ∈ s, (size q.lower z (u i) : ℝ)) ≤ q.rank z T y u := by
  have hle := rotated_rank s _ _ _ (q.span z T y u) (fun i _ => q.rotated_member z T y u i) h
  simp_rw [local_size] at hle
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr hle

theorem upper_rank (T : J → Aut E) (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) :
    q.rank z T y u ≤ finrank F (A ⊗[F] E) *
      (finrank F (columns (trajectory t.g t.v (q.code ∘ y))) : ℝ) := by
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (lift_upper q.lower (q.upper T) _ _ _ y u)

end Gate
end LiouvilleProblem.Tensor
