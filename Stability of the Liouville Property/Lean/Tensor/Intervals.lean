import Tensor.Stop

/-! Split a word at occurrences of the upper category. The remaining words
still contain the writes and all lower categories. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

variable {X Y : Type}

abbrev LowerWord (X : Type) := List (Option X)
abbrev Chunks (X Y : Type) := Σ n, (Fin n → Y) × (Fin (n+1) → LowerWord X)

def low : Option X → Option (X ⊕ Y) := Option.map Sum.inl

def top (y : Y) : Option (X ⊕ Y) := some (Sum.inr y)

def merge (w : LowerWord X) : List (Y × LowerWord X) → LowerWord (X ⊕ Y)
  | [] => w.map low
  | (y,u) :: v => w.map low ++ top y :: merge u v

def cut : LowerWord (X ⊕ Y) → LowerWord X × List (Y × LowerWord X)
  | [] => ([],[])
  | none :: w => (none :: (cut w).1, (cut w).2)
  | some (Sum.inl x) :: w => (some x :: (cut w).1, (cut w).2)
  | some (Sum.inr y) :: w => ([],(y,(cut w).1)::(cut w).2)

theorem cut_low (u : LowerWord X) (w : LowerWord (X ⊕ Y)) :
    cut (u.map low ++ w) = (u ++ (cut w).1, (cut w).2) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases a
    · change cut (none :: (u.map low ++ w)) = _
      rw [cut, ih]
      rfl
    · rename_i x
      change cut (some (.inl x) :: (u.map low ++ w)) = _
      rw [cut, ih]
      rfl

theorem cut_merge (w : LowerWord X) (p : List (Y × LowerWord X)) :
    cut (merge w p) = (w,p) := by
  induction p generalizing w with
  | nil =>
    rw [merge, ← List.append_nil (w.map _), cut_low, cut, List.append_nil]
  | cons z p ih =>
    rcases z with ⟨y,u⟩
    rw [merge, cut_low]
    simp [top, cut, ih]

theorem merge_low (a : Option X) (w : LowerWord X) (p : List (Y × LowerWord X)) :
    merge (a :: w) p = low a :: merge w p := by
  cases p <;> simp [merge]

theorem merge_cut (w : LowerWord (X ⊕ Y)) : merge (cut w).1 (cut w).2 = w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with (_ | (x | y))
    · rw [cut, merge_low, ih]
      rfl
    · rw [cut, merge_low, ih]
      rfl
    · rw [cut, merge, ih]
      rfl

def mergeEquiv (X Y : Type) :
    LowerWord X × List (Y × LowerWord X) ≃ LowerWord (X ⊕ Y) where
  toFun := fun z => merge z.1 z.2
  invFun := cut
  left_inv := fun z => cut_merge z.1 z.2
  right_inv := merge_cut

def tupleEquiv (X Y : Type) : Chunks X Y ≃
    LowerWord X × (Σ n, Fin n → Y × LowerWord X) where
  toFun := fun z => (z.2.2 0, ⟨z.1, fun i => (z.2.1 i, z.2.2 i.succ)⟩)
  invFun := fun z => ⟨z.2.1, fun i => (z.2.2 i).1,
    Fin.cons z.1 (fun i => (z.2.2 i).2)⟩
  left_inv := by
    rintro ⟨n,y,u⟩
    exact congrArg (fun w => (⟨n,y,w⟩ : Chunks X Y)) (Fin.cons_self_tail u)
  right_inv := by
    rintro ⟨a,n,z⟩
    simp

def chunkEquiv (X Y : Type) : Chunks X Y ≃ LowerWord (X ⊕ Y) :=
  (tupleEquiv X Y).trans (((Equiv.refl _).prodCongr List.equivSigmaTuple.symm).trans
    (mergeEquiv X Y))

def assemble {n : ℕ} (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) : LowerWord (X ⊕ Y) :=
  merge (u 0) (List.ofFn fun i => (y i, u i.succ))

theorem chunkEquiv_apply {n : ℕ} (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) :
    chunkEquiv X Y ⟨n,y,u⟩ = assemble y u := rfl

theorem assemble_zero (y : Fin 0 → Y) (u : Fin 1 → LowerWord X) :
    assemble y u = (u 0).map low := by
  simp [assemble, merge]

theorem assemble_succ {n : ℕ} (y : Fin (n+1) → Y) (u : Fin (n+2) → LowerWord X) :
    assemble y u = (u 0).map low ++ top (y 0) ::
      assemble (fun i : Fin n => y i.succ) (fun i => u i.succ) := by
  unfold assemble
  rw [List.ofFn_succ, merge]

end LiouvilleProblem.Tensor
