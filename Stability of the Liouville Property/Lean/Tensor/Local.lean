import Tensor.Operators

/-! The linear labels seen on one completed tensor factor. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Classical

variable {H : Type} [Group H]

def signed (b : Bool) (x : H) : H := if b then x else x⁻¹

theorem signed_inv (b : Bool) (x : H) : signed (!b) x = (signed b x)⁻¹ := by
  cases b <;> simp [signed]

theorem signed_inj (b : Bool) : Function.Injective (signed (H := H) b) := by
  cases b
  · exact inv_injective
  · exact Function.injective_id

theorem shift_list {G X : Type} [AddCommGroup G] (f : X → G) (u : List X) :
    (u.map (shift ∘ f)).prod = shift (u.map f).sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih,shift_add]

namespace Plan
variable (p : Plan) (i : ℕ)

instance m_ne : NeZero (p.m i) := ⟨(p.m_pos i).ne'⟩

abbrev V := (p.t i).V
abbrev G := TorusGroup (p.m i)
abbrev W := p.G i → F
abbrev E := p.V i ⊗[F] p.W i
abbrev J := Fin (p.j i + 1)
abbrev Table := p.J i → Aut (p.E i)
abbrev TestKey := ((p.t (i+1)).A × p.J i) × Bool

def e : p.E i := (p.t i).v ⊗ₜ[F] basisVec (0 : p.G i)

theorem e_ne : p.e i ≠ 0 := tmul_ne (p.t i).v_ne (basisVec_ne _)

theorem finrank_E : finrank F (p.E i) = finrank F (p.V i) * p.m i ^ 3 := by
  have hw : finrank F (p.W i) = p.m i ^ 3 := by
    simp [W,G,TorusGroup,ZMod.card]
  rw [← hw]
  exact Module.finrank_tensorProduct (R := F) (S := F) (M := p.V i) (M' := p.W i)

theorem oldDim_succ :
    oldDim p.t p.m (i+1) = oldDim p.t p.m i * finrank F (p.E i) := by
  rw [finrank_E]
  exact Finset.prod_range_succ _ _

def testKey : p.TestKey i → Letter p.C := key (p.C_test i)

def padKey : (p.τ i).A × Bool → Letter p.C := key (p.C_pad i)

@[simp] theorem testKey_cat (z : p.TestKey i) : (p.testKey i z).1 = 2*i+1 :=
  key_category _ _

@[simp] theorem padKey_cat (z : (p.τ i).A × Bool) : (p.padKey i z).1 = 2*i :=
  key_category _ _

def testAt : ∀ j : ℕ, Letter p.C → Aut (p.V j)
  | 0 => fun _ => 1
  | j+1 => dispatch (p.C_test j) 1 (fun z => (p.t (j+1)).g z.1.1)

def walkAt (a : Letter p.C) : Fin 3 → ℤ :=
  dispatch (p.C_pad i) 0 (p.τ i).jump a

def padAt (a : Letter p.C) : p.G i := reduce (p.m i) (p.walkAt i a)

def tableAt (T : p.Table i) : Letter p.C → Aut (p.E i) :=
  dispatch (p.C_test i) 1 (fun z => signed z.2 (T z.1.2))

def baseAt (a : Letter p.C) : Aut (p.E i) := tensor (p.testAt i a) (shift (p.padAt i a))

def fullAt (T : p.Table i) (a : Letter p.C) : Aut (p.E i) :=
  p.baseAt i a * p.tableAt i T a

theorem testAt_off (a : Letter p.C) (ha : a.1 ≠ 2*i+1) : p.testAt (i+1) a = 1 := by
  rw [testAt]
  exact dispatch_off _ _ _ ha

theorem testAt_key (z : p.TestKey i) :
    p.testAt (i+1) (p.testKey i z) = (p.t (i+1)).g z.1.1 := by
  erw [testAt,testKey,dispatch_key]

theorem testAt_inv (a : Letter p.C) : p.testAt i (reverse a) = (p.testAt i a)⁻¹ := by
  cases i with
  | zero => simp [testAt]
  | succ i =>
    rw [testAt]
    apply dispatch_inv
    intro z
    exact eq_inv_iff_mul_eq_one.mpr ((p.t (i+1)).sq _)

theorem walkAt_off (a : Letter p.C) (ha : a.1 ≠ 2*i) : p.walkAt i a = 0 :=
  dispatch_off _ _ _ ha

theorem walkAt_key (z : (p.τ i).A × Bool) : p.walkAt i (p.padKey i z) = (p.τ i).jump z :=
  dispatch_key _ _ _ _

theorem walkAt_neg (a : Letter p.C) : p.walkAt i (reverse a) = -p.walkAt i a := by
  by_cases ha : a.1 = 2*i
  · obtain ⟨z,rfl⟩ := key_exists (p.C_pad i) a ha
    erw [key_reverse,walkAt,walkAt,dispatch_key,dispatch_key]
    exact (p.τ i).inverse _ _
  · rw [walkAt_off _ _ _ ha,walkAt_off _ _ _ (show (reverse a).1 ≠ 2*i from ha),neg_zero]

theorem walkAt_bound (a : Letter p.C) (j : Fin 3) :
    |p.walkAt i a j| ≤ ((p.τ i).P : ℤ) := by
  by_cases ha : a.1 = 2*i
  · obtain ⟨z,rfl⟩ := key_exists (p.C_pad i) a ha
    erw [walkAt,dispatch_key]
    exact (p.τ i).bounded _ _
  · rw [walkAt_off _ _ _ ha]
    simp

theorem padAt_off (a : Letter p.C) (ha : a.1 ≠ 2*i) : p.padAt i a = 0 := by
  rw [padAt, walkAt_off _ _ _ ha]
  funext j
  simp [reduce]

theorem padAt_key (z : (p.τ i).A × Bool) :
    p.padAt i (p.padKey i z) = (p.τ i).jumpMod (p.m i) z := by
  rw [padAt, walkAt_key]
  rfl

theorem padAt_neg (a : Letter p.C) : p.padAt i (reverse a) = -p.padAt i a := by
  rw [padAt,padAt,walkAt_neg]
  funext j
  simp [reduce]

theorem tableAt_off (T : p.Table i) (a : Letter p.C) (ha : a.1 ≠ 2*i+1) :
    p.tableAt i T a = 1 := dispatch_off _ _ _ ha

theorem tableAt_key (T : p.Table i) (z : p.TestKey i) :
    p.tableAt i T (p.testKey i z) = signed z.2 (T z.1.2) :=
  dispatch_key _ _ _ _

theorem tableAt_inv (T : p.Table i) (a : Letter p.C) :
    p.tableAt i T (reverse a) = (p.tableAt i T a)⁻¹ :=
  dispatch_inv _ _ (fun _ => signed_inv _ _) _

theorem baseAt_off (a : Letter p.C) (ha : a.1 ≠ 2*i) (hb : a.1+1 ≠ 2*i) : p.baseAt i a = 1 := by
  have ht : p.testAt i a = 1 := by
    cases i with
    | zero => rfl
    | succ i => exact p.testAt_off _ a (by omega)
  rw [baseAt, ht, padAt_off _ _ _ ha, shift_zero, tensor_one]

theorem baseAt_inv (a : Letter p.C) : p.baseAt i (reverse a) = (p.baseAt i a)⁻¹ := by
  rw [baseAt,baseAt,testAt_inv,padAt_neg,shift_neg,tensor_inv]

theorem fullAt_off (T : p.Table i) (a : Letter p.C) (ha : a.1 ≠ 2*i+1) :
    p.fullAt i T a = p.baseAt i a := by
  rw [fullAt,tableAt_off _ _ _ _ ha,mul_one]

theorem fullAt_later (T : p.Table i) (a : Letter p.C) (ha : a.1+1 < 2*i) :
    p.fullAt i T a = 1 := by
  rw [fullAt_off _ _ _ _ (by omega),baseAt_off _ _ _ (by omega) (by omega)]

theorem fullAt_inv (T : p.Table i) (a : Letter p.C) :
    p.fullAt i T (reverse a) = (p.fullAt i T a)⁻¹ := by
  rw [fullAt, fullAt, baseAt_inv, tableAt_inv, mul_inv_rev]
  by_cases ha : a.1 = 2*i+1
  · rw [baseAt_off _ _ _ (by omega) (by omega),inv_one,one_mul,mul_one]
  · rw [tableAt_off _ _ _ _ ha,inv_one,one_mul,mul_one]

end Plan
end LiouvilleProblem.Tensor
