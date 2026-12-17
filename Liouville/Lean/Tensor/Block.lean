import Tensor.Factor
import Tensor.Sums

/-! A word separated by a new category acts on the old space and one new
tensor factor. Each lower interval occupies a single new-factor direction. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

variable {X Y A V : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup V] [Module F V] {n : ℕ}

def tensor (a : Aut A) (b : Aut V) : Aut (A ⊗[F] V) := TensorProduct.congr a b

@[simp] theorem tensor_tmul (a : Aut A) (b : Aut V) (x : A) (y : V) :
    tensor a b (x ⊗ₜ[F] y) = a x ⊗ₜ[F] b y := by simp [tensor]

@[simp] theorem tensor_one : tensor (1 : Aut A) (1 : Aut V) = 1 := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tensor_mul (a b : Aut A) (c d : Aut V) :
    tensor (a*b) (c*d) = tensor a c * tensor b d := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem products_tail {G : Type} [Group G] (w : Fin (n+1) → G) (i : Fin (n+1)) :
    products w i.succ = w 0 * products (fun j : Fin n => w j.succ) i := by
  unfold products
  rw [List.ofFn_succ, Fin.val_succ, List.take_succ_cons, List.prod_cons]

theorem products_tensor (a : Fin n → Aut A) (b : Fin n → Aut V) (i : Fin (n+1)) :
    products (fun j => tensor (a j) (b j)) i = tensor (products a i) (products b i) := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    simp [hi]
  | succ n ih =>
    refine Fin.cases (by simp) ?_ i
    intro j
    rw [products_tail, products_tail a, products_tail b, ih, tensor_mul]

theorem motion_tensor (a : X → Aut A) (b : X → Aut V) (w : LowerWord X) :
    motion (fun x => tensor (a x) (b x)) w = tensor (motion a w) (motion b w) := by
  induction w with
  | nil => simp [motion]
  | cons x w ih =>
    cases x
    · exact ih
    · simp only [motion, ih, tensor_mul]

variable (g : X → Aut A) (h : Y → Aut A) (k : Y → Aut V) (a : A) (v : V)

def lift : (X ⊕ Y) → Aut (A ⊗[F] V)
  | Sum.inl x => tensor (g x) 1
  | Sum.inr y => tensor (h y) (k y)

theorem lift_space_low (u : LowerWord X) :
    space (lift g h k) (a ⊗ₜ[F] v) (u.map low) = (space g a u).map (addColumn A v) :=
  (map_space g (lift g h k) a Sum.inl (addColumn A v)
    (by intro x z; simp [lift]) u).symm

theorem lift_motion_low (u : LowerWord X) :
    motion (lift g h k) (u.map low) = tensor (motion g u) 1 := by
  induction u with
  | nil => simp [motion]
  | cons x u ih =>
    cases x with
    | none => exact ih
    | some x =>
      change tensor (g x) 1 * motion (lift g h k) (u.map low) = tensor (g x * motion g u) 1
      rw [ih, ← tensor_mul, one_mul]

/-- Old-factor transformation accumulated at the start of interval i. -/
def past (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) (i : Fin (n+1)) : Aut A :=
  products (fun j : Fin n => motion g (u j.castSucc) * h (y j)) i

@[simp] theorem past_zero (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) :
    past g h y u 0 = 1 := products_zero _

theorem past_tail (y : Fin (n+1) → Y) (u : Fin (n+2) → LowerWord X) (i : Fin (n+1)) :
    past g h y u i.succ = motion g (u 0) * h (y 0) *
      past g h (fun j : Fin n => y j.succ) (fun j => u j.succ) i := by
  unfold past
  rw [products_tail]
  rfl

/-- Universal property of the interval decomposition of the span. -/
theorem lift_space_le (y : Fin n → Y) (u : Fin (n+1) → LowerWord X)
    (B : Submodule F (A ⊗[F] V)) :
    space (lift g h k) (a ⊗ₜ[F] v) (assemble y u) ≤ B ↔
    ∀ i, ∀ x ∈ space g a (u i),
      past g h y u i x ⊗ₜ[F] products (fun j => k (y j)) i v ∈ B := by
  induction n generalizing B with
  | zero =>
    rw [assemble_zero, lift_space_low, Submodule.map_le_iff_le_comap]
    constructor
    · intro h i x hx
      have hi : i = 0 := by omega
      subst i
      simpa using (show x ⊗ₜ[F] v ∈ B from h hx)
    · intro h x hx
      simpa [Submodule.mem_comap] using h 0 x hx
  | succ n ih =>
    rw [assemble_succ, space_append, lift_space_low, lift_motion_low]
    simp only [top, space, lift, ← map_mul, ← tensor_mul, one_mul]
    rw [sup_le_iff, Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap, ih]
    simp only [IsConcreteLE.le_iff, Submodule.mem_comap, addColumn_apply]
    constructor
    · rintro ⟨h₀,h₁⟩ i
      refine Fin.cases ?_ ?_ i
      · simpa using h₀
      · intro j x hx
        rw [past_tail, products_tail]
        exact h₁ j x hx
    · intro hy
      refine ⟨?_, ?_⟩
      · simpa using hy 0
      · intro i x hx
        have hh := hy i.succ x hx
        rw [past_tail, products_tail] at hh
        exact hh

theorem lift_member (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) (i : Fin (n+1))
    (x : A) (hx : x ∈ space g a (u i)) :
    past g h y u i x ⊗ₜ[F] products (fun j => k (y j)) i v ∈
      space (lift g h k) (a ⊗ₜ[F] v) (assemble y u) :=
  (lift_space_le g h k a v y u _).mp le_rfl i x hx

theorem lift_upper [FiniteDimensional F A] [FiniteDimensional F V]
    (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) :
    size (lift g h k) (a ⊗ₜ[F] v) (assemble y u) ≤
      finrank F A * finrank F (columns (trajectory k v y)) := by
  let W := columns (trajectory k v y)
  let f := TensorProduct.map (LinearMap.id : A →ₗ[F] A) W.subtype
  have hc : space (lift g h k) (a ⊗ₜ[F] v) (assemble y u) ≤ LinearMap.range f := by
    apply (lift_space_le g h k a v y u _).mpr
    intro i x _
    have hi : products (fun j => k (y j)) i v ∈ W :=
      Submodule.subset_span (Set.mem_range_self i)
    exact ⟨past g h y u i x ⊗ₜ[F] (⟨_,hi⟩ : W), by simp [f]⟩
  refine (Submodule.finrank_mono hc).trans ((LinearMap.finrank_range_le f).trans ?_)
  exact (Module.finrank_tensorProduct (R := F) (S := F) (M := A) (M' := ↥W)).le

end LiouvilleProblem.Tensor
