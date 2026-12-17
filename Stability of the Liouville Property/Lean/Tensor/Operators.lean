import Tensor.Plan
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Local actions on tensor factors and products over recorded letters. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Classical

variable {X A E V : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

theorem tmul_ne [FiniteDimensional F A] {x : A} {v : V} (hx : x ≠ 0) (hv : v ≠ 0) :
    x ⊗ₜ[F] v ≠ 0 := by
  obtain ⟨f,hf⟩ := exists_functional_ne hx
  intro h
  have he := congrArg (slice V f) h
  rw [slice_tmul, map_zero] at he
  exact smul_ne_zero hf hv he

theorem addColumn_injective [FiniteDimensional F A] {v : V} (hv : v ≠ 0) :
    Function.Injective (addColumn A v) := by
  intro x y he
  by_contra h
  exact tmul_ne (sub_ne_zero.mpr h) hv (by rw [TensorProduct.sub_tmul]; exact sub_eq_zero.mpr he)

theorem tensor_inv (g : Aut A) (h : Aut V) : tensor g⁻¹ h⁻¹ = (tensor g h)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← tensor_mul, inv_mul_cancel, inv_mul_cancel, tensor_one]

theorem tensor_list (g : X → Aut A) (h : X → Aut V) (u : List X) :
    (u.map (fun x => tensor (g x) (h x))).prod =
      tensor (u.map g).prod (u.map h).prod := by
  induction u with
  | nil => simp
  | cons x u ih => simp only [List.map_cons, List.prod_cons, ih, tensor_mul]

theorem assoc_move (a : Aut A) (b : Aut E) (c : Aut V) (x : (A ⊗[F] E) ⊗[F] V) :
    TensorProduct.assoc F A E V (tensor (tensor a b) c x) =
      tensor a (tensor b c) (TensorProduct.assoc F A E V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul y z =>
    induction y using TensorProduct.inductionOn with
    | tmul w v => simp
    | add y y' hy hy' => simp only [TensorProduct.add_tmul, map_add, hy,hy']
  | add x y hx hy => simp only [map_add, hx, hy]

theorem pivot_map (r : Rates X) (g : X → Aut A) (h : X → Aut V) (x : A)
    (f : A →ₗ[F] V) (hf : Function.Injective f) (hg : ∀ i z, f (g i z) = h i (f z)) (s : ℝ) :
    r.pivot g x s = r.pivot h (f x) s := by
  apply tsum_congr
  intro u
  have he := map_survives g h x id f hf hg u
  simp only [Option.map_id_fun,List.map_id] at he
  rw [he]

def word (read : X → List E) (g : E → Aut V) (x : X) : Aut V := ((read x).map g).prod

omit [AddCommGroup E] [Module F E] in
theorem word_congr {read : X → List E} {f g : E → Aut V} {x : X}
    (he : ∀ a ∈ read x, f a = g a) : word read f x = word read g x :=
  congrArg List.prod (List.map_congr_left he)

variable {C : ℕ → Alphabet} {B : Alphabet} {c : ℕ}

def dispatch (h : C c = B) (d : X) (f : Key B → X) (a : Letter C) : X :=
  if hz : ∃ z, key h z = a then f hz.choose else d

@[simp] theorem dispatch_key (h : C c = B) (d : X) (f : Key B → X) (z : Key B) :
    dispatch h d f (key h z) = f z := by
  unfold dispatch
  split
  next hz => rw [key_inj h hz.choose_spec]
  next hn => exact (hn ⟨z,rfl⟩).elim

theorem dispatch_off (h : C c = B) (d : X) (f : Key B → X) {a : Letter C}
    (ha : a.1 ≠ c) : dispatch h d f a = d := by
  unfold dispatch
  split
  next hz =>
    obtain ⟨z,rfl⟩ := hz
    exact (ha (key_category _ _)).elim
  · rfl

theorem dispatch_inv {H : Type} [Group H] (h : C c = B) (f : Key B → H)
    (hf : ∀ z, f (z.1,!z.2) = (f z)⁻¹) (a : Letter C) :
    dispatch h 1 f (reverse a) = (dispatch h 1 f a)⁻¹ := by
  by_cases ha : a.1 = c
  · obtain ⟨z,rfl⟩ := key_exists h a ha
    rw [key_reverse,dispatch_key,dispatch_key,hf]
  · rw [dispatch_off _ _ _ ha,dispatch_off _ _ _ (show (reverse a).1 ≠ c from ha),inv_one]

theorem prod_trivial {H : Type} [Monoid H] (f : Letter C → H) (u : List (Letter C))
    (hu : high c u = []) (h : ∀ a, a.1 < c → f a = 1) : (u.map f).prod = 1 := by
  have he : u.map f = u.map (fun _ => (1:H)) :=
    List.map_congr_left fun _ ha => h _ ((depth_mem ha).trans_le ((high_nil _ _).mp hu))
  rw [he]
  simp

theorem prod_single {H : Type} [Monoid H] (f : Letter C → H) (u : List (Letter C))
    {a : Letter C} (hu : high c u = [a]) (h : ∀ b, b.1 < c → f b = 1) :
    (u.map f).prod = f a := by
  obtain ⟨l,w,rfl,hl,hw⟩ := high_decompose hu
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
    prod_trivial f l hl h, prod_trivial f w hw h, one_mul, mul_one]

theorem sum_trivial {H : Type} [AddMonoid H] (f : Letter C → H) (u : List (Letter C))
    (hu : high c u = []) (h : ∀ a, a.1 < c → f a = 0) : (u.map f).sum = 0 := by
  have he : u.map f = u.map (fun _ => (0:H)) :=
    List.map_congr_left fun _ ha => h _ ((depth_mem ha).trans_le ((high_nil _ _).mp hu))
  rw [he]
  simp

theorem sum_single {H : Type} [AddMonoid H] (f : Letter C → H) (u : List (Letter C))
    {a : Letter C} (hu : high c u = [a]) (h : ∀ b, b.1 < c → f b = 0) :
    (u.map f).sum = f a := by
  obtain ⟨l,w,rfl,hl,hw⟩ := high_decompose hu
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    sum_trivial f l hl h, sum_trivial f w hw h, zero_add, add_zero]

end LiouvilleProblem.Tensor
