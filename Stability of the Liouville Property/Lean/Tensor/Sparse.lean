import Tensor.Infinite

/-! Count all labels on words of bounded length without any knowledge of
the last torus size. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Classical

theorem card_aut_le (U : Type) [AddCommGroup U] [Module F U] [FiniteDimensional F U] :
    Nat.card (Aut U) ≤ opBound (finrank F U) := by
  let _ : Finite U := Module.finite_of_finite F
  have h : Nat.card (Aut U) ≤ Nat.card (U → U) := by
    apply Nat.card_le_card_of_injective (fun g : Aut U => (g : U → U))
    intro g h he
    ext x
    exact congrFun he x
  rw [Nat.card_fun,vector_card U] at h
  exact h

def shortInt (n : ℕ) (x : ℤ) (h : |x| ≤ (n:ℤ)) : Fin (2*n+1) :=
  ⟨(x+n).toNat,by rw [abs_le] at h; omega⟩

theorem shortInt_inj {n : ℕ} {x y : ℤ} {hx : |x| ≤ (n:ℤ)} {hy : |y| ≤ (n:ℤ)}
    (he : shortInt n x hx = shortInt n y hy) : x = y := by
  have h : (x+n).toNat = (y+n).toNat := congrArg Fin.val he
  rw [abs_le] at hx hy
  omega

theorem finite_values {U Z Y : Type} [Finite Z] [One Y] (f : U → Z) (g : U → Y)
    (h : ∀ x y, f x = f y → g x = g y) :
    ∃ S : Finset Y, S.card ≤ Nat.card Z ∧ ∀ x, g x ∈ S := by
  let _ := Fintype.ofFinite Z
  let v : Z → Y := fun z => if hz : ∃ x, f x = z then g hz.choose else 1
  refine ⟨Finset.univ.image v,Finset.card_image_le.trans (by simp [Nat.card_eq_fintype_card]),?_⟩
  intro x
  refine Finset.mem_image.mpr ⟨f x,Finset.mem_univ _,?_⟩
  unfold v
  split
  next hx => exact h _ _ hx.choose_spec
  next hn => exact (hn ⟨x,rfl⟩).elim

namespace Plan
variable (p : Plan) (T : p.Tables) (i : ℕ)

def travel (u : List (Letter p.C)) : Fin 3 → ℤ := (u.map (p.walkAt i)).sum

theorem travel_bound (u : List (Letter p.C)) (j : Fin 3) :
    |p.travel i u j| ≤ ((u.length * (p.τ i).P : ℕ) : ℤ) := by
  induction u with
  | nil => simp [travel]
  | cons a u ih =>
    change |p.walkAt i a j + p.travel i u j| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add (p.walkAt_bound i a j) ih).trans ?_)
    rw [List.length_cons,Nat.succ_mul]
    push_cast
    exact le_of_eq (add_comm _ _)

theorem net_travel (u : List (Letter p.C)) :
    (u.map (p.padAt i)).sum = reduce (p.m i) (p.travel i u) := by
  induction u with
  | nil =>
    funext j
    simp [travel,reduce]
  | cons a u ih =>
    rw [List.map_cons, List.sum_cons, ih]
    funext j
    simp [padAt,travel,reduce]

theorem base_product (u : List (Letter p.C)) :
    (u.map (p.baseAt i)).prod =
      tensor (u.map (p.testAt i)).prod (shift (reduce (p.m i) (p.travel i u))) := by
  unfold baseAt
  rw [tensor_list,← net_travel, ← shift_list]
  rfl

theorem completed_product (u : List (Letter p.C)) (hu : high (2*i+1) u = []) :
    (u.map (p.act T (i+1))).prod = tensor (u.map (p.act T i)).prod
      (tensor (u.map (p.testAt i)).prod (shift (reduce (p.m i) (p.travel i u)))) := by
  change (u.map (fun a => tensor (p.act T i a) (p.fullAt i (T i) a))).prod = _
  rw [tensor_list,fullAt_below _ _ _ _ hu,base_product]

theorem later_product (u : List (Letter p.C)) (hu : high (2*i+1) u = [])
    (n : ℕ) (hn : i+1 ≤ n) :
    (u.map (p.act T (n+1))).prod =
      tensor (u.map (p.act T n)).prod (1 : Aut (p.E n)) := by
  change (u.map (fun a => tensor (p.act T n a) (p.fullAt n (T n) a))).prod = _
  rw [tensor_list]
  have h := prod_trivial (p.fullAt n (T n)) u hu (fun a ha => p.fullAt_later n (T n) a (by omega))
  rw [h]

theorem product_agree (u w : List (Letter p.C)) (hu : high (2*i+1) u = [])
    (hw : high (2*i+1) w = [])
    (ha : (u.map (p.act T i)).prod = (w.map (p.act T i)).prod)
    (ht : (u.map (p.testAt i)).prod = (w.map (p.testAt i)).prod)
    (hv : p.travel i u = p.travel i w) :
    (u.map (p.label T)).prod = (w.map (p.label T)).prod := by
  have eu := eventAut_prod (W := p.Space) (fun a n => p.act T n a) u
  have ew := eventAut_prod (W := p.Space) (fun a n => p.act T n a) w
  refine eu.symm.trans (Eq.trans ?_ ew)
  apply eventAut_congr_from (i+1)
  intro n hn
  change (u.map (p.act T n)).prod = (w.map (p.act T n)).prod
  induction n,hn using Nat.le_induction with
  | base =>
    rw [p.completed_product T i u hu, p.completed_product T i w hw, ha, ht, hv]
  | succ n hn ih =>
    rw [p.later_product T i u hu n hn,p.later_product T i w hw n hn,ih]

abbrev Code := (Aut (p.Space i) × Aut (p.V i)) × (Fin 3 → Fin (2*(p.d.N i)^2+1))

attribute [local instance] finite_aut

theorem code_card : Nat.card (p.Code i) ≤ p.d.N i * (2*(p.d.N i)^2+1)^3 := by
  have h := Nat.mul_le_mul (card_aut_le (p.Space i)) (card_aut_le (p.V i))
  rw [p.dim_space i] at h
  have h₁ := h.trans (p.sparse_ops i)
  unfold Code
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact Nat.mul_le_mul_right _ h₁

abbrev ShortWord := {u : List (Letter p.C) // u.length ≤ p.d.N i ∧ high (2*i+1) u = []}

theorem short_bound (u : p.ShortWord i) (j : Fin 3) :
    |p.travel i u.val j| ≤ (((p.d.N i)^2 : ℕ) : ℤ) := by
  refine (p.travel_bound i u.val j).trans ?_
  rw [sq]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul u.property.1 (p.sparse_walk i))

def code (u : p.ShortWord i) : p.Code i :=
  (((u.val.map (p.act T i)).prod,(u.val.map (p.testAt i)).prod),
    fun j => shortInt _ _ (p.short_bound i u j))

theorem labels_small : smallLabels p.d (p.label T) := by
  intro i
  let f := p.code T i
  let g := fun u : p.ShortWord i => (u.val.map (p.label T)).prod
  have he (u w : p.ShortWord i) (h : f u = f w) : g u = g w := by
    have ha := congrArg Prod.fst h
    apply p.product_agree T i u.val w.val u.property.2 w.property.2
    · exact congrArg Prod.fst ha
    · exact congrArg Prod.snd ha
    · funext j
      exact shortInt_inj (hx := p.short_bound i u j) (hy := p.short_bound i w j) (congrFun (congrArg Prod.snd h) j)
  obtain ⟨S,hs,hm⟩ := finite_values f g he
  exact ⟨S, hs.trans (p.code_card i),fun u hn hu => hm ⟨u,hn,hu⟩⟩

end Plan
end LiouvilleProblem.Tensor
