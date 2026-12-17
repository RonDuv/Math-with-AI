import Occupation10.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Finite products, factorization along a subgroup and finite-index transfer. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset
noncomputable section
namespace Occupation10.Structural
variable {G : Type} [Group G]

/-- Match the classical instance in statements quantified over the whole carrier. -/
scoped instance (priority := high) subgroupDecidableEq (H : Subgroup G) :
    DecidableEq H := fun _ _ => Classical.propDecidable _

def Spans (S : Finset G) : Prop := ∀ g : G, ∃ n : ℕ, g ∈ S ^ n

def Gen (G : Type) [Group G] : Prop := ∃ S : Finset G, Spans S

def Symm (A : Finset G) : Prop := ∀ x ∈ A, x⁻¹ ∈ A

def Slow (G : Type) [Group G] : Prop :=
  ∀ S : Finset G, ∃ C : ℕ, ∀ n : ℕ, (S ^ n).card ≤ C * (n + 1) ^ 2

def inside (H : Subgroup G) (A : Finset G) : Finset H :=
  A.preimage H.subtype H.subtype_injective.injOn

@[simp] theorem mem_inside {H : Subgroup G} {A : Finset G} {x : H} :
    x ∈ inside H A ↔ (x : G) ∈ A := mem_preimage

theorem pack {α β γ : Type} (A : Finset α) (B : Finset β) (C : Finset γ) (f : α → β → γ)
    (hm : ∀ a ∈ A, ∀ b ∈ B, f a b ∈ C)
    (hi : ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, f a b = f a' b' → a = a' ∧ b = b') :
    A.card * B.card ≤ C.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p ↦ f p.1 p.2) ?_ ?_
  · rintro ⟨a,b⟩ hab
    exact hm a (mem_product.mp hab).1 b (mem_product.mp hab).2
  · rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' he
    obtain ⟨rfl,rfl⟩ := hi a (mem_product.mp hab).1 b (mem_product.mp hab).2
      a' (mem_product.mp hab').1 b' (mem_product.mp hab').2 he
    rfl

theorem mulpow {S : Finset G} {x y : G} {a b : ℕ} (hx : x ∈ S ^ a) (hy : y ∈ S ^ b) :
    x * y ∈ S ^ (a+b) := by
  rw [pow_add]
  exact mul_mem_mul hx hy

theorem symm_pow {S : Finset G} (hs : Symm S) (n : ℕ) : Symm (S ^ n) := by
  induction n with
  | zero => simp [Symm]
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
    rw [mul_inv_rev,pow_succ']
    exact mul_mem_mul (hs z hz) (ih y hy)

theorem pow_inside {H : Subgroup G} {A : Finset G} {n : ℕ} {x : H}
    (hx : x ∈ (inside H A)^n) : (x : G) ∈ A^n := by
  have h : (inside H A).image H.subtype ⊆ A := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
    exact mem_inside.mp ha
  apply pow_subset_pow_left h
  rw [← image_pow]
  exact mem_image_of_mem _ hx

theorem lift_power (H : Subgroup G) (A : Finset G) (d n : ℕ) :
    ((inside H (A ^ d)) ^ n).card ≤ (A ^ (d*n)).card := by
  rw [pow_mul]
  exact card_le_card_of_injOn H.subtype (fun _ hx => pow_inside hx) H.subtype_injective.injOn

theorem factor_bound {Q : Type} [DecidableEq Q] (H : Subgroup G) (A : Finset G) (ha : Symm A)
    (f : G → Q) (hf : ∀ x y, f x = f y → x⁻¹ * y ∈ H) :
    A.card ≤ (A.image f).card * (inside H (A^2)).card := by
  let r (q : Q) : G :=
    if h : ∃ x ∈ A, f x = q then Classical.choose h else 1
  rw [← card_product]
  refine card_le_card_of_surjOn (fun p ↦ r p.1 * (p.2 : G)) ?_
  intro x hx
  have h : ∃ y ∈ A, f y = f x := ⟨x,hx,rfl⟩
  have hr : r (f x) ∈ A ∧ f (r (f x)) = f x := by
    dsimp [r]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  let b : H := ⟨(r (f x))⁻¹ * x, hf _ _ hr.2⟩
  refine ⟨(f x,b),mem_product.mpr ⟨mem_image_of_mem _ hx,mem_inside.mpr ?_⟩,?_⟩
  · rw [sq]
    exact mul_mem_mul (ha _ hr.1) hx
  · exact mul_inv_cancel_left _ _

theorem list_power (S : Finset G) (w : List G) (hw : ∀ a ∈ w, a ∈ S) :
    w.prod ∈ S ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact mul_mem_mul (hw a (by simp)) (ih fun b hb => hw b (by simp [hb]))

theorem word_gen {ℓ : G → ℕ} (hw : WordLength ℓ) : Gen G := by
  obtain ⟨S,_,hS⟩ := hw
  refine ⟨S,fun x ↦ ?_⟩
  obtain ⟨w,hw,rfl,_⟩ := (hS x).1
  exact ⟨_, list_power S w hw⟩

theorem slow_small {ℓ : G → ℕ} (hw : WordLength ℓ) (hs : Slow G) : SmallBalls ℓ := by
  obtain ⟨S,_,hS⟩ := hw
  obtain ⟨C,hC⟩ := hs (insert 1 S)
  refine ⟨4*C,fun r hr ↦ ⟨(insert 1 S)^r,?_,?_⟩⟩
  · intro x hx
    obtain ⟨w,hw,hp,hl⟩ := (hS x).1
    rw [← hp]
    exact pow_subset_pow (subset_insert _ _) (mem_insert_self _ _) (hl.trans_le hx)
      (list_power S w hw)
  · refine (hC r).trans ?_
    calc C * (r+1)^2 ≤ C * (2*r)^2 := by gcongr; omega
         _ = 4*C*r^2 := by ring

theorem reps (H : Subgroup G) [H.FiniteIndex] :
    ∃ R : Finset G, 1 ∈ R ∧ ∀ x : G, ∃ r ∈ R, r⁻¹ * x ∈ H := by
  let _ := Fintype.ofFinite (G ⧸ H)
  refine ⟨insert 1 (univ.image (fun q : G ⧸ H => q.out)),mem_insert_self _ _,fun x ↦ ?_⟩
  let q : G ⧸ H := QuotientGroup.mk x
  exact ⟨q.out,mem_insert_of_mem (mem_image_of_mem _ (mem_univ q)),
    QuotientGroup.eq.mp q.out_eq⟩

theorem coset_decomp (H : Subgroup G) [H.FiniteIndex] (S : Finset G) :
    ∃ (R : Finset G) (B : Finset H), (∀ x : H, (x : G) ∈ R → x ∈ B) ∧
      ∀ n : ℕ, ∀ x ∈ S ^ n, ∃ r ∈ R, ∃ b ∈ B ^ n, r * (b : G) = x := by
  obtain ⟨R,h1,hR⟩ := reps H
  let B := inside H (R ∪ R⁻¹ * (S * R))
  refine ⟨R,B,fun _ hr => mem_inside.mpr (mem_union_left _ hr),?_⟩
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [pow_zero,mem_one] at hx
    exact ⟨1,h1,1,by simp,by simp [hx]⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ'] at hx
    obtain ⟨s,hs,y,hy,rfl⟩ := mem_mul.mp hx
    obtain ⟨r,hr,b,hb,rfl⟩ := ih y hy
    obtain ⟨t,ht,hm⟩ := hR (s*r)
    let c : H := ⟨t⁻¹*(s*r),hm⟩
    have hc : c ∈ B := mem_inside.mpr (mem_union_right _ (mul_mem_mul
      (mem_inv.mpr ⟨_,ht,rfl⟩) (mul_mem_mul hs hr)))
    refine ⟨t,ht,c*b,by rw [pow_succ']; exact mul_mem_mul hc hb,?_⟩
    change t * (t⁻¹ * (s*r) * (b:G)) = _
    group

theorem gen_index {H : Subgroup G} [H.FiniteIndex] (hg : Gen G) : Gen H := by
  obtain ⟨S,hS⟩ := hg
  obtain ⟨R,B,hB,hd⟩ := coset_decomp H S
  refine ⟨B,fun x ↦ ?_⟩
  obtain ⟨n,hn⟩ := hS x
  obtain ⟨r,hr,b,hb,he⟩ := hd n x hn
  have hr' : ((x*b⁻¹ : H):G) ∈ R := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,← he,mul_inv_cancel_right]
    exact hr
  refine ⟨n+1,?_⟩
  rw [pow_succ']
  simpa using mul_mem_mul (hB _ hr') hb

theorem slow_index {H : Subgroup G} [H.FiniteIndex] (hg : Slow H) : Slow G := by
  intro S
  obtain ⟨R,B,_,hd⟩ := coset_decomp H S
  obtain ⟨C,hC⟩ := hg B
  refine ⟨R.card * C,fun n ↦ ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left R.card (hC n))
  rw [← card_product]
  apply card_le_card_of_surjOn (fun p ↦ p.1 * (p.2:G))
  intro x hx
  obtain ⟨r,hr,b,hb,he⟩ := hd n x hx
  exact ⟨(r,b),mem_product.mpr ⟨hr,hb⟩,he⟩

theorem wide_index {H : Subgroup G} [H.FiniteIndex] (hg : Wide H) : Wide G := by
  intro L
  let _ := Fintype.ofFinite (G ⧸ H)
  let d := Fintype.card (G ⧸ H)
  obtain ⟨k,hk,T,hT⟩ := hg (4*L*d)
  refine ⟨2*k,by omega,T.image H.subtype,fun A ha hs ht ↦ ?_⟩
  let B := inside H (A^2)
  have hb : 1 ∈ B := mem_inside.mpr (one_mem_pow ha)
  have hbs : Symm B := fun b h => mem_inside.mpr (symm_pow hs 2 (b:G) (mem_inside.mp h))
  have hbt : T ⊆ B := by
    intro b h
    exact mem_inside.mpr (subset_pow ha (by decide) (ht (mem_image_of_mem _ h)))
  have hc : A.card ≤ d * B.card :=
    (factor_bound H A hs (fun x ↦ (QuotientGroup.mk x : G ⧸ H))
      (fun _ _ he => QuotientGroup.eq.mp he)).trans
      (Nat.mul_le_mul_right _ (card_le_univ _))
  calc L * (2*k)^2 * A.card ≤ L * (2*k)^2 * (d * B.card) := Nat.mul_le_mul_left _ hc
       _ = 4*L*d * k^2 * B.card := by ring
       _ ≤ (B^k).card := hT B hb hbs hbt
       _ ≤ (A^(2*k)).card := lift_power H A 2 k

end Occupation10.Structural
