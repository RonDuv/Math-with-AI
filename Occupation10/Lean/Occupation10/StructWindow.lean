import Occupation10.StructHeight

/-! A finite window of conjugates detects growth when the kernel is not finitely generated. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset
noncomputable section
namespace Occupation10.Structural
variable {G : Type} [Group G]

def reach (W : Finset G) (x : G) : Prop := ∃ n : ℕ, x ∈ W ^ n

theorem reach_one (W : Finset G) : reach W 1 := ⟨0,by simp⟩

theorem reach_mem {W : Finset G} {x : G} (h : x ∈ W) : reach W x := ⟨1,by simpa⟩

theorem reach_mul {W : Finset G} {x y : G} (hx : reach W x) (hy : reach W y) :
    reach W (x*y) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  exact ⟨n+m,mulpow hn hm⟩

theorem reach_ind {W : Finset G} {P : G → Prop} (h1 : P 1) (hs : ∀ x ∈ W, P x)
    (hm : ∀ x y, P x → P y → P (x*y)) {x : G} (h : reach W x) : P x := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing x with
  | zero =>
    have hx : x = 1 := by simpa using hn
    exact hx.symm ▸ h1
  | succ n ih =>
    rw [pow_succ] at hn
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hn
    exact hm _ _ (ih ha) (hs b hb)

theorem reach_shift {t : G} {W : Finset G}
    (hs : ∀ i : ℤ, i = 1 ∨ i = -1 → ∀ x ∈ W, reach W (shift t i x))
    (i : ℤ) {x : G} (hx : reach W x) : reach W (shift t i x) := by
  have step : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ y, reach W y → reach W (shift t s y) := by
    intro s h y hy
    apply reach_ind (P := fun g => reach W (shift t s g)) _ (hs s h) _ hy
    · simpa using reach_one W
    · intro a b ha hb
      rw [shift_mul]
      exact reach_mul ha hb
  obtain ⟨s,hs',n,rfl⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∃ n : ℕ, i = n*s := by
    by_cases h : 0 ≤ i
    · exact ⟨1,Or.inl rfl,i.toNat,by simp [h]⟩
    · exact ⟨-1,Or.inr rfl,(-i).toNat,by simp; omega⟩
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [show ((n+1:ℕ):ℤ) * s = s + n*s by push_cast; ring,shift_add]
    exact step s hs' _ ih

theorem gen_reach (H : Subgroup G) (W : Finset G) (hW : ∀ x ∈ W, x ∈ H)
    (hr : ∀ x ∈ H, reach W x) : Gen H := by
  have hw : (inside H W).image H.subtype = W := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_inside.mp hy
    · intro h
      exact mem_image.mpr ⟨⟨x,hW x h⟩,mem_inside.mpr h,rfl⟩
  refine ⟨inside H W, fun x ↦ ?_⟩
  obtain ⟨n,hn⟩ := hr x x.property
  rw [← hw,← image_pow] at hn
  obtain ⟨b,hb,he⟩ := mem_image.mp hn
  have h : b = x := Subtype.ext he
  exact ⟨n,h ▸ hb⟩

variable (z : G →* Multiplicative ℤ)

def normElt (t x : G) := x * t^(-height z x)

theorem norm_mul (t x y : G) :
    normElt z t (x*y) = normElt z t x * shift t (height z x) (normElt z t y) := by
  unfold normElt shift
  rw [ht_mul]
  group

theorem norm_mem {t : G} (ht : height z t = 1) (x : G) : normElt z t x ∈ z.ker := by
  rw [ht_ker]
  simp [normElt,ht]

def window (t : G) (M : ℕ) (B : Finset z.ker) : Finset G :=
  (interval M).biUnion fun i => B.image (fun b : z.ker => shift t i (b:G))

theorem mem_window {t : G} {M : ℕ} {B : Finset z.ker} {i : ℤ} (hi : i ∈ interval M)
    {b : z.ker} (hb : b ∈ B) : shift t i (b:G) ∈ window z t M B :=
  mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hb⟩

theorem fresh_shift {t : G} {S : Finset G} (hS : Spans S) (hng : ¬Gen z.ker)
    (M : ℕ) (B : Finset z.ker) (hB : ∀ x ∈ S, ∃ b ∈ B, (b:G) = normElt z t x) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∃ b ∈ B,
      ¬reach (window z t M B) (shift t (((M:ℤ)+1)*s) (b:G)) := by
  by_contra! hf
  let W := window z t M B
  have hw : ∀ x ∈ W, x ∈ z.ker := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    rw [ht_ker,shift_ht,ht_sub]
  have hs : ∀ s : ℤ, s=1 ∨ s= -1 → ∀ x ∈ W, reach W (shift t s x) := by
    intro s hs x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    rw [← shift_add]
    by_cases h : s+i ∈ interval M
    · exact reach_mem (mem_window z h hb)
    · rw [mem_interval] at hi h
      have he : s+i = ((M:ℤ)+1)*s := by
        rcases hs with rfl|rfl <;> simp <;> omega
      rw [he]
      exact hf s hs b hb
  have hn : ∀ x : G, reach W (normElt z t x) := by
    intro x
    apply reach_ind (W := S) (P := fun a => reach W (normElt z t a)) _ _ _ (hS x)
    · simpa [normElt] using reach_one W
    · intro a ha
      obtain ⟨b,hb,he⟩ := hB a ha
      have h : shift t 0 (b:G) ∈ W := mem_window z (mem_interval.mpr (by omega)) hb
      rw [← he]
      exact reach_mem (by simpa using h)
    · intro a b ha hb
      rw [norm_mul]
      exact reach_mul ha (reach_shift hs _ hb)
  apply hng
  refine gen_reach z.ker W hw (fun x hx ↦ ?_)
  simpa [normElt,(ht_ker z x).mp hx] using hn x

end Occupation10.Structural
