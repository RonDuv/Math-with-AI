import Boundary.Early
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sum

/-! A finite record of the projected endpoint, with explicit size bounds. -/

open scoped BigOperators
open Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor Ray

abbrev Key := Color ⊕ (Cross ⊕ (Bool × Cross))

def segment (r : ℕ) := Icc (-(r : ℤ)) (r : ℤ)

@[simp] theorem mem_segment {r : ℕ} {z : ℤ} : z ∈ segment r ↔ within r z :=
  mem_Icc

@[simp] theorem segment_card (r : ℕ) : (segment r).card = 2*r+1 := by
  rw [segment,Int.card_Icc]
  omega

def earlyKeys (k : ℕ) : Finset Cross :=
  (segment (k+k^3) ×ˢ {0}) ∪ (segment k ×ˢ segment (k+1))

def crossKeys (r : ℕ) : Finset Cross :=
  (segment r ×ˢ {0}) ∪ ({0} ×ˢ segment r)

def keys (k : ℕ) : Finset Key :=
  univ.disjSum ((earlyKeys k).disjSum (univ ×ˢ crossKeys (k^3)))

theorem mem_crossKeys {r : ℕ} {p : Cross} : p ∈ crossKeys r ↔ fits r p := by
  rcases p with ⟨x,y⟩
  simp only [crossKeys, mem_union, mem_product, mem_singleton, mem_segment,fits]
  unfold within
  omega

theorem crossKeys_card (r : ℕ) : (crossKeys r).card ≤ 4*r+2 := by
  refine (card_union_le _ _).trans ?_
  simp
  omega

theorem earlyKeys_card (k : ℕ) : (earlyKeys k).card ≤ 2*(k+k^3)+1 + (2*k+1)*(2*k+3) := by
  refine (card_union_le _ _).trans ?_
  simp only [card_product,segment_card,card_singleton,mul_one]
  rw [show 2*(k+1)+1 = 2*k+3 by omega]

theorem keys_card {k : ℕ} (hk : 2 ≤ k) : (keys k).card ≤ 40*k^3 := by
  have h1 : 1 ≤ k := by omega
  have h2 : k ≤ k^3 := by simpa using Nat.pow_le_pow_right h1 (by decide : 1 ≤ 3)
  have h3 : k^2 ≤ k^3 := Nat.pow_le_pow_right h1 (by decide)
  rw [keys, card_disjSum, card_disjSum, card_univ, card_product, card_univ]
  norm_num [Color, Fintype.card_prod]
  nlinarith [crossKeys_card (k^3),earlyKeys_card k]

variable {J U : Type} [AddCommGroup U] [Module F U]

def values (k : ℕ) (S : Finset (Tensor.Aut U)) : Finset (Cross × Tensor.Aut U) :=
  (segment (4*k^4) ×ˢ segment (4*k^4)) ×ˢ S

theorem values_card {k : ℕ} (hk : 2 ≤ k) (S : Finset (Tensor.Aut U)) (hs : S.card ≤ k^64) :
    (values k S).card ≤ k^80 := by
  have h : 8*(k^4)+1 ≤ k^8 := by
    have he := Nat.pow_le_pow_left hk 4
    rw [show 8 = 4+4 from rfl, pow_add]
    nlinarith
  rw [values, card_product, card_product, segment_card, show 2*(4*k^4)+1 = 8*(k^4)+1 by ring]
  exact (Nat.mul_le_mul (Nat.mul_le_mul h h) hs).trans_eq (by rw [← pow_add, ← pow_add])

variable (G : Ray.Geometry J)

/-- The vertical coordinate is shifted by one to give every vertex a distinct
pair of integers, including the unused vertices. -/
def coord : Vertex J → Cross
  | .inl z => (z,0)
  | .inr (j,d) => (G.pos j, (d : ℤ)+1)

theorem coord_injective : Function.Injective (coord G) := by
  rintro (z|⟨j,d⟩) (w|⟨i,e⟩) <;> simp only [coord, Prod.mk.injEq,
    Sum.inl.injEq, Sum.inr.injEq, Int.natCast_inj, add_left_inj]
  · exact fun h => h.1
  · intro h
    omega
  · intro h
    omega
  · exact fun h => ⟨G.inj h.1,h.2⟩

theorem coord_key {k : ℕ} {x : Vertex J} (hx : early G k (k+k^3) x) :
    coord G x ∈ earlyKeys k := by
  rcases x with z|⟨j,d⟩
  · exact mem_union_left _ (mem_product.mpr ⟨mem_segment.mpr hx,mem_singleton_self _⟩)
  · apply mem_union_right
    simp only [coord, mem_product, mem_segment, within]
    simp only [early] at hx
    omega

theorem coord_range {k : ℕ} (hk : 2 ≤ k) {x : Vertex J} (hx : early G k (3*k^4) x) :
    coord G x ∈ segment (4*k^4) ×ˢ segment (4*k^4) := by
  have he : k ≤ k^4 := by
    simpa using Nat.pow_le_pow_right (by omega : k > 0) (by decide : 1 ≤ 4)
  rcases x with z|⟨j,d⟩ <;> simp only [coord,early,mem_product,mem_segment,within] at hx ⊢ <;> omega

end LiouvilleProblem.Boundary
