import Boundary.Slots
import Boundary.CrossPath

/-!
# Recording trajectories at the sparse horizons

The keys select the six line displacements, individual trajectories near
early attachments and one trajectory per cross type and local coordinate
near all later attachments.
-/

open Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor Ray

variable {J U : Type} [AddCommGroup U] [Module F U]
variable (G : Ray.Geometry J) (h : J → Bool → Tensor.Aut U)

def pack (out : Vertex J × Tensor.Aut U) : Cross × Tensor.Aut U :=
  (coord G out.1,out.2)

theorem pack_injective : Function.Injective (pack G (U := U)) := by
  intro x y he
  have hs := congrArg Prod.snd he
  exact Prod.ext (coord_injective G (congrArg Prod.fst he)) hs

def earlyCell (k : ℕ) (l : Word) (z : Cross) : Cross × Tensor.Aut U :=
  if hpos : ∃ x, early G k (k+k^3) x ∧ coord G x = z then
    pack G (travel G h hpos.choose l)
  else ((0,0),1)

theorem earlyCell_eq {k : ℕ} (l : Word) {x : Vertex J} (hx : early G k (k+k^3) x) :
    earlyCell G h k l (coord G x) = pack G (travel G h x l) := by
  have hp : ∃ y, early G k (k+k^3) y ∧ coord G y = coord G x := ⟨x,hx,rfl⟩
  rw [earlyCell, dite_eq_left hp, coord_injective G hp.choose_spec.2]

def code (k : ℕ) (l : Word) : Key → Cross × Tensor.Aut U
  | .inl (t,p) => ((displacement t p l,0),1)
  | .inr (.inl z) => earlyCell G h k l z
  | .inr (.inr (t,p)) => (crossFollow t p l,1)

theorem code_mem {k : ℕ} (hs : SparseAt G k)
    {S : Finset (Tensor.Aut U)} (L : LabelsAt G h k S)
    (l : Word) (hl : l.length = k^4) (hg : safe (k^3) l)
    (i : Key) (hi : i ∈ keys k) : code G h k l i ∈ values k S := by
  have hk : 0 < k := by have := hs.large; omega
  have hr : k^3 ≤ k^4 := Nat.pow_le_pow_right hk (by decide)
  have ho := LabelsAt.one G h L
  have hz : (0 : ℤ) ∈ segment (4*k^4) := by rw [mem_segment]; unfold within; omega
  rcases i with ⟨t,p⟩| (z|⟨t,p⟩)
  · have hu := within_mono (show k^3 ≤ 4*k^4 by omega) (safe_displacement hg t p)
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_segment.mpr hu,hz⟩,ho⟩
  · rw [code,earlyCell]
    split
    next he =>
      have he' := early_travel_bound G h hs L l hl he.choose_spec.1
      exact mem_product.mpr ⟨coord_range G hs.large he'.1,he'.2⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨hz,hz⟩,ho⟩
  · simp only [keys,inr_mem_disjSum,mem_product,mem_crossKeys] at hi
    have hp := fits_mono (show k^3+l.length ≤ 4*k^4 by omega) (fits_follow t l hi.2)
    exact mem_product.mpr
      ⟨mem_product.mpr ⟨mem_segment.mpr hp.1,mem_segment.mpr hp.2.1⟩,ho⟩

def SameCode (k : ℕ) (l m : Word) : Prop :=
  ∀ i ∈ keys k, code G h k l i = code G h k m i

variable {G h} {k : ℕ} {l m : Word}

theorem SameCode.lines (he : SameCode G h k l m) (t : Option Bool) (p : Bool) :
    displacement t p l = displacement t p m := by
  have hx := he (.inl (t,p)) (by simp [keys])
  exact congrArg (fun u => u.1.1) hx

theorem SameCode.near (he : SameCode G h k l m)
    (x : Vertex J) (hx : early G k (k+k^3) x) :
    travel G h x l = travel G h x m := by
  have hi : Sum.inr (Sum.inl (coord G x)) ∈ keys k := by
    simp only [keys,inr_mem_disjSum,inl_mem_disjSum]
    exact coord_key _ hx
  have hz := he _ hi
  rw [code,code,earlyCell_eq _ _ _ hx,earlyCell_eq _ _ _ hx] at hz
  exact pack_injective G hz

theorem SameCode.crosses (he : SameCode G h k l m) (t : Bool) (p : Cross)
    (hp : fits (k^3) p) : crossFollow t p l = crossFollow t p m := by
  have hi : Sum.inr (Sum.inr (t,p)) ∈ keys k := by
    simp [keys,mem_crossKeys,hp]
  exact congrArg Prod.fst (he _ hi)

end LiouvilleProblem.Boundary
