import Occupation10.StructWindow

/-! Uniform large expansion for a non-finitely-generated kernel. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset
noncomputable section
namespace Occupation10.Structural
variable {G : Type} [Group G] (z : G →* Multiplicative ℤ)

theorem fresh_disjoint {t : G} {M : ℕ} {B : Finset z.ker} (hsym : Symm B)
    {s : ℤ} (hs : s=1 ∨ s= -1) {b : z.ker} (hb : b ∈ B)
    (hf : ¬ reach (window z t M B) (shift t (((M:ℤ)+1)*s) (b:G)))
    {i j : ℕ} (hij : i < j) (hj : j < M)
    {c d : z.ker} (hc : c ∈ B) (hd : d ∈ B) :
    shift t (((i:ℤ)+1)*s) (b:G) * (c:G) ≠ shift t (((j:ℤ)+1)*s) (b:G) * (d:G) := by
  intro he
  apply hf
  let k := ((M:ℤ)-j)*s
  have hk : k ∈ interval M := by
    rw [mem_interval]
    dsimp [k]
    rcases hs with rfl|rfl <;> simp <;> omega
  have hki : k + ((i:ℤ)+1)*s ∈ interval M := by
    rw [mem_interval]
    dsimp [k]
    rcases hs with rfl|rfl <;> simp <;> omega
  have hkj : ((M:ℤ)+1)*s = k + ((j:ℤ)+1)*s := by dsimp [k]; ring
  have hey : shift t (((j:ℤ)+1)*s) (b:G) =
      (shift t (((i:ℤ)+1)*s) (b:G) * (c:G)) * (d:G)⁻¹ := by
    rw [he,mul_inv_cancel_right]
  rw [hkj,shift_add,hey,shift_mul,shift_mul,← shift_add]
  exact reach_mul (reach_mul (reach_mem (mem_window z hki hb)) (reach_mem (mem_window z hk hc)))
    (reach_mem (mem_window z hk (hsym d hd)))

theorem kernel_pack {t : G} {M : ℕ} {A : Finset G} (ha : Symm A)
    (hp : ∀ i ∈ interval M, t^i ∈ A) {s : ℤ} (hs : s=1 ∨ s= -1)
    {b : z.ker} (hb : b ∈ inside z.ker (A^2))
    (hf : ¬reach (window z t M (inside z.ker (A^2))) (shift t (((M:ℤ)+1)*s) (b:G))) :
    M * (inside z.ker (A^2)).card ≤ (inside z.ker (A^6)).card := by
  let B := inside z.ker (A^2)
  have hsym : Symm B := fun x hx => mem_inside.mpr (symm_pow ha 2 (x:G) (mem_inside.mp hx))
  let f (i : ℕ) : z.ker :=
    ⟨shift t (((i:ℤ)+1)*s) (b:G), by rw [ht_ker,shift_ht,ht_sub]⟩
  have h := pack (range M) B (inside z.ker (A^6)) (fun i c => f i * c)
  rw [card_range] at h
  apply h
  · intro i hi c hc
    rw [mem_range] at hi
    have hi' : ((i:ℤ)+1)*s ∈ interval M := by
      rw [mem_interval]
      rcases hs with rfl|rfl <;> simp <;> omega
    apply mem_inside.mpr
    have hu := hp _ hi'
    have hu' : t^(((i:ℤ)+1)*s) ∈ A^(1:ℕ) := by simpa using hu
    have hv' : (t^(((i:ℤ)+1)*s))⁻¹ ∈ A^(1:ℕ) := by simpa using ha _ hu
    exact mulpow (mulpow (mulpow hu' (mem_inside.mp hb)) hv') (mem_inside.mp hc)
  · intro i hi c hc j hj d hd he
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt|heq|hlt
      · exact (fresh_disjoint z hsym hs hb hf hlt (mem_range.mp hj) hc hd
          (congrArg z.ker.subtype he)).elim
      · exact heq
      · exact (fresh_disjoint z hsym hs hb hf hlt (mem_range.mp hi) hd hc
          (congrArg z.ker.subtype he.symm)).elim
    subst j
    exact ⟨rfl,mul_left_cancel he⟩

theorem ungenerated_wide {t : G} (ht : height z t = 1) (hg : Gen G)
    (hng : ¬Gen z.ker) : Wide G := by
  obtain ⟨S,hS⟩ := hg
  intro L
  let M := L*7^2
  let T := S.image (normElt z t) ∪ (interval M).image (fun i : ℤ => t^i)
  refine ⟨7,by decide,T,fun A ha hs hA ↦ ?_⟩
  let B := inside z.ker (A^2)
  have hB : ∀ x ∈ S, ∃ b ∈ B, (b:G) = normElt z t x := by
    intro x hx
    refine ⟨⟨_,norm_mem z ht x⟩,mem_inside.mpr ?_,rfl⟩
    exact subset_pow ha (by decide) (hA (mem_union_left _ (mem_image_of_mem _ hx)))
  have hp : ∀ i ∈ interval M, t^i ∈ A :=
    fun _ hi => hA (mem_union_right _ (mem_image_of_mem _ hi))
  obtain ⟨s,hsg,b,hb,hf⟩ := fresh_shift z hS hng M B hB
  have hk := kernel_pack z hs hp hsg hb hf
  calc
    L * 7^2 * A.card ≤ M * ((A.image (height z)).card * B.card) :=
      Nat.mul_le_mul_left _ (fiber_upper z A hs)
    _ = ((A^(1:ℕ)).image (height z)).card * (M*B.card) := by rw [pow_one]; ring
    _ ≤ ((A^(1:ℕ)).image (height z)).card * (inside z.ker (A^6)).card :=
      Nat.mul_le_mul_left _ hk
    _ ≤ (A^7).card := fiber_lower z A 1 6 _ (fun _ h => mem_inside.mp h)

end Occupation10.Structural
