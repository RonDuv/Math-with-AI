import Occupation10.StructIndex
import Occupation10.StructWindow

/-! Counting normal forms when the kernel has a cyclic direction of finite index. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset
noncomputable section
namespace Occupation10.Structural
variable {G : Type} [Group G]

theorem shift_inv (t u : G) (k : ℤ) : shift t k u⁻¹ = (shift t k u)⁻¹ := by
  unfold shift
  group

theorem shift_sign {t u : G} (hp : shift t 1 u = u ∨ shift t 1 u = u⁻¹) (j : ℤ) :
    shift t j u = u ∨ shift t j u = u⁻¹ := by
  have hm : shift t (-1) u = u ∨ shift t (-1) u = u⁻¹ := by
    have h : shift t (-1) (shift t 1 u) = u := by rw [← shift_add]; simp
    rcases hp with h1|h1
    · exact Or.inl (by rw [h1] at h; exact h)
    · rw [h1,shift_inv] at h
      exact Or.inr (by simpa using congrArg Inv.inv h)
  obtain ⟨s,hs,n,rfl⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∃ n : ℕ, j = n*s := by
    by_cases h : 0 ≤ j
    · exact ⟨1,Or.inl rfl,j.toNat,by simp [h]⟩
    · exact ⟨-1,Or.inr rfl,(-j).toNat,by simp; omega⟩
  have h : shift t s u = u ∨ shift t s u = u⁻¹ := by
    rcases hs with rfl|rfl
    · exact hp
    · exact hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n+1:ℕ):ℤ)*s = s+n*s by push_cast;ring,shift_add]
    rcases ih with hi|hi
    · rw [hi]
      exact h
    · rw [hi,shift_inv]
      rcases h with h'|h' <;> simp [h']

theorem commute_sign {t u : G} (hp : shift t 1 u = u ∨ shift t 1 u = u⁻¹) (j i : ℤ) :
    ∃ l : ℤ, (l=i ∨ l= -i) ∧ t^j * u^i = u^l * t^j := by
  have h : shift t j (u^i) = (shift t j u)^i := map_zpow (MulAut.conj (t^j)) u i
  obtain ⟨l,hl,he⟩ : ∃ l : ℤ, (l=i ∨ l= -i) ∧ shift t j (u^i) = u^l := by
    rcases shift_sign hp j with h'|h'
    · exact ⟨i,Or.inl rfl,by rw [h,h']⟩
    · exact ⟨-i,Or.inr rfl,by rw [h,h',inv_zpow,zpow_neg]⟩
  exact ⟨l,hl,by rw [← he]; unfold shift; group⟩

variable (z : G →* Multiplicative ℤ)

def kernelAut (t : G) : z.ker ≃* z.ker where
  toFun x := ⟨shift t 1 (x:G),by rw [ht_ker,shift_ht,ht_sub]⟩
  invFun x := ⟨shift t (-1) (x:G),by rw [ht_ker,shift_ht,ht_sub]⟩
  left_inv x := by
    apply Subtype.ext
    change shift t (-1) (shift t 1 (x:G)) = _
    rw [← shift_add]
    simp
  right_inv x := by
    apply Subtype.ext
    change shift t 1 (shift t (-1) (x:G)) = _
    rw [← shift_add]
    simp
  map_mul' x y := Subtype.ext (shift_mul t (x:G) (y:G) 1)

theorem axis_reps {t : G} (ht : height z t = 1) (ha : Axis z.ker) :
    ∃ (u : G) (R : Finset G), 1 ∈ R ∧ (shift t 1 u = u ∨ shift t 1 u = u⁻¹) ∧
      ∀ g : G, ∃ i j : ℤ, ∃ r ∈ R, g = r * u^i * t^j := by
  obtain ⟨u,hu,hp⟩ := ha (kernelAut z t)
  obtain ⟨P,hP,hR⟩ := reps (Subgroup.zpowers u)
  refine ⟨u,P.image z.ker.subtype,mem_image_of_mem _ hP,?_,fun g => ?_⟩
  · exact hp.imp (congrArg z.ker.subtype) (congrArg z.ker.subtype)
  let y : z.ker := ⟨normElt z t g,norm_mem z ht g⟩
  obtain ⟨r,hr,hi⟩ := hR y
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hi
  have he : (r:G) * (u:G)^i = normElt z t g := by
    have h : r*u^i = y := by rw [hi,mul_inv_cancel_left]
    exact congrArg z.ker.subtype h
  exact ⟨i,height z g,r,mem_image_of_mem _ hr,by rw [he]; unfold normElt; group⟩

theorem bounded_reps {t u : G} {R : Finset G}
    (hR : ∀ g : G, ∃ i j : ℤ, ∃ r ∈ R, g = r * u^i * t^j) (S : Finset G) :
    ∃ D : ℕ, ∀ x ∈ S*R, ∃ i ∈ interval D, ∃ j ∈ interval D, ∃ r ∈ R, x = r * u^i * t^j := by
  choose i j h using hR
  let f (x : G) := (i x).natAbs + (j x).natAbs
  obtain ⟨y,_,hy⟩ := (insert 1 (S*R)).exists_max_image f ⟨1,mem_insert_self _ _⟩
  refine ⟨f y,fun x hx => ?_⟩
  have hxy : (i x).natAbs + (j x).natAbs ≤ f y := hy x (mem_insert_of_mem hx)
  exact ⟨i x,mem_interval.mpr (by omega),j x,mem_interval.mpr (by omega),h x⟩

theorem bounded_powers {t u : G} {R : Finset G} (h1 : 1 ∈ R)
    (hp : shift t 1 u = u ∨ shift t 1 u = u⁻¹) {D : ℕ} {S : Finset G}
    (hb : ∀ x ∈ S*R, ∃ i ∈ interval D, ∃ j ∈ interval D, ∃ r ∈ R, x = r * u^i * t^j)
    (n : ℕ) :
    ∀ x ∈ S^n, ∃ i ∈ interval (D*n), ∃ j ∈ interval (D*n), ∃ r ∈ R, x = r * u^i * t^j := by
  induction n with
  | zero =>
    intro x hx
    have he : x = 1 := by simpa using hx
    exact ⟨0,mem_interval.mpr (by omega),0,mem_interval.mpr (by omega),1,h1,by simp [he]⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ'] at hx
    obtain ⟨s,hs,y,hy,rfl⟩ := mem_mul.mp hx
    obtain ⟨i,hi,j,hj,r,hr,rfl⟩ := ih y hy
    obtain ⟨a,ha,b,hb',p,hp',he⟩ := hb _ (mul_mem_mul hs hr)
    obtain ⟨l,hl,hc⟩ := commute_sign hp b i
    simp only [mem_interval] at hi hj ha hb'
    rw [Nat.mul_succ]
    refine ⟨a+l,mem_interval.mpr (by omega),b+j,mem_interval.mpr (by omega),p,hp',?_⟩
    calc
      s * (r * u^i * t^j) = (s*r) * u^i * t^j := by simp only [mul_assoc]
      _ = p * u^a * (t^b * u^i) * t^j := by rw [he]; simp only [mul_assoc]
      _ = p * u^(a+l) * t^(b+j) := by rw [hc,zpow_add,zpow_add]; simp only [mul_assoc]

theorem axis_slow {t : G} (ht : height z t = 1) (ha : Axis z.ker) : Slow G := by
  obtain ⟨u,R,h1,hp,hR⟩ := axis_reps z ht ha
  intro S
  obtain ⟨D,hD⟩ := bounded_reps hR S
  refine ⟨(2*D+1)^2 * R.card,fun n ↦ ?_⟩
  let I := interval (D*n)
  have hI : I.card ≤ (2*D+1)*(n+1) := (card_interval _).trans (by nlinarith)
  have h : (S^n).card ≤ ((I ×ˢ I) ×ˢ R).card := by
    apply card_le_card_of_surjOn (fun p => p.2 * u^p.1.1 * t^p.1.2)
    intro x hx
    obtain ⟨i,hi,j,hj,r,hr,he⟩ := bounded_powers h1 hp hD n x hx
    exact ⟨((i,j),r),mem_product.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hr⟩,he.symm⟩
  rw [card_product,card_product] at h
  calc
    (S^n).card ≤ (I.card*I.card)*R.card := h
    _ ≤ ((2*D+1)*(n+1))*((2*D+1)*(n+1))*R.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hI hI)
    _ = (2*D+1)^2 * R.card * (n+1)^2 := by ring

end Occupation10.Structural
