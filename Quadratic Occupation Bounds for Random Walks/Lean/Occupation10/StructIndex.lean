import Occupation10.StructOrient
import Occupation10.StructHeight
import Mathlib.Data.Nat.Factorial.Basic

/-! An infinite cyclic direction in a linearly growing group has finite index.
A suitable power is preserved up to inversion by every automorphism. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset
noncomputable section
namespace Occupation10.Structural
variable {G : Type} [Group G]

def NoPeriod (u : G) : Prop := ∀ k : ℕ, 0 < k → u^k ≠ 1

theorem np_zpow {u : G} (hu : NoPeriod u) {a b : ℤ} (he : u^a = u^b) : a = b := by
  have hlt : ∀ i j : ℤ, i < j → u^i ≠ u^j := by
    intro i j hij hij'
    apply hu (j-i).toNat (by omega)
    rw [← zpow_natCast,show ((j-i).toNat:ℤ) = j-i by omega,zpow_sub,← hij',mul_inv_cancel]
  exact le_antisymm (le_of_not_gt fun h => hlt _ _ h he.symm) (le_of_not_gt fun h => hlt _ _ h he)

theorem np_pow {u : G} (hu : NoPeriod u) {k : ℕ} (hk : 0 < k) : NoPeriod (u^k) := by
  intro n hn
  rw [← pow_mul]
  exact hu _ (Nat.mul_pos hk hn)

theorem Mark.cyclic_index (m : Mark G) (hl : ∃ C : ℕ, ∀ n : ℕ, (m.A^n).card ≤ C*(n+1))
    {u : G} (hu : NoPeriod u) : (Subgroup.zpowers u).FiniteIndex := by
  obtain ⟨C,hC⟩ := hl
  let U := Subgroup.zpowers u
  by_contra h
  have hi : Infinite (G ⧸ U) := ⟨fun hf => h (Subgroup.finiteIndex_iff_finite_quotient.mpr hf)⟩
  let f := Infinite.natEmbedding (G ⧸ U)
  let g (i : ℕ) := (f i).out
  let D := C*(m.d 1 u+1)+1
  obtain ⟨i,_,him⟩ := (range D).exists_max_image (fun j => m.d 1 (g j))
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  let R := m.d 1 (g i)
  let n := R+1
  have hp : D*n ≤ (m.A^(R+n*m.d 1 u)).card := by
    have hh := pack (range D) (range n) (m.A^(R+n*m.d 1 u)) (fun j k => g j * u^k)
    rw [card_range,card_range] at hh
    apply hh
    · intro j hj k hk
      apply m.one_le_iff.mp
      exact (m.mul_le _ _).trans (Nat.add_le_add (him j hj)
        ((m.pow_le u k).trans (Nat.mul_le_mul_right _ (mem_range.mp hk).le)))
    · intro a _ b _ a' _ b' _ he
      have hx (x j : ℕ) : (QuotientGroup.mk (g x * u^j) : G ⧸ U) = f x := by
        have hh : (QuotientGroup.mk (g x) : G ⧸ U) = f x := (f x).out_eq
        rw [← hh,eq_comm,QuotientGroup.eq,inv_mul_cancel_left]
        exact Subgroup.mem_zpowers_iff.mpr ⟨(j:ℤ),zpow_natCast _ _⟩
      have haa : a = a' := f.injective (by rw [← hx a b,he,hx])
      subst a'
      have he' := mul_left_cancel he
      rw [← zpow_natCast,← zpow_natCast] at he'
      exact ⟨rfl,by have := np_zpow hu he'; omega⟩
  have hh := hp.trans (hC _)
  have he : C*(R+n*m.d 1 u+1) + n = D*n := by dsimp [D,n]; ring
  have hn : 0 < n := Nat.succ_pos _
  omega

def Axis (G : Type) [Group G] : Prop :=
  ∀ α : G ≃* G, ∃ v : G, (Subgroup.zpowers v).FiniteIndex ∧ (α v = v ∨ α v = v⁻¹)

theorem min_exponent (u : G) (hu : NoPeriod u) (hU : (Subgroup.zpowers u).FiniteIndex) :
    ∃ k : ℕ, 0 < k ∧ ∀ α : G ≃* G, ∃ j : ℤ, k ≤ j.natAbs ∧ α (u^k) = u^j := by
  let U := Subgroup.zpowers u
  let D := Nat.factorial U.index
  have hp : ∀ x : G, x^D ∈ U := fun x =>
    Subgroup.pow_mem_of_index_ne_zero_of_dvd hU.index_ne_zero x
      (fun _ hn hle => Nat.dvd_factorial hn hle)
  let P (k : ℕ) := 0 < k ∧ ∃ x : G, x^D = u^k
  have hex : ∃ k, P k := ⟨D,Nat.factorial_pos _,u,rfl⟩
  let k := Nat.find hex
  obtain ⟨hk,x,hx⟩ := Nat.find_spec hex
  refine ⟨k,hk,fun α => ?_⟩
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (hp (α x))
  have he : α (u^k) = u^j := by
    change α (u^(Nat.find hex)) = _
    rw [← hx,map_pow,hj]
  have h : j ≠ 0 := by
    intro heq
    apply hu k hk
    apply α.injective
    simp [he,heq]
  refine ⟨j,Nat.find_min' hex ⟨by omega,?_⟩,he⟩
  rcases le_total 0 j with h'|h'
  · exact ⟨α x,by rw [← hj,← zpow_natCast,show (j.natAbs:ℤ) = j by omega]⟩
  · exact ⟨(α x)⁻¹,by rw [inv_pow,← hj,← zpow_neg,← zpow_natCast,
      show (j.natAbs:ℤ) = -j by omega]⟩


theorem Mark.axis [Infinite G] (m : Mark G) {r : ℕ} (hr : 2 ≤ r) (hn : m.Narrow r) :
    Axis G := by
  have hl := m.linear hr hn
  obtain ⟨u,hu⟩ := m.infinite_order hr hn
  obtain ⟨k,hk,hmin⟩ := min_exponent u hu (m.cyclic_index hl hu)
  intro α
  refine ⟨u^k,m.cyclic_index hl (np_pow hu hk),?_⟩
  obtain ⟨j,hj,hα⟩ := hmin α
  obtain ⟨l,hl',hβ⟩ := hmin α.symm
  have he : j*l = (k:ℤ)*k := by
    apply np_zpow hu
    calc u^(j*l) = α ((u^k)^l) := by rw [zpow_mul,map_zpow,hα]
         _ = α ((u^l)^k) := by rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
         _ = u^((k:ℤ)*k) := by rw [← hβ,map_pow,MulEquiv.apply_symm_apply,zpow_mul]; simp
  have he' := congrArg Int.natAbs he
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he'
  have hjeq : j.natAbs = k := by
    by_contra hne
    have hlt : k*k < j.natAbs*k :=
      Nat.mul_lt_mul_of_pos_right (by omega) hk
    have hle := Nat.mul_le_mul_left j.natAbs hl'
    omega
  rcases (show j = (k:ℤ) ∨ j = -(k:ℤ) by omega) with h|h
  · exact Or.inl (by simp [hα,h])
  · exact Or.inr (by simp [hα,h])

theorem finite_axis [Finite G] : Axis G := by
  intro α
  exact ⟨1,inferInstance,Or.inl (map_one _)⟩

theorem expand_iter [Infinite G] (hna : ¬Axis G) (m : Mark G) (j : ℕ) :
    30^j * m.A.card ≤ (m.A^(2*26^j)).card := by
  induction j with
  | zero =>
    simp only [pow_zero,one_mul,mul_one]
    exact card_le_card (subset_pow m.unit (by decide))
  | succ j ih =>
    have h2 : 2 ≤ 2*26^j := by
      have : 0 < 26^j := by positivity
      omega
    have hg : 30 * (m.A^(2*26^j)).card ≤ (m.A^(26*(2*26^j))).card :=
      le_of_not_gt (fun h => hna (m.axis h2 h))
    rw [pow_succ' 30,mul_assoc 30,show 2*26^(j+1) = 26*(2*26^j) by ring]
    exact (Nat.mul_le_mul_left 30 ih).trans hg

theorem exponent_factor (j : ℕ) : (26+4*j)*26^j ≤ 26*30^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc (26+4*(j+1))*26^(j+1) = ((26+4*(j+1))*26)*26^j := by ring
         _ ≤ (30*(26+4*j))*26^j := Nat.mul_le_mul_right _ (by omega)
         _ = 30*((26+4*j)*26^j) := by ring
         _ ≤ 30*(26*30^j) := Nat.mul_le_mul_left _ ih
         _ = 26*30^(j+1) := by ring

theorem axis_or_expands (hg : Gen G) : Axis G ∨ Expands G := by
  rcases finite_or_infinite G with hf|hi
  · exact Or.inl finite_axis
  by_cases ha : Axis G
  · exact Or.inl ha
  obtain ⟨S,hS⟩ := hg
  right
  intro L
  let j := 13*L
  have hpos : 0 < 2*26^j := by positivity
  refine ⟨2*26^j,hpos,S,fun A hA hs ht => ?_⟩
  have hsp : Spans A := by
    intro x
    obtain ⟨n,hn⟩ := hS x
    exact ⟨n,pow_subset_pow_left ht hn⟩
  let m : Mark G := ⟨A,hA,hs,hsp⟩
  have he : L*(2*26^j) ≤ 30^j := by
    have h := exponent_factor j
    have hle : 26*(L*(2*26^j)) ≤ (26+4*j)*26^j := by
      rw [show 26*(L*(2*26^j)) = (52*L)*26^j by ring]
      exact Nat.mul_le_mul_right _ (by dsimp [j];omega)
    omega
  exact (Nat.mul_le_mul_right A.card he).trans (expand_iter ha m j)

end Occupation10.Structural
