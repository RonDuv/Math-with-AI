import Occupation10.StructBase

/-! The integer word metric and finite geodesic segments. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset
noncomputable section
namespace Occupation10.Structural

structure Mark (G : Type) [Group G] where
  A : Finset G
  unit : 1 ∈ A
  symm : Symm A
  spans : Spans A

namespace Mark
variable {G : Type} [Group G] (m : Mark G)

def d (x y : G) : ℕ := Nat.find (m.spans (x⁻¹*y))

theorem dist_mem (x y : G) : x⁻¹*y ∈ m.A^(m.d x y) :=
  Nat.find_spec (m.spans (x⁻¹*y))

theorem le_iff {x y : G} {n : ℕ} : m.d x y ≤ n ↔ x⁻¹*y ∈ m.A^n :=
  ⟨fun h => pow_subset_pow_right m.unit h (m.dist_mem _ _),Nat.find_min' (m.spans _)⟩

theorem one_le_iff {x : G} {n : ℕ} : m.d 1 x ≤ n ↔ x ∈ m.A^n := by
  rw [m.le_iff,inv_one,one_mul]

@[simp] theorem self (x : G) : m.d x x = 0 := by
  apply Nat.eq_zero_of_le_zero
  simp [m.le_iff]

theorem flip (x y : G) : m.d x y = m.d y x := by
  suffices ∀ x y : G, m.d x y ≤ m.d y x from le_antisymm (this x y) (this y x)
  intro x y
  apply m.le_iff.mpr
  simpa using symm_pow m.symm _ _ (m.dist_mem y x)

theorem tri (x y z : G) : m.d x z ≤ m.d x y + m.d y z := by
  apply m.le_iff.mpr
  simpa [mul_assoc] using mulpow (m.dist_mem x y) (m.dist_mem y z)

@[simp] theorem left (g x y : G) : m.d (g*x) (g*y) = m.d x y := by
  apply le_antisymm
  · rw [m.le_iff]
    simpa [mul_assoc] using m.dist_mem x y
  · have h := m.dist_mem (g*x) (g*y)
    rw [m.le_iff]
    simpa [mul_assoc] using h

@[simp] theorem right_step (g x : G) : m.d g (g*x) = m.d 1 x := by
  simpa using m.left g 1 x

theorem mul_le (x y : G) : m.d 1 (x*y) ≤ m.d 1 x + m.d 1 y := by
  simpa using m.tri 1 x (x*y)

theorem pow_le (x : G) (j : ℕ) : m.d 1 (x^j) ≤ j * m.d 1 x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,add_mul,one_mul]
    exact (m.mul_le _ _).trans (Nat.add_le_add_right ih _)

theorem exists_far [Infinite G] (n : ℕ) : ∃ x : G, n ≤ m.d 1 x := by
  obtain ⟨x,h⟩ := Infinite.exists_notMem_finset (m.A^n)
  exact ⟨x, (lt_of_not_ge (mt m.one_le_iff.mp h)).le⟩

def Geo (p : ℕ → G) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n → m.d (p i) (p j) = j-i

theorem segment (x y : G) :
    ∃ p : ℕ → G, p 0 = x ∧ p (m.d x y) = y ∧ m.Geo p (m.d x y) := by
  generalize h : m.d x y = n
  induction n generalizing y with
  | zero =>
    have hxy : x⁻¹*y = 1 := by
      have hh := m.dist_mem x y
      simpa [h] using hh
    have heq := inv_mul_eq_one.mp hxy
    subst y
    exact ⟨fun _ => x,rfl,rfl,by intro i j hij hj; simp; omega⟩
  | succ n ih =>
    have hm := m.dist_mem x y
    rw [h,pow_succ] at hm
    obtain ⟨a,ha,b,hb,he⟩ := mem_mul.mp hm
    let z := x*a
    have hzx : m.d x z ≤ n := by
      rw [m.le_iff]
      simpa [z] using ha
    have hzy : m.d z y ≤ 1 := by
      rw [m.le_iff,pow_one]
      have heq : z⁻¹*y = b := by
        change (x*a)⁻¹*y = b
        rw [mul_inv_rev,mul_assoc,← he,inv_mul_cancel_left]
      exact heq.symm ▸ hb
    have hxn : m.d x z = n := by have := m.tri x z y; omega
    obtain ⟨p,h0,hn,hp⟩ := ih z hxn
    let q (i : ℕ) := if i ≤ n then p i else y
    refine ⟨q,by simp [q,h0],by simp [q],?_⟩
    intro i j hij hj
    by_cases hjn : j ≤ n
    · simpa [q,hjn,hij.trans hjn] using hp i j hij hjn
    have hj' : j = n+1 := by omega
    subst j
    by_cases hin : i ≤ n
    · simp only [q,ite_eq_left hin,ite_eq_right (Nat.not_succ_le_self n)]
      have hxi : m.d x (p i) = i := by simpa [h0] using hp 0 i (by omega) hin
      have hiz : m.d (p i) z = n-i := by simpa [hn] using hp i n hin le_rfl
      have hl := m.tri x (p i) y
      have hr := m.tri (p i) z y
      omega
    · have hi : i = n+1 := by omega
      subst i
      simp

theorem centered [Infinite G] (N : ℕ) :
    ∃ p : ℕ → G, p N = 1 ∧ m.Geo p (2*N) := by
  obtain ⟨y,hy⟩ := m.exists_far (2*N)
  obtain ⟨p,_,_,hp⟩ := m.segment 1 y
  refine ⟨fun i => (p N)⁻¹ * p i,inv_mul_cancel _,?_⟩
  intro i j hij hj
  rw [m.left]
  exact hp i j hij (hj.trans hy)

theorem geo_bounds {p : ℕ → G} {N : ℕ} (hp : m.Geo p N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    m.d (p i) (p j) + i ≥ j ∧ m.d (p i) (p j) + j ≥ i ∧
      (m.d (p i) (p j) + i ≤ j ∨ m.d (p i) (p j) + j ≤ i) := by
  rcases le_total i j with h | h
  · rw [hp i j h hj]
    omega
  · rw [m.flip,hp j i h hi]
    omega

theorem packed {o : G} {p : ℕ → G} {r : ℕ}
    (hp : ∀ i < 30, m.d o (p i) ≤ 25*r)
    (hs : ∀ i j : ℕ, i < j → j < 30 → 2*r < m.d (p i) (p j)) :
    30 * (m.A^r).card ≤ (m.A^(26*r)).card := by
  have h := pack (range 30) (m.A^r) (m.A^(26*r)) (fun i x => o⁻¹ * (p i * x))
  rw [card_range] at h
  apply h
  · intro i hi x hx
    rw [← m.le_iff]
    have hi' := hp i (mem_range.mp hi)
    have hx' := m.one_le_iff.mpr hx
    have htri := m.tri o (p i) (p i*x)
    rw [m.right_step] at htri
    omega
  · intro i hi x hx j hj y hy he
    have hep := mul_left_cancel he
    have htri := m.tri (p i) (p i * x) (p j)
    rw [m.right_step,hep,m.flip (p j*y),m.right_step] at htri
    have hx' := m.one_le_iff.mpr hx
    have hy' := m.one_le_iff.mpr hy
    have hij : i = j := by
      rcases lt_trichotomy i j with h|h|h
      · have := hs _ _ h (mem_range.mp hj)
        omega
      · exact h
      · have hh := hs _ _ h (mem_range.mp hi)
        rw [m.flip] at hh
        omega
    subst j
    exact ⟨rfl,mul_left_cancel hep⟩

end Mark
end Occupation10.Structural
