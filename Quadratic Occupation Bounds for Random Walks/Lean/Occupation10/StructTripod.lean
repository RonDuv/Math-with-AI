import Occupation10.StructMetric

/-! A third branch of a long geodesic forces uniform growth. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset
noncomputable section
namespace Occupation10.Structural.Mark
variable {G : Type} [Group G] (m : Mark G)

private def jump (r i : ℕ) := (2*r+1)*i

private theorem sep {r i j : ℕ} (h : i < j) : jump r i + 2*r < jump r j := by
  have := Nat.mul_le_mul_left (2*r+1) h
  rw [Nat.mul_succ] at this
  unfold jump
  omega

private theorem short {r i : ℕ} (hr : 2 ≤ r) (hi : i ≤ 10) : jump r i ≤ 25*r := by
  have := Nat.mul_le_mul_left (2*r+1) hi
  unfold jump
  omega

theorem tripod {p q : ℕ → G} {N D c r : ℕ} (hr : 2 ≤ r)
    (hp : m.Geo p N) (hq : m.Geo q D) (hq0 : q 0 = p c)
    (hl : 25*r ≤ c) (hu : c + 25*r ≤ N) (hd : 25*r ≤ D)
    (hne : ∀ i ≤ N, ∀ a ≤ D, a ≤ m.d (p i) (q a)) :
    30 * (m.A^r).card ≤ (m.A^(26*r)).card := by
  let u (i : ℕ) := c - jump r 10 + jump r i
  let v (i : ℕ) := jump r (i-19)
  let x (i : ℕ) := if i < 20 then p (u i) else q (v i)
  have hu' : ∀ i < 20, u i ≤ N ∧ u i ≤ c+25*r ∧ c ≤ u i+25*r := by
    intro i hi
    have h := short hr (show 10 ≤ 10 by decide)
    have hh := sep (r:=r) (show i < 20 from hi)
    have he : jump r 20 = 2 * jump r 10 := by unfold jump; ring
    dsimp [u]
    omega
  have hv : ∀ i < 30, 20 ≤ i → v i ≤ 25*r ∧ 2*r < v i := by
    intro i hi hlo
    have h := short hr (show i-19 ≤ 10 by omega)
    have hh := sep (r:=r) (show 0 < i-19 by omega)
    dsimp [v]
    omega
  apply m.packed (o:=p c) (p:=x)
  · intro i hi
    by_cases h : i < 20
    · rw [show x i = p (u i) by simp [x,h]]
      obtain ⟨h1,h2,h3⟩ := hu' i h
      have := m.geo_bounds hp (show c ≤ N by omega) h1
      omega
    · rw [show x i = q (v i) by simp [x,h],← hq0]
      have hv' := (hv i hi (by omega)).1
      rw [hq 0 (v i) (by omega) (by omega)]
      omega
  · intro i j hij hj
    have hi : i < 30 := by omega
    by_cases hj' : j < 20
    · have hi' : i < 20 := by omega
      have h := sep (r:=r) hij
      have hh : u i + 2*r < u j := by dsimp [u]; omega
      simp only [x,ite_eq_left hi',ite_eq_left hj']
      rw [hp _ _ (by omega) (hu' j hj').1]
      omega
    have hjv := hv j hj (by omega)
    by_cases hi' : i < 20
    · simp only [x,ite_eq_left hi',ite_eq_right hj']
      exact hjv.2.trans_le (hne _ (hu' i hi').1 _ (hjv.1.trans hd))
    · have h := sep (r:=r) (show i-19 < j-19 by omega)
      have hh : v i + 2*r < v j := h
      simp only [x,ite_eq_right hi',ite_eq_right hj']
      rw [hq _ _ (by omega) (hjv.1.trans hd)]
      omega

end Occupation10.Structural.Mark
