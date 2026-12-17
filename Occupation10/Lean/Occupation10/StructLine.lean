import Occupation10.StructTripod

/-! Lack of a third branch gives a uniform finite-scale approximation by a line. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset
noncomputable section
namespace Occupation10.Structural.Mark
variable {G : Type} [Group G] (m : Mark G)

def Narrow (r : ℕ) : Prop := (m.A^(26*r)).card < 30 * (m.A^r).card

theorem near_segment {r n N : ℕ} (hr : 2 ≤ r) (hn : m.Narrow r) (hN : 2*n + 25*r ≤ N)
    {p : ℕ → G} (hp : m.Geo p (2*N)) (hpN : p N = 1)
    {x : G} (hx : m.d 1 x ≤ n) : ∃ i, i ≤ 2*N ∧ m.d (p i) x ≤ 25*r := by
  obtain ⟨c,hc,hmin⟩ := (range (2*N+1)).exists_min_image (fun i => m.d (p i) x)
    ⟨N,mem_range.mpr (by omega)⟩
  have hc' : c ≤ 2*N := Nat.le_of_lt_succ (mem_range.mp hc)
  have hcmin : m.d (p c) x ≤ n := by
    have h := hmin N (mem_range.mpr (by omega))
    rw [hpN] at h
    exact h.trans hx
  refine ⟨c,hc',?_⟩
  by_contra! hd
  obtain ⟨q,hq0,hqD,hq⟩ := m.segment (p c) x
  have hcN := m.geo_bounds hp hc' (show N ≤ 2*N by omega)
  have hdist : m.d (p c) (p N) ≤ 2*n := by
    rw [hpN]
    have h := m.tri (p c) x 1
    rw [m.flip x 1] at h
    omega
  apply hn.not_ge
  apply m.tripod hr hp hq hq0 (by omega) (by omega) hd.le
  intro i hi a ha
  have hl := hmin i (mem_range.mpr (by omega))
  have ht := m.tri (p i) (q a) x
  have hh := hq a _ ha le_rfl
  rw [hqD] at hh
  omega

theorem finite_cover [Infinite G] {r : ℕ} (hr : 2 ≤ r) (hn : m.Narrow r) (n : ℕ) :
    ∃ (N : ℕ) (p : ℕ → G), N = 2*n+25*r ∧ m.Geo p (2*N) ∧
      ∀ x : G, m.d 1 x ≤ n → ∃ i ≤ 2*N, m.d (p i) x ≤ 25*r := by
  let N := 2*n+25*r
  obtain ⟨p,h0,hp⟩ := m.centered N
  exact ⟨N,p,rfl,hp,fun _ hx => m.near_segment hr hn le_rfl hp h0 hx⟩

theorem linear [Infinite G] {r : ℕ} (hr : 2 ≤ r) (hn : m.Narrow r) :
    ∃ C : ℕ, ∀ n : ℕ, (m.A^n).card ≤ C*(n+1) := by
  refine ⟨(50*r+5)*(m.A^(25*r)).card, fun n => ?_⟩
  obtain ⟨N,p,hN,_,hp⟩ := m.finite_cover hr hn n
  have hc : (m.A^n).card ≤ (range (2*N+1) ×ˢ (m.A^(25*r))).card := by
    apply card_le_card_of_surjOn (fun q => p q.1 * q.2)
    intro x hx
    obtain ⟨i,hi,hd⟩ := hp x (m.one_le_iff.mpr hx)
    exact ⟨(i,(p i)⁻¹*x),mem_product.mpr ⟨mem_range.mpr (by omega),m.le_iff.mp hd⟩,
      mul_inv_cancel_left _ _⟩
  rw [card_product,card_range] at hc
  refine hc.trans ?_
  rw [mul_right_comm]
  apply Nat.mul_le_mul_right
  rw [hN]
  nlinarith

def Approx (e : ℕ) (f : G → ℕ) (x y : G) : Prop :=
  f x ≤ f y + m.d x y + e ∧ f y ≤ f x + m.d x y + e ∧
    (m.d x y + f x ≤ f y + e ∨ m.d x y + f y ≤ f x + e)

theorem approximate [Infinite G] {r : ℕ} (hr : 2 ≤ r) (hn : m.Narrow r) (n : ℕ) :
    ∃ f : G → ℕ, ∀ x : G, m.d 1 x ≤ n → ∀ y : G, m.d 1 y ≤ n → m.Approx (50*r) f x y := by
  obtain ⟨N,p,_,hp,hc⟩ := m.finite_cover hr hn n
  let f (x : G) := if h : m.d 1 x ≤ n then Classical.choose (hc x h) else 0
  have hf : ∀ x : G, m.d 1 x ≤ n → f x ≤ 2*N ∧ m.d (p (f x)) x ≤ 25*r := by
    intro x hx
    dsimp [f]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (hc x hx)
  refine ⟨f,fun x hx y hy ↦ ?_⟩
  obtain ⟨hx1,hx2⟩ := hf x hx
  obtain ⟨hy1,hy2⟩ := hf y hy
  have hab := m.geo_bounds hp hx1 hy1
  have h1 := m.tri (p (f x)) x (p (f y))
  have h2 := m.tri x y (p (f y))
  rw [m.flip y] at h2
  have h3 := m.tri x (p (f x)) y
  rw [m.flip x (p (f x))] at h3
  have h4 := m.tri (p (f x)) (p (f y)) y
  unfold Approx
  omega

end Occupation10.Structural.Mark
