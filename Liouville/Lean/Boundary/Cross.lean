import Boundary.Paths

/-!
# The model at a distant attachment

Use horizontal and vertical coordinates, with at least one coordinate
zero. On this model the label is a difference of potentials, so the
final point determines the label for every attachment of the same type.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor Ray

abbrev Cross := ℤ × ℤ

def fits (r : ℕ) (p : Cross) : Prop :=
  within r p.1 ∧ within r p.2 ∧ (p.1 = 0 ∨ p.2 = 0)

def crossStep (t : Bool) (p : Cross) : Option Color → Cross
  | none => p
  | some (none,b) => if p.2 = 0 then (advance b p.1,0) else p
  | some (some u,b) => if p.1 = 0 ∧ t = u then (0,advance b p.2) else p

def crossFollow (t : Bool) : Cross → Word → Cross
  | p, [] => p
  | p, s :: l => crossFollow t (crossStep t p s) l

theorem within_mono {r m : ℕ} (hr : r ≤ m) {z : ℤ} (hz : within r z) :
    within m z := by unfold within at *; omega

theorem fits_mono {r m : ℕ} (hr : r ≤ m) {p : Cross} (hp : fits r p) :
    fits m p := ⟨within_mono hr hp.1, within_mono hr hp.2.1,hp.2.2⟩

theorem fits_step (t : Bool) (s : Option Color) {r : ℕ} {p : Cross} (hp : fits r p) :
    fits (r+1) (crossStep t p s) := by
  have h (z : ℤ) (b : Bool) (hz : within r z) : within (r+1) (advance b z) := by
    unfold within at *
    unfold advance
    split <;> omega
  rcases s with _|⟨_|u,b⟩
  · exact fits_mono (Nat.le_succ r) hp
  · simp only [crossStep]
    split
    · exact ⟨h _ _ hp.1, by unfold within; omega, Or.inr rfl⟩
    · exact fits_mono (Nat.le_succ r) hp
  · simp only [crossStep]
    split
    · exact ⟨by unfold within; omega, h _ _ hp.2.1, Or.inl rfl⟩
    · exact fits_mono (Nat.le_succ r) hp

theorem fits_follow (t : Bool) (l : Word) {r : ℕ} {p : Cross} (hp : fits r p) :
    fits (r + l.length) (crossFollow t p l) := by
  induction l generalizing r p with
  | nil => exact hp
  | cons s l ih =>
    rw [crossFollow,List.length_cons,show r+(l.length+1) = r+1+l.length by omega]
    exact ih (fits_step t s hp)

variable {J U : Type} [AddCommGroup U] [Module F U]
variable (G : Ray.Geometry J) (h : J → Bool → Tensor.Aut U)

def crossVertex (j : J) (p : Cross) : Vertex J :=
  if p.2 = 0 then .inl ((G.pos j : ℤ)+p.1)
  else if 0 < p.2 then .inr (j,p.2.toNat)
  else .inr (j,((G.len j : ℤ)+p.2).toNat)

def potential (j : J) (y : ℤ) : Tensor.Aut U := if 0 < y then h j true else 1

/-- Conditions for viewing a ball around this attachment as the universal cross. -/
structure Isolated (n : ℕ) (j : J) : Prop where
  even : G.pos j % 2 = 0
  long : 2*n+2 < G.len j
  alone : ∀ x : ℤ, within (2*n) x → x ≠ 0 → G.locate (G.pos j + x) = none

theorem phase_even_add (a : ℕ) (ha : a % 2 = 0) (x : ℤ) :
    phase ((a : ℤ) + x) = phase x := by
  unfold phase
  have h : ((a : ℤ) + x) % 2 = x % 2 := by omega
  simp [h]

theorem vertical_zero (j : J) (b : Bool) :
    (G.step (crossVertex G j (0,0)) (some (G.kind j),b)).1 =
      crossVertex G j (0,advance b 0) ∧
    label h (G.step (crossVertex G j (0,0)) (some (G.kind j),b)).2 =
      (potential h j 0)⁻¹ * potential h j (advance b 0) := by
  have hl := G.len_ge j
  cases b <;>
    simp [crossVertex,advance,Ray.Geometry.step,Ray.Geometry.depart,potential,label]
  omega

theorem vertical_positive (hr : ∀ j b, h j (!b) = (h j b)⁻¹) (j : J) (b : Bool)
    (y : ℤ) (hy : 0 < y) (hu : y+1 < G.len j) :
    (G.step (crossVertex G j (0,y)) (some (G.kind j),b)).1 =
      crossVertex G j (0,advance b y) ∧
    label h (G.step (crossVertex G j (0,y)) (some (G.kind j),b)).2 =
      (potential h j y)⁻¹ * potential h j (advance b y) := by
  have hx : crossVertex G j (0,y) = .inr (j,y.toNat) := by simp [crossVertex,hy,hy.ne']
  rw [hx, G.step_inside j (by omega) (by omega), Int.toNat_of_nonneg hy.le]
  by_cases hb : phase y = b
  · rw [ite_eq_left hb, G.inside_cycle j (by omega) (by omega)]
    have hs : 0 < y+1 := by omega
    simp [advance,hb,potential,hy,hs,crossVertex,hs.ne',label]
    omega
  · rw [ite_eq_right hb]
    by_cases he : y = 1
    · subst y
      have hi : h j false = (h j true)⁻¹ := hr j true
      simp [advance,hb,Ray.Geometry.joint,potential,crossVertex,label,hi]
    · rw [G.inside_cycle j (by omega) (by omega), ite_eq_right (show y.toNat ≠ 1 by omega)]
      have hs : 0 < y-1 := by omega
      simp [advance,hb,potential,hy,crossVertex,hs.ne',label]
      omega

theorem vertical_negative (j : J) (b : Bool) (y : ℤ)
    (hy : y < 0) (hu : 1 < G.len j + y) :
    (G.step (crossVertex G j (0,y)) (some (G.kind j),b)).1 =
      crossVertex G j (0,advance b y) ∧
    label h (G.step (crossVertex G j (0,y)) (some (G.kind j),b)).2 =
      (potential h j y)⁻¹ * potential h j (advance b y) := by
  have hx : crossVertex G j (0,y) = .inr (j,(G.len j + y).toNat) := by
    simp [crossVertex,hy.ne,not_lt.mpr hy.le]
  rw [hx, G.step_inside j (by omega) (by omega), Int.toNat_of_nonneg (by omega),
    phase_even_add _ (G.len_even _)]
  by_cases hb : phase y = b
  · rw [ite_eq_left hb]
    by_cases he : y = -1
    · rw [show (G.len j + y).toNat + 1 = G.len j by omega, G.end_cycle]
      subst y
      simp [advance,hb,Ray.Geometry.joint,potential,crossVertex,label]
    · rw [G.inside_cycle j (by omega) (by omega)]
      have hs : y+1 < 0 := by omega
      simp [advance,hb,potential,not_lt.mpr hy.le,not_lt.mpr hs.le,crossVertex,hs.ne,label]
      omega
  · rw [ite_eq_right hb, G.inside_cycle j (by omega) (by omega),
      ite_eq_right (show (G.len j + y).toNat ≠ 1 by omega)]
    have hs : y-1 < 0 := by omega
    simp only [advance,hb,ite_false,potential,not_lt.mpr hy.le,not_lt.mpr hs.le,
      crossVertex,hs.ne,label,inv_one,one_mul]
    constructor
    · congr 3
      omega
    · trivial

theorem vertical_move (hr : ∀ j b, h j (!b) = (h j b)⁻¹) (j : J) (b : Bool)
    (y : ℤ) {n : ℕ} (hj : Isolated G n j) (hy : within (2*n) y) :
    (G.step (crossVertex G j (0,y)) (some (G.kind j),b)).1 =
      crossVertex G j (0,advance b y) ∧
    label h (G.step (crossVertex G j (0,y)) (some (G.kind j),b)).2 =
      (potential h j y)⁻¹ * potential h j (advance b y) := by
  have hl := hj.long
  unfold within at hy
  rcases lt_trichotomy y 0 with hlt|rfl|hgt
  · exact vertical_negative G h j b y hlt (by omega)
  · exact vertical_zero G h j b
  · exact vertical_positive G h hr j b y hgt (by omega)

end LiouvilleProblem.Boundary
