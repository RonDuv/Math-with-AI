import Boundary.Cross

/-! The cross model determines the entire labeled path near a distant joint. -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor Ray

variable {J U : Type} [AddCommGroup U] [Module F U]
variable (G : Ray.Geometry J) (h : J → Bool → Tensor.Aut U)
variable (hr : ∀ j b, h j (!b) = (h j b)⁻¹)

theorem cross_advance (a : ℕ) (ha : a % 2 = 0) (x : ℤ) (b : Bool) :
    advance b (a+x) = (a : ℤ) + advance b x := by
  unfold advance
  rw [phase_even_add a ha]
  split <;> omega

include hr in
theorem cross_go {n : ℕ} {j : J} (hj : Isolated G n j) {p : Cross}
    (hp : fits (2*n) p) (s : Option Color) :
    (G.go (crossVertex G j p) s).1 = crossVertex G j (crossStep (G.kind j) p s) ∧
    label h (G.go (crossVertex G j p) s).2 =
      (potential h j p.2)⁻¹ * potential h j (crossStep (G.kind j) p s).2 := by
  obtain ⟨x,y⟩ := p
  rcases s with _|⟨_|t,b⟩
  · simp [Ray.Geometry.go,crossStep,label]
  · by_cases hy : y = 0
    · subst y
      simp [Ray.Geometry.go,G.step_horizontal,crossVertex,crossStep,cross_advance _ hj.even,label]
    · by_cases hpos : 0 < y <;> simp [Ray.Geometry.go,Ray.Geometry.step,
        crossVertex,crossStep,hy,hpos,label]
  · by_cases hx : x = 0
    · subst x
      by_cases ht : G.kind j = t
      · subst t
        simp only [Ray.Geometry.go,crossStep,and_self,ite_true]
        exact vertical_move G h hr j b y hj hp.2.1
      · by_cases hy : y = 0
        · subst y
          simp [Ray.Geometry.go,Ray.Geometry.step,crossVertex,crossStep,ht,label]
        · by_cases hpos : 0 < y <;>
            simp [Ray.Geometry.go,Ray.Geometry.step,crossVertex,crossStep,hy,hpos,ht,label]
    · have hy : y = 0 := hp.2.2.resolve_left hx
      have hn := hj.alone x hp.1 hx
      subst y
      simp [Ray.Geometry.go,Ray.Geometry.step,crossVertex,crossStep,hx,hn,label]

include hr in
theorem travel_cross {n : ℕ} {j : J} (hj : Isolated G n j) {p : Cross}
    {r : ℕ} (hp : fits r p) (l : Word) (hl : r + l.length ≤ 2*n) :
    travel G h (crossVertex G j p) l =
      (crossVertex G j (crossFollow (G.kind j) p l),
        (potential h j p.2)⁻¹ * potential h j (crossFollow (G.kind j) p l).2) := by
  induction l generalizing r p with
  | nil => simp [travel,crossFollow]
  | cons s l ih =>
    have he := cross_go G h hr hj (fits_mono (by omega) hp) s
    have hi := ih (fits_step (G.kind j) s hp) (by simp only [List.length_cons] at hl; omega)
    rw [travel_cons,he.1,he.2,hi,crossFollow]
    simp [mul_assoc]

include hr in
theorem travel_cross_eq {n : ℕ} {j : J} (hj : Isolated G n j) {p : Cross}
    {r : ℕ} (hp : fits r p) (hl : r ≤ n) {l m : Word} (h₁ : l.length = n)
    (h₂ : m.length = n) (he : crossFollow (G.kind j) p l = crossFollow (G.kind j) p m) :
    travel G h (crossVertex G j p) l = travel G h (crossVertex G j p) m := by
  rw [travel_cross G h hr hj hp l (by omega), travel_cross G h hr hj hp m (by omega), he]

end LiouvilleProblem.Boundary
