import Boundary.Lines
import Boundary.Particle

/-!
# Deterministic motion on periodic pieces of the graph

On the good event a particle sufficiently far from every joint sees
a single periodic line. Its final position is determined by one of the
six recorded displacements, with trivial label.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor Ray

variable {J U : Type} [AddCommGroup U] [Module F U]
variable (G : Ray.Geometry J) (h : J → Bool → Tensor.Aut U)

/-- Final vertex and accumulated label, starting at the given initial site. -/
def travel : Vertex J → Word → Vertex J × Tensor.Aut U
  | x, [] => (x,1)
  | x, s :: l =>
      let out := travel (G.go x s).1 l
      (out.1, label h (G.go x s).2 * out.2)

theorem travel_cons (x : Vertex J) (s : Option Color) (l : Word) :
    travel G h x (s::l) =
      ((travel G h (G.go x s).1 l).1,
        label h (G.go x s).2 * (travel G h (G.go x s).1 l).2) := by
  rw [travel]

theorem motion_apply (hr : ∀ j b, h j (!b) = (h j b)⁻¹) (l : Word)
    (f : Vertex J → U) (x : Vertex J) :
    motion (colorAction G h hr) l f x =
      (travel G h x l).2 (f (travel G h x l).1) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | none => simp [travel_cons,Ray.Geometry.go,label,motion,ih]
    | some c =>
      rw [motion, mul_apply_eq_comp, color_apply, ih]
      simp only [travel_cons, Ray.Geometry.go, mul_apply_eq_comp]

theorem motion_of_travel (hr : ∀ j b, h j (!b) = (h j b)⁻¹) {l r : Word}
    (he : ∀ x, travel G h x l = travel G h x r) :
    motion (colorAction G h hr) l = motion (colorAction G h hr) r := by
  ext f x
  rw [motion_apply, motion_apply, he]

theorem travel_fixed (x : Vertex J) (l : Word)
    (hx : ∀ s, G.go x s = (x,none)) : travel G h x l = (x,1) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [travel_cons, hx, ih, label, one_mul]

theorem travel_unused (j : J) (d : ℕ) (hd : ¬(0 < d ∧ d < G.len j)) (l : Word) :
    travel G h (.inr (j,d)) l = (.inr (j,d),1) := by
  apply travel_fixed
  rintro (_|⟨_|t,b⟩)
  · rfl
  · rfl
  · have hu : ¬ (0 < d ∧ d < G.len j ∧ G.kind j = t) := fun h => hd ⟨h.1,h.2.1⟩
    simp only [Ray.Geometry.go, Ray.Geometry.step, hu, ite_false]

theorem travel_line (R : ℕ) (t : Option Bool) (z : ℤ) (embed : ℤ → Vertex J)
    (localStep : ∀ d, within R d → ∀ s, within R (d + bump t (phase (z+d)) s) →
      G.go (embed d) s = (embed (d + bump t (phase (z+d)) s),none))
    (l : Word) (d : ℤ) (hl : bounded R t (phase (z+d)) d l) :
    travel G h (embed d) l = (embed (d + displacement t (phase (z+d)) l),1) := by
  induction l generalizing d with
  | nil => simp [travel,displacement]
  | cons s l ih =>
    have hb := hl.2
    have he := localStep d hl.1 s (bounded_now hb)
    rw [← phase_after, add_assoc] at hb
    rw [travel_cons, he]
    simp only [ih _ hb, label, one_mul]
    rw [displacement, ← phase_after, show z + d + bump t (phase (z+d)) s =
      z + (d + bump t (phase (z+d)) s) from add_assoc _ _ _, ← add_assoc d]

theorem go_horizontal (z : ℤ) (hz : G.locate z = none) (s : Option Color) :
    G.go (.inl z) s = (.inl (z + bump none (phase z) s),none) := by
  rcases s with _|⟨_|t,b⟩
  · simp [Ray.Geometry.go,bump]
  · by_cases hb : phase z = b <;>
      simp [Ray.Geometry.go, Ray.Geometry.step_horizontal, bump, advance,hb,sub_eq_add_neg]
  · simp [Ray.Geometry.go,Ray.Geometry.step,hz,bump]

theorem travel_horizontal (R : ℕ) (z : ℤ) (l : Word) (hl : safe R l)
    (hz : ∀ d, within R d → G.locate (z+d) = none) :
    travel G h (.inl z) l = (.inl (z + displacement none (phase z) l),1) := by
  have he := travel_line G h R none z (fun d => .inl (z+d))
    (fun d hd s _ => by rw [go_horizontal G _ (hz d hd), add_assoc]) l 0
  simpa using he (hl _ _)

theorem go_vertical (j : J) (z : ℤ) (hz : 0 < z) (hu : z < G.len j)
    (s : Option Color) (hp : 0 < z + bump (some (G.kind j)) (phase z) s)
    (hq : z + bump (some (G.kind j)) (phase z) s < G.len j) :
    G.go (.inr (j,z.toNat)) s =
      (.inr (j,(z + bump (some (G.kind j)) (phase z) s).toNat),none) := by
  rcases s with _|⟨_|t,b⟩
  · simp [Ray.Geometry.go,bump]
  · simp [Ray.Geometry.go,Ray.Geometry.step,bump]
  by_cases he : G.kind j = t
  · subst t
    rw [Ray.Geometry.go, G.step_inside j (by omega) (by omega), Int.toNat_of_nonneg hz.le]
    by_cases hb : phase z = b
    · simp only [bump,ite_true,hb] at hq ⊢
      rw [G.inside_cycle j (by omega) (by omega)]
      congr 3
      omega
    · simp only [bump,ite_true,hb,ite_false] at hp ⊢
      rw [G.inside_cycle j (by omega) (by omega), ite_eq_right (show z.toNat ≠ 1 by omega)]
      congr 3
      omega
  · simp [Ray.Geometry.go,Ray.Geometry.step,bump,he,Ne.symm he]

theorem travel_vertical (R : ℕ) (j : J) (d : ℕ) (l : Word) (hl : safe R l)
    (hp : R < d) (hq : d + R < G.len j) :
    travel G h (.inr (j,d)) l =
      (.inr (j,((d : ℤ) + displacement (some (G.kind j)) (phase d) l).toNat),1) := by
  have he := travel_line G h R (some (G.kind j)) d
    (fun z => .inr (j,((d : ℤ)+z).toNat)) (by
      intro z hz s hs
      unfold within at hz hs
      rw [go_vertical G j _ (by omega) (by omega) s (by omega) (by omega), add_assoc]) l 0
  simpa using he (hl _ _)

end LiouvilleProblem.Boundary
