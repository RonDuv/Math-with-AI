import Ray
import Boundary.Writes

/-! Distinctness of the eight elements of the generating support. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Witness
open Classical RankTest Tensor Boundary Ray Equiv

variable {J U : Type} [AddCommGroup U] [Module F U]
variable (G : Ray.Geometry J)

private def pick (t : Option Bool) : Option Color → Option Bool
  | none => none
  | some (u,b) => if u=t then some b else none

theorem line_eq {c d : Option Color} (he : (G.go root c).1 = (G.go root d).1) :
    pick none c = pick none d := by
  have h : G.locate 0 = none := G.locate_none fun j hj => by
    have := G.pos_pos j
    omega
  rcases c with _|⟨_|u,b⟩ <;> rcases d with _|⟨_|t,e⟩ <;>
    first | rfl | (try cases b)
  all_goals try cases e
  all_goals simp_all [pick,root,Ray.Geometry.go,Ray.Geometry.step,Ray.advance]

theorem cycle_eq (j : J) {c d : Option Color}
    (he : (G.go (.inr (j,2)) c).1 = (G.go (.inr (j,2)) d).1) :
    pick (some (G.kind j)) c = pick (some (G.kind j)) d := by
  let pos : Option Bool → ℕ
    | none => 2
    | some b => if b then 3 else 1
  have ht := G.len_ge j
  have aux (s : Option Color) : (G.go (.inr (j,2)) s).1 =
      .inr (j,pos (pick (some (G.kind j)) s)) := by
    rcases s with _|⟨_|u,b⟩
    · rfl
    · rfl
    by_cases h : u = G.kind j
    · subst u
      cases b <;> simp [Ray.Geometry.go,Ray.Geometry.step,Ray.Geometry.atCycle, pick,
        pos, show 2 < G.len j by omega, show 3 < G.len j by omega, show 1 < G.len j by omega,
        show phase 2 = true by rfl]
    · simp [Ray.Geometry.go, Ray.Geometry.step, pick, pos, h, Ne.symm h]
  rw [aux,aux] at he
  have hi : Function.Injective pos := by
    rintro (_|(_|_)) (_|(_|_)) <;> simp [pos]
  exact hi (congrArg Prod.snd (Sum.inr.inj he))

theorem go_inj (hk : Function.Surjective G.kind) {c d : Option Color}
    (he : ∀ x, (G.go x c).1 = (G.go x d).1) : c = d := by
  have key (t : Option Bool) : pick t c = pick t d := by
    cases t with
    | none => exact line_eq G (he _)
    | some b =>
      obtain ⟨j,rfl⟩ := hk b
      exact cycle_eq G j (he _)
  rcases c with _|⟨t,b⟩ <;> rcases d with _|⟨u,e⟩
  · rfl
  · simpa [pick] using key u
  · simpa [pick] using key t
  · by_cases h : u=t
    · subst u
      simpa [pick] using key t
    · simpa [pick,h] using key t


variable (h : J → Bool → Tensor.Aut U) (hr : ∀ j b, h j (!b) = (h j b)⁻¹)
variable {v : U}

theorem projected (c : Option Color) (u : Vertex J → U) (x : Vertex J) :
    linear (projection (colorAction G h hr) c) u x =
      label h (G.go x c).2 (u (G.go x c).1) := by
  cases c <;> rfl

theorem projected_inj (hk : Function.Surjective G.kind) (hv : v ≠ 0) :
    Function.Injective (fun c => linear (projection (colorAction G h hr) c)) := by
  intro c d he
  apply go_inj G hk
  intro x
  by_contra hcd
  let u := site (G.go x c).1 v
  have hc := congrArg (fun g : Perm (Vertex J → U) => g u x) he
  dsimp only at hc
  rw [projected,projected] at hc
  simp only [u,site_self,site_apply,ite_eq_right (Ne.symm hcd), map_zero] at hc
  exact hv ((label h (G.go x c).2).injective (hc.trans (map_zero _).symm))


abbrev Token := Option (Option Color)

def expand : Token → Option Color × Bool
  | none => (none,true)
  | some c => (c,false)

theorem all_letters {V : Type} [AddCommGroup V] [Module F V] (g : Color → Tensor.Aut V)
    (z : V) (a : Option Color × Bool) :
    ∃ t : Token, symbol g z (expand t) = symbol g z a := by
  rcases a with ⟨_|c,b⟩
  · cases b
    · exact ⟨some none,rfl⟩
    · exact ⟨none,rfl⟩
  · exact ⟨some (some c),rfl⟩

theorem distinct (hk : Function.Surjective G.kind) (hv : v ≠ 0) :
    Function.Injective (fun t => symbol (colorAction G h hr) (atOrigin v) (expand t)) := by
  have hp := projected_inj G h hr hk hv
  have hne (c : Option Color) :
      shift (atOrigin (J:=J) v) ≠ linear (projection (colorAction G h hr) c) := by
    intro he
    have hz := congrArg (fun g : Perm (Vertex J → U) => g 0 root) he
    simp [atOrigin] at hz
    exact hv hz
  have hx (c : Option Color) :
      symbol (colorAction G h hr) (atOrigin v) (expand (some c)) =
        linear (projection (colorAction G h hr) c) := by cases c <;> rfl
  rintro (_|c) (_|d) he <;> dsimp only at he
  · rfl
  · rw [hx] at he
    exact (hne d he).elim
  · rw [hx] at he
    exact (hne c he.symm).elim
  · rw [hx,hx] at he
    exact congrArg some (hp he)

theorem both_kinds {C : ℕ → Alphabet} (d : Tensor.Geometry C) :
    Function.Surjective d.ray.kind := by
  have hn : Nonempty (C 0).A := by
    by_contra! h
    have hn := (C 0).normP
    simp at hn
  obtain ⟨a⟩ := hn
  exact fun b => ⟨⟨0,a,b⟩,rfl⟩

end LiouvilleProblem.Witness
