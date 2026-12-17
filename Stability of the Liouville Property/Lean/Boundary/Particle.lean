import Boundary.State

/-!
# Labeled permutations and one particle

The generators act on the product of the vector spaces at all sites.
For the projection onto a single particle, every generator permutes sites,
hence a column supported at one site remains supported at one site.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor Ray

variable {J U : Type} [AddCommGroup U] [Module F U]
variable (G : Ray.Geometry J) (h : J → Bool → Tensor.Aut U)
variable (hr : ∀ j b, h j (!b) = (h j b)⁻¹)

theorem label_rev (m : Mark J) (hr : ∀ j b, h j (!b) = (h j b)⁻¹) :
    label h (revMark m) = (label h m)⁻¹ := by
  rcases m with _|⟨j,b⟩
  · simp [label]
  · exact hr _ _

def colorMap (c : Color) : (Vertex J → U) →ₗ[F] (Vertex J → U) where
  toFun f x := label h (G.step x c).2 (f (G.step x c).1)
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp

theorem colorMap_apply (c : Color) (f : Vertex J → U) (x : Vertex J) :
    colorMap G h c f x = label h (G.step x c).2 (f (G.step x c).1) := rfl

theorem colorMap_twice (hr : ∀ j b, h j (!b) = (h j b)⁻¹) (c : Color) :
    Function.Involutive (colorMap G h c) := by
  intro f
  funext x
  rw [colorMap_apply, colorMap_apply, G.step_undo, label_rev h _ hr]
  simp

def colorAction (hr : ∀ j b, h j (!b) = (h j b)⁻¹) (c : Color) :
    Tensor.Aut (Vertex J → U) :=
  LinearEquiv.ofInvolutive (colorMap G h c) (colorMap_twice G h hr c)

theorem color_apply (c : Color) (f : Vertex J → U) (x : Vertex J) :
    colorAction G h hr c f x = label h (G.step x c).2 (f (G.step x c).1) := rfl

theorem color_sq (c : Color) : colorAction G h hr c * colorAction G h hr c = 1 :=
  LinearEquiv.ext (colorMap_twice G h hr c)

def site (x : Vertex J) : U →ₗ[F] (Vertex J → U) where
  toFun u y := if y = x then u else 0
  map_add' u v := by ext y; by_cases hy : y = x <;> simp [hy]
  map_smul' a u := by ext y; by_cases hy : y = x <;> simp [hy]

theorem site_apply (x : Vertex J) (u : U) (y : Vertex J) :
    site x u y = if y = x then u else 0 := rfl

@[simp] theorem site_self (x : Vertex J) (u : U) : site x u x = u := by simp [site_apply]

def atOrigin (v : U) : Vertex J → U := site root v

theorem color_site (c : Color) (x : Vertex J) (u : U) :
    colorAction G h hr c (site (G.step x c).1 u) =
      site x (label h (G.step x c).2 u) := by
  funext y
  by_cases hy : y = x
  · subst y
    rw [color_apply,site_self,site_self]
  · have hn : (G.step y c).1 ≠ (G.step x c).1 := by
      intro he
      have hu := congrArg (fun z => (G.step z c).1) he
      exact hy (by simpa only [G.step_undo] using hu)
    simp only [color_apply,site_apply,hy,hn,ite_false,map_zero]

variable (v : U)

theorem eval_mem (l : List (Option Color)) (x : Vertex J) {u : Vertex J → U}
    (hu : u ∈ space (colorAction G h hr) (atOrigin v) l) :
    u x ∈ particleSpace G h v x l := by
  induction l generalizing x u with
  | nil =>
    rw [space, Submodule.mem_bot] at hu
    simp [hu,particleSpace]
  | cons a l ih =>
    cases a with
    | none =>
      rw [space] at hu
      obtain ⟨_,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [particleSpace, Pi.add_apply, Pi.smul_apply, atOrigin, site_apply]
      by_cases hx : x = root
      · rw [ite_eq_left hx, ite_eq_left hx]
        exact Submodule.mem_sup.mpr
          ⟨_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,_,ih x hw,rfl⟩
      · rw [ite_eq_right hx, ite_eq_right hx, smul_zero, zero_add]
        exact ih x hw
    | some a =>
      rw [space] at hu
      obtain ⟨w,hw,rfl⟩ := hu
      rw [particleSpace]
      exact Submodule.mem_map.mpr ⟨_, ih (G.step x a).1 hw, rfl⟩

theorem site_mem (l : List (Option Color)) (x : Vertex J) {u : U}
    (hu : u ∈ particleSpace G h v x l) :
    site x u ∈ space (colorAction G h hr) (atOrigin v) l := by
  induction l generalizing x u with
  | nil =>
    rw [particleSpace,Submodule.mem_bot] at hu
    simp [hu,space]
  | cons a l ih =>
    cases a with
    | none =>
      rw [particleSpace] at hu
      rw [space]
      by_cases hx : x = root
      · subst x
        rw [ite_eq_left rfl] at hu
        obtain ⟨_,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [map_add, map_smul]
        exact Submodule.mem_sup.mpr
          ⟨_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,_,ih _ hw,rfl⟩
      · rw [ite_eq_right hx] at hu
        exact Submodule.mem_sup.mpr ⟨0,Submodule.zero_mem _,_,ih x hu,zero_add _⟩
    | some a =>
      rw [particleSpace] at hu
      obtain ⟨w,hw,rfl⟩ := hu
      rw [space]
      exact Submodule.mem_map.mpr ⟨_, ih _ hw, color_site G h hr a x w⟩

theorem survives_particle (l : List (Option Color)) :
    survives (colorAction G h hr) (atOrigin v) l =
      flag (v ∉ particleSpace G h v root l) := by
  unfold survives
  have he : atOrigin v ∈ space (colorAction G h hr) (atOrigin v) l ↔
      v ∈ particleSpace G h v root l := by
    constructor
    · intro hm
      simpa only [atOrigin,site_self] using eval_mem G h hr v l root hm
    · exact site_mem G h hr v l root
  rw [he]

theorem survives_run (l : List (Option Color)) :
    survives (colorAction G h hr) (atOrigin v) l =
      (pivotMachine h hr v).run G root (initial v) l :=
  (survives_particle G h hr v l).trans (run_initial h hr v G l).symm

end LiouvilleProblem.Boundary
