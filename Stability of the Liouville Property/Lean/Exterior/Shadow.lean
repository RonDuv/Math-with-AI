module

public import Exterior.Stream

/-! # The polynomial part of a moving lattice -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
noncomputable section

variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

/-- All polynomial representatives of the residues. This puts the displacement
and the observed samples in a common vector space. -/
def shadow (g : Matrix ι ι k[X]) : Submodule k (ι → k[X]) :=
  (residues (rat g)).comap ((level k ι 0).mkQ ∘ₗ embed k ι)

theorem mem_shadow {g : Matrix ι ι k[X]} {x : ι → k[X]} :
    x ∈ shadow g ↔ ∃ v ∈ level k ι 0, rat g *ᵥ v - embed k ι x ∈ level k ι 0 := by
  rw [shadow, Submodule.mem_comap, mem_residues]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]

theorem shadow_rank (g : Matrix ι ι k[X]) :
    finrank k (shadow g) = disp (rat g) := by
  let f := (level k ι 0).mkQ ∘ₗ embed k ι
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    change (level k ι 0).mkQ (embed k ι x) = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    change x = 0
    funext i
    exact below_poly_zero_iff.mp (hx i)
  have hr : residues (rat g) ≤ f.range := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_residues.mp hx
    choose w hw using fun i => exists_poly_below_zero ((rat g *ᵥ v) i)
    exact ⟨w,((Submodule.Quotient.eq _).mpr hw).symm⟩
  have he := (Submodule.equivMapOfInjective f hi (shadow g)).finrank_eq
  rw [shadow, Submodule.map_comap_eq_of_le hr] at he
  exact he

@[simp] theorem shadow_one : shadow (1 : Matrix ι ι k[X]) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨v,hv,h⟩ := mem_shadow.mp hx
  rw [rat_one, one_mulVec] at h
  have hx' := (level k ι 0).sub_mem hv h
  rw [sub_sub_cancel] at hx'
  change x = 0
  funext i
  exact below_poly_zero_iff.mp (hx' i)

/-- Only the displacement of the last interval relative to its initial lattice
needs to be covered by a new translated window. -/
theorem shadow_mul (g : Matrix ι ι k[X]) {h : Matrix ι ι k[X]} {B : ℕ}
    (hh : ∀ i j, (h i j).natDegree ≤ B) :
    shadow (g*h) ≤ shadow g ⊔ (window k ι B).map (polyAct g) := by
  intro x hx
  obtain ⟨v,hv,hx⟩ := mem_shadow.mp hx
  rw [rat_mul, ← mulVec_mulVec] at hx
  have hw : rat h *ᵥ v ∈ level k ι 0 ⊔ (window k ι B).map (embed k ι) :=
    window_lattice hh (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
  obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hw
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hw
  refine Submodule.mem_sup.mpr ⟨x-polyAct g p, mem_shadow.mpr ⟨u,hu,?_⟩,
    polyAct g p, Submodule.mem_map.mpr ⟨p,hp,rfl⟩, sub_add_cancel _ _⟩
  rw [← he, mulVec_add] at hx
  rw [map_sub, embed_polyAct, sub_sub_eq_add_sub]
  exact hx

theorem shadow_le {h : Matrix ι ι k[X]} {B : ℕ}
    (hh : ∀ i j, (h i j).natDegree ≤ B) : shadow h ≤ window k ι B := by
  simpa using shadow_mul 1 hh

instance finite_shadow (g : Matrix ι ι k[X]) : Module.Finite k (shadow g) := by
  let B := Finset.univ.sup fun i => Finset.univ.sup fun j => (g i j).natDegree
  have hh : ∀ i j, (g i j).natDegree ≤ B :=
    fun i j => le_trans (Finset.le_sup (f := fun j => (g i j).natDegree)
      (Finset.mem_univ j)) (Finset.le_sup (f := fun i => Finset.univ.sup
        fun j => (g i j).natDegree) (Finset.mem_univ i))
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective (shadow_le hh))

theorem disp_le {g : Matrix ι ι k[X]} {B : ℕ} (hh : ∀ i j, (g i j).natDegree ≤ B) :
    disp (rat g) ≤ Fintype.card ι * B := by
  rw [← shadow_rank, ← rank_window k]
  exact Submodule.finrank_mono (shadow_le hh)

variable (E : Type) [Field E] [Algebra E k]

def shadowF (g : Matrix ι ι k[X]) : Submodule E (ι → k[X]) :=
  (shadow g).restrictScalars E

instance finite_shadowF [Module.Finite E k] (g : Matrix ι ι k[X]) :
    Module.Finite E (shadowF E g) := by
  have h : Module.Finite E (shadow g) := Module.Finite.trans k _
  exact h

@[simp] theorem shadowF_one : shadowF E (1 : Matrix ι ι k[X]) = ⊥ := by
  rw [shadowF, shadow_one, Submodule.restrictScalars_bot]

theorem shadowF_rank (g : Matrix ι ι k[X]) :
    finrank E (shadowF E g) = finrank E k * disp (rat g) := by
  rw [shadowF, rank_restrict, shadow_rank]

theorem shadowF_mul (g : Matrix ι ι k[X]) {h : Matrix ι ι k[X]} {B : ℕ}
    (hh : ∀ i j, (h i j).natDegree ≤ B) :
    shadowF E (g*h) ≤ shadowF E g ⊔ (win E k ι B).map (polyF E g) := by
  have he := Submodule.restrictScalars_mono E (shadow_mul g hh)
  rw [Submodule.restrictScalars_sup, Submodule.restrictScalars_map] at he
  exact he

end

end LiouvilleProblem.Exterior
