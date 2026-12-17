import Mathlib.Data.Fintype.Prod
import Surface29.FiberRestriction
import Surface29.FiberSplit

/-!
# Passing to a genuine closed-surface fiber

For an arbitrary base action on the three-cone orbifold, the surface
action gives a subgroup with an explicit transversal. With a closed
surface base the resulting group has exactly the requested extension.
-/
set_option autoImplicit false
namespace Surface29.Fiber

theorem card_signs : Fintype.card Signs = 16 := by
  have hb : Fintype.card Bit = 2 := by decide +kernel
  simp [Signs,Fintype.card_prod,hb]

variable {B : Type} [Group B] (α : B →* MulAut O)

abbrev Restricted := Split (surfaceAction.comp α)

def includeRestricted : Restricted α →* Split α where
  toFun x := ⟨surfaceIn x.fiber,x.base⟩
  map_one' := by apply Split.ext <;> simp
  map_mul' x y := by apply Split.ext <;> simp

@[simp] theorem included_fiber (g : Restricted α) :
    (includeRestricted α g).fiber = surfaceIn g.fiber := rfl

@[simp] theorem included_base (g : Restricted α) :
    (includeRestricted α g).base = g.base := rfl

theorem include_injective : Function.Injective (includeRestricted α) := by
  intro x y h
  exact Split.ext (surface_injective (congrArg Split.fiber h)) (congrArg (fun g : Split α => g.base) h)

def trans (p : Signs) : Split α := ⟨representative p,1⟩

theorem index_left (g : Split α) : ∃ (p : Signs) (v : Restricted α),
    trans α p * includeRestricted α v = g := by
  obtain ⟨u,hu⟩ := factor_left g.fiber
  refine ⟨signs g.fiber,⟨u,g.base⟩,?_⟩
  apply Split.ext <;> simp [trans,hu]

theorem index_right (g : Split α) : ∃ (p : Signs) (v : Restricted α),
    includeRestricted α v * (trans α p)⁻¹ = g := by
  obtain ⟨p,v,h⟩ := index_left α g⁻¹
  exact ⟨p,v⁻¹,by rw [map_inv,← mul_inv_rev,h,inv_inv]⟩

theorem index_exact : Function.Bijective (fun p : Signs × Restricted α =>
    trans α p.1 * includeRestricted α p.2) := by
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ h
    have hf := congrArg Split.fiber h
    have hb := congrArg Split.base h
    simp only [Split.mul_fiber,Split.mul_base,trans,included_fiber,included_base,map_one,
      MulAut.one_apply,one_mul] at hf hb
    have hp : (a,u.fiber) = (b,v.fiber) := sheets.injective hf
    exact Prod.ext (congrArg (fun p : Signs × Surface 13 => p.1) hp) (Split.ext (congrArg Prod.snd hp) hb)
  · intro g
    obtain ⟨p,v,hv⟩ := index_left α g
    exact ⟨(p,v),hv⟩

theorem exact_extension {h : ℕ} (a : Surface h →* MulAut O) :
    Extension 13 h (Restricted a) := Split.extension _

theorem exact_extension_equiv {h : ℕ} (e : Surface h ≃* B) :
    Extension 13 h (Restricted α) := by
  let β := surfaceAction.comp α
  refine ⟨Split.inc β, e.symm.toMonoidHom.comp (Split.proj β), Split.inc_injective β,
    e.symm.surjective.comp (Split.proj_surjective β), ?_⟩
  intro g
  rw [← Split.exactness]
  change e.symm (Split.proj β g) = 1 ↔ _
  rw [← map_one e.symm]
  exact e.symm.injective.eq_iff

end Surface29.Fiber
