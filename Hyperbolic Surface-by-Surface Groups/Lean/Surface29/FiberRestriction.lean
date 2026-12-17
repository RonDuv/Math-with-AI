import Surface29.FiberLevel

/-!
# Restricting every orbifold automorphism to the characteristic surface

All morphisms are honest automorphisms. The choice used to write a
preimage is unique by the proved injectivity of the surface embedding.
-/
set_option autoImplicit false
namespace Surface29.Fiber

private theorem lift_exists (f : MulAut O) (v : Surface 13) :
    ∃ w, surfaceIn w = f (surfaceIn v) :=
  (surface_image _).mpr ((characteristic f _).mpr (signs_surfaceIn _))

noncomputable def onSurface (f : MulAut O) (v : Surface 13) :=
  Classical.choose (lift_exists f v)

@[simp] theorem onSurface_spec (f : MulAut O) (v : Surface 13) :
    surfaceIn (onSurface f v) = f (surfaceIn v) :=
  Classical.choose_spec (lift_exists f v)

noncomputable def restrictAut (f : MulAut O) : MulAut (Surface 13) where
  toFun := onSurface f
  invFun := onSurface f.symm
  left_inv v := by apply surface_injective; simp
  right_inv v := by apply surface_injective; simp
  map_mul' u v := by apply surface_injective; simp

@[simp] theorem restrict_spec (f : MulAut O) (v : Surface 13) :
    surfaceIn (restrictAut f v) = f (surfaceIn v) := onSurface_spec _ _

noncomputable def surfaceAction : MulAut O →* MulAut (Surface 13) where
  toFun := restrictAut
  map_one' := by
    apply MulEquiv.ext
    intro v
    apply surface_injective
    rw [restrict_spec]
    rfl
  map_mul' f g := by
    apply MulEquiv.ext
    intro v
    apply surface_injective
    rw [MulAut.mul_apply,restrict_spec,restrict_spec,restrict_spec,MulAut.mul_apply]

@[simp] theorem surfaceAction_spec (f : MulAut O) (v : Surface 13) :
    surfaceIn (surfaceAction f v) = f (surfaceIn v) := restrict_spec _ _

end Surface29.Fiber
