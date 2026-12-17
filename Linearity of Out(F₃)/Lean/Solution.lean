import Problem
import OutF3.Quotient
import OutF3.Cube.Relations
import OutF3.Cube.Kernel
import OutF3.Cube.Linear

/-!
Linearity of the full outer automorphism group of the free group of rank three
over the complex numbers. The kernel assertion is on the actual automorphism
group, with one conjugator for the whole free group.
-/
set_option autoImplicit false
namespace OutF3

theorem cube_kernel (φ : MulAut F) : Cube.hom φ = 1 ↔ IsInner φ := by
  refine ⟨Cube.detects Cube.hom Cube.hom_E Cube.hom_flip φ, ?_⟩
  rintro ⟨g, hg⟩
  have h : φ = MulAut.conj g := MulEquiv.ext hg
  rw [h, Cube.hom_inner]

theorem solution_14112 :
    ∃ ρ : MulAut F →* Matrix.GeneralLinearGroup (Fin 14112) ℂ,
      ∀ φ : MulAut F, ρ φ = 1 ↔ IsInner φ := by
  obtain ⟨ρ, hρ⟩ := Cube.target_14112
  refine ⟨ρ.comp Cube.hom, fun φ => ?_⟩
  rw [MonoidHom.comp_apply, ← map_one ρ, hρ.eq_iff, cube_kernel]

theorem out_14112 :
    ∃ τ : Out →* Matrix.GeneralLinearGroup (Fin 14112) ℂ, Function.Injective τ := by
  obtain ⟨ρ,hρ⟩ := solution_14112
  have he : Inn = ρ.ker := Subgroup.ext fun φ => (mem_inn φ).trans (hρ φ).symm
  exact ⟨QuotientGroup.lift Inn ρ he.le, (QuotientGroup.injective_lift_iff Inn ρ he.le).mpr he⟩

theorem solution : LinearOverC := ⟨14112, by decide, solution_14112⟩

end OutF3
