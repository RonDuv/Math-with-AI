import OutF3.Cube.Frames
import OutF3.Braid.Linear

/-! The two block constructions, with the dimensions kept explicit. -/
set_option autoImplicit false
namespace OutF3.Cube
open OutF3.Braid

theorem labels_882 :
    ∃ ρ : Q7 →* Matrix.GeneralLinearGroup (Fin 882) ℂ, Function.Injective ρ := by
  have h := Wreath.linear_fixed (Fin 42) (d := 21) (by decide) braidRep braidRep_injective
  rw [Fintype.card_fin] at h
  obtain ⟨ρ,hρ⟩ := h
  exact ⟨ρ.comp embedQ7, hρ.comp embedQ7_injective⟩

theorem target_14112 :
    ∃ ρ : Target →* Matrix.GeneralLinearGroup (Fin 14112) ℂ, Function.Injective ρ := by
  obtain ⟨ρ,hρ⟩ := labels_882
  have h := Wreath.linear_fixed Frame (d := 882) (by decide) ρ hρ
  rw [show Fintype.card Frame = 16 by simp [Frame]] at h
  exact h

end OutF3.Cube
