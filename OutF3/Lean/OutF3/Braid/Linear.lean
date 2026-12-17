import OutF3.Braid.Descent
import OutF3.Wreath.Linear

/-! # Complex linearity of the full-twist quotient of the seven-strand braid group -/

namespace OutF3.Braid

theorem linear_mod_center : ∃ d : ℕ, 0 < d ∧
    ∃ ρ : B7 →* Matrix.GeneralLinearGroup (Fin d) ℂ,
      ∀ b : B7, ρ b = 1 ↔ b ∈ Subgroup.zpowers fullTwist := by
  obtain ⟨d, hd, ρ, hρ⟩ := Wreath.linear (Fin 42) linear_B7
  refine ⟨d, hd, ρ.comp corrected, fun b => ?_⟩
  rw [MonoidHom.comp_apply, ← map_one ρ, hρ.eq_iff, corrected_eq_one]

theorem linear_Q7 : ∃ d : ℕ, 0 < d ∧
    ∃ ρ : Q7 →* Matrix.GeneralLinearGroup (Fin d) ℂ, Function.Injective ρ := by
  obtain ⟨d, hd, ρ, hρ⟩ := Wreath.linear (Fin 42) linear_B7
  exact ⟨d, hd, ρ.comp embedQ7, hρ.comp embedQ7_injective⟩

end OutF3.Braid
