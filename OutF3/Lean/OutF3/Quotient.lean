import Problem

/-! Formal equivalence between the kernel and quotient formulations of the question. -/

set_option autoImplicit false

namespace OutF3

/-- It suffices to test conjugation by one common element on all three generators. -/
theorem isInner_iff_on_basis (φ : MulAut F) :
    IsInner φ ↔
      ∃ g : F, ∀ i : Fin 3, φ (FreeGroup.of i) = g * FreeGroup.of i * g⁻¹ := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, fun i => hg (FreeGroup.of i)⟩
  · rintro ⟨g, hg⟩
    have h : φ.toMonoidHom = (MulAut.conj g).toMonoidHom :=
      FreeGroup.ext_hom _ _ hg
    exact ⟨g, fun x => DFunLike.congr_fun h x⟩

/-- The image of the conjugation homomorphism on the rank-three free group. -/
def Inn : Subgroup (MulAut F) := (MulAut.conj (G := F)).range

theorem mem_inn (φ : MulAut F) : φ ∈ Inn ↔ IsInner φ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, fun _ => rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, (MulEquiv.ext hg).symm⟩

instance inn_normal : Inn.Normal where
  conj_mem := by
    rintro φ ⟨g, rfl⟩ ψ
    refine ⟨ψ g, ?_⟩
    ext x
    simp

/-- The full outer automorphism group, with composition acting right to left. -/
abbrev Out := MulAut F ⧸ Inn

/-- The exact kernel condition is equivalent to injectivity on the quotient. -/
theorem linearOverC_iff_out :
    LinearOverC ↔
      ∃ d : ℕ, 0 < d ∧
        ∃ τ : Out →* Matrix.GeneralLinearGroup (Fin d) ℂ, Function.Injective τ := by
  constructor
  · rintro ⟨d, hd, ρ, hρ⟩
    have he : Inn = ρ.ker :=
      Subgroup.ext fun φ => (mem_inn φ).trans (hρ φ).symm
    exact ⟨d, hd, QuotientGroup.lift Inn ρ he.le,
      (QuotientGroup.injective_lift_iff Inn ρ he.le).mpr he⟩
  · rintro ⟨d, hd, τ, hτ⟩
    refine ⟨d, hd, τ.comp (QuotientGroup.mk' Inn), fun φ => ?_⟩
    change τ (φ : Out) = 1 ↔ IsInner φ
    rw [← τ.map_one, hτ.eq_iff, QuotientGroup.eq_one_iff, mem_inn]

end OutF3
