import OutF3.Nielsen.Equations

/-! A single four-move equation suffices to kill all inner automorphisms. -/

set_option autoImplicit false

namespace OutF3.Nielsen

local notation "A" => (pos 0)
local notation "B" => (pos 1)
local notation "C" => (pos 2)

private theorem pair_self {x y : Letter} (h : x.1 ≠ y.1) :
    (E x y * E (bar x) y) (gen x) = (gen y)⁻¹ * gen x * gen y := by
  rw [MulAut.mul_apply, E_right h, map_mul, E_self h, E_other h.symm]

private theorem pair_other {x y u : Letter} (h : u.1 ≠ x.1) :
    (E x y * E (bar x) y) (gen u) = gen u := by
  rw [MulAut.mul_apply, E_other (show u.1 ≠ (bar x).1 from h), E_other h]

theorem inner_word :
    E A B * E (bar A) B * E C B * E (bar C) B = MulAut.conj (gen B)⁻¹ := by
  rw [mul_assoc _ (E C B)]
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro i
  change ((E A B * E (bar A) B) * (E C B * E (bar C) B)) (gen (pos i)) =
    MulAut.conj (gen B)⁻¹ (gen (pos i))
  rw [MulAut.mul_apply, MulAut.conj_apply, inv_inv]
  have hab : A.1 ≠ B.1 := by decide
  have hbc : B.1 ≠ C.1 := by decide
  have hac : A.1 ≠ C.1 := by decide
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rw [pair_other (u := A) hac, pair_self hab]
  · rw [pair_other (u := B) hbc, pair_other hab.symm, inv_mul_cancel, one_mul]
  · rw [pair_self hbc.symm, map_mul, map_mul, map_inv, pair_other hab.symm,
      pair_other hac.symm]

/-- Killing conjugation by the inverse of the second generator kills every
inner automorphism, since the generators form a single orbit under signed
permutations and conjugation is a homomorphism. -/
theorem kill_inner {G : Type*} [Group G] (m : MulAut W →* G)
    (h : m (E A B) * m (E (bar A) B) * m (E C B) * m (E (bar C) B) = 1)
    (g : W) : m (MulAut.conj g) = 1 := by
  rw [← map_mul, ← map_mul, ← map_mul, inner_word, map_inv, map_inv, inv_eq_one] at h
  have hm : m.comp MulAut.conj = 1 := by
    apply FreeGroup.ext_hom
    intro i
    change m (MulAut.conj (gen (pos i))) = 1
    obtain ⟨p, hp⟩ : ∃ p : S, p.1 B = pos i := by
      by_cases hi : i = 1
      · subst i
        exact ⟨1, rfl⟩
      · exact ⟨rot (pos i) B, rot_y hi⟩
    have hc : signed p * MulAut.conj (gen B) = MulAut.conj (gen (pos i)) * signed p := by
      apply MulEquiv.ext
      intro w
      rw [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, signed_gen, hp,
        MulAut.mul_apply, MulAut.conj_apply]
    have he := congrArg m hc
    rw [map_mul, map_mul, h, mul_one] at he
    exact mul_right_cancel (he.symm.trans (one_mul _).symm)
  exact DFunLike.congr_fun hm g

end OutF3.Nielsen
