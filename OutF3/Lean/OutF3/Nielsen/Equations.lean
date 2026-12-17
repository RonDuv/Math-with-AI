import OutF3.Nielsen.Moves

/-! Verification of the local equations on the actual automorphism group. -/

set_option autoImplicit false

namespace OutF3.Nielsen

theorem E_right {x y : Letter} (h : x.1 ≠ y.1) :
    E (bar x) y (gen x) = gen x * gen y := by
  simpa only [bar_bar, gen_bar, inv_inv] using E_bar (x := bar x) (y := y) h

theorem ext_aut_at {f g : MulAut W} (x : Letter)
    (h : f (gen x) = g (gen x))
    (h' : ∀ u : Letter, u.1 ≠ x.1 → f (gen u) = g (gen u)) : f = g := by
  apply ext_aut
  intro u
  rcases letter_cases_at u x with hu | hu | hu
  · rw [hu, h]
  · rw [hu, gen_bar, map_inv, map_inv, h]
  · exact h' u hu

theorem ext_aut_at₂ {f g : MulAut W} (x y : Letter)
    (hx : f (gen x) = g (gen x)) (hy : f (gen y) = g (gen y))
    (h' : ∀ u : Letter, u.1 ≠ x.1 → u.1 ≠ y.1 → f (gen u) = g (gen u)) : f = g := by
  apply ext_aut_at x hx
  intro u hu
  rcases letter_cases_at u y with hv | hv | hv
  · rw [hv, hy]
  · rw [hv, gen_bar, map_inv, map_inv, hy]
  · exact h' u hu hv

theorem E_equiv (p : S) (x y : Letter) (h : x.1 ≠ y.1) :
    signed p * E x y = E (p.1 x) (p.1 y) * signed p := by
  apply ext_aut_at x
  · simp only [MulAut.mul_apply, E_self h, map_mul, map_inv, signed_gen,
      E_self ((act_fst_iff p x y).not.mpr h)]
  · intro u hu
    simp only [MulAut.mul_apply, E_other hu, signed_gen,
      E_other ((act_fst_iff p u x).not.mpr hu)]

theorem E_independent (x y z t : Letter) (hxz : x.1 ≠ z.1) (hxt : x.1 ≠ t.1)
    (hzy : z.1 ≠ y.1) (hxy : x.1 ≠ y.1) (hzt : z.1 ≠ t.1) :
    Commute (E x y) (E z t) := by
  apply ext_aut_at₂ x z
  · simp only [MulAut.mul_apply, E_self hxy, E_other hxz, map_mul, map_inv, E_other hzy.symm]
  · simp only [MulAut.mul_apply, E_self hzt, E_other hxz.symm, map_mul, map_inv, E_other hxt.symm]
  · intro u hu hv
    simp only [MulAut.mul_apply, E_other hu, E_other hv]

theorem E_opposite (x y z : Letter) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) :
    Commute (E x y) (E (bar x) z) := by
  apply ext_aut_at x
  · simp only [MulAut.mul_apply, E_self hxy, E_right hxz, map_mul, map_inv, E_other hxz.symm,
      E_other (x := bar x) (u := y) hxy.symm, mul_assoc]
  · intro u hu
    simp only [MulAut.mul_apply, E_other hu, E_other (x := bar x) (u := u) hu]

theorem E_chain (x y z : Letter) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1)
    (hyz : y.1 ≠ z.1) : E x y * E y z = E y z * E x z * E x y := by
  apply ext_aut_at₂ x y
  · simp only [MulAut.mul_apply, E_self hxy, E_self hxz, E_self hyz, map_mul, map_inv,
      E_other hxy, E_other hxy.symm, E_other hyz.symm, mul_inv_rev, inv_inv,
      mul_assoc, mul_inv_cancel_left]
  · simp only [MulAut.mul_apply, E_self hyz, map_mul, map_inv, E_other hxy.symm, E_other hxz.symm]
  · intro u hu hv
    simp only [MulAut.mul_apply, E_other hu, E_other hv]

theorem E_chainBar (x y z : Letter) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1)
    (hyz : y.1 ≠ z.1) :
    E x y * E (bar y) z = E (bar y) z * E x y * E x (bar z) := by
  have h' : x.1 ≠ (bar z).1 := hxz
  apply ext_aut_at₂ x y
  · simp only [MulAut.mul_apply, E_self hxy, E_self h', E_right hyz, gen_bar,
      map_mul, map_inv, E_other (x := bar y) (u := x) hxy, E_other hxz.symm,
      E_other (x := bar y) (u := z) hyz.symm, mul_inv_rev, inv_inv,
      mul_assoc, mul_inv_cancel_left]
  · simp only [MulAut.mul_apply, E_right hyz, map_mul, E_other hxy.symm, E_other hxz.symm]
  · intro u hu hv
    simp only [MulAut.mul_apply, E_other hu, E_other (x := bar y) (u := u) hv]

theorem E_rotate (x y : Letter) (h : x.1 ≠ y.1) :
    E x y * E (bar y) x = E y x * signed (rot x y) := by
  apply ext_aut_at₂ x y
  · simp only [MulAut.mul_apply, E_other (x := bar y) (u := x) h, E_self h,
      signed_gen, rot_x h, E_bar h.symm]
  · simp only [MulAut.mul_apply, E_right h.symm, E_self h, map_mul, E_other h.symm,
      signed_gen, rot_y h, E_other h, mul_inv_cancel_left]
  · intro u hu hv
    simp only [MulAut.mul_apply, E_other hu, E_other hv, E_other (x := bar y) (u := u) hv,
      signed_gen, rot_other hu hv]

theorem actual_relations : Relations signed E where
  inv x y _ := E_inv x y
  equiv := E_equiv
  independent := E_independent
  opposite := E_opposite
  chain := E_chain
  chainBar := E_chainBar
  rotate := E_rotate

end OutF3.Nielsen
