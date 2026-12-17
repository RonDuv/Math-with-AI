import OutF3.Nielsen.Height

/-! Generation by elementary Nielsen moves and the single inversion of `c`. -/

set_option autoImplicit false

namespace OutF3.Nielsen

theorem flipAt_sq (i : Fin 3) : flipAt i * flipAt i = 1 := by
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro x
  by_cases h : x.1 = i <;> simp [h]

theorem rot_flipAt {x y : Letter} (h : x.1 ≠ y.1) :
    rot x y * flipAt y.1 = flipAt x.1 * rot x y := by
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro u
  have he := act_fst_iff (rot x y) u y
  rw [rot_y h] at he
  by_cases hu : u.1 = y.1 <;> simp [he, hu]

theorem signed_rot_word {x y : Letter} (h : x.1 ≠ y.1) :
    signed (rot x y) = E y (bar x) * E x y * E (bar y) x := by
  rw [E_inv, mul_assoc, E_rotate x y h, inv_mul_cancel_left]

section

variable {P : MulAut W → Prop}

private theorem add_rot
    (step : ∀ f x y, x.1 ≠ y.1 → P f → P (f * E x y))
    (f : MulAut W) {x y : Letter} (h : x.1 ≠ y.1) (hf : P f) :
    P (f * signed (rot x y)) := by
  rw [signed_rot_word h, ← mul_assoc, ← mul_assoc]
  exact step _ (bar y) x h.symm (step _ x y h (step _ y (bar x) h.symm hf))

private theorem add_inv_rot
    (step : ∀ f x y, x.1 ≠ y.1 → P f → P (f * E x y))
    (f : MulAut W) {x y : Letter} (h : x.1 ≠ y.1) (hf : P f) :
    P (f * (signed (rot x y))⁻¹) := by
  rw [signed_rot_word h, mul_inv_rev, mul_inv_rev, ← E_inv, ← E_inv, ← E_inv,
    ← mul_assoc, ← mul_assoc]
  exact step _ y (bar (bar x)) h.symm (step _ x (bar y) h (step _ (bar y) (bar x) h.symm hf))

private theorem add_flipAt
    (step : ∀ f x y, x.1 ≠ y.1 → P f → P (f * E x y))
    (flip : ∀ f, P f → P (f * signed (flipAt 2)))
    (f : MulAut W) (i : Fin 3) (hf : P f) : P (f * signed (flipAt i)) := by
  by_cases h : i = 2
  · exact h.symm ▸ flip _ hf
  have hv : (pos i).1 ≠ (pos 2).1 := h
  have hc := add_inv_rot step _ hv (flip _ (add_rot step _ hv hf))
  have hr := rot_flipAt hv
  simp only [pos_fst] at hr
  rw [mul_assoc f, ← map_mul, hr, map_mul, ← mul_assoc f,
    mul_inv_cancel_right] at hc
  exact hc

/-- Correct one position while retaining all previously fixed positions. -/
private theorem correct
    (step : ∀ f x y, x.1 ≠ y.1 → P f → P (f * E x y))
    (flip : ∀ f, P f → P (f * signed (flipAt 2)))
    (p : S) (i : Fin 3) :
    ∃ q : S, q.1 (pos i) = pos i ∧
      (∀ j, p.1 (pos j) = pos j → q.1 (pos j) = pos j) ∧
      (P (signed q) → P (signed p)) := by
  by_cases hi : p.1 (pos i) = pos i
  · exact ⟨p, hi, fun _ h => h, id⟩
  let x := (p⁻¹ : S).1 (pos i)
  have hx : p.1 x = pos i := act_apply_inv p _
  by_cases he : x.1 = i
  · have hb : x = bar (pos i) := by
      rcases eq_or_eq_bar (x := x) (y := pos i) he with h | h
      · rw [h] at hx
        contradiction
      · exact h
    refine ⟨p * flipAt i, ?_, ?_, ?_⟩
    · simpa [hb] using (show p.1 x = pos i from hx)
    · intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [hji, hj]
    · intro hq
      have h := add_flipAt step flip _ i hq
      rwa [← map_mul, mul_assoc, flipAt_sq, mul_one] at h
  · have hv : x.1 ≠ (pos i).1 := he
    refine ⟨p * rot x (pos i), ?_, ?_, ?_⟩
    · rw [act_mul, rot_y hv, hx]
    · intro j hj
      have hji : (pos j).1 ≠ (pos i).1 := by
        change j ≠ i
        rintro rfl
        contradiction
      have hjx : (pos j).1 ≠ x.1 := by
        apply (act_fst_iff p _ _).not.mp
        rw [hj, hx]
        exact hji
      rw [act_mul, rot_other hjx hji, hj]
    · intro hq
      have h := add_inv_rot step _ hv hq
      rwa [map_mul, mul_inv_cancel_right] at h

private theorem gen_signed
    (one : P 1)
    (step : ∀ f x y, x.1 ≠ y.1 → P f → P (f * E x y))
    (flip : ∀ f, P f → P (f * signed (flipAt 2)))
    (p : S) : P (signed p) := by
  obtain ⟨q, hq, _, pq⟩ := correct step flip p 0
  obtain ⟨r, hr, qr, pr⟩ := correct step flip q 1
  obtain ⟨t, ht, rt, pt⟩ := correct step flip r 2
  have ht' : ∀ i, t.1 (pos i) = pos i := by
    intro i
    fin_cases i
    · exact rt _ (qr _ hq)
    · exact rt _ hr
    · exact ht
  apply pq
  apply pr
  apply pt
  have he : signed t = 1 := by
    apply ext_aut
    intro x
    rw [signed_gen, MulAut.one_apply]
    rcases letter_cases x with hx | hx <;> rw [hx] <;> simp [ht']
  rwa [he]

/-- Right multiplication by valid elementary moves and by inversion of
`c` suffices for induction over all automorphisms of the rank-three free group. -/
@[elab_as_elim]
theorem induction_on (f : MulAut W) (one : P 1)
    (step : ∀ a x y, x.1 ≠ y.1 → P a → P (a * E x y))
    (flip : ∀ a, P a → P (a * signed (flipAt 2))) : P f := by
  induction f using descent_induction with
  | base p => exact gen_signed one step flip p
  | step a x y d ih =>
    have h := step _ x (bar y) d.valid ih
    rwa [E_inv, mul_inv_cancel_right] at h

end

theorem generated (H : Subgroup (MulAut W))
    (hE : ∀ x y, x.1 ≠ y.1 → E x y ∈ H)
    (hD : signed (flipAt 2) ∈ H) (f : MulAut W) : f ∈ H :=
  induction_on f H.one_mem (fun _ _ _ h ha => H.mul_mem ha (hE _ _ h))
    (fun _ ha => H.mul_mem ha hD)

end OutF3.Nielsen
