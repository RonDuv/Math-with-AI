import OutF3.Braid.Sparse

/-!
# Matrix relations

The computations here concern a fixed finite set of columns. Equality of the
sparse lists implies equality of the products by `prod_apply`, including over
rings where the generators need not be invertible.
-/

namespace OutF3.Braid.Krammer

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem far_columns :
    ∀ i j : Fin 6, i.val + 1 < j.val → ∀ r, run [i,j] r = run [j,i] r := by
  decide +kernel

private theorem near_columns :
    ∀ i j : Fin 6, i.val + 1 = j.val → ∀ r, run [i,j,i] r = run [j,i,j] r := by
  decide +kernel

variable {R : Type} [CommRing R] (z : R)

theorem gen_far (i j : Fin 6) (h : Far i j) :
    gen z i * gen z j = gen z j * gen z i := by
  have hc : ∀ r, run [i,j] r = run [j,i] r := by
    rcases h with h | h
    · exact far_columns i j h
    · exact fun r => (far_columns j i h r).symm
  simpa using prod_eq z _ _ hc

theorem gen_near (i j : Fin 6) (h : Near i j) :
    gen z i * gen z j * gen z i = gen z j * gen z i * gen z j := by
  have hc : ∀ r, run [i,j,i] r = run [j,i,j] r := by
    rcases h with h | h
    · exact near_columns i j h
    · exact fun r => (near_columns j i h r).symm
  simpa [mul_assoc] using prod_eq z _ _ hc

set_option maxHeartbeats 5000000 in
private theorem twist_columns :
    ∀ r : Row, run twist r = [⟨r, 2, 2^280⟩] := by
  decide +kernel

theorem prod_twist : prod z twist = (2^280 * z^2) • (1 : Mat R) := by
  ext i j
  rw [prod_apply, twist_columns]
  simp only [ev_cons, ev_nil, add_zero, Term.vec, Term.val, Pi.smul_apply, smul_eq_mul,
    Int.cast_pow, Int.cast_ofNat, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

end OutF3.Braid.Krammer
