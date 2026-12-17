import KLP.Rows.Cholesky
import KLP.Haar.Affine

/-! Packing the old columns and the new column in the Lebesgue measure
on upper triangular coordinates. -/
open KLP.Haar Matrix MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace KLP.Rows

abbrev Early (d n : ℕ) := {r : Root d // r.val.2.val < n}
abbrev Partial (d n : ℕ) := Early d n → ℝ

variable {d n : ℕ}

def fill (v : Partial d n) : NCoords d :=
  fun r => if h : r.val.2.val < n then v ⟨r,h⟩ else 0

theorem continuous_fill (d n : ℕ) : Continuous (fill (d := d) (n := n)) := by
  apply continuous_pi
  intro r
  by_cases h : r.val.2.val < n <;> simp [fill, h, continuous_apply, continuous_const]

theorem before_fill (v : Partial d n) : Before (fill v) n := by
  intro r hr
  simp [fill, not_lt.mpr hr]

def separate (j : Fin d) : Early d (j.val + 1) ≃ Early d j.val ⊕ Fin j.val where
  toFun r := if h : r.val.val.2.val < j.val then Sum.inl ⟨r.val,h⟩ else
    Sum.inr ⟨r.val.val.1.val, by have := r.val.property; have := r.property; omega⟩
  invFun
    | .inl r => ⟨r.val, Nat.lt_succ_of_lt r.property⟩
    | .inr i => ⟨⟨(Fin.castLE j.isLt.le i,j),i.isLt⟩,Nat.lt_succ_self _⟩
  left_inv r := by
    by_cases h : r.val.val.2.val < j.val <;> simp only [h, ↓reduceDIte]
    · apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Fin.ext
        simp only
        have := r.property
        omega
  right_inv r := by
    cases r with
    | inl r => simp [r.property]
    | inr i => simp

def pack (j : Fin d) :
    Partial d j.val × (Fin j.val → ℝ) ≃ᵐ Partial d (j.val+1) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Early d j.val ⊕ Fin j.val => ℝ)).symm.trans
    (MeasurableEquiv.arrowCongr' (separate j).symm (MeasurableEquiv.refl ℝ))

theorem pack_preserves (j : Fin d) : MeasurePreserving (pack j) :=
  (volume_preserving_arrowCongr' (separate j).symm (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm _)

theorem pack_apply (j : Fin d) (v : Partial d j.val) (x : Fin j.val → ℝ)
    (r : Early d (j.val+1)) :
    pack j (v,x) r = Sum.elim v x (separate j r) := by
  change ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Early d j.val ⊕ Fin j.val => ℝ)).symm (v,x)) (separate j r) = _
  cases separate j r <;> rfl

theorem fill_pack (j : Fin d) (v : Partial d j.val) (x : Fin j.val → ℝ) :
    fill (pack j (v,x)) = append j (fill v) x := by
  funext r
  rcases lt_trichotomy r.val.2 j with h|h|h
  · have hl : r.val.2.val < j.val := h
    simp [fill, append, h.ne, h, hl, Nat.lt_succ_of_lt hl, pack_apply, separate]
  · simp [fill, append, h, pack_apply, separate]
  · have hl : j.val < r.val.2.val := h
    simp [fill, append, h.ne', not_lt.mpr hl.le,
      not_lt.mpr (show j.val+1 ≤ r.val.2.val from hl)]

def allEarly (d : ℕ) : Early d d ≃ Root d where
  toFun := Subtype.val
  invFun r := ⟨r,r.val.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fill_preserves (d : ℕ) : MeasurePreserving (fill (d := d) (n := d)) := by
  have he : fill (d := d) (n := d) =
      ⇑(MeasurableEquiv.arrowCongr' (allEarly d) (MeasurableEquiv.refl ℝ)) := by
    funext v r
    rw [fill, dite_eq_left r.val.2.isLt]
    rfl
  rw [he]
  exact volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)

end KLP.Rows
