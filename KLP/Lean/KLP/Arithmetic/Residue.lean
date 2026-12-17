import KLP.Arithmetic.Order

/-! Left equivalence in a full order is detected by finitely many residue data
on a determinant-bounded subset of the nonsingular elements. -/
noncomputable section
namespace KLP.Arithmetic
open Matrix Module

abbrev Stamp := ℤ × (J → J → ℤ)

def stamp (C : ZM) : Stamp := (C.det, fun i j => C i j % C.det)

theorem stamp_dvd {C D : ZM} (h : stamp C = stamp D) :
    ∃ F : ZM, C = D + D.det • F := by
  have hd : C.det = D.det := congrArg Prod.fst h
  have he : (fun i j => C i j % C.det) = (fun i j => D i j % D.det) :=
    congrArg Prod.snd h
  rw [hd] at he
  refine ⟨Matrix.of (fun i j => C i j / D.det - D i j / D.det), ?_⟩
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, of_apply, zsmul_eq_mul, mul_sub]
  have hm : C i j % D.det = D i j % D.det := congrFun (congrFun he i) j
  rw [Int.emod_def, Int.emod_def] at hm
  rw [Int.cast_id]
  omega

theorem det_of_integral {A : M} {b : Basis J ℝ M} {C : ZM}
    (hc : (Int.castRingHom ℝ).mapMatrix C = Algebra.leftMulMatrix b A) :
    (C.det : ℝ) = A.det ^ 7 := by
  rw [Int.cast_det]
  change ((Int.castRingHom ℝ).mapMatrix C).det = _
  rw [hc, det_reg]

namespace FullOrder
variable (O : FullOrder)

theorem div_mem {A B : M} {C D : ZM}
    (hc : (Int.castRingHom ℝ).mapMatrix C = Algebra.leftMulMatrix O.basis A)
    (hd : (Int.castRingHom ℝ).mapMatrix D = Algebra.leftMulMatrix O.basis B)
    (hb : B.det ≠ 0) (h : stamp C = stamp D) :
    A * B⁻¹ ∈ integral O.basis := by
  obtain ⟨F, hf⟩ := stamp_dvd h
  have he : (1 + F * D.adjugate) * D = C := by
    rw [add_mul, one_mul, mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, ← hf]
  have hm := congrArg (Int.castRingHom ℝ).mapMatrix he
  rw [map_mul, hd, hc] at hm
  apply O.mem_of_integral_reg (C := 1 + F * D.adjugate)
  rw [map_mul, ← hm, mul_assoc, ← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),
    map_one, mul_one]

theorem group_of_stamp {A B : M} {C D : ZM}
    (hc : (Int.castRingHom ℝ).mapMatrix C = Algebra.leftMulMatrix O.basis A)
    (hd : (Int.castRingHom ℝ).mapMatrix D = Algebra.leftMulMatrix O.basis B)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (h : stamp C = stamp D) :
    ∃ γ : G 7, γ ∈ O.group ∧ (γ : M) = A * B⁻¹ := by
  have he : A.det = B.det := by
    apply (show Odd 7 from ⟨3, rfl⟩).pow_injective
    change A.det ^ 7 = B.det ^ 7
    rw [← det_of_integral hc, ← det_of_integral hd, show C.det = D.det from congrArg Prod.fst h]
  have hu : (A * B⁻¹).det = 1 := by
    rw [det_mul, he, ← det_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), det_one]
  let γ : G 7 := ⟨A * B⁻¹, hu⟩
  have hi : ((γ⁻¹ : G 7) : M) = B * A⁻¹ := by
    have h1 : (γ : M) * (B * A⁻¹) = 1 := by
      change A * B⁻¹ * (B * A⁻¹) = 1
      rw [mul_assoc, ← mul_assoc B⁻¹, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb),
        one_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha)]
    calc
      _ = ((γ⁻¹ : G 7) : M) * ((γ : M) * (B * A⁻¹)) := by rw [h1, mul_one]
      _ = B * A⁻¹ := by rw [← mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        SpecialLinearGroup.coe_one, one_mul]
  exact ⟨γ, ⟨O.div_mem hc hd hb h, by rw [hi]; exact O.div_mem hd hc ha h.symm⟩, rfl⟩

end FullOrder
end KLP.Arithmetic
