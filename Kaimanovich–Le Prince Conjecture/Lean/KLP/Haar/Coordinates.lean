import KLP.Haar.QR
import KLP.Haar.Signs
import Mathlib.Topology.Maps.Proper.Basic

/-! The compact flag model K/M and the positive-diagonal factorization K × P ≃ G. -/

open Set Topology
open scoped QuotientGroup

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

/-- Descend k ↦ kB to the quotient by all the diagonal signs. -/
def compactFlagMap (d : ℕ) : (rotations d ⧸ signs d) → Flags d :=
  Quotient.lift flagProj (by
    intro a b h
    have he : (a : rotations d ⧸ signs d) = b := Quotient.sound h
    exact QuotientGroup.eq.mpr ((QuotientGroup.eq (s := signs d) (a := a) (b := b)).mp he))

@[simp] theorem compactFlagMap_mk (k : rotations d) :
    compactFlagMap d (QuotientGroup.mk k) = flagProj k := rfl

theorem compactFlagMap_bijective (d : ℕ) : Function.Bijective (compactFlagMap d) := by
  constructor
  · intro x y
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective y
    intro h
    change ((k : G d) : Flags d) = (l : G d) at h
    exact QuotientGroup.eq.mpr ((QuotientGroup.eq (s := parabolic d) (a := k.val) (b := l.val)).mp h)
  · intro x
    obtain ⟨k, rfl⟩ := flagProj_surjective d x
    exact ⟨QuotientGroup.mk k, rfl⟩

theorem continuous_compactFlagMap (d : ℕ) : Continuous (compactFlagMap d) :=
  (QuotientGroup.isQuotientMap_mk (signs d)).continuous_iff.mpr (continuous_flagProj d)

/-- K/M and the target G/B are homeomorphic via the literal coset map. -/
def compactFlags (d : ℕ) : (rotations d ⧸ signs d) ≃ₜ Flags d :=
  let _ : T2Space (Flags d) := flags_t2 d
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (compactFlagMap_bijective d))
    (continuous_compactFlagMap d)

@[simp] theorem compactFlags_mk (k : rotations d) :
    compactFlags d (QuotientGroup.mk k) = flagProj k := rfl

/-- Multiplication of a rotation and a positive-diagonal upper triangular matrix. -/
def mulKP (d : ℕ) (x : rotations d × positive d) : G d := x.1.val * x.2.val

theorem continuous_mulKP (d : ℕ) : Continuous (mulKP d) :=
  (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

theorem mulKP_bijective (d : ℕ) : Function.Bijective (mulKP d) := by
  constructor
  · rintro ⟨k, p⟩ ⟨l, q⟩ h
    change k.val * p.val = l.val * q.val at h
    have hkl : l.val⁻¹ * k.val = q.val * p.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
    have ht : l.val⁻¹ * k.val ∈ positive d :=
      hkl.symm ▸ (positive d).mul_mem q.property ((positive d).inv_mem p.property)
    have he := rotation_positive_eq_one
      ((rotations d).mul_mem ((rotations d).inv_mem l.property) k.property) ht
    have hk : l = k := Subtype.ext (inv_mul_eq_one.mp he)
    subst l
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  · intro g
    obtain ⟨k, h⟩ := exists_rotation_positive g
    exact ⟨(k, ⟨k.val⁻¹ * g, h⟩), mul_inv_cancel_left _ _⟩

/-- Closedness follows by first retaining the rotation coordinate and finally using
compactness of K to project a closed subset of K × G. -/
theorem mulKP_closed (d : ℕ) : IsClosedMap (mulKP d) := by
  intro S hS
  let e : rotations d × positive d → rotations d × G d :=
    Prod.map id (Subtype.val : positive d → G d)
  let t (x : rotations d × G d) := (x.1, x.1.val⁻¹ * x.2)
  have he : IsClosedEmbedding e :=
    IsClosedEmbedding.id.prodMap (positive_closed d).isClosedEmbedding_subtypeVal
  have ht : Continuous t :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd)
  have hset : mulKP d '' S = Prod.snd '' (t ⁻¹' (e '' S)) := by
    ext g
    constructor
    · rintro ⟨⟨k, p⟩, hs, rfl⟩
      exact ⟨(k, k.val * p.val), ⟨(k, p), hs, by simp [e, t]⟩, rfl⟩
    · rintro ⟨⟨k, g⟩, ⟨⟨l, p⟩, hs, h⟩, rfl⟩
      change (l, p.val) = (k, k.val⁻¹ * g) at h
      have hl : l = k := congrArg Prod.fst h
      subst l
      have hp : p.val = k.val⁻¹ * g := congrArg Prod.snd h
      exact ⟨(k, p), hs, by simp [mulKP, hp]⟩
  rw [hset]
  exact isClosedMap_snd_of_compactSpace _ ((he.isClosedMap _ hS).preimage ht)

/-- Topological positive-diagonal QR coordinates, valid in all dimensions. -/
def coordinates (d : ℕ) : (rotations d × positive d) ≃ₜ G d :=
  (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨continuous_mulKP d, mulKP_closed d, mulKP_bijective d⟩).homeomorph (mulKP d)

@[simp] theorem coordinates_apply (k : rotations d) (p : positive d) :
    coordinates d (k, p) = k.val * p.val := rfl

def kPart (g : G d) : rotations d := ((coordinates d).symm g).1

def pPart (g : G d) : positive d := ((coordinates d).symm g).2

theorem continuous_kPart (d : ℕ) : Continuous (kPart (d := d)) :=
  continuous_fst.comp (coordinates d).symm.continuous

theorem continuous_pPart (d : ℕ) : Continuous (pPart (d := d)) :=
  continuous_snd.comp (coordinates d).symm.continuous

@[simp] theorem factor (g : G d) : (kPart g).val * (pPart g).val = g :=
  (coordinates d).apply_symm_apply g

@[simp] theorem kPart_mul (k : rotations d) (p : positive d) :
    kPart (k.val * p.val) = k :=
  congrArg Prod.fst ((coordinates d).symm_apply_apply (k, p))

@[simp] theorem pPart_mul (k : rotations d) (p : positive d) :
    pPart (k.val * p.val) = p :=
  congrArg Prod.snd ((coordinates d).symm_apply_apply (k, p))

theorem flagProj_kPart (g : G d) : flagProj (kPart g) = QuotientGroup.mk g := by
  apply QuotientGroup.eq.mpr
  rw [show (kPart g).val⁻¹ * g = (pPart g).val by
    rw [inv_mul_eq_iff_eq_mul, factor]]
  exact (pPart g).property.1

end KLP.Haar
