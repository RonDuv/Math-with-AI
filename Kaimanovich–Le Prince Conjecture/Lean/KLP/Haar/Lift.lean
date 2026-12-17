import KLP.Haar.Cutoffs
import KLP.Haar.Tilt

/-! Lift and return on continuous functions. The identity I J = id holds
pointwise without any continuity assumption on the input. -/

open Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar.Cutoffs

variable {d : ℕ} {Γ : Subgroup (G d)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
variable (C : Cutoffs Γ) (τ : positive d →* ℂ)

/-- One term of the lift before summing over representatives. -/
def liftTerm (f : rotations d → ℂ) (x : G d) : ℂ :=
  C.χ (pPart x) * (τ ((pPart x)⁻¹) * f (kPart x))

/-- The packet inserted in the embedded rotation chart. -/
def J (f : rotations d → ℂ) : Z Γ → ℂ := period Γ (C.liftTerm τ f)

/-- Integrand of the return operator. -/
def returnTerm (F : Z Γ → ℂ) (x : G d) : ℂ :=
  τ (pPart x) * (C.ξ x * F (invProj Γ x))

/-- Return by integration over positive triangular fibres. -/
def I (F : Z Γ → ℂ) (k : rotations d) : ℂ :=
  (covol Γ : ℂ)⁻¹ * ∫ p, C.returnTerm τ F (k.val * p.val) ∂rightP d

theorem liftTerm_supported (f : rotations d → ℂ) :
    Function.support (C.liftTerm τ f) ⊆ pPart ⁻¹' tsupport C.χ := by
  intro x hx
  apply subset_tsupport
  change C.χ (pPart x) ≠ 0
  intro h
  exact hx (by simp [liftTerm, h])

theorem compact_liftTerm (f : rotations d → ℂ) : HasCompactSupport (C.liftTerm τ f) :=
  .of_support_subset_isCompact (compact_pPart_preimage C.compact_χ) (C.liftTerm_supported τ f)

theorem compact_returnTerm (F : Z Γ → ℂ) : HasCompactSupport (C.returnTerm τ F) := by
  apply HasCompactSupport.of_support_subset_isCompact C.compact_ξ
  intro x hx
  apply subset_tsupport
  change C.ξ x ≠ 0
  intro h
  exact hx (by simp [returnTerm, h])

theorem J_chart (f : rotations d → ℂ) {x : G d} (hx : pPart x ∈ C.U) :
    C.J τ f (invProj Γ x) = C.liftTerm τ f x :=
  period_of_section Γ C.section_inj
    ((C.liftTerm_supported τ f).trans (preimage_mono C.support_χ)) hx

theorem J_kp (f : rotations d → ℂ) (k : rotations d) {u : positive d} (hu : u ∈ C.U) :
    C.J τ f (invProj Γ (k.val * u.val)) = C.χ u * (τ (u⁻¹) * f k) := by
  rw [C.J_chart τ f (by simpa using hu)]
  simp only [liftTerm, pPart_mul, kPart_mul]

theorem select_J (f : rotations d → ℂ) (y : G d) :
    (C.ξ y : ℂ) * C.J τ f (invProj Γ y) = C.liftTerm τ f y := by
  by_cases hy : pPart y ∈ tsupport C.χ
  · rw [(C.select y hy y rfl).1 rfl, Complex.ofReal_one, one_mul,
      C.J_chart τ f (C.support_χ hy)]
  have hz : C.liftTerm τ f y = 0 := by
    by_contra h
    exact hy (C.liftTerm_supported τ f h)
  rw [hz]
  by_cases h : ∃ x, invProj Γ x = invProj Γ y ∧ C.liftTerm τ f x ≠ 0
  · obtain ⟨x, hx, hn⟩ := h
    have he : x ≠ y := fun he => hn (he ▸ hz)
    rw [(C.select x (C.liftTerm_supported τ f hn) y hx.symm).2 he,
      Complex.ofReal_zero, zero_mul]
  · push Not at h
    rw [J, period_eq_zero Γ h, mul_zero]

theorem returnTerm_J (f : rotations d → ℂ) (k : rotations d) (p : positive d) :
    C.returnTerm τ (C.J τ f) (k.val * p.val) = C.χ p * f k := by
  rw [returnTerm, C.select_J, liftTerm, kPart_mul, pPart_mul, mul_left_comm,
    ← mul_assoc (τ p), ← map_mul, mul_inv_cancel, map_one, one_mul]

@[simp] theorem I_J (f : rotations d → ℂ) : C.I τ (C.J τ f) = f := by
  funext k
  have hv : (covol Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (covol_pos Γ).ne'
  simp only [I, returnTerm_J, integral_mul_const, integral_complex_ofReal,
    C.integral_χ, inv_mul_cancel_left₀ hv]

/-- Lifted evolution on the quotient. -/
def T (S : Finset (G d)) (b : G d → ℝ) (F : Z Γ → ℂ) : Z Γ → ℂ :=
  C.J τ (tiltedTransfer τ S b (C.I τ F))

@[simp] theorem T_J (S : Finset (G d)) (b : G d → ℝ) (f : rotations d → ℂ) :
    C.T τ S b (C.J τ f) = C.J τ (tiltedTransfer τ S b f) := by
  rw [T, I_J]

theorem iterate_T_J (S : Finset (G d)) (b : G d → ℝ) (n : ℕ) (f : rotations d → ℂ) :
    (C.T τ S b)^[n] (C.J τ f) = C.J τ ((tiltedTransfer τ S b)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, T_J, Function.iterate_succ_apply']

end KLP.Haar.Cutoffs
