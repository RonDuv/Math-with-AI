import KLP.Haar.Lift

/-! Separate source, increment, and target variables of the lifted kernel.
Here w is the ambient profile already divided by its lattice mass. -/

open Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ} {Γ : Subgroup (G d)}

theorem tsum_subgroup {S : Finset (G d)} (f : G d → ℂ)
    (hS : ∀ g ∈ S, g ∈ Γ) (hz : ∀ g ∈ Γ, g ∉ S → f g = 0) :
    ∑' γ : Γ, f γ.val = ∑ g ∈ S, f g := by
  classical
  let e : S ↪ Γ := ⟨fun g => ⟨g.val, hS _ g.property⟩,
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : Γ → G d) h)⟩
  rw [tsum_eq_sum (s := S.attach.map e), Finset.sum_map]
  · exact S.sum_attach f
  · intro γ hγ
    apply hz _ γ.property
    intro hg
    exact hγ (Finset.mem_map.mpr ⟨⟨_, hg⟩, S.mem_attach _, Subtype.ext rfl⟩)

namespace Cutoffs

variable [DiscreteTopology Γ] [CompactSpace (Z Γ)]
variable (C : Cutoffs Γ)

/-- Pointwise choice of the representative in the rotation section when present.
No measurable choice is used in the definitions of the operators. -/
def Represents (z : Z Γ) (x : G d) : Prop :=
  invProj Γ x = z ∧ ∀ y, invProj Γ y = z → pPart y ∈ C.U → y = x

theorem exists_rep (z : Z Γ) :
    ∃ (k : rotations d) (u : positive d), C.Represents z (k.val * u.val) := by
  suffices ∃ x, C.Represents z x by
    obtain ⟨x, hx⟩ := this
    exact ⟨kPart x, pPart x, by rw [factor]; exact hx⟩
  by_cases h : ∃ x, invProj Γ x = z ∧ pPart x ∈ C.U
  · obtain ⟨x, hx, hu⟩ := h
    exact ⟨x, hx, fun y hy hv => C.section_inj hv hu (hy.trans hx.symm)⟩
  · exact ⟨reprZ Γ z, reprZ_spec Γ z, fun y hy hv => (h ⟨y, hy, hv⟩).elim⟩

variable {C} {z : Z Γ} {x : G d}

theorem Represents.period_eq (hx : C.Represents z x) {f : G d → ℂ}
    (hf : Function.support f ⊆ pPart ⁻¹' C.U) : period Γ f z = f x := by
  by_cases hu : pPart x ∈ C.U
  · rw [← hx.1]
    exact period_of_section Γ C.section_inj hf hu
  have hz (y : G d) (hy : invProj Γ y = z) : f y = 0 := by
    by_contra hn
    have hv : pPart y ∈ C.U := hf hn
    exact hu ((hx.2 y hy hv) ▸ hv)
  rw [period_eq_zero Γ hz, hz _ hx.1]

theorem Represents.J_eq (hx : C.Represents z x) (τ : positive d →* ℂ)
    (f : rotations d → ℂ) : C.J τ f z = C.liftTerm τ f x :=
  hx.period_eq ((C.liftTerm_supported τ f).trans (preimage_mono C.support_χ))

variable (C) (τ : positive d →* ℂ) (w : G d → ℝ)

/-- The ambient term may retain the two outer rotations. This lets the exact
lift hold for arbitrary profiles with finite lattice support. -/
def repWeight (x : G d) (p : positive d) (y : G d) : ℂ :=
  (w (x * p.val * y⁻¹) : ℂ) * C.ξ y

def sourceWeight (u : positive d) : ℂ :=
  C.χ u * (Real.exp (delta (weight u)) : ℂ) * (covol Γ : ℂ)⁻¹

def localKernel (x : G d) (p : positive d) (y : Z Γ) : ℂ :=
  C.sourceWeight (pPart x) * τ p * period Γ (C.repWeight w x p) y

def kernel (z : Z Γ) (p : positive d) (y : Z Γ) : ℂ :=
  period Γ (fun x => C.localKernel τ w x p y) z

variable {C}

theorem Represents.kernel_eq (hx : C.Represents z x) (p : positive d) (y : Z Γ) :
    C.kernel τ w z p y = C.localKernel τ w x p y := by
  apply hx.period_eq
  intro g hg
  apply C.support_χ
  apply subset_tsupport
  change C.χ (pPart g) ≠ 0
  intro h
  exact hg (by simp [localKernel, sourceWeight, h])

variable (C)

theorem repWeight_sum {S : Finset (G d)} (hS : ∀ g ∈ S, g ∈ Γ)
    (hw : ∀ g ∈ Γ, g ∉ S → w g = 0) (x : G d) (p : positive d) :
    period Γ (C.repWeight w x p) (invProj Γ (x * p.val)) =
      ∑ g ∈ S, (w g : ℂ) * C.ξ (g⁻¹ * (x * p.val)) := by
  rw [period_invProj, ← (Equiv.inv Γ).tsum_eq]
  refine Eq.trans (tsum_congr fun γ => ?_) (tsum_subgroup
    (fun g => (w g : ℂ) * C.ξ (g⁻¹ * (x * p.val))) hS
    (fun g hg h => by simp [hw g hg h]))
  change (w (x * p.val * (γ.val⁻¹ * (x * p.val))⁻¹) : ℂ) * C.ξ _ = _
  rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rfl

def stepIntegrand (F : Z Γ → ℂ) (x : G d) (g : G d) (p : positive d) : ℂ :=
  τ p * (C.ξ (g⁻¹ * (x * p.val)) * F (invProj Γ (x * p.val)))

variable {C}

theorem Represents.kernel_times (hx : C.Represents z x) {S : Finset (G d)}
    (hS : ∀ g ∈ S, g ∈ Γ) (hw : ∀ g ∈ Γ, g ∉ S → w g = 0)
    (F : Z Γ → ℂ) (p : positive d) :
    C.kernel τ w z p (zAct z p.val) * F (zAct z p.val) =
      C.sourceWeight (pPart x) * ∑ g ∈ S, (w g : ℂ) * C.stepIntegrand τ F x g p := by
  have he : zAct z p.val = invProj Γ (x * p.val) := by rw [invProj_mul, hx.1]
  rw [hx.kernel_eq, he, localKernel, C.repWeight_sum w hS hw, Finset.mul_sum,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold stepIntegrand
  ac_rfl

end Cutoffs
end KLP.Haar
