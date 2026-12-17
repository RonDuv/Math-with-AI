import KLP.Haar.Kernel
import KLP.Haar.Parameters

/-! Continuity in the three separate variables and common compact support in P. -/

open Set MeasureTheory Topology
open scoped Pointwise KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar.Cutoffs

variable {d : ℕ} {Γ : Subgroup (G d)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
variable (C : Cutoffs Γ) {τ : positive d →* ℂ} {w : G d → ℝ}

theorem repWeight_support (w : G d → ℝ) (x : G d) (p : positive d) :
    Function.support (C.repWeight w x p) ⊆ tsupport C.ξ := by
  intro y hy
  apply subset_tsupport
  change C.ξ y ≠ 0
  exact fun h => hy (by simp [repWeight, h])

theorem continuous_target (hw : Continuous w) :
    Continuous (fun a : (G d × positive d) × Z Γ =>
      period Γ (C.repWeight w a.1.1 a.1.2) a.2) := by
  refine continuous_period_param Γ
    (f := fun a : G d × positive d => C.repWeight w a.1 a.2) C.compact_ξ ?_
    (fun a => C.repWeight_support w a.1 a.2)
  exact (Complex.continuous_ofReal.comp (hw.comp
    ((continuous_fst.fst.mul continuous_fst.snd.subtype_val).mul continuous_snd.inv))).mul
      (Complex.continuous_ofReal.comp (C.continuous_ξ.comp continuous_snd))

theorem continuous_sourceWeight : Continuous C.sourceWeight :=
  ((Complex.continuous_ofReal.comp C.continuous_χ).mul
    (Complex.continuous_ofReal.comp ((continuous_delta d).comp (continuous_weight d)).rexp)).mul
    continuous_const

theorem localKernel_supported (τ : positive d →* ℂ) (w : G d → ℝ)
    (a : positive d × Z Γ) :
    Function.support (fun x => C.localKernel τ w x a.1 a.2) ⊆ pPart ⁻¹' tsupport C.χ := by
  intro x hx
  apply subset_tsupport
  change C.χ (pPart x) ≠ 0
  exact fun h => hx (by simp [localKernel, sourceWeight, h])

theorem continuous_localKernel (hτ : Continuous τ) (hw : Continuous w) :
    Continuous (fun a : (positive d × Z Γ) × G d => C.localKernel τ w a.2 a.1.1 a.1.2) := by
  have h1 : Continuous (fun a : (positive d × Z Γ) × G d => C.sourceWeight (pPart a.2)) :=
    (C.continuous_sourceWeight.comp (continuous_pPart d)).comp continuous_snd
  have h2 : Continuous (fun a : (positive d × Z Γ) × G d => τ a.1.1) :=
    hτ.comp continuous_fst.fst
  have h3 : Continuous (fun a : (positive d × Z Γ) × G d =>
      period Γ (C.repWeight w a.2 a.1.1) a.1.2) := by
    let q (a : (positive d × Z Γ) × G d) := ((a.2, a.1.1), a.1.2)
    have hq : Continuous q :=
      (continuous_snd.prodMk continuous_fst.fst).prodMk continuous_fst.snd
    have hv := (C.continuous_target hw).comp hq
    dsimp only [Function.comp_def, q] at hv
    exact hv
  unfold localKernel
  exact (h1.mul h2).mul h3

theorem continuous_kernel (hτ : Continuous τ) (hw : Continuous w) :
    Continuous (fun a : Z Γ × positive d × Z Γ => C.kernel τ w a.1 a.2.1 a.2.2) := by
  let f (a : positive d × Z Γ) (x : G d) := C.localKernel τ w x a.1 a.2
  have hm := continuous_period_param Γ (X := positive d × Z Γ) (f := f)
    (compact_pPart_preimage C.compact_χ) (C.continuous_localKernel hτ hw)
    (C.localKernel_supported τ w)
  have hs : Continuous (Prod.swap : Z Γ × positive d × Z Γ → (positive d × Z Γ) × Z Γ) :=
    continuous_swap
  unfold kernel
  have hv := hm.comp hs
  dsimp only [Function.comp_def, Prod.swap, f] at hv
  exact hv

theorem kernel_compact (τ : positive d →* ℂ) (hc : HasCompactSupport w) :
    ∃ B : Set (positive d), IsCompact B ∧
      ∀ (z : Z Γ) (p : positive d) (y : Z Γ), C.kernel τ w z p y ≠ 0 → p ∈ B := by
  let A := pPart ⁻¹' tsupport C.χ
  have hA : IsCompact A := compact_pPart_preimage C.compact_χ
  refine ⟨pPart '' ((A⁻¹ * tsupport w) * tsupport C.ξ),
    ((hA.inv.mul hc).mul C.compact_ξ).image (continuous_pPart d), ?_⟩
  intro z p y h
  obtain ⟨x, _, hx⟩ := exists_rep_ne_zero Γ (f := fun x => C.localKernel τ w x p y) h
  have hxA : x ∈ A := by
    apply subset_tsupport
    change C.χ (pPart x) ≠ 0
    exact fun he => hx (by simp [localKernel, sourceWeight, he])
  have ht : period Γ (C.repWeight w x p) y ≠ 0 := by
    intro he
    exact hx (by simp [localKernel, he])
  obtain ⟨b, _, hb⟩ := exists_rep_ne_zero Γ ht
  have hbξ := C.repWeight_support w x p hb
  have hbw : x * p.val * b⁻¹ ∈ tsupport w := by
    apply subset_tsupport
    change w (x * p.val * b⁻¹) ≠ 0
    exact fun he => hb (by simp [repWeight, he])
  have hpp : pPart p.val = p := by
    simpa only [Subgroup.coe_one, one_mul] using pPart_mul (1 : rotations d) p
  refine ⟨p.val, ⟨x⁻¹ * (x * p.val * b⁻¹),
    ⟨x⁻¹, (by simpa using hxA), _, hbw, rfl⟩, b, hbξ, ?_⟩, hpp⟩
  dsimp only
  rw [mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left]

end KLP.Haar.Cutoffs
