import Witness.Small
import Witness.Split

/-! A fixed generating support and a single atom for every prescribed
multiplicative increase. The starting law may depend on the factor. -/
set_option autoImplicit false
namespace LiouvilleProblem
open Sensitivity Sensitivity.Path DoubleWeight Reduction Tensor.Schedule

/-- Eight distinct nonidentity involutions. For every factor strictly
larger than one, multiplying just the raw mass of the same generator
by this factor before normalization can destroy the Liouville property. -/
def PrescribedFactor : Prop :=
  ∃ (G : Type) (_ : Group G) (S : Finset G) (c : G),
    S.card = 8 ∧ 1 ∉ S ∧ c ∈ S ∧ (∀ g ∈ S, g*g = 1) ∧
    ∀ r : ℝ, 1 < r → ∃ (μ ν : G →₀ ℝ),
      Admissible μ ∧ Admissible ν ∧ μ.support = S ∧ ν.support = S ∧
      ν = boost μ c ((r-1) * μ c) ∧
      (RatReal r → (∀ x, RatReal (μ x)) ∧ (∀ x, RatReal (ν x))) ∧
      Liouville μ ∧ ¬ Liouville ν

theorem SmallChanges.prescribed (h : SmallChanges) : PrescribedFactor := by
  obtain ⟨G,I,S,c,hs,h1,hc,hi,H⟩ := h
  have sq := sq_liftSet hc hi
  have mem := flip_mem_liftSet S c
  refine ⟨G × Bit,inferInstance,liftSet S c,(c,flip),?_,one_notMem_liftSet h1,mem,sq,?_⟩
  · rw [card_liftSet, hs]
  intro r hr
  obtain ⟨p,w,hp,sp,_,_,rp,rw',_,hw,hw',hl,hn⟩ := H r hr
  have hci := inv_eq_of_mul_eq_one_right (hi c hc)
  obtain ⟨q,hq,sq',rq,lq,nq⟩ :=
    lift_factor hp (sp.symm ▸ hc) hci rp hr hw hw' rw' hl hn
  rw [sp] at sq'
  have pos := mul_pos (sub_pos.mpr hr) (pos_of_mem hq (sq'.symm ▸ mem))
  have hinv := inv_eq_of_mul_eq_one_right (sq _ mem)
  refine ⟨q,_,hq,admissible_boost hq hinv pos.le,sq',
    (support_boost hq (sq'.symm ▸ mem) hinv pos.le).trans sq',rfl,?_,lq,nq⟩
  exact fun hrat => ⟨rq hrat,rat_boost (rq hrat) _ ((minus hrat rat_one).mul (rq hrat _))⟩

theorem prescribed_factor : PrescribedFactor := small_changes.prescribed

end LiouvilleProblem
