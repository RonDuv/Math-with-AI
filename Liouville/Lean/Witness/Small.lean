import Witness
import Witness.Path

/-! One nonidentity generator on a fixed support of size seven suffices
for arbitrarily small rational relative increases, with no holding. -/

set_option autoImplicit false
namespace LiouvilleProblem
open Sensitivity.Path Reduction Tensor.Schedule

/-- A fixed group, support and atom. The rational laws may vary with
the bound on the relative increase of this atom before normalization. -/
def SmallChanges : Prop :=
  ∃ (G : Type) (_ : Group G) (S : Finset G) (c : G),
    S.card = 7 ∧ 1 ∉ S ∧ c ∈ S ∧ (∀ g ∈ S, g*g = 1) ∧
    ∀ r : ℝ, 1 < r → ∃ (p : G →₀ ℝ) (w : ℝ),
      Admissible p ∧ p.support = S ∧ Admissible (boost p c w) ∧
      (boost p c w).support = S ∧
      (∀ x, RatReal (p x)) ∧ RatReal w ∧ (∀ x, RatReal (boost p c w x)) ∧
      0 < w ∧ w < (r-1) * p c ∧ Liouville p ∧ ¬ Liouville (boost p c w)

theorem EightElementExample.small (h : EightElementExample) : SmallChanges := by
  classical
  obtain ⟨G,I,μ,ν,hμ,hν,hs,hsize,h1,hg,hr,hr',hl,f,hb,hf,x,y,hxy⟩ := h
  have hn : ¬ Liouville ν := fun h => hxy (h f hb hf x y)
  obtain ⟨p,hp,sp,rp,lp⟩ := unhold hμ h1 (by omega) hr
  obtain ⟨q,hq,sq,rq,lq⟩ := unhold hν (hs ▸ h1) (by rw [← hs]; omega) hr'
  have hsp : p.support = q.support := by rw [sp,sq,hs]
  have hgp (g : G) (h : g ∈ p.support) : g*g = 1 := by
    rw [sp] at h
    exact hg g (Finset.mem_of_mem_erase h)
  obtain ⟨c,p',u,hc,hs',ha,hrp,hu,hu',hl',hn'⟩ :=
    first_loss hp hq hsp hgp rp rq (lp.mpr hl) (mt lq.mp hn)
  have hi := inv_eq_of_mul_eq_one_right (hgp c hc)
  refine ⟨G,I,p.support,c,?_,?_,hc,hgp,?_⟩
  · rw [sp, Finset.card_erase_of_mem h1,hsize]
  · rw [sp]
    exact Finset.notMem_erase _ _
  intro r h
  obtain ⟨m,w,hm,hsm,rm,rw',hw,hw',lm,nm⟩ :=
    small_loss ha (hs'.symm ▸ hc) hi hrp hu' hu hl' hn' h
  have sm := hsm.trans hs'
  exact ⟨m,w,hm,sm,admissible_boost hm hi hw.le,
    (support_boost hm (sm.symm ▸ hc) hi hw.le).trans sm,
    rm,rw',rat_boost rm c rw',hw,hw',lm,nm⟩

theorem small_changes : SmallChanges := counterexample.small

end LiouvilleProblem
