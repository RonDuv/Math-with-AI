import OrderT.Transport

/-! Extract an arbitrary supported admissible family from a single interval.
The commutator equation is checked after right multiplication by c * k * B,
so all calculations use forward images only. -/
set_option autoImplicit false
noncomputable section
namespace OrderT

namespace Loc
open OrderT.Dyadic

variable {x l a b t : ℝ} {k c f P B : Lift}

theorem Carries.fix_outer (hc : Carries x l a b c) (hf : Supported f a b)
    (ht : x+l*(3/4) ≤ t) (hu : t ≤ x+l*(1/2)+1) : f (c t) = c t := by
  apply hf
  · have h := c.mono ht
    rw [hc _ (by norm_num) le_rfl,chart_right] at h
    exact h
  · have h := c.mono hu
    rw [Lift.add_one,hc _ le_rfl (by norm_num),chart_left] at h
    exact h

theorem Carries.fix_lower (hc : Carries x l a b c) (hl' : l ≤ 1)
    (hf : Supported f a b) (ht : x ≤ t) (hu : t ≤ x+l*(1/2)) : f (c t) = c t := by
  have h := hc.fix_outer hf (t := t+1) (by linarith) (by linarith)
  rwa [Lift.add_one,Lift.add_one,add_left_inj] at h

theorem Copied.half (hp : Copied a b f P) : P (1/2) = 1/2 :=
  hp.left _ (by norm_num) le_rfl

theorem Copied.quarter (hp : Copied a b f P) : P (3/4) = 3/4 := by
  have h := hp.right (1/2) le_rfl (by norm_num)
  rw [hp.half,show rise (1/2) = 3/4 by norm_num [rise]] at h
  exact h

theorem Copied.one (hp : Copied a b f P) : P 1 = 1 := by
  have h := hp.left 0 le_rfl (by norm_num)
  simpa [h] using P.add_one 0

def Agrees (x l : ℝ) (B P : Lift) : Prop :=
  ∀ t, 0 ≤ t → t ≤ 1 → B (x+l*t) = x+l*P t

theorem slot_coord (hl : 0 < l) {r : ℝ} (ht : x ≤ t) (hu : t ≤ x+l*r) :
    ∃ s, 0 ≤ s ∧ s ≤ r ∧ t = x+l*s := by
  refine ⟨(t-x)/l, div_nonneg (sub_nonneg.mpr ht) hl.le, ?_, ?_⟩
  · exact (div_le_iff₀' hl).mpr (by linarith)
  · rw [mul_div_cancel₀ _ hl.ne',add_sub_cancel]

theorem Agrees.off (hB : Agrees x l B P) (hk : Stretches x l k) (hp : Copied a b f P)
    (hl : 0 < l) (hc : Carries x l a b c) (hf : Supported f a b)
    (ht : x+l ≤ t) (hu : t ≤ x+1) : f (c (k (B t))) = c (B (k t)) := by
  have hb₀ : B x = x := by
    have h := hB 0 le_rfl (by norm_num)
    simpa [hp.left 0 le_rfl (by norm_num)] using h
  have hb₁ : B (x+l) = x+l := by simpa [hp.one] using hB 1 (by norm_num) le_rfl
  have hb₂ : x+l ≤ B t := by simpa [hb₁] using B.mono ht
  have hb₃ : B t ≤ x+1 := by simpa [hb₀] using B.mono hu
  rw [hk.fixed _ ht hu,hk.fixed _ hb₂ hb₃]
  exact hc.fix_outer hf (by linarith) (by linarith)

/-- On the image under k of the first half of the slot, B equals the
transported map on the initial copy, and is trivial to its left. -/
theorem Agrees.base (hB : Agrees x l B P) (hp : Copied a b f P)
    (hl : 0 < l) (hl' : l ≤ 1) (hc : Carries x l a b c) (hf : Supported f a b)
    (ht : x ≤ t) (hu : t ≤ x+l*(3/4)) : f (c t) = c (B t) := by
  obtain ⟨s,hs,hs',rfl⟩ := slot_coord hl ht hu
  rw [hB s hs (by linarith)]
  rcases le_total s (1/2) with he|he
  · rw [hp.left s hs he]
    exact hc.fix_lower hl' hf (by simpa using affine_le x hl hs) (affine_le x hl he)
  have hl₁ : 1/2 ≤ P s := by simpa only [hp.half] using P.mono he
  have hl₂ : P s ≤ 3/4 := by simpa only [hp.quarter] using P.mono hs'
  rw [hc s he hs',hc (P s) hl₁ hl₂,hp.mid s he hs']


theorem Agrees.initial (hB : Agrees x l B P) (hk : Stretches x l k) (hp : Copied a b f P)
    (hl : 0 < l) (hl' : l ≤ 1) (hc : Carries x l a b c) (hf : Supported f a b)
    (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    f (c (k (B (x+l*t)))) = c (B (k (x+l*t))) := by
  rw [hB _ ht (by linarith),hp.left _ ht hu]
  apply hB.base hp hl hl' hc hf
  · have hx : x ≤ x+l*t := by simpa using affine_le x hl ht
    simpa [hk.start] using k.mono hx
  · have e := k.mono (affine_le x hl hu)
    rw [hk.half _ le_rfl (by norm_num),show rise (1/2) = 3/4 by norm_num [rise]] at e
    exact e

theorem Agrees.tail (hB : Agrees x l B P) (hk : Stretches x l k) (hp : Copied a b f P)
    (hl : 0 < l) (hl' : l ≤ 1) (hc : Carries x l a b c) (hf : Supported f a b)
    (ht : 1/2 ≤ t) (hu : t ≤ 1) :
    f (c (k (B (x+l*t)))) = c (B (k (x+l*t))) := by
  have h₁ : 1/2 ≤ P t := by simpa only [hp.half] using P.mono ht
  have h₂ : P t ≤ 1 := by simpa [hp.one] using P.mono hu
  rw [hB t (by linarith) hu,hk.half _ h₁ h₂,hk.half _ ht hu,
    hB (rise t) (by unfold rise; linarith) (by unfold rise; linarith),hp.right t ht hu]
  apply hc.fix_outer hf
  · exact affine_le x hl (by unfold rise; linarith)
  · have hle := affine_le x hl (show rise (P t) ≤ 1 by unfold rise; linarith)
    linarith

theorem Agrees.extract (hB : Agrees x l B P) (hk : Stretches x l k) (hp : Copied a b f P)
    (hl : 0 < l) (hl' : l ≤ 1) (hc : Carries x l a b c) (hf : Supported f a b) :
    f = c * (B * k * B⁻¹ * k⁻¹) * c⁻¹ := by
  apply mul_right_cancel (b := c * k * B)
  apply Lift.eqOn_segment x
  intro t ht ht'
  simp only [Lift.mul_apply,Lift.inv_apply]
  rcases le_total t (x+l) with hu|hu
  · obtain ⟨s,hs,hs',rfl⟩ := slot_coord hl ht (r := 1) (by simpa using hu)
    rcases le_total s (1/2) with he|he
    · exact hB.initial hk hp hl hl' hc hf hs he
    · exact hB.tail hk hp hl hl' hc hf he hs'
  · exact hB.off hk hp hl hc hf hu ht'

end Loc

/-- For any supported admissible family, a single map on the slot encodes
its value as a conjugate of a commutator. The two auxiliary lifts are
chosen before the family. -/
theorem localize {x l a b : ℝ} (hl : 0 < l) (hl' : l ≤ 1) (hab : a < b) (hba : b < a+1) :
    ∃ k c : Lift, (∃ L : ℝ, Bi L k) ∧ (∃ L : ℝ, Bi L c) ∧
      ∀ F : Input → Lift, Admissible F → (∀ X, Supported (F X) a b) →
        ∃ p : Recipe, ∀ (X : Input) (B : Lift),
          (∀ t : ℝ, 0 ≤ t → t ≤ 1 → B (x + l*t) = x + l*(p.val X t)) →
          F X = c * (B * k * B⁻¹ * k⁻¹) * c⁻¹ := by
  obtain ⟨k,bk,hk⟩ := Loc.make_stretch x hl hl'
  obtain ⟨c,bc,hc⟩ := Loc.make_carrier x hl hl' hab hba
  refine ⟨k,c,bk,bc,?_⟩
  intro F h hs
  obtain ⟨p,hp⟩ := Loc.makeCopies hab hba h hs
  exact ⟨p,fun X _ hB => Loc.Agrees.extract hB hk (hp X) hl hl' hc (hs X)⟩

end OrderT

