import DoubleWeight
import Schedule.Basics

/-! Rational paths of single-atom reweightings. The group, support and
inversion map stay fixed. No continuity of the Liouville property is used. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace LiouvilleProblem.Sensitivity.Path
open Reduction Tensor.Schedule

variable {G : Type} {μ ν : G →₀ ℝ} {c : G} {u v : ℝ}

theorem rat_one : RatReal 1 := ⟨1,by simp⟩
theorem plus (hu : RatReal u) (hv : RatReal v) : RatReal (u+v) := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  exact ⟨a+b, Rat.cast_add _ _⟩

theorem minus (hu : RatReal u) (hv : RatReal v) : RatReal (u-v) := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  exact ⟨a-b, Rat.cast_sub _ _⟩

theorem rat_boost (hr : ∀ x, RatReal (μ x)) (c : G) (hu : RatReal u) :
    ∀ x, RatReal (boost μ c u x) := by
  classical
  intro x
  simp only [boost, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
    Finsupp.single_apply, ← div_eq_inv_mul]
  refine RatReal.div (plus (hr x) ?_) (plus rat_one hu)
  split
  · exact hu
  · exact ⟨0,by simp⟩

variable [Group G]

theorem support_boost (ha : Admissible μ) (hc : c ∈ μ.support) (hi : c⁻¹ = c) (hu : 0 ≤ u) :
    (boost μ c u).support = μ.support := by
  ext x
  constructor
  · intro hx
    rcases boost_cover x (pos_of_mem (admissible_boost ha hi hu) hx) hu with hp | rfl
    · exact Finsupp.mem_support_iff.mpr hp.ne'
    · exact hc
  · exact fun hx => Finsupp.mem_support_iff.mpr (boost_pos hu c (pos_of_mem ha hx)).ne'

/-- Delete the identity and normalize. This preserves the whole harmonic equation. -/
theorem unhold [DecidableEq G] (ha : Admissible μ) (h1 : 1 ∈ μ.support)
    (hs : 1 < μ.support.card) (hr : ∀ x, RatReal (μ x)) :
    ∃ q : G →₀ ℝ, Admissible q ∧ q.support = μ.support.erase 1 ∧
      (∀ x, RatReal (q x)) ∧ (Liouville q ↔ Liouville μ) := by
  let t := 1 - μ 1
  have ht' : ∑ s ∈ μ.support.erase 1, μ s = t := by
    have h := sum_erase_add _ μ h1
    rw [ha.2.1] at h
    exact eq_sub_of_add_eq h
  have ht : 0 < t := by
    rw [← ht']
    apply sum_pos (fun _ hx => pos_of_mem ha (mem_of_mem_erase hx))
    rw [← card_pos, card_erase_of_mem h1]
    omega
  let q := t⁻¹ • μ.erase 1
  have hq : q.support = μ.support.erase 1 := by
    unfold q
    rw [Finsupp.support_smul_eq (inv_ne_zero ht.ne'), Finsupp.support_erase]
  have hx (x : G) : q x = (if x = 1 then 0 else μ x) / t := by
    simp only [q, Finsupp.smul_apply, smul_eq_mul, Finsupp.erase_apply, div_eq_inv_mul]
  have hμ : μ = boost q 1 (μ 1 / t) := by
    have hid : 1 + μ 1 / t = 1 / t := by
      field_simp
      simp [t]
    ext x
    simp only [boost, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, hid,
      Finsupp.single_apply, hx]
    by_cases h : x = 1
    · subst x
      simp
      exact (mul_div_cancel₀ _ ht.ne').symm
    · simp [h, Ne.symm h]
      exact (mul_div_cancel₀ _ ht.ne').symm
  refine ⟨q, ⟨?_, ?_, ?_, ?_⟩, hq, ?_, ?_⟩
  · intro x
    rw [hx]
    exact div_nonneg (by split; exact le_rfl; exact ha.1 x) ht.le
  · rw [hq]
    calc
      _ = ∑ s ∈ μ.support.erase 1, μ s / t := by
        refine sum_congr rfl fun s h => ?_
        rw [hx,ite_eq_right (mem_erase.mp h).1]
      _ = 1 := by rw [← sum_div, ht', div_self ht.ne']
  · intro x
    simp only [hx, inv_eq_one, ha.2.2.1]
  · apply top_unique
    rw [← ha.2.2.2, Subgroup.closure_le, hq]
    intro x h
    by_cases h' : x = 1
    · subst x
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (mem_erase.mpr ⟨h',h⟩)
  · intro x
    rw [hx]
    apply RatReal.div _ (minus rat_one (hr 1))
    split
    · exact ⟨0, by simp⟩
    · exact hr x
  · exact (liouville_hold (μ := q) (div_nonneg (ha.1 1) ht.le)).symm.trans
      (iff_of_eq (congrArg Liouville hμ.symm))


omit [Group G] in
private theorem combine (p : G →₀ ℝ) (g : G) (hu : 0 < u) (hv : 0 < v) :
    u • p + Finsupp.single g v = (u+v) • boost p g (v/u) := by
  classical
  have : 0 < 1+v/u := by positivity
  ext x
  simp only [boost, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, Finsupp.single_apply]
  split <;> field_simp
  ring

/-- Join two positive rational laws on the same generating involutions
by increasing a single unnormalized mass at each step. -/
theorem first_loss (ha : Admissible μ) (hb : Admissible ν)
    (hs : μ.support = ν.support) (hi : ∀ x ∈ μ.support, x * x = 1)
    (hr : ∀ x, RatReal (μ x)) (hr' : ∀ x, RatReal (ν x))
    (hl : Liouville μ) (hn : ¬ Liouville ν) :
    ∃ (c : G) (p : G →₀ ℝ) (w : ℝ), c ∈ μ.support ∧ p.support = μ.support ∧
      Admissible p ∧ (∀ x, RatReal (p x)) ∧ RatReal w ∧ 0 < w ∧
      Liouville p ∧ ¬ Liouville (boost p c w) := by
  classical
  by_contra! rule
  obtain ⟨C,hC⟩ := exists_nat_gt (∑ x ∈ μ.support, μ x / ν x)
  have hpos (x : G) (hx : x ∈ μ.support) : μ x < C * ν x :=
    (div_lt_iff₀ (pos_of_mem hb (hs ▸ hx))).mp
      ((single_le_sum (f:=fun x => μ x/ν x)
        (fun x _ => div_nonneg (ha.1 x) (hb.1 x)) hx).trans_lt hC)
  let a := fun x => (C:ℝ) * ν x - μ x
  have har (x : G) : RatReal (a x) := minus ((RatReal.of_nat C).mul (hr' x)) (hr x)
  have path (S : Finset G) (hS : S ⊆ μ.support) :
      ∃ (p : G →₀ ℝ) (t : ℝ), 0 < t ∧ RatReal t ∧ p.support = μ.support ∧
        Admissible p ∧ (∀ x, RatReal (p x)) ∧ Liouville p ∧
        μ + ∑ x ∈ S, Finsupp.single x (a x) = t • p := by
    induction S using Finset.induction_on with
    | empty => exact ⟨μ,1,one_pos,rat_one,rfl,ha,hr,hl,by simp⟩
    | @insert x S hx ih =>
      obtain ⟨p,t,ht,htr,hp,hpa,hpr,hpl,he⟩ := ih ((subset_insert x S).trans hS)
      have hxm := hS (mem_insert_self x S)
      have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right (hi x hxm)
      have hx' : 0 < a x := sub_pos.mpr (hpos x hxm)
      have h₁ := div_pos hx' ht
      have h₂ := (har x).div htr
      refine ⟨boost p x (a x/t),t+a x,add_pos ht hx',plus htr (har x),
        (support_boost hpa (hp.symm ▸ hxm) hxi h₁.le).trans hp,
        admissible_boost hpa hxi h₁.le,rat_boost hpr _ h₂,
        rule x p (a x/t) hxm hp hpa hpr h₂ h₁ hpl,?_⟩
      rw [sum_insert hx, add_comm (Finsupp.single _ _), ← add_assoc, he, combine p x ht hx']
  obtain ⟨p,t,ht,_,_,hpa,_,hpl,he⟩ := path μ.support (Subset.refl _)
  have he' : (C:ℝ) • ν = t • p := by
    rw [← he]
    ext x
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
      Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hx : x ∈ μ.support
    · simp [hx,a]
    · have hm : μ x = 0 := Finsupp.notMem_support_iff.mp hx
      have hn' : ν x = 0 := Finsupp.notMem_support_iff.mp (hs ▸ hx)
      simp [hx,hm,hn']
  have h := congrArg (fun q => eval q (fun _ => 1)) he'
  rw [eval_smul, eval_smul, eval_one hb, eval_one hpa, mul_one, mul_one] at h
  rw [h] at he'
  have heq : ν = p := by
    calc
      ν = t⁻¹ • (t • ν) := (inv_smul_smul₀ ht.ne' ν).symm
      _ = p := by rw [he', inv_smul_smul₀ ht.ne']
  exact hn (heq ▸ hpl)


/-- A finite subdivision of the one-coordinate segment gives a failure
at a relative increase strictly smaller than any prescribed positive number. -/
theorem small_loss (ha : Admissible μ) (hc : c ∈ μ.support) (hi : c⁻¹ = c)
    (hr : ∀ x, RatReal (μ x)) (hu : 0 < u) (hur : RatReal u)
    (hl : Liouville μ) (hn : ¬ Liouville (boost μ c u)) {r : ℝ} (h : 1 < r) :
    ∃ (p : G →₀ ℝ) (w : ℝ), Admissible p ∧ p.support = μ.support ∧
      (∀ x, RatReal (p x)) ∧ RatReal w ∧ 0 < w ∧ w < (r-1) * p c ∧
      Liouville p ∧ ¬ Liouville (boost p c w) := by
  by_contra! rule
  have ht := sub_pos.mpr h
  have hp := mul_pos ht (pos_of_mem ha hc)
  obtain ⟨n,hn'⟩ := exists_nat_gt (u/((r-1)*μ c))
  have hnp := (div_pos hu hp).trans hn'
  let d := u/n
  have hd : 0 < d := div_pos hu hnp
  have hdr := hur.div (RatReal.of_nat n)
  have hlt : d < (r-1)*μ c := by
    rw [show d = _ from rfl, div_lt_iff₀ hnp, mul_comm]
    exact (div_lt_iff₀ hp).mp hn'
  have path (j : ℕ) : Liouville (boost μ c (j*d)) := by
    induction j with
    | zero => simpa [boost] using hl
    | succ j ih =>
      have hx := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hd.le
      have hy : 0 < 1+j*d := by linarith
      have hx' := (RatReal.of_nat j).mul hdr
      rw [Nat.cast_succ, add_mul, one_mul, ← DoubleWeight.boost_twice μ c hx hd.le]
      refine rule _ _ (admissible_boost ha hi hx) (support_boost ha hc hi hx)
        (rat_boost hr c hx') (hdr.div (plus rat_one hx')) (div_pos hd hy) ?_ ih
      simp only [boost, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, Finsupp.single_eq_same,
        ← div_eq_inv_mul, ← mul_div_assoc]
      exact (div_lt_div_iff_of_pos_right hy).mpr
        (hlt.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) ht.le))
  apply hn
  simpa only [d, mul_div_cancel₀ _ hnp.ne'] using path n

end LiouvilleProblem.Sensitivity.Path

