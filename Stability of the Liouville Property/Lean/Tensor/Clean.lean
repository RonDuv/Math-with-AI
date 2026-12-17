import Tensor.Inclusion

/-! Thin the simple records of the new category to the exact nominal
proportions, keeping a rate β. This construction only decreases rates. -/
open scoped BigOperators
open LiouvilleProblem.RankTest
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical
variable {X Z W V : Type} {C : ℕ → Alphabet} [AddCommGroup V] [Module F V]

structure Cut (r : Rates X) (read : X → List (Letter C)) (c : ℕ) (p : Law Z) (β : ℝ) where
  enc : Z → Letter C
  inj : Function.Injective enc
  category : ∀ z, (enc z).1 = c
  pos : 0 < β
  full : ∀ z, 0 < p.wt z
  available : ∀ z, β * p.wt z ≤ r.mass (fun x => high c (read x) = [enc z])

namespace Cut
variable {r : Rates X} {read : X → List (Letter C)} {c : ℕ} {p : Law Z} {β : ℝ}
    (u : Cut r read c p β)

abbrev Fiber (z : Z) := {x : X // high c (read x) = [u.enc z]}

abbrev Clean := Σ z, u.Fiber z

def records (z : Z) : Rates (u.Fiber z) :=
  r.restrict (fun x => high c (read x) = [u.enc z])

theorem records_pos (z : Z) : 0 < (u.records z).total :=
  (mul_pos u.pos (u.full z)).trans_le (u.available z)

def fraction (z : Z) := β * p.wt z / (u.records z).total

theorem fraction_nn (z : Z) : 0 ≤ u.fraction z :=
  div_nonneg (mul_nonneg u.pos.le (p.nn _)) (u.records_pos z).le

theorem fraction_le (z : Z) : u.fraction z ≤ 1 :=
  (div_le_one (u.records_pos z)).mpr (u.available z)

def wt (y : u.Clean) : ℝ := u.fraction y.1 * r.wt y.2.val

theorem nn (y : u.Clean) : 0 ≤ u.wt y := mul_nonneg (u.fraction_nn _) (r.nn _)

theorem hs_fiber (z : Z) : HasSum (fun y => u.wt ⟨z,y⟩) (β * p.wt z) := by
  have h := (u.records z).hs.mul_left (u.fraction z)
  rw [fraction, div_mul_cancel₀ _ (u.records_pos z).ne'] at h
  exact h

def rates : Rates u.Clean where
  wt := u.wt
  total := β
  nn := u.nn
  hs := by
    refine hs_sigma u.nn u.hs_fiber ?_
    simpa only [mul_one] using p.hs.mul_left β

theorem rates_pos : 0 < u.rates.total := u.pos

theorem has_project (f : Z → ℝ) (hn : ∀ z, 0 ≤ f z)
    {a : ℝ} (h : p.Has f a) : (u.rates.normal u.rates_pos).Has (fun y => f y.1) a := by
  refine hs_sigma (fun y => mul_nonneg ((u.rates.normal u.rates_pos).nn y) (hn _)) ?_ h
  intro z
  have h₁ := ((u.hs_fiber z).div_const β).mul_right (f z)
  rw [mul_div_cancel_left₀ _ u.pos.ne'] at h₁
  exact h₁

theorem tracks [Fintype Z] : (u.rates.normal u.rates_pos).Tracks Sigma.fst p := by
  intro z
  have h := p.has_flag (fun y => y = z)
  rw [Law.E_eq_flag] at h
  exact u.has_project (fun x => flag (x = z)) (fun _ => flag_nonneg _) h

def toLevel (y : u.Clean) : Level read c :=
  ⟨y.2.val,high_single (u.category _) y.2.property⟩

theorem toLevel_injective : Function.Injective u.toLevel := by
  rintro ⟨z,x,hx⟩ ⟨w,y,hy⟩ he
  have hxy : x = y := congrArg Subtype.val he
  subst y
  have he' : u.enc z = u.enc w := by
    have h : [u.enc z] = [u.enc w] := hx.symm.trans hy
    simpa using h
  have hzw := u.inj he'
  subst w
  rfl

def incl : Inclusion u.rates (r.level read c) where
  f := u.toLevel
  inj := u.toLevel_injective
  wt := fun y => mul_le_of_le_one_left (r.nn y.2.val) (u.fraction_le y.1)

def inclNext : Inclusion ((r.below read c).union u.rates) (r.below read (c+1)) :=
  (u.incl.union (r.below read c)).trans (expand r read c)

include u in
theorem rate_le : β ≤ (r.level read c).total := u.incl.total

include u in
theorem actual_pos : 0 < (r.level read c).total := u.pos.trans_le u.rate_le

theorem dominates [Fintype Z] [Fintype W] (f : Z → W) (g : Level read c → W)
    (he : ∀ y, f y.1 = g (u.toLevel y)) (w : W) {d : ℝ}
    (hd : d * (r.level read c).total ≤ β) :
    d * (p.image f).wt w ≤ (((r.level read c).normal u.actual_pos).image g).wt w := by
  have h := u.incl.image_le u.rates_pos u.actual_pos (fun y => f y.1) g he w
  have he' : (u.rates.normal u.rates_pos).image (fun y => f y.1) = p.image f := by
    apply Law.tracks_unique
    intro v
    exact (u.has_project (fun z => flag (f z = v)) (fun _ => flag_nonneg _) (p.has_flag (fun z => f z = v))).eq
  rw [he'] at h
  apply le_of_mul_le_mul_left _ u.actual_pos
  rw [← mul_assoc, mul_comm _ d]
  exact le_trans (mul_le_mul_of_nonneg_right hd ((p.image f).nn w)) h

theorem perturb (g : Below read c ⊕ u.Clean → Aut V) (h : Below read (c+1) → Aut V)
    (v : V) (hv : v ≠ 0) (hg : ∀ x, g x = h (u.inclNext.f x))
    {s : ℝ} (hs : 0 < s) {γ : ℝ} (hγ : (r.level read c).total ≤ γ) :
    |(r.below read (c+1)).pivot h v s - ((r.below read c).union u.rates).pivot g v s| ≤
      (γ - β)/s := by
  apply u.inclNext.perturb g h v hv hg hs (sub_nonneg.mpr (u.rate_le.trans hγ))
  change (r.below read (c+1)).total ≤ (r.below read c).total + β + _
  rw [← r.below_total]
  linarith

end Cut
end LiouvilleProblem.Tensor
