import Power.Square

/-!
Finite changes of weight. The parameter is the mass added before normalizing.
A positive atom at the identity lets us use powers without any periodicity
assumption on the original walk.
-/

open Finset
set_option autoImplicit false

namespace LiouvilleProblem
noncomputable section
variable {G : Type}

/-- Add weight at one point and normalize. -/
def boost (μ : G →₀ ℝ) (c : G) (w : ℝ) : G →₀ ℝ :=
  (1 + w)⁻¹ • (μ + Finsupp.single c w)

/-- Add weight at a point and its inverse, counting both even if they agree. -/
def boostPair [Group G] (μ : G →₀ ℝ) (g : G) (w : ℝ) : G →₀ ℝ :=
  (1 + 2*w)⁻¹ • (μ + Finsupp.single g w + Finsupp.single g⁻¹ w)

/-- The test only changes a weight at an existing involution. -/
def InvolutionStability : Prop :=
  ∀ (G : Type) [Group G] (μ : G →₀ ℝ) (c : G) (w : ℝ),
    Admissible μ → 0 < μ 1 → c ≠ 1 → c⁻¹ = c → 0 < μ c → 0 < w →
    Liouville μ → Liouville (boost μ c w)

/-- Only laws with the same support containing the identity. -/
def FixedSupportStability : Prop :=
  ∀ (G : Type) [Group G] (μ ν : G →₀ ℝ),
    Admissible μ → Admissible ν → 0 < μ 1 → 0 < ν 1 →
    μ.support = ν.support → Liouville μ → Liouville ν

namespace Reduction

def eval (μ : G →₀ ℝ) (f : G → ℝ) : ℝ := ∑ s ∈ μ.support, μ s * f s

theorem eval_add (μ ν : G →₀ ℝ) (f : G → ℝ) :
    eval (μ + ν) f = eval μ f + eval ν f := by
  change Finsupp.liftAddHom (fun g => AddMonoidHom.mulRight (f g)) (μ + ν) = _
  rw [map_add]
  rfl

theorem eval_single (x : G) (w : ℝ) (f : G → ℝ) :
    eval (Finsupp.single x w) f = w * f x := by
  change Finsupp.liftAddHom (fun g => AddMonoidHom.mulRight (f g)) (Finsupp.single x w) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem eval_smul (t : ℝ) (μ : G →₀ ℝ) (f : G → ℝ) :
    eval (t • μ) f = t * eval μ f := by
  change (t • μ).sum (fun x a => a * f x) = _
  rw [Finsupp.sum_smul_index (by simp)]
  simp only [Finsupp.sum, eval, mul_sum, mul_assoc]

theorem eval_boost (μ : G →₀ ℝ) (c : G) (w : ℝ) (f : G → ℝ) :
    eval (boost μ c w) f = (1+w)⁻¹ * (eval μ f + w * f c) := by
  rw [boost, eval_smul, eval_add, eval_single]

variable [Group G] {μ ν : G →₀ ℝ} {c g : G} {w : ℝ}

theorem eval_pair (μ : G →₀ ℝ) (g : G) (w : ℝ) (f : G → ℝ) :
    eval (boostPair μ g w) f =
      (1+2*w)⁻¹ * (eval μ f + w * (f g + f g⁻¹)) := by
  rw [boostPair, eval_smul, eval_add, eval_add, eval_single, eval_single, mul_add w, add_assoc]

theorem eval_one (hμ : Admissible μ) : eval μ (fun _ => 1) = 1 := by
  simp [eval, hμ.2.1]

theorem pos_of_mem (hμ : Admissible μ) {x : G} (hx : x ∈ μ.support) : 0 < μ x :=
  lt_of_le_of_ne (hμ.1 x) (Finsupp.mem_support_iff.mp hx).symm

theorem gen_mono (hμ : Admissible μ) (h : ∀ x, 0 < μ x → 0 < ν x) :
    Subgroup.closure (↑ν.support : Set G) = ⊤ := by
  apply top_unique
  rw [← hμ.2.2.2]
  exact Subgroup.closure_mono fun x hx => Finsupp.mem_support_iff.mpr (h x (pos_of_mem hμ hx)).ne'

omit [Group G] in
theorem single_nonneg (hw : 0 ≤ w) (x y : G) : 0 ≤ Finsupp.single x w y := by
  classical
  rw [Finsupp.single_apply]
  split <;> simp_all

omit [Group G] in
theorem boost_pos (hw : 0 ≤ w) (c : G) {x : G} (hx : 0 < μ x) : 0 < boost μ c w x :=
  mul_pos (inv_pos.mpr (by linarith : (0:ℝ) < 1 + w))
    (add_pos_of_pos_of_nonneg hx (single_nonneg hw c x))

omit [Group G] in
theorem boost_cover (x : G) (hx : 0 < boost μ c w x) (hw : 0 ≤ w) :
    0 < μ x ∨ x = c := by
  classical
  by_cases h : x = c
  · exact Or.inr h
  · left
    simp only [boost, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
      Finsupp.single_apply, ite_eq_right (Ne.symm h), add_zero] at hx
    exact pos_of_mul_pos_right hx (inv_nonneg.mpr (by linarith))

theorem admissible_boost (hμ : Admissible μ) (hc : c⁻¹ = c) (hw : 0 ≤ w) :
    Admissible (boost μ c w) := by
  classical
  have hp : 0 < 1+w := by linarith
  refine ⟨fun x => mul_nonneg (inv_nonneg.mpr hp.le) (add_nonneg (hμ.1 x)
    (single_nonneg hw c x)), ?_, ?_, gen_mono hμ (fun _ => boost_pos hw c)⟩
  · have ht := eval_boost μ c w (fun _ => 1)
    rw [eval_one hμ, mul_one, inv_mul_cancel₀ hp.ne'] at ht
    simpa [eval] using ht
  · intro x
    have he : c = x⁻¹ ↔ c = x := by rw [← inv_inj, inv_inv, hc]
    simp only [boost, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, hμ.2.2.1, he]

theorem pair_pos (hw : 0 ≤ w) (g : G) {x : G} (hx : 0 < μ x) : 0 < boostPair μ g w x :=
  mul_pos (inv_pos.mpr (by linarith : (0:ℝ) < 1 + 2*w))
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hx (single_nonneg hw g x))
      (single_nonneg hw g⁻¹ x))

theorem admissible_pair (hμ : Admissible μ) (g : G) (hw : 0 ≤ w) :
    Admissible (boostPair μ g w) := by
  classical
  have hp : 0 < 1+2*w := by linarith
  refine ⟨fun x => mul_nonneg (inv_nonneg.mpr hp.le) (add_nonneg
    (add_nonneg (hμ.1 x) (single_nonneg hw g x)) (single_nonneg hw g⁻¹ x)),
    ?_, ?_, gen_mono hμ (fun _ => pair_pos hw g)⟩
  · have ht := eval_pair μ g w (fun _ => 1)
    rw [eval_one hμ, show w * (1+1) = 2*w by ring, inv_mul_cancel₀ hp.ne'] at ht
    simpa [eval] using ht
  · intro x
    have he : g = x⁻¹ ↔ g⁻¹ = x := by rw [← inv_inj, inv_inv]
    simp only [boostPair, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply,
      hμ.2.2.1, inv_inj, he]
    rw [add_right_comm]

theorem liouville_hold (hw : 0 ≤ w) : Liouville (boost μ 1 w) ↔ Liouville μ := by
  have hp : 0 < 1+w := by linarith
  have hf (f : G → ℝ) (x : G) :
      f x = eval (boost μ 1 w) (fun s => f (x*s)) ↔ f x = eval μ (fun s => f (x*s)) := by
    rw [eval_boost, mul_one, ← div_eq_inv_mul, eq_div_iff hp.ne']
    constructor <;> intro h <;> linarith
  constructor
  · exact fun h f hb ha => h f hb (fun x => (hf f x).mpr (ha x))
  · exact fun h f hb ha => h f hb (fun x => (hf f x).mp (ha x))

theorem hold_pos (hμ : Admissible μ) : 0 < boost μ 1 1 1 := by
  simp only [boost, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, Finsupp.single_eq_same]
  have h := hμ.1 1
  positivity

end Reduction
end
end LiouvilleProblem
