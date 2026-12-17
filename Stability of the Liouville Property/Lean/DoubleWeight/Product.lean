import Reduction.Weights

/-!
A product with a two-element group lets us split the old mass at an
involution between two atoms with the same first-coordinate projection.
-/

open Finset
set_option autoImplicit false

namespace LiouvilleProblem

/-- The only modification being tested is doubling an existing involution's
weight, followed by renormalization. -/
def DoublingStability : Prop :=
  ∀ (G : Type) [Group G] (μ : G →₀ ℝ) (c : G),
    Admissible μ → 0 < μ 1 → c ≠ 1 → c⁻¹ = c → 0 < μ c →
    Liouville μ → Liouville (boost μ c (μ c))

namespace DoubleWeight

open Reduction
noncomputable section
variable {G : Type} {μ : G →₀ ℝ} {a : ℝ}

abbrev Bit := Multiplicative (ZMod 2)

def flip : Bit := Multiplicative.ofAdd 1

theorem bit_cases : ∀ b : Bit, b = 1 ∨ b = flip := by decide
theorem flip_ne_one : flip ≠ 1 := by decide
@[simp] theorem flip_mul : flip * flip = 1 := by decide
theorem bit_inv : ∀ b : Bit, b⁻¹ = b := by decide
theorem bit_univ : (univ : Finset Bit) = {1, flip} := by decide

/-- Product with a bit which stays still with probability `a`. -/
def productLaw (μ : G →₀ ℝ) (a : ℝ) : G × Bit →₀ ℝ :=
  Finsupp.onFinset (μ.support ×ˢ (univ : Finset Bit))
    (fun z => μ z.1 * (if z.2 = 1 then a else 1 - a)) (by
      rintro ⟨x,b⟩ h
      simp only [mem_product, mem_univ, and_true, Finsupp.mem_support_iff]
      exact fun hx => h (by simp [hx]))

theorem productLaw_apply (μ : G →₀ ℝ) (a : ℝ) (x : G) (b : Bit) :
    productLaw μ a (x,b) = μ x * (if b = 1 then a else 1 - a) := rfl

@[simp] theorem productLaw_one (μ : G →₀ ℝ) (a : ℝ) (x : G) :
    productLaw μ a (x,1) = μ x * a := by simp [productLaw_apply]

@[simp] theorem productLaw_flip (μ : G →₀ ℝ) (a : ℝ) (x : G) :
    productLaw μ a (x,flip) = μ x * (1 - a) := by simp [productLaw_apply, flip_ne_one]

theorem support_productLaw (μ : G →₀ ℝ) (ha : 0 < a) (ha' : a < 1) :
    (productLaw μ a).support = μ.support ×ˢ (univ : Finset Bit) := by
  ext ⟨x,b⟩
  have hb : 0 < (if b = 1 then a else 1 - a) := by
    split
    · exact ha
    · exact sub_pos.mpr ha'
  simp only [mem_product, mem_univ, and_true, Finsupp.mem_support_iff, productLaw_apply]
  exact ⟨fun h e => h (by rw [e, zero_mul]), fun h => mul_ne_zero h hb.ne'⟩

theorem eval_productLaw (μ : G →₀ ℝ) (ha : 0 < a) (ha' : a < 1) (f : G × Bit → ℝ) :
    eval (productLaw μ a) f = eval μ (fun s => a * f (s,1) + (1 - a) * f (s,flip)) := by
  unfold eval
  rw [support_productLaw μ ha ha', sum_product, bit_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair flip_ne_one.symm, productLaw_one, productLaw_flip]
  ring

theorem eval_project (μ : G →₀ ℝ) (ha : 0 < a) (ha' : a < 1) (f : G → ℝ) :
    eval (productLaw μ a) (fun s => f s.1) = eval μ f := by
  rw [eval_productLaw μ ha ha']
  apply congrArg (eval μ)
  funext x
  dsimp
  ring

variable [Group G]

theorem admissible_productLaw (hμ : Admissible μ) (h1 : 0 < μ 1)
    (ha : 0 < a) (ha' : a < 1) : Admissible (productLaw μ a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x,b⟩
    rw [productLaw_apply]
    exact mul_nonneg (hμ.1 x) (by split; exact ha.le; exact sub_nonneg.mpr ha'.le)
  · simpa [eval, hμ.2.1] using eval_project μ ha ha' (fun _ => 1)
  · rintro ⟨x,b⟩
    rw [Prod.inv_mk, productLaw_apply, productLaw_apply, hμ.2.2.1, bit_inv]
  · let K := Subgroup.closure (↑(productLaw μ a).support : Set (G × Bit))
    have hs (x : G) (hx : x ∈ μ.support) (b : Bit) : (x,b) ∈ K := by
      apply Subgroup.subset_closure
      change (x,b) ∈ (productLaw μ a).support
      rw [support_productLaw μ ha ha', mem_product]
      exact ⟨hx, mem_univ b⟩
    have hh : (⊤ : Subgroup G) ≤ K.comap (MonoidHom.inl G Bit) := by
      rw [← hμ.2.2.2, Subgroup.closure_le]
      exact fun x hx => hs x hx 1
    apply top_unique
    rintro ⟨x,b⟩ _
    have hx : (x,1) ∈ K := hh (Subgroup.mem_top x)
    have hb := hs 1 (Finsupp.mem_support_iff.mpr h1.ne') b
    simpa only [Prod.mk_mul_mk, one_mul, mul_one] using K.mul_mem hx hb

end
end DoubleWeight
end LiouvilleProblem
