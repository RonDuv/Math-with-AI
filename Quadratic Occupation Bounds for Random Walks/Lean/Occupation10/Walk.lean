import Occupation10.Block
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The real regular representation on finite functions, with its counting norm. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
noncomputable section
namespace Occupation10

variable {G : Type}

@[instance_reducible] private def countingCore (G : Type) : InnerProductSpace.Core ℝ (G →₀ ℝ) where
  inner f g := f.sum fun i a => a * g i
  conj_inner_symm f g := by
    simp only [starRingEnd_apply, star_trivial]
    rw [g.sum_of_support_subset (Finset.subset_union_right (s₁ := f.support)) (fun i a => a * f i)
          (fun _ _ => zero_mul _),
        f.sum_of_support_subset (Finset.subset_union_left (s₂ := g.support)) (fun i a => a * g i)
          (fun _ _ => zero_mul _)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  re_inner_nonneg f := by
    change (0 : ℝ) ≤ ∑ i ∈ f.support, f i * f i
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  add_left f g h := by
    exact Finsupp.sum_add_index' (h := fun i a => a * h i)
      (fun i => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  smul_left f g c := by
    rw [Finsupp.sum_smul_index (fun _ => zero_mul _)]
    simp only [starRingEnd_apply, star_trivial, Finsupp.sum, Finset.mul_sum, mul_assoc]
  definite f h := by
    change (∑ i ∈ f.support, f i * f i) = 0 at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ f.support) => mul_self_nonneg (f i))).mp h
    ext i
    by_cases hi : i ∈ f.support
    · simpa using (mul_self_eq_zero.mp (hz i hi))
    · exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)

scoped instance countingNorm (G : Type) : NormedAddCommGroup (G →₀ ℝ) :=
  (countingCore G).toNormedAddCommGroup

scoped instance countingInner (G : Type) : InnerProductSpace ℝ (G →₀ ℝ) :=
  InnerProductSpace.ofCore (countingCore G).toCore

theorem inner_count (f g : G →₀ ℝ) :
    ⟪f, g⟫_ℝ = ∑ i ∈ f.support, f i * g i := rfl

theorem norm_sq_count (f : G →₀ ℝ) :
    ‖f‖^2 = ∑ i ∈ f.support, (f i)^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_count]
  simp only [sq]

def total (f : G →₀ ℝ) : ℝ := ∑ i ∈ f.support, f i

def volume (f : G →₀ ℝ) : ℝ := (total f)^2 / ‖f‖^2

variable [Group G]

private def permute (e : G ≃ G) : (G →₀ ℝ) ≃ₗᵢ[ℝ] (G →₀ ℝ) :=
  (Finsupp.domLCongr e).isometryOfInner (by
    intro f g
    change ((Finsupp.domLCongr (R := ℝ) e) f).sum
      (fun i a => a * (Finsupp.domLCongr (R := ℝ) e g) i) = f.sum (fun i a => a * g i)
    simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj e.injective,
      Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply])

def rho : G →* ((G →₀ ℝ) ≃ₗᵢ[ℝ] (G →₀ ℝ)) where
  toFun g := permute (Equiv.mulRight g).symm
  map_one' := by
    ext f x
    change f (x * 1) = f x
    rw [mul_one]
  map_mul' a b := by
    ext f x
    change f (x * (a*b)) = f (x*a*b)
    rw [mul_assoc]

@[simp] theorem rho_apply (g : G) (f : G →₀ ℝ) (x : G) :
    rho g f x = f (x * g) := rfl

@[simp] theorem total_rho (g : G) (f : G →₀ ℝ) : total (rho g f) = total f := by
  let e := (Equiv.mulRight g).symm
  change (Finsupp.equivMapDomain e f).sum (fun _ a => a) = f.sum (fun _ a => a)
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj e.injective]

def energy (S : Finset G) (f : G →₀ ℝ) : ℝ :=
  avg S (fun s => ‖rho s f - f‖^2)

/-- Decrease effective volume by a larger factor than the cost in Rayleigh quotient. -/
def Improve (S : Finset G) : Prop :=
  ∃ D K ε : ℝ, 1 < D ∧ D < K ∧ 0 < ε ∧ ∀ f : G →₀ ℝ,
    (∀ x, 0 ≤ f x) → f ≠ 0 → energy S f ≤ ε * ‖f‖^2 →
    ∃ g : G →₀ ℝ, (∀ x, 0 ≤ g x) ∧ g ≠ 0 ∧
      energy S g * ‖f‖^2 ≤ D * energy S f * ‖g‖^2 ∧ K * volume g ≤ volume f

end Occupation10
