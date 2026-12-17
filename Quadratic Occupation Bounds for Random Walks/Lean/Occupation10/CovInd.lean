import Occupation10.Block
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-! Finite-index derived groups and actions of orthogonal matrices in dimension at most two. -/

set_option autoImplicit false
open scoped Classical
namespace Occupation10.Cov
noncomputable section

variable {G : Type} [Group G]

theorem marks_fg {S : Finset G} (hS : Marks S) : Group.FG G := by
  apply Group.fg_iff.mpr
  refine ⟨S, eq_top_iff.mpr ?_, S.finite_toSet⟩
  intro g _
  obtain ⟨w, h, rfl⟩ := hS.2.2 g
  exact Subgroup.list_prod_mem _ fun x hx => Subgroup.subset_closure (h x hx)

theorem derived_finite [Group.FG G] (hn : ¬ Indicable G) (H : Subgroup G)
    [H.FiniteIndex] : (⁅H, H⁆ : Subgroup G).FiniteIndex := by
  have : Group.FG (Group.Abelianization H) :=
    Group.fg_of_surjective (Group.Abelianization.surjective_of H)
  have hfin : Finite (Group.Abelianization H) := by
    obtain ⟨I, J, _, _, p, hp, e, ⟨f⟩⟩ :=
      CommGroup.equiv_free_prod_prod_multiplicative_zmod (Group.Abelianization H)
    by_cases h : Nonempty J
    · let j := h.some
      let z : H →* Multiplicative ℤ :=
        ((Pi.evalMonoidHom (fun _ : J => Multiplicative ℤ) j).comp
          (MonoidHom.fst _ _)).comp (f.toMonoidHom.comp Group.Abelianization.of)
      apply False.elim
      apply hn
      refine ⟨H, inferInstance, z, fun n => ?_⟩
      obtain ⟨a, ha⟩ := (Group.Abelianization.surjective_of H) (f.symm (fun _ => n, 1))
      refine ⟨a, ?_⟩
      change (f (Group.Abelianization.of a)).1 j = n
      rw [ha, f.apply_symm_apply]
    · let : IsEmpty J := not_nonempty_iff.mp h
      have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
      exact Finite.of_injective f f.injective
  have : (commutator H).FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hfin
  constructor
  rw [← Subgroup.map_subtype_commutator, Subgroup.index_map_subtype]
  exact mul_ne_zero Subgroup.index_ne_zero Subgroup.index_ne_zero

theorem derived_trivial {X : Type} (f : G → X → X)
    (h1 : ∀ x, f 1 x = x) (hm : ∀ g h x, f (g*h) x = f g (f h x))
    (H : Subgroup G)
    (hc : ∀ g ∈ H, ∀ h ∈ H, ∀ x, f g (f h x) = f h (f g x)) :
    ∀ g ∈ (⁅H, H⁆ : Subgroup G), ∀ x, f g x = x := by
  let K : Subgroup G := {
    carrier := {g | ∀ x, f g x = x}
    one_mem' := h1
    mul_mem' := by
      intro g h hg hh x
      rw [hm, hg, hh]
    inv_mem' := by
      intro g hg x
      rw [← hg (f g⁻¹ x), ← hm, mul_inv_cancel, h1]
  }
  suffices ⁅H, H⁆ ≤ K from fun g hg => this hg
  apply Subgroup.commutator_le.mpr
  intro g hg h hh x
  rw [commutatorElement_def, hm, hm, hm, hc g hg h hh, ← hm g g⁻¹, mul_inv_cancel,
    h1, ← hm h h⁻¹, mul_inv_cancel, h1]

/-- On a finite-index subgroup an additive coordinate cannot persist in a group with
no virtually indicable quotient.  Only a scalar harmonicity statement is needed. -/
theorem harmonic_vanish {S : Finset G} (hS : Marks S) (hn : ¬ Indicable G)
    (H : Subgroup G) [H.FiniteIndex] (f : G → ℝ)
    (ha : ∀ g ∈ H, ∀ h, f (g*h) = f g + f h)
    (hh : ∀ g, ∑ s ∈ S, (f (g*s) - f g) = 0) : ∀ g, f g = 0 := by
  have : Group.FG G := marks_fg hS
  let K := (⁅H, H⁆ : Subgroup G)
  have : K.FiniteIndex := derived_finite hn H
  have hf : f 1 = 0 := by
    simpa using (ha 1 H.one_mem 1).symm
  let z : H →* Multiplicative ℝ := {
    toFun := fun g => Multiplicative.ofAdd (f g)
    map_one' := congrArg Multiplicative.ofAdd hf
    map_mul' := fun a b => congrArg Multiplicative.ofAdd (ha a a.prop b)
  }
  have hz : ∀ g ∈ K, f g = 0 := by
    intro g hg
    rw [show K = (commutator H).map H.subtype from H.map_subtype_commutator.symm] at hg
    obtain ⟨a, ha', rfl⟩ := hg
    exact congrArg Multiplicative.toAdd
      (MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker z ha'))
  have hmax : ∃ g : G, ∀ x, f x ≤ f g := by
    have : Finite (G ⧸ K) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
    obtain ⟨q, hq⟩ := Finite.exists_max (fun t : G ⧸ K => f (Quotient.out t)⁻¹)
    refine ⟨(Quotient.out q)⁻¹, fun x => ?_⟩
    let t : G ⧸ K := ↑x⁻¹
    let y := Quotient.out t
    have hy : y⁻¹ * x⁻¹ ∈ K := QuotientGroup.eq.mp (Quotient.out_eq t)
    have hxy : f y⁻¹ = f x := by
      have e := ha _ (H.commutator_le_self hy) x
      rw [hz _ hy, zero_add, inv_mul_cancel_right] at e
      exact e
    rw [← hxy]
    exact hq t
  obtain ⟨g, hg⟩ := hmax
  have step : ∀ a, f a = f g → ∀ s ∈ S, f (a*s) = f g := by
    intro a h
    have hh' := hh a
    simp_rw [h] at hh'
    have h' := (Finset.sum_eq_zero_iff_of_nonpos
      (fun s (_ : s ∈ S) => sub_nonpos.mpr (hg (a*s)))).mp hh'
    exact fun s hs => sub_eq_zero.mp (h' s hs)
  have allEq (x : G) : f x = f g := by
    obtain ⟨w, hw, hx⟩ := hS.2.2 (g⁻¹ * x)
    rw [← mul_inv_cancel_left g x, ← hx]
    clear hx
    suffices ∀ a, f a = f g → f (a * w.prod) = f g from this g rfl
    induction w with
    | nil => simp
    | cons s w ih =>
      intro a ha'
      rw [List.prod_cons, ← mul_assoc]
      exact ih (fun t ht => hw t (List.mem_cons_of_mem _ ht)) (a*s)
        (step a ha' s (hw s (List.mem_cons_self ..)))
  exact fun x => (allEq x).trans ((allEq 1).symm.trans hf)

/-- Matrix coefficients of an orthogonal representation of dimension two.
The one-dimensional case is extended by a trivial summand. -/
structure Plane (G : Type) [Group G] where
  a : G → ℝ
  b : G → ℝ
  c : G → ℝ
  d : G → ℝ
  oneA : a 1 = 1
  oneB : b 1 = 0
  oneC : c 1 = 0
  oneD : d 1 = 1
  mulA : ∀ g h, a (g*h) = a g * a h + b g * c h
  mulB : ∀ g h, b (g*h) = a g * b h + b g * d h
  mulC : ∀ g h, c (g*h) = c g * a h + d g * c h
  mulD : ∀ g h, d (g*h) = c g * b h + d g * d h
  invA : ∀ g, a g⁻¹ = a g
  invB : ∀ g, b g⁻¹ = c g
  invC : ∀ g, c g⁻¹ = b g
  invD : ∀ g, d g⁻¹ = d g

namespace Plane
variable (P : Plane G)

def det (g : G) := P.a g * P.d g - P.b g * P.c g

def act (g : G) (x : ℝ × ℝ) : ℝ × ℝ :=
  (P.a g * x.1 + P.b g * x.2, P.c g * x.1 + P.d g * x.2)

theorem det_one : P.det 1 = 1 := by
  simp [det, P.oneA, P.oneB, P.oneC, P.oneD]

theorem det_mul (g h : G) : P.det (g*h) = P.det g * P.det h := by
  simp only [det, P.mulA, P.mulB, P.mulC, P.mulD]
  ring

theorem act_one (x : ℝ × ℝ) : P.act 1 x = x := by
  simp [act, P.oneA, P.oneB, P.oneC, P.oneD]

theorem act_mul (g h : G) (x : ℝ × ℝ) : P.act (g*h) x = P.act g (P.act h x) := by
  ext <;> simp only [act, P.mulA, P.mulB, P.mulC, P.mulD] <;> ring

theorem rotation (g : G) (hg : P.det g = 1) : P.d g = P.a g ∧ P.c g = -P.b g := by
  have aa := P.mulA g g⁻¹
  have ab := P.mulB g g⁻¹
  rw [mul_inv_cancel, P.oneA, P.invA, P.invC] at aa
  rw [mul_inv_cancel, P.oneB, P.invB, P.invD] at ab
  unfold det at hg
  constructor
  · linear_combination P.a g * hg + P.d g * aa - P.b g * ab
  · linear_combination - P.b g * hg + P.c g * aa - P.a g * ab

theorem finite_kernel [Group.FG G] (hn : ¬ Indicable G) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ g ∈ H, ∀ x, P.act g x = x := by
  let K := commutator G
  have : K.FiniteIndex := derived_finite hn (⊤ : Subgroup G)
  have hd : ∀ g ∈ K, P.det g = 1 := by
    have h := derived_trivial (fun g (x : ℝ) => P.det g * x)
      (by simp [P.det_one]) (by simp [P.det_mul, mul_assoc]) (⊤ : Subgroup G)
      (by intros; ring)
    intro g hg
    simpa using h g hg 1
  refine ⟨⁅K, K⁆, derived_finite hn K, derived_trivial P.act P.act_one P.act_mul K ?_⟩
  intro g hg h hh x
  obtain ⟨dg, cg⟩ := P.rotation g (hd g hg)
  obtain ⟨dh, ch⟩ := P.rotation h (hd h hh)
  ext <;> simp only [act, dg, cg, dh, ch] <;> ring

end Plane
end
end Occupation10.Cov
