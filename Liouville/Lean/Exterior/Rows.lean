module

public import Exterior.Exponents

/-! # Degree bounds for products of matrices with a single variable row -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Set.powersetCard
noncomputable section

variable {k : Type*} [Field k] {ι : Type*} [LinearOrder ι]

/-- All rows are constant except possibly one row of degree at most one. -/
def RowStep (a : ι) (g : Matrix ι ι k[X]) : Prop :=
  ∀ i j, (g i j).natDegree ≤ if i = a then 1 else 0

theorem rowStep_constant (a : ι) (g : Matrix ι ι k) :
    RowStep a (g.map Polynomial.C) := by
  intro i j
  simp

theorem minor_degree {g : Matrix ι ι k[X]} {b : ι → ℕ}
    (hg : ∀ i j, (g i j).natDegree ≤ b i) (s t : Finset ι) :
    (compound g s t).natDegree ≤ ∑ i ∈ s, b i := by
  by_cases h : t.card = s.card
  · let s' : Set.powersetCard ι s.card := ⟨s,rfl⟩
    let t' : Set.powersetCard ι s.card := ⟨t,h⟩
    let u := ofFinEmbEquiv.symm s'
    let v := ofFinEmbEquiv.symm t'
    have hs : Finset.univ.map u.toEmbedding = s :=
      Finset.map_orderEmbOfFin_univ s rfl
    rw [compound_apply g s' t']
    change (Matrix.of (fun i j => g (u j) (v i))).det.natDegree ≤ _
    rw [Matrix.det_apply']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro σ _
    apply (Polynomial.natDegree_mul_le).trans
    rw [Polynomial.natDegree_intCast, zero_add]
    apply (Polynomial.natDegree_prod_le _ _).trans
    conv_rhs => rw [← hs, Finset.sum_map]
    apply Finset.sum_le_sum
    exact fun i _ => hg (u i) (v (σ i))
  · simp [compound_eq_zero_of_card_ne g h]

theorem RowStep.minors {a : ι} {g : Matrix ι ι k[X]} (h : RowStep a g) (s t : Finset ι) :
    (compound g s t).natDegree ≤ 1 := by
  apply (minor_degree (b := fun i => if i = a then 1 else 0) h s t).trans
  simp only [Finset.sum_ite_eq']
  split <;> simp

theorem RowStep.entry {a : ι} {g : Matrix ι ι k[X]} (h : RowStep a g) (i j : ι) :
    (g i j).natDegree ≤ 1 := by
  apply (h i j).trans
  split <;> simp

variable [Fintype ι]

theorem row_prod_minors {a : ι} {l : List (Matrix ι ι k[X])}
    (hl : ∀ g ∈ l, RowStep a g) :
    ∀ s t, (compound l.prod s t).natDegree ≤ l.length := by
  induction l with
  | nil =>
    intro s t
    simp only [List.prod_nil, compound_one, Matrix.one_apply]
    split <;> simp
  | cons g l ih =>
    have hg := height_rat.mpr ((hl g List.mem_cons_self).minors)
    have ht := height_rat.mpr (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
    rw [List.length_cons, Nat.add_comm, List.prod_cons, compound_mul, ← height_rat, rat_mul]
    exact hg.mul ht

theorem row_prod_entries {a : ι} {l : List (Matrix ι ι k[X])}
    (hl : ∀ g ∈ l, RowStep a g) :
    ∀ i j, (l.prod i j).natDegree ≤ l.length := by
  induction l with
  | nil =>
    intro s t
    simp only [List.prod_nil, Matrix.one_apply]
    split <;> simp
  | cons g l ih =>
    have hg := height_rat.mpr ((hl g List.mem_cons_self).entry)
    have ht := height_rat.mpr (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
    rw [List.length_cons, Nat.add_comm, List.prod_cons, ← height_rat, rat_mul]
    exact hg.mul ht

theorem involutive_list_prod {A : Type*} [Monoid A] {l : List A}
    (hl : ∀ g ∈ l, g*g = 1) : l.prod * l.reverse.prod = 1 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.prod_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      mul_assoc, ← mul_assoc l.prod, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
      one_mul, hl g List.mem_cons_self]

theorem row_prod_disp_upper {a : ι} {l : List (Matrix ι ι k[X])}
    (hl : ∀ g ∈ l, RowStep a g) (hi : ∀ g ∈ l, g*g = 1) {m : ℕ}
    (hf : ∀ i j, (l.prod i j).natDegree ≤ m)
    (hb : ∀ i j, (l.reverse.prod i j).natDegree ≤ m) :
    (4 * disp (rat (compound l.prod))) ^ 2 ≤
      Fintype.card (Finset ι) ^ 2 * (2 * l.length * m) :=
  disp_compound_upper (involutive_list_prod hi) hf hb (row_prod_minors hl)

theorem row_prod_disp_lower {l : List (Matrix ι ι k[X])}
    (hi : ∀ g ∈ l, g*g = 1) (i j : ι) :
    Fintype.card (Finset ι) * (l.prod i j).natDegree ≤ 4 * disp (rat (compound l.prod)) :=
  disp_compound_lower (involutive_list_prod hi) i j

end

end LiouvilleProblem.Exterior
