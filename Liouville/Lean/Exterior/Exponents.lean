module

public import Exterior.Residue
public import Exterior.Moments

/-! # Diagonal exponents and displacement bounds for polynomial matrices -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
noncomputable section

variable {k : Type*} [Field k] {ι : Type*}

/-- Entrywise inclusion of polynomial matrices into rational matrices. -/
def rat (M : Matrix ι ι k[X]) : Matrix ι ι (RatFunc k) :=
  M.map (algebraMap k[X] (RatFunc k))

@[simp] theorem rat_apply (M : Matrix ι ι k[X]) (i j : ι) :
    rat M i j = algebraMap k[X] (RatFunc k) (M i j) := rfl

theorem height_rat {M : Matrix ι ι k[X]} {m : ℕ} :
    Height (rat M) m ↔ ∀ i j, (M i j).natDegree ≤ m := by
  simp [Height, RatFunc.intDegree_polynomial]

theorem rat_compound [LinearOrder ι] (M : Matrix ι ι k[X]) :
    rat (compound M) = compound (rat M) :=
  compound_map _ _

@[simp] theorem rat_one [DecidableEq ι] : rat (1 : Matrix ι ι k[X]) = 1 := by
  ext i j
  simp [Matrix.one_apply, apply_ite (algebraMap k[X] (RatFunc k))]

theorem rat_mul [Fintype ι] (M N : Matrix ι ι k[X]) :
    rat (M*N) = rat M * rat N := Matrix.map_mul

theorem degree_prod (s : Finset ι) (d : ι → RatFunc k) (hd : ∀ i, d i ≠ 0) :
    (∏ i ∈ s, d i).intDegree = ∑ i ∈ s, (d i).intDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      RatFunc.intDegree_mul (hd i) (Finset.prod_ne_zero_iff.mpr (fun j _ => hd j)), ih]

section

variable [Fintype ι] [DecidableEq ι]
variable {M N : Matrix ι ι (RatFunc k)} {P Q : Matrix ι ι (RatFunc k)}
variable {d : ι → RatFunc k}

theorem rat_det (G : Matrix ι ι k[X]) :
    (rat G).det = algebraMap k[X] (RatFunc k) G.det :=
  ((algebraMap k[X] (RatFunc k)).map_det G).symm

theorem det_data {G H : Matrix ι ι k[X]} (h : G*H = 1) :
    (rat G).det ≠ 0 ∧ (rat G).det.intDegree = 0 := by
  have he : (rat G).det * (rat H).det = 1 := by
    rw [← Matrix.det_mul, ← rat_mul, h, rat_one, Matrix.det_one]
  have hG := left_ne_zero_of_mul_eq_one he
  have hH := right_ne_zero_of_mul_eq_one he
  have hd := RatFunc.intDegree_mul hG hH
  rw [he, RatFunc.intDegree_one, rat_det, rat_det,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at hd
  refine ⟨hG, ?_⟩
  rw [rat_det, RatFunc.intDegree_polynomial]
  omega

theorem factor_data (hM : M.det ≠ 0) :
    ∃ (P Q : Matrix ι ι (RatFunc k)) (d : ι → RatFunc k),
      Good P ∧ Good Q ∧ (∀ i, d i ≠ 0) ∧ M = P * diagonal d * Q := by
  obtain ⟨A,B,d,hA,hB,he⟩ := diagonal_reduction M
  obtain ⟨P,hP,-,hp⟩ := hA.inv
  obtain ⟨Q,hQ,hq,-⟩ := hB.inv
  have hd : ∏ i, d i ≠ 0 := by
    rw [← Matrix.det_diagonal, ← he, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hA.det.1 hM) hB.det.1
  refine ⟨P,Q,d,hP,hQ,fun i => Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _), ?_⟩
  rw [← he, ← mul_assoc P, mul_assoc _ B, hq, mul_one, ← mul_assoc, hp, one_mul]

theorem degree_sum (hp : Good P) (hq : Good Q) (hd : ∀ i, d i ≠ 0) :
    (P * diagonal d * Q).det.intDegree = ∑ i, (d i).intDegree := by
  have hprod : ∏ i, d i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    RatFunc.intDegree_mul (mul_ne_zero hp.det.1 hprod) hq.det.1,
    RatFunc.intDegree_mul hp.det.1 hprod, hp.det.2, hq.det.2, degree_prod _ _ hd,
    zero_add, add_zero]

theorem height_factor {m : ℕ} (hp : Good P) (hq : Good Q) :
    Height (P * diagonal d * Q) m ↔ ∀ i, (d i).intDegree ≤ m := by
  constructor
  · intro h
    obtain ⟨A,hA,-,ha⟩ := hp.inv
    obtain ⟨B,hB,hb,-⟩ := hq.inv
    have he := (h.mul_left hA.1).mul_right hB.1
    rw [← mul_assoc A, mul_assoc _ Q, hb, mul_one, ← mul_assoc, ha, one_mul] at he
    intro i
    simpa using he i i
  · intro h
    have h' : Height (diagonal d) m := by
      intro i j
      by_cases hij : i = j
      · subst j
        simpa using h i
      · simp [hij]
    exact (h'.mul_left hp.1).mul_right hq.1

theorem degree_neg_le {m : ℕ} (hp : Good P) (hq : Good Q)
    (he : P * diagonal d * Q * N = 1) (hn : Height N m) (i : ι) :
    -(m : ℤ) ≤ (d i).intDegree := by
  obtain ⟨A,_,_,ha'⟩ := hp.inv
  have hdiag : diagonal d * (Q*N*P) = 1 := by
    calc
      _ = A * (P * diagonal d * Q * N) * P := by
        simp only [← mul_assoc, ha', one_mul]
      _ = 1 := by rw [he, mul_one, ha']
  have hi : d i * (Q*N*P) i i = 1 := by
    rw [← Matrix.diagonal_mul, hdiag, Matrix.one_apply_eq]
  have hh := RatFunc.intDegree_mul (left_ne_zero_of_mul_eq_one hi) (right_ne_zero_of_mul_eq_one hi)
  rw [hi, RatFunc.intDegree_one] at hh
  have hc := ((hn.mul_left hq.1).mul_right hp.1) i i
  omega

theorem finite_residues {M : Matrix ι ι (RatFunc k)} (h : M.det ≠ 0) :
    Module.Finite k (residues M) := by
  obtain ⟨P,Q,d,hP,hQ,hd,rfl⟩ := factor_data h
  exact finite_residues_factor hP hQ hd

end

section

variable [Fintype ι] [LinearOrder ι]
variable {P Q : Matrix ι ι (RatFunc k)} {d : ι → RatFunc k}
variable {G H : Matrix ι ι k[X]}

/-- Displacement of the total exterior power in terms of diagonal exponents. -/
theorem disp_compound_factor (hp : Good P) (hq : Good Q) (hd : ∀ i, d i ≠ 0) :
    disp (compound (P * diagonal d * Q)) =
      positiveSums (fun i => (d i).intDegree) := by
  have hprod (s : Finset ι) : ∏ i ∈ s, d i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  rw [compound_mul, compound_mul, compound_diagonal,
    disp_factor hp.compound hq.compound hprod, positiveSums]
  simp_rw [degree_prod _ _ hd]

theorem degree_sum_pos {l : ℕ} (hp : Good P) (hq : Good Q) (hd : ∀ i, d i ≠ 0)
    (hl : Height (compound (P * diagonal d * Q)) l) :
    ∑ i, (d i).intDegree.toNat ≤ l := by
  rw [compound_mul, compound_mul, compound_diagonal] at hl
  let s := Finset.univ.filter fun i => 0 ≤ (d i).intDegree
  have he := (height_factor hp.compound hq.compound).mp hl s
  rw [degree_prod _ _ hd] at he
  have hh : ((∑ i, (d i).intDegree.toNat : ℕ) : ℤ) = ∑ i ∈ s, (d i).intDegree := by
    dsimp [s]
    rw [Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega
  omega

/-- A single large-degree entry witnesses large exterior displacement. -/
theorem disp_compound_lower (h : G*H = 1) (i j : ι) :
    Fintype.card (Finset ι) * (G i j).natDegree ≤ 4 * disp (rat (compound G)) := by
  obtain ⟨P,Q,d,hP,hQ,hd,he⟩ := factor_data (det_data h).1
  have hs := (det_data h).2
  rw [he, degree_sum hP hQ hd] at hs
  rw [rat_compound, he, disp_compound_factor hP hQ hd]
  by_contra! hc
  have hn : 1 ≤ (G i j).natDegree := by
    by_contra! hz
    have he0 : (G i j).natDegree = 0 := by omega
    rw [he0, mul_zero] at hc
    omega
  have hd' : ∀ u, (d u).intDegree ≤ (((G i j).natDegree - 1 : ℕ) : ℤ) := by
    intro u
    by_contra! hu
    have hh : ((G i j).natDegree : ℤ) ≤ (d u).intDegree := by omega
    have hu' := positiveSums_lower (a := fun x => (d x).intDegree) hs u
    have hx := (mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg
      (Fintype.card (Finset ι)))).trans hu'
    exact (not_lt_of_ge (by exact_mod_cast hx)) hc
  have hm := (height_factor hP hQ).mpr hd'
  rw [← he, height_rat] at hm
  have := hm i j
  omega

/-- Simultaneous bounds on the degrees of a product, its inverse and all of its minors
give a square-root upper bound on exterior displacement. -/
theorem disp_compound_upper {m l : ℕ} (h : G*H = 1)
    (hg : ∀ i j, (G i j).natDegree ≤ m) (hh : ∀ i j, (H i j).natDegree ≤ m)
    (hc : ∀ s t, (compound G s t).natDegree ≤ l) :
    (4 * disp (rat (compound G))) ^ 2 ≤ Fintype.card (Finset ι) ^ 2 * (2 * l * m) := by
  obtain ⟨P,Q,d,hP,hQ,hd,he⟩ := factor_data (det_data h).1
  have hs := (det_data h).2
  rw [he, degree_sum hP hQ hd] at hs
  have hgi := height_rat.mpr hg
  have hci := height_rat.mpr hc
  have hprod : rat G * rat H = 1 := by rw [← rat_mul, h, rat_one]
  rw [he] at hgi hprod
  rw [rat_compound, he] at hci
  have habs (i : ι) : |(d i).intDegree| ≤ (m : ℤ) := abs_le.mpr
    ⟨degree_neg_le hP hQ hprod (height_rat.mpr hh) i, (height_factor hP hQ).mp hgi i⟩
  have hu := positiveSums_bound (a := fun x => (d x).intDegree)
    hs habs (degree_sum_pos hP hQ hd hci)
  rw [rat_compound, he, disp_compound_factor hP hQ hd]
  exact_mod_cast hu

end

end

end LiouvilleProblem.Exterior
