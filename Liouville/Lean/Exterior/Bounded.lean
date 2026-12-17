module

public import Exterior.RatBase
public import Exterior.Compound

/-! # Matrices preserving every degree level -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial
noncomputable section

variable {k : Type*} [Field k] {ι : Type*}

/-- Degree bound with nonnegative height. -/
def Height (M : Matrix ι ι (RatFunc k)) (n : ℕ) := ∀ i j, (M i j).intDegree ≤ n

/-- Matrices over the ring of nonpositive degrees. -/
def Bdd (M : Matrix ι ι (RatFunc k)) := ∀ i j, M i j ∈ boundedRing k

theorem bdd_iff {M : Matrix ι ι (RatFunc k)} : Bdd M ↔ Height M 0 := by
  simp only [Bdd, mem_boundedRing, Height, Nat.cast_zero]

variable {M N : Matrix ι ι (RatFunc k)}

theorem Height.of_poly {P : Matrix ι ι k[X]} {m : ℕ} (h : ∀ i j, (P i j).natDegree ≤ m) :
    Height (P.map (algebraMap k[X] (RatFunc k))) m := by
  intro i j
  simp only [Matrix.map_apply, RatFunc.intDegree_polynomial]
  exact_mod_cast h i j

theorem Bdd.neg (h : Bdd M) : Bdd (-M) :=
  fun i j => (boundedRing k).neg_mem (h i j)

theorem Bdd.add (h : Bdd M) (g : Bdd N) : Bdd (M+N) :=
  fun i j => (boundedRing k).add_mem (h i j) (g i j)

theorem Bdd.compound [LinearOrder ι] (h : Bdd M) :
    Bdd (compound M) := by
  let P : Matrix ι ι (boundedRing k) := Matrix.of fun i j => ⟨M i j, h i j⟩
  have he : P.map (boundedRing k).subtype = M := rfl
  rw [← he, ← compound_map]
  exact fun i j => (LiouvilleProblem.Exterior.compound P i j).property

variable [Fintype ι]

theorem Height.mul {m n : ℕ} (h : Height M m) (g : Height N n) :
    Height (M*N) (m+n) := by
  intro i j
  rw [Matrix.mul_apply, Nat.cast_add]
  have hp : ∀ a, (M i a * N a j).intDegree ≤ (m : ℤ) + n :=
    fun a => intDegree_mul_bound (by omega) (h i a) (g a j)
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp; omega
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact intDegree_add_bound (by omega) (hp a) ih

theorem Bdd.mul (h : Bdd M) (g : Bdd N) : Bdd (M*N) :=
  bdd_iff.mpr ((bdd_iff.mp h).mul (bdd_iff.mp g))

theorem Height.mul_left {n : ℕ} (h : Height M n) (g : Bdd N) : Height (N*M) n := by
  simpa using (bdd_iff.mp g).mul h

theorem Height.mul_right {n : ℕ} (h : Height M n) (g : Bdd N) : Height (M*N) n :=
  h.mul (bdd_iff.mp g)

theorem Height.mulVec {n : ℕ} (h : Height M n) {z : ℤ} {v : ι → RatFunc k}
    (hv : v ∈ level k ι z) : M *ᵥ v ∈ level k ι (z + n) := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply below_sum
  intro j _
  exact (hv j).mul_left (h i j)

theorem Bdd.mulVec (h : Bdd M) {z : ℤ} {v : ι → RatFunc k}
    (hv : v ∈ level k ι z) : M *ᵥ v ∈ level k ι z := by
  simpa using (bdd_iff.mp h).mulVec hv

variable [DecidableEq ι]

omit [Fintype ι] in
theorem bdd_one : Bdd (1 : Matrix ι ι (RatFunc k)) := by
  intro i j
  simp only [Matrix.one_apply]
  split
  · exact (boundedRing k).one_mem
  · exact (boundedRing k).zero_mem

theorem Bdd.det (h : Bdd M) : M.det ∈ boundedRing k := by
  let P : Matrix ι ι (boundedRing k) := Matrix.of fun i j => ⟨M i j, h i j⟩
  have he : (boundedRing k).subtype.mapMatrix P = M := rfl
  rw [← he, ← RingHom.map_det]
  exact P.det.property

/-- A matrix over the bounded ring with an inverse over the same ring. -/
def Good (M : Matrix ι ι (RatFunc k)) :=
  Bdd M ∧ ∃ N, Bdd N ∧ M * N = 1 ∧ N * M = 1

theorem good_one : Good (1 : Matrix ι ι (RatFunc k)) :=
  ⟨bdd_one, 1, bdd_one, mul_one _, one_mul _⟩

theorem Good.mul (h : Good M) (g : Good N) : Good (M*N) := by
  obtain ⟨h, X, hx, hmx, hxm⟩ := h
  obtain ⟨g, Y, hy, hny, hyn⟩ := g
  refine ⟨h.mul g, Y*X, hy.mul hx, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc N, hny, one_mul, hmx]
  · rw [mul_assoc, ← mul_assoc X, hxm, one_mul, hyn]

theorem Good.inv (h : Good M) : ∃ N, Good N ∧ M*N = 1 ∧ N*M = 1 := by
  obtain ⟨h, X, hx, hmx, hxm⟩ := h
  exact ⟨X, ⟨hx, M, h, hxm, hmx⟩, hmx, hxm⟩

theorem Good.det (h : Good M) : M.det ≠ 0 ∧ M.det.intDegree = 0 := by
  obtain ⟨h, X, hx, hmx, -⟩ := h
  have he : M.det * X.det = 1 := by rw [← Matrix.det_mul, hmx, Matrix.det_one]
  have hm : M.det ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hx' : X.det ≠ 0 := right_ne_zero_of_mul_eq_one he
  have hh := RatFunc.intDegree_mul hm hx'
  rw [he, RatFunc.intDegree_one] at hh
  have hm0 := mem_boundedRing.mp h.det
  have hx0 := mem_boundedRing.mp hx.det
  exact ⟨hm, by omega⟩

end

section

variable {k ι : Type*} [Field k] [Fintype ι] [LinearOrder ι]

theorem Good.compound {M : Matrix ι ι (RatFunc k)} (h : Good M) :
    Good (compound M) := by
  obtain ⟨h, X, hx, hmx, hxm⟩ := h
  exact ⟨h.compound, LiouvilleProblem.Exterior.compound X, hx.compound,
    by rw [← compound_mul, hmx, compound_one], by rw [← compound_mul, hxm, compound_one]⟩

end

end LiouvilleProblem.Exterior
