import KLP.Arithmetic.Periods
import Mathlib.Algebra.Module.ZLattice.Basic

/-! The periods form a real basis and an integral subring of the split diagonal algebra. -/
noncomputable section
namespace KLP.Arithmetic
open Matrix Module

def D := Submodule.span ℤ (Set.range b)
theorem b_mem (i : I) : b i ∈ D := Submodule.subset_span (Set.mem_range_self i)

def shift (k : I) : V →ₐ[ℝ] V where
  toFun x i := x (i+k)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem shift_b (k j : I) : shift k (b j) = b (k+j) := by
  funext i
  exact congrArg e (add_assoc i k j)

theorem shift_mem (k : I) (x : V) (hx : x ∈ D) : shift k x ∈ D := by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  rw [map_sum]
  refine D.sum_mem ?_
  intro j _
  rw [map_zsmul, shift_b]
  exact D.smul_mem _ (b_mem _)

theorem sum_b : ∑ j : I, b j = -1 := by
  ext i
  rw [Finset.sum_apply]
  exact (Equiv.sum_comp (Equiv.addLeft i) e).trans sum_e

theorem D_one : (1 : V) ∈ D := by
  have h := D.sum_mem (t := Finset.univ) (f := b) (fun i _ => b_mem i)
  rw [sum_b] at h
  simpa using D.neg_mem h

def sumV : V →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.mul_sum _ _ _).symm

theorem sumV_b (j : I) : sumV (b j) = -1 := (Equiv.sum_comp (Equiv.addRight j) e).trans sum_e

theorem bm0 (i : I) : b i * b (i+0) =
    (-4 : ℤ) • b (i+0) + (-3 : ℤ) • b (i+1) + (-4 : ℤ) • b (i+2) + (-4 : ℤ) • b (i+3) + (-2 : ℤ) • b (i+4) + (-4 : ℤ) • b (i+5) + (-4 : ℤ) • b (i+6) := by
  funext u
  simpa [b, ← add_assoc, zsmul_eq_mul] using pair0 (u+i)

theorem bm1 (i : I) : b i * b (i+1) =
    b (i+0) + b (i+2) + b (i+5) + b (i+6) := by
  funext u
  simpa [b, ← add_assoc, zsmul_eq_mul] using pair1 (u+i)

theorem bm2 (i : I) : b i * b (i+2) =
    b (i+1) + b (i+3) + b (i+4) + b (i+5) := by
  funext u
  simpa [b, ← add_assoc, zsmul_eq_mul] using pair2 (u+i)

theorem bm3 (i : I) : b i * b (i+3) =
    b (i+2) + (2 : ℤ) • b (i+3) + b (i+5) := by
  funext u
  simpa [b, ← add_assoc, zsmul_eq_mul] using pair3 (u+i)

private def bil (i j : I) : Prop :=
  b i * b j ∈ D ∧ sumV (b i * b j) = if i = j then 25 else -4

private theorem sym_bil {i j : I} (h : bil i j) : bil j i := by
  unfold bil at *
  simpa only [mul_comm (b i) (b j), eq_comm (a := i) (b := j)] using h

private theorem bil_small (i : I) :
    bil i (i+0) ∧ bil i (i+1) ∧ bil i (i+2) ∧ bil i (i+3) := by
  unfold bil
  rw [bm0, bm1, bm2, bm3]
  have h1 : i ≠ i + 1 := by simp
  have h2 : i ≠ i + 2 := by simp
  have h3 : i ≠ i + 3 := by simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact D.add_mem (D.add_mem (D.add_mem (D.add_mem (D.add_mem (D.add_mem (D.smul_mem _ (b_mem _)) (D.smul_mem _ (b_mem _))) (D.smul_mem _ (b_mem _))) (D.smul_mem _ (b_mem _))) (D.smul_mem _ (b_mem _))) (D.smul_mem _ (b_mem _))) (D.smul_mem _ (b_mem _))
  · simp only [map_add, map_zsmul, sumV_b]
    norm_num [h1,h2,h3]
  · exact D.add_mem (D.add_mem (D.add_mem (b_mem _) (b_mem _)) (b_mem _)) (b_mem _)
  · simp only [map_add, sumV_b]
    norm_num [h1,h2,h3]
  · exact D.add_mem (D.add_mem (D.add_mem (b_mem _) (b_mem _)) (b_mem _)) (b_mem _)
  · simp only [map_add, sumV_b]
    norm_num [h1,h2,h3]
  · exact D.add_mem (D.add_mem (b_mem _) (D.smul_mem _ (b_mem _))) (b_mem _)
  · simp only [map_add, map_zsmul, sumV_b]
    norm_num [h1,h2,h3]

private theorem bil_all (i j : I) : bil i j := by
  obtain ⟨k, rfl⟩ := (Equiv.addLeft i).surjective j
  change bil i (i+k)
  fin_cases k
  · exact (bil_small i).1
  · exact (bil_small i).2.1
  · exact (bil_small i).2.2.1
  · exact (bil_small i).2.2.2
  · apply sym_bil
    change bil (i+4) i
    simpa only [add_assoc, show (4 : I)+3 = 0 by decide, add_zero] using
      (bil_small (i+4)).2.2.2
  · apply sym_bil
    change bil (i+5) i
    simpa only [add_assoc, show (5 : I)+2 = 0 by decide, add_zero] using
      (bil_small (i+5)).2.2.1
  · apply sym_bil
    change bil (i+6) i
    simpa only [add_assoc, show (6 : I)+1 = 0 by decide, add_zero] using
      (bil_small (i+6)).2.1

theorem D_mul {x y : V} (hx : x ∈ D) (hy : y ∈ D) : x * y ∈ D := by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  rw [Finset.sum_mul]
  refine D.sum_mem fun i _ => ?_
  rw [Finset.mul_sum]
  refine D.sum_mem fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  exact D.smul_mem _ (D.smul_mem _ (bil_all i j).1)

def R : Subring V where
  carrier := D
  zero_mem' := D.zero_mem
  one_mem' := D_one
  add_mem' := D.add_mem
  neg_mem' := D.neg_mem
  mul_mem' := D_mul

private def dual (i : I) : V →ₗ[ℝ] ℝ :=
  sumV.comp (LinearMap.mulLeft ℝ (b i - 4))

theorem dual_b (i j : I) : dual i (b j) = if i = j then 29 else 0 := by
  change sumV ((b i - 4) * b j) = _
  rw [sub_mul, map_sub, (bil_all i j).2]
  have h : (4 : V) * b j = (4 : ℝ) • b j := by
    funext k
    norm_num
  rw [h, map_smul, sumV_b, smul_eq_mul]
  split <;> norm_num

theorem b_linearIndependent : LinearIndependent ℝ b := by
  apply Fintype.linearIndependent_iff.mpr
  intro r hr i
  have h := congrArg (dual i) hr
  rw [map_sum, map_zero] at h
  simp only [map_smul, dual_b, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  exact (mul_eq_zero.mp h).resolve_right (by norm_num)

end KLP.Arithmetic
