import KLP.Exterior.Compound
import KLP.Exterior.Spectral

/-! Exterior coordinates of prefix flags, QR, and the gap off the leading component. -/
open Matrix KLP.Haar Set
noncomputable section
namespace KLP.Exterior

abbrev Face (i : Index) := Faces 7 (i.val+1)
abbrev Vec (i : Index) := Face i → ℝ

def front (i : Index) : Face i := initial (by omega)

theorem front_val (i : Index) (u : Fin (i.val+1)) :
    (indices (front i) u).val = u.val := by
  rw [front, indices_initial]
  rfl

theorem sum_front (i : Index) (v : Fin 7 → ℝ) :
    ∑ u, v (indices (front i) u) = prefixSum v (i.val+1) := by
  rw [Finset.sum_fin_eq_sum_range, prefixSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := Finset.mem_range.mp hj
  rw [dite_eq_left h1, dite_eq_left (by omega : j < 7)]
  exact congrArg v (Fin.ext (front_val _ _))

def cost (i : Index) (t : Weight 7) (I : Face i) : ℝ :=
  ∑ u, height t (indices I u)

@[simp] theorem cost_front (i : Index) (t : Weight 7) : cost i t (front i) = t i := by
  rw [cost, sum_front, prefix_height _ _ (by omega), extendWeight_interior]

theorem cost_le (i : Index) (t : Weight 7) (ht : Antitone (height t)) (I : Face i) :
    cost i t I ≤ t i := by
  rw [← cost_front i t]
  refine Finset.sum_le_sum fun u _ => ht ?_
  exact Fin.le_def.mpr ((front_val i u).le.trans (indices_lb I u))

theorem cost_gap (i : Index) (t : Weight 7) {s : ℝ}
    (ht : Antitone (height t)) (hs : ∀ j l, j < l → s ≤ height t j - height t l)
    {I : Face i} (hI : I ≠ front i) : cost i t I ≤ t i - s := by
  obtain ⟨u,hu⟩ := noninitial (h := (by omega : i.val + 1 ≤ 7)) hI
  have hlt : indices (front i) u < indices I u :=
    Fin.lt_def.mpr ((front_val i u).trans_lt (u.isLt.trans_le hu))
  have h := (hs _ _ hlt).trans (Finset.single_le_sum
    (f := fun j => height t (indices (front i) j) - height t (indices I j))
    (fun j _ => sub_nonneg.mpr (ht (Fin.le_def.mpr
      ((front_val i j).le.trans (indices_lb I j))))) (Finset.mem_univ u))
  rw [Finset.sum_sub_distrib] at h
  change s ≤ cost i t (front i) - cost i t I at h
  rw [cost_front] at h
  exact le_sub_comm.mp h

def extMat (i : Index) (g : G 7) := compound (i.val+1) g.val

theorem extMat_mul (i : Index) (g h : G 7) :
    extMat i (g*h) = extMat i g * extMat i h :=
  compound_mul _ g.val h.val

theorem extMat_one (i : Index) : extMat i 1 = 1 := compound_one _ _

theorem extMat_orthogonal (i : Index) (k : K) :
    (extMat i k.val)ᵀ * extMat i k.val = 1 := compound_orthogonal _ k

theorem extMat_a (i : Index) (t : Weight 7) :
    extMat i (a t).val = Matrix.diagonal (fun I : Face i => Real.exp (cost i t I)) := by
  unfold extMat cost
  simp only [a_val, compound_diagonal, Real.exp_sum]

theorem extMat_prefix (i : Index) (p : positive 7) :
    (extMat i p.val).col (front i) =
      Real.exp (weight p i) • Pi.single (front i) 1 := by
  funext I
  change (p.val.val.submatrix (indices I) (indices (front i))).det =
    Real.exp (weight p i) * (Pi.single (front i) 1 : Vec i) I
  by_cases he : I = front i
  · subst I
    have hu : (p.val.val.submatrix (indices (front i)) (indices (front i))).IsUpperTriangular :=
      fun _ _ h => (mem_parabolic _).mp p.property.1 _ _ ((indices (front i)).strictMono h)
    rw [det_of_isUpperTriangular hu, Pi.single_eq_same, mul_one, weight, ← sum_front,
      Real.exp_sum]
    exact Finset.prod_congr rfl fun u _ => (Real.exp_log (p.property.2 _)).symm
  · rw [Pi.single_eq_of_ne he, mul_zero]
    obtain ⟨j,hj⟩ := noninitial (h := (by omega : i.val + 1 ≤ 7)) he
    apply Matrix.det_eq_zero_of_row_eq_zero j
    intro u
    exact (mem_parabolic _).mp p.property.1 _ _ <| Fin.lt_def.mpr <|
      (front_val i u).trans_lt (u.isLt.trans_le hj)

def frame (i : Index) (k : K) : Vec i := (extMat i k.val).col (front i)

theorem extMat_frame (g : G 7) (k : K) (i : Index) :
    extMat i g *ᵥ frame i k = Real.exp (sigma g k i) • frame i (act g k) := by
  unfold frame
  rw [← Matrix.col_mul_eq_mulVec_col, ← extMat_mul, ← act_factor g k, extMat_mul,
    Matrix.col_mul_eq_mulVec_col, extMat_prefix, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  rfl

theorem continuous_extMat (i : Index) : Continuous (extMat i) :=
  (continuous_compound _).comp continuous_subtype_val

theorem continuous_frame (i : Index) : Continuous (frame i) := by
  apply continuous_pi
  intro I
  have h : Continuous (fun k : K => extMat i k.val) :=
    (continuous_extMat i).comp continuous_subtype_val
  exact h.matrix_elem I (front i)

end KLP.Exterior
