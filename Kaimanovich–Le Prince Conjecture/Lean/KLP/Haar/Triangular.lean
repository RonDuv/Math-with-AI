import KLP.Haar.Weights

/-! Matrix coordinates for the positive triangular subgroup. -/

open Set Topology

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

abbrev RealMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Read the strictly upper part without the diagonal. -/
def entries (M : RealMatrix d) : NCoords d := fun r => M r.val.1 r.val.2

/-- Fill only the strictly upper part of a matrix. -/
def strict (v : NCoords d) : RealMatrix d :=
  Matrix.of fun i j => if h : i < j then v ⟨(i, j), h⟩ else 0

theorem strict_apply (v : NCoords d) (i j : Fin d) :
    strict v i j = if h : i < j then v ⟨(i, j), h⟩ else 0 := rfl

@[simp] theorem entries_strict (v : NCoords d) : entries (strict v) = v := by
  funext r
  simp [entries, strict_apply, r.property]

theorem strict_upper (v : NCoords d) : (strict v).IsUpperTriangular := by
  intro i j hij
  simp only [strict_apply, dite_eq_right (not_lt.mpr (show j < i from hij).le)]

theorem strict_add (u v : NCoords d) : strict (u + v) = strict u + strict v := by
  ext i j
  by_cases h : i < j <;> simp [strict_apply, h]

theorem strict_smul (r : ℝ) (v : NCoords d) : strict (r • v) = r • strict v := by
  ext i j
  by_cases h : i < j <;> simp [strict_apply, h]

theorem entries_add (M N : RealMatrix d) : entries (M + N) = entries M + entries N := rfl

theorem entries_smul (r : ℝ) (M : RealMatrix d) : entries (r • M) = r • entries M := rfl

theorem positive_ext {p q : positive d} (hd : ∀ i, p.val i i = q.val i i)
    (he : entries p.val.val = entries q.val.val) : p = q := by
  apply Subtype.ext
  apply (Matrix.SpecialLinearGroup.ext_iff _ _).mpr
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · exact congrFun he ⟨(i,j), h⟩
  · subst j
    exact hd i
  · rw [(mem_parabolic _).mp p.property.1 i j h, (mem_parabolic _).mp q.property.1 i j h]

/-- The unitriangular matrix in strictly upper coordinates. -/
def unipotent (v : NCoords d) : positive d := by
  let M : RealMatrix d := 1 + strict v
  have hup : M.IsUpperTriangular := Matrix.blockTriangular_one.add (strict_upper v)
  have hdiag (i : Fin d) : M i i = 1 := by simp [M, strict_apply]
  have hdet : M.det = 1 := by rw [Matrix.det_of_isUpperTriangular hup]; simp [hdiag]
  exact ⟨⟨M, hdet⟩, (mem_parabolic _).mpr (fun _ _ h => hup h),
    fun i => show 0 < M i i by rw [hdiag]; exact zero_lt_one⟩

theorem unipotent_val (v : NCoords d) : (unipotent v).val.val = 1 + strict v := rfl

@[simp] theorem unipotent_diag (v : NCoords d) (i : Fin d) :
    (unipotent v).val i i = 1 := by
  change (1 + strict v) i i = 1
  simp [strict_apply]

@[simp] theorem entries_unipotent (v : NCoords d) : entries (unipotent v).val.val = v := by
  rw [unipotent_val, entries_add, entries_strict]
  have ho : entries (1 : RealMatrix d) = 0 := by
    funext r
    exact Matrix.one_apply_ne r.property.ne
  rw [ho, zero_add]

theorem unipotent_entries {p : positive d} (hp : ∀ i, p.val i i = 1) :
    unipotent (entries p.val.val) = p :=
  positive_ext (fun i => (unipotent_diag _ i).trans (hp i).symm) (entries_unipotent _)

@[simp] theorem weight_unipotent (v : NCoords d) : weight (unipotent v) = 0 := by
  ext i
  simp [weight, prefixSum, logDiag]

theorem continuous_entries (d : ℕ) : Continuous (entries (d := d)) :=
  continuous_pi fun _ => continuous_id.matrix_elem _ _

theorem continuous_strict (d : ℕ) : Continuous (strict (d := d)) := by
  apply continuous_matrix
  intro i j
  by_cases h : i < j
  · simp only [strict_apply, dite_eq_left h]
    exact continuous_apply _
  · simp only [strict_apply, dite_eq_right h]
    exact continuous_const

theorem continuous_unipotent (d : ℕ) : Continuous (unipotent (d := d)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_const.add (continuous_strict d)

end KLP.Haar
