import Tensor.Geometry

/-! # Simultaneous even cycle lengths for a pair of rational laws -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Tensor

/-- The two cycle types have relative conductances 1/8 and 8 in the second walk. -/
def Lengths (A : Alphabet) (w : ℝ) (N : ℕ) : Prop :=
  ∃ len : A.A × Bool → ℕ,
    (∀ a, 10*N ≤ len a) ∧ (∀ a, Even (len a)) ∧
    (∀ a, 1/(len (a,false) : ℝ) + 1/(len (a,true) : ℝ) = w * A.P a / 2) ∧
    (∀ a, (1/8)/(len (a,false) : ℝ) + 8/(len (a,true) : ℝ) = w * A.Q a / 2)

private theorem rational_product {x : ℝ} (hx : 0 < x) (hr : ∃ q : ℚ, (q : ℝ) = x) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x * b = (a : ℝ) := by
  obtain ⟨q,rfl⟩ := hr
  have hq := Rat.num_pos.mpr (Rat.cast_pos.mp hx)
  refine ⟨q.num.natAbs,q.den,Int.natAbs_pos.mpr hq.ne',q.den_pos,?_⟩
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Rat.cast_def,div_mul_cancel₀ _ hd,← Int.cast_natCast (R := ℝ),Int.natAbs_of_nonneg hq.le]

/-- Clear all numerators by one positive factor, then take an arbitrary
positive multiple. This leaves room to impose the geometric spacing conditions. -/
private theorem common_multiple {U : Type} [Fintype U] (r : U → ℝ)
    (hp : ∀ u, 0 < r u) (hr : ∀ u, ∃ q : ℚ, (q : ℝ) = r u) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n →
      ∃ len : U → ℕ, (∀ u, 10*N ≤ len u) ∧ (∀ u, Even (len u)) ∧
        ∀ u, 1 / (len u : ℝ) = r u / ((d*n : ℕ) : ℝ) := by
  choose a b ha hb he using fun u => rational_product (hp u) (hr u)
  let D := ∏ u, a u
  have hD : 0 < D := Finset.prod_pos fun u _ => ha u
  have hd (u : U) : a u ∣ D := Finset.dvd_prod_of_mem a (Finset.mem_univ u)
  have hq (u : U) : 0 < D / a u := Nat.div_pos (Nat.le_of_dvd hD (hd u)) (ha u)
  let C := 10*(N+1)
  have hc : 0 < C := by unfold C; omega
  have hce : Even C := (show Even (10:ℕ) from ⟨5,rfl⟩).mul_right _
  refine ⟨C*D, Nat.mul_pos hc hD, ?_⟩
  intro n hn
  let L := fun u => C * (n * (D/a u) * b u)
  have h (u : U) : 0 < n * (D/a u) * b u := Nat.mul_pos (Nat.mul_pos hn (hq u)) (hb u)
  refine ⟨L,fun u => le_trans (show 10*N ≤ C by unfold C; omega)
    (Nat.le_mul_of_pos_right _ (h u)), fun u => hce.mul_right _, ?_⟩
  intro u
  have hpL : 0 < (L u : ℝ) := by exact_mod_cast Nat.mul_pos hc (h u)
  have hpn : 0 < ((C*D*n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hc hD) hn
  rw [div_eq_div_iff hpL.ne' hpn.ne', one_mul]
  have ha' : (a u : ℝ) * ((D/a u : ℕ) : ℝ) = D := by
    exact_mod_cast Nat.mul_div_cancel' (hd u)
  unfold L
  push_cast
  calc
    _ = C * n * ((a u : ℝ) * ((D/a u : ℕ) : ℝ)) := by rw [ha']; ring
    _ = _ := by rw [← he]; ring

private def conductance (A : Alphabet) (w : ℝ) (z : A.A × Bool) : ℝ :=
  if z.2 then w * (8*A.Q z.1 - A.P z.1) / 126 else
    4*w*(8*A.P z.1 - A.Q z.1) / 63

private theorem conductance_pos (A : Alphabet) {w : ℝ} (hw : 0 < w) (z : A.A × Bool) :
    0 < conductance A w z := by
  have hp : 0 < 8 * A.P z.1 - A.Q z.1 := by linarith [A.posP z.1,A.leQ z.1]
  have hq : 0 < 8 * A.Q z.1 - A.P z.1 := by linarith [A.posQ z.1,A.leP z.1]
  unfold conductance
  split <;> positivity

private theorem conductance_rat (A : Alphabet) {w : ℝ} (hr : ∃ q : ℚ, (q : ℝ)=w)
    (z : A.A × Bool) : ∃ q : ℚ, (q : ℝ)=conductance A w z := by
  obtain ⟨u,rfl⟩ := hr
  obtain ⟨p,hp⟩ := A.ratP z.1
  obtain ⟨q,hq⟩ := A.ratQ z.1
  unfold conductance
  split
  · refine ⟨u*(8*q-p)/126,?_⟩
    push_cast
    rw [hp,hq]
  · refine ⟨4*u*(8*p-q)/63,?_⟩
    push_cast
    rw [hp,hq]

theorem lengths (A : Alphabet) (w : ℝ) (hw : 0 < w)
    (hr : ∃ q : ℚ, (q : ℝ) = w) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → Lengths A (w / (d*n : ℕ)) N := by
  obtain ⟨d,hd,h⟩ := common_multiple (conductance A w) (conductance_pos A hw)
    (conductance_rat A hr) N
  refine ⟨d,hd,?_⟩
  intro n hn
  obtain ⟨len,hl,he,hr⟩ := h n hn
  refine ⟨len,hl,he,?_ ,?_⟩
  · intro a
    rw [hr,hr]
    simp only [conductance,Bool.false_eq_true,ite_false,ite_true,div_eq_mul_inv]
    ring
  · intro a
    rw [show (1/8)/(len (a,false) : ℝ) = (1/8) * (1/(len (a,false) : ℝ)) by ring,
      show 8/(len (a,true) : ℝ) = 8 * (1/(len (a,true) : ℝ)) by ring,hr,hr]
    simp only [conductance,Bool.false_eq_true,ite_false,ite_true,div_eq_mul_inv]
    ring

end LiouvilleProblem.Tensor
