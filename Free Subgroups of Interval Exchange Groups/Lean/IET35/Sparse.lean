import IET35.SparseKernel

/-! On a faithful action with polynomial simultaneous tests and polynomial
point images, finitely additive mass can be chosen invariant with a uniform
lower bound on all nonidentity moved sets. -/

set_option autoImplicit false
noncomputable section
namespace IET35
namespace Sparse.State

variable {ρ : Action} (m : State ρ)

private theorem flag_pull (p : Equiv.Perm Point) (E : Set Point) :
    flag (p ⁻¹' E) = pull p (flag E) := by
  apply vec_ext
  intro x
  change bit (p ⁻¹' E) x = bit E (p x)
  by_cases h : p x ∈ E
  · have h' : x ∈ p ⁻¹' E := h
    simp [bit, h, h']
  · have h' : x ∉ p ⁻¹' E := h
    simp [bit, h, h']

private theorem eval_bound (p : Equiv.Perm Point) (E : Set Point) :
    0 ≤ m.eval (pull p (flag E)) ∧ m.eval (pull p (flag E)) ≤ 1 := by
  constructor
  · exact (m.norm 0).symm.le.trans (m.mono _ _ (fun _ => bit_nonneg ..))
  · exact (m.mono _ (const 1) (fun _ => bit_le_one ..)).trans (m.norm 1).le

/-- A strict imbalance between the two letter pushforwards would give
a positive reward with the pair of weights 1+t and 1-t on E. -/
private theorem equal_push (ha : PolyAction ρ) (E : Set Point) :
    m.eval (pull (gen ρ false) (flag E)) = m.eval (pull (gen ρ true) (flag E)) := by
  let A := pull (gen ρ false) (flag E)
  let B := pull (gen ρ true) (flag E)
  let t := (m.eval A - m.eval B)/8
  have ht : |t| ≤ 1/2 := by
    have hA : 0 ≤ m.eval A ∧ m.eval A ≤ 1 := m.eval_bound _ _
    have hB : 0 ≤ m.eval B ∧ m.eval B ≤ 1 := m.eval_bound _ _
    unfold t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let f := (t/2) • (A - B) - const (2*t^2)
  let p := fun x => t * bit E x
  have hp (x : Point) : |p x| ≤ |t| := by
    unfold p bit
    split <;> simp
  have hf (x : Point) : f.val x =
      (p (gen ρ false x) - p (gen ρ true x))/2 - 2*t^2 := by
    change (t/2) * (bit E (gen ρ false x) - bit E (gen ρ true x)) - 2*t^2 = _
    unfold p
    ring
  have hi := reward_nonpos m ha f p t hp ht hf
  unfold f at hi
  rw [map_sub, map_smul, map_sub, m.norm, smul_eq_mul] at hi
  unfold t at hi
  change m.eval A = m.eval B
  nlinarith

/-- Restrict the positive functional to the indicators of arbitrary subsets. -/
def mean : Mean where
  mass E := m.eval (flag E)
  nonneg E := (m.norm 0).symm.le.trans (m.mono _ _ (fun _ => bit_nonneg ..))
  univ := by
    have he : flag Set.univ = const 1 := by
      apply vec_ext
      intro x
      change bit Set.univ x = 1
      simp [bit]
    rw [he, m.norm]
  add := by
    intro E F h
    have he : flag (E ∪ F) = flag E + flag F := by
      apply vec_ext
      intro x
      change bit (E ∪ F) x = bit E x + bit F x
      by_cases hx : x ∈ E
      · have hn := Set.disjoint_left.mp h hx
        simp [bit, hx, hn]
      · by_cases hy : x ∈ F
        · have hu : x ∈ E ∪ F := Or.inr hy
          simp [bit, hx, hy, hu]
        · have hu : x ∉ E ∪ F := fun h => Or.elim h hx hy
          simp [bit, hx, hy, hu]
    rw [he, map_add]

theorem mean_gap : Gap m.mean ρ := m.gap

private theorem gen_inv (ha : PolyAction ρ) (i : Bool) (E : Set Point) :
    m.mean (gen ρ i ⁻¹' E) = m.mean E := by
  change m.eval (flag (gen ρ i ⁻¹' E)) = m.eval (flag E)
  rw [flag_pull]
  have h := m.stat (flag E)
  rw [P, map_smul, map_add, smul_eq_mul] at h
  have he := m.equal_push ha E
  cases i <;> linarith

theorem mean_invariant (ha : PolyAction ρ) : Invariant m.mean ρ := by
  intro w
  induction w using FreeGroup.induction_on with
  | one =>
    intro E
    rw [map_one]
    exact rfl
  | of i => exact m.gen_inv ha i
  | inv_of i ih =>
    intro E
    have he : ρ (FreeGroup.of i) ⁻¹' (ρ (FreeGroup.of i)⁻¹ ⁻¹' E) = E := by
      ext x
      simp only [Set.mem_preimage]
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    have h := ih (ρ (FreeGroup.of i)⁻¹ ⁻¹' E)
    rw [he] at h
    exact h.symm
  | mul u v hu hv =>
    intro E
    rw [map_mul]
    change m.mean (ρ v ⁻¹' (ρ u ⁻¹' E)) = _
    rw [hv, hu]

end Sparse.State

theorem gap_of_faithful (ρ : Action) (hp : PolyAction ρ) (hc : PickComm)
    (hinj : Function.Injective ρ) : ∃ μ : Mean, Invariant μ ρ ∧ Gap μ ρ := by
  obtain ⟨m⟩ := Sparse.state_exists ρ hp hc hinj
  exact ⟨m.mean, m.mean_invariant hp, m.mean_gap⟩

end IET35
