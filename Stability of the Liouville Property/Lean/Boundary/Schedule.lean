import Boundary.Sparse
import Ray

/-!
# Extracting the sparse times from the tensor schedule

The matching horizon is rounded down to a fourth power. This preserves the
separation hypotheses and allows a fixed polynomial bound for the alphabet
of possible labels at a single site.
-/

open scoped BigOperators
open Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor

def fourth (N : ℕ) : ℕ := N.sqrt.sqrt

theorem le_fourth {k N : ℕ} : k ≤ fourth N ↔ k^4 ≤ N := by
  rw [fourth,Nat.le_sqrt,Nat.le_sqrt,show k*k*(k*k)=k^4 by ring]

theorem fourth_bound (N : ℕ) : (fourth N)^4 ≤ N := le_fourth.mp le_rfl

theorem label_count {N k : ℕ} (hk : 2 ≤ k) (he : k = fourth N) :
    N * (2*N^2+1)^3 ≤ k^64 := by
  have hp : 0 < k := by omega
  have ht : N < (k+1)^4 := by
    by_contra! ht
    exact (Nat.not_succ_le_self k) ((le_fourth.mpr ht).trans_eq he.symm)
  have hN : N ≤ k^8 := by
    calc
      _ ≤ (k+1)^4 := ht.le
      _ ≤ (2*k)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 2^4*k^4 := mul_pow _ _ _
      _ ≤ k^4*k^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
      _ = k^8 := (pow_add _ 4 4).symm
  have hsq : N^2 ≤ k^16 := (Nat.pow_le_pow_left hN 2).trans_eq (pow_mul _ 8 2).symm
  have haux : 2*N^2+1 ≤ k^18 := by
    have h1 : 0 < k^16 := by positivity
    calc
      _ ≤ 3*k^16 := by omega
      _ ≤ k^2*k^16 := Nat.mul_le_mul_right _ ((by decide : 3 ≤ 2^2).trans
        (Nat.pow_le_pow_left hk _))
      _ = k^18 := (pow_add _ 2 16).symm
  calc
    _ ≤ k^8 * (k^18)^3 := Nat.mul_le_mul hN (Nat.pow_le_pow_left haux _)
    _ = k^62 := by rw [← pow_mul, ← pow_add]
    _ ≤ k^64 := Nat.pow_le_pow_right hp (by decide)

variable {C : ℕ → Alphabet} (d : Tensor.Geometry C)

theorem width_le (i : ℕ) : d.width i ≤ fourth (d.N i) := by
  refine le_trans ?_ (le_fourth.mpr (d.small i))
  unfold extent
  omega

theorem length_le (i : ℕ) (j : Cycle C) (hj : j.1 ≤ 2*i) :
    d.len j ≤ fourth (d.N i) := by
  refine le_trans ?_ (le_fourth.mpr (d.small i))
  unfold extent
  refine le_trans ?_ (Nat.le_add_left _ _)
  obtain ⟨c,a⟩ := j
  refine le_trans ?_ (single_le_sum
    (f := fun q => ∑ x : (C q).A × Bool, d.len ⟨q,x⟩)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj)))
  exact single_le_sum (f := fun x => d.len ⟨c,x⟩) (fun _ _ => Nat.zero_le _) (mem_univ a)

variable {k i : ℕ}

theorem index_iff (hk : 2 ≤ k) (he : k = fourth (d.N i)) (j : Cycle C) :
    d.pos j ≤ k ↔ j.1 ≤ 2*i := by
  have hn : k^4 ≤ d.N i := le_fourth.mp he.le
  have hp : k ≤ k^4 := by simpa using Nat.pow_le_pow_right (by omega : k > 0) (by decide : 1 ≤ 4)
  constructor
  · intro hj
    by_contra! hu
    have := d.far_pos i j hu
    omega
  · exact fun h => (d.inside i j h).trans ((width_le d i).trans_eq he.symm)

theorem schedule_sparse (hk : 2 ≤ k) (he : k = fourth (d.N i)) : SparseAt d.ray k := by
  have hn : k^4 ≤ d.N i := le_fourth.mp he.le
  have hp : k ≤ k^4 := by simpa using Nat.pow_le_pow_right (by omega : k > 0) (by decide : 1 ≤ 4)
  refine ⟨hk,?_,?_,?_⟩
  · intro j hj
    exact (length_le d i j ((index_iff d hk he j).mp hj)).trans_eq he.symm
  · intro j hj
    change k < d.pos j at hj
    have hu := d.far_pos i j (lt_of_not_ge (mt (index_iff d hk he j).mpr hj.not_ge))
    change 10*k^4 ≤ d.pos j
    omega
  · intro j hj
    change k < d.pos j at hj
    have hc : 2*i < j.1 := lt_of_not_ge (mt (index_iff d hk he j).mpr hj.not_ge)
    have hu := d.far_pos i j hc
    refine ⟨Nat.even_iff.mp (d.pos_even j),?_,?_⟩
    · change 2*k^4+2 < d.len j
      have := d.far_len i j hc
      omega
    · intro x hx hx0
      apply d.ray.locate_none
      intro b hbx
      change (d.pos b : ℤ) = d.pos j + x at hbx
      unfold within at hx
      by_cases hb : b.1 ≤ 2*i
      · have := (index_iff d hk he b).mpr hb
        omega
      have hb' := lt_of_not_ge hb
      rcases lt_trichotomy (d.pos b) (d.pos j) with hlt|heq|hgt
      · have := d.far_gap i b j hb' hc hlt
        omega
      · omega
      · have := d.far_gap i j b hc hb' hgt
        omega

variable {U : Type} [AddCommGroup U] [Module F U] (g : Letter C → Tensor.Aut U)

theorem schedule_labels (hL : smallLabels d g) : SparseLabels d.ray (Ray.mark g) := by
  intro m
  let i := (m+2)^4
  let k := fourth (d.N i)
  have hm : m+2 ≤ k := le_fourth.mpr ((Nat.le_succ i).trans (d.N_min i))
  have hk : 2 ≤ k := by omega
  have he : k = fourth (d.N i) := rfl
  obtain ⟨S,hc,hs⟩ := hL i
  refine ⟨k,by omega,schedule_sparse d hk he,S,?_,hc.trans (label_count hk he)⟩
  intro l hl hu
  let f (p : Cycle C × Bool) := oriented p.1 p.2
  have ht : high (2*i+1) (l.map f) = [] := by
    rw [high, List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    have hp' := (index_iff d hk he p.1).mp (hu p hp)
    intro heq
    have hc : 2*i+1 ≤ p.1.1 := of_decide_eq_true heq
    omega
  have hn : (l.map f).length ≤ d.N i := by
    rw [List.length_map]
    exact hl.trans (fourth_bound _)
  have hv := hs _ hn ht
  rw [List.map_map] at hv
  exact hv

theorem schedule_entropy (hg : ∀ a, g (Tensor.reverse a) = (g a)⁻¹)
    (hL : smallLabels d g) (W : Ray.Charge) :
    Sublinear W.law (motion (Ray.colors d g hg)) :=
  projected_sublinear d.ray (Ray.mark g) (Ray.rev g hg) W (schedule_labels d g hL)

end LiouvilleProblem.Boundary
