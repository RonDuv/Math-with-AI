import IET35.TreeCount

/-! Inductively combine leaves. The index set only prescribes which parts must
be nearly fixed. Every option at every node rarely leaves any individual part. -/
set_option autoImplicit false
noncomputable section
namespace IET35.Tree

open Finset
variable {ι : Type*} [DecidableEq ι]
variable {μ : Mean} {ρ : Action} {L R M n d : ℕ} {ε : ℝ}
variable {E : ι → Set Point}

structure Good (μ : Mean) (ρ : Action) (E : ι → Set Point)
    (n : ℕ) (ε : ℝ) (d : ℕ) (s : Finset ι) (v : Word) : Prop where
  size : wl v ≤ 4^d*n
  exits : ∀ i, out μ ρ (E i) v ≤ (4:ℝ)^d*ε
  fixes : ∀ i ∈ s, moved μ ρ (E i) v ≤ (4:ℝ)^d*ε

theorem join (hi : Invariant μ ρ) (he : 0 ≤ ε)
    {s r : Finset ι} {f g : Word}
    (hf : Good μ ρ E n ε d r f) (hg : Good μ ρ E n ε d (s \ r) g) :
    Good μ ρ E n ε (d+1) s (comm f g) := by
  have hpos : 0 ≤ (4:ℝ)^d * ε := by positivity
  constructor
  · refine (wl_comm f g).trans ?_
    have hf' := hf.size
    have hg' := hg.size
    rw [pow_succ' 4 d, mul_assoc]
    omega
  · intro i
    refine (out_comm hi (E i) f g).trans ?_
    rw [pow_succ' (4:ℝ) d, mul_assoc]
    linarith only [hf.exits i, hg.exits i]
  · intro i hmem
    rw [pow_succ' (4:ℝ) d, mul_assoc]
    by_cases hir : i ∈ r
    · refine (moved_comm_left hi (E i) f g).trans ?_
      linarith only [hpos, hf.fixes i hir, hg.exits i]
    · refine (moved_comm_right hi (E i) f g).trans ?_
      linarith only [hpos, hg.fixes i (mem_sdiff.mpr ⟨hmem, hir⟩), hf.exits i]

theorem many_remaining {A : Finset Word}
    (hm : R^(d+1) < M) (ha : M ≤ A.card * R^d) : R < A.card := by
  by_contra! h
  exact hm.not_ge (ha.trans ((Nat.mul_le_mul_right _ h).trans_eq (pow_succ' R d).symm))

/-- The range can lose at most a factor R at each depth. Empty branches may
use any leaf, since they carry no requirement of fixing a prescribed part. -/
theorem options [Nonempty ι] (hi : Invariant μ ρ) (he : 0 ≤ ε)
    (hR : 2 * (2*L + 1) ≤ R)
    (H : ι → Finset Word)
    (hH : ∀ i, M ≤ (H i).card ∧ ∀ h ∈ H i, wl h ≤ n ∧
      (∀ x ∈ E i, ρ h x = x) ∧ ∀ j, out μ ρ (E j) h ≤ ε)
    (d : ℕ) (hl : 4^d*n ≤ L) (hm : R^(d+1) < M)
    (s : Finset ι) (hs : s.card ≤ 2^d) :
    ∃ A : Finset Word, M ≤ A.card * R^d ∧
      ∀ v ∈ A, Good μ ρ E n ε d s v := by
  induction d generalizing s with
  | zero =>
    rw [pow_zero] at hs
    obtain ⟨i, hi'⟩ := card_le_one_iff_subset_singleton.mp hs
    refine ⟨H i, by simpa using (hH i).1, ?_⟩
    intro h hh
    obtain ⟨hsize, hfix, hout⟩ := (hH i).2 h hh
    refine ⟨by simpa using hsize, fun j => by simpa using hout j, ?_⟩
    intro j hj
    have heq : j = i := mem_singleton.mp (hi' hj)
    subst j
    have hem : E i ∩ mov ρ h = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.2 (hfix x hx.1)
    simpa [moved, hem] using he
  | succ d ih =>
    have hl' : 4^d*n ≤ L := (Nat.mul_le_mul_right n
      (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ d))).trans hl
    have hRpos : 0 < R := by omega
    have hm' : R^(d+1) < M :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hRpos (Nat.le_succ (d+1))) hm
    obtain ⟨r, hrs, hr⟩ := exists_subset_card_eq
      (min_le_right (2^d) s.card)
    have hs1 : r.card ≤ 2^d := hr.trans_le (min_le_left ..)
    have hs2 : (s \ r).card ≤ 2^d := by
      rw [card_sdiff_of_subset hrs, hr]
      rw [pow_succ] at hs
      omega
    obtain ⟨A, ha, hA⟩ := ih hl' hm' r hs1
    obtain ⟨B, hb, hB⟩ := ih hl' hm' (s \ r) hs2
    obtain ⟨v, hv, hvne⟩ := choose_nontrivial hRpos (many_remaining hm' hb)
    let C := A.image (fun f => comm f v)
    have hcard : A.card ≤ C.card * R := comm_count hR
      (fun x hx => (hA x hx).size.trans hl') hvne
    refine ⟨C, ?_, ?_⟩
    · refine ha.trans ((Nat.mul_le_mul_right (R^d) hcard).trans_eq ?_)
      rw [pow_succ' R d, mul_assoc]
    · intro w hw
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hw
      exact join hi he (hA f hf) (hB v hv)

end IET35.Tree
