import SlowGrowth.SamplingUnion

/-! Dyadic splitting in time. Only exceptional blocks recur at a split. -/

set_option autoImplicit false
open scoped Classical
open Finset

namespace SlowGrowth.Sampling

variable {A X : Type} {M : ℕ}

private theorem sum_bound {ι : Type} {s : Finset ι} {g : ι → ℕ} {c : ℕ}
    (h : ∀ i ∈ s, g i ≤ c) : ∑ i ∈ s, g i ≤ s.card * c := by
  calc
    _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = _ := by simp

private theorem split_bound (B : Fin M → List A → ℕ) (D : ℕ)
    (hB : ∀ j u v, B j (u ++ v) ≤ B j u + B j v + D)
    (J : Finset (Fin M)) (w : List A) (m : ℕ) :
    ∑ j ∈ J, B j w ≤
    (∑ j ∈ J, B j (w.take m)) + (∑ j ∈ J, B j (w.drop m)) + J.card * D := by
  calc
    _ ≤ ∑ j ∈ J, (B j (w.take m) + B j (w.drop m) + D) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [List.take_append_drop] using hB j (w.take m) (w.drop m)
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem dyadic_bound (B : Fin M → List A → ℕ) (E D : ℕ)
    (hex : ∀ w : List A, w.length ≤ M → (univ.filter (fun j => E < B j w)).card ≤ w.length)
    (hB : ∀ j u v, B j (u ++ v) ≤ B j u + B j v + D)
    (hlen : ∀ j w, B j w ≤ w.length)
    (n : ℕ) (hn : 2^n ≤ M) (w : List A) (hw : w.length ≤ 2^n)
    (J : Finset (Fin M)) (hJ : J.card ≤ 2 * 2^n) :
    ∑ j ∈ J, B j w ≤ 2^n * ((2*E + D + 2) * (n+1)) := by
  induction n generalizing J w with
  | zero =>
    have hsum : ∑ j ∈ J, B j w ≤ J.card * 1 := sum_bound (fun j _ => (hlen j w).trans hw)
    simp only [pow_zero, mul_one, one_mul] at hsum hJ ⊢
    omega
  | succ n ih =>
    let bad := J.filter (fun j => E < B j w)
    let good := J.filter (fun j => ¬ E < B j w)
    have hbad : bad.card ≤ 2^(n+1) := by
      refine le_trans ?_ ((hex w (hw.trans hn)).trans hw)
      apply Finset.card_le_card
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    have hgood : ∑ j ∈ good, B j w ≤ (2*2^(n+1)) * E := by
      have hg : good.card ≤ 2*2^(n+1) := (Finset.card_filter_le ..).trans hJ
      refine le_trans ?_ (Nat.mul_le_mul_right E hg)
      apply sum_bound
      intro j hj
      exact Nat.le_of_not_gt (mem_filter.mp hj).2
    have hh : 2^n ≤ M := le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) hn
    have hbad' : bad.card ≤ 2 * 2^n := by simpa [pow_succ, mul_comm] using hbad
    have hfirst := ih hh (w.take (2^n)) (by simp) bad hbad'
    have hsecond := ih hh (w.drop (2^n)) (by
      rw [List.length_drop]
      rw [pow_succ] at hw
      omega) bad hbad'
    calc
      _ = (∑ j ∈ bad, B j w) + ∑ j ∈ good, B j w :=
        (Finset.sum_filter_add_sum_filter_not J (fun j => E < B j w) (fun j => B j w)).symm
      _ ≤ _ := by
        refine le_trans (Nat.add_le_add
          ((split_bound B D hB bad w (2^n)).trans (Nat.add_le_add
            (Nat.add_le_add hfirst hsecond) (Nat.mul_le_mul_right D hbad))) hgood) ?_
        rw [pow_succ]
        ring_nf
        omega

/-- The additive term is charged once per time split, then once per full slab. -/
theorem temporal_bound (B : Fin M → List A → ℕ) (E D N : ℕ) (hM : M = 2^N)
    (hex : ∀ w : List A, w.length ≤ M → (univ.filter (fun j => E < B j w)).card ≤ w.length)
    (hB : ∀ j u v, B j (u ++ v) ≤ B j u + B j v + D)
    (hlen : ∀ j w, B j w ≤ w.length)
    (w : List A) :
    ∑ j, B j w ≤ (w.length + M) * ((2*E + D + 2) * (N+1) + D) := by
  have hpos : 0 < M := hM.symm ▸ Nat.pow_pos (by decide : 0 < 2)
  have hshort (u : List A) (hu : u.length ≤ M) :
      ∑ j, B j u ≤ M * ((2*E + D + 2) * (N+1)) := by
    have hJ : (univ : Finset (Fin M)).card ≤ 2 * 2^N := by
      rw [Finset.card_univ, Fintype.card_fin, ← hM]
      omega
    have hh := dyadic_bound B E D hex hB hlen N hM.ge u (hu.trans hM.le) univ hJ
    rwa [← hM] at hh
  suffices h : ∀ n : ℕ, ∀ u : List A, u.length = n →
      ∑ j, B j u ≤ (n + M) * ((2*E + D + 2) * (N+1) + D) from h _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    by_cases hn : n ≤ M
    · refine (hshort u (hu.le.trans hn)).trans ?_
      exact Nat.mul_le_mul (Nat.le_add_left M n) (Nat.le_add_right _ _)
    have h1 := hshort (u.take M) (by simp)
    have h2 := ih (n-M) (by omega) (u.drop M) (by rw [List.length_drop, hu])
    rw [Nat.sub_add_cancel (by omega : M ≤ n)] at h2
    refine (split_bound B D hB univ u M).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add h1 h2) (M*D)) ?_
    exact le_of_eq (by ring)

/-- Choose the blocks first, then bound every cost count obeying the three
specified deterministic conditions. -/
theorem choose_with_bound [Fintype A] [Fintype X] [Nonempty X]
    (τ : X → List A → ℕ) (E N L D : ℕ)
    (hL : (2 * 2^N) * (Fintype.card A * 2^N) ≤ 2 ^ L)
    (hτ : ∀ w : List A, w.length ≤ 2^N →
      Fintype.card X ≤ 2 * (univ.filter (fun x => τ x w ≤ E)).card) :
    ∃ f : Fin (2^N) → Fin L → X,
      ∀ B : Fin (2^N) → List A → ℕ,
       (∀ j l w, B j w ≤ τ (f j l) w) →
       (∀ j u v, B j (u ++ v) ≤ B j u + B j v + D) →
       (∀ j w, B j w ≤ w.length) →
       ∀ w : List A, ∑ j, B j w ≤ (w.length + 2^N) * ((2*E + D + 2)*(N+1) + D) := by
  obtain ⟨f, hf⟩ := choose_blocks τ E _ L (Nat.pow_pos (by decide : 0 < 2)) hL hτ
  refine ⟨f, ?_⟩
  intro B hdom hB hlen
  refine temporal_bound B E D N rfl ?_ hB hlen
  intro w hw
  rcases hf w hw with h | h
  · refine le_trans ?_ h
    apply Finset.card_le_card
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro l
    exact Nat.not_le_of_lt ((mem_filter.mp hj).2.trans_le (hdom j l w))
  · have hempty : (univ.filter (fun j => E < B j w)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have := hlen j w
      have := (mem_filter.mp hj).2
      omega
    simp [hempty]

end SlowGrowth.Sampling
