import Surface29.CertificatePrune

/-!
A directed walk of length ten in the discriminant-23 meeting graph is impossible.
This is a finite certificate for the positive alphabet A, B. It does not assume
a bound on the integer coefficients of the input forms.
-/
set_option autoImplicit false
namespace Surface29.Certificate

theorem no_survivor {s : Form} (hs : Live s) : survivor 5 s = false := by
  obtain ⟨i,hi,j,hj,k,hk,rfl⟩ := live_cell hs
  have hrow : scan i = true := every_of_lt scan_all hi
  have hcol : every (fun k => !survivor 5 (cell i j k)) 19 = true :=
    every_of_lt (p := fun j => every (fun k => !survivor 5 (cell i j k)) 19) hrow hj
  have hc : (!survivor 5 (cell i j k)) = true := every_of_lt hcol hk
  exact (Bool.not_eq_true' _).mp hc

theorem reach_of_path {n : ℕ} {step : Form → Bool → Form} {p : ℕ → Form}
    (hl : ∀ i ≤ n, Live (p i))
    (hs : ∀ i < n, ∃ b, step (p i) b = p (i + 1)) :
    reach step n (p 0) = true := by
  induction n generalizing p with
  | zero => exact (good_iff _).mpr (hl 0 le_rfl)
  | succ n ih =>
    have h := ih (p := fun i => p (i + 1))
      (fun i hi => hl (i + 1) (by omega)) (fun i hi => hs (i + 1) (by omega))
    obtain ⟨b,hb⟩ := hs 0 (by omega)
    rw [reach, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨(good_iff _).mpr (hl 0 (by omega)), ?_⟩
    cases b
    · exact Or.inl (hb.symm ▸ h)
    · exact Or.inr (hb.symm ▸ h)

/-- The finite obstruction. There are eleven vertices in a path of length ten. -/
theorem no_ten_steps (s : ℕ → Form)
    (hl : ∀ k ≤ 10, Live (s k))
    (he : ∀ k < 10, ∃ b, pull (s k) (letter b) = s (k + 1)) : False := by
  have f : reach forward 5 (s 5) = true := by
    apply reach_of_path (p := fun i => s (5 + i))
    · intro i hi
      exact hl _ (by omega)
    · intro i hi
      obtain ⟨b, hb⟩ := he (5 + i) (by omega)
      refine ⟨b, ?_⟩
      rw [forward_pull, hb, Nat.add_assoc]
  have r : reach backward 5 (s 5) = true := by
    apply reach_of_path (p := fun i => s (5 - i))
    · intro i hi
      exact hl _ (by omega)
    · intro i hi
      obtain ⟨b, hb⟩ := he (5 - (i + 1)) (by omega)
      rw [← forward_pull, show 5 - (i + 1) + 1 = 5 - i by omega] at hb
      refine ⟨b, ?_⟩
      rw [← hb]
      exact reverse_forward (hl _ (by omega)).1 _
  have h := no_survivor (hl 5 (by omega))
  simp [survivor, f, r] at h

/-- In particular no entire two-sided orbit stays in the meeting locus. -/
theorem no_biinfinite (s : ℤ → Form)
    (hl : ∀ i, Live (s i)) (he : ∀ i, ∃ b, pull (s i) (letter b) = s (i + 1)) :
    False := by
  exact no_ten_steps (fun k => s k) (fun k _ => hl k) (fun k _ => by simpa using he k)

end Surface29.Certificate
