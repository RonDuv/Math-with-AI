import SlowGrowth.Compression
import SlowGrowth.Entropy

/-! A uniform traversal estimate gives the required bound on the number
of distinct elements in every sufficiently large ordinary word ball. -/

set_option autoImplicit false
open scoped Classical
namespace SlowGrowth.Path.Track

theorem below (P : Track) (θ : ℝ) (C : ℕ)
    (hθ : 0 < θ) (hs : (4*θ)^16 * (Fintype.card P.I : ℝ)^5 < 1)
    (ht : ∀ w, (tau P.edge P.U w : ℝ) ≤ θ * w.length + C) :
    Below (volume P.S) := by
  obtain ⟨N, hn⟩ := exists_nat_gt (((C : ℝ) + (Fintype.card P.I : ℝ)) / θ)
  apply below_of_sections (I := P.I) (A := P.I → P.I) P.S
    (mul_pos (by norm_num) hθ) hs
  refine ⟨N, ?_⟩
  intro n hN
  have words (x : ↥(ball P.S n)) :=
    (P.mem_ball n x.val).mp x.property
  choose w hw hw' using words
  refine ⟨fun x i => P.headMove (w x) i, fun x i => P.elt (P.record (w x) i), ?_, ?_⟩
  · intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have he := P.recover (w x) (w y) (congrFun h₁) (congrFun h₂)
    exact Subtype.ext ((hw' x).symm.trans (he.trans (hw' y)))
  · intro x
    refine ⟨P.allowance (w x), ?_, P.section_bound (w x)⟩
    have h₀ := (div_lt_iff₀ hθ).mp (hn.trans_le (Nat.cast_le.mpr hN))
    have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (hw x)) hθ.le
    rw [P.total_allowance]
    push_cast
    linarith [ht (w x)]

end SlowGrowth.Path.Track
