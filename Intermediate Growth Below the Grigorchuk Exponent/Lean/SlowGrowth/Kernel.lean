import SlowGrowth.Action

/-! An explicit permutation fixing every first slot and acting by the
last command on precisely the last four suffixes. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Track
variable (P : Track)

abbrev C := P.gen none
abbrev T := P.gen (some finalBit)
def K : P.Aut := (P.T * P.C)^4

theorem showK : ∃ w, P.ev w = P.K := by
  let w : List Cmd := [none, some finalBit]
  have hw : P.ev w = P.T * P.C := by rw [show w = [none, some finalBit] from rfl, ev_cons, ev_single]
  refine ⟨(w ++ w) ++ (w ++ w), ?_⟩
  rw [ev_app, ev_app, hw, K, show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]

def tail₃ : P.I := ⟨P.U-3, by omega⟩
def tail₂ : P.I := ⟨P.U-2, by omega⟩
def tail₁ : P.I := ⟨P.U-1, by omega⟩

@[simp] theorem tail₃_val : P.tail₃.val = P.U-3 := rfl
@[simp] theorem tail₂_val : P.tail₂.val = P.U-2 := rfl
@[simp] theorem tail₁_val : P.tail₁.val = P.U-1 := rfl

private theorem C₃ (v : List P.I) :
    P.C (P.tail₃ :: v) = P.tail₂ :: v := by
  have hl := P.large
  have hp := P.par
  have e : P.root none P.tail₃ = P.tail₂ := by
    apply Fin.ext
    rw [root_val, tail₃_val, tail₂_val, c_left P (by omega) (by omega)]
    omega
  have ne : P.tail₃ ≠ P.left := by
    intro h
    have := congrArg Fin.val h
    simp only [tail₃_val, left_val] at this
    omega
  rw [C, gen_cons, e, pin, ite_eq_right ne]

private theorem C₁ (v : List P.I) :
    P.C (P.tail₁ :: v) = P.last :: v := by
  have hl := P.large
  have hp := P.par
  have e : P.root none P.tail₁ = P.last := by
    apply Fin.ext
    rw [root_val, tail₁_val, last_val, c_left P (by omega) (by omega)]
    omega
  have ne : P.tail₁ ≠ P.left := by
    intro h
    have := congrArg Fin.val h
    simp only [tail₁_val, left_val] at this
    omega
  rw [C, gen_cons, e, pin, ite_eq_right ne]

@[simp] theorem gen_gen (a : Cmd) (v : List P.I) : P.gen a (P.gen a v) = v :=
  P.act_twice a v

private theorem C₂ (v : List P.I) :
    P.C (P.tail₂ :: v) = P.tail₃ :: v := by
  rw [← P.C₃ v]
  exact P.gen_gen _ _

private theorem C₀ (v : List P.I) :
    P.C (P.last :: v) = P.tail₁ :: v := by
  rw [← P.C₁ v]
  exact P.gen_gen _ _

private theorem T₂ (v : List P.I) :
    P.T (P.tail₂ :: v) = P.tail₁ :: v := by
  have hl := P.large
  have hp := P.par
  have e : P.root (some finalBit) P.tail₂ = P.tail₁ := by
    apply Fin.ext
    rw [root_val, tail₂_val, tail₁_val, h_left P _ (by omega) (by omega),
      gate_final, ite_eq_left (show P.U-2+2 = P.U by omega), ite_eq_left rfl]
    omega
  have ne : P.tail₂ ≠ P.last := by
    intro h
    have := congrArg Fin.val h
    simp only [tail₂_val, last_val] at this
    omega
  rw [T, gen_cons, e, pin, ite_eq_right ne]

private theorem T₁ (v : List P.I) :
    P.T (P.tail₁ :: v) = P.tail₂ :: v := by
  rw [← P.T₂ v]
  exact P.gen_gen _ _

private theorem T₀ (v : List P.I) :
    P.T (P.last :: v) = P.last :: P.T v := by
  simp [T, gen_cons, pin]

private theorem T_early {i : P.I} (h : i.val+2 < P.U) (v : List P.I) :
    P.T (i::v) = i::v := by
  have e : P.root (some finalBit) i = i := by
    apply Fin.ext
    rw [root_val]
    simp [step, edge, gate_final, show i.val+2 ≠ P.U by omega,
      show i.val - 1 + 2 ≠ P.U by omega]
  have ne : i ≠ P.last := by
    intro hi
    have := congrArg Fin.val hi
    rw [last_val] at this
    omega
  rw [T, gen_cons, e, pin, ite_eq_right ne]

private theorem T₃ (v : List P.I) :
    P.T (P.tail₃ :: v) = P.tail₃ :: v :=
  P.T_early (by rw [tail₃_val]; have := P.large; omega) v

private theorem K_early {i : P.I} (hi : i.val+3 < P.U) (v : List P.I) :
    P.K (i::v) = i::v := by
  have hroot : (P.root none i).val + 2 < P.U := by
    rw [root_val]
    have := step_inc (E := P.edge) (U := P.U) none i
    omega
  have mid : P.T (P.C (i::v)) = P.C (i::v) := by
    rw [C, gen_cons, P.T_early hroot]
  have two : ((P.T * P.C)^2) (i::v) = i::v := by
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, mid,
      P.gen_gen none, P.T_early (i := i) (by omega)]
  rw [K, show (4 : ℕ) = 2 + 2 from rfl, pow_add, Equiv.Perm.mul_apply, two, two]

theorem K_cons (i : P.I) (v : List P.I) :
    P.K (i::v) = i :: (if P.U - 3 ≤ i.val then P.T v else v) := by
  have hl := P.large
  by_cases hi : P.U - 3 ≤ i.val
  · rw [ite_eq_left hi]
    have cases₄ : i = P.tail₃ ∨ i = P.tail₂ ∨ i = P.tail₁ ∨ i = P.last := by
      simp only [Fin.ext_iff, tail₃_val, tail₂_val, tail₁_val, last_val]
      have := i.isLt
      omega
    rcases cases₄ with rfl|rfl|rfl|rfl <;>
      simp only [K, show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, Equiv.Perm.mul_apply,
        P.C₀, P.C₁, P.C₂, P.C₃, P.T₀, P.T₁, P.T₂, P.T₃]
  · rw [ite_eq_right hi]
    exact P.K_early (by omega) v

@[simp] theorem K_nil : P.K [] = [] := by
  obtain ⟨w, hw⟩ := P.showK
  rw [← hw, P.ev_fixes_nil]

theorem K_ne : P.K ≠ 1 := by
  intro h
  have he := congrArg (fun g : P.Aut => g (P.tail₃ :: [P.tail₂])) h
  simp only [P.K_cons, P.tail₃_val, le_refl, ↓reduceIte, P.T₂, Equiv.Perm.one_apply,
    List.cons.injEq, true_and, and_true] at he
  have hv := congrArg Fin.val he
  simp only [tail₁_val, tail₂_val] at hv
  have := P.large
  omega

end SlowGrowth.Path.Track
