import KLP.Telescope.Terms
import KLP.Telescope.Piece

/-! Exact transfer identities and errors at the two stopping indices. -/
open KLP.Haar KLP.Exterior KLP.Kernel KLP.Shell KLP.Prefix KLP.Moving KLP.Renewal
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  {s : Splitting ℂ (ZL2 Γ)} {R L C η β u : ℝ} {p l j : ℕ}

/-- The full terminal vector is represented at step p. -/
def Represents (s : Splitting ℂ (ZL2 Γ)) (p l : ℕ) (f : C(Z Γ,ℂ)) : Prop :=
  asL2 Γ f = s.T (s.G (p-1) (s.F l))

theorem Terms.rep (t : Terms s R C β η u) (hp : 4 ≤ p) (hl : l+2 ≤ p) :
    ∃ f : C(Z Γ,ℂ), Represents s p l f ∧
      Terminal f (R*(p+1:ℕ)) β C (C^(p+1) * Real.exp (-η*R*l)) := by
  obtain ⟨f,hf,ht⟩ := t.terminal (p+1) l (by omega) (by omega)
  exact ⟨f,hf,ht⟩

theorem next_split (s : Splitting ℂ (ZL2 Γ)) (hp : 2 ≤ p) (v : ZL2 Γ) :
    s.T (s.G (p-1) v) = s.E (p-1) v + s.G p v := by
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hp
  rw [show p = q+2 by omega]
  exact s.more q v

theorem Terms.first_rep (t : Terms s R C β η u) (hC : 1 ≤ C)
    (hp : 2 ≤ p) {f : C(Z Γ,ℂ)} (hf : Represents s p l f) :
    ‖asL2 Γ f‖ ≤ C^p * u * Real.exp (-η*R*l) := by
  unfold Represents at hf
  rw [hf]
  refine (t.op _).trans ((mul_le_mul_of_nonneg_left (t.first _ _ (by omega))
    (zero_le_one.trans hC)).trans_eq ?_)
  rw [← mul_assoc,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]

theorem Terms.recover (t : Terms s R C β η u) (hC : 1 ≤ C) (hR : 0 < R) (hη : 0 < η)
    (hp : 2 ≤ p) (hpj : p ≤ j) {f : C(Z Γ,ℂ)} (hf : Represents s p l f) :
    ‖s.G j (s.F l) - (s.T ^ (j-p)) (asL2 Γ f)‖ ≤
      (C+1)^j * Real.exp (-η*R*(((p-1:ℕ):ℝ)+l)) := by
  unfold Represents at hf
  let E := Real.exp (-η*R*(((p-1:ℕ):ℝ)+l))
  have hE : 0 < E := Real.exp_pos _
  have hE' (k : ℕ) (hk : p ≤ k+1) : ‖s.E k (s.F l)‖ ≤ E := by
    refine (t.err _ _ (by omega)).trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonpos_left _ (by nlinarith : -η*R ≤ 0)
    exact add_le_add_left (by exact_mod_cast (show p-1 ≤ k by omega)) _
  induction j, hpj using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,one_apply_eq_self,hf,next_split s hp,
      norm_sub_rev,add_sub_cancel_right]
    exact (hE' _ (by omega)).trans (le_mul_of_one_le_left hE.le (one_le_pow₀ (by linarith)))
  | succ j hj ih =>
    have he : s.G (j+1) (s.F l) = s.T (s.G j (s.F l)) - s.E j (s.F l) := by
      have hs := next_split s (show 2 ≤ j+1 by omega) (s.F l)
      rw [Nat.add_sub_cancel] at hs
      rw [hs,add_sub_cancel_left]
    rw [he,show j+1-p = j-p+1 by omega,pow_succ',mul_apply_eq_comp,sub_right_comm,← map_sub]
    refine (norm_sub_le _ _).trans ((add_le_add
      ((t.op _).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hC)))
      (hE' _ (by omega))).trans ?_)
    change C * ((C+1)^j * E) + E ≤ (C+1)^(j+1) * E
    have ht : E ≤ (C+1)^j * E := le_mul_of_one_le_left hE.le (one_le_pow₀ (by linarith))
    rw [pow_succ']
    linarith

variable {A : Cutoffs Γ} {w : Walk Γ R L} {τ : P →* ℂ} {hτ : Continuous τ}

theorem Terms.rep_err (t : Terms s R C β η u) (hC : 1 ≤ C)
    (hT : s.T = (walkAmp A w hτ).op.toLinearMap)
    (hp : 3 ≤ p) {f g : C(Z Γ,ℂ)} (hf : Represents s (p-1) l f) (hg : Represents s p l g) :
    ‖asL2 Γ (advance A w hτ f - g)‖ ≤ C * Real.exp (-η*R*(((p-2:ℕ):ℝ)+l)) := by
  unfold Represents at hf hg
  have ht : asL2 Γ (advance A w hτ f) = s.T (asL2 Γ f) := by
    rw [hT,advance_asL2]; rfl
  rw [map_sub,ht,hf,hg,next_split s (by omega : 2 ≤ p-1),map_add,add_sub_cancel_right]
  exact (t.op _).trans (mul_le_mul_of_nonneg_left (t.err _ _ (by omega)) (zero_le_one.trans hC))

end KLP.Telescope
