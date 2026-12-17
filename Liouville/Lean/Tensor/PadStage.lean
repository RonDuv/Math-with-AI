import Tensor.TestStage

/-! A padding stage under the actual record law. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Plan
open Classical

variable {X A : Type} [AddCommGroup A] [Module F A] (p : Plan) (i : ℕ)
    {read : X → List (Letter p.C)} {r : Rates X}

theorem pad_eta : p.d.η (2*i) ≤ 1/2 := by linarith [p.pad_loss i,delta_le i]

def padCut (tr : p.TrQ read r) :
    Cut r read (2*i) (Law.uniform ((p.τ i).A × Bool)) ((1-p.d.η (2*i))*p.d.γ (2*i)) :=
  fromTrace Alphabet.Q tr (p.C_pad i) (Law.uniform ((p.τ i).A × Bool))
    (padLaw_weight (p.τ i)) (uniform_pos (J := (p.τ i).A × Bool)) (mul_pos (by linarith [p.pad_eta i]) (p.d.γ_pos _))

def net (read : X → List (Letter p.C)) (x : Level read (2*i)) : p.G i :=
  ((read x.val).map (p.padAt i)).sum

theorem net_clean (tr : p.TrQ read r) (x : (p.padCut i tr).Clean) :
    (p.τ i).jumpMod (p.m i) x.1 = p.net i read ((p.padCut i tr).toLevel x) := by
  have h : high (2*i) (read x.2.val) = [p.padKey i x.1] := x.2.property
  exact (p.padAt_key i x.1).symm.trans
    (sum_single (p.padAt i) (read x.2.val) h (fun a ha => p.padAt_off i a ha.ne)).symm

theorem pad_dominates (tr : p.TrQ read r) (x : p.G i) :
    (1-p.d.η (2*i))*((p.τ i).nominal (p.m i)).wt x ≤
      (((r.level read (2*i)).normal (p.padCut i tr).actual_pos).image (p.net i read)).wt x := by
  have h : (1-p.d.η (2*i))*(r.level read (2*i)).total ≤ (1-p.d.η (2*i))*p.d.γ (2*i) :=
    mul_le_mul_of_nonneg_left (tr.upper _) (by linarith [p.pad_eta i])
  exact (p.padCut i tr).dominates ((p.τ i).jumpMod (p.m i)) (p.net i read)
    (p.net_clean i tr) x h

variable (g : Letter p.C → Aut A)

theorem mid_prod (w : List (Letter p.C)) (x : (A ⊗[F] p.V i) ⊗[F] p.W i) :
    TensorProduct.assoc F A (p.V i) (p.W i)
      (tensor (w.map (p.before i g)).prod (shift (w.map (p.padAt i)).sum) x) =
      (w.map (p.mid i g)).prod (TensorProduct.assoc F A (p.V i) (p.W i) x) := by
  unfold before mid baseAt
  rw [tensor_list,tensor_list,tensor_list,assoc_move,← shift_list]
  rfl

def padGate (read : X → List (Letter p.C)) :=
  padAction (evalBelow read (2*i) (p.before i g))
    (evalLevel read (2*i) (p.before i g)) (p.net i read)

theorem pad_agree (read : X → List (Letter p.C)) (r : Rates X)
    (u : Below read (2*i) ⊕ Level read (2*i)) (x : (A ⊗[F] p.V i) ⊗[F] p.W i) :
    TensorProduct.assoc F A (p.V i) (p.W i) (p.padGate i g read u x) =
      evalBelow read (2*i+1) (p.mid i g) ((expand r read (2*i)).f u)
        (TensorProduct.assoc F A (p.V i) (p.W i) x) := by
  cases u with
  | inl u =>
    have h := p.mid_prod i g (read u.val) x
    rw [sum_trivial (p.padAt i) _ u.property (fun a ha => p.padAt_off i a ha.ne),shift_zero] at h
    exact h
  | inr u => exact p.mid_prod i g (read u.val) x

variable [FiniteDimensional F A] (z : A)

theorem pad_eq (read : X → List (Letter p.C)) (r : Rates X) (hz : z ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    restricted r read (2*i+1) (p.mid i g) (z ⊗ₜ[F] p.e i) s =
      ((r.below read (2*i)).union (r.level read (2*i))).pivot (p.padGate i g read)
        ((z ⊗ₜ[F] (p.t i).v) ⊗ₜ[F] basisVec (0 : p.G i)) s := by
  let f := TensorProduct.assoc F A (p.V i) (p.W i)
  let e := expand r read (2*i)
  have hn := tmul_ne (tmul_ne hz (p.t i).v_ne) (basisVec_ne (0 : p.G i))
  have ht := ((r.below read (2*i)).union (r.level read (2*i))).perturb
    (r.below read (2*i+1)) (p.padGate i g read) _
    (evalBelow read (2*i+1) (p.mid i g)) hn e.f e.inj e.wt f.toLinearMap f.injective
    (p.pad_agree i g read r) hs (d := 0) le_rfl
    (by rw [add_zero]; exact (r.below_total read (2*i)).symm.le)
  rw [zero_div, abs_nonpos_iff, sub_eq_zero] at ht
  exact ht

theorem pad_lower (tr : p.TrQ read r) (hz : z ≠ 0) {a : ℝ}
    (ha : a ≤ restricted r read (2*i) (p.before i g) (z ⊗ₜ[F] (p.t i).v) (p.slow i)) :
    a - 2 * delta i ≤
      restricted r read (2*i+1) (p.mid i g) (z ⊗ₜ[F] p.e i) (p.d.γ (2*i+1)) := by
  let b := r.level read (2*i)
  let s := p.d.γ (2*i+1)
  have hs : 0 < s := p.d.γ_pos _
  have hbl : p.d.γ (2*i)/2 ≤ b.total := by
    have h₁ := (p.padCut i tr).rate_le
    have h₂ := mul_le_mul_of_nonneg_right (p.pad_eta i) (p.d.γ_pos (2*i)).le
    unfold b
    linarith
  have ht : p.slow i ≤ s+b.total :=
    ((p.pad_speed i).trans hbl).trans (le_add_of_nonneg_left hs.le)
  have hn := tmul_ne hz (p.t i).v_ne
  have hprev := ha.trans (restricted_mono r read _ (p.before i g) _ hn (p.slow_pos i) ht)
  have h₁ := pad_torus (evalBelow read (2*i) (p.before i g))
    (evalLevel read (2*i) (p.before i g)) (z ⊗ₜ[F] (p.t i).v)
    (r.below read (2*i)) b (p.m i) (p.net i read) (p.τ i) hs
    (p.padCut i tr).actual_pos (delta_pos i).le hprev
    (p.eta_nn _) (p.pad_eta i) (p.pad_loss i) (p.pad_dominates i tr)
  have h₂ : 2*(8/(p.m i:ℝ)^3)*(b.total/s) ≤ delta i :=
    le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (show b.total ≤ p.d.γ (2*i) from tr.upper _) hs.le) (by positivity)) (p.pad_collisions i)
  rw [p.pad_eq i g z read r hz hs]
  exact le_trans (by linarith only [h₂]) h₁

end LiouvilleProblem.Tensor.Plan
