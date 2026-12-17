import Tensor.Transition

/-! Both test-stage inequalities at the actual recorded rates. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical

theorem delta_pos (i : ℕ) : 0 < delta i := by unfold delta; positivity

theorem delta_half (i : ℕ) : 2*delta (i+1) = delta i := by
  unfold delta
  rw [show i+1+10=i+10+1 by omega,pow_succ]
  field_simp

theorem delta_le (i : ℕ) : delta i ≤ 1/1024 := by
  induction i with
  | zero => norm_num [delta]
  | succ i ih => linarith [delta_half i, delta_pos (i+1)]

namespace Plan
variable {X A : Type} [AddCommGroup A] [Module F A] (p : Plan)
    (i : ℕ) {read : X → List (Letter p.C)} {r : Rates X}

abbrev TrP (read : X → List (Letter p.C)) (r : Rates X) :=
  Trace p.C p.d.γ p.d.η (fun j => (p.C j).P) read r

abbrev TrQ (read : X → List (Letter p.C)) (r : Rates X) :=
  Trace p.C p.d.γ p.d.η (fun j => (p.C j).Q) read r

theorem eta_nn (c : ℕ) : 0 ≤ p.d.η c := by
  have he := p.d.ε_pos
  have hg := p.d.γ_pos c
  unfold Geometry.η
  positivity

theorem fast_pos : 0 < p.fast i := (p.slow_pos _).trans_le (p.fast_ge i)

theorem test_budget : ∃ k D, Budget (p.t (i+1)) (p.E i) (p.J i)
    (delta (i+1)) (testRate p.d i) k D (i+1+10) := by
  obtain ⟨k,D,hk,hD,hp,hc,hj,hd⟩ := p.budget i
  refine ⟨k,D,delta_pos _,le_rfl,hk,hD,hp,hc,?_,?_⟩
  · simpa [J] using hj
  · rw [finrank_E]
    exact hd

def cutP (tr : p.TrP read r) :
    Cut r read (2*i+1) (testLaw (t := p.t (i+1)) (p.J i) (lawP (p.t (i+1)))) (testRate p.d i) :=
  fromTrace Alphabet.P tr (p.C_test i)
    (testLaw (t := p.t (i+1)) (p.J i) (lawP (p.t (i+1))))
    (testLaw_weight (t := p.t (i+1)) (lawP (p.t (i+1))))
    (testLaw_pos (t := p.t (i+1)) (lawP (p.t (i+1))) (p.t (i+1)).posP) (p.test_pos i)

def cutQ (tr : p.TrQ read r) :
    Cut r read (2*i+1) (testLaw (t := p.t (i+1)) (p.J i) (lawQ (p.t (i+1)))) (testRate p.d i) :=
  fromTrace Alphabet.Q tr (p.C_test i)
    (testLaw (t := p.t (i+1)) (p.J i) (lawQ (p.t (i+1))))
    (testLaw_weight (t := p.t (i+1)) (lawQ (p.t (i+1))))
    (testLaw_pos (t := p.t (i+1)) (lawQ (p.t (i+1))) (p.t (i+1)).posQ) (p.test_pos i)

variable [FiniteDimensional F A] (g : Letter p.C → Aut A) (z : A)

def newVec := (z ⊗ₜ[F] p.e i) ⊗ₜ[F] (p.t (i+1)).v

theorem newVec_ne (hz : z ≠ 0) : p.newVec i z ≠ 0 :=
  tmul_ne (tmul_ne hz (p.e_ne i)) (p.t (i+1)).v_ne

theorem compare_test {q : Law (p.TestKey i)}
    (u : Cut r read (2*i+1) q (testRate p.d i))
    (he : ∀ z, u.enc z = p.testKey i z) (T : p.Table i)
    (hz : z ≠ 0) (hr : (r.level read (2*i+1)).total ≤ p.d.γ (2*i+1))
    {s : ℝ} (hs : p.slow (i+1) ≤ s) :
    |restricted r read (2*(i+1)) (p.nextTest i g T) (p.newVec i z) s -
      ((r.below read (2*i+1)).union u.rates).pivot
        ((p.transition i g u he).action T) (p.newVec i z) s| ≤ delta (i+1) := by
  rw [show 2*(i+1) = 2*i+1+1 by omega]
  have h := u.perturb _ _ _ (p.newVec_ne i z hz) (p.transition_eval i g u he T)
    ((p.slow_pos _).trans_le hs) hr
  have hd : 0 ≤ p.d.γ (2*i+1) - testRate p.d i := sub_nonneg.mpr (u.rate_le.trans hr)
  exact h.trans ((div_le_div_of_nonneg_left hd (p.slow_pos _) hs).trans (p.test_loss i))

theorem test_upper (tr : p.TrP read r) (T : p.Table i) (hz : z ≠ 0)
    (hA : finrank F A = oldDim p.t p.m i) :
    restricted r read (2*(i+1)) (p.nextTest i g T) (p.newVec i z) (p.fast i) ≤
      4 * delta (i+1) := by
  let u := p.cutP i tr
  have he (z : p.TestKey i) : u.enc z = p.testKey i z := rfl
  let gate := p.transition i g u he
  have hc := u.tracks.comp (testLaw_code (J := p.J i) (t := p.t (i+1)) (lawP (p.t (i+1))))
  have h₁ := gate.pivot_upper (z ⊗ₜ[F] p.e i) (r.below read (2*i+1)) u.rates
    (p.fast_pos i) u.rates_pos hc T
  have h₂ := p.compare_test i g z u he T hz (tr.upper _) (p.fast_ge i)
  have hdim : finrank F (A ⊗[F] p.E i) = oldDim p.t p.m (i+1) := by
    rw [Module.finrank_tensorProduct, hA, oldDim_succ]
  have htail : 2*(1/((p.t (i+1)).L:ℝ))*(u.rates.total/p.fast i) ≤ 2*delta (i+1) := by
    refine le_trans ?_ (p.test_tail i)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      u.rates_pos.le (p.slow_pos _) (p.fast_ge i)) (by positivity)
  rw [hdim] at h₁
  have hr := h₁.trans (add_le_add (p.test_small i) htail)
  change ((r.below read (2*i+1)).union u.rates).pivot
    ((p.transition i g u he).action T) (p.newVec i z) (p.fast i) ≤ _ at hr
  linarith only [hr,(abs_le.mp h₂).2]

theorem test_lower (tr : p.TrQ read r) (hz : z ≠ 0) {a : ℝ}
    (ha : a ≤ restricted r read (2*i+1) (p.mid i g) (z ⊗ₜ[F] p.e i) (p.d.γ (2*i+1))) :
    ∃ T : p.Table i,
      a - 7 * delta (i+1) ≤ restricted r read (2*(i+1))
        (p.nextTest i g T) (p.newVec i z) (p.slow (i+1)) := by
  let u := p.cutQ i tr
  have he (z : p.TestKey i) : u.enc z = p.testKey i z := rfl
  let gate := p.transition i g u he
  have hc := u.tracks.comp (testLaw_code (J := p.J i) (t := p.t (i+1)) (lawQ (p.t (i+1))))
  have hj := u.tracks.comp (testLaw_index (J := p.J i) (t := p.t (i+1)) (lawQ (p.t (i+1))))
  have hprev : a ≤ (r.below read (2*i+1)).pivot gate.lower (z ⊗ₜ[F] p.e i)
      (p.slow (i+1)+u.rates.total) := by
    rw [show gate.lower = _ from p.transition_lower i g u he]
    exact ha.trans (restricted_mono r read _ (p.mid i g) _ (tmul_ne hz (p.e_ne i))
      (p.d.γ_pos _) (p.test_speed i))
  obtain ⟨k,D,hk⟩ := p.test_budget i
  obtain ⟨T,hT⟩ := gate.pivot_lower (z ⊗ₜ[F] p.e i) (r.below read (2*i+1)) u.rates
    (p.slow_pos (i+1)) u.rates_pos hc hj hk hprev
  refine ⟨T,?_⟩
  have h₂ := p.compare_test i g z u he T hz (tr.upper _) le_rfl
  change a - 4*delta (i+1) - 2*(1/((p.t (i+1)).L:ℝ))*(testRate p.d i/p.slow (i+1)) ≤
    ((r.below read (2*i+1)).union u.rates).pivot
      ((p.transition i g u he).action T) (p.newVec i z) (p.slow (i+1)) at hT
  linarith only [hT,(abs_le.mp h₂).1,p.test_tail i]

end Plan
end LiouvilleProblem.Tensor
