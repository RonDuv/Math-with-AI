import IET35.SparseKick

/-! A faithful action with polynomially many simultaneous test points has
no everywhere sparse finite distribution on nonidentity words. -/

set_option autoImplicit false
noncomputable section

namespace IET35.Sparse

private theorem square_bound (k : ℕ) (hk : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

/-- The length grows by a factor at most four per round (after adding two).
A double exponential wins even against the entire set of test points. -/
private theorem choose_round (L d : ℕ) :
    ∃ j : ℕ, (((4^j*L + 2)^d : ℕ) : ℝ) * ((9:ℝ)/10)^(2^j) < 9 := by
  let k := 4 + 2*d + (L+10)*d
  refine ⟨k+4, ?_⟩
  have h₄ : 4 ≤ k := by unfold k; omega
  have hdelta : (2*(k+4)+(L+2))*d ≤ k*k := by
    have he : k = 4 + 2*d + (L+10)*d := rfl
    have hk : 2*d + (L+10)*d ≤ k := by omega
    have := Nat.mul_le_mul_left k hk
    have := Nat.mul_le_mul_right ((L+10)*d) (show 1 ≤ k by omega)
    nlinarith
  have hb : (4^(k+4)*L + 2)^d ≤ (2:ℕ)^(2^k) := by
    calc
      _ ≤ (4^(k+4)*(L+2))^d := by
        apply Nat.pow_le_pow_left
        have : 1 ≤ (4:ℕ)^(k+4) := Nat.one_le_pow _ _ (by decide)
        nlinarith
      _ ≤ (4^(k+4)*2^(L+2))^d :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) _
      _ = 2^((2*(k+4)+(L+2))*d) := by
        rw [pow_mul, pow_add (2:ℕ) (2*(k+4)) (L+2), pow_mul (2:ℕ) 2 (k+4)]
        norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (hdelta.trans (square_bound k h₄))
  have hq : ((9:ℝ)/10)^(2^(k+4)) ≤ (1/2:ℝ)^(2^k) := by
    rw [show 2^(k+4) = (2:ℕ)^4 * 2^k by rw [pow_add, Nat.mul_comm], pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  calc
    _ ≤ (2:ℝ)^(2^k)*(1/2:ℝ)^(2^k) :=
      mul_le_mul (by exact_mod_cast hb) hq (by positivity) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num
    _ < 9 := by norm_num

namespace Law

variable (b : Law) (ρ : Action)

private theorem rounds (hc : PickComm) (L : ℕ) (hL : ∀ i, wl (b.atom i) + 2 ≤ L)
    (hm : b.mass = 1) (hp : ∀ x, b.pay ρ x ≤ 1/10) (j : ℕ) :
    ∃ c : Law, c.mass = 1 ∧ (∀ i, wl (c.atom i) + 2 ≤ 4^j * L) ∧
      ∀ x, 9 * c.pay ρ x ≤ ((9:ℝ)/10)^(2^j) := by
  induction j with
  | zero =>
    refine ⟨b, hm, by simpa using hL, fun x => ?_⟩
    norm_num
    linarith [hp x]
  | succ j ih =>
    obtain ⟨c, hc₁, hlen, hpay⟩ := ih
    refine ⟨c.kick hc, c.mass_kick hc hc₁, fun i => ?_, fun x => ?_⟩
    · rw [pow_succ', mul_assoc]
      exact c.length_kick hc _ hlen i
    · have h := c.pay_kick ρ hc (((9:ℝ)/10)^(2^j)/9) (by positivity)
        (fun y => by linarith [hpay y]) x
      rw [show 2^(j+1) = (2:ℕ)^j * 2 by rw [pow_succ], pow_mul]
      linarith

private theorem sum_pay (hinj : Function.Injective ρ) (hm : b.mass = 1)
    (n : ℕ) (hL : ∀ i, wl (b.atom i) + 2 ≤ n) (s : Finset Point)
    (hs : ∀ w : Word, wl w ≤ n → (∀ x ∈ s, ρ w x = x) → ρ w = 1) :
    1 ≤ ∑ x ∈ s, b.pay ρ x := by
  have hi (i : b.ι) : 1 ≤ ∑ x ∈ s, hit ρ (b.atom i) x := by
    have h : ¬ ∀ x ∈ s, ρ (b.atom i) x = x := by
      intro he
      have : wl (b.atom i) ≤ n := by have := hL i; omega
      exact b.good i (hinj ((hs _ this he).trans (map_one ρ).symm))
    push Not at h
    obtain ⟨x, hx, hne⟩ := h
    have hx₁ : hit ρ (b.atom i) x = 1 := by simp [hit_spec, hne]
    exact hx₁.ge.trans (Finset.single_le_sum (f := fun x => hit ρ (b.atom i) x)
      (fun _ _ => hit_nonneg ..) hx)
  calc
    1 = ∑ i, b.wt i * 1 := hm.symm
    _ ≤ ∑ i, b.wt i * ∑ x ∈ s, hit ρ (b.atom i) x :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (b.nn i)
    _ = _ := by simp only [pay, avg, Finset.mul_sum]; rw [Finset.sum_comm]

private theorem no_sparse (hp : PolyAction ρ) (hc : PickComm) (hinj : Function.Injective ρ)
    (hm : b.mass = 1) (hs : ∀ x, b.pay ρ x ≤ 1/10) : False := by
  obtain ⟨d, htest⟩ := hp
  let L := ∑ i, (wl (b.atom i) + 2)
  have hL : ∀ i, wl (b.atom i) + 2 ≤ L := fun i =>
    Finset.single_le_sum (f := fun i => wl (b.atom i) + 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨j, hj⟩ := choose_round L d
  obtain ⟨c, hmass, hlength, hpay⟩ := b.rounds ρ hc L hL hm hs j
  obtain ⟨s, hcard, hcell⟩ := (htest (4^j*L)).1
  have he : (9:ℝ) < 9 := by
    calc
      9 ≤ 9 * ∑ x ∈ s, c.pay ρ x := by
        linarith [c.sum_pay ρ hinj hmass _ hlength s hcell]
      _ = ∑ x ∈ s, 9 * c.pay ρ x := Finset.mul_sum ..
      _ ≤ ∑ _ ∈ s, ((9:ℝ)/10)^(2^j) := Finset.sum_le_sum fun x _ => hpay x
      _ = (s.card:ℝ) * ((9:ℝ)/10)^(2^j) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((4^j*L + 2)^d : ℕ) : ℝ) * ((9:ℝ)/10)^(2^j) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ < 9 := hj
  exact lt_irrefl _ he

theorem witness (hp : PolyAction ρ) (hc : PickComm) (hinj : Function.Injective ρ) :
    ∃ x, b.mass / 10 ≤ b.pay ρ x := by
  by_contra! hn
  have hm : 0 < b.mass := by
    let x : Point := ⟨0, le_rfl, zero_lt_one⟩
    linarith [b.pay_nn ρ x, hn x]
  let c := b.scale b.mass⁻¹ (by positivity)
  refine c.no_sparse ρ hp hc hinj ?_ ?_
  · change (b.scale _ _).avg _ = 1
    rw [avg_scale]
    exact inv_mul_cancel₀ hm.ne'
  · intro x
    change (b.scale _ _).avg _ ≤ _
    rw [avg_scale, inv_mul_le_iff₀ hm]
    change b.pay ρ x ≤ _
    linarith [hn x]

end Law
end IET35.Sparse
