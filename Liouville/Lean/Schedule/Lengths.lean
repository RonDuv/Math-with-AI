import Schedule.Basics

/-! The modulus m may be taken through arbitrary large multiples. This makes both
test and padding rates exact rational constants divided by m³. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Schedule

variable {ε : ℝ}

/-- A large denominator, simultaneously divisible by d and e. -/
private theorem large_multiple (d e : ℕ) (hd : 0 < d) (he : 0 < e) (x : ℝ) :
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ e ∣ m ∧ x < m := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  refine ⟨d * e * (n+1), by positivity, ⟨e*(n+1), by ring⟩,
    ⟨d*(n+1), by ring⟩, hn.trans_le ?_⟩
  exact_mod_cast (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hd he))

private theorem scale_lengths (A : Alphabet) (w : ℝ) (hw : 0 < w) (hr : RatReal w)
    (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, 0 < m → d ∣ m → Lengths A (w / (m:ℝ)^3) N := by
  obtain ⟨d,hd,h⟩ := lengths A w hw hr N
  refine ⟨d,hd,?_⟩
  intro m hm hdm
  obtain ⟨n,hn⟩ := dvd_pow hdm (by decide : 3 ≠ 0)
  have hp : 0 < d*n := hn ▸ pow_pos hm _
  rw [← Nat.cast_pow, hn]
  exact h n (Nat.pos_of_mul_pos_left hp)

theorem two_lengths (A B : Alphabet) {κ q ζ : ℝ} (he : 0 < ε) (hr : RatReal ε)
    (hk : 0 < κ) (hkr : RatReal κ) (hq : 0 < q) (hqr : RatReal q)
    (hz : 0 < ζ) (N : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : ℝ, 0 < b ∧ b ≤ ζ ∧ b * (m:ℝ)^3 = κ ∧
      Lengths A (ε*b) N ∧ Lengths B (ε*(b*q)) N := by
  obtain ⟨d,hd,h⟩ := scale_lengths A (ε*κ) (by positivity) (hr.mul hkr) N
  obtain ⟨e,he',h'⟩ := scale_lengths B (ε*(κ*q)) (by positivity) (hr.mul (hkr.mul hqr)) N
  obtain ⟨m,hm,hmd,hme,hml⟩ := large_multiple d e hd he' (κ/ζ)
  have hm' : 0 < (m:ℝ)^3 := by positivity
  refine ⟨m,hm,κ/(m:ℝ)^3, by positivity, ?_, div_mul_cancel₀ _ hm'.ne', ?_, ?_⟩
  · rw [div_le_iff₀ hm', mul_comm, ← div_le_iff₀ hz]
    exact hml.le.trans (le_self_pow₀ (by exact_mod_cast hm) (by decide))
  · rw [← mul_div_assoc]
    exact h _ hm hmd
  · rw [div_mul_eq_mul_div, ← mul_div_assoc]
    exact h' _ hm hme


theorem tile (A : Alphabet) (x N : ℕ) (hN : 0 < N) {b : ℝ} (hb : 0 < b)
    (hl : Lengths A (ε*b) N) :
    ∃ z : Tile ε, z.B = A ∧ z.offset = x ∧ z.gap = N ∧ z.γ = b ∧ z.ℓ = tip A x N := by
  obtain ⟨len,h,e,p,q⟩ := hl
  exact ⟨⟨A,x,N,b,len,hN,hb,h,e,p,q⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem pack (i : ℕ) (t : RankTest.Test) (τ : Torus (delta i/4))
    (z : Tile ε) (hn : z.B = padAlphabet τ)
    (a : ℝ) (ha : 0 < a) (hs : a ≤ z.γ/2)
    (hl : z.η ≤ delta i / 4) (hc : z.γ * dim t ≤ 2)
    (D cost n : ℕ) (hD : 0 < D) :
    ∃ y : Stage ε i, y.t = t ∧ y.pad = z ∧ y.D = D ∧ y.slow = a ∧ y.cost = cost ∧
      2*n < y.N := by
  let N := i + 1 + (z.ℓ+1+cost)^4 + opBound D * opBound (dim t) + τ.P + 2*n
  have hmin : i+1 ≤ N := by unfold N; omega
  have hsp : (z.ℓ+1+cost)^4 ≤ N := by unfold N; omega
  have hop : opBound D * opBound (dim t) ≤ N := by unfold N; omega
  have hτ : τ.P ≤ N := by unfold N; omega
  have hg : 2*n < N := by unfold N; omega
  exact ⟨⟨t,τ,z,hn,a,ha,hs,hl,hc,D,hD,cost,N,hmin,hsp,hop,hτ⟩,rfl,rfl,rfl,rfl,rfl,hg⟩


theorem initial (tor : HasTori) :
    ∃ ε : ℝ, 0 < ε ∧ RatReal ε ∧ ∃ x : Stage ε 0, x.slow = 1 ∧ x.D = 1 ∧
      x.cost = x.pad.cost := by
  have hd := delta_p 0
  obtain ⟨τ⟩ := tor (delta 0/4) (by positivity)
  let B := padAlphabet τ
  let R := tip B 0 1
  obtain ⟨d,hd',h⟩ := scale_lengths B 2 (by norm_num) ⟨2,by norm_num⟩ 1
  obtain ⟨m,hm,hmd,_,hmr⟩ := large_multiple d 1 hd' one_pos (32 * R / delta 0)
  let ε := 1/(m:ℝ)^3
  have he : 0 < ε := by unfold ε; positivity
  have hrat : RatReal ε := RatReal.div ⟨1,by simp⟩ ((RatReal.of_nat _).pow _)
  have hl : Lengths B (ε*2) 1 := by
    rw [show ε*2=2/(m:ℝ)^3 by unfold ε; ring]
    exact h m hm hmd
  obtain ⟨z,hz,_,_,hg,ht⟩ := tile B 0 1 one_pos (by norm_num : (0:ℝ)<2) hl
  have loss : z.η ≤ delta 0 / 4 := by
    rw [Tile.η,hg,ht]
    change 4 * (1/(m:ℝ)^3) * R * 2 ≤ _
    have hm3 : 32*(R:ℝ) ≤ (m:ℝ)^3 * delta 0 :=
      (div_le_iff₀ hd).mp (hmr.le.trans (le_self_pow₀ (by exact_mod_cast hm) (by decide)))
    field_simp
    linarith
  obtain ⟨x,_,hx,hD,hs,hc,_⟩ := pack 0 Start τ z hz 1 one_pos (by rw [hg]; norm_num)
    loss (by rw [hg,dim_start]; norm_num) 1 z.cost 0 one_pos
  exact ⟨ε,he,hrat,x,hs,hD,by rw [hx,hc]⟩

end LiouvilleProblem.Tensor.Schedule
