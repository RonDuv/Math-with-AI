import Tensor.Torus

/-! # A summable bound on the return probabilities of a three-dimensional cycle product
We first estimate the squared mass of the one-dimensional Bernoulli walk.
All bounds use finite sums on cycles of arbitrary positive size.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Tensor.CycleEnergy

variable {m : ℕ} [NeZero m]

/-- Total variation bounds the difference at any two sites on the cycle. -/
theorem variation (f : ZMod m → ℝ) (x y : ZMod m) :
    f x - f y ≤ ∑ z, |f z - f (z+1)| := by
  let d := (x-y).val
  let v : ℕ → ZMod m := fun i => y + i
  have hd : d < m := ZMod.val_lt _
  have hi : Set.InjOn v (Finset.range d : Set ℕ) := by
    intro a ha b hb he
    have h : (a : ZMod m) = b := add_left_cancel he
    have ha' := (Finset.mem_range.mp ha).trans hd
    have hb' := (Finset.mem_range.mp hb).trans hd
    exact (ZMod.val_natCast_of_lt ha').symm.trans ((congrArg ZMod.val h).trans
      (ZMod.val_natCast_of_lt hb'))
  have hh : (∑ z ∈ (Finset.range d).image v, |f z - f (z+1)|) ≤
      ∑ z, |f z - f (z+1)| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  rw [Finset.sum_image hi] at hh
  have hx : v d = x := by simp [v,d]
  have hy : v 0 = y := by simp [v]
  calc
    _ = ∑ i ∈ Finset.range d, (f (v (i+1)) - f (v i)) := by
      rw [Finset.sum_range_sub (fun i => f (v i)), hx, hy]
    _ ≤ ∑ i ∈ Finset.range d, |f (v i) - f (v i + 1)| := by
      apply Finset.sum_le_sum
      intro i _
      have hv : v (i+1) = v i + 1 := by simp [v, add_assoc]
      rw [hv,abs_sub_comm]
      exact le_abs_self _
    _ ≤ _ := hh

theorem shifted_sum (f : ZMod m → ℝ) (d : ZMod m) :
    ∑ x, f (x+d) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight d) f

def mass (f : ZMod m → ℝ) := ∑ x, (f x)^2

def grad (f : ZMod m → ℝ) := ∑ x, (f x - f (x+1))^2

theorem variation_sq (f : ZMod m → ℝ) (x y : ZMod m) (h : f y ^ 2 ≤ f x ^ 2) :
    (f x ^ 2 - f y ^ 2)^2 ≤ 4 * mass f * grad f := by
  have hv := variation (fun t => f t ^ 2) x y
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z => |f z + f (z+1)|) (fun z => |f z - f (z+1)|)
  simp only [← abs_mul, ← sq_sub_sq, sq_abs] at hc
  have hs : (∑ z, (f z + f (z+1))^2) ≤ 4 * mass f := by
    calc
      _ ≤ ∑ z, (2*(f z)^2 + 2*(f (z+1))^2) :=
        Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (f z - f (z+1))]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          shifted_sum (fun z => (f z)^2) 1]
        unfold mass
        ring
  exact ((pow_le_pow_left₀ (sub_nonneg.mpr h) hv 2).trans hc).trans
    (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem cube_estimate {u a g : ℝ} (ha : 0 ≤ a) (hu0 : 0 < u)
    (h : (u^2-a^2)^2 ≤ 4*u*g) : u^3 ≤ 4*a^3 + 16*g := by
  have he : (u-a)^3 ≤ 4*g := by
    apply le_of_mul_le_mul_left _ hu0
    calc
      _ ≤ (u^2-a^2)^2 := by
        have hd : 0 ≤ a*(3*u+a)*(u-a)^2 := by positivity
        linarith only [hd]
      _ ≤ _ := h.trans_eq (by ring)
  have hd : 0 ≤ 3*u*(u-2*a)^2 := by positivity
  linarith only [he,hd]

theorem mass_cube (f : ZMod m → ℝ) (hf : ∀ x, 0 ≤ f x) (hn : ∑ x, f x = 1) :
    mass f ^ 3 ≤ 4 * ((m : ℝ)⁻¹)^3 + 16 * grad f := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have ha := inv_pos.mpr hm
  by_cases hh : mass f ≤ (m : ℝ)⁻¹
  · have hh' := pow_le_pow_left₀ (show 0 ≤ mass f by unfold mass; positivity) hh 3
    have hg : 0 ≤ grad f := by unfold grad; positivity
    linarith [show 0 ≤ ((m : ℝ)⁻¹)^3 by positivity]
  have hu := lt_of_not_ge hh
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hx' : mass f ≤ f x := by
    calc
      _ ≤ ∑ z, f z * f x := Finset.sum_le_sum fun z hz => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_left (hx z hz) (hf z)
      _ = _ := by rw [← Finset.sum_mul,hn,one_mul]
  have hy' : f y ≤ (m : ℝ)⁻¹ := by
    have h : (∑ _ : ZMod m, f y) ≤ ∑ z, f z := Finset.sum_le_sum hy
    rw [hn,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at h
    rw [← one_div, le_div_iff₀ hm,mul_comm]
    exact h
  have hs := pow_le_pow_left₀ (hf y) hy' 2
  have ht := pow_le_pow_left₀ (ha.trans hu).le hx' 2
  have hw := pow_le_pow_left₀ ha.le hu.le 2
  apply cube_estimate ha.le (ha.trans hu)
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hw) (sub_le_sub ht hs) 2).trans
    (variation_sq f x y (hs.trans (hw.trans ht)))

end LiouvilleProblem.Tensor.CycleEnergy
