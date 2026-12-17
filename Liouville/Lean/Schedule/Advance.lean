import Schedule.Rates
import Schedule.Lengths
import Schedule.Capacity

/-! Extend a chosen finite schedule by one test and one padding category. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Schedule
open RankTest

variable {ε : ℝ} {i : ℕ}

def scale (n k : ℕ) (δ : ℝ) := k * (100 / δ^3) / n

theorem scale_rat {δ : ℝ} (n k : ℕ) (hd : RatReal δ) : RatReal (scale n k δ) :=
  RatReal.div ((RatReal.of_nat _).mul
    (RatReal.div ⟨100,by norm_num⟩ (hd.pow 3))) (RatReal.of_nat _)

theorem nextRate_rat {δ : ℝ} (L : ℕ) (hd : RatReal δ) : RatReal (nextRate δ L) :=
  RatReal.div ⟨1,by norm_num⟩ ((hd.pow 2).mul (RatReal.of_nat _))

theorem advance (sep : Separated) (tor : HasTori) (hε : 0 < ε) (hr : RatReal ε)
    (x : Stage ε i) : Nonempty (Step x) := by
  obtain ⟨g⟩ := hasGoodTest sep (i+1+10) x.D (by omega) x.dim_pos
  let δ := delta (i+1)
  have hd : 0 < δ := delta_p _
  have hδ : δ ≤ 1/2 := delta_u _
  have hd1 : δ ≤ 1 := by linarith
  obtain ⟨τ⟩ := tor (δ/4) (by positivity)
  let A := testAlphabet g.t (Fin (g.j+1))
  let B := padAlphabet τ
  let ℓ := tip A x.pad.ℓ x.N
  let ℓ' := tip B ℓ x.N
  let L : ℝ := g.t.L
  let n := dim x.t
  let C := (g.t.L+1+(i+1+10))+1
  have hL : 0 < L := by unfold L; exact_mod_cast g.t.posL
  have hn : 0 < n := dim_pos _
  have hk := g.pos_k
  have hs : 0 < scale n g.k δ := by unfold scale; positivity
  have hq : 0 < nextRate δ L := by unfold nextRate; positivity
  have hN : 0 < x.N := lt_of_lt_of_le (Nat.succ_pos _) x.min
  obtain ⟨ζ,hζ,h⟩ := tiny_possible hε x.pad.pos hd hL ℓ ℓ' (dim g.t) i C
  obtain ⟨m,hm,b,hb,hbζ,hscale,hA,hB⟩ := two_lengths A B hε hr hs
    (scale_rat n g.k (delta_rat _)) hq (nextRate_rat g.t.L (delta_rat _)) hζ x.N
  have he : b * (n:ℝ) * m^3 = g.k * (100 / δ^3) := by
    rw [mul_right_comm, hscale, scale, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨z,hz,hzo,hzg,hzγ,hzℓ⟩ := tile A x.pad.ℓ x.N hN hb hA
  obtain ⟨w,hw,hwo,hwg,hwγ,hwℓ⟩ := tile B ℓ x.N hN (mul_pos hb hq) hB
  have H := h b hb hbζ
  have hlong : 10 ≤ δ^2*L := g.long
  have hslow : 0 < nextSlow δ L b := by unfold nextSlow; positivity
  obtain ⟨hspd,hf,hfu⟩ := rate_times hb hd hδ hL
  have hp : 0 ≤ z.η := by unfold Tile.η; rw [hzγ]; positivity
  have ht : z.η ≤ 1/L := by rw [Tile.η,hzℓ,hzγ]; exact H.test
  obtain ⟨hβ,hsp,hl,htail⟩ := effective hb hd hδ hL hlong hp ht

  have hzcl : z.clean = (1-z.η)*b := by rw [Tile.clean,hzγ]
  obtain ⟨D,hD,hcap,hdim⟩ := capacity hb H.le hd hd1 hk H.cut hβ he
  have hxD := x.dim_pos
  obtain ⟨y,hyt,hyp,hyD,hys,hyc,hgrow⟩ :=
    pack (i+1) g.t τ w hw _ hslow (by rw [hwγ]; exact hspd)
      (by rw [Tile.η,hwℓ,hwγ]; exact H.pad) (by rw [hwγ]; exact H.size)
      (x.D * (n * m^3)) (x.cost + z.cost + w.cost) x.N (by positivity)
  refine ⟨{
    y := y
    m := m
    j := g.j
    m_pos := hm
    old := hyD
    z := z
    named := by rw [hyt]; exact hz
    grow := hgrow
    cost := by rw [hyp]; exact hyc
    start := hzo.ge
    follow := by rw [hyp,hwo,hzℓ]
    far1 := hzg.ge
    far2 := by rw [hyp,hwg]
    shrink1 := by rw [hzγ]; exact H.dec
    shrink2 := by
      rw [hyp,hwγ,hzγ,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (rate_le hlong) hb.le
    fast := nextFast δ L b
    fast_ge := by rw [hys]; exact hf
    fast_small := H.fast
    collisions := by
      rw [hzγ,← delta_step]
      exact collisions hb hd hd1 hk hn hm x.size he
    pos := by rw [hzcl]; exact lt_of_lt_of_le (half_pos hb) hβ
    speed := by rw [hzγ,hys,hzcl]; exact hsp
    loss := by rw [hzγ,hys,hzcl]; exact hl
    tail := by rw [hyt,hzcl,hys]; exact htail
    small := by rw [hyD,hyt]; exact rank_small hd hL g.small he
    future := by rw [hyp,hwγ]; exact hfu
    budget := by
      rw [hyt,hzcl]
      refine ⟨g.k,D,hk,hD,g.many,hcap,?_,?_⟩
      · exact g.indices.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right zero_le_one) hd.le)
      · rw [Nat.add_assoc]
        exact hdim
  }⟩

end LiouvilleProblem.Tensor.Schedule
