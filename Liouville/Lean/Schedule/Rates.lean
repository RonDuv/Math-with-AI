import Schedule.Basics

/-! The two time scales of one step, expressed as stop rates. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Schedule

variable {ε a δ L b η : ℝ}

def nextRate (δ L : ℝ) := 1/(δ^2*L)
def nextSlow (δ L b : ℝ) := b/(δ*L)
def nextFast (δ L b : ℝ) := b/(δ^3*L)

structure Tiny (ε a δ L : ℝ) (ℓ ℓ' n i C : ℕ) (b : ℝ) : Prop where
  le : b ≤ 1
  dec : b ≤ a/2
  cut : b * C ≤ 1
  test : 4*ε*ℓ*b ≤ 1/L
  pad : 4*ε*ℓ'*(b*nextRate δ L) ≤ δ/4
  size : (b*nextRate δ L)*n ≤ 2
  fast : nextFast δ L b * ((i:ℝ)+1) ≤ 1

private theorem room {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    ∃ ζ, 0 < ζ ∧ ∀ b : ℝ, 0 < b → b ≤ ζ → b*x ≤ y := by
  refine ⟨y/(x+1), by positivity, fun b hb hb' => ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hb.le).trans
    ((le_div_iff₀ (by positivity)).mp hb')

theorem tiny_possible (hε : 0 < ε) (ha : 0 < a) (hd : 0 < δ) (hl : 0 < L)
    (ℓ ℓ' n i C : ℕ) :
    ∃ ζ, 0 < ζ ∧ ∀ b, 0 < b → b ≤ ζ → Tiny ε a δ L ℓ ℓ' n i C b := by
  have hp : 0 < nextRate δ L := by unfold nextRate; positivity
  obtain ⟨r,hr,rr⟩ := room (Nat.cast_nonneg (α:=ℝ) C) zero_lt_one
  obtain ⟨s,hs,ss⟩ := room (by positivity : 0 ≤ 4*ε*ℓ) (by positivity : 0 < 1/L)
  obtain ⟨t,ht,tt⟩ := room (by positivity : 0 ≤ 4*ε*ℓ'*nextRate δ L) (by positivity : 0 < δ/4)
  obtain ⟨u,hu,uu⟩ := room (by positivity : 0 ≤ nextRate δ L*n) (by norm_num : (0:ℝ) < 2)
  obtain ⟨v,hv,vv⟩ := room (by positivity : 0 ≤ ((i:ℝ)+1)/(δ^3*L)) zero_lt_one
  refine ⟨min 1 (min (a/2) (min r (min s (min t (min u v))))), by positivity, ?_⟩
  intro b hb hh
  simp only [le_min_iff] at hh
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hh
  refine ⟨h1,h2,rr _ hb h3, ?_, ?_, ?_, ?_⟩
  · rw [mul_comm]; exact ss _ hb h4
  · exact le_trans (by exact (show 4*ε*ℓ'*(b*nextRate δ L) = b*(4*ε*ℓ'*nextRate δ L) by ring).le)
      (tt _ hb h5)
  · rw [mul_assoc]; exact uu _ hb h6
  · rw [nextFast,div_mul_eq_mul_div,mul_div_assoc]; exact vv _ hb h7


theorem rate_le (hl : 10 ≤ δ^2*L) :
    nextRate δ L ≤ 1/2 := by
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem rate_times (hb : 0 < b) (hd : 0 < δ) (hδ : δ ≤ 1/2) (hL : 0 < L) :
    nextSlow δ L b ≤ b*nextRate δ L/2 ∧
    nextSlow δ L b ≤ nextFast δ L b ∧
    2*(b*nextRate δ L)/nextFast δ L b ≤ 2*δ := by
  unfold nextSlow nextRate nextFast
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    nlinarith
  · exact le_of_eq (by field_simp)

theorem effective (hb : 0 < b) (hd : 0 < δ) (hδ : δ ≤ 1/2) (hL : 0 < L)
    (hl : 10 ≤ δ^2*L) (hp : 0 ≤ η) (he : η ≤ 1/L) :
    b/2 ≤ (1-η)*b ∧ b ≤ nextSlow δ L b + (1-η)*b ∧
    (b - (1-η)*b) / nextSlow δ L b ≤ δ ∧
    2*(1/L)*((1-η)*b/nextSlow δ L b) ≤ 2*δ := by
  have hL' : 2 ≤ L := by
    have : δ^2 ≤ 1 := by nlinarith
    linarith [mul_le_of_le_one_left hL.le this]
  have hc : η ≤ 1/2 := he.trans (one_div_le_one_div_of_le (by norm_num) hL')
  have hs : 0 < nextSlow δ L b := by unfold nextSlow; positivity
  have h₁ : b - (1-η)*b ≤ δ * nextSlow δ L b := by
    rw [show b-(1-η)*b=η*b by ring]
    have h := mul_le_mul_of_nonneg_right he hb.le
    exact h.trans_eq (by unfold nextSlow; field_simp)
  refine ⟨by nlinarith, ?_, (div_le_iff₀ hs).mpr h₁, ?_⟩
  · linarith [mul_le_of_le_one_left hs.le (by linarith : δ ≤ 1)]
  · calc
      _ ≤ 2*(1/L)*(b/nextSlow δ L b) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_of_le_one_left hb.le (by linarith)) hs.le)
          (by positivity)
      _ = _ := by unfold nextSlow; field_simp

end LiouvilleProblem.Tensor.Schedule
