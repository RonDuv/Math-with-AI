import Tensor.Law
import Tensor.Words

/-! Finite expectations and uniform tables. -/
open scoped BigOperators
open LiouvilleProblem.RankTest
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Law
open Classical

variable {X Y : Type} (p : Law X) {f g : X → ℝ} {a : ℝ}

theorem E_const (a : ℝ) : p.E (fun _ => a) = a := (p.has_const a).eq

theorem E_eq_sum [Fintype X] (f : X → ℝ) :
    p.E f = ∑ x, p.wt x * f x := tsum_fintype _

theorem sum_one [Fintype X] : ∑ x, p.wt x = 1 := by
  exact (hasSum_fintype p.wt).unique p.hs

theorem E_le [Finite X] (h : ∀ x, f x ≤ g x) : p.E f ≤ p.E g :=
  (p.has_finite f).le (p.has_finite g) h

theorem E_add [Finite X] (f g : X → ℝ) : p.E (fun x => f x + g x) = p.E f + p.E g :=
  ((p.has_finite f).add (p.has_finite g)).eq

theorem E_mul [Finite X] (f : X → ℝ) (a : ℝ) : p.E (fun x => a * f x) = a * p.E f :=
  ((p.has_finite f).mul a).eq

theorem E_sum [Finite X] {I : Type} (s : Finset I) (f : I → X → ℝ) :
    p.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, p.E (f i) :=
  (Has.sum s (fun i _ => p.has_finite (f i))).eq

theorem iid_E_avg [Fintype X] (n : ℕ) (f : (Fin n → X) → ℝ) :
    (p.iid n).E f = avg p.wt n f := (p.iid n).E_eq_sum _

theorem exists_ge_E [Fintype X] [Nonempty X] (f : X → ℝ) : ∃ x, p.E f ≤ f x := by
  obtain ⟨x,_,h⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨x, (p.has_finite f).le (p.has_const _) (fun y => h y (Finset.mem_univ y))⟩

def uniform (X : Type) [Finite X] [Nonempty X] : Law X where
  wt := fun _ => (Nat.card X : ℝ)⁻¹
  nn := fun _ => by positivity
  hs := by
    let _ := Fintype.ofFinite X
    have hx : 0 < Fintype.card X := Fintype.card_pos
    apply (hasSum_fintype _).summable.hasSum_iff.mpr
    rw [tsum_fintype]
    simp [Nat.card_eq_fintype_card,hx.ne']

theorem uniform_flag [Finite X] [Nonempty X] (P : X → Prop) :
    (uniform X).E (fun x => flag (P x)) = (Nat.card {x // P x} : ℝ) / Nat.card X := by
  let _ := Fintype.ofFinite X
  rw [E_eq_sum]
  simp only [flag, uniform, ← Finset.mul_sum, Finset.sum_boole, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype, div_eq_inv_mul]

theorem uniform_flag_le [Finite X] [Nonempty X] (P : X → Prop) {m : ℕ}
    (hm : 0 < m) (h : Nat.card {x // P x} * m ≤ Nat.card X) :
    (uniform X).E (fun x => flag (P x)) ≤ 1 / (m : ℝ) := by
  have hx : 0 < Nat.card X := Nat.card_pos
  rw [uniform_flag, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem flag_eq [Finite X] [Nonempty X] (x : X) :
    (uniform X).E (fun z => flag (z = x)) = 1/(Nat.card X : ℝ) := by
  rw [uniform_flag]
  simp

/-- Integrate the product of a function of the first variable and a function
of the second. -/
theorem Has.prod {p : Law X} {q : Law Y} {g : Y → ℝ} {b : ℝ}
    (hf : p.Has f a) (hg : q.Has g b)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ y, 0 ≤ g y) :
    (p.both q).Has (fun z => f z.1 * g z.2) (a*b) := by
  rw [mul_comm a b]
  exact has_both (fun z => mul_nonneg (hn _) (hm _)) (fun x => hg.mul (f x))
    ((hf.mul b).congr (fun x => mul_comm _ _))

end LiouvilleProblem.Tensor.Law
