import Problem
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent copies give a superpolynomial lower bound.
Words are read in chronological order, so evaluation reverses products. -/

set_option autoImplicit false
open scoped Classical
open Finset

namespace SlowGrowth
namespace Branch

private theorem linear_lt_power (a b : ℕ) : ∃ n : ℕ, a + b*n < 2^n := by
  have hs (m : ℕ) : (m+4)^2 ≤ 2^(m+4) := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show m+1+4 = m+4+1 by omega, pow_succ (2:ℕ) (m+4)]
      calc
        _ ≤ (m+4+1)^2 + (m^2+6*m+7) := Nat.le_add_right ..
        _ = (m+4)^2*2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right 2 ih
  exact ⟨a+b+4, lt_of_lt_of_le (by nlinarith) (hs (a+b))⟩

private theorem growth {v : ℕ → ℕ} (R D : ℕ)
    (hv : ∀ n : ℕ, 2^(2^n) ≤ v (R*D^n)) : NonPolynomial v := by
  intro d C
  obtain ⟨n, hn⟩ := linear_lt_power (C+R*d) (D*d)
  refine ⟨R*D^n, lt_of_lt_of_le ?_ (hv n)⟩
  have hR : R*D^n+1 ≤ 2^(R+D*n) := by
    calc
      _ ≤ R*(D+1)^n+(D+1)^n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ D) _))
          (Nat.one_le_pow _ _ (Nat.succ_pos D))
      _ = (R+1)*(D+1)^n := by ring
      _ ≤ 2^R*(2^D)^n := Nat.mul_le_mul R.lt_two_pow_self (Nat.pow_le_pow_left D.lt_two_pow_self _)
      _ = _ := by rw [pow_add, pow_mul]
  refine lt_of_le_of_lt (Nat.mul_le_mul C.lt_two_pow_self.le (Nat.pow_le_pow_left hR d)) ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  rwa [show C + (R+D*n)*d = C+R*d+D*d*n by ring]

variable {A M : Type} [Group M]

/-- A certificate for a product of conjugates with a chosen cost budget.
Each factor pays for the conjugating word and one copy of K. -/
private inductive Cost (ev : List A → M) (K : M) : ℕ → M → Prop where
  | unit (n : ℕ) : Cost ev K n 1
  | factor (n : ℕ) (w : List A) (h : w.length + 1 ≤ n) :
      Cost ev K n (ev w * K * (ev w)⁻¹)
  | prod {n m : ℕ} {x y : M} :
      Cost ev K n x → Cost ev K m y → Cost ev K (n+m) (x*y)

private theorem represented (ev : List A → M) (nil : ev [] = 1)
    (app : ∀ u w, ev (u ++ w) = ev w * ev u)
    (rev : ∀ w, ev w.reverse = (ev w)⁻¹)
    (K : M) (u : List A) (hu : ev u = K)
    {n : ℕ} {x : M} (hx : Cost ev K n x) :
    ∃ w : List A, w.length ≤ (u.length+2)*n ∧ ev w = x := by
  induction hx with
  | unit n => exact ⟨[], Nat.zero_le _, nil⟩
  | factor n w hw =>
    refine ⟨w.reverse ++ u ++ w, ?_, ?_⟩
    · simp only [List.length_append, List.length_reverse]
      nlinarith [Nat.mul_le_mul_left (u.length+2) hw]
    · simp only [app, rev, hu, mul_assoc]
  | @prod n m x y _ _ ih₁ ih₂ =>
    obtain ⟨w, hw, ew⟩ := ih₁
    obtain ⟨z, hz, ez⟩ := ih₂
    refine ⟨z ++ w, ?_, ?_⟩
    · rw [List.length_append, Nat.mul_add, Nat.add_comm z.length]
      exact Nat.add_le_add hw hz
    · rw [app, ew, ez]

private theorem insert_cost (ev : List A → M)
    (app : ∀ u w, ev (u ++ w) = ev w * ev u)
    (i : M → M) (mul : ∀ x y, i (x*y) = i x * i y)
    (K : M) (u w : List A)
    (iso : i K = ((ev u * K * (ev u)⁻¹) * (ev w * K * (ev w)⁻¹)) ^ 2)
    (C D : ℕ) (hD : u.length + w.length + C + 1 ≤ D)
    (lift : ∀ a : List A, ∃ z : List A,
        z.length ≤ C * a.length ∧ ∀ g : M,
          i (ev a * g * (ev a)⁻¹) = ev z * i g * (ev z)⁻¹)
    {n : ℕ} {x : M} (hx : Cost ev K n x) : Cost ev K (4*D*n) (i x) := by
  induction hx with
  | unit n =>
    have hi : i 1 = 1 := by
      apply mul_left_cancel (a := i 1)
      rw [← mul, one_mul, mul_one]
    rw [hi]
    exact .unit _
  | factor n a ha =>
    obtain ⟨z, hz, hconj⟩ := lift a
    have hf (l : List A) (hl : l.length + C + 1 ≤ D) :
        Cost ev K (D*n) (ev z * (ev l * K * (ev l)⁻¹) * (ev z)⁻¹) := by
      have hc : (l ++ z).length + 1 ≤ D*n := by
        rw [List.length_append]
        nlinarith [Nat.mul_le_mul hl ha]
      have h := Cost.factor (ev := ev) (K := K) _ _ hc
      rw [app, mul_inv_rev] at h
      simpa only [mul_assoc] using h
    have hu := hf u (by omega)
    have hw := hf w (by omega)
    have hh := Cost.prod (Cost.prod hu hw) (Cost.prod hu hw)
    rw [hconj K, iso, show 4*D*n = (D*n+D*n)+(D*n+D*n) by ring]
    simpa [sq, mul_assoc] using hh
  | prod _ _ ih₁ ih₂ =>
    rw [mul, Nat.mul_add]
    exact .prod ih₁ ih₂

private theorem copies (ev : List A → M) (nil : ev [] = 1)
    (ins : Bool → M → M)
    (inj : ∀ x y x' y', ins false x * ins true y =
        ins false x' * ins true y' → x = x' ∧ y = y')
    (K : M) (hne : K ≠ 1) (D : ℕ)
    (hins : ∀ (b : Bool) {n : ℕ} {x : M}, Cost ev K n x → Cost ev K (D*n) (ins b x))
    (j : ℕ) :
    ∃ S : Finset M, S.card = 2^(2^j) ∧ ∀ x ∈ S, Cost ev K ((2*D)^j) x := by
  induction j with
  | zero =>
    refine ⟨{K,1}, by simp [hne], ?_⟩
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]
      have hc := Cost.factor (ev := ev) (K := K) 1 [] (by simp)
      simpa [nil] using hc
    · rw [mem_singleton.mp h]
      exact .unit _
  | succ j ih =>
    obtain ⟨S, hcard, hcost⟩ := ih
    let f : M × M → M := fun p => ins false p.1 * ins true p.2
    have hf : Function.Injective f := by
      intro x y h
      obtain ⟨h₁,h₂⟩ := inj x.1 x.2 y.1 y.2 h
      exact Prod.ext h₁ h₂
    refine ⟨(S ×ˢ S).image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hf, Finset.card_product, hcard,
        pow_succ (2:ℕ) j, pow_mul, sq]
    · intro x hx
      obtain ⟨⟨y,z⟩, hyz, rfl⟩ := mem_image.mp hx
      obtain ⟨hy, hz⟩ := mem_product.mp hyz
      rw [show (2*D)^(j+1) = D*(2*D)^j + D*(2*D)^j by rw [pow_succ]; ring]
      exact .prod (hins false (hcost y hy)) (hins true (hcost z hz))

end Branch

/-- Two disjoint copies of a nonidentity element, together with a bounded
cost for lifting conjugators, exclude every polynomial volume bound. -/
theorem nonPolynomial_of_branch
    {A M : Type} [Group M] {v : ℕ → ℕ}
    (ev : List A → M) (nil : ev [] = 1)
    (app : ∀ u w, ev (u ++ w) = ev w * ev u)
    (rev : ∀ w, ev w.reverse = (ev w)⁻¹)
    (cover : ∀ n : ℕ, ∃ f : Fin (v n) → M, ∀ w : List A,
      w.length ≤ n → ∃ i, f i = ev w)
    (ins : Bool → M → M)
    (mul : ∀ b x y, ins b (x*y) = ins b x * ins b y)
    (inj : ∀ x y x' y', ins false x * ins true y =
        ins false x' * ins true y' → x = x' ∧ y = y')
    (K : M) (hne : K ≠ 1) (showK : ∃ w, ev w = K)
    (isolated : ∀ b, ∃ u w : List A,
      ins b K = ((ev u * K * (ev u)⁻¹) * (ev w * K * (ev w)⁻¹)) ^ 2)
    (lift : ∃ C : ℕ, ∀ b (w : List A), ∃ z : List A,
      z.length ≤ C * w.length ∧ ∀ g : M,
        ins b (ev w * g * (ev w)⁻¹) = ev z * ins b g * (ev z)⁻¹) :
    NonPolynomial v := by
  obtain ⟨C, hlift⟩ := lift
  obtain ⟨uK, huK⟩ := showK
  choose u w hi using isolated
  let D := (u false).length + (u true).length + (w false).length + (w true).length + C + 1
  have hins (b : Bool) {n : ℕ} {x : M} (h : Branch.Cost ev K n x) :
      Branch.Cost ev K (4*D*n) (ins b x) := by
    refine Branch.insert_cost ev app (ins b) (mul b) K (u b) (w b) (hi b) C D ?_ (hlift b) h
    cases b <;> unfold D <;> omega
  apply Branch.growth (uK.length+2) (2*(4*D))
  intro j
  obtain ⟨S, hS, hcost⟩ := Branch.copies ev nil ins inj K hne (4*D) hins j
  obtain ⟨f, hf⟩ := cover ((uK.length+2)*(2*(4*D))^j)
  have hsub : S ⊆ univ.image f := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := Branch.represented ev nil app rev K uK huK (hcost x hx)
    obtain ⟨i, hi⟩ := hf a ha
    exact mem_image.mpr ⟨i, mem_univ _, hi.trans hax⟩
  rw [← hS]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (Finset.card_le_card hsub).trans Finset.card_image_le

end SlowGrowth
