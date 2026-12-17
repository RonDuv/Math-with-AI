import RankTest.Words

/-! Elementary expectations and union bounds for finite words. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Bank
open Classical RankTest

variable {A : Type} [Fintype A]

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num
theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit, hp, h hp]
  · simpa [bit, hp] using bit_nonneg q

theorem bit_or {p q r : Prop} (h : p → q ∨ r) : bit p ≤ bit q + bit r := by
  by_cases hp : p
  · rcases h hp with hq|hr
    · exact (bit_mono (fun _ : p => hq)).trans (le_add_of_nonneg_right (bit_nonneg _))
    · exact (bit_mono (fun _ : p => hr)).trans (le_add_of_nonneg_left (bit_nonneg _))
  · simpa only [bit, ite_eq_right hp] using add_nonneg (bit_nonneg q) (bit_nonneg r)

structure Law (A : Type) [Fintype A] where
  val : A → ℝ
  nonneg : ∀ a, 0 ≤ val a
  norm : ∑ a, val a = 1

namespace Law
variable (P : Law A) (n : ℕ)

def E (f : List A → ℝ) : ℝ := avg P.val n fun x => f (List.ofFn x)
def prob (p : List A → Prop) : ℝ := P.E n fun l => bit (p l)

theorem zero (f : List A → ℝ) : P.E 0 f = f [] := by simp [E, avg]

theorem cons (f : List A → ℝ) : P.E (n+1) f = ∑ a, P.val a * P.E n (fun l => f (a::l)) := by
  simp [E, avg_cons]

theorem add (f g : List A → ℝ) :
    P.E n (fun l => f l + g l) = P.E n f + P.E n g := avg_add _ _ _

theorem mul (c : ℝ) (f : List A → ℝ) :
    P.E n (fun l => c * f l) = c * P.E n f := avg_left _ _ _

theorem const (c : ℝ) : P.E n (fun _ => c) = c := avg_const _ P.norm _ _

theorem mono {f g : List A → ℝ} (h : ∀ l, l.length = n → f l ≤ g l) :
    P.E n f ≤ P.E n g :=
  avg_le _ P.nonneg fun _ => h _ List.length_ofFn

theorem congr {f g : List A → ℝ} (h : ∀ l, l.length = n → f l = g l) :
    P.E n f = P.E n g :=
  le_antisymm (P.mono _ fun l hl => (h l hl).le) (P.mono _ fun l hl => (h l hl).ge)

theorem le {f : List A → ℝ} {c : ℝ} (h : ∀ l, l.length = n → f l ≤ c) : P.E n f ≤ c :=
  (P.mono n (g := fun _ => c) h).trans_eq (P.const _ _)

theorem split (m : ℕ) (f : List A → ℝ) :
    P.E (n+m) f = P.E n (fun l => P.E m (fun k => f (l ++ k))) := by
  rw [E, avg_split]
  have h (x : Fin n → A) (y : Fin m → A) :
      List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
    rw [List.ofFn_add]
    simp
  simp only [E, h]

theorem swap (m : ℕ) (f : List A → List A → ℝ) :
    P.E n (fun l => P.E m (fun k => f l k)) = P.E m (fun k => P.E n (fun l => f l k)) := by
  unfold E avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem prob_le {p q : List A → Prop} (h : ∀ l, l.length = n → p l → q l) :
    P.prob n p ≤ P.prob n q :=
  P.mono n fun l hl => bit_mono (h l hl)

theorem union {p q r : List A → Prop} (h : ∀ l, l.length = n → p l → q l ∨ r l) :
    P.prob n p ≤ P.prob n q + P.prob n r := by
  unfold prob
  rw [← P.add]
  exact P.mono n fun l hl => bit_or (h l hl)

theorem sum {ι : Type} (s : Finset ι) (f : ι → List A → ℝ) :
    P.E n (fun l => ∑ i ∈ s, f i l) = ∑ i ∈ s, P.E n (f i) := by
  exact avg_sum _ _ fun i x => f i (List.ofFn x)

theorem union_finset {ι : Type} (s : Finset ι) {p : List A → Prop} (q : ι → List A → Prop)
    (h : ∀ l, l.length = n → p l → ∃ i ∈ s, q i l) :
    P.prob n p ≤ ∑ i ∈ s, P.prob n (q i) := by
  unfold prob
  rw [← P.sum n s (fun i l => bit (q i l))]
  apply P.mono
  intro l hl
  by_cases hp : p l
  · obtain ⟨i,hi,hq⟩ := h l hl hp
    exact (bit_mono (fun _ : p l => hq)).trans
      (Finset.single_le_sum (f := fun j => bit (q j l)) (fun j _ => bit_nonneg _) hi)
  · rw [bit, ite_eq_right hp]
    exact Finset.sum_nonneg fun _ _ => bit_nonneg _


theorem cons' (f : List A → ℝ) :
    P.E (n+1) f = P.E n (fun l => ∑ a, P.val a * f (a :: l)) := by
  rw [cons, P.sum n Finset.univ (fun a l => P.val a * f (a::l))]
  simp_rw [P.mul]

theorem cut {p : List A → Prop} (q : List A → List A → Prop)
    (h : ∀ l, l.length = n → p l → ∃ a b, l = a ++ b ∧ q a b)
    {c : ℝ}
    (he : ∀ i j, i+j=n → P.E i (fun a => P.prob j (q a)) ≤ c) :
    P.prob n p ≤ (n+1 : ℝ) * c := by
  let R (i : ℕ) (l : List A) := q (l.take i) (l.drop i)
  have hb (i : ℕ) (hi : i ∈ Finset.range (n+1)) : P.prob n (R i) ≤ c := by
    have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    let j := n-i
    have hij : i+j=n := Nat.add_sub_of_le hi'
    rw [← hij, prob, split]
    refine le_trans ?_ (he i j hij)
    apply P.mono
    intro a ha
    apply P.mono
    intro b _
    exact bit_mono (by simp [R, ← ha])
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), P.prob n (R i) := by
      apply P.union_finset
      intro l hl hp
      obtain ⟨a,b,rfl,hab⟩ := h l hl hp
      refine ⟨a.length, ?_, ?_⟩
      · rw [List.length_append] at hl
        rw [Finset.mem_range]
        omega
      · simpa only [R, List.take_left, List.drop_left] using hab
    _ ≤ ∑ _i ∈ Finset.range (n+1), c := Finset.sum_le_sum hb
    _ = _ := by simp

/-- A union over arbitrary contiguous intervals. The failure property may depend
    on the past, with an upper bound uniform in that past. -/
theorem interval {p : List A → Prop} (q : List A → List A → Prop)
    (h : ∀ l, l.length = n → p l → ∃ a b c, l = a ++ b ++ c ∧ q a b)
    {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ a j, j ≤ n → P.prob j (q a) ≤ r) :
    P.prob n p ≤ (n+1 : ℝ)^2 * r := by
  rw [sq, mul_assoc]
  let bad (u : List A) := ∃ a b, u = a ++ b ∧ q a b
  apply P.cut n (fun a _ => bad a)
  · intro l hl hp
    obtain ⟨a,b,c,hl',he⟩ := h l hl hp
    exact ⟨a++b,c,hl',a,b,rfl,he⟩
  · intro i j hij
    unfold prob
    simp_rw [P.const]
    change P.prob i bad ≤ _
    refine (P.cut i q (fun _ _ ht => ht) (c := r) ?_).trans ?_
    · intro u v huv
      exact P.le _ fun a _ => hb a v (by omega)
    · apply mul_le_mul_of_nonneg_right _ hr
      gcongr
      omega

end Law
end LiouvilleProblem.Bank
