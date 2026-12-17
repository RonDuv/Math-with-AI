import Tensor.Stop

/-! Elementary expectations for discrete probability laws. All uses of infinite
series require a proof of summability. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

variable {X Y : Type}

structure Law (X : Type) where
  wt : X → ℝ
  nn : ∀ x, 0 ≤ wt x
  hs : HasSum wt 1

namespace Law
variable (p : Law X) (q : Law Y)

def E (f : X → ℝ) := ∑' x, p.wt x * f x

def Has (f : X → ℝ) (a : ℝ) : Prop := HasSum (fun x => p.wt x * f x) a

def iid (n : ℕ) : Law (Fin n → X) where
  wt := fun x => ∏ i, p.wt (x i)
  nn := fun x => Finset.prod_nonneg fun i _ => p.nn _
  hs := by simpa using hs_power_tuple n _ _ p.nn p.hs

def both : Law (X × Y) where
  wt := fun z => p.wt z.1 * q.wt z.2
  nn := fun z => mul_nonneg (p.nn _) (q.nn _)
  hs := by simpa using hs_mul p.nn q.nn p.hs q.hs

theorem has_const (a : ℝ) : p.Has (fun _ => a) a := by
  simpa only [Has,one_mul] using p.hs.mul_right a

theorem has_le_const {f : X → ℝ} {a : ℝ} (hn : ∀ x, 0 ≤ f x) (hf : ∀ x, f x ≤ a) :
    p.Has f (p.E f) :=
  ((p.hs.mul_right a).summable.of_nonneg_of_le
      (fun x => mul_nonneg (p.nn x) (hn x)) (fun x => mul_le_mul_of_nonneg_left (hf x) (p.nn x))).hasSum

theorem has_finite [Finite X] (f : X → ℝ) : p.Has f (p.E f) := by
  let _ := Fintype.ofFinite X
  exact (hasSum_fintype _).summable.hasSum

variable {p q} {f g : X → ℝ} {a b : ℝ}

theorem Has.eq (h : p.Has f a) : p.E f = a := HasSum.tsum_eq h

theorem Has.congr (h : p.Has f a) (he : ∀ x, g x = f x) : p.Has g a :=
  HasSum.congr_fun h (fun x => congrArg (p.wt x * ·) (he x))

theorem Has.add (h : p.Has f a) (k : p.Has g b) : p.Has (fun x => f x + g x) (a+b) :=
  (HasSum.add h k).congr_fun fun _ => mul_add _ _ _

theorem Has.sub (h : p.Has f a) (k : p.Has g b) : p.Has (fun x => f x - g x) (a-b) :=
  (HasSum.sub h k).congr_fun fun _ => mul_sub _ _ _

theorem Has.mul (h : p.Has f a) (b : ℝ) : p.Has (fun x => b * f x) (b*a) :=
  (HasSum.mul_left b h).congr_fun fun _ => mul_left_comm _ _ _

theorem Has.nonneg (h : p.Has f a) (hn : ∀ x, 0 ≤ f x) : 0 ≤ a :=
  HasSum.nonneg (fun i => mul_nonneg (p.nn i) (hn i)) h

theorem Has.le (h : p.Has f a) (k : p.Has g b) (hle : ∀ x, f x ≤ g x) : a ≤ b :=
  hasSum_le (fun i => mul_le_mul_of_nonneg_left (hle i) (p.nn i)) h k

theorem Has.dominate (k : p.Has g b) (hn : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) :
    p.Has f (p.E f) :=
  ((HasSum.summable k).of_nonneg_of_le
    (fun i => mul_nonneg (p.nn i) (hn i))
    (fun i => mul_le_mul_of_nonneg_left (hle i) (p.nn i))).hasSum

theorem has_both {F : X × Y → ℝ} (hn : ∀ z, 0 ≤ F z)
    (h : ∀ x, q.Has (fun y => F (x,y)) (f x)) (hf : p.Has f a) : (p.both q).Has F a := by
  refine hs_pair (fun z => mul_nonneg ((p.both q).nn z) (hn z)) ?_ hf
  intro x
  apply (HasSum.mul_left (p.wt x) (h x)).congr_fun
  intro y
  exact mul_assoc _ _ _

theorem Has.left (h : p.Has f a) (q : Law Y) (hn : ∀ x, 0 ≤ f x) :
    (p.both q).Has (fun z => f z.1) a :=
  has_both (fun z => hn z.1) (fun x => q.has_const (f x)) h

theorem Has.right (h : p.Has f a) (q : Law Y) (hn : ∀ x, 0 ≤ f x) :
    (q.both p).Has (fun z => f z.2) a :=
  has_both (fun z => hn z.2) (fun _ => h) (q.has_const a)

theorem Has.swap {F : X × Y → ℝ} (h : (p.both q).Has F a) :
    (q.both p).Has (fun z => F (z.2,z.1)) a := by
  have hh := (Equiv.prodComm Y X).hasSum_iff.mpr (show HasSum _ a from h)
  apply hh.congr_fun
  intro z
  cases z; simp [both, mul_comm]

theorem Has.sum {I : Type} (s : Finset I) {F : I → X → ℝ} {b : I → ℝ}
    (h : ∀ i ∈ s, p.Has (F i) (b i)) :
    p.Has (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using p.has_const 0
  | @insert i s hi ih =>
    simpa [hi] using (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem Has.coordinate (h : p.Has f a) (hn : ∀ x, 0 ≤ f x) {n : ℕ} (i : Fin n) :
    (p.iid n).Has (fun x => f (x i)) a := by
  classical
  let F : Fin n → X → ℝ := fun j x => p.wt x * if j = i then f x else 1
  let b : Fin n → ℝ := fun j => if j = i then a else 1
  have hF (j : Fin n) : HasSum (F j) (b j) := by
    by_cases he : j = i
    · subst j
      simpa [F, b, Has] using h
    · simpa [F,b,he] using p.hs
  have hnF (j : Fin n) (x : X) : 0 ≤ F j x := by
    unfold F
    refine mul_nonneg (p.nn x) ?_
    split
    · exact hn _
    · exact zero_le_one
  have ht := hs_tuple n F b hnF hF
  have hb : ∏ j, b j = a := by simp [b]
  rw [hb] at ht
  apply ht.congr_fun
  intro z
  simp only [F, iid, Finset.prod_mul_distrib]
  simp

theorem Has.sum_iid (h : p.Has f a) (hn : ∀ x, 0 ≤ f x) (n : ℕ) :
    (p.iid n).Has (fun x => ∑ i, f (x i)) (n * a) := by
  simpa using Has.sum (p := p.iid n) (Finset.univ : Finset (Fin n)) (F := fun i x => f (x i))
    (b := fun _ => a) (fun i _ => h.coordinate hn i)

end Law

namespace Rates
variable (r : Rates X)

def stopped {s : ℝ} (hs : 0 < s) : Law (List X) :=
  ⟨r.stop s, r.stop_nn hs, r.hs_stop hs⟩

def normal (h : 0 < r.total) : Law X where
  wt := fun x => r.wt x / r.total
  nn := fun x => div_nonneg (r.nn x) h.le
  hs := by simpa [h.ne'] using r.hs.div_const r.total

end Rates
end LiouvilleProblem.Tensor
