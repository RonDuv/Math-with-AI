import Tensor.Clean
import Tensor.Test
import Tensor.Padding

/-! The unoriented alphabets and their two possible orientations. -/
open scoped BigOperators
open LiouvilleProblem.RankTest
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical

theorem uniform_pos {J : Type} [Finite J] [Nonempty J] (j : J) : 0 < (Law.uniform J).wt j := by
  have h : 0 < Nat.card J := Nat.card_pos
  change 0 < (Nat.card J : ℝ)⁻¹
  positivity

theorem uniform_rat {J : Type} [Finite J] [Nonempty J] (j : J) :
    ∃ a : ℚ, (a:ℝ) = (Law.uniform J).wt j := by
  exact ⟨(Nat.card J : ℚ)⁻¹, by simp [Law.uniform]⟩

def padAlphabet {δ : ℝ} (τ : Torus δ) : Alphabet where
  A := τ.A
  P := (Law.uniform τ.A).wt
  Q := (Law.uniform τ.A).wt
  posP := uniform_pos
  posQ := uniform_pos
  normP := (Law.uniform τ.A).sum_one
  normQ := (Law.uniform τ.A).sum_one
  ratP := uniform_rat
  ratQ := uniform_rat
  leP := fun a => by linarith [uniform_pos a]
  leQ := fun a => by linarith [uniform_pos a]

def testAlphabet (t : Test) (J : Type) [Fintype J] [Nonempty J] : Alphabet where
  A := t.A × J
  P := ((lawP t).both (Law.uniform J)).wt
  Q := ((lawQ t).both (Law.uniform J)).wt
  posP := fun z => mul_pos (t.posP _) (uniform_pos z.2)
  posQ := fun z => mul_pos (t.posQ _) (uniform_pos z.2)
  normP := Law.sum_one _
  normQ := Law.sum_one _
  ratP := by
    rintro ⟨x,j⟩
    obtain ⟨a,ha⟩ := t.ratP x
    obtain ⟨b,hb⟩ := uniform_rat j
    exact ⟨a*b, by rw [Rat.cast_mul,ha,hb]; rfl⟩
  ratQ := by
    rintro ⟨x,j⟩
    obtain ⟨a,ha⟩ := t.ratQ x
    obtain ⟨b,hb⟩ := uniform_rat j
    exact ⟨a*b, by rw [Rat.cast_mul,ha,hb]; rfl⟩
  leP := by
    rintro ⟨x,j⟩
    exact (mul_le_mul_of_nonneg_right (t.leP x) (uniform_pos j).le).trans_eq (mul_assoc _ _ _)
  leQ := by
    rintro ⟨x,j⟩
    exact (mul_le_mul_of_nonneg_right (t.leQ x) (uniform_pos j).le).trans_eq (mul_assoc _ _ _)

abbrev Key (B : Alphabet) := B.A × Bool

def key {C : ℕ → Alphabet} {c : ℕ} {B : Alphabet} (h : C c = B) (z : Key B) : Letter C := by
  subst B
  exact ⟨c,z⟩

variable {C : ℕ → Alphabet} {B : Alphabet} {c : ℕ}

@[simp] theorem key_category (h : C c = B) (z : Key B) : (key h z).1 = c := by
  subst B
  rfl

theorem key_inj (h : C c = B) : Function.Injective (key h) := by
  subst B
  intro x y hxy
  exact eq_of_heq (Sigma.mk.inj hxy).2

theorem key_exists (h : C c = B) (a : Letter C) (ha : a.1 = c) : ∃ z, key h z = a := by
  subst B
  rcases a with ⟨j,z⟩
  change j = c at ha
  subst j
  exact ⟨z,rfl⟩

theorem key_reverse (h : C c = B) (z : Key B) :
    reverse (key h z) = key h (z.1,!z.2) := by
  subst B
  rfl

theorem high_decompose {u : List (Letter C)} {a : Letter C} (hu : high c u = [a]) :
    ∃ l r, u = l ++ a::r ∧ high c l = [] ∧ high c r = [] := by
  induction u with
  | nil => simp [high] at hu
  | cons b u ih =>
    by_cases hb : c ≤ b.1
    · simp [high,hb] at hu
      exact ⟨[],u,by simp [hu.1],rfl,by simpa [high] using hu.2⟩
    · have hv : high c u = [a] := by simpa [high,hb] using hu
      obtain ⟨l,r,he,hl,hr⟩ := ih hv
      exact ⟨b::l,r,by simp [he],by simpa [high,hb] using hl,hr⟩

variable {X : Type} {read : X → List (Letter C)} {r : Rates X} {γ η : ℕ → ℝ}

def fromTrace (p : ∀ A : Alphabet, A.A → ℝ)
    (tr : Trace C γ η (fun i => p (C i)) read r)
    (h : C c = B) (q : Law (Key B))
    (hp : ∀ z, q.wt z = p B z.1/2) (hq : ∀ z, 0 < q.wt z)
    (hβ : 0 < (1-η c)*γ c) : Cut r read c q ((1-η c)*γ c) where
  enc := key h
  inj := key_inj h
  category := key_category h
  pos := hβ
  full := hq
  available := by
    intro z
    subst B
    rw [hp, ← mul_div_assoc]
    exact tr.simple c z.1 z.2

def testLaw {t : Test} (J : Type) [Fintype J] [Nonempty J] (p : Law t.A) :=
  (p.both (Law.uniform J)).both (Law.uniform Bool)

variable {J : Type} [Fintype J] [Nonempty J] {t : Test}

theorem testLaw_weight (p : Law t.A) (z : (t.A × J) × Bool) :
    (testLaw (t := t) J p).wt z = (p.both (Law.uniform J)).wt z.1 / 2 := by
  change _ * (Law.uniform Bool).wt z.2 = _
  rw [show (Law.uniform Bool).wt z.2 = 2⁻¹ by simp [Law.uniform], div_eq_mul_inv]

theorem testLaw_code (p : Law t.A) :
    (testLaw (t := t) J p).Tracks (fun z => z.1.1) p :=
  (Law.both_fst _ _).comp (Law.both_fst _ _)

theorem testLaw_index (p : Law t.A) :
    (testLaw (t := t) J p).Tracks (fun z => z.1.2) (Law.uniform J) :=
  (Law.both_fst _ _).comp (Law.both_snd _ _)

theorem testLaw_pos (p : Law t.A) (hp : ∀ a, 0 < p.wt a) :
    ∀ z, 0 < (testLaw (t := t) J p).wt z :=
  fun z => mul_pos (mul_pos (hp _) (uniform_pos z.1.2)) (uniform_pos z.2)

theorem padLaw_weight {δ : ℝ} (τ : Torus δ) (z : τ.A × Bool) :
    (Law.uniform (τ.A × Bool)).wt z = (Law.uniform τ.A).wt z.1 / 2 := by
  simp [Law.uniform,mul_comm,div_eq_mul_inv]

end LiouvilleProblem.Tensor
