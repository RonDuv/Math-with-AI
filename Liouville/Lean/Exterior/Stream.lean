module

public import Exterior.Tape
public import Exterior.Rows

/-! # A stream of ordinary steps and random window samples -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
noncomputable section

variable {A U k ι E : Type} [Field k] {W : ℕ}

abbrev Activity (A k ι : Type) [Field k] (W : ℕ) := A ⊕ ↥(window k ι W)

def active (l : List (A ⊕ U)) : List A := l.filterMap Sum.getLeft?
def countA (l : List (A ⊕ U)) : ℕ := (active l).length

@[simp] theorem active_nil : active ([] : List (A ⊕ U)) = [] := rfl
@[simp] theorem active_left (a : A) (l : List (A ⊕ U)) :
    active (.inl a :: l) = a :: active l := rfl
@[simp] theorem active_right (u : U) (l : List (A ⊕ U)) :
    active (.inr u :: l) = active l := rfl
@[simp] theorem active_append (x y : List (A ⊕ U)) :
    active (x++y) = active x ++ active y := List.filterMap_append

@[simp] theorem count_nil : countA ([] : List (A ⊕ U)) = 0 := rfl
@[simp] theorem count_left (a : A) (l : List (A ⊕ U)) :
    countA (.inl a :: l) = countA l + 1 := rfl
@[simp] theorem count_right (u : U) (l : List (A ⊕ U)) :
    countA (.inr u :: l) = countA l := rfl
@[simp] theorem count_append (x y : List (A ⊕ U)) :
    countA (x++y) = countA x + countA y := by simp [countA]

theorem count_le_length (l : List (A ⊕ U)) :
    countA l ≤ l.length := List.length_filterMap_le _ _

variable (E) [Field E] [Algebra E k]

/-- The same set of polynomial vectors, viewed over the small field. -/
def win (k ι : Type) [Field k] [Algebra E k] (W : ℕ) : Submodule E (ι → k[X]) :=
  (window k ι W).restrictScalars E

theorem rank_restrict (V : Submodule k (ι → k[X])) :
    finrank E (V.restrictScalars E) = finrank E k * finrank k V :=
  (finrank_mul_finrank E k V).symm

theorem win_mono {B M : ℕ} (h : B ≤ M) : win E k ι B ≤ win E k ι M :=
  Submodule.restrictScalars_mono E (window_mono h)

variable [Fintype ι]

instance finite_win [Module.Finite E k] (W : ℕ) : Module.Finite E (win E k ι W) := by
  have h : Module.Finite E (window k ι W) := Module.Finite.trans k _
  exact h

theorem rank_win (k ι : Type) [Field k] [Algebra E k] [Fintype ι] (W : ℕ) :
    finrank E (win E k ι W) = finrank E k * Fintype.card ι * W := by
  rw [win, rank_restrict, rank_window, mul_assoc]

variable [DecidableEq ι]

def polyF (g : Matrix ι ι k[X]) : Module.End E (ι → k[X]) :=
  (polyAct g).restrictScalars E

@[simp] theorem polyF_one : polyF E (1 : Matrix ι ι k[X]) = LinearMap.id := by
  rw [polyF, polyAct_one, LinearMap.restrictScalars_id]

theorem polyF_mul (g h : Matrix ι ι k[X]) :
    polyF E (g*h) = polyF E g ∘ₗ polyF E h := by
  rw [polyF, polyAct_mul, LinearMap.restrictScalars_comp]; rfl

theorem polyF_win {m : ℕ} {g : Matrix ι ι k[X]}
    (h : ∀ i j, (g i j).natDegree ≤ m) (B : ℕ) :
    (win E k ι B).map (polyF E g) ≤ win E k ι (B+m) := by
  have hh := Submodule.restrictScalars_mono E (polyAct_window h B)
  rw [Submodule.restrictScalars_map] at hh
  exact hh

def advance (g : A → Matrix ι ι k[X]) (l : List (A ⊕ U)) : Matrix ι ι k[X] :=
  ((active l).map g).prod

variable {g : A → Matrix ι ι k[X]}

@[simp] theorem advance_nil : advance g ([] : List (A ⊕ U)) = 1 := rfl

@[simp] theorem advance_left (a : A) (l : List (A ⊕ U)) :
    advance g (.inl a :: l) = g a * advance g l := List.prod_cons

@[simp] theorem advance_right (u : U) (l : List (A ⊕ U)) :
    advance g (.inr u :: l) = advance g l := rfl

theorem advance_append (x y : List (A ⊕ U)) :
    advance g (x++y) = advance g x * advance g y := by
  simp [advance]

theorem product_height (hd : ∀ a i j, (g a i j).natDegree ≤ 1) (l : List A) :
    ∀ i j, ((l.map g).prod i j).natDegree ≤ l.length := by
  induction l with
  | nil =>
    rw [← height_rat]
    simpa using bdd_iff.mp (bdd_one (k := k) (ι := ι))
  | cons a l ih =>
    rw [List.length_cons, Nat.add_comm, List.map_cons, List.prod_cons, ← height_rat, rat_mul]
    exact (height_rat.mpr (hd a)).mul (height_rat.mpr ih)

theorem advance_height (hd : ∀ a i j, (g a i j).natDegree ≤ 1) (l : List (A ⊕ U)) :
    ∀ i j, (advance g l i j).natDegree ≤ countA l :=
  product_height hd _

theorem advance_inv (hs : ∀ a, g a * g a = 1) (l : List (A ⊕ U)) :
    advance g l * ((active l).reverse.map g).prod = 1 := by
  rw [List.map_reverse]
  apply involutive_list_prod
  rintro _ hl
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
  exact hs a

theorem win_cover (hs : ∀ a, g a * g a = 1) (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (l : List (A ⊕ U)) {B M : ℕ} (hb : B + countA l ≤ M) :
    win E k ι B ≤ (win E k ι M).map (polyF E (advance g l)) := by
  let h := ((active l).reverse.map g).prod
  have h' : (win E k ι B).map (polyF E h) ≤ win E k ι M :=
    (polyF_win E (product_height hd (active l).reverse) B).trans
      (win_mono E (by rw [List.length_reverse]; exact hb))
  have he : advance g l * h = 1 := advance_inv hs l
  have hx := Submodule.map_mono (f := polyF E (advance g l)) h'
  rw [← Submodule.map_comp, ← polyF_mul, he, polyF_one, Submodule.map_id] at hx
  exact hx

/-- Each sample is pushed by all ordinary gates strictly to its left. -/
def shots (g : A → Matrix ι ι k[X]) : List (Activity A k ι W) → Submodule E (ι → k[X])
  | [] => ⊥
  | .inl a :: l => (shots g l).map (polyF E (g a))
  | .inr w :: l => Submodule.span E {w.val} ⊔ shots g l

instance finite_shots (g : A → Matrix ι ι k[X]) (l : List (Activity A k ι W)) :
    Module.Finite E (shots E g l) := by
  induction l with
  | nil => rw [shots]; infer_instance
  | cons a l ih =>
    cases a <;> rw [shots] <;> infer_instance

theorem shots_append (g : A → Matrix ι ι k[X]) (x y : List (Activity A k ι W)) :
    shots E g (x++y) = shots E g x ⊔ (shots E g y).map (polyF E (advance g x)) := by
  induction x with
  | nil => simp [shots]
  | cons a x ih =>
    rw [List.cons_append]
    cases a with
    | inl a =>
      rw [shots, ih, shots, Submodule.map_sup, advance_left, polyF_mul, Submodule.map_comp]
    | inr w => rw [shots, ih, shots, advance_right, sup_assoc]

theorem shots_bound (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (l : List (Activity A k ι W)) : shots E g l ≤ win E k ι (W + countA l) := by
  induction l with
  | nil => rw [shots]; exact bot_le
  | cons a l ih =>
    cases a with
    | inl a =>
      rw [shots, count_left, ← Nat.add_assoc]
      exact (Submodule.map_mono ih).trans (polyF_win E (hd a) _)
    | inr w =>
      rw [shots, count_right, sup_le_iff, Submodule.span_singleton_le_iff_mem]
      exact ⟨win_mono E (Nat.le_add_right _ _) (show w.val ∈ win E k ι W from w.property),ih⟩

theorem shots_rank_le [Module.Finite E k] (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (l : List (Activity A k ι W)) :
    finrank E (shots E g l) ≤ finrank E k * Fintype.card ι * (W + countA l) := by
  rw [← rank_win]
  exact Submodule.finrank_mono (shots_bound E hd l)

end

end LiouvilleProblem.Exterior
