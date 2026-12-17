import Tensor.Contractions

/-! # Compatible systems in a quotient of a product
The ambient module consists of sequences modulo those that are eventually zero.
An arbitrary sequence of finite-level automorphisms acts on this module.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Tensor

open Filter LiouvilleProblem.RankTest

variable (W : ℕ → Type) [∀ n, AddCommGroup (W n)] [∀ n, Module F (W n)]

def eventualZero : Submodule F (∀ n, W n) where
  carrier := {x | ∀ᶠ n in atTop, x n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun n h =>
      (show x n + y n = 0 by rw [h.1,h.2,zero_add])
  smul_mem' := by
    intro a x hx
    exact Eventually.mono hx fun n h => (show a • x n = 0 by rw [h,smul_zero])

abbrev Eventual := (∀ n, W n) ⧸ eventualZero W

variable {W}

def eventClass : (∀ n, W n) →ₗ[F] Eventual W := (eventualZero W).mkQ

theorem eventClass_eq {x y : ∀ n, W n} :
    eventClass x = eventClass y ↔ ∀ᶠ n in atTop, x n = y n := by
  rw [eventClass, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (∀ᶠ n in atTop, x n - y n = 0) ↔ _
  simp only [sub_eq_zero]

theorem eventClass_surjective : Function.Surjective (eventClass (W := W)) :=
  (eventualZero W).mkQ_surjective

def eventLin (g : ∀ n, Aut (W n)) : Module.End F (Eventual W) :=
  (eventualZero W).mapQ (eventualZero W) (LinearMap.piMap (fun n => (g n).toLinearMap)) (by
    intro x hx
    change ∀ᶠ n in atTop, g n (x n) = 0
    exact Eventually.mono hx fun n h => by rw [h,map_zero])

theorem eventLin_apply (g : ∀ n, Aut (W n)) (x : ∀ n, W n) :
    eventLin g (eventClass x) = eventClass (fun n => g n (x n)) := rfl

def eventAut (g : ∀ n, Aut (W n)) : Aut (Eventual W) :=
  LinearEquiv.ofLinearMap (eventLin g) (eventLin g⁻¹)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := eventClass_surjective x
      rw [LinearMap.comp_apply, LinearMap.id_apply, eventLin_apply, eventLin_apply]
      exact congrArg eventClass (funext fun n => (g n).apply_symm_apply (y n)))
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := eventClass_surjective x
      rw [LinearMap.comp_apply, LinearMap.id_apply, eventLin_apply, eventLin_apply]
      exact congrArg eventClass (funext fun n => (g n).symm_apply_apply (y n)))

theorem eventAut_apply (g : ∀ n, Aut (W n)) (x : ∀ n, W n) :
    eventAut g (eventClass x) = eventClass (fun n => g n (x n)) := rfl

theorem eventAut_mul (g h : ∀ n, Aut (W n)) :
    eventAut (g*h) = eventAut g * eventAut h := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := eventClass_surjective x
  rfl

@[simp] theorem eventAut_one : eventAut (1 : ∀ n, Aut (W n)) = 1 := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := eventClass_surjective x
  rfl

@[simp] theorem eventAut_inv (g : ∀ n, Aut (W n)) :
    eventAut g⁻¹ = (eventAut g)⁻¹ := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := eventClass_surjective x
  rfl

theorem eventAut_congr {g h : ∀ n, Aut (W n)} (he : ∀ᶠ n in atTop, g n = h n) :
    eventAut g = eventAut h := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := eventClass_surjective x
  rw [eventAut_apply, eventAut_apply, eventClass_eq]
  exact he.mono fun n hn => by rw [hn]

theorem eventAut_congr_from {g h : ∀ n, Aut (W n)} (i : ℕ)
    (he : ∀ n ≥ i, g n = h n) : eventAut g = eventAut h :=
  eventAut_congr (eventually_atTop.mpr ⟨i,he⟩)

def eventHom : (∀ n, Aut (W n)) →* Aut (Eventual W) where
  toFun := eventAut
  map_mul' := eventAut_mul
  map_one' := eventAut_one

theorem eventAut_prod {A : Type} (g : A → ∀ n, Aut (W n)) (l : List A) :
    eventAut (fun n => (l.map (fun a => g a n)).prod) =
      (l.map (fun a => eventAut (g a))).prod := by
  induction l with
  | nil => exact eventAut_one
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (eventAut_mul (g a) (fun n => (l.map (fun a => g a n)).prod)).trans
      (congrArg (eventAut (g a) * ·) ih)

variable (e : ∀ n, W n →ₗ[F] W (n+1))

private def eventTransport (W : ℕ → Type) [∀ n, AddCommGroup (W n)] [∀ n, Module F (W n)]
    {i j : ℕ} (h : i = j) : W i →ₗ[F] W j := by
  subst j
  exact LinearMap.id

/-- Continue an element upwards, assigning zero to the earlier levels. -/
def eventStep (i : ℕ) : ∀ n, W i →ₗ[F] W n
  | 0 => if h : i = 0 then eventTransport W h else 0
  | n+1 => if h : i = n+1 then eventTransport W h else e n ∘ₗ eventStep i n

@[simp] theorem eventStep_self (i : ℕ) : eventStep e i i = LinearMap.id := by
  cases i <;> simp [eventStep, eventTransport]

theorem eventStep_succ {i n : ℕ} (h : i ≤ n) :
    eventStep e i (n+1) = e n ∘ₗ eventStep e i n := by
  rw [eventStep,dite_eq_right (by omega : i ≠ n+1)]

theorem eventStep_injective (he : ∀ n, Function.Injective (e n)) {i n : ℕ}
    (h : i ≤ n) : Function.Injective (eventStep e i n) := by
  induction n,h using Nat.le_induction with
  | base => rw [eventStep_self]; exact Function.injective_id
  | succ n hn ih =>
    rw [eventStep_succ e hn]
    exact (he n).comp ih

def eventEmb (i : ℕ) : W i →ₗ[F] Eventual W :=
  eventClass ∘ₗ LinearMap.pi (eventStep e i)

theorem eventEmb_apply (i : ℕ) (x : W i) :
    eventEmb e i x = eventClass (fun n => eventStep e i n x) := rfl

theorem eventEmb_injective (he : ∀ n, Function.Injective (e n)) (i : ℕ) :
    Function.Injective (eventEmb e i) := by
  intro x y h
  rw [eventEmb_apply,eventEmb_apply,eventClass_eq] at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact eventStep_injective e he (le_max_left i N) (hN _ (le_max_right i N))

theorem eventEmb_succ (i : ℕ) (x : W i) :
    eventEmb e (i+1) (e i x) = eventEmb e i x := by
  rw [eventEmb_apply,eventEmb_apply,eventClass_eq]
  apply eventually_atTop.mpr
  refine ⟨i+1,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => rw [eventStep_self,eventStep_succ e (le_refl i),eventStep_self]; rfl
  | succ n hn ih =>
    rw [eventStep_succ e hn,eventStep_succ e (le_trans (Nat.le_succ i) hn),
      LinearMap.comp_apply,LinearMap.comp_apply,ih]

theorem eventEmb_step (i n : ℕ) (h : i ≤ n) (x : W i) :
    eventEmb e n (eventStep e i n x) = eventEmb e i x := by
  induction n,h using Nat.le_induction with
  | base => rw [eventStep_self]; rfl
  | succ n hn ih =>
    rw [eventStep_succ e hn,LinearMap.comp_apply,eventEmb_succ,ih]

theorem eventAut_emb (g : ∀ n, Aut (W n)) (i : ℕ)
    (hg : ∀ n ≥ i, ∀ y, g (n+1) (e n y) = e n (g n y)) (x : W i) :
    eventAut g (eventEmb e i x) = eventEmb e i (g i x) := by
  rw [eventEmb_apply,eventAut_apply,eventEmb_apply,eventClass_eq]
  apply eventually_atTop.mpr
  refine ⟨i,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => rw [eventStep_self]; rfl
  | succ n hn ih =>
    rw [eventStep_succ e hn,LinearMap.comp_apply,LinearMap.comp_apply,hg _ hn,ih]

end LiouvilleProblem.Tensor
