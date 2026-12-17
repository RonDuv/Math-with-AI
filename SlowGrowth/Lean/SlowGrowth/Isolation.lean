import SlowGrowth.Kernel
import SlowGrowth.Insert

/-! Transport the leftmost active slot of K to slot zero. At that point
a product with its conjugate by c, squared, isolates a single copy of K. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Track
variable (P : Track)

private def Active (A : P.Aut) (n : ℕ) : Prop :=
  A [] = [] ∧ ∃ s : P.I → Prop, (∀ i, s i → n ≤ i.val) ∧
    (∃ i, i.val = n ∧ s i) ∧
    ∀ i v, A (i::v) = i :: (if s i then P.T v else v)

private theorem active_K : P.Active P.K (P.U - 3) := by
  refine ⟨P.K_nil, (fun i => P.U - 3 ≤ i.val), (fun _ h => h),
    ⟨P.tail₃, rfl, le_rfl⟩, ?_⟩
  intro i v
  by_cases e : P.U - 3 ≤ i.val <;> simp [P.K_cons, e]

private theorem move_back (i : P.I) (n : ℕ) (he : i.val = n+1) :
    ∃ a : Cmd, (P.root a i).val = n := by
  by_cases h : n % 2 = 0
  · obtain ⟨g, hg⟩ := P.opens n
    exact ⟨some g, by rw [root_val, he, h_right P _ h, ite_eq_left hg]⟩
  · exact ⟨none, by rw [root_val, he, c_right P (show n%2=1 by omega)]⟩

private theorem comm_T (h : H) (v : List P.I) :
    P.gen (some h) (P.T (P.gen (some h) v)) = P.T v := by
  have e : P.gen (some h) * P.T * P.gen (some h) = P.T := by
    rw [T, gen_comm, mul_assoc, gen_sq, mul_one]
  exact congrArg (fun g : P.Aut => g v) e

private theorem active_step {A : P.Aut} {n : ℕ} (hA : P.Active A (n+1)) :
    ∃ a, P.Active (P.gen a * A * (P.gen a)⁻¹) n := by
  obtain ⟨h0,s,hs,⟨i,hi,hsi⟩,he⟩ := hA
  obtain ⟨a,ha⟩ := P.move_back i n hi
  refine ⟨a, by simp [h0], (fun j => s (P.root a j)), ?_,
    ⟨P.root a i, ha, by simpa only [root_twice] using hsi⟩, ?_⟩
  · intro j hj
    have h := hs _ hj
    rw [root_val] at h
    have := step_inc (E := P.edge) (U := P.U) a j
    omega
  intro j v
  rw [gen_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, gen_cons, he, gen_cons, root_twice]
  by_cases hj : j = P.pin a
  · subst j
    simp only [root_pin, ↓reduceIte]
    by_cases hp : s (P.pin a)
    · rw [ite_eq_left hp]
      cases a with
      | none =>
        have h := hs _ hp
        simp [pin] at h
      | some h => rw [P.comm_T h, ite_eq_left hp]
    · simp [hp]
  · simp [hj, P.root_ne_pin a hj]

private theorem at_left :
    ∃ w, P.Active (P.ev w * P.K * (P.ev w)⁻¹) 0 := by
  suffices h : ∀ n (v : List Cmd), P.Active (P.ev v * P.K * (P.ev v)⁻¹) n →
      ∃ w, P.Active (P.ev w * P.K * (P.ev w)⁻¹) 0 from
    h (P.U-3) [] (by simpa using P.active_K)
  intro n
  induction n with
  | zero => exact fun v h => ⟨v,h⟩
  | succ n ih =>
    intro v hv
    obtain ⟨a,ha⟩ := P.active_step hv
    apply ih (v ++ [a])
    simpa only [ev_app, ev_single, mul_inv_rev, mul_assoc] using ha

private theorem isolated_product {A : P.Aut} (hA : P.Active A 0) :
    P.ins false P.K = (A * (P.C * A * P.C))^2 := by
  obtain ⟨h0,s,_,⟨i,hi,hsi⟩,he⟩ := hA
  have il : i = P.left := Fin.ext hi
  have hs : s P.left := il ▸ hsi
  let q := A * (P.C * A * P.C)
  have q0 (v : List P.I) : q (P.left::v) =
      P.left :: ((P.T * P.C)^2) v := by
    simp only [q, C, Equiv.Perm.mul_apply, gen_cons, root_none_left,
      pin, ↓reduceIte, he, hs, pow_two]
  change P.insertAt P.left P.K = q^2
  apply Equiv.ext
  intro u
  rw [pow_two, Equiv.Perm.mul_apply]
  cases u with
  | nil => simp [q, h0, C]
  | cons j v =>
    rw [insertAt_cons]
    by_cases hj : j = P.left
    · subst j
      rw [ite_eq_left rfl, q0, q0, K, show (4 : ℕ) = 2 + 2 from rfl, pow_add,
        Equiv.Perm.mul_apply]
    have hn : P.root none j ≠ P.left := P.root_ne_pin none hj
    rw [ite_eq_right hj]
    by_cases sj : s j <;> by_cases sk : s (P.root none j) <;>
      simp only [q, C, Equiv.Perm.mul_apply, gen_cons, pin, hj, hn, root_twice, he,
        sj, sk, ↓reduceIte, T, gen_gen]

private theorem isolated_left :
    ∃ u w : List Cmd,
    P.ins false P.K = ((P.ev u * P.K * (P.ev u)⁻¹) * (P.ev w * P.K * (P.ev w)⁻¹)) ^ 2 := by
  obtain ⟨v,hv⟩ := P.at_left
  refine ⟨v, v ++ [none], ?_⟩
  rw [P.isolated_product hv, ev_app, ev_single, mul_inv_rev, gen_inv]
  simp only [C, mul_assoc]

/-- Four conjugates for either selected copy. -/
theorem isolated (b : Bool) :
    ∃ u w : List Cmd,
    P.ins b P.K = ((P.ev u * P.K * (P.ev u)⁻¹) * (P.ev w * P.K * (P.ev w)⁻¹)) ^ 2 := by
  cases b with
  | false => exact P.isolated_left
  | true =>
    obtain ⟨u,w,h⟩ := P.isolated_left
    obtain ⟨z,hz⟩ := P.ins_switch
    refine ⟨u ++ z, w ++ z, ?_⟩
    rw [hz, h, ev_app, ev_app]
    simp only [pow_two, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end SlowGrowth.Path.Track
