import OrderT.Action
import OrderT.Certificate

/-! Composition of slot transports and transfer of the five relations. -/
set_option autoImplicit false
noncomputable section
namespace OrderT
namespace Slots
variable {A : Type} [LinearOrder A] {e : A} {s : Fin 4 → Equiv.Perm A} (D : Slots e s)

/-- At the slot indexed by q use the coordinate map u q. -/
structure Acts (u : A → Lift) (f : Lift) (σ : Equiv.Perm A) : Prop where
  lip : ∃ L : ℝ, Bi L f
  map : ∀ q (t : ℝ), 0 ≤ t → t ≤ 1 → f (D.pt q (u q t)) = D.pt (σ q) (u (σ q) t)

namespace Acts
variable {D} {u : A → Lift} {f g : Lift} {σ τ : Equiv.Perm A}

theorem one : D.Acts u 1 1 := ⟨⟨_,Bi.ident⟩,fun _ _ _ _ => rfl⟩

theorem mul (a : D.Acts u f σ) (b : D.Acts u g τ) : D.Acts u (f*g) (σ*τ) := by
  obtain ⟨L,hL⟩ := a.lip
  obtain ⟨M,hM⟩ := b.lip
  refine ⟨⟨_,hL.mul hM⟩,?_⟩
  intro q t h k
  rw [Lift.mul_apply,b.map q t h k,a.map _ t h k]
  rfl

theorem inv (a : D.Acts u f σ) : D.Acts u f⁻¹ σ⁻¹ := by
  obtain ⟨L,hL⟩ := a.lip
  refine ⟨⟨_,hL.inv⟩,?_⟩
  intro q t h k
  apply f.inj
  rw [Lift.apply_inv,a.map _ t h k,show σ (σ⁻¹ q) = q from σ.apply_symm_apply q]

theorem pow (a : D.Acts u f σ) (n : ℕ) : D.Acts u (f^n) (σ^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem raw (a : D.Acts u f σ) (h0 : ∀ q, u q 0 = 0)
    (q : A) (t : ℝ) (h : 0 ≤ t) (k : t ≤ 1) :
    f (D.pt q t) = D.pt (σ q) ((u (σ q) * (u q)⁻¹ : Lift) t) := by
  have hz : (u q)⁻¹ 0 = 0 := by rw [← h0 q,Lift.inv_apply,h0 q]
  have hk := Lift.on_unit hz h k
  simpa only [Lift.apply_inv,Lift.mul_apply] using a.map q ((u q)⁻¹ t) hk.1 hk.2

theorem same (a : D.Acts u f σ) (b : D.Acts u g τ)
    (h0 : ∀ q, u q 0 = 0) (e : σ = τ) : f = g := by
  subst τ
  obtain ⟨L,hL⟩ := a.lip
  obtain ⟨M,hM⟩ := b.lip
  apply D.src_full.unique hL hM
  rintro ⟨q,t,ht,ht'⟩
  exact (a.raw h0 q t ht ht').trans (b.raw h0 q t ht ht').symm

end Acts

theorem transfer {u : A → Lift} {f : Fin 4 → Lift}
    (h : ∀ i, D.Acts u (f i) (s i)) (h0 : ∀ q, u q 0 = 0) (hr : Relations s) :
    Relations f where
  ab := ((h 0).mul (h 1)).same ((h 1).mul (h 0)) h0 hr.ab
  Wa := (((h 2).inv.mul (h 0)).mul (h 2)).same
    ((h 0).mul ((h 1).pow 4)) h0 hr.Wa
  Wb := (((h 2).inv.mul (h 1)).mul (h 2)).same (h 1) h0 hr.Wb
  Ra := (((h 3).inv.mul (h 0)).mul (h 3)).same (h 1) h0 hr.Ra
  Rb := (((h 3).inv.mul (h 1)).mul (h 3)).same (h 0) h0 hr.Rb

theorem transports (u : A → Lift) (h0 : ∀ q, u q 0 = 0)
    (h : ∀ i q, Bi 2 (u (s i q) * (u q)⁻¹ : Lift)) :
    ∃ f : Input, ∀ i, D.Acts u (f.val i) (s i) := by
  have g (i : Fin 4) (q : A) : (u (s i q) * (u q)⁻¹ : Lift) 0 = 0 := by
    have hz : (u q)⁻¹ 0 = 0 := by rw [← h0 q,Lift.inv_apply,h0 q]
    rw [Lift.mul_apply,hz,h0]
  choose f hf hz hm using fun i => D.make i _ (g i) (h i)
  refine ⟨⟨f,fun i => ⟨hf i,hz i⟩⟩,fun i => ⟨⟨_,hf i⟩,?_⟩⟩
  intro q t ht ht'
  have hk := Lift.on_unit (h0 q) ht ht'
  simpa only [Lift.mul_apply,Lift.inv_apply] using hm i q (u q t) hk.1 hk.2

theorem basic : ∃ f : Input, ∀ i, D.Acts (fun _ => 1) (f.val i) (s i) := by
  apply D.transports _ (fun _ => rfl)
  intro i q
  simp only [inv_one, mul_one]
  exact Bi.ident.weaken (by norm_num)

end Slots
end OrderT
