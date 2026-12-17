import OutF3.CubeLift.Basic

/-!
An explicit point in C with stabilizer equal to the group of inner automorphisms.
The braid and free-group actions commute on all of C.
-/

set_option autoImplicit false

namespace OutF3.CubeLift

def push (φ : MulAut F) (v : Tuple) : Tuple := fun i => φ (v i)

theorem Good.push {v : Tuple} (h : Good v) (φ : MulAut F) : Good (push φ v) := by
  constructor
  · simpa only [CubeLift.push, map_mul, map_inv, map_one] using congrArg φ h.first
  · simpa only [CubeLift.push, map_mul, map_inv, map_one] using congrArg φ h.second

theorem Rel.push {v w : Tuple} (h : Rel v w) (φ : MulAut F) : Rel (push φ v) (push φ w) := by
  obtain ⟨g, k, h | h⟩ := h
  · exact ⟨φ g, φ k, .inl fun i => by simp [CubeLift.push, h]⟩
  · exact ⟨φ g, φ k, .inr fun i => by simp [CubeLift.push, h]⟩

private def post (φ : MulAut F) : C → C :=
  Quotient.map (fun v : V => ⟨push φ v.val, v.property.push φ⟩)
    fun _ _ h => (Rel.push h φ)

private theorem post_mk (φ : MulAut F) (v : Tuple) (hv : Good v) :
    post φ (mk v hv) = mk (push φ v) (hv.push φ) := rfl

private theorem post_mul (φ ψ : MulAut F) (q : C) :
    post (φ * ψ) q = post φ (post ψ q) := by
  induction q using inductionOn with
  | h v hv => rfl

private theorem post_one (q : C) : post 1 q = q := by
  induction q using inductionOn with
  | h v hv => rfl

/-- Postcomposition with automorphisms of F. -/
def act : MulAut F →* Equiv.Perm C where
  toFun φ := {
    toFun := post φ
    invFun := post φ⁻¹
    left_inv := fun q => by rw [← post_mul, inv_mul_cancel, post_one]
    right_inv := fun q => by rw [← post_mul, mul_inv_cancel, post_one] }
  map_one' := Equiv.ext post_one
  map_mul' φ ψ := Equiv.ext (post_mul φ ψ)

@[simp] theorem act_mk (φ : MulAut F) (v : Tuple) (hv : Good v) :
    act φ (mk v hv) = mk (push φ v) (hv.push φ) := rfl

theorem act_P (φ : MulAut F) (i : Fin 7) : Commute (act φ) (P i) := by
  change act φ * P i = P i * act φ
  apply Equiv.ext
  intro q
  induction q using inductionOn with
  | h v hv =>
    simp only [Equiv.Perm.mul_apply, act_mk, P_mk]
    have e : push φ (pos i v) = pos i (push φ v) := by
      funext k
      unfold pos push
      have hx : i.succ ≠ i.castSucc := by
        intro e
        have : i.val + 1 = i.val := congrArg Fin.val e
        omega
      split_ifs <;> simp [*]
    apply mk_eq.mpr
    rw [e]

theorem act_rev (φ : MulAut F) : Commute (act φ) rev := by
  change act φ * rev = rev * act φ
  apply Equiv.ext
  intro q
  induction q using inductionOn with
  | h v hv => rfl

/-- The two lifts of a puncture path differ by the corresponding entry.
The order of the punctures is 000,100,110,010,011,111,101,001. -/
def cubeTuple : Tuple :=
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  let c : F := FreeGroup.of 2
  ![1, a⁻¹, b⁻¹*a⁻¹, a*b⁻¹*a⁻¹, c*a*b⁻¹*a⁻¹, c*b⁻¹*a⁻¹, c*a⁻¹, c]

theorem cubeGood : Good cubeTuple := by
  constructor <;> simp [cubeTuple, mul_assoc]

def T : C := mk cubeTuple cubeGood

private theorem tuple_determines (φ ψ : MulAut F)
    (h : ∀ i, φ (cubeTuple i) = ψ (cubeTuple i)) : φ = ψ := by
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  have h1 : φ (a⁻¹) = ψ (a⁻¹) := h 1
  have h2 : φ (b⁻¹ * a⁻¹) = ψ (b⁻¹ * a⁻¹) := h 2
  have ha : φ a = ψ a := by simpa using congrArg Inv.inv h1
  rw [map_mul, map_mul, h1] at h2
  have hb : φ b = ψ b := by simpa using mul_right_cancel h2
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact h 7

/-- Simultaneously inverting these entries is impossible for any automorphism. -/
private theorem no_inversion (φ : MulAut F)
    (h : ∀ i, φ (cubeTuple i) = (cubeTuple i)⁻¹) : False := by
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  have h1 : φ (a⁻¹) = (a⁻¹)⁻¹ := h 1
  have h2 : φ (b⁻¹ * a⁻¹) = (b⁻¹ * a⁻¹)⁻¹ := h 2
  have h3 : φ (a * b⁻¹ * a⁻¹) = (a * b⁻¹ * a⁻¹)⁻¹ := h 3
  have ha : φ a = a⁻¹ := by simpa using congrArg Inv.inv h1
  rw [mul_assoc, map_mul, ha, h2] at h3
  have h' : b = a * b * a⁻¹ := by simpa [mul_assoc] using h3
  have hab : Commute a b := by
    change a * b = b * a
    exact (by simpa [mul_assoc] using congrArg (· * a) h'.symm)
  exact (show (0 : Fin 3) ≠ 1 by decide) (FreeGroup.eq_of_commute_of_of hab)

theorem act_T_iff (φ : MulAut F) : act φ T = T ↔ IsInner φ := by
  change mk (push φ cubeTuple) (cubeGood.push φ) = mk cubeTuple cubeGood ↔ IsInner φ
  rw [eq_comm, mk_eq]
  constructor
  · rintro ⟨g, h, p | p⟩
    · have h0 : φ 1 = g * 1 * h := p 0
      have hh : h = g⁻¹ := by
        rw [map_one, mul_one] at h0
        exact eq_inv_of_mul_eq_one_right h0.symm
      subst h
      have hp : φ = MulAut.conj g := tuple_determines φ _ p
      exact ⟨g, fun x => by rw [hp]; rfl⟩
    · have h0 : φ 1 = g * (1 : F)⁻¹ * h := p 0
      have hh : h = g⁻¹ := by
        rw [map_one, inv_one, mul_one] at h0
        exact eq_inv_of_mul_eq_one_right h0.symm
      subst h
      exfalso
      apply no_inversion ((MulAut.conj g)⁻¹ * φ)
      intro i
      have hi : φ (cubeTuple i) = g * (cubeTuple i)⁻¹ * g⁻¹ := p i
      simp [hi, mul_assoc]
  · rintro ⟨g, hg⟩
    exact ⟨g, g⁻¹, .inl fun i => hg _⟩

end OutF3.CubeLift
