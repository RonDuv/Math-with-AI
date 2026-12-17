import Surface29.FiberConcentrate

/-!
# A characteristic genus-thirteen subgroup

The four coordinate signs are independent. The common kernel has the
literal surface presentation, and all automorphisms of O preserve it.
-/
set_option autoImplicit false
namespace Surface29.Fiber

private theorem image_change {G : Type*} [Group G] (f : G →* O) (a : MulAut G) (u : O) :
    (∃ v, f.comp a.toMonoidHom v = u) ↔ ∃ v, f v = u := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨a v,h⟩
  · rintro ⟨v,rfl⟩
    exact ⟨a.symm v,congrArg f (a.apply_symm_apply v)⟩

private theorem image_cut {n : ℕ} (f : Surface (n+1) →* O) (χ : O →* Bit)
    (h : χ.comp f = Double.sign n) (u : O) :
    (∃ v, f.comp (Double.j n) v = u) ↔ (∃ v, f v = u) ∧ χ u = 1 := by
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨⟨Double.j n v,rfl⟩,?_⟩
    change (χ.comp f) (Double.j n v) = 1
    rw [h,Double.vanish]
  · rintro ⟨⟨v,rfl⟩,hv⟩
    have hz : Double.sign n v = 1 := by rw [← h]; exact hv
    obtain ⟨w,rfl⟩ := (Double.image _ _).2 hz
    exact ⟨w,rfl⟩

/-- The marked injection obtained by the four-sheeted cover followed by
two connected double covers. -/
def surfaceIn : Surface 13 →* O := Change.j₇.comp (Double.j 6)

theorem surface_injective : Function.Injective surfaceIn :=
  (((Four.injective.comp Change.change₄.injective).comp (Double.injective 3)).comp
    Change.change₇.injective).comp (Double.injective 6)

abbrev Signs := Bit × Bit × Bit × Bit
def signs : O →* Signs := signX.prod (signY.prod (signC.prod signD))

theorem coordinates (u : O) :
    signs u = 1 ↔ ((signC u = 1 ∧ signD u = 1) ∧ signX u = 1) ∧ signY u = 1 := by
  change (signX u, signY u, signC u, signD u) = ((1:Bit),1,1,1) ↔ _
  simp only [Prod.mk.injEq]
  exact ⟨fun h => ⟨⟨h.2.2,h.1⟩,h.2.1⟩,fun h => ⟨h.1.2,h.2,h.1.1⟩⟩

theorem surface_image (u : O) : (∃ v, surfaceIn v = u) ↔ signs u = 1 := by
  rw [surfaceIn, image_cut _ _ Change.sign₇, Change.j₇, image_change,
    image_cut _ _ Change.sign₄, Change.j₄, image_change, Four.image, coordinates]

theorem signs_surfaceIn (v : Surface 13) : signs (surfaceIn v) = 1 :=
  (surface_image _).mp ⟨v,rfl⟩

private def coeff : Bit → (Bit →* Bit)
  | .even => 1
  | .odd => MonoidHom.id _

private theorem coeff_odd (b : Bit) : coeff b Bit.odd = b := by cases b <;> rfl

theorem sign_expansion (χ : O →* Bit) : χ = (coeff (χ x)).comp signX *
    (coeff (χ y)).comp signY * (coeff (χ c)).comp signC * (coeff (χ d)).comp signD := by
  apply hom_ext <;> simp [signX,signY,signC,signD,coeff_odd]

theorem all_signs (u : O) : signs u = 1 ↔ ∀ χ : O →* Bit, χ u = 1 := by
  rw [coordinates]
  constructor
  · rintro ⟨⟨⟨hc,hd⟩,hx⟩,hy⟩ χ
    rw [sign_expansion χ]
    simp [hx,hy,hc,hd]
  · exact fun h => ⟨⟨⟨h _,h _⟩,h _⟩,h _⟩

theorem invariant (f : O →* O) {u : O} (h : signs u = 1) : signs (f u) = 1 :=
  (all_signs _).mpr (fun χ => (all_signs _).mp h (χ.comp f))

theorem characteristic (f : MulAut O) (u : O) : signs (f u) = 1 ↔ signs u = 1 := by
  refine ⟨fun h => ?_, invariant f.toMonoidHom⟩
  have ht := invariant f.symm.toMonoidHom h
  change signs (f.symm (f u)) = 1 at ht
  rwa [f.symm_apply_apply] at ht

def bitLift (v : O) : Bit → O
  | .even => 1
  | .odd => v

def representative (z : Signs) : O :=
  bitLift x z.1 * bitLift y z.2.1 * bitLift c z.2.2.1 * bitLift d z.2.2.2

theorem rep_sign (z : Signs) : signs (representative z) = z := by
  rcases z with ⟨a,b,c,d⟩
  change (signX _, signY _, signC _, signD _) = _
  unfold representative
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [bitLift,map_mul,map_one,signX,signY,signC,signD,
      Bit.char_x,Bit.char_y,Bit.char_c,Bit.char_d,one_mul,mul_one] <;> rfl

/-- The sixteen right translates and the sixteen left translates are
specified by the same representatives. -/
theorem factor_left (u : O) : ∃ v, representative (signs u) * surfaceIn v = u := by
  have h : signs ((representative (signs u))⁻¹ * u) = 1 := by
    rw [map_mul,map_inv,rep_sign,inv_mul_cancel]
  obtain ⟨v,hv⟩ := (surface_image _).mpr h
  exact ⟨v,by rw [hv,mul_inv_cancel_left]⟩

theorem factor_right (u : O) : ∃ v, surfaceIn v * representative (signs u) = u := by
  have h : signs (u * (representative (signs u))⁻¹) = 1 := by
    rw [map_mul,map_inv,rep_sign,mul_inv_cancel]
  obtain ⟨v,hv⟩ := (surface_image _).mpr h
  exact ⟨v,by rw [hv,inv_mul_cancel_right]⟩

theorem sheets : Function.Bijective (fun p : Signs × Surface 13 =>
    representative p.1 * surfaceIn p.2) := by
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ h
    change representative a * surfaceIn u = representative b * surfaceIn v at h
    have he := congrArg signs h
    simp only [map_mul,rep_sign,signs_surfaceIn,mul_one] at he
    subst b
    exact Prod.ext rfl (surface_injective (mul_left_cancel h))
  · intro u
    obtain ⟨v,hv⟩ := factor_left u
    exact ⟨(signs u,v),hv⟩

end Surface29.Fiber
