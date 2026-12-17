import KLP.Returns.LogPair
import KLP.Haar.ParabolicHaar

/-! A product chart for the elementary lower root. The leading diagonal
entry and the row below it are the moving coordinates. -/
noncomputable section
open MeasureTheory KLP.Haar
open scoped KLP.Haar.Borel

namespace KLP.Returns

abbrev P := positive 7
abbrev lead : Root 7 := ⟨(0,1), by decide⟩
abbrev First := {r : Root 7 // r = lead}
abbrev Tail := {r : Root 7 // ¬r = lead}
abbrev Static := {r : Tail // r.val.val.1 ≠ 1}
abbrev Moving := {r : Tail // ¬r.val.val.1 ≠ 1}
abbrev Other := Static → ℝ
abbrev Row := Moving → ℝ
abbrev Heights := Fin 5 → ℝ

local instance : Unique First where
  default := ⟨lead, rfl⟩
  uniq r := Subtype.ext r.property

def unpackN : NCoords 7 ≃ᵐ ℝ × Other × Row :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Root 7 ↦ ℝ) (fun r ↦ r = lead)).trans
    ((MeasurableEquiv.piUnique (fun _ : First ↦ ℝ)).prodCongr
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Tail ↦ ℝ) (fun r ↦ r.val.val.1 ≠ 1)))

theorem unpackN_preserving : MeasurePreserving unpackN := by
  exact ((volume_preserving_piUnique (fun _ : First ↦ ℝ)).prod
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Tail ↦ ℝ)
      (fun r ↦ r.val.val.1 ≠ 1))).comp
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Root 7 ↦ ℝ) (fun r ↦ r = lead))

theorem packN_lead (u : ℝ) (n : Other) (r : Row) :
    unpackN.symm (u,n,r) lead = u :=
  congrArg Prod.fst (unpackN.apply_symm_apply (u,n,r))

theorem packN_static (u : ℝ) (n : Other) (r : Row) (k : Static) :
    unpackN.symm (u,n,r) k.val.val = n k :=
  congrArg (fun x : ℝ × Other × Row ↦ x.2.1 k) (unpackN.apply_symm_apply (u,n,r))

theorem packN_moving (u : ℝ) (n : Other) (r : Row) (k : Moving) :
    unpackN.symm (u,n,r) k.val.val = r k :=
  congrArg (fun x : ℝ × Other × Row ↦ x.2.2 k) (unpackN.apply_symm_apply (u,n,r))

def unpackT : Weight 7 ≃ᵐ ℝ × Heights :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 ↦ ℝ) 0

theorem unpackT_preserving : MeasurePreserving unpackT :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 6 ↦ ℝ) 0

theorem packT_zero (a : ℝ) (t : Heights) : unpackT.symm (a,t) 0 = a :=
  congrArg Prod.fst (unpackT.apply_symm_apply (a,t))

theorem packT_succ (a : ℝ) (t : Heights) (j : Fin 5) :
    unpackT.symm (a,t) j.succ = t j := by
  have h : unpackT.symm (a,t) ((0 : Fin 6).succAbove j) = t j :=
    congrArg (fun x : ℝ × Heights ↦ x.2 j) (unpackT.apply_symm_apply (a,t))
  simpa using h

/-- Coordinates ((a,u),(t,n,r)), where p₀₀=a and p₀₁=u exp(t₀) on a>0. -/
abbrev Point := (ℝ × ℝ) × (Heights × Other × Row)

def chart (x : Point) : P :=
  na 7 (unpackT.symm (Real.log x.1.1,x.2.1), unpackN.symm (x.1.1*x.1.2,x.2.2))

def good : Set Point := {x | 0 < x.1.1}

theorem measurable_good : MeasurableSet good :=
  measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)

theorem good_restrict :
    (volume : Measure Point).restrict good =
      ((volume.restrict (Set.Ioi (0:ℝ))).prod volume).prod volume := by
  have he : good = (Set.Ioi 0 ×ˢ (Set.univ : Set ℝ)) ×ˢ Set.univ := by
    ext x
    simp [good]
  change (((volume : Measure ℝ).prod volume).prod volume).restrict good = _
  rw [he, ← Measure.prod_restrict, ← Measure.prod_restrict]
  simp only [Measure.restrict_univ]

theorem chart_preserving : MeasurePreserving chart (volume.restrict good) (rightP 7) := by
  rw [good_restrict]
  have hp : MeasurePreserving (na 7) (chartVolume 7) (rightP 7) := ⟨(na 7).measurable, rfl⟩
  have h₁ := logPair_preserving.prod
    (MeasurePreserving.id (volume : Measure (Heights × Other × Row)))
  have h₂ := preserving_middle (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure Heights) (volume : Measure (Other × Row))
  have h₃ := unpackT_preserving.symm.prod unpackN_preserving.symm
  exact hp.comp (h₃.comp (h₂.comp h₁))

end KLP.Returns
