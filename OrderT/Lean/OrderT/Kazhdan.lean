import OrderT.Certificate
import OrderT.Central
import OrderT.Relative

/-!
# From a bounded product certificate to property (T)

We transfer the relations and packed words to the subgroup first. The shear
and swap bound controls the two long powers in an extracted word. The five
extracted words then cost at most 4020 generator displacements. Reducing
the leading power of the rotation modulo eight costs at most seven more.
-/

set_option autoImplicit false

noncomputable section
namespace OrderT

namespace Kazhdan

variable {G : Type} [Group G]

private lemma character_zero {s t : Fin 4 → G} {k c : Fin 5 → G} {r : G}
    (hr : Packed s t k c r r 0) (χ : G → ℝ)
    (hχ : ∀ g h, χ (g * h) = χ g + χ h) : χ (r ^ 8) = 0 := by
  have h0 : χ 1 = 0 := by
    have h := hχ 1 1
    rw [one_mul] at h
    linarith only [h]
  have hi (g : G) : χ g⁻¹ = -χ g := by
    have h := hχ g g⁻¹
    rw [mul_inv_cancel, h0] at h
    linarith only [h]
  obtain ⟨f, hf, hr⟩ := hr
  have hzero (i : Fin 5) : χ (f i) = 0 := by
    obtain ⟨n, hn⟩ := hf i
    rw [hn]
    simp only [extractWord, hχ, hi]
    ring
  have hR : χ r = 0 := by
    rw [hr, zpow_zero, one_mul]
    simp only [hχ, hzero, add_zero]
  have hp (n : ℕ) : χ (r ^ n) = 0 := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ, hχ, ih, hR, add_zero]
  exact hp 8

private lemma residue (r : G) (j : ℤ) :
    ∃ n : ℕ, n ≤ 7 ∧ (r ^ 8) ^ (-(j / 8)) * r ^ j = r ^ n := by
  refine ⟨(j % 8).toNat, by omega, ?_⟩
  rw [← zpow_natCast r 8, ← zpow_mul, ← zpow_add, ← zpow_natCast]
  exact congrArg (fun n : ℤ => r ^ n) (by omega)

section Estimates

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def disp (π : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (g : G) : ℝ := ‖π g v - v‖

variable {π : G →* (H ≃ₗᵢ[ℂ] H)} {v : H} {g h : G} {a b : ℝ}

private lemma product (hg : disp π v g ≤ a) (hh : disp π v h ≤ b) :
    disp π v (g * h) ≤ a + b := by
  unfold disp at *
  rw [map_mul, Rel.mul_apply, add_comm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (π g v) _).trans
  rw [← map_sub, (π g).norm_map]
  exact add_le_add hh hg

private lemma inverse (hg : disp π v g ≤ a) : disp π v g⁻¹ ≤ a := by
  unfold disp at *
  rw [← (π g).norm_map (π g⁻¹ v - v), map_inv, map_sub, Rel.apply_inv, norm_sub_rev]
  exact hg

private lemma power (hg : disp π v g ≤ a) (n : ℕ) : disp π v (g ^ n) ≤ (n : ℝ) * a := by
  induction n with
  | zero => simp [disp]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact product ih hg

variable [CompleteSpace H]

private lemma uniform_power {s : Fin 4 → G} (hs : Relations s)
    (hε : 0 ≤ a) (hv : ∀ i, disp π v (s i) ≤ a) (n : ℕ) :
    disp π v (s 0 ^ n) ≤ 200 * a := by
  rw [disp, map_pow]
  apply relative_bound _ (π (s 1)) (π (s 2)) (π (s 3)) _ _ _ _ _ v a hε (hv 2) (hv 3) (hv 1) n
  · simpa only [map_mul] using congrArg π hs.ab
  · simpa only [map_mul, map_inv, map_pow] using congrArg π hs.Wa
  · simpa only [map_mul, map_inv] using congrArg π hs.Wb
  · simpa only [map_mul, map_inv] using congrArg π hs.Ra
  · simpa only [map_mul, map_inv] using congrArg π hs.Rb

variable {s t : Fin 4 → G} {k c : Fin 5 → G} {r : G}

private lemma extract_bound (hs : Relations s) (ht : Relations t) (hε : 0 ≤ a)
    (hsv : ∀ i, disp π v (s i) ≤ a) (htv : ∀ i, disp π v (t i) ≤ a)
    (hkv : ∀ i, disp π v (k i) ≤ a) (hcv : ∀ i, disp π v (c i) ≤ a)
    (i : Fin 5) (n : ℕ) : disp π v (extractWord s t k c i n) ≤ 804 * a := by
  have hB := product (inverse (uniform_power hs hε hsv n)) (uniform_power ht hε htv n)
  have hC := product (product (product hB (hkv i)) (inverse hB)) (inverse (hkv i))
  apply (product (product (hcv i) hC) (inverse (hcv i))).trans
  linarith only []

private lemma cost_bound {j : ℤ} (hg : Packed s t k c r g j)
    (hs : Relations s) (ht : Relations t) (hε : 0 ≤ a)
    (hsv : ∀ i, disp π v (s i) ≤ a) (htv : ∀ i, disp π v (t i) ≤ a)
    (hkv : ∀ i, disp π v (k i) ≤ a) (hcv : ∀ i, disp π v (c i) ≤ a)
    (hrv : disp π v r ≤ a) : disp π v ((r ^ 8) ^ (-(j / 8)) * g) ≤ 4027 * a := by
  obtain ⟨f, hf, he⟩ := hg
  have hf' (i : Fin 5) : disp π v (f i) ≤ 804 * a := by
    obtain ⟨n, hn⟩ := hf i
    rw [hn]
    exact extract_bound hs ht hε hsv htv hkv hcv i n
  have hr' : disp π v ((r ^ 8) ^ (-(j / 8)) * r ^ j) ≤ 7 * a := by
    obtain ⟨n, hn, hnr⟩ := residue r j
    rw [hnr]
    exact (power hrv n).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hε)
  simp only [he, ← mul_assoc]
  have h₁ := product (product hr' (hf' 0)) (hf' 1)
  have h₂ := product (product (product h₁ (hf' 2)) (hf' 3)) (hf' 4)
  exact h₂.trans (by linarith only [])

end Estimates

private lemma packed_property_aux (s t : Fin 4 → G) (k c : Fin 5 → G) (r : G)
    (hs : Relations s) (ht : Relations t) (hz : ∀ g : G, g * r ^ 8 = r ^ 8 * g)
    (hpack : ∀ g, ∃ j : ℤ, Packed s t k c r g j)
    (hrpack : Packed s t k c r r 0) : PropertyT G := by
  classical
  let S := insert (r ^ 8) (insert r (Finset.univ.image s ∪ Finset.univ.image t ∪
    Finset.univ.image k ∪ Finset.univ.image c))
  apply propertyT_of_central S (r ^ 8) 4027 (Finset.mem_insert_self ..) hz
    (character_zero hrpack)
  intro g
  obtain ⟨j, hj⟩ := hpack g
  refine ⟨-(j / 8), ?_⟩
  intro H _ _ _ π v ε hε hv
  apply cost_bound (π := π) (v := v) hj hs ht hε
  · exact fun i => hv _ (by simp [S])
  · exact fun i => hv _ (by simp [S])
  · exact fun i => hv _ (by simp [S])
  · exact fun i => hv _ (by simp [S])
  · exact hv r (by simp [S])


private def restrict {n : ℕ} {K : Subgroup G} {s : Fin n → G} (hs : ∀ i, s i ∈ K) :
    Fin n → K := fun i => ⟨s i, hs i⟩

private lemma restrict_relations {s : Fin 4 → G} {K : Subgroup G} (hs : ∀ i, s i ∈ K)
    (h : Relations s) : Relations (restrict hs) := by
  constructor
  · exact Subtype.ext h.ab
  · exact Subtype.ext h.Wa
  · exact Subtype.ext h.Wb
  · exact Subtype.ext h.Ra
  · exact Subtype.ext h.Rb

private lemma restrict_packed {s t : Fin 4 → G} {k c : Fin 5 → G}
    {r g : G} {K : Subgroup G} {j : ℤ}
    (hs : ∀ i, s i ∈ K) (ht : ∀ i, t i ∈ K) (hk : ∀ i, k i ∈ K) (hc : ∀ i, c i ∈ K)
    (hr : r ∈ K) (hg : g ∈ K) (h : Packed s t k c r g j) :
    Packed (restrict hs) (restrict ht) (restrict hk) (restrict hc) ⟨r, hr⟩ ⟨g, hg⟩ j := by
  obtain ⟨f, hf, he⟩ := h
  choose n hn using hf
  let F : Fin 5 → K := fun i =>
    extractWord (restrict hs) (restrict ht) (restrict hk) (restrict hc) i (n i)
  have hF (i : Fin 5) : (F i : G) = f i := by
    rw [hn i]
    rfl
  refine ⟨F, fun i => ⟨n i, rfl⟩, ?_⟩
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_zpow, hF]
  exact he

end Kazhdan
open Kazhdan

/-- A subgroup with two systems of shear and swap generators and the
five-factor packing certificate has a finite Kazhdan pair. -/
theorem packed_property {H : Type} [Group H] (s t : Fin 4 → H) (k c : Fin 5 → H)
    (r : H) (K : Subgroup H) (hs : ∀ i, s i ∈ K) (ht : ∀ i, t i ∈ K)
    (hk : ∀ i, k i ∈ K) (hc : ∀ i, c i ∈ K) (hr : r ∈ K)
    (hsr : Relations s) (htr : Relations t) (hz : ∀ g : H, g * r ^ 8 = r ^ 8 * g)
    (hpack : ∀ g ∈ K, ∃ j : ℤ, Packed s t k c r g j)
    (hrpack : Packed s t k c r r 0) : PropertyT K := by
  apply packed_property_aux (restrict hs) (restrict ht) (restrict hk) (restrict hc)
    (⟨r, hr⟩ : K) (restrict_relations hs hsr) (restrict_relations ht htr)
  · exact fun g => Subtype.ext (hz (g : H))
  · intro g
    obtain ⟨j, hj⟩ := hpack (g : H) g.property
    exact ⟨j, restrict_packed hs ht hk hc hr g.property hj⟩
  · exact restrict_packed hs ht hk hc hr hr hrpack

end OrderT
