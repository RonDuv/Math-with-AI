import Problem
import Schedule.Basics

/-! Realize two rational laws by nested finite sets over each supported group element. -/

set_option autoImplicit false
namespace LiouvilleProblem.Cayley
open Tensor.Schedule

variable {G : Type} [Group G] {p q : G →₀ ℝ}

/-- Clearing denominators on a finite support gives positive integer multiplicities. -/
private theorem counts (hp : Admissible p) (rp : ∀ x, RatReal (p x)) :
    ∃ (D : ℝ) (m : G → ℕ), 0 < D ∧ ∀ g ∈ p.support, 0 < m g ∧ (m g : ℝ) = D * p g := by
  choose r hr using rp
  let d := ∏ g ∈ p.support, (r g).den
  have hd : 0 < d := Finset.prod_pos fun g _ => (r g).den_pos
  refine ⟨d, fun g => (d / (r g).den) * (r g).num.natAbs, by exact_mod_cast hd, ?_⟩
  intro g hg
  have hx := (hp.1 g).lt_of_ne (Finsupp.mem_support_iff.mp hg).symm
  have hnum := Rat.num_pos.mpr (Rat.cast_pos.mp ((hr g).symm ▸ hx : 0 < (r g : ℝ)))
  have hdiv : (r g).den ∣ d := Finset.dvd_prod_of_mem (fun x => (r x).den) hg
  refine ⟨Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hd hdiv) (r g).den_pos)
    (Int.natAbs_pos.mpr hnum.ne'), ?_⟩
  have he : (r g).num.natAbs = (p g * (r g).den : ℝ) := by
    have hne : ((r g).den : ℝ) ≠ 0 := by exact_mod_cast (r g).den_ne_zero
    rw [← hr g, Rat.cast_def, div_mul_cancel₀ _ hne, ← Int.cast_natCast (R := ℝ),
      Int.natAbs_of_nonneg hnum.le]
  dsimp only
  rw [Nat.cast_mul, he, mul_comm (p g), ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdiv]

/-- The second law can be scaled up uniformly until its multiplicity at every
atom dominates the first. A sufficiently large binary cube then holds both fibers. -/
theorem nested_fibers (hp : Admissible p) (hq : Admissible q) (hs : p.support = q.support)
    (rp : ∀ x, RatReal (p x)) (rq : ∀ x, RatReal (q x)) :
    ∃ (V : Type) (_ : CommGroup V) (_ : Fintype V) (F H : G → Finset V) (D E : ℝ),
      (∀ v : V, v*v = 1) ∧ 0 < D ∧ 0 < E ∧
      (∀ g ∈ p.support, ((F g).card : ℝ) = D * p g) ∧
      (∀ g ∈ q.support, ((H g).card : ℝ) = E * q g) ∧
      (∀ g ∈ p.support, F g ⊆ H g) := by
  classical
  obtain ⟨D, m, hD, hm⟩ := counts hp rp
  obtain ⟨E, n, hE, hn⟩ := counts hq rq
  let k := p.support.sup m + 1
  let N := p.support.sup fun g => k * n g
  let V := Fin N → Multiplicative (ZMod 2)
  have hV : N ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_multiplicative,
      ZMod.card]
    exact N.lt_two_pow_self.le
  have pairs (g : G) (hg : g ∈ p.support) :
      ∃ F H : Finset V, F.card = m g ∧ H.card = k * n g ∧ F ⊆ H := by
    have hmn : m g ≤ k * n g :=
      (Finset.le_sup (f := m) hg).trans ((Nat.le_succ _).trans
        (Nat.le_mul_of_pos_right k (hn g (hs ▸ hg)).1))
    have hnk : k * n g ≤ N := Finset.le_sup (f := fun x => k * n x) hg
    obtain ⟨H, _, hH⟩ := Finset.exists_subset_card_eq (hnk.trans hV)
    obtain ⟨F, hsub, hF⟩ := Finset.exists_subset_card_eq (show m g ≤ H.card by rwa [hH])
    exact ⟨F, H, hF, hH, hsub⟩
  choose! F H hF hH hsub using pairs
  refine ⟨V, inferInstance, inferInstance, F, H, D, k * E, ?_, hD, ?_, ?_, ?_, hsub⟩
  · intro v
    funext i
    exact (show ∀ a : Multiplicative (ZMod 2), a * a = 1 by decide) (v i)
  · exact mul_pos (by exact_mod_cast Nat.succ_pos (p.support.sup m)) hE
  · intro g hg
    rw [hF g hg, (hm g hg).2]
  · intro g hg
    rw [hH g (hs.symm ▸ hg), Nat.cast_mul, (hn g hg).2, mul_assoc]

end LiouvilleProblem.Cayley
