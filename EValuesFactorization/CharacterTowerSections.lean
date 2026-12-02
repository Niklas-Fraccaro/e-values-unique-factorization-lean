import EValuesFactorization.CharacterTowerRetraction
import EValuesFactorization.Lattice

/-! Compatible torus restrictions and the divisible phase lattice give the
section of the character quotient used in Proposition 5. -/

namespace EValuesFactorization

noncomputable section

open Function

section Exhaustion

variable {k G : Type*} [CommSemiring k] [AddCommGroup G]

/-- An exhaustive ascending union of character groups also exhausts their
group algebra, since every vector has finite support. -/
theorem exists_subgroupGroupAlgebra_stage (V : ℕ → AddSubgroup G) (hV : Monotone V)
    (cover : ∀ x : G, ∃ n, x ∈ V n) (p : AddMonoidAlgebra k G) :
    ∃ (n : ℕ) (q : AddMonoidAlgebra k (V n)),
      AddMonoidAlgebra.mapDomainBialgHom k (V n).subtype q = p := by
  classical
  choose n hn using cover
  let m := p.support.sup n
  have hp : p ∈ addSubgroupAlgebra (V m) := (mem_addSubgroupAlgebra_iff (V m) p).mpr fun a ha =>
    hV (Finset.le_sup (f := n) ha) (hn a)
  obtain ⟨q, hq⟩ := hp
  exact ⟨m, q, hq⟩

end Exhaustion

variable {k G : Type*} [CommRing k] [AddCommGroup G] [DivisibleBy G ℤ]
  {L H : ℕ → Type*} [∀ n, AddCommGroup (L n)] [∀ n, CommRing (H n)]
  [∀ n, HopfAlgebra k (H n)]
  (V : ℕ → AddSubgroup G) (hV : Monotone V)
  (f : ∀ n m, n ≤ m → L n →+ L m) [DirectedSystem L (fun n m h => f n m h)]
  (ι : ∀ n, V n →+ L n)

local notation "K" => AddMonoidAlgebra k
local notation "v" => (fun (n m : ℕ) (h : n ≤ m) => AddSubgroup.inclusion (hV h))
local notation "M" => AddMonoidAlgebra.mapDomainBialgHom k

/-- Every stage admits a Hopf map to the full character algebra. These maps
commute with restriction and equal the original inclusion on all characters. -/
theorem exists_compatible_characterTowerSections
    (cover : ∀ x : G, ∃ n, x ∈ V n)
    (hf : ∀ n m h, Injective (f n m h)) (hi : ∀ n, Injective (ι n))
    (compat : ∀ n m h, (ι m).comp (v n m h) = (f n m h).comp (ι n))
    (b : ∀ n, K (V n) →ₐc[k] H n)
    (t : ∀ n, H n →ₐc[k] K (L n))
    (hbt : ∀ n, (t n).comp (b n) = M (ι n))
    (φ : ∀ n m, n ≤ m → H n →ₐc[k] H m)
    (hφ : ∀ n m h, (t m).comp (φ n m h) = (M (f n m h)).comp (t n)) :
    ∃ s : ∀ n, H n →ₐc[k] K G,
      (∀ n, (s n).comp (b n) = M (V n).subtype) ∧
      ∀ n m h, (s m).comp (φ n m h) = s n := by
  obtain ⟨r, hr, hrf⟩ := exists_compatible_characterLatticeRetractions V hV f ι cover hf hi compat
  refine ⟨fun n => (M (r n)).comp (t n), ?_, ?_⟩
  · intro n
    rw [BialgHom.comp_assoc, hbt, ← AddMonoidAlgebra.mapDomainBialgHom_comp, hr]
  · intro n m h
    rw [BialgHom.comp_assoc, hφ, ← BialgHom.comp_assoc,
      ← AddMonoidAlgebra.mapDomainBialgHom_comp, hrf]

end

end EValuesFactorization
