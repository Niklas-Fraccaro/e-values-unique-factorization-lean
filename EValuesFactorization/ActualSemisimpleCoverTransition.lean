import EValuesFactorization.MarkedSemisimpleStageRestriction
import EValuesFactorization.SemisimpleStageCoverEmbedding

/-! The marked ambient arithmetic map induces the exact transition
into the later semisimple stage and on its universal cover. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

universe u

variable {k A B C D S J H₀ H₁ : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]
  [CommRing C] [HopfAlgebra k C] [IsDomain C] [Algebra.FiniteType k C]
  [CommRing D] [HopfAlgebra k D] [IsDomain D]
  [CommRing S] [HopfAlgebra k S] [IsDomain S] [Algebra.FiniteType k S]
  [CommRing J] [HopfAlgebra k J] [IsDomain J] [Algebra.FiniteType k J]
  [CommRing H₀] [HopfAlgebra k H₀] [CommRing H₁] [HopfAlgebra k H₁]

set_option maxHeartbeats 1300000 in
/-- The marked realization in the ambient upper numerical stage restricts
to its character fiber and descends uniquely through the unitriangular
projection. It realizes the lower universal cover as a Hopf subalgebra
of the same upper semisimple stage. -/
theorem IsUniversalFiniteHopfCover.exists_semisimpleEmbedding_of_markedTransition
    {jUpper : C →ₐc[k] D} (hUpper : IsUniversalFiniteHopfCover jUpper)
    {jLower : A →ₐc[k] B} (hLower : IsUniversalFiniteHopfCover jLower)
    (iUpper : C →ₐc[k] S) (hIUpper : Injective iUpper)
    (hUpperFinite : (iUpper : C →ₐ[k] S).toRingHom.Finite)
    (g : S →ₐc[k] J) (hg : Injective g) {n : ℕ}
    (U : letI := (hopfKernelIdeal_isHopf g).quotientHopf
      UnitriangularHopfPresentation k (J ⧸ hopfKernelIdeal g) n)
    (t : A →ₐc[k] C) (ht : Injective t)
    (iLower : A →ₐc[k] H₀) (tAmbient : H₀ →ₐc[k] H₁) (ρ : H₁ →ₐc[k] J)
    (v : B →ₐc[k] H₁) (hMarked : v.comp jLower = tAmbient.comp iLower)
    (hAdjoint : ρ.comp (tAmbient.comp iLower) = g.comp (iUpper.comp t)) :
    ∃ r : B →ₐc[k] S, Injective r ∧ g.comp r = ρ.comp v ∧ r.comp jLower = iUpper.comp t ∧
      ∃ (q : S →ₐc[k] D) (p : B →ₐc[k] D),
        IsUniversalFiniteHopfCover q ∧ q.comp iUpper = jUpper ∧
        Injective p ∧ p.comp jLower = jUpper.comp t ∧ p = q.comp r ∧
        ∀ x : B, Ideal.Quotient.mkₐ k (hopfKernelIdeal q) (p x) =
          algebraMap k (D ⧸ hopfKernelIdeal q) (Bialgebra.counitAlgHom k B x) := by
  have hRestricted : (ρ.comp v).comp jLower = g.comp (iUpper.comp t) := by
    rw [BialgHom.comp_assoc, hMarked, hAdjoint]
  obtain ⟨r, hr, hBase, _, _⟩ :=
    exists_hopfFactor_of_markedUnitriangularQuotient jLower hLower.2.1 g hg U
      (iUpper.comp t) (ρ.comp v) hRestricted
  obtain ⟨hrInj, hp⟩ := hUpper.exists_compatibleSemisimpleStageEmbedding
    jLower hLower.1 hLower.2.1 iUpper hIUpper hUpperFinite t ht r hBase
  exact ⟨r, hrInj, hr, hBase, hp⟩

end

end EValuesFactorization
