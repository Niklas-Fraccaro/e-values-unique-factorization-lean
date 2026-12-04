import EValuesFactorization.UniversalFiniteHopfCoverBaseMap
import EValuesFactorization.UniversalCoverKernelDescent

/-! The marked arithmetic transition makes a lower universal cover
embed in an upper semisimple stage over the original adjoint map. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

universe u

variable {k A B C D S : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]
  [CommRing C] [HopfAlgebra k C] [IsDomain C] [Algebra.FiniteType k C]
  [CommRing D] [HopfAlgebra k D] [IsDomain D]
  [CommRing S] [HopfAlgebra k S] [IsDomain S] [Algebra.FiniteType k S]

omit [IsDomain C] [Algebra.FiniteType k C] in
set_option maxHeartbeats 1300000 in
/-- Restricting the upper universal cover along an intermediate finite
cover preserves its universal property. -/
theorem IsUniversalFiniteHopfCover.exists_universal_over_finiteCover
    {j : C →ₐc[k] D} (h : IsUniversalFiniteHopfCover j)
    (i : C →ₐc[k] S) (hi : Injective i) (hFin : (i : C →ₐ[k] S).toRingHom.Finite) :
    ∃ q : S →ₐc[k] D, IsUniversalFiniteHopfCover q ∧ q.comp i = j := by
  obtain ⟨q, hq, hqFin, hSq, _⟩ := h.2.2 S i hi hFin
  have hKernel := coverKernel_finite_of_finite i hFin
  refine ⟨q, ⟨hq, hqFin, ?_⟩, hSq⟩
  intro E _ _ _ _ g hg hgFin
  obtain ⟨f, hf, hfFin, hfComp, hfUnique⟩ :=
    h.2.2 E (g.comp i) (hg.comp hi) (hgFin.comp hFin)
  letI : Module.Finite k (S ⧸ hopfKernelIdeal i) := hKernel
  have hfg : f.comp g = q := by
    apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel i
    rw [BialgHom.comp_assoc, hfComp, hSq]
  refine ⟨f, hf, hfFin, hfg, fun f' hf' => hfUnique f' ?_⟩
  rw [← BialgHom.comp_assoc, hf', hSq]

set_option maxHeartbeats 1300000 in
/-- The given arithmetic restriction already embeds the lower cover in
the upper semisimple stage. Its pullback is the unique lift on universal
covers, so the latter projection is trivial on the entire marked upper
scheme-theoretic kernel. -/
theorem IsUniversalFiniteHopfCover.exists_compatibleSemisimpleStageEmbedding
    {jUpper : C →ₐc[k] D} (hUpper : IsUniversalFiniteHopfCover jUpper)
    (jLower : A →ₐc[k] B) (hLower : Injective jLower)
    (hLowerFinite : (jLower : A →ₐ[k] B).toRingHom.Finite)
    (iUpper : C →ₐc[k] S) (hIUpper : Injective iUpper)
    (hUpperFinite : (iUpper : C →ₐ[k] S).toRingHom.Finite)
    (t : A →ₐc[k] C) (ht : Injective t)
    (r : B →ₐc[k] S) (hr : r.comp jLower = iUpper.comp t) :
    Injective r ∧
      ∃ (q : S →ₐc[k] D) (p : B →ₐc[k] D),
        IsUniversalFiniteHopfCover q ∧ q.comp iUpper = jUpper ∧
        Injective p ∧ p.comp jLower = jUpper.comp t ∧ p = q.comp r ∧
        ∀ x : B, Ideal.Quotient.mkₐ k (hopfKernelIdeal q) (p x) =
          algebraMap k (D ⧸ hopfKernelIdeal q) (Bialgebra.counitAlgHom k B x) := by
  obtain ⟨q, hq, hqComp⟩ := hUpper.exists_universal_over_finiteCover iUpper hIUpper hUpperFinite
  obtain ⟨p, hpComp, hpInj, _⟩ := hUpper.exists_lift_over_baseMap jLower hLower hLowerFinite t
  have hp : p.comp jLower = q.comp (iUpper.comp t) := by
    rw [← BialgHom.comp_assoc, hqComp, hpComp]
  obtain ⟨he, hInject, hKernel⟩ :=
    finiteCover_projection_eq_of_common_quotient jLower hLowerFinite q (iUpper.comp t) p r hp hr
  exact ⟨hInject (hpInj ht), q, p, hq, hqComp, hpInj ht, hpComp, he, hKernel⟩

end

end EValuesFactorization
