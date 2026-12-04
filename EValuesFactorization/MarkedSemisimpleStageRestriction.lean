import EValuesFactorization.UnitriangularLogarithm
import EValuesFactorization.UniversalCoverKernelDescent
import WideE.HopfCartier
import WideE.HopfConnectedDomain
import WideE.UnitriangularConnected

/-! The relative arithmetic map over the adjoint quotient descends
through the unitriangular kernel to the same semisimple stage. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

universe u

variable {k A B S J : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [CommRing S] [HopfAlgebra k S] [Algebra.FiniteType k S]
  [CommRing J] [HopfAlgebra k J] [IsDomain J] [Algebra.FiniteType k J]

set_option maxHeartbeats 1300000 in
/-- The marked map descends to the reductive quotient of the upper
character fiber. The unitriangular kernel is integral, so a restriction
over the identity of the lower adjoint stage has to be the identity
already on its finite cover. -/
theorem exists_hopfFactor_of_markedUnitriangularQuotient
    (j : A →ₐc[k] B) (hFin : (j : A →ₐ[k] B).toRingHom.Finite)
    (q : S →ₐc[k] J) (hq : Injective q) {n : ℕ}
    (U : letI := (hopfKernelIdeal_isHopf q).quotientHopf
      UnitriangularHopfPresentation k (J ⧸ hopfKernelIdeal q) n)
    (a : A →ₐc[k] S) (v : B →ₐc[k] J) (hv : v.comp j = q.comp a) :
    ∃ r : B →ₐc[k] S, q.comp r = v ∧ r.comp j = a ∧
      (Injective v → Injective r) ∧ ∀ r' : B →ₐc[k] S, q.comp r' = v → r' = r := by
  let W := J ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k W := (hopfKernelIdeal_isHopf q).quotientHopf
  let π := (hopfKernelIdeal_isHopf q).quotientBialgHom
  letI : Algebra.FiniteType k W := Algebra.FiniteType.of_surjective
    (inferInstance : Algebra.FiniteType k J) (π : J →ₐ[k] W)
    (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal q))
  letI : IsReduced W := hopfIsReduced_of_charZero k W
  letI : ConnectedSpace (PrimeSpectrum W) :=
    unitriangular_connectedSpace U.matrix.val U.comul U.counit U.upper U.diagonal U.generates
  letI : IsDomain W := hopfDomain_of_connected_reduced (k := k) (H := W)
  letI : Module.Finite k (B ⧸ hopfKernelIdeal j) := coverKernel_finite_of_finite j hFin
  let f : B →ₐ[k] W := (π.comp v : B →ₐc[k] W)
  let e := Bialgebra.counitAlgHom k W
  let g : B →ₐ[k] W := (Algebra.ofId k W).comp (Bialgebra.counitAlgHom k B)
  have he : e.comp f = e.comp g := by
    rw [show e.comp f = Bialgebra.counitAlgHom k B from BialgHomClass.counitAlgHom_comp (π.comp v)]
    apply AlgHom.ext
    intro x
    exact (e.commutes (Bialgebra.counitAlgHom k B x)).symm
  have hj : f.comp (j : A →ₐ[k] B) = g.comp (j : A →ₐ[k] B) := by
    apply AlgHom.ext
    intro x
    change π (v (j x)) = algebraMap k W (Bialgebra.counitAlgHom k B (j x))
    rw [show v (j x) = q (a x) from DFunLike.congr_fun hv x]
    have hπ := AlgHom.congr_fun (hopfKernel_mk_precompose q) (a x)
    change π (q (a x)) = algebraMap k W (Bialgebra.counitAlgHom k S (a x)) at hπ
    rw [hπ]
    exact congrArg (algebraMap k W)
      ((AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp a) x).trans
        (AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp j) x).symm)
  have hf := pointed_maps_eq_of_agree_mod_finiteHopfKernel j e f g he hj
  have hKill (x : B) : Ideal.Quotient.mkₐ k (hopfKernelIdeal q) (v x) =
      algebraMap k W (Bialgebra.counitAlgHom k B x) := AlgHom.congr_fun hf x
  obtain ⟨r, hr, hInj, hUnique⟩ := exists_hopfFactor_of_integralQuotientKernel q hq v hKill
  refine ⟨r, hr, BialgHom.ext fun x => hq ?_, hInj, hUnique⟩
  exact (DFunLike.congr_fun hr (j x)).trans (DFunLike.congr_fun hv x)

end

end EValuesFactorization
