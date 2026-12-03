import EValuesFactorization.CharacterKernelReductiveQuotient
import EValuesFactorization.FactorialHopfCoverComparison
import EValuesFactorization.FiniteHopfCoverFromKernel
import EValuesFactorization.RealizedAdjointStageFactorial

/-! Realization over the proper adjoint quotient yields factoriality on
the literal character kernels at the two original stages. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k D Q B H J K T T' : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing J] [HopfAlgebra k J] [Field K] [Algebra k K]
  [CommRing T] [HopfAlgebra k T] [CommRing T'] [HopfAlgebra k T']

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- A factorial adjoint cover realized in the later group combines with the
unitriangular kernel of the old group after passing to both character kernels. -/
theorem exists_factorialCharacterKernelStage_of_realizedAdjointCover
    (q : Q →ₐc[k] H) (hq : Injective q)
    {n : ℕ} (U : letI := (hopfKernelIdeal_isHopf q).quotientHopf
      UnitriangularHopfPresentation k (H ⧸ hopfKernelIdeal q) n)
    (i : D →ₐc[k] Q)
    (j : D →ₐc[k] B) (hj : Injective j) (hFin : (j : D →ₐ[k] B).toRingHom.Finite)
    (hUnits : ∀ u : Dˣ, ∃ a : k, algebraMap k D a = (u : D))
    (hB : UniqueFactorizationMonoid B) (hKB : UniqueFactorizationMonoid (K ⊗[k] B))
    (t : H →ₐc[k] J) (v : B →ₐc[k] J) (hSquare : v.comp j = t.comp (q.comp i))
    (c : T →ₐc[k] Q) (b : T →ₐc[k] H) (b' : T' →ₐc[k] J)
    (hc : q.comp c = b) (w : T →ₐc[k] T') (hw : t.comp b = b'.comp w)
    [IsDomain (H ⧸ hopfKernelIdeal b)] [IsDomain (J ⧸ hopfKernelIdeal b')]
    (hi : letI := (hopfKernelIdeal_isHopf c).quotientHopf
      Injective ((hopfKernelIdeal_isHopf c).quotientBialgHom.comp i))
    (hKer : letI := (hopfKernelIdeal_isHopf c).quotientHopf
      Module.Finite k ((Q ⧸ hopfKernelIdeal c) ⧸
        hopfKernelIdeal ((hopfKernelIdeal_isHopf c).quotientBialgHom.comp i)))
    (ht : letI := (hopfKernelIdeal_isHopf b).quotientHopf
      letI := (hopfKernelIdeal_isHopf b').quotientHopf
      Injective (hopfKernelMap b b' t w hw)) :
    letI := (hopfKernelIdeal_isHopf b).quotientHopf
    letI := (hopfKernelIdeal_isHopf b').quotientHopf
    ∃ S : Subalgebra k (J ⧸ hopfKernelIdeal b'),
      (hopfKernelMap b b' t w hw : (H ⧸ hopfKernelIdeal b) →ₐ[k] (J ⧸ hopfKernelIdeal b')).range ≤ S ∧
      IsFactorialHopfStage K S := by
  let Q₀ := Q ⧸ hopfKernelIdeal c
  let H₀ := H ⧸ hopfKernelIdeal b
  let J₀ := J ⧸ hopfKernelIdeal b'
  letI : HopfAlgebra k Q₀ := (hopfKernelIdeal_isHopf c).quotientHopf
  letI : HopfAlgebra k H₀ := (hopfKernelIdeal_isHopf b).quotientHopf
  letI : HopfAlgebra k J₀ := (hopfKernelIdeal_isHopf b').quotientHopf
  let π := (hopfKernelIdeal_isHopf c).quotientBialgHom
  let ρ := (hopfKernelIdeal_isHopf b).quotientBialgHom
  let ρ' := (hopfKernelIdeal_isHopf b').quotientBialgHom
  let i₀ : D →ₐc[k] Q₀ := π.comp i
  let t₀ : H₀ →ₐc[k] J₀ := hopfKernelMap b b' t w hw
  let v₀ : B →ₐc[k] J₀ := ρ'.comp v
  letI : Algebra.FiniteType k Q₀ :=
    Algebra.FiniteType.of_surjective inferInstance (π : Q →ₐ[k] Q₀) Ideal.Quotient.mk_surjective
  letI : Algebra.FiniteType k H₀ :=
    Algebra.FiniteType.of_surjective inferInstance (ρ : H →ₐ[k] H₀) Ideal.Quotient.mk_surjective
  obtain ⟨q₀, hq₀, hqSq, ⟨U₀⟩⟩ :=
    exists_unitriangularCharacterKernelProjection q hq c b hc U
  letI : IsDomain Q₀ := Function.Injective.isDomain (q₀ : Q₀ →ₐ[k] H₀) hq₀
  letI : Module.Finite k (Q₀ ⧸ hopfKernelIdeal i₀) := hKer
  letI : UniqueFactorizationMonoid B := hB
  have hFin₀ := finite_of_finiteHopfKernel i₀ hi
  obtain ⟨l, hl, hFinL, hLift⟩ := exists_hopfLift_of_factorialFiniteHopfCover
    j i₀ hj hi hFin hFin₀ hUnits
  have htSq : t₀.comp ρ = ρ'.comp t := rfl
  have hSquare₀ : (v₀.comp l).comp i₀ = (t₀.comp q₀).comp i₀ := by
    apply BialgHom.ext
    intro x
    change ρ' (v (l (i₀ x))) = t₀ (q₀ (π (i x)))
    rw [show l (i₀ x) = j x from DFunLike.congr_fun hLift x,
      show q₀ (π (i x)) = ρ (q (i x)) from DFunLike.congr_fun hqSq (i x),
      show t₀ (ρ (q (i x))) = ρ' (t (q (i x))) from DFunLike.congr_fun htSq (q (i x))]
    exact congrArg ρ' (DFunLike.congr_fun hSquare x)
  exact exists_factorialHopfStage_of_realizedAdjointSquare
    i₀ l hl hFinL q₀ hq₀ U₀ t₀ v₀ ht hSquare₀ hB hKB

end

end EValuesFactorization
