import EValuesFactorization.PVConstantBaseChange

/-! A differential multiplication chart determines the affine PV torsor. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct

/-- A linear differential chart with exact constants gives the affine Hopf
torsor of its relative coordinate algebra. The Hopf laws are inherited from
the relative tensor square. -/
theorem exists_affineHopfTorsor_of_differentialChart
    {k B S H : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H] [Nontrivial S]
    [Algebra k B] [Algebra k S] [Algebra k H] [Algebra B S] [IsScalarTower k B S]
    [Module.FaithfullyFlat B S] [Algebra.FiniteType k H]
    (dB : Derivation k B B) (dS : Derivation k S S)
    (hS : ∀ b, dS (algebraMap B S b) = algebraMap B S (dB b))
    (e : (S ⊗[k] H) ≃ₐ[S] S ⊗[B] S)
    (he : ∀ z, relativeTensorDerivation dB dS hS (e z) = e (tensorDerivation dS z))
    (hC : ∀ s, dS s = 0 → ∃ c : k, algebraMap k S c = s) :
    ∃ m : Function.Bijective (pvConstantMultiplication dB dS hS),
      letI := pvConstantHopfAlgebra dB dS hS m hC
      ∃ X : AffineHopfTorsor k B S (pvConstantAlgebra dB dS hS),
        (∀ s, tensorDerivation dS (X.coaction s) = X.coaction (dS s)) ∧
        ∀ h : H, X.chart ((1 : S) ⊗ₜ[k] pvConstantChartEquiv dB dS hS e he hC h) =
          e ((1 : S) ⊗ₜ[k] h) := by
  let m := pvConstantMultiplication_bijective_of_chart dB dS hS e he hC
  letI := pvConstantHopfAlgebra dB dS hS m hC
  let M := AlgEquiv.ofBijective (pvConstantMultiplication dB dS hS) m
  let X : AffineHopfTorsor k B S (pvConstantAlgebra dB dS hS) :=
    { coaction := inverseMultiplicationCoaction M
      coassociative := inverseMultiplicationCoaction_coassoc dB dS hS m hC
      counital := candidateCounit_identity dB dS hS hC m
      canonical_bijective := relativeCandidateCanonical_bijective M
      faithfullyFlat := inferInstance
      group_finiteType := (inferInstance : Algebra.FiniteType k H).equiv
        (pvConstantChartEquiv dB dS hS e he hC) }
  refine ⟨m, X, inverseMultiplicationCoaction_differential dB dS hS m, fun h => ?_⟩
  have hChart (z : S ⊗[k] pvConstantAlgebra dB dS hS) : X.chart z = M z := by
    apply X.chart.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    symm
    change relativeCandidateCanonical (inverseMultiplicationCoaction M) (M z) = z
    rw [relativeCandidateCanonical_eq_inverse]
    exact M.symm_apply_apply z
  rw [hChart]
  exact pvConstantChartEquiv_multiplication dB dS hS e he hC ((1 : S) ⊗ₜ[k] h)

end EValuesFactorization
