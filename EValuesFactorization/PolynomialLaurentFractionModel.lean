import EValuesFactorization.FractionModelScalarExtension
import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.LaurentBigCellWitness
import EValuesFactorization.LaurentSplitBaseChange

/-! Adjoining polynomial coordinates to a compatible Laurent fraction model. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

/-- Separate Laurent variables give a Laurent lattice in their disjoint union. -/
def laurentLatticeTensorEquiv (k ι κ : Type) [CommRing k] :
    LaurentLattice ι k ⊗[k] LaurentLattice κ k ≃ₐ[k] LaurentLattice (ι ⊕ κ) k := by
  let H := ι →₀ ℤ
  let J := κ →₀ ℤ
  let R := LaurentLattice ι k
  let T := AddMonoidAlgebra k (H × J)
  let a := addMonoidAlgebraProdIncl k H J
  letI : Algebra R T := a.toRingHom.toAlgebra
  letI : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  let e := (addMonoidAlgebraBaseChangeEquiv k R J).trans (addMonoidAlgebraProdEquiv k H J).symm
  exact (e.restrictScalars k).trans (AddMonoidAlgebra.domCongr k k Finsupp.sumFinsuppAddEquivProdFinsupp.symm)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Polynomial coordinates can be added to a compatible Laurent fraction
model by inverting the new variables in the model. -/
theorem exists_polynomialTensor_laurentFractionModel
    {k C ι κ : Type} [Field k] [IsAlgClosed k] [CommRing C] [IsDomain C] [Algebra k C]
    (f : C →ₐ[k] LaurentLattice ι k) (v : FractionRing C ≃ₐ[k] FractionRing (LaurentLattice ι k))
    (hv : ∀ a : C, v (algebraMap C (FractionRing C) a) =
      algebraMap (LaurentLattice ι k) (FractionRing (LaurentLattice ι k)) (f a)) :
    ∃ (j : C ⊗[k] MvPolynomial κ k →ₐ[k] LaurentLattice (κ ⊕ ι) k)
      (w : FractionRing (C ⊗[k] MvPolynomial κ k) ≃ₐ[k] FractionRing (LaurentLattice (κ ⊕ ι) k)),
      ∀ a : C ⊗[k] MvPolynomial κ k, w (algebraMap _ (FractionRing (C ⊗[k] MvPolynomial κ k)) a) =
        algebraMap _ (FractionRing (LaurentLattice (κ ⊕ ι) k)) (j a) := by
  let P := MvPolynomial κ k
  let D := LaurentLattice ι k
  let S := LaurentLattice κ k
  let T := LaurentLattice (κ ⊕ ι) k
  letI : IsDomain (C ⊗[k] P) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (D ⊗[k] P) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (P ⊗[k] D) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (S ⊗[k] D) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsScalarTower k P S := laurentLattice_scalarTower
  let g : P →ₐ[k] S := IsScalarTower.toAlgHom k P S
  have hM := laurentMonomialDenominators_le_nonZeroDivisors κ k
  let u := fractionEquivOfLocalModel (k := k) hM (AlgEquiv.refl : S ≃ₐ[k] S)
  have hu (p : P) : u (algebraMap P (FractionRing P) p) = algebraMap S (FractionRing S) (g p) :=
    fractionEquivOfLocalModel_apply hM (AlgEquiv.refl : S ≃ₐ[k] S) p
  obtain ⟨v₁, hv₁⟩ := fractionModel_tensor_right (A := P) f v hv
  obtain ⟨u₁, hu₁⟩ := fractionModel_tensor_right (A := D) g u hu
  let c := Algebra.TensorProduct.comm k D P
  let e := laurentLatticeTensorEquiv k κ ι
  let cF : FractionRing (D ⊗[k] P) ≃ₐ[k] FractionRing (P ⊗[k] D) := IsFractionRing.algEquivOfAlgEquiv c
  let eF : FractionRing (S ⊗[k] D) ≃ₐ[k] FractionRing T := IsFractionRing.algEquivOfAlgEquiv e
  let j₁ := Algebra.TensorProduct.map f (AlgHom.id k P)
  let j₂ := Algebra.TensorProduct.map g (AlgHom.id k D)
  let j := e.toAlgHom.comp (j₂.comp (c.toAlgHom.comp j₁))
  refine ⟨j, ((v₁.trans cF).trans u₁).trans eF, fun a => ?_⟩
  change eF (u₁ (cF (v₁ (algebraMap (C ⊗[k] P) (FractionRing (C ⊗[k] P)) a)))) = _
  rw [hv₁, IsFractionRing.algEquivOfAlgEquiv_algebraMap c, hu₁,
    IsFractionRing.algEquivOfAlgEquiv_algebraMap e]
  rfl

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Base change of a Laurent fraction model gives the same variables over the
larger coefficient field. -/
theorem exists_laurentFractionModel_of_scalarExtension
    {k K C ι : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [CommRing C] [IsDomain C] [Algebra k C] (f : C →ₐ[k] LaurentLattice ι k)
    (v : FractionRing C ≃ₐ[k] FractionRing (LaurentLattice ι k))
    (hv : ∀ a : C, v (algebraMap C (FractionRing C) a) =
      algebraMap (LaurentLattice ι k) (FractionRing (LaurentLattice ι k)) (f a)) :
    ∃ (j : K ⊗[k] C →ₐ[K] LaurentLattice ι K)
      (w : FractionRing (K ⊗[k] C) ≃ₐ[K] FractionRing (LaurentLattice ι K)),
      ∀ a : K ⊗[k] C, w (algebraMap _ (FractionRing (K ⊗[k] C)) a) =
        algebraMap _ (FractionRing (LaurentLattice ι K)) (j a) := by
  let D := LaurentLattice ι k
  let L := LaurentLattice ι K
  letI : Algebra K (C ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (D ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : IsDomain (K ⊗[k] C) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (C ⊗[k] K) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (D ⊗[k] K) := tensorProduct_isDomain_of_isAlgClosed
  let c : K ⊗[k] C ≃ₐ[K] C ⊗[k] K :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm k K C).toRingEquiv) fun _ => rfl
  let d : D ⊗[k] K ≃ₐ[K] K ⊗[k] D :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm k D K).toRingEquiv) fun _ => rfl
  let t : D ⊗[k] K ≃ₐ[K] L := d.trans (addMonoidAlgebraBaseChangeEquiv k K (ι →₀ ℤ))
  let j₀ := Algebra.TensorProduct.map f (AlgHom.id k K)
  let m : C ⊗[k] K →ₐ[K] D ⊗[k] K :=
    { j₀.toRingHom with
      commutes' := fun a => by
        change j₀ ((1 : C) ⊗ₜ[k] a) = (1 : D) ⊗ₜ[k] a
        rw [Algebra.TensorProduct.map_tmul, map_one]
        rfl }
  let j := t.toAlgHom.comp (m.comp c.toAlgHom)
  obtain ⟨v', hv'⟩ := fractionModel_afterScalarExtension (K := K) f v hv
  let cF : FractionRing (K ⊗[k] C) ≃ₐ[K] FractionRing (C ⊗[k] K) := IsFractionRing.algEquivOfAlgEquiv c
  let tF : FractionRing (D ⊗[k] K) ≃ₐ[K] FractionRing L := IsFractionRing.algEquivOfAlgEquiv t
  refine ⟨j, (cF.trans v').trans tF, fun a => ?_⟩
  change tF (v' (cF (algebraMap (K ⊗[k] C) (FractionRing (K ⊗[k] C)) a))) = _
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap c, hv', IsFractionRing.algEquivOfAlgEquiv_algebraMap t]
  rfl

end

end EValuesFactorization
