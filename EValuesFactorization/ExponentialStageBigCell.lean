import EValuesFactorization.ActualStageBigCell
import EValuesFactorization.PolynomialLaurentFractionModel

/-! Principal big cells in finite stages with exponential lattice coordinates. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul finiteCoordinateRing finiteCoordinateScalar

set_option maxHeartbeats 1300000 in
/-- Adjoining a finite Laurent lattice extends the torus coordinates of the
principal big cell without changing its original denominator. -/
theorem HasLaurentBigCell.tensor_laurentLattice
    {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (h : HasLaurentBigCell k A) (l : ℕ) :
    HasLaurentBigCell k (A ⊗[k] LaurentLattice (Fin l) k) := by
  obtain ⟨s, hs, r, n, ⟨e⟩⟩ := h.exists_mixedChart
  let R := LaurentLattice (Fin r) k
  let L := LaurentLattice (Fin l) k
  let P := MvPolynomial (Fin n) k
  let T := MvPolynomial (Fin n) R
  let S := Localization.Away s
  let V := S ⊗[k] L
  let U := A ⊗[k] L
  let j : U →ₐ[k] V := Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom k A S) (AlgHom.id k L)
  letI : Algebra U V := j.toRingHom.toAlgebra
  letI : IsScalarTower k U V := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let d := algebraMap A U s
  letI : IsLocalization.Away d V := WideE.constantTensor_isLocalizationAway s
  let f := (IsLocalization.algEquiv (Submonoid.powers d) (Localization.Away d) V).restrictScalars k
  let g := Algebra.TensorProduct.congr e (AlgEquiv.refl : L ≃ₐ[k] L)
  let t : T ≃ₐ[k] R ⊗[k] P :=
    ((MvPolynomial.algebraTensorAlgEquiv k R).restrictScalars k).symm
  let v : T ⊗[k] L ≃ₐ[k] (L ⊗[k] R) ⊗[k] P :=
    (Algebra.TensorProduct.comm k T L).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[k] L) t).trans
        (Algebra.TensorProduct.assoc k L R P).symm)
  let η := Fin l ⊕ Fin r
  let z := AddMonoidAlgebra.domCongr k k
    (Finsupp.domCongr (Fintype.equivFin η) : (η →₀ ℤ) ≃+ (Fin (Fintype.card η) →₀ ℤ))
  let w := (laurentLatticeTensorEquiv k (Fin l) (Fin r)).trans z
  let a := Algebra.TensorProduct.congr w (AlgEquiv.refl : P ≃ₐ[k] P)
  let b := (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k
    (LaurentLattice (Fin (Fintype.card η)) k)).restrictScalars k
  letI : Module.Free k A := Module.Free.of_divisionRing k A
  have hi : Function.Injective (algebraMap A U) :=
    Algebra.TensorProduct.includeLeft_injective (S := A) (algebraMap k L).injective
  have hd : d ≠ 0 := fun hzero => hs (hi (hzero.trans ((algebraMap A U).map_zero).symm))
  exact hasLaurentBigCell_of_mixedChart hd (f.trans (g.trans (v.trans (a.trans b))))

private theorem hasLaurentBigCell_of_latticeModel
    {k A X : Type} [Field k] [CommRing A] [CommRing X] [Algebra k A] [Algebra k X]
    {l : ℕ} (u : LaurentLattice (Fin l) k ≃ₐ[k] X) (h : HasLaurentBigCell k A) :
    HasLaurentBigCell k (X ⊗[k] A) := by
  let e := (Algebra.TensorProduct.comm k A (LaurentLattice (Fin l) k)).trans
    (Algebra.TensorProduct.congr u (AlgEquiv.refl : A ≃ₐ[k] A))
  exact (h.tensor_laurentLattice l).of_equiv e

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local instance exponentialStageCoefficients : Algebra k B := exponentialAlgebra.algebra
local instance exponentialStageGroundClosed : IsAlgClosed k :=
  StrictEUnit.stage17_algebraicTaylorField_isAlgClosed
local instance exponentialStageLattice (H : AddSubgroup k) :
    Algebra k (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra

set_option maxHeartbeats 2050000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- Each embedded finite value-ring stage, including its finite exponential
lattice, has a principal Laurent big cell. -/
theorem FiniteValueStageTower.stage_hasLaurentBigCell
    {E C J : Type} [CommRing E] [CommRing C] [Algebra k E] [Algebra k C]
    {e : ValueStageChart k B E C J} {F : SemisimpleTensorCoordinates k C}
    (T : FiniteValueStageTower e F.factor) (n : ℕ) :
    HasLaurentBigCell k (T.stage n) := by
  let A := finiteValueCoordinateAlgebra F.factor (T.polynomialSupport n) (T.factors n)
  obtain ⟨l, ⟨u⟩⟩ :=
    exponentialSubgroup_exists_integer_exponent_model (T.lattice n) (T.lattice_fg n) exponentialIndependence
  let X := exponentialSubgroupAlgebra (T.lattice n)
  have hA : HasLaurentBigCell k A :=
    F.finiteCoordinate_hasLaurentBigCell (T.polynomialSupport n) (T.factors n)
  have hX : HasLaurentBigCell k (X ⊗[k] A) :=
    hasLaurentBigCell_of_latticeModel (A := A) (X := X) u hA
  exact hX.of_equiv (T.stageEquiv n)

end

end EValuesFactorization
