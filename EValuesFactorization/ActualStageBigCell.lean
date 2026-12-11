import EValuesFactorization.ActualLaurentBigCell
import EValuesFactorization.ActualValueStageGeometry
import EValuesFactorization.LaurentBigCellBaseChange
import EValuesFactorization.LaurentBigCellTensor
import Mathlib.RingTheory.MvPolynomial.Localization

/-! The big cells of the finite polynomial and semisimple coordinate stages. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul
attribute [local instance 4000] finiteCoordinateRing finiteCoordinateScalar
set_option synthInstance.maxHeartbeats 130000

private theorem hasLaurentBigCell_mvPolynomial
    {k A ι : Type} [Field k] [CommRing A] [Algebra k A] [Fintype ι]
    (h : HasLaurentBigCell k A) : HasLaurentBigCell k (MvPolynomial ι A) := by
  obtain ⟨s, hs, r, n, ⟨e⟩⟩ := h.exists_mixedChart
  let R := LaurentLattice (Fin r) k
  let L := Localization.Away s
  let W := MvPolynomial ι A
  let Z := MvPolynomial ι L
  let ds : W := MvPolynomial.C s
  letI : Algebra W Z := MvPolynomial.algebraMvPolynomial
  letI : IsScalarTower k W Z := IsScalarTower.of_algebraMap_eq fun a => by
    change (MvPolynomial.C (algebraMap k L a) : Z) =
      MvPolynomial.map (algebraMap A L) (MvPolynomial.C (algebraMap k A a))
    rw [MvPolynomial.map_C, IsScalarTower.algebraMap_apply k A L]
  letI : IsLocalization.Away ds Z := by
    have h' := MvPolynomial.isLocalization (σ := ι) (Submonoid.powers s) L
    rwa [Submonoid.map_powers] at h'
  let u := (IsLocalization.algEquiv (Submonoid.powers ds) (Localization.Away ds) Z).restrictScalars k
  let v := MvPolynomial.mapAlgEquiv (σ := ι) e
  let w := (MvPolynomial.sumAlgEquiv R ι (Fin n)).symm.restrictScalars k
  let q := (MvPolynomial.renameEquiv R (Fintype.equivFin (ι ⊕ Fin n))).restrictScalars k
  exact hasLaurentBigCell_of_mixedChart (MvPolynomial.C_ne_zero.mpr hs)
    (u.trans (v.trans (w.trans q)))

set_option maxHeartbeats 1300000 in
/-- The polynomial and marked simple factors on the chosen finite supports
have a principal big cell in their original tensor coordinate algebra. -/
theorem SemisimpleTensorCoordinates.finiteCoordinate_hasLaurentBigCell
    {k C J : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing C] [Algebra k C]
    (F : SemisimpleTensorCoordinates k C) (s : Finset J) (t : Finset F.index) :
    HasLaurentBigCell k (finiteValueCoordinateAlgebra F.factor s t) := by
  classical
  let T := ⨂[k] i : t, F.factor i.val
  obtain ⟨d, hd, r, n, ⟨e⟩⟩ :=
    exists_mixedChart_finiteTensor (A := fun i : t => ↥(F.factor i.val))
      (fun i => F.factor_hasLaurentBigCell i.val)
  have h : HasLaurentBigCell k T := hasLaurentBigCell_of_mixedChart hd e
  letI : Algebra T (T ⊗[k] MvPolynomial s k) := Algebra.TensorProduct.leftAlgebra
  let u : finiteValueCoordinateAlgebra F.factor s t ≃ₐ[k] MvPolynomial s T :=
    (Algebra.TensorProduct.comm k (MvPolynomial s k) T).trans
      ((MvPolynomial.algebraTensorAlgEquiv k T).restrictScalars k)
  exact (hasLaurentBigCell_mvPolynomial (ι := s) h).of_equiv u.symm

set_option maxHeartbeats 1300000 in
/-- Every chosen finite stage of the polynomial and semisimple coordinates
has a principal Laurent big cell over any extension of the constants. -/
theorem SemisimpleTensorCoordinates.finiteCoordinate_geometricBigCell
    {k C J Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing C] [Algebra k C]
    [Field Ω] [Algebra k Ω]
    (F : SemisimpleTensorCoordinates k C) (s : Finset J) (t : Finset F.index) :
    HasLaurentBigCell Ω (Ω ⊗[k] finiteValueCoordinateAlgebra F.factor s t) := by
  obtain ⟨d, hd, r, n, ⟨e⟩⟩ := (F.finiteCoordinate_hasLaurentBigCell s t).exists_mixedChart
  obtain ⟨u⟩ := exists_mixedChart_scalarExtension (Ω := Ω) e
  let A := finiteValueCoordinateAlgebra F.factor s t
  let j : A →ₐ[k] Ω ⊗[k] A := Algebra.TensorProduct.includeRight
  letI : Module.Free k A := Module.Free.of_divisionRing k A
  letI : Module.Flat k A := Module.Flat.of_free
  have hi : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k Ω).injective
  exact hasLaurentBigCell_of_mixedChart (fun h => hd (hi (h.trans j.map_zero.symm))) u

end

end EValuesFactorization
