import EValuesFactorization.ActualPrincipalGaussChart
import EValuesFactorization.FiniteHopfCoverInputs
import EValuesFactorization.FiniteSupportLaurentFraction
import EValuesFactorization.LaurentBigCellWitness
import EValuesFactorization.MarkedSemisimpleFactors
import WideE.ReductiveCartanTorus
import WideE.RootBaseExistence

/-! Laurent cells of the actual simple coordinate factors. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The principal Gauss chart of a semisimple coordinate algebra has polynomial
unipotent coordinates and a finite-rank Laurent torus. -/
theorem hasLaurentBigCell_of_killingLie
    {k H : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
    [IsKilling k (hopfInvariantDerivations k H)] : HasLaurentBigCell k H := by
  classical
  let g := hopfInvariantDerivations k H
  let S : LieIdeal k g := ⊤
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  letI : FiniteDimensional k g := (hopfLieVectorInvariantDerivations (k := k) (H := H)).finiteDimensional
  letI : FiniteDimensional k S := FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
  letI : IsKilling k S := (LieIdeal.topEquiv : S ≃ₗ⁅k⁆ g).symm.isKilling
  have hZero : center k g = ⊥ := LieAlgebra.center_eq_bot k g
  have hCompl : IsCompl S (center k g) := hZero.symm ▸ isCompl_top_bot
  obtain ⟨n, U, hΔ, hε, hGen⟩ := exists_generatingHopfMatrix k H
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := k) (L := S)
  let C := LieSubalgebra.engel k x
  letI : C.IsCartanSubalgebra := hx
  letI : IsTriangularizable k C S := inferInstance
  obtain ⟨b⟩ := rootSystem_nonempty_base (LieAlgebra.IsKilling.rootSystem C)
  obtain ⟨_, _, P₀, d, π, hπ, hTorus, hLift₀, rank, ⟨basis⟩⟩ :=
    exists_diagonalTorus_of_reductiveCartan U hΔ hε hGen
      (fun z hz _ => (LieSubmodule.mem_bot z).mp (hZero ▸ hz)) S hCompl C
  let V := conjugateMatrixUnit P₀ U
  obtain ⟨hΔV, hεV⟩ := conjugateMatrixUnit_hopf P₀ U hΔ hε
  have hGenV := conjugateMatrixUnit_generating P₀ U hGen
  let Λ := diagonalCharacterLattice d
  let Q := diagonalWeightAlgebra k d
  letI : NoZeroSMulDivisors ℤ k := NoZeroSMulDivisors.int_of_charZero k k
  let torus : Q ≃ₐ[k] AddMonoidAlgebra k Λ :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := Λ)).symm
  let eT := torus.trans (AddMonoidAlgebra.domCongr k k basis.repr.toAddEquiv)
  letI : IsDomain Q := Equiv.isDomain eT.toRingEquiv
  have hOff (a j : Fin n) (h : a ≠ j) : π (V.val a j) = 0 := (hTorus a j).trans (if_neg h)
  have hLift (z : C) : ∃ v : hopfInvariantDerivations k Q, hopfInvariantDerivationsMap π v = S.incl z := by
    simpa only [cartanCenterDirection, ZeroMemClass.coe_zero, add_zero] using hLift₀ z 0
  have hCenter (z : center k g) : ∃ v : hopfInvariantDerivations k Q,
      hopfInvariantDerivationsMap π v = z.val := by
    simpa only [cartanCenterDirection, ZeroMemClass.coe_zero, zero_add] using hLift₀ 0 z
  obtain ⟨w, _, hεf, l, r, chart, ⟨cL⟩, ⟨cR⟩, _⟩ :=
    exists_actualPrincipalGaussChart V hΔV hεV hGenV S C b hCompl π hπ hOff hLift hCenter
  let s := blockLeadingDetProduct (OrderDual.toDual ∘ w) V.val
  have hs : s ≠ 0 := by
    intro h
    have he : Bialgebra.counitAlgHom k H s = 1 := hεf
    rw [h, map_zero] at he
    exact zero_ne_one he
  refine hasLaurentBigCell_of_localized_tensor cL cR basis s hs ?_
  exact chart.trans (Algebra.TensorProduct.congr
    (Algebra.TensorProduct.congr (AlgEquiv.refl) torus) (AlgEquiv.refl))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 125000 in
/-- Every chosen simple factor in the actual value-ring chart has a principal
Laurent big cell with the original factor embedding. -/
theorem SemisimpleTensorCoordinates.factor_hasLaurentBigCell
    {k R : Type} [Field k] [CharZero k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    (F : SemisimpleTensorCoordinates k R) (i : F.index) : HasLaurentBigCell k (F.factor i) := by
  obtain ⟨G, ⟨e⟩⟩ := F.model i
  letI := G.ring
  letI := G.hopf
  letI := G.integral
  letI := G.finiteType
  letI := G.simpleLie
  letI : FiniteDimensional k (HopfCotangent k G.carrier) := hopfCotangent_finiteDimensional k G.carrier
  letI : FiniteDimensional k (hopfInvariantDerivations k G.carrier) :=
    (hopfLieVectorInvariantDerivations (k := k) (H := G.carrier)).finiteDimensional
  letI : IsKilling k (hopfInvariantDerivations k G.carrier) := WideE.isKilling_of_hasTrivialRadical
  exact (hasLaurentBigCell_of_killingLie (k := k) (H := G.carrier)).of_equiv e

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The marked semisimple tensor algebra embeds in a Laurent algebra with
one block of coordinates for each marked factor and the same fraction field. -/
theorem SemisimpleTensorCoordinates.exists_laurentFractionModel
    {k R : Type} [Field k] [CharZero k] [IsAlgClosed k] [CommRing R] [IsDomain R] [Algebra k R]
    (F : SemisimpleTensorCoordinates k R) :
    ∃ (ι : F.index → Type) (_ : ∀ i, Fintype (ι i))
      (j : R →ₐ[k] LaurentLattice (Σ i, ι i) k), Function.Injective j ∧
      ∃ (e : FractionRing R ≃ₐ[k] FractionRing (LaurentLattice (Σ i, ι i) k)),
        ∀ x : R, e (algebraMap R (FractionRing R) x) =
          algebraMap (LaurentLattice (Σ i, ι i) k) (FractionRing (LaurentLattice (Σ i, ι i) k)) (j x) := by
  classical
  choose ι hFinite f _ e he using fun i => (F.factor_hasLaurentBigCell i).exists_laurentFractionModel
  obtain ⟨j, hj, v, hv⟩ := F.tensor.exists_laurentFractionModel ι f e he
  exact ⟨ι, hFinite, j, hj, v, hv⟩

end

end EValuesFactorization
