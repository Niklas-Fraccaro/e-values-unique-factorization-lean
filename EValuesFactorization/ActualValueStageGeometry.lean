import EValuesFactorization.ActualValueLocalizedStages
import EValuesFactorization.GeometricTensorFactorial

/-! Smooth and geometrically factorial finite stages of the actual value rings. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra

local instance stageGeometryField : Field k₀ := inferInstance
local instance stageGeometryCoefficientAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra
local instance stageGeometryLatticeAlgebra (H : AddSubgroup k₀) :
    Algebra k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra
local instance stageGeometryLatticeModule (H : AddSubgroup k₀) :
    Module k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra.toModule
local instance stageGeometryGroundClosed : IsAlgClosed k₀ := StrictEUnit.stage17_algebraicTaylorField_isAlgClosed

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 210000

theorem SemisimpleTensorCoordinates.factor_geometricallyFactorial {C : Type} [CommRing C] [Algebra k₀ C]
    (F : SemisimpleTensorCoordinates k₀ C) (i : F.index) : GeometricallyFactorial k₀ (F.factor i) := by
  obtain ⟨G, ⟨e⟩⟩ := F.model i
  letI := G.ring
  letI := G.hopf
  exact (show GeometricallyFactorial k₀ G.carrier from
    ⟨G.integral, G.finiteType, fun K _ _ => G.factorialAfterBaseChange K⟩).of_equiv e

theorem SemisimpleTensorCoordinates.factor_smooth {C : Type} [CommRing C] [Algebra k₀ C]
    (F : SemisimpleTensorCoordinates k₀ C) (i : F.index) : Algebra.Smooth k₀ (F.factor i) := by
  obtain ⟨G, ⟨e⟩⟩ := F.model i
  letI := G.ring
  letI := G.hopf
  letI := G.integral
  letI := G.finiteType
  letI : Algebra.Smooth k₀ G.carrier := WideE.hopfSmooth_of_isReduced
  exact Algebra.Smooth.of_equiv e

private theorem smooth_tensor {k R S : Type} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra.Smooth k R] [Algebra.Smooth k S] :
    Algebra.Smooth k (R ⊗[k] S) := by
  letI : Algebra.Smooth R (R ⊗[k] S) := Algebra.Smooth.baseChange k S R
  exact Algebra.Smooth.comp k R _

private theorem finiteTensor_smooth {k ι : Type} [Field k] [Fintype ι] {D : ι → Type}
    [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)] (hD : ∀ i, Algebra.Smooth k (D i)) :
    Algebra.Smooth k (⨂[k] i, D i) := by
  classical
  generalize he : Fintype.card ι = n
  induction n generalizing ι with
  | zero =>
    letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp he
    let f : (⨂[k] i, D i) →ₐ[k] k := finiteTensorLift (fun i => isEmptyElim i)
    let e := AlgEquiv.ofBijective f
      ⟨finiteTensorLift_injective_of_isEmpty _, fun a => ⟨algebraMap k _ a, f.commutes a⟩⟩
    letI : Algebra.Smooth k (MvPolynomial Empty k) :=
      ⟨inferInstance, Algebra.FinitePresentation.mvPolynomial k Empty⟩
    letI : Algebra.Smooth k k := Algebra.Smooth.of_equiv (MvPolynomial.isEmptyAlgEquiv k Empty)
    exact Algebra.Smooth.of_equiv e.symm
  | succ n ih =>
    have hne : 0 < Fintype.card ι := by rw [he]; exact Nat.succ_pos _
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp hne
    have hcard : Fintype.card {i : ι // i ≠ j} = n := by
      rw [Fintype.card_subtype_compl (fun i => i = j), Fintype.card_subtype_eq, he, Nat.succ_sub_one]
    letI := hD j
    letI : Algebra.Smooth k (⨂[k] i : {i : ι // i ≠ j}, D i.val) := ih (fun i => hD i.val) hcard
    letI : Algebra.Smooth k (D j ⊗[k] (⨂[k] i : {i : ι // i ≠ j}, D i.val)) := smooth_tensor
    exact Algebra.Smooth.of_equiv (finiteTensorFactorSplit (k := k) (A := D) j).symm

def finiteCoordinateRing {k C I J : Type}
    [Field k] [CommRing C] [Algebra k C] (F : I → Subalgebra k C) (s : Finset J) (t : Finset I) :
    CommRing (finiteValueCoordinateAlgebra F s t) := Algebra.TensorProduct.instCommRing

def finiteCoordinateScalar {k C I J : Type}
    [Field k] [CommRing C] [Algebra k C] (F : I → Subalgebra k C) (s : Finset J) (t : Finset I) :
    Algebra k (finiteValueCoordinateAlgebra F s t) := Algebra.TensorProduct.instAlgebra

attribute [local instance 4000] finiteCoordinateRing finiteCoordinateScalar

/-- The finite polynomial and group coordinates remain factorial under field extension. -/
theorem finiteValueCoordinateAlgebra_geometricallyFactorial {k C I J : Type} [Field k] [IsAlgClosed k] [CommRing C] [Algebra k C]
    (F : I → Subalgebra k C) (hF : ∀ i, GeometricallyFactorial k (F i)) (s : Finset J) (t : Finset I) :
    GeometricallyFactorial k (finiteValueCoordinateAlgebra F s t) :=
  (GeometricallyFactorial.mvPolynomial s).tensor (GeometricallyFactorial.finiteTensor fun i : t => hF i.val)

/-- Finite polynomial and group coordinates are smooth when the selected factors are smooth. -/
theorem finiteValueCoordinateAlgebra_smooth {k C I J : Type} [Field k] [CommRing C] [Algebra k C]
    (F : I → Subalgebra k C) (hF : ∀ i, Algebra.Smooth k (F i)) (s : Finset J) (t : Finset I) :
    Algebra.Smooth k (finiteValueCoordinateAlgebra F s t) := by
  letI : Algebra.Smooth k (MvPolynomial s k) := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth k (⨂[k] i : t, F i.val) := finiteTensor_smooth fun i : t => hF i.val
  exact smooth_tensor

section TensorChartProperties

variable {k L G A : Type} [Field k] [CommRing L] [CommRing G] [CommRing A]
  [Algebra k L] [Algebra k G] [Algebra k A]

private theorem finiteType_of_tensorChart (e : (L ⊗[k] G) ≃ₐ[k] A)
    (hL : Algebra.FiniteType k L) (hG : Algebra.FiniteType k G) : Algebra.FiniteType k A := by
  letI := hG
  letI : Algebra.FiniteType L (L ⊗[k] G) := Algebra.FiniteType.baseChange (R := k) L
  exact (Algebra.FiniteType.trans (S := L) hL inferInstance).equiv e

private theorem smooth_of_tensorChart (e : (L ⊗[k] G) ≃ₐ[k] A)
    (hL : Algebra.Smooth k L) (hG : Algebra.Smooth k G) : Algebra.Smooth k A := by
  letI := hL
  letI := hG
  letI : Algebra.Smooth k (L ⊗[k] G) := smooth_tensor
  exact Algebra.Smooth.of_equiv e

private theorem factorial_of_tensorChart [IsAlgClosed k] [IsDomain A] [IsDomain L] [UniqueFactorizationMonoid L]
    (e : (L ⊗[k] G) ≃ₐ[k] A) (hL : Algebra.FiniteType k L) (hG : GeometricallyFactorial k G) :
    UniqueFactorizationMonoid A := by
  letI := hL
  letI : IsNoetherianRing L := Algebra.FiniteType.isNoetherianRing k L
  letI := hG.domain
  letI := hG.finiteType
  letI : IsDomain (L ⊗[k] G) := tensorProduct_isDomain_of_isAlgClosed
  exact e.toMulEquiv.uniqueFactorizationMonoid
    (uniqueFactorizationMonoid_tensor_of_geometricallyFactorial hG.factorial)

end TensorChartProperties

namespace FiniteValueStageTower

variable {A C J I : Type} [CommRing A] [IsDomain A] [CommRing C] [Algebra k₀ C] [Algebra k₀ A]
  {e : ValueStageChart k₀ B₀ A C J} {F : I → Subalgebra k₀ C}

omit [IsDomain A] in
theorem stage_finiteType (T : FiniteValueStageTower e F)
    (hF : ∀ i, GeometricallyFactorial k₀ (F i)) (n : ℕ) : Algebra.FiniteType k₀ (T.stage n) := by
  let H := T.lattice n
  let G := finiteValueCoordinateAlgebra F (T.polynomialSupport n) (T.factors n)
  exact finiteType_of_tensorChart (k := k₀) (L := exponentialSubgroupAlgebra H) (G := G) (A := T.stage n)
    (T.stageEquiv n) (exponentialSubgroup_finiteType (T.lattice_fg n))
    (finiteValueCoordinateAlgebra_geometricallyFactorial F hF (T.polynomialSupport n) (T.factors n)).finiteType

omit [IsDomain A] in
/-- Every finite stage is smooth over the algebraic coefficient field. -/
theorem stage_smooth (T : FiniteValueStageTower e F)
    (hF : ∀ i, Algebra.Smooth k₀ (F i)) (n : ℕ) : Algebra.Smooth k₀ (T.stage n) := by
  let s := T.polynomialSupport n
  let t := T.factors n
  let G := finiteValueCoordinateAlgebra F s t
  let H := T.lattice n
  exact smooth_of_tensorChart (k := k₀) (L := exponentialSubgroupAlgebra H) (G := G) (A := T.stage n)
    (T.stageEquiv n) (exponentialSubgroup_smooth (T.lattice_fg n)) (finiteValueCoordinateAlgebra_smooth F hF s t)

theorem stage_factorial (T : FiniteValueStageTower e F)
    (hF : ∀ i, GeometricallyFactorial k₀ (F i)) (n : ℕ) :
    UniqueFactorizationMonoid (T.stage n).toSubring := by
  let H := T.lattice n
  let G := finiteValueCoordinateAlgebra F (T.polynomialSupport n) (T.factors n)
  letI : UniqueFactorizationMonoid (exponentialSubgroupAlgebra H) :=
    exponentialSubgroup_factorial exponentialIndependence H (T.lattice_fg n)
  exact factorial_of_tensorChart (k := k₀) (L := exponentialSubgroupAlgebra H) (G := G) (A := T.stage n)
    (T.stageEquiv n) (exponentialSubgroup_finiteType (T.lattice_fg n))
    (finiteValueCoordinateAlgebra_geometricallyFactorial F hF (T.polynomialSupport n) (T.factors n))

/-- The local rings at height-one primes of the localized coordinate stages
are DVRs. -/
theorem localizedStage_isDVR_at_height_one (T : FiniteValueStageTower e F)
    (hF : ∀ i, GeometricallyFactorial k₀ (F i))
    {S : Type} [CommRing S] [IsDomain S] [Algebra A S] {M : Submonoid A} [IsLocalization M S]
    (W : LocalizedStageExhaustion (fun n => (T.stage n).toSubring) M S) (n : ℕ)
    (p : Ideal (embeddedLocalizationStage (S := S) (fun n => (T.stage n).toSubring) W.denominator W.index n))
    [p.IsPrime] (hp : p.height = 1) : IsDiscreteValuationRing (Localization.AtPrime p) := by
  have hN (j : ℕ) : IsNoetherianRing (T.stage j).toSubring := by
    letI : Algebra.FiniteType k₀ (T.stage j) := T.stage_finiteType hF j
    exact Algebra.FiniteType.isNoetherianRing k₀ (T.stage j)
  exact W.isDVR_at_height_one hN (T.stage_factorial hF) n p hp

end FiniteValueStageTower

end

end EValuesFactorization
