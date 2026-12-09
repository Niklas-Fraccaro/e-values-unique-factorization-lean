import EValuesFactorization.HopfGroupLieSolvable
import EValuesFactorization.MarkedSemisimpleFactors
import EValuesFactorization.MarkedTensorCoordinateAdjoin
import EValuesFactorization.MarkedTensorRelative
import EValuesFactorization.WidePVCharacterSemisimplePolynomialTower

/-! The polynomial and simply connected semisimple coordinates of the
strict and broad rings of E-values, with a prescribed solvable stage. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE StrictEUnit WideEIntegralClosed
open scoped TensorProduct WideE

/-- A decomposition of the original value algebra and its coordinates at
a marked stage. The first polynomial variables generate that stage over
the exponential ring whenever the relative group is solvable. -/
structure ValueRingStructure (k : Type) [Field k] {B : Type} [CommRing B] [Algebra k B]
    (A : Type) [CommRing A] [Algebra B A]
    (stage : Subalgebra B A) (solvable : Prop) where
  semisimple : Type
  semisimpleRing : CommRing semisimple
  semisimpleAlgebra : letI := semisimpleRing; Algebra k semisimple
  semisimpleAugmentation : letI := semisimpleRing; letI := semisimpleAlgebra; semisimple →ₐ[k] k
  factors : letI := semisimpleRing; letI := semisimpleAlgebra
    SemisimpleTensorCoordinates k semisimple
  initialDimension : ℕ
  furtherVariables : Type
  chart : letI := semisimpleRing; letI := semisimpleAlgebra
    (B ⊗[k] (MvPolynomial (Fin initialDimension ⊕ furtherVariables) k ⊗[k] semisimple)) ≃ₐ[B] A
  marked : letI := semisimpleRing; letI := semisimpleAlgebra
    solvable → stage = Algebra.adjoin B (Set.range fun i : Fin initialDimension =>
      chart ((1 : B) ⊗ₜ[k] (MvPolynomial.X (.inl i) ⊗ₜ[k] (1 : semisimple))))

/-- Over the actual solvable stage, the remaining variables and the
semisimple coordinates give the extension. -/
theorem ValueRingStructure.relativeChart {k B A : Type} [Field k] [CommRing B] [Algebra k B]
    [CommRing A] [Algebra B A]
    {stage : Subalgebra B A} {solvable : Prop} (V : ValueRingStructure k A stage solvable)
    (h : solvable) :
    letI : Algebra k A := ((algebraMap B A).comp (algebraMap k B)).toAlgebra
    letI : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI := V.semisimpleRing
    letI := V.semisimpleAlgebra
    Nonempty (MvPolynomial (Fin V.initialDimension) B ≃ₐ[B] stage) ∧
    Nonempty (((stage.restrictScalars k) ⊗[k]
      (MvPolynomial V.furtherVariables k ⊗[k] V.semisimple)) ≃ₐ[stage.restrictScalars k] A) := by
  letI : Algebra k A := ((algebraMap B A).comp (algebraMap k B)).toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  exact exists_tensorChart_over_markedPolynomialStage V.chart V.semisimpleAugmentation stage (V.marked h)

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

local instance structureCoefficientAlgebra : Algebra k₀ B := exponentialAlgebra.algebra
local instance structureGroundClosed : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed

attribute [local instance 4000] Algebra.toModule
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1700000

section Numerical

variable {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k₀ (H n)]
  [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k₀ (H n)]
  {A : Type} [CommRing A] [Algebra B A]
  {j : ∀ n, H n → A}
  {ev : ∀ n, H n →ₐ[k₀] ℂ} {hev : ∀ n, Injective (ev n)}
  {cl : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (ev n (u : H n))}
  {Marked : ∀ n m, n ≤ m → (H n →ₐc[k₀] H m) → Prop}

local notation "b" => (fun n => numericalCharacterGroupBialgHom (ev n) (cl n) (hev n))
local notation "K" => (fun n => H n ⧸ hopfKernelIdeal (b n))

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem HasNumericalCharacterSemisimplePolynomialTower.valueRingStructure
    {n₀ : ℕ} (h : HasNumericalCharacterSemisimplePolynomialTower ev hev cl A j n₀ Marked) :
    Nonempty (ValueRingStructure k₀ A (Algebra.adjoin B (Set.range (j n₀)))
      (IsSolvable (hopfInvariantDerivations k₀ (H n₀)))) := by
  letI : Algebra k₀ A := ((algebraMap B A).comp (algebraMap k₀ B)).toAlgebra
  letI : IsScalarTower k₀ B A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : ∀ n, HopfAlgebra k₀ (K n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  obtain ⟨C, ring, hopf, e, X, hDom, _, _, T, hImage, hR, _, t, _, p, f,
    hCovers, hAll, _, hStep, d, J, E, _, _, hMarked⟩ := h
  letI : CommRing C := ring
  letI : HopfAlgebra k₀ C := hopf
  letI : IsDomain C := hDom
  letI : ∀ n, HopfAlgebra k₀ (X n).semisimple := fun n => (X n).semisimpleHopf
  letI : ∀ n, CommRing (X n).adjoint := fun n => (X n).adjointRing
  letI : ∀ n, HopfAlgebra k₀ (X n).adjoint := fun n => (X n).adjointHopf
  letI : ∀ n, CommRing (X n).cover := fun n => (X n).coverRing
  letI : ∀ n, HopfAlgebra k₀ (X n).cover := fun n => (X n).coverHopf
  let R := ⨆ n, ((e n).comp (X n).projection : (X n).semisimple →ₐ[k₀] C).range
  letI : HopfAlgebra k₀ R := hR.hopfAlgebra
  letI : IsDomain R := Function.Injective.isDomain R.val Subtype.val_injective
  obtain ⟨factors⟩ := exists_semisimpleTensorCoordinates_of_markedCovers X
    (fun n => t (Nat.le_succ n)) (fun n => p (Nat.le_succ n)) f
    (fun n => (hStep (Nat.le_succ n)).2.2.2.2.2.2)
    (fun n => (hStep (Nat.le_succ n)).2.2.2.1)
    (fun n => (hStep (Nat.le_succ n)).2.2.2.2.2.1)
    (fun n => (hCovers n).2.1) hAll
  let M := MvPolynomial (Fin d ⊕ J) k₀
  let eC : M ⊗[k₀] R ≃ₐ[k₀] C := (Algebra.TensorProduct.comm k₀ M R).trans E
  let eB : B ⊗[k₀] (M ⊗[k₀] R) ≃ₐ[B] B ⊗[k₀] C :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) eC
  let Φ := eB.trans T
  refine ⟨⟨R, inferInstance, inferInstance, Bialgebra.counitAlgHom k₀ R, factors, d, J, Φ, ?_⟩⟩
  intro hSolvable
  letI := hSolvable
  let x (i : Fin d) : C := E ((1 : R) ⊗ₜ[k₀] MvPolynomial.X (.inl i))
  have hGen : (e n₀ : K n₀ →ₐ[k₀] C).range = Algebra.adjoin k₀ (Set.range x) :=
    hMarked (X n₀).semisimple_scalar_of_solvable
  have hStage := range_tensorStage_eq_adjoin_markedRightCoordinates T.toAlgHom
    (e n₀ : K n₀ →ₐ[k₀] C) x hGen
  rw [hImage n₀] at hStage
  rw [hStage]
  congr 1

end Numerical

section Actual

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing
attribute [local instance 3000] originalPVConstantsAlgebra

set_option maxHeartbeats 2100000 in
/-- A single tower of actual relative groups and numerical stage maps,
with coordinates starting at each chosen stage. -/
def HasActualValueRingStructure (A : Subalgebra k₀ ℂ) (hB : B ≤ A) : Prop :=
  letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
    (P : ∀ n, RamifiedFundamental (F n) 0)
    (hV : Monotone fun n => wideFrobeniusAlgebra (F n))
    (p : ∀ n, wideStageValues (wideFrobeniusAlgebra (F n)) →ₐ[k₀] k₀)
    (j : ∀ n, widePVGroup (P n) → A),
    (∀ n x, (j n x : ℂ) = widePVActualNumericalEmbedding (P n) (p n) x) ∧
    (∀ n, (p (n + 1)).comp (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ))) = p n) ∧
    (∀ x : A, ∃ n y, j n y = x) ∧
    ∀ n₀, letI : HopfAlgebra k₀ (widePVGroup (P n₀)) := widePVGroupHopf (P n₀)
      letI := hopfPointGroup (k := k₀) (H := widePVGroup (P n₀)) (A := k₀)
      Nonempty (ValueRingStructure k₀ A (Algebra.adjoin B (Set.range (j n₀)))
        (_root_.IsSolvable (widePVGroup (P n₀) →ₐ[k₀] k₀)))

set_option maxHeartbeats 4500000 in
theorem HasActualValueCharacterAdjointTower.valueRingStructure
    {A : Subalgebra k₀ ℂ} {hB : B ≤ A} (h : HasActualValueCharacterAdjointTower A hB) :
    HasActualValueRingStructure A hB := by
  letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  obtain ⟨d, F, P, hV, hCover, hTower⟩ := h
  let H (n : ℕ) := widePVGroup (P n)
  letI (n : ℕ) : HopfAlgebra k₀ (H n) := widePVGroupHopf (P n)
  letI (n : ℕ) : IsDomain (H n) := widePVGroup_isDomain (P n)
  letI (n : ℕ) : Algebra.FiniteType k₀ (H n) := widePVGroup_finiteType (P n)
  obtain ⟨p, ev, hev, cl, j, he, hp, hj, hAll, hCoordinates⟩ :=
    HasWidePVCharacterKernelHopfTower.markedSemisimplePolynomialTowers F P A hB hV hTower hCover
  refine ⟨d, F, P, hV, p, j, fun n x => (hj n x).trans (DFunLike.congr_fun (he n) x), hp, hAll, ?_⟩
  intro n₀
  obtain ⟨V⟩ := (hCoordinates n₀).valueRingStructure
  exact ⟨{ V with marked := fun h => V.marked (hopfLie_isSolvable_of_pointGroup_isSolvable h) }⟩

/-- The structure theorem for the actual strict ring of E-values. -/
theorem strict_valueRingStructure :
    HasActualValueRingStructure strictNumericalValueAlgebra exponentialAlgebra_le_strictNumerical :=
  exists_strictValueCharacterAdjointTower.valueRingStructure

/-- The structure theorem for the actual broad ring of E-values. -/
theorem wide_valueRingStructure :
    HasActualValueRingStructure wideNumericalValueAlgebra exponentialAlgebra_le_wideNumerical :=
  exists_wideValueCharacterAdjointTower.valueRingStructure

end Actual

end

end EValuesFactorization
