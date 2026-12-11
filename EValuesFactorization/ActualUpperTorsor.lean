import EValuesFactorization.ActualCyclicAbsoluteTorsor
import EValuesFactorization.ActualCyclicFiniteKernel
import EValuesFactorization.AbsoluteCoverFrameRestrictions
import EValuesFactorization.CoverStageCoordinateTransition
import EValuesFactorization.KummerCoverKernelFrame
import EValuesFactorization.InjectiveTorsorCoaction
import EValuesFactorization.MarkedCentralProductExtension
import EValuesFactorization.TorsorGroupTransport
import WideE.KummerIntermediateField

/-! One absolute frame of the central lift serves both arithmetic and realization. -/

noncomputable section

namespace EValuesFactorization

open Function StrictEUnit WideE LaurentPolynomial
open scoped TensorProduct Matrix BigOperators WideE EValuesFactorization

set_option synthInstance.maxHeartbeats 110000

local notation "κ" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial κ
local notation "I" d:max => Fin (d + 1)

set_option maxHeartbeats 1300000 in
/-- The finite covering torsor and the connected representation use the
same entries of the absolute fundamental matrix. -/
structure ActualUpperTorsorData {A S H : Type} [CommRing A] [CommRing S] [CommRing H]
    [Algebra κ A] [Algebra κ S] [Algebra κ H] [Algebra R S] [Algebra A S]
    [IsScalarTower κ A S]
    (D : Derivation κ S S) (ρ : S →ₐ[κ] S ⊗[κ] H) where
  kernel : Type
  [kernelRing : CommRing kernel]
  [kernelHopf : HopfAlgebra κ kernel]
  [kernelFinite : Module.Finite κ kernel]
  torsor : AffineHopfTorsor κ A S kernel
  abelian : ∀ a b : kernel →ₐ[κ] κ, hopfPointMul a b = hopfPointMul b a
  differential : ∀ a, tensorDerivation D (torsor.coaction a) = torsor.coaction (D a)
  index : Type
  [indexFinite : Fintype index]
  orders : index → ℕ
  orders_gt_one : ∀ i, 1 < orders i
  orders_product : (∏ i, orders i) = Module.finrank κ kernel
  splitIn : ∀ i, MuCoordinateAlgebra κ (orders i) →ₐc[κ] kernel
  splitOut : ∀ i, kernel →ₐc[κ] MuCoordinateAlgebra κ (orders i)
  split : ∀ i, LeftInverse (splitOut i) (splitIn i)
  splitTensor : Bijective (finiteTensorLift (fun i => (splitIn i : MuCoordinateAlgebra κ (orders i) →ₐ[κ] kernel)))
  rank : ℕ
  frame : (Matrix (I rank) (I rank) S)ˣ
  system : Matrix (I rank) (I rank) R
  kernelMatrix : (Matrix (I rank) (I rank) kernel)ˣ
  connectedMatrix : (Matrix (I rank) (I rank) H)ˣ
  connectedGeneration : Algebra.adjoin κ (Set.range fun ij : I rank × I rank =>
    connectedMatrix.val ij.1 ij.2) = ⊤
  equation : matrixDerivative D frame.val = (algebraMap R S).mapMatrix system * frame.val
  kernelEquivariance : frame.val.map torsor.coaction.toRingHom =
    frame.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[κ] S ⊗[κ] kernel).toRingHom *
      kernelMatrix.val.map (Algebra.TensorProduct.includeRight : kernel →ₐ[κ] S ⊗[κ] kernel).toRingHom
  connectedEquivariance : frame.val.map ρ.toRingHom =
    frame.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[κ] S ⊗[κ] H).toRingHom *
      connectedMatrix.val.map (Algebra.TensorProduct.includeRight : H →ₐ[κ] S ⊗[κ] H).toRingHom

attribute [instance] ActualUpperTorsorData.kernelRing ActualUpperTorsorData.kernelHopf
  ActualUpperTorsorData.kernelFinite ActualUpperTorsorData.indexFinite

set_option maxHeartbeats 1300000 in
/-- The cyclic factors for the arithmetic of an upper frame follow from
the finite abelian kernel and the two coactions on that frame. -/
theorem ActualUpperTorsorData.nonempty_of_compatibleFrame
    {A S H K : Type} [CommRing A] [CommRing S] [CommRing H] [CommRing K]
    [Algebra κ A] [Algebra κ S] [Algebra κ H] [Algebra R S] [Algebra A S]
    [IsScalarTower κ A S] [IsAlgClosed κ] [HopfAlgebra κ K] [Module.Finite κ K]
    (D : Derivation κ S S) (ρ : S →ₐ[κ] S ⊗[κ] H)
    (T : AffineHopfTorsor κ A S K)
    (hAbelian : ∀ a b : K →ₐ[κ] κ, hopfPointMul a b = hopfPointMul b a)
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    {d : ℕ} (Y : (Matrix (I d) (I d) S)ˣ) (C : Matrix (I d) (I d) R)
    (Z : (Matrix (I d) (I d) K)ˣ) (W : (Matrix (I d) (I d) H)ˣ)
    (hGen : Algebra.adjoin κ (Set.range fun ij : I d × I d => W.val ij.1 ij.2) = ⊤)
    (hDY : matrixDerivative D Y.val = (algebraMap R S).mapMatrix C * Y.val)
    (hY : Y.val.map T.coaction.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[κ] S ⊗[κ] K).toRingHom *
        Z.val.map (Algebra.TensorProduct.includeRight : K →ₐ[κ] S ⊗[κ] K).toRingHom)
    (hWY : Y.val.map ρ.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[κ] S ⊗[κ] H).toRingHom *
        W.val.map (Algebra.TensorProduct.includeRight : H →ₐ[κ] S ⊗[κ] H).toRingHom) :
    Nonempty (ActualUpperTorsorData (A := A) D ρ) := by
  obtain ⟨ι, hι, n, hn, hOrder, ⟨coordinateEquiv⟩⟩ :=
    exists_muProductCoordinateAlgebra_equiv_of_abelianPoints hAbelian
  letI : Fintype ι := hι
  obtain ⟨splitIn, splitOut, hSplit, hTensor⟩ := exists_split_cyclic_presentation n coordinateEquiv
  exact ⟨{
    kernel := K
    torsor := T
    abelian := hAbelian
    differential := hT
    index := ι
    orders := n
    orders_gt_one := hn
    orders_product := hOrder
    splitIn := splitIn
    splitOut := splitOut
    split := hSplit
    splitTensor := hTensor
    rank := d
    frame := Y
    system := C
    kernelMatrix := Z
    connectedMatrix := W
    connectedGeneration := hGen
    equation := hDY
    kernelEquivariance := hY
    connectedEquivariance := hWY }⟩

variable {A J H G : Type} [CommRing A] [CommRing J] [CommRing H] [CommRing G]
  [Algebra κ A] [Algebra R A] [IsScalarTower κ R A]
  [HopfAlgebra κ J] [HopfAlgebra κ H] [HopfAlgebra κ G]
  [IsAlgClosed κ] [IsDomain H] [Algebra.FiniteType κ H] {q e : ℕ}

local notation "Q" => KummerExtension κ (q * e)
local notation "S" => Q ⊗[κ] H
local notation "ρ" => productConstantCoaction κ Q H
local notation "M" => Algebra.TensorProduct.map

local instance actualUpperTorsorGroundTower : IsScalarTower κ R S :=
  actualCyclicAbsoluteGroundTower (k := κ) (H := H) (N := q * e)

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The corrected generator yields a single upper absolute frame, its
actual finite abelian kernel torsor over the given proper quotient, and
its generating restriction to the prescribed connected cover. -/
theorem exists_actualUpperTorsor
    (T : AffineHopfTorsor κ R A G) (hq : 0 < q) (he : 0 < e)
    (f : KummerExtension κ q →ₐ[R] A) (p : A ≃ₐ[κ] R ⊗[κ] J)
    (hp : ∀ a, p (f a) = a ⊗ₜ[κ] (1 : J))
    (j : J →ₐc[κ] H) (hj : Injective j)
    (hFinite : (j : J →ₐ[κ] H).toRingHom.Finite)
    (hEtale : letI : Algebra J H := (j : J →ₐ[κ] H).toAlgebra; Algebra.Etale J H)
    (hFlat : letI : Algebra J H := (j : J →ₐ[κ] H).toAlgebra; Module.FaithfullyFlat J H)
    (dA : Derivation κ A A) (D : Derivation κ S S)
    (hA : ∀ a, dA (algebraMap R A a) = algebraMap R A (laurentEulerDerivation a))
    (hT : ∀ a, tensorDerivation dA (T.coaction a) = T.coaction (dA a))
    (hConstants : ∀ a, D a = 0 → ∃ c : κ, algebraMap κ S c = a)
    (ξ : κ) (hξ : IsPrimitiveRoot ξ (q * e)) (E : S ≃ₐ[κ] S)
    (hE : E (KummerExtension.power κ (q * e) 1 ⊗ₜ[κ] (1 : H)) =
      (algebraMap κ Q ξ * KummerExtension.power κ (q * e) 1) ⊗ₜ[κ] (1 : H))
    (hED : ∀ a, D (E a) = E (D a))
    (hρ : ∀ a, tensorDerivation D (ρ a) = ρ (D a)) :
    let F : A →ₐ[κ] S := (M (kummerAlgHom κ e) (j : J →ₐ[κ] H)).comp p.toAlgHom
    letI : Algebra A S := F.toAlgebra
    letI : IsScalarTower κ A S := IsScalarTower.of_algHom F
    (∀ a, D (F a) = F (dA a)) →
    Module.Finite A S ∧ Algebra.Etale A S ∧
      (∀ a : R, F (algebraMap R A a) = algebraMap R S a) ∧
      (∀ a, F (f a) = kummerRefinement q e a ⊗ₜ[κ] (1 : H)) ∧
      Nonempty (ActualUpperTorsorData (A := A) D ρ) := by
  intro F hD
  letI : Algebra A S := F.toAlgebra
  letI : IsScalarTower κ A S := IsScalarTower.of_algHom F
  let g : (R ⊗[κ] J) →ₐ[κ] S := M (kummerAlgHom κ e) (j : J →ₐ[κ] H)
  have hKummer (a : KummerExtension κ q) : F (f a) = kummerRefinement q e a ⊗ₜ[κ] (1 : H) := by
    change g (p (f a)) = _
    rw [hp, Algebra.TensorProduct.map_tmul, map_one] <;> rfl
  have hBase (a : R) : F (algebraMap R A a) = algebraMap R S a := by
    change g (p (algebraMap R A a)) = (kummer κ (q * e) a) ⊗ₜ[κ] (1 : H)
    rw [← f.commutes a, hp, Algebra.TensorProduct.map_tmul, map_one]
    exact congrArg (· ⊗ₜ[κ] (1 : H)) (AlgHom.congr_fun (kummerAlgHom_comp q e) a)
  let F' : A →ₐ[R] S := {F.toRingHom with commutes' := hBase}
  have hF : F'.restrictScalars κ = F := AlgHom.ext fun _ => rfl
  have hInjective : Injective F' := (tensorAlgMap_injective (B := κ) (kummerAlgHom κ e)
    (j : J →ₐ[κ] H) (kummerAlgHom_injective κ he) hj).comp p.injective
  have hDR (a : R) : D (algebraMap R S a) = algebraMap R S (laurentEulerDerivation a) := by
    rw [← hBase a, hD, hA, hBase]
  obtain ⟨hFin, hEt, hFlt⟩ := markedCentralProductExtension p j hFinite hEtale hFlat he
  obtain ⟨G', upperRing, upperHopf, U, s, hs, hU, hConnected⟩ := exists_actualCyclicAbsoluteTorsor_of_generator
    (Nat.mul_pos hq he) ξ hξ laurentEulerDerivation D hDR hConstants E hE hED hρ
  letI : CommRing G' := upperRing
  letI : HopfAlgebra κ G' := upperHopf
  letI : Algebra.FiniteType κ G' := U.group_finiteType
  letI : IsDomain S := centralKummerProduct_isDomain H
  letI : Nontrivial A := F'.toRingHom.domain_nontrivial
  obtain ⟨z, _, _, hEq⟩ := exists_coverStageCoordinateTransition T U laurentEulerDerivation dA D
    hA hDR hT hU hConstants F' hInjective hD
  let upperBase : Algebra R S :=
    Algebra.TensorProduct.leftAlgebra («R» := κ) (A := Q) (B := H) («S» := R)
  letI : Algebra R (R ⊗[κ] H) := upperBase
  letI : SMul R (R ⊗[κ] H) := upperBase.toSMul
  letI : IsScalarTower κ R (R ⊗[κ] H) :=
    actualCyclicAbsoluteGroundTower (k := κ) (H := H) (N := q * e)
  letI : Algebra A (R ⊗[κ] H) := F'.toRingHom.toAlgebra
  letI : IsScalarTower κ A (R ⊗[κ] H) :=
    IsScalarTower.of_algHom (F'.restrictScalars κ)
  obtain ⟨hK, hAbelian, V, hKernel⟩ := exists_actualCyclicFiniteKernel T U j hFinite he p F'
    hF z hEq hFin hFlt
  let K := G' ⧸ hopfKernelIdeal z
  letI : HopfAlgebra κ K := (hopfKernelIdeal_isHopf z).quotientHopf
  letI : Module.Finite κ K := hK
  let r : G' →ₐ[κ] K := Ideal.Quotient.mkₐ κ (hopfKernelIdeal z)
  have hr : Surjective r := Ideal.Quotient.mkₐ_surjective κ (hopfKernelIdeal z)
  let ρK : S →ₐ[κ] S ⊗[κ] K := affineHopfCoactionOnGround V
  have hρK (a : S) : M (AlgHom.id κ S) r (U.coaction a) = ρK a :=
    (hKernel a).symm
  have hV : ∀ a, tensorDerivation D (ρK a) = ρK (D a) :=
    coverCoaction_restrict_differential D (affineHopfCoactionOnGround U) hU r ρK hρK
  letI : IsPrincipalIdealRing R := laurentPolynomial_isPrincipalIdealRing κ
  obtain ⟨d, Z, W, Y, C, _, hGen, hDY, hY, hWY⟩ := exists_absoluteCoverFrame_on_both_restrictions
    U D hU r hr s hs ρK ρ hρK hConnected
  exact ⟨hFin, hEt, hBase, hKummer,
    ActualUpperTorsorData.nonempty_of_compatibleFrame D ρ V hAbelian hV Y C Z W hGen hDY hY hWY⟩

end EValuesFactorization
