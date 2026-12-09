import EValuesFactorization.NumericalCharacterKernelCover
import EValuesFactorization.NumericalKernelHopfTower

/-! A marked exhaustive Hopf tower of finite numerical character kernels. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

local instance numericalKernelDataExponentialAlgebra : Algebra k₀ B := exponentialAlgebra.algebra

set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4096

section AbstractTower

variable {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k₀ (H n)]

set_option maxHeartbeats 1800000 in
/-- The marked finite character kernels give an exhaustive system of Hopf
embeddings. Every map respecting the evaluations is compatible with those embeddings. -/
def HasNumericalCharacterKernelHopfTower
    (A : Type) [CommRing A] [Algebra B A] (j : ∀ n, H n → A)
    (ev : ∀ n, H n →ₐ[k₀] ℂ)
    (hev : ∀ n, Injective (ev n))
    (classify : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (ev n (u : H n))) : Prop :=
  let b := fun n => numericalCharacterGroupBialgHom (ev n) (classify n) (hev n)
  let Q := fun n => H n ⧸ hopfKernelIdeal (b n)
  letI : ∀ n, HopfAlgebra k₀ (Q n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  ∃ (C : Type) (ring : CommRing C),
    letI : CommRing C := ring
    ∃ (hopf : HopfAlgebra k₀ C),
      letI : HopfAlgebra k₀ C := hopf
      ∃ (e : ∀ n, Q n →ₐc[k₀] C) (g : ∀ n, Q n →ₐc[k₀] Q (n + 1)),
        IsDomain C ∧ (∀ n, Injective (e n)) ∧ (∀ x : C, ∃ n y, e n y = x) ∧
        (∀ n, (e (n + 1)).comp (g n) = e n) ∧
        (∀ n m (v : H n →ₐc[k₀] H m) (hv : (ev m).comp (v : H n →ₐ[k₀] H m) = ev n),
          (e m).comp (numericalCharacterKernelTransition (ev n) (ev m) (hev n) (hev m)
            (classify n) (classify m) v hv) = e n) ∧
        ∃ E : (B ⊗[k₀] C) ≃ₐ[B] A,
          ∀ n, (E.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id B B)
            (e n : Q n →ₐ[k₀] C))).range = Algebra.adjoin B (Set.range (j n))

set_option maxHeartbeats 1300000 in
theorem hasNumericalCharacterKernelHopfTower_of_stageEmbeddings
    {A : Type} [CommRing A] [HopfAlgebra k₀ A] [IsDomain A]
    [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k₀ (H n)]
    (ev : A →ₐ[k₀] ℂ) (hev : Injective ev)
    (i : ∀ n, H n →ₐc[k₀] H (n + 1)) (hi : ∀ n, Injective (i n))
    (j : ∀ n, H n →ₐc[k₀] A) (hj : ∀ n, Injective (j n))
    (hStep : ∀ n, (j (n + 1)).comp (i n) = j n)
    (hCover : ∀ a : A, ∃ n x, j n x = a)
    (classify : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (ev (j n (u : H n))))
    (phase : ∀ b : k₀, ∃ n, b ∈ numericalCharacterLattice
      (ev.comp (j n : H n →ₐ[k₀] A)) (classify n))
    (jB : B →ₐ[k₀] A) (hjB : ev.comp jB = exponentialAlgebra.val) :
    letI : Algebra B A := jB.toRingHom.toAlgebra
    HasNumericalCharacterKernelHopfTower A (fun n => j n)
      (fun n => ev.comp (j n : H n →ₐ[k₀] A))
      (fun n => hev.comp (hj n)) classify := by
  letI : Algebra B A := jB.toRingHom.toAlgebra
  let evₙ := fun n => ev.comp (j n : H n →ₐ[k₀] A)
  let b := fun n => numericalCharacterGroupBialgHom (evₙ n) (classify n) (hev.comp (hj n))
  let Q := fun n => H n ⧸ hopfKernelIdeal (b n)
  letI : ∀ n, HopfAlgebra k₀ (Q n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  obtain ⟨f, e, g, hDom, hInj, hCofinal, hComp, hMark, hTensor⟩ :=
    exists_markedNumericalCharacterKernelHopfTower ev hev i hi j hj hStep hCover classify phase jB hjB
  let C := A ⧸ hopfKernelIdeal f
  letI : HopfAlgebra k₀ C := (hopfKernelIdeal_isHopf f).quotientHopf
  refine ⟨C, inferInstance, inferInstance, e, g, hDom, hInj, hCofinal, hComp, ?_, hTensor⟩
  intro n m v hv
  apply BialgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k₀ (hopfKernelIdeal (b n)) x
  change e m (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b m)) (v y)) =
    e n (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) y)
  rw [hMark, hMark]
  exact congrArg (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f)) (hev (AlgHom.congr_fun hv y))

end AbstractTower

end

end EValuesFactorization
