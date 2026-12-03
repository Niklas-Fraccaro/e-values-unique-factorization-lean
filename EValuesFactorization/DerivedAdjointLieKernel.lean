import EValuesFactorization.DerivedAdjointTangent
import EValuesFactorization.FiniteHopfKernelOfInjectiveDifferential
import EValuesFactorization.KillingMatrixNormalizerInner

/-! The kernel tangent of the actual derived adjoint quotient is central,
and in the semisimple case the actual kernel is finite. -/

noncomputable section

open LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

namespace EValuesFactorization

universe u v

variable {k H : Type u} {ι μ : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

set_option maxHeartbeats 1300000 in
/-- In the actual reductive Lie algebra, the differential of the original
derived adjoint map has central kernel. -/
theorem derivedAdjointLieKernel_le_center
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hSplit : IsCompl 𝔰 (center k 𝔤))
    (s : Basis μ k 𝔰) (c : μ → Matrix ι ι k →ₗ[k] k)
    (hc : ∀ i (y : 𝔰), c i ((hopfLieMatrixHom U.val hΔ) y.val) = s.coord i y)
    (hHopf : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k)
      (conjugationCoordinateMatrix c (fun j => (hopfLieMatrixHom U.val hΔ) (s j).val) U))) :
    letI := hHopf.hopfAlgebra
    (hopfInvariantDerivationsMap hHopf.bialgHom).ker ≤ center k 𝔤 := by
  let M := hopfLieMatrixHom U.val hΔ
  let A := conjugationCoordinateMatrix c (fun j => M (s j).val) U
  let D := matrixHopfCoordinateImage (k := k) A
  letI : HopfAlgebra k D := hHopf.hopfAlgebra
  let q := hopfInvariantDerivationsMap hHopf.bialgHom
  change q.ker ≤ center k 𝔤
  intro x hx
  have hx₀ : q x = 0 := LieHom.mem_ker.mp hx
  have hMat (i j : μ) : hopfLieMatrix A x i j = 0 := by
    let a : D := ⟨A i j, Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)⟩
    have h := hopfInvariantDerivationsMap_counit hHopf.bialgHom x a
    change (Bialgebra.counitAlgHom k D) ((q x).val a) = hopfLieMatrix A x i j at h
    rw [hx₀] at h
    exact h.symm.trans (map_zero (Bialgebra.counitAlgHom k D))
  let f : 𝔰 →ₗ[k] 𝔰 := ((LieAlgebra.ad k 𝔤 x).comp (derivedSeries k 𝔤 1).incl.toLinearMap).codRestrict
    (derivedSeries k 𝔤 1).toSubmodule fun y => (derivedSeries k 𝔤 1).lie_mem y.property
  have hf : f = 0 := by
    apply s.ext
    intro j
    apply s.repr.injective
    ext i
    have h := derivedAdjointCoordinateMatrix_tangent U hΔ hε s c hc x i j
    change (s.coord i) (f (s j)) = (s.coord i) 0
    rw [map_zero]
    exact h.symm.trans (hMat i j)
  have hbr (y : 𝔰) : ⁅x, y.val⁆ = 0 :=
    congrArg Subtype.val (DFunLike.congr_fun hf y)
  apply (LieModule.mem_maxTrivSubmodule k 𝔤 𝔤 x).mpr
  intro y
  have hy : y ∈ 𝔰 ⊔ center k 𝔤 := hSplit.sup_eq_top ▸ LieSubmodule.mem_top y
  obtain ⟨a, ha, z, hz, rfl⟩ := (LieSubmodule.mem_sup _ _ y).mp hy
  rw [add_lie, ← lie_skew a, hbr ⟨a, ha⟩, ← lie_skew z,
    (LieModule.mem_maxTrivSubmodule k 𝔤 𝔤 z).mp hz x, neg_zero, zero_add]

set_option maxHeartbeats 1200000 in
/-- For a semisimple affine group, the scheme-theoretic kernel of the
literal derived adjoint coordinate inclusion is finite over the ground
field. -/
theorem finite_derivedAdjointKernel_of_Killing
    [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [FiniteDimensional k 𝔤] [IsKilling k 𝔤]
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (s : Basis μ k 𝔰) (c : μ → Matrix ι ι k →ₗ[k] k)
    (hc : ∀ i (y : 𝔰), c i ((hopfLieMatrixHom U.val hΔ) y.val) = s.coord i y)
    (hHopf : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k)
      (conjugationCoordinateMatrix c (fun j => (hopfLieMatrixHom U.val hΔ) (s j).val) U))) :
    letI := hHopf.hopfAlgebra
    Module.Finite k (H ⧸ hopfKernelIdeal hHopf.bialgHom) := by
  letI := hHopf.hopfAlgebra
  have hCenter : center k 𝔤 = ⊥ := by
    have h := center_le_radical k 𝔤
    rwa [radical_eq_bot, le_bot_iff] at h
  have hSplit : IsCompl 𝔰 (center k 𝔤) := by
    rw [derivedSeries_eq_top_of_semisimple, hCenter]
    exact isCompl_top_bot
  have hK := derivedAdjointLieKernel_le_center U hΔ hε hSplit s c hc hHopf
  let f := hopfInvariantDerivationsMap hHopf.bialgHom
  have hinj : Function.Injective f := by
    apply (LieHom.ker_eq_bot (f := f)).mp
    apply le_bot_iff.mp
    exact hCenter ▸ hK
  exact finite_hopfKernel_of_injective_differential hHopf.bialgHom hinj

end EValuesFactorization
