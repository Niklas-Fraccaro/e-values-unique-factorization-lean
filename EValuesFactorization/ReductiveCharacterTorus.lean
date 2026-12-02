import EValuesFactorization.TorusCharacterLattice
import WideE.ReductiveCartanTorus
import Mathlib.Algebra.Lie.CartanExists

/-! A reductive Hopf matrix admits a split torus detecting every character. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra WideE
open scoped TensorProduct

variable {k H ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Fintype ι] [DecidableEq ι]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1
local notation "Γ" => normalizedGrouplikeUnits (k := k) (H := H)

set_option maxHeartbeats 850000 in
/-- Construct a split torus whose restriction detects the characters of a reductive
Hopf algebra, together with a finite integral basis for the source characters. -/
theorem exists_reductiveCharacterTorus
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hK : IsKilling k 𝔰) (hCompl : IsCompl 𝔰 (center k 𝔤))
    (hNil : ∀ x ∈ center k 𝔤, IsNilpotent (hopfLieMatrix U.val x) → x = 0) :
    ∃ (l m : ℕ) (P : (Matrix ι ι k)ˣ) (d : ι → (Fin l ⊕ Fin m) → k)
      (f : H →ₐc[k] diagonalWeightAlgebra k d),
      Function.Surjective f ∧
      (∀ i j, f ((conjugateMatrixUnit P U).val i j) = if i = j then diagonalWeightMonomial k d i else 0) ∧
      Function.Injective (splitTorusCharacterRestriction k f) ∧
      (∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (diagonalCharacterLattice d))) ∧
      ∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (Additive Γ)) := by
  letI : IsKilling k 𝔰 := hK
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  let e := hopfLieVectorInvariantDerivations (k := k) (H := H)
  letI : FiniteDimensional k 𝔤 := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  letI : FiniteDimensional k 𝔰 := FiniteDimensional.of_injective
    (𝔰).toSubmodule.subtype Subtype.val_injective
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := k) (L := 𝔰)
  let C := LieSubalgebra.engel k x
  letI : C.IsCartanSubalgebra := hx
  obtain ⟨l, m, P, d, f, hf, hDiag, hLift, n, ⟨basis⟩⟩ :=
    exists_diagonalTorus_of_reductiveCartan U hΔ hε hGen hNil 𝔰 hCompl C
  have hCenter : (center k 𝔤).toSubmodule ≤ LinearMap.range (hopfInvariantDerivationsMap f).toLinearMap := by
    intro z hz
    obtain ⟨v, hv⟩ := hLift (0 : C) ⟨z, hz⟩
    exact ⟨v, by simpa only [cartanCenterDirection, ZeroMemClass.coe_zero, zero_add] using hv⟩
  have hFaithful : Function.Injective (splitTorusCharacterRestriction k f) :=
    (splitTorusCharacterGroupEquiv k).symm.injective.comp
      (hopfCharacterRestriction_injective_of_tangent_center f hCenter hCompl)
  exact ⟨l, m, P, d, f, hf, hDiag, hFaithful, ⟨n, ⟨basis⟩⟩,
    exists_characterLatticeBasis_of_torus_restriction f basis hFaithful⟩

end

end EValuesFactorization
