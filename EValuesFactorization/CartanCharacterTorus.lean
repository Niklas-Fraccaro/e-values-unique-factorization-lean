import EValuesFactorization.CartanCharacterTangents
import EValuesFactorization.CartanSemisimpleCommutation
import EValuesFactorization.TorusCharacterLattice
import WideE.AffineGroupRepresentation
import WideE.HopfCartanTorus

/-! A split torus in the original affine group detects every character. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra WideE
open scoped TensorProduct

variable {k H : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "Γ[" A "]" => normalizedGrouplikeUnits (k := k) (H := A)

omit [IsAlgClosed k] in
private theorem hopfCharacterRestriction_injective_of_basis_lift_mod_nilpotents
    {A ι β : Type*} [CommRing A] [HopfAlgebra k A] [Fintype ι] [DecidableEq ι]
    (f : H →ₐc[k] A) (U : Matrix ι ι H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U i j) = ∑ l, U i l ⊗ₜ[k] U l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U ij.1 ij.2) = ⊤)
    (C : LieSubalgebra k 𝔤) (B : Basis β k C)
    (hSpan : C.toSubmodule ⊔ (derivedSeries k 𝔤 1).toSubmodule = ⊤)
    (s n : β → 𝔤) (hSum : ∀ i, (B i).val = s i + n i)
    (hNil : ∀ i, IsNilpotent (hopfLieMatrix U (n i)))
    (hLift : ∀ i, ∃ v, hopfInvariantDerivationsMap f v = s i) :
    Function.Injective (hopfCharacterRestriction f) := by
  apply (injective_iff_map_eq_one (hopfCharacterRestriction f)).mpr
  intro u hu
  have hfu : f (u.val : H) = 1 := congrArg (fun g : Γ[A] => (g.val : A)) hu
  let ℓ := characterDifferential k u
  have hC : C.toSubmodule ≤ LinearMap.ker ℓ := by
    let a : C →ₗ[k] 𝔤 := C.toSubmodule.subtype
    have hB : ℓ.comp a = 0 := by
      apply B.ext
      intro i
      change ℓ (B i).val = 0
      obtain ⟨v, hv⟩ := hLift i
      have hs : ℓ (s i) = 0 := by
        rw [← hv]
        calc
          _ = Bialgebra.counitAlgHom k A (v.val (f (u.val : H))) :=
            hopfInvariantDerivationsMap_counit f v (u.val : H)
          _ = 0 := by rw [hfu, v.val.map_one_eq_zero, map_zero]
      have hn : ℓ (n i) = 0 :=
        counit_derivation_unit_eq_zero_of_nilpotent_hopfLieMatrix U hΔ hε hGen
          (n i) (hNil i) u.val
      rw [hSum i, map_add, hs, hn, add_zero]
    intro y hy
    exact LinearMap.congr_fun hB ⟨y, hy⟩
  let J : LieIdeal k 𝔤 :=
    { LinearMap.ker ℓ with lie_mem := fun {D E} _ => characterDifferential_lie k u D E }
  have hD : derivedSeries k 𝔤 1 ≤ J := by
    change ⁅(⊤ : LieIdeal k 𝔤), (⊤ : LieIdeal k 𝔤)⁆ ≤ J
    exact (LieSubmodule.lie_le_iff (⊤ : LieIdeal k 𝔤) J ⊤).mpr
      fun D _ E _ => characterDifferential_lie k u D E
  have hAll : (⊤ : Submodule k 𝔤) ≤ LinearMap.ker ℓ := hSpan ▸ sup_le hC (fun _ h => hD h)
  apply character_eq_one_of_differential_eq_zero k u
  ext D
  exact hAll (Submodule.mem_top : D ∈ (⊤ : Submodule k 𝔤))

set_option maxHeartbeats 650000 in
private theorem exists_characterDetectingTorus_of_nilpotent_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (C : LieSubalgebra k 𝔤) [LieRing.IsNilpotent C] {m : ℕ} (B : Basis (Fin m) k C)
    (hSpan : C.toSubmodule ⊔ (derivedSeries k 𝔤 1).toSubmodule = ⊤) :
    ∃ (P : (Matrix ι ι k)ˣ) (d : ι → Fin m → k)
      (f : H →ₐc[k] diagonalWeightAlgebra k d),
      Function.Surjective f ∧
      (∀ i j, f ((conjugateMatrixUnit P U).val i j) = if i = j then diagonalWeightMonomial k d i else 0) ∧
      Function.Injective (splitTorusCharacterRestriction k f) ∧
      (∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (diagonalCharacterLattice d))) ∧
      ∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (Additive Γ[H])) := by
  have hJordan (y : C) := exists_hopfLieMatrix_jordanDecomposition U hΔ hε hGen y.val
  choose s n hSum hS hN hComm using hJordan
  obtain ⟨P, d, f, hf, hDiag, hLift⟩ :=
    exists_diagonalTorus_of_commuting_semisimple_tangents U hΔ hε hGen (fun i => s (B i))
      (fun i j => hopfLieMatrix_semisimple_parts_commute_of_nilpotent U.val hΔ hGen
        C s n hSum hS hN hComm (B i) (B j))
      (fun i => hS (B i))
  have hi : Function.Injective (hopfCharacterRestriction f) :=
    hopfCharacterRestriction_injective_of_basis_lift_mod_nilpotents f U.val hΔ hε hGen
      C B hSpan (fun i => s (B i)) (fun i => n (B i))
      (fun i => hSum (B i)) (fun i => hN (B i)) hLift
  have hRestrict : Function.Injective (splitTorusCharacterRestriction k f) :=
    (splitTorusCharacterGroupEquiv k).symm.injective.comp hi
  letI : NoZeroSMulDivisors ℤ k := NoZeroSMulDivisors.int_of_charZero k k
  obtain ⟨nBasis, ⟨w⟩⟩ := diagonalWeightLattice_exists_basis d
  exact ⟨P, d, f, hf, hDiag, hRestrict, ⟨nBasis, ⟨w⟩⟩,
    exists_characterLatticeBasis_of_torus_restriction f w hRestrict⟩

set_option maxHeartbeats 650000 in
/-- The commuting semisimple parts of a Cartan basis lie on a common torus.
The discarded nilpotent parts and the derived Lie ideal have zero character weight,
so restriction to this torus detects all characters of the original Hopf algebra. -/
theorem exists_characterDetectingTorus_of_generatingMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤) :
    ∃ (m : ℕ) (P : (Matrix ι ι k)ˣ) (d : ι → Fin m → k)
      (f : H →ₐc[k] diagonalWeightAlgebra k d),
      Function.Surjective f ∧
      (∀ i j, f ((conjugateMatrixUnit P U).val i j) = if i = j then diagonalWeightMonomial k d i else 0) ∧
      Function.Injective (splitTorusCharacterRestriction k f) ∧
      (∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (diagonalCharacterLattice d))) ∧
      ∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (Additive Γ[H])) := by
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  let e := hopfLieVectorInvariantDerivations (k := k) (H := H)
  letI : FiniteDimensional k 𝔤 := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := k) (L := 𝔤)
  let C := LieSubalgebra.engel k x
  letI : C.IsCartanSubalgebra := hx
  exact ⟨_, exists_characterDetectingTorus_of_nilpotent_basis U hΔ hε hGen C
    (Module.finBasis k C) (engelSubalgebra_sup_derived_eq_top x)⟩

/-- Every finite-type Hopf domain over an algebraically closed characteristic-zero
field has a split closed torus detecting all its characters. -/
theorem exists_characterDetectingTorus :
    ∃ (n m : ℕ) (d : Fin n → Fin m → k)
      (f : H →ₐc[k] diagonalWeightAlgebra k d),
      Function.Surjective f ∧
      Function.Injective (splitTorusCharacterRestriction k f) ∧
      (∃ r : ℕ, Nonempty (Basis (Fin r) ℤ (diagonalCharacterLattice d))) ∧
      ∃ r : ℕ, Nonempty (Basis (Fin r) ℤ (Additive Γ[H])) := by
  obtain ⟨n, U, hΔ, hε, hGen⟩ := exists_generatingHopfMatrix k H
  obtain ⟨m, _, d, f, hf, _, hi, hTorus, hCharacters⟩ :=
    exists_characterDetectingTorus_of_generatingMatrix U hΔ hε hGen
  exact ⟨n, m, d, f, hf, hi, hTorus, hCharacters⟩

end

end EValuesFactorization
