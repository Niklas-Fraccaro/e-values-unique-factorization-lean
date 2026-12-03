import EValuesFactorization.CartanRootCharacter
import EValuesFactorization.TorusCharacterRestriction
import Mathlib.Algebra.Lie.CartanSubalgebra

/-! Every nonzero entry of a reductive root matrix carries the same actual torus character. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieModule WideE
open scoped Matrix TensorProduct

variable {k H W ι : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup W] [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "Mat" => Matrix ι ι k

set_option maxHeartbeats 2600000 in
/-- The literal split torus acts on a root direction through the same
weight difference at every nonzero matrix entry. The full torus
differential detects equality in the character lattice. -/
theorem exists_actualTorusRootCharacter
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) (C : LieSubalgebra k S) [C.IsCartanSubalgebra]
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d)
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = S.incl d + z)
    (d : ι → W) [IsDomain (diagonalWeightAlgebra k d)]
    (π : H →ₐc[k] diagonalWeightAlgebra k d) (hπ : Surjective π)
    (hTorus : ∀ i j, π (U.val i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (e : S) (he₀ : e ≠ 0) (a : C → k) (he : ∀ z : C, ⁅z.val, e⁆ = a z • e) :
    ∃ χ : diagonalCharacterLattice d,
      ∀ i j, hopfLieMatrix U.val (S.incl e) i j ≠ 0 →
        diagonalCharacter d i - diagonalCharacter d j = χ := by
  let Λ := diagonalCharacterLattice d
  let Q := diagonalWeightAlgebra k d
  letI : Algebra.FiniteType k Q := Algebra.FiniteType.of_surjective inferInstance (π : H →ₐ[k] Q) hπ
  let ε := Bialgebra.counitAlgHom k Q
  let μ (x : Λ) : Q := MonoidAlgebra.of k _ (Multiplicative.ofAdd x)
  let q (V : hopfInvariantDerivations k Q) : Λ →+ k :=
    { toFun := fun x => ε (V.val (μ x))
      map_zero' := by
        have hμ : μ 0 = 1 := (MonoidAlgebra.of k _).map_one
        rw [hμ, Derivation.map_one_eq_zero, map_zero]
      map_add' := fun x y => by
        have hμ : μ (x + y) = μ x * μ y := (MonoidAlgebra.of k _).map_mul
          (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
        have hε (x : Λ) : ε (μ x) = 1 := counit_monoidAlgebra_of (Multiplicative.ofAdd x)
        rw [hμ, V.val.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          hε, hε, one_mul, one_mul, add_comm] }
  have hSep (x y : Λ) (h : ∀ V, q V x = q V y) : x = y := by
    let b := Multiplicative.ofAdd (x - y)
    let u := splitTorusMonomial k b
    have hD : characterDifferential k u = 0 := by
      ext V
      change q V (x - y) = 0
      rw [map_sub, h V, sub_self]
    have hu := character_eq_one_of_differential_eq_zero k u hD
    apply sub_eq_zero.mp
    change b = 1
    apply (splitTorusCharacterGroupEquiv k).injective
    exact hu.trans ((splitTorusCharacterGroupEquiv k).map_one).symm
  let ρ := hopfLieMatrixHom U.val hΔ
  have hρ : Injective ρ := hopfLieMatrixHom_injective U.val hΔ hGen
  let X := ρ (S.incl e)
  have hX : X ≠ 0 := fun h =>
    he₀ (Subtype.val_injective (hρ (h.trans (ρ.map_zero).symm)))
  have hEntry : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hX (Matrix.ext h)
  obtain ⟨i₀, j₀, hij₀⟩ := hEntry
  have hRoot (V : hopfInvariantDerivations k Q) :
      ∃ s : k, ⁅Matrix.diagonal (fun i => q V (diagonalCharacter d i)), X⁆ = s • X := by
    let D := hopfInvariantDerivationsMap π V
    have hDiag : ρ D = Matrix.diagonal (fun i => q V (diagonalCharacter d i)) := by
      apply Matrix.ext
      intro i j
      change Bialgebra.counitAlgHom k H (D.val (U.val i j)) = _
      rw [hopfInvariantDerivationsMap_counit, hTorus, Matrix.diagonal_apply]
      split_ifs with h
      · rfl
      · rw [map_zero, map_zero]
    have hComm (z : C) : ⁅D, S.incl z⁆ = 0 := by
      obtain ⟨w, hw⟩ := hCartanDiagonal z
      apply hρ
      rw [ρ.map_lie, ρ.map_zero, hDiag, show ρ (S.incl z) = _ from hw]
      simp only [Ring.lie_def, Matrix.diagonal_mul_diagonal, mul_comm, sub_self]
    obtain ⟨z, Z, hZ, hD⟩ := hCompl D
    have hCentral (v : g) : ⁅Z, v⁆ = 0 := by
      rw [← lie_skew, (mem_maxTrivSubmodule k g g Z).mp hZ v, neg_zero]
    have hz : z ∈ C := by
      have hN : C.normalizer = C := by
        ext v
        change v ∈ C.toLieSubmodule.normalizer ↔ v ∈ C.toLieSubmodule
        rw [C.normalizer_eq_self_of_isCartanSubalgebra]
      rw [← hN, C.mem_normalizer_iff]
      intro y hy
      have h := hComm ⟨y, hy⟩
      change ⁅D, S.incl y⁆ = 0 at h
      rw [hD, add_lie, hCentral, add_zero, ← S.incl.map_lie] at h
      have hzy : (⁅z, y⁆ : S) = 0 := by
        apply Subtype.val_injective
        exact h
      rw [hzy]
      exact C.zero_mem
    let z' : C := ⟨z, hz⟩
    refine ⟨a z', ?_⟩
    have h : ⁅D, S.incl e⁆ = a z' • S.incl e := by
      rw [hD, add_lie, hCentral, add_zero, ← S.incl.map_lie,
        show ⁅z, e⁆ = a z' • e from he z', LieHom.map_smul]
    rw [← hDiag, ← ρ.map_lie, h, LieHom.map_smul]
  refine ⟨diagonalCharacter d i₀ - diagonalCharacter d j₀, fun i j hij => hSep _ _ fun V => ?_⟩
  obtain ⟨s, hs⟩ := hRoot V
  exact (diagonalWeightDifference_apply_of_bracket_entry (diagonalCharacter d) (q V) X s hs i j hij).trans
    (diagonalWeightDifference_apply_of_bracket_entry (diagonalCharacter d) (q V) X s hs i₀ j₀ hij₀).symm

end

end EValuesFactorization
