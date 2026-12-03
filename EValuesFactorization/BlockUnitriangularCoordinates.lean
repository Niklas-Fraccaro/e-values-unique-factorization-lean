import EValuesFactorization.BlockUnitriangularSubgroup
import EValuesFactorization.UnitriangularPolynomialCoordinates
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Polynomial coordinates on the actual closed block unitriangular subgroups. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

universe u

/-- Every weight order on a finite index type can be refined to a total order. -/
theorem exists_equivFin_of_weights {ι β : Type*} [Fintype ι] [LinearOrder β] (w : ι → β) :
    ∃ e : ι ≃ Fin (Fintype.card ι), ∀ i j, w i < w j → e i < e j := by
  let g := Fintype.equivFin ι
  let f (i : ι) : β ×ₗ Fin (Fintype.card ι) := toLex (w i, g i)
  letI : LinearOrder ι := LinearOrder.lift' f (fun i j h =>
    g.injective (congrArg (fun x => (ofLex x).2) h))
  let e := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  exact ⟨e.toEquiv, fun i j h => e.strictMono (show f i < f j from Prod.Lex.left _ _ h)⟩

variable {k H : Type u} {ι β : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Fintype ι]
  [DecidableEq ι] [LinearOrder β] (w : ι → β) (U : (Matrix ι ι H)ˣ)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
  (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)

local notation "I" => blockUnitriangularIdeal w U.val
local notation "Q" => H ⧸ I
local notation "hI" => blockUnitriangularIdeal_isHopf w U hΔ hε

include hGen in
/-- The images of the faithful matrix coefficients generate the closed subgroup. -/
theorem blockUnitriangularQuotient_generates :
    Algebra.adjoin k (Set.range fun ij : ι × ι => Ideal.Quotient.mkₐ k I (U.val ij.1 ij.2)) = ⊤ := by
  have hr : Set.range (fun ij : ι × ι => Ideal.Quotient.mkₐ k I (U.val ij.1 ij.2)) =
      (Ideal.Quotient.mkₐ k I) '' Set.range (fun ij : ι × ι => U.val ij.1 ij.2) := by
    rw [Set.range_comp']
  rw [hr, Algebra.adjoin_image, hGen, Algebra.map_top, AlgHom.range_eq_top]
  exact Ideal.Quotient.mk_surjective

/-- Refining the weight order on a faithful matrix gives a unitriangular presentation. -/
def blockUnitriangularQuotientPresentation {n : ℕ} (e : ι ≃ Fin n)
    (he : ∀ i j, w i < w j → e i < e j) :
    letI := (hI).quotientHopf
    UnitriangularHopfPresentation k Q n := by
  classical
  letI := (hI).quotientHopf
  let π := (hI).quotientBialgHom
  let V := (U.map (Ideal.Quotient.mkₐ k I).toRingHom.mapMatrix.toMonoidHom).map
    (Matrix.reindexAlgEquiv k Q e).toAlgHom.toRingHom.toMonoidHom
  have hVal (i j : Fin n) : V.val i j = π (U.val (e.symm i) (e.symm j)) := rfl
  have hV := blockUnitriangular_quotientMatrix (k := k) w U
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [hVal, ← CoalgHomClass.map_comp_comul_apply π, hΔ, map_sum,
      Algebra.TensorProduct.map_tmul]
    exact Fintype.sum_equiv e _ _ fun a => by rw [Equiv.symm_apply_apply]; rfl
  · intro i j
    rw [hVal, CoalgHomClass.counit_comp_apply, hε]
    simp only [Equiv.apply_eq_iff_eq]
  · intro i j hij
    change j < i at hij
    rw [hVal]
    refine ((blockUnitriangular_iff_eq_one_on_nonstrict w _).mp hV _ _ ?_).trans ?_
    · intro hw
      have h := he _ _ hw
      rw [e.apply_symm_apply, e.apply_symm_apply] at h
      exact (not_lt_of_gt hij) h
    · exact Matrix.one_apply_ne (fun h => hij.ne (e.symm.injective h).symm)
  · intro i
    rw [hVal]
    exact (hV.2 (e.symm i) (e.symm i) rfl).trans (Matrix.one_apply_eq _)
  · convert blockUnitriangularQuotient_generates w U hGen using 2
    ext a
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨(e.symm i, e.symm j), hVal i j |>.symm⟩
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨(e i, e j), by simp only [hVal, Equiv.symm_apply_apply]; rfl⟩

include hΔ hε hGen in
/-- The underlying variety of the closed block unitriangular subgroup is affine space. -/
theorem blockUnitriangularQuotient_polynomial [CharZero k] [IsAlgClosed k] {n : ℕ}
    (e : ι ≃ Fin n) (he : ∀ i j, w i < w j → e i < e j) :
    ∃ d : ℕ, Nonempty (MvPolynomial (Fin d) k ≃ₐ[k] Q) := by
  letI := (hI).quotientHopf
  let P := blockUnitriangularQuotientPresentation w U hΔ hε hGen e he
  letI : Algebra.FiniteType k Q := P.finiteType
  letI := hopfCotangent_finiteDimensional k Q
  let E := hopfLieVectorInvariantDerivations (k := k) (H := Q)
  letI : FiniteDimensional k (HopfLieVector k Q k) := FiniteDimensional.of_fintype_basis
    ((Module.finBasis k (HopfCotangent k Q)).dualBasis)
  letI : FiniteDimensional k (hopfInvariantDerivations k Q) := E.finiteDimensional
  exact ⟨_, ⟨P.logarithmPolynomialEquiv (Module.finBasis k (hopfInvariantDerivations k Q))⟩⟩

end

end EValuesFactorization
