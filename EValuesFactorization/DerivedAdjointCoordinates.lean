import EValuesFactorization.ConjugationCoordinateMatrix
import EValuesFactorization.RegularCoordinateImageFamily
import WideE.HopfAdjointLieEquiv
import Mathlib.Algebra.Lie.Solvable

/-! Literal adjoint coordinates on the first derived Lie ideal. -/

noncomputable section

open LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

namespace EValuesFactorization

section DerivedRestriction

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- A Lie homomorphism acts linearly on the first derived ideal. -/
def derivedLieRestriction (g : L →ₗ⁅k⁆ L) : derivedSeries k L 1 →ₗ[k] derivedSeries k L 1 :=
  (g.toLinearMap.comp (derivedSeries k L 1).incl.toLinearMap).codRestrict
    (derivedSeries k L 1).toSubmodule fun x =>
      LieIdeal.derivedSeries_map_le (f := g) 1 (LieIdeal.mem_map (f := g) x.property)

end DerivedRestriction

variable {k H ι η μ : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

set_option maxHeartbeats 1300000 in
/-- The derived adjoint action reads the literal conjugation of the derived
matrix vectors in the original faithful representation. The same coordinate
forms apply over arbitrary coefficient algebras. -/
theorem exists_hopfDerivedAdjointCoordinates (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (b : Basis η k (HopfCotangent k H)) (s : Basis μ k 𝔰) :
    let M := hopfLieMatrixHom U.val hΔ
    let v : μ → Matrix ι ι k := fun j => M (s j : 𝔤)
    ∃ c : μ → Matrix ι ι k →ₗ[k] k,
      (∀ i (y : 𝔰), c i (M y) = s.coord i y) ∧
      ∀ (p : H →ₐ[k] k) (i j : μ),
        p (conjugationCoordinateMatrix c v U i j) =
          s.coord i (derivedLieRestriction (hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p).toLieHom
            (s j)) := by
  let M := hopfLieMatrixHom U.val hΔ
  let e : 𝔰 →ₗ[k] Matrix ι ι k := M.toLinearMap.comp (derivedSeries k 𝔤 1).incl.toLinearMap
  have he : Function.Injective e := (hopfLieMatrixHom_injective U.val hΔ hGen).comp Subtype.val_injective
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective e (LinearMap.ker_eq_bot.mpr he)
  let c (i : μ) : Matrix ι ι k →ₗ[k] k := (s.coord i).comp r
  have hCoord (i : μ) (y : 𝔰) : c i (M y) = s.coord i y := by
    have h := DFunLike.congr_fun hr y
    exact congrArg (s.coord i) h
  refine ⟨c, hCoord, ?_⟩
  intro p i j
  let x : 𝔤 := s j
  let Ad := hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p
  let P := hopfPointMatrix U hΔ hε p
  let v : μ → Matrix ι ι k := fun j => M (s j : 𝔤)
  have hConj : M (Ad x) = P.val * M x * P.inv := by
    change hopfLieMatrix U.val (Ad x) = _
    rw [show Ad x = hopfLieVectorInvariantDerivations (hopfAdjoint p (hopfLieVectorInvariantDerivations.symm x))
        from hopfAdjointInvariantDerivationsLieEquiv_apply b U hΔ hε hGen p x,
      hopfLieMatrix_invariantDerivations, hopfCotangentMatrix_adjoint,
      ← hopfLieMatrix_invariantDerivations, LinearEquiv.apply_symm_apply]
    rfl
  have hEval := congrArg (fun Q : Matrix μ μ k => Q i j) (conjugationCoordinateMatrix_map c v p U)
  change p (conjugationCoordinateMatrix c v U i j) = conjugationCoordinateMatrix c v P i j at hEval
  change p (conjugationCoordinateMatrix c v U i j) = s.coord i (derivedLieRestriction Ad.toLieHom (s j))
  rw [hEval, conjugationCoordinateMatrix_base, ← hConj]
  exact hCoord i (derivedLieRestriction Ad.toLieHom (s j))

variable [Infinite k]

set_option maxHeartbeats 1300000 in
/-- A polynomial matrix family with the same derived conjugation coordinates
as scalar points at each parameter is regular into their coordinate image. -/
theorem exists_derivedAdjointPolynomialFamily (c : μ → Matrix ι ι k →ₗ[k] k)
    (v : μ → Matrix ι ι k) (U : (Matrix ι ι H)ˣ) (G : (Matrix ι ι (Polynomial k))ˣ)
    (hPoints : ∀ t : k, ∃ p : H →ₐ[k] k,
      conjugationCoordinateMatrix c v (Units.map (Polynomial.aeval t).toRingHom.mapMatrix.toMonoidHom G) =
        conjugationCoordinateMatrix c v (Units.map p.toRingHom.mapMatrix.toMonoidHom U)) :
    let a (ij : μ × μ) := conjugationCoordinateMatrix c v U ij.1 ij.2
    let D := Algebra.adjoin k (Set.range a)
    ∃ d : D →ₐ[k] Polynomial k, ∀ i j,
      d ⟨a (i, j), Algebra.subset_adjoin (Set.mem_range_self (i, j))⟩ =
        conjugationCoordinateMatrix c v G i j := by
  let a (ij : μ × μ) := conjugationCoordinateMatrix c v U ij.1 ij.2
  let z (ij : μ × μ) := conjugationCoordinateMatrix c v G ij.1 ij.2
  have hScalar (t : k) : ∃ p : H →ₐ[k] k, ∀ ij : μ × μ, p (a ij) = (z ij).eval t := by
    obtain ⟨p, hp⟩ := hPoints t
    refine ⟨p, fun ij => ?_⟩
    have h₀ := conjugationCoordinateMatrix_map c v p U
    have h₁ := conjugationCoordinateMatrix_map c v (Polynomial.aeval t : Polynomial k →ₐ[k] k) G
    have h := congrArg (fun M : Matrix μ μ k => M ij.1 ij.2) (h₀.trans (hp.symm.trans h₁.symm))
    exact h
  obtain ⟨d, hd, _⟩ := exists_polynomialCoordinateImageFamily a z hScalar
  exact ⟨d, fun i j => hd (i, j)⟩

end EValuesFactorization
