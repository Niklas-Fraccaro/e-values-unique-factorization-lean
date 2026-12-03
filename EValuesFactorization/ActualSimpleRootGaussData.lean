import EValuesFactorization.ActualSimpleRootMatrixPair
import EValuesFactorization.ActualSimpleRootQuotientCurves
import EValuesFactorization.RootPolynomialField

/-! The simple rank-one Gauss data for the literal strict block subgroups. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H : Type u} {J ι η : Type*}
  [Field k] [CharZero k] [IsAlgClosed k] [Field J] [CharZero J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

local notation "g" => hopfInvariantDerivations k H
local notation "Mat" => Matrix ι ι k
local notation "MatJ" => Matrix ι ι J
local notation "Φ" => LieAlgebra.IsKilling.rootSystem
local notation "exp" => IsNilpotent.exp

set_option maxHeartbeats 1800000 in
/-- The literal strict block quotients supply the two polynomial root curves
and the primitive lowest-root coordinate used in a simple Gauss update.
The kernel of that coordinate is preserved by conjugation by the opposite
root, and the same exponential matrices work over the coefficient field. -/
theorem exists_actualSimpleRootGaussData
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (Φ C).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)))
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d)
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = S.incl d + z)
    (i : b.support) :
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    let I := blockUnitriangularIdeal w U.val
    let I' := blockUnitriangularIdeal w' U.val
    let A := H ⧸ I
    let B := H ⧸ I'
    letI : HopfAlgebra k A := (blockUnitriangularIdeal_isHopf w U hΔ hε).quotientHopf
    let α := Ideal.Quotient.mkₐ k I
    let β := Ideal.Quotient.mkₐ k I'
    ∃ (u : ι → ℤ) (E F : MatJ) (ξ : A)
      (γx : B →ₐ[k] k[X]) (γy : A →ₐ[k] k[X]),
      hopfLieMatrix U.val (S.incl ((Φ C).coroot i.val : C)) = Matrix.diagonal (fun j => (u j : k)) ∧
      (∃ e ∈ rootVectorSpace i.val, e ≠ 0 ∧
        E = (hopfLieMatrix U.val (S.incl e)).map (algebraMap k J) ∧
        ∀ t : k, U.val.map (((Polynomial.aeval t).comp γx).comp β) =
          exp (t • hopfLieMatrix U.val (S.incl e))) ∧
      IsSl2Triple (Matrix.diagonal (fun j => (u j : J))) E F ∧ IsNilpotent E ∧ IsNilpotent F ∧
      (∀ t : J, U.val.map (((Polynomial.aeval t).comp γx).comp β) = exp (t • E)) ∧
      (∀ t : J, U.val.map (((Polynomial.aeval t).comp γy).comp α) = exp (t • F)) ∧
      Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] ξ ∧
      Bialgebra.counitAlgHom k A ξ = 0 ∧
      γy ξ = Polynomial.X ∧
      (Polynomial.aeval (0 : k)).comp γy = Bialgebra.counitAlgHom k A ∧
      (∀ a : A, Algebra.TensorProduct.map γy γy (Coalgebra.comul (R := k) a) =
        Polynomial.aeval ((Polynomial.X : k[X]) ⊗ₜ[k] (1 : k[X]) +
          (1 : k[X]) ⊗ₜ[k] (Polynomial.X : k[X])) (γy a)) ∧
      let Q := A ⧸ Ideal.span ({ξ} : Set A)
      let σ := (Ideal.Quotient.mkₐ k (Ideal.span ({ξ} : Set A))).comp α
      ∀ (t : k) (p : Q →ₐ[k] k), ∃ q : Q →ₐ[k] k,
        q.comp σ = polynomialRootConjugation (γx.comp β) t (p.comp σ) := by
  let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
  let I := blockUnitriangularIdeal w U.val
  let I' := blockUnitriangularIdeal w' U.val
  let A := H ⧸ I
  let hI := blockUnitriangularIdeal_isHopf w U hΔ hε
  letI : HopfAlgebra k A := hI.quotientHopf
  let α : H →ₐc[k] A := hI.quotientBialgHom
  let β := Ideal.Quotient.mkₐ k I'
  let ρ := (hopfLieMatrixHom U.val hΔ).comp S.incl
  let M : Mat →+* MatJ := (algebraMap k J).mapMatrix
  obtain ⟨e, f, r, u, hr, he, he₀, hfR, hf₀, hCoroot, hSl2⟩ :=
    exists_actualSimpleRootMatrixPair (J := J) U hΔ hGen S C hCartanDiagonal i.val
  obtain ⟨ξ, γx, γy, hEn, hFn, hxBase, hyBase, hξ, hξ₀, hYξ, hy₀, hyΔ, hClosed⟩ :=
    exists_actualSimpleRootQuotientCurves c U hΔ hε hGen S.incl Subtype.val_injective
      b w hDiag hCompl i r hr e f he hfR hf₀
  have hx' (t : k) : U.val.map ((Polynomial.aeval t).comp (γx.comp β)) = exp (t • ρ e) := by
    rw [← AlgHom.comp_assoc]
    exact hxBase t
  have hy' (t : k) : U.val.map ((Polynomial.aeval t).comp (γy.comp (α : H →ₐ[k] A))) =
      exp (t • ρ f) := by
    rw [← AlgHom.comp_assoc]
    exact hyBase t
  refine ⟨u, M (ρ e), M (ρ f), ξ, γx, γy, hCoroot, ⟨e, he, he₀, rfl, hxBase⟩, hSl2, hEn.map M, hFn.map M,
    ?_, ?_, hξ, hξ₀, hYξ, hy₀, hyΔ, hClosed⟩
  · intro t
    rw [AlgHom.comp_assoc]
    exact rootPolynomial_matrix_over_field U.val (γx.comp β) (ρ e) hEn hx' t
  · intro t
    rw [AlgHom.comp_assoc]
    exact rootPolynomial_matrix_over_field U.val (γy.comp (α : H →ₐ[k] A)) (ρ f) hFn hy' t

end

end EValuesFactorization
