import EValuesFactorization.ActualLowestRootCoordinate
import EValuesFactorization.ActualSimpleKernelPointwise
import EValuesFactorization.ActualSimpleRootBlockSupport
import EValuesFactorization.BlockUnitriangularRootCoordinates

/-! Polynomial simple-root curves and their primitive kernel on the literal block factors. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H : Type u} {L ι η : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "exp" => IsNilpotent.exp

set_option maxHeartbeats 2600000 in
/-- The given opposite simple root directions integrate inside the two
actual strict factors. The negative root coordinate is primitive, its
value along that root curve is the parameter, and its kernel is preserved
by the positive root curve. -/
theorem exists_actualSimpleRootQuotientCurves
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (hF : Injective F) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = F d + z)
    (i : b.support) (r : C.root) (hr : (Φ).root r = -(Φ).root i.val)
    (e f : L) (he : e ∈ rootVectorSpace i.val) (hf : f ∈ rootVectorSpace r) (hf₀ : f ≠ 0) :
    let w' := (OrderDual.toDual ∘ w : ι → ℤᵒᵈ)
    let I := blockUnitriangularIdeal w U.val
    let I' := blockUnitriangularIdeal w' U.val
    let A := H ⧸ I
    let B := H ⧸ I'
    letI : HopfAlgebra k A := (blockUnitriangularIdeal_isHopf w U hΔ hε).quotientHopf
    let α := Ideal.Quotient.mkₐ k I
    let β := Ideal.Quotient.mkₐ k I'
    ∃ (ξ : A) (γx : B →ₐ[k] k[X]) (γy : A →ₐ[k] k[X]),
      IsNilpotent (hopfLieMatrix U.val (F e)) ∧ IsNilpotent (hopfLieMatrix U.val (F f)) ∧
      (∀ t : k, U.val.map (((Polynomial.aeval t).comp γx).comp β) = exp (t • hopfLieMatrix U.val (F e))) ∧
      (∀ t : k, U.val.map (((Polynomial.aeval t).comp γy).comp α) = exp (t • hopfLieMatrix U.val (F f))) ∧
      Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] ξ ∧
      Bialgebra.counitAlgHom k A ξ = 0 ∧ γy ξ = Polynomial.X ∧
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
  let α := Ideal.Quotient.mkₐ k I
  let β := Ideal.Quotient.mkₐ k I'
  let ρ := (hopfLieMatrixHom U.val hΔ).comp F
  let θ := hopfLieVectorInvariantDerivations (k := k) (H := H)
  have hρ : Injective ρ := (hopfLieMatrixHom_injective U.val hΔ hGen).comp hF
  have hr' : (Φ).root r (principalCartanElement b) = -(2 : k) := by
    rw [hr, LinearMap.neg_apply, principalCartanElement_simpleRoot b i]
  obtain ⟨ℓ, hℓ, hDeep, hOmit⟩ := exists_negativeSimpleRootCoordinate ρ hρ b r hr' f hf hf₀
  obtain ⟨hEs', hFs, hFfil⟩ := actualSimpleRoot_blockSupport U hΔ F b w hDiag i r hr e f he hf
  have hEs (j l : ι) (hjl : ¬w' j < w' l) : ρ e j l = 0 :=
    hEs' j l hjl
  have hEn : IsNilpotent (ρ e) := isNilpotent_of_strictBlockTriangular w' _ hEs
  have hFn : IsNilpotent (ρ f) := isNilpotent_of_strictBlockTriangular w _ hFs
  have hCot (v : L) : hopfCotangentMatrix U.val (θ.symm (F v)) = ρ v := by
    rw [← hopfLieMatrix_invariantDerivations, θ.apply_symm_apply]
    rfl
  obtain ⟨γx, hx, _, _⟩ := exists_blockUnitriangularRootCoordinates w' U hΔ hε hGen
    (θ.symm (F e)) (fun j l h => by rw [hCot]; exact hEs j l h)
  obtain ⟨γy, hy, hy₀, hyΔ⟩ := exists_blockUnitriangularRootCoordinates w U hΔ hε hGen
    (θ.symm (F f)) (fun j l h => by rw [hCot]; exact hFs j l h)
  have hxBase (t : k) : U.val.map (((Polynomial.aeval t).comp γx).comp β) = exp (t • ρ e) := by
    simpa only [hCot] using hx t
  have hyBase (t : k) : U.val.map (((Polynomial.aeval t).comp γy).comp α) = exp (t • ρ f) := by
    simpa only [hCot] using hy t
  have hx' (t : k) : U.val.map ((Polynomial.aeval t).comp (γx.comp β)) = exp (t • ρ e) := by
    rw [← AlgHom.comp_assoc]
    exact hxBase t
  let ξ := matrixLinearCoordinate ℓ (U.val.map α - 1)
  obtain ⟨hξ, hξ₀, hYξ⟩ := actualLowestRootCoordinate U hΔ hε hGen F b w hDiag hCompl
    ℓ hDeep (ρ f) hFfil hℓ γy hyBase
  have hClosed := exists_actualSimpleKernel_pointwiseConjugation c U hΔ hε hGen
    F b w hDiag hCompl i r hr f hf hf₀ ℓ hℓ hDeep hOmit e he (γx.comp β) hEn hx'
  exact ⟨ξ, γx, γy, hEn, hFn, hxBase, hyBase, hξ, hξ₀, hYξ, hy₀, hyΔ, hClosed⟩

end

end EValuesFactorization
