import EValuesFactorization.PrincipalSimpleRootCoordinate
import WideE.HopfLieMatrix
import Mathlib.Algebra.Polynomial.Roots

/-! Any two nonzero polynomial parameterizations of a literal root line have the same points. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct

section Parameter

variable {k H A : Type*} [Field k] [CommRing H] [Algebra k H] [CommRing A] [Algebra k A]

/-- Polynomial rescaling changes the parameter by its image in the coefficient algebra. -/
theorem polynomialPoint_rescale (γ : H →ₐ[k] k[X]) (a : k) (t : A) :
    (Polynomial.aeval t).comp
        ((Polynomial.aeval (Polynomial.C a * (Polynomial.X : k[X]))).comp γ) =
      (Polynomial.aeval (algebraMap k A a * t)).comp γ := by
  rw [← AlgHom.comp_assoc]
  congr 1
  apply Polynomial.algHom_ext
  simp

/-- An invertible rescaling gives the same polynomial root point set
over every coefficient algebra. -/
theorem polynomialPoint_range_eq_of_rescale (γ δ : H →ₐ[k] k[X]) (a : kˣ)
    (h : δ = (Polynomial.aeval (Polynomial.C (a : k) * (Polynomial.X : k[X]))).comp γ) :
    Set.range (fun t : A => (Polynomial.aeval t).comp δ) =
      Set.range (fun t : A => (Polynomial.aeval t).comp γ) := by
  have hEval (t : A) : (Polynomial.aeval t).comp δ =
      (Polynomial.aeval (algebraMap k A (a : k) * t)).comp γ := by
    rw [h, polynomialPoint_rescale]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨algebraMap k A (a : k) * t, (hEval t).symm⟩
  · rintro ⟨t, rfl⟩
    let b := a.map (algebraMap k A).toMonoidHom
    let s := b.inv * t
    have hs : algebraMap k A (a : k) * s = t := by
      change b.val * (b.inv * t) = t
      rw [← mul_assoc, b.val_inv, one_mul]
    exact ⟨s, (hEval s).trans (by rw [hs])⟩

end Parameter

section Root

variable {k H L ι : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

set_option maxHeartbeats 1500000 in
/-- Two nonzero directions of the same Cartan root give polynomial
exponentials which differ only by a unit scalar in their parameter. -/
theorem exists_rootPolynomial_rescale_of_same_root
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ hopfInvariantDerivations k H)
    (j : C.root) (e f : L) (he : e ∈ rootVectorSpace j) (hf : f ∈ rootVectorSpace j)
    (he₀ : e ≠ 0) (hf₀ : f ≠ 0) (γ δ : H →ₐ[k] k[X])
    (hγ : ∀ t : k, U.val.map ((Polynomial.aeval t).comp γ) =
      IsNilpotent.exp (t • hopfLieMatrix U.val (F e)))
    (hδ : ∀ t : k, U.val.map ((Polynomial.aeval t).comp δ) =
      IsNilpotent.exp (t • hopfLieMatrix U.val (F f))) :
    ∃ a : kˣ, δ = (Polynomial.aeval (Polynomial.C (a : k) * (Polynomial.X : k[X]))).comp γ := by
  let e' : rootVectorSpace j := ⟨e, he⟩
  have he' : e' ≠ 0 := fun h => he₀ (congrArg Subtype.val h)
  have hDim : Module.finrank k (rootVectorSpace j) = 1 :=
    finrank_rootSpace_eq_one j.val (Finset.mem_filter.mp j.prop).2
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) e' he').mp hDim ⟨f, hf⟩
  have hScale : a • e = f := congrArg Subtype.val ha
  have ha₀ : a ≠ 0 := fun h => hf₀ (by rw [← hScale, h, zero_smul])
  let ρ := (hopfLieMatrixHom U.val hΔ).comp F
  letI : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  refine ⟨Units.mk0 a ha₀, AlgHom.ext fun x => ?_⟩
  apply Polynomial.funext
  intro t
  have hMat : U.val.map ((Polynomial.aeval t).comp δ) =
      U.val.map ((Polynomial.aeval (a * t)).comp γ) := by
    rw [hδ, hγ]
    change IsNilpotent.exp (t • ρ f) = IsNilpotent.exp ((a * t) • ρ e)
    rw [← hScale, LieHom.map_smul, smul_smul, mul_comm t a]
  have hEq : (Polynomial.aeval t).comp δ = (Polynomial.aeval (a * t)).comp γ := by
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨r, l⟩, rfl⟩
    exact congrArg (fun M : Matrix ι ι k => M r l) hMat
  rw [← Polynomial.coe_aeval_eq_eval]
  change ((Polynomial.aeval t).comp δ) x =
    ((Polynomial.aeval t).comp ((Polynomial.aeval (Polynomial.C a * (Polynomial.X : k[X]))).comp γ)) x
  rw [polynomialPoint_rescale]
  exact AlgHom.congr_fun hEq x

end Root

end

end EValuesFactorization
