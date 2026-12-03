import EValuesFactorization.GeometricOpenGeneration
import WideE.AffineDominanceExtension
import WideE.HopfDominance
import WideE.HopfProductDerivative
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.Polynomial.Derivation

/-! Polynomial one-parameter families with spanning tangent directions generate an affine group. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix Polynomial

variable {k H ν : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H] [Fintype ν]

set_option maxHeartbeats 1400000 in
/-- A subgroup containing the polynomial families through the identity whose
tangent directions span contains every point over any algebraically closed extension. -/
theorem subgroup_eq_top_of_spanning_polynomial_tangents_over_extension
    (γ : ν → (H →ₐ[k] k[X])) (x : ν → HopfLieVector k H k)
    (hZero : ∀ i, (Polynomial.aeval (0 : k)).comp (γ i) = Bialgebra.counitAlgHom k H)
    (hDeriv : ∀ i a, Polynomial.aeval (0 : k) ((γ i a).derivative) = x i (hopfCotangentProjection k H a))
    (hSpan : Surjective fun c : ν → k => ∑ i, c i • x i)
    (J : Type*) [Field J] [IsAlgClosed J] [Algebra k J] :
    letI : Group (H →ₐ[k] J) := hopfPointGroup (k := k) (H := H) (A := J)
    ∀ S : Subgroup (H →ₐ[k] J), (∀ i t, (Polynomial.aeval t).comp (γ i) ∈ S) → S = ⊤ := by
  classical
  letI : Group (H →ₐ[k] J) := hopfPointGroup (k := k) (H := H) (A := J)
  intro S hS
  let P := MvPolynomial ν k
  let I (i : ν) : k[X] →ₐ[k] P := Polynomial.aeval (MvPolynomial.X i : P)
  let g (i : ν) := (I i).comp (γ i)
  let l := (Finset.univ : Finset ν).toList.map g
  let f := hopfPointListProduct l
  let q : P →ₐ[k] k := MvPolynomial.aeval (0 : ν → k)
  let D (c : ν → k) : Derivation k P P := MvPolynomial.mkDerivation k fun i => MvPolynomial.C (c i)
  have hI₀ (i : ν) : q.comp (I i) = Polynomial.aeval (0 : k) := by
    apply Polynomial.algHom_ext
    change (MvPolynomial.aeval (0 : ν → k))
      ((Polynomial.aeval (MvPolynomial.X i : P)) Polynomial.X) =
        (Polynomial.aeval (0 : k)) Polynomial.X
    simp
  have hq (p : H →ₐ[k] P) (hp : p ∈ l) : q.comp p = Bialgebra.counitAlgHom k H := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    change q.comp ((I i).comp (γ i)) = _
    rw [← AlgHom.comp_assoc, hI₀, hZero]
  have hD (c : ν → k) (i : ν) (a : H) :
      q (D c (g i a)) = c i * x i (hopfCotangentProjection k H a) := by
    change q (D c (Polynomial.aeval (MvPolynomial.X i : P) (γ i a))) = _
    rw [Derivation.map_aeval, Algebra.id.smul_eq_mul, map_mul]
    have hDX : D c (MvPolynomial.X i) = MvPolynomial.C (c i) :=
      MvPolynomial.mkDerivation_X (A := P) k (fun j => MvPolynomial.C (c j)) i
    rw [hDX]
    rw [show (Polynomial.aeval (MvPolynomial.X i : P)) = I i from rfl, ← AlgHom.comp_apply, hI₀]
    rw [hDeriv]
    rw [show q (MvPolynomial.C (c i)) = c i from q.commutes (c i), mul_comm]
  have hDer (c : ν → k) (a : H) :
      q (D c (f a)) = (∑ i, c i • x i) (hopfCotangentProjection k H a) := by
    change q (D c (hopfPointListProduct l a)) = _
    rw [derivative_hopfPointListProduct_at_identity _ _ _ hq]
    simp only [l, List.map_map, Finset.sum_map_toList, Function.comp_apply, hD,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  letI := hopfCotangent_finiteDimensional k H
  let b := Module.finBasis k (HopfCotangent k H)
  choose a ha using fun i => hopfCotangentProjection_surjective k H (b i)
  choose c hc using fun i => hSpan (b.coord i)
  have hf : Injective f := by
    refine injective_hopfMap_of_tangent_jacobian b f q
      (hopfPointListProduct_at_identity q l hq) a ha (fun i => D (c i)) ?_
    have hId : Matrix.of (fun r i => q (D (c r) (f (a i)))) = 1 := by
      apply Matrix.ext
      intro r i
      change q (D (c r) (f (a i))) = _
      have hcr : ∑ j, c r j • x j = b.coord r := hc r
      rw [hDer, hcr, ha]
      simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]
    rw [hId, Matrix.det_one]
    exact one_ne_zero
  letI : Algebra.FiniteType k P := Algebra.FiniteType.mvPolynomial k ν
  have hEval (ev : P →ₐ[k] J) (p : H →ₐ[k] P) (hp : p ∈ l) : ev.comp p ∈ S := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    have hI : ev.comp (I i) = Polynomial.aeval (ev (MvPolynomial.X i)) := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, I, Polynomial.aeval_X]
    change ev.comp ((I i).comp (γ i)) ∈ S
    rw [← AlgHom.comp_assoc, hI]
    exact hS i _
  have hProduct (ev : P →ₐ[k] J) (m : List (H →ₐ[k] P))
      (hm : ∀ p ∈ m, ev.comp p ∈ S) : ev.comp (hopfPointListProduct m) ∈ S := by
    induction m with
    | nil =>
      rw [hopfPointListProduct_nil, hopfPointOne_postcompose]
      exact S.one_mem
    | cons p m ih =>
      rw [hopfPointListProduct_cons, hopfPointMul_postcompose]
      exact S.mul_mem (hm p List.mem_cons_self) (ih (fun u hu => hm u (List.mem_cons_of_mem _ hu)))
  exact subgroup_eq_top_of_dominantPointFamily f hf S (fun ev => hProduct ev l (hEval ev))

/-- The ground-field version of generation by spanning polynomial tangent directions. -/
theorem subgroup_eq_top_of_spanning_polynomial_tangents
    (γ : ν → (H →ₐ[k] k[X])) (x : ν → HopfLieVector k H k)
    (hZero : ∀ i, (Polynomial.aeval (0 : k)).comp (γ i) = Bialgebra.counitAlgHom k H)
    (hDeriv : ∀ i a, Polynomial.aeval (0 : k) ((γ i a).derivative) = x i (hopfCotangentProjection k H a))
    (hSpan : Surjective fun c : ν → k => ∑ i, c i • x i) :
    letI : Group (H →ₐ[k] k) := hopfPointGroup (k := k) (H := H) (A := k)
    ∀ S : Subgroup (H →ₐ[k] k), (∀ i t, (Polynomial.aeval t).comp (γ i) ∈ S) → S = ⊤ :=
  subgroup_eq_top_of_spanning_polynomial_tangents_over_extension γ x hZero hDeriv hSpan k

end

end EValuesFactorization
