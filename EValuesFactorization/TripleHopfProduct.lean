import WideE.HopfDominance
import WideE.HopfProductDerivative
import WideE.AdjointCentralizerTangent
import MixedRelativeTensorDerivation

/-! The coordinate map of a product of three closed subgroup inclusions. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped TensorProduct Matrix

variable {k H A B C : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]

local notation "T" => (A ⊗[k] B) ⊗[k] C
local notation "ε" => Bialgebra.counitAlgHom k H

/-- Multiply three points after embedding their coefficient rings in the tensor product. -/
def tripleHopfProduct (πA : H →ₐc[k] A) (πB : H →ₐc[k] B) (πC : H →ₐc[k] C) :
    H →ₐ[k] T :=
  let l : A ⊗[k] B →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let r : C →ₐ[k] T := Algebra.TensorProduct.includeRight
  hopfPointListProduct
    [l.comp (Algebra.TensorProduct.includeLeft.comp (πA : H →ₐ[k] A)),
     l.comp (Algebra.TensorProduct.includeRight.comp (πB : H →ₐ[k] B)),
     r.comp (πC : H →ₐ[k] C)]

set_option synthInstance.maxHeartbeats 200000 in
private def tripleProductDerivation (x : HopfLieVector k A k) (y : HopfLieVector k B k)
    (z : HopfLieVector k C k) : Derivation k T T :=
  mixedRelativeTensorDerivation (0 : Derivation k k k)
    (mixedRelativeTensorDerivation (0 : Derivation k k k) (hopfLieVectorInvariantDerivations x).val
      (hopfLieVectorInvariantDerivations y).val (by simp) (by simp))
    (hopfLieVectorInvariantDerivations z).val (by simp) (by simp)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The product is dominant if the sum of the three Lie subspaces is the whole tangent space. -/
theorem tripleHopfProduct_injective [IsDomain T]
    (πA : H →ₐc[k] A) (πB : H →ₐc[k] B) (πC : H →ₐc[k] C)
    (hSpan : ∀ t : HopfLieVector k H k, ∃ (x : HopfLieVector k A k) (y : HopfLieVector k B k)
      (z : HopfLieVector k C k),
      hopfLiePullback (πA : H →ₐ[k] A) (BialgHomClass.counitAlgHom_comp πA) x +
        hopfLiePullback (πB : H →ₐ[k] B) (BialgHomClass.counitAlgHom_comp πB) y +
        hopfLiePullback (πC : H →ₐ[k] C) (BialgHomClass.counitAlgHom_comp πC) z = t) :
    Injective (tripleHopfProduct πA πB πC) := by
  classical
  let fA : H →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp
    (Algebra.TensorProduct.includeLeft.comp (πA : H →ₐ[k] A))
  let fB : H →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp
    (Algebra.TensorProduct.includeRight.comp (πB : H →ₐ[k] B))
  let fC : H →ₐ[k] T := Algebra.TensorProduct.includeRight.comp (πC : H →ₐ[k] C)
  let q : T →ₐ[k] k := tensorPoint (tensorPoint (Bialgebra.counitAlgHom k A)
    (Bialgebra.counitAlgHom k B)) (Bialgebra.counitAlgHom k C)
  have hA (a : H) : q (fA a) = ε a := by
    change q ((πA a ⊗ₜ[k] (1 : B)) ⊗ₜ[k] (1 : C)) = ε a
    simp only [q, tensorPoint_tmul, map_one, mul_one]
    exact DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp πA) a
  have hB (a : H) : q (fB a) = ε a := by
    change q ((((1 : A) ⊗ₜ[k] πB a)) ⊗ₜ[k] (1 : C)) = ε a
    simp only [q, tensorPoint_tmul, map_one, one_mul, mul_one]
    exact DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp πB) a
  have hC (a : H) : q (fC a) = ε a := by
    change q ((1 : A ⊗[k] B) ⊗ₜ[k] πC a) = ε a
    simp only [q, tensorPoint_tmul, map_one, one_mul]
    exact DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp πC) a
  have hAll (p : H →ₐ[k] T) (hp : p ∈ [fA, fB, fC]) : q.comp p = ε := by
    rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hp) with rfl | rfl | rfl
    · exact AlgHom.ext hA
    · exact AlgHom.ext hB
    · exact AlgHom.ext hC
  let f := tripleHopfProduct πA πB πC
  have hq : q.comp f = ε := hopfPointListProduct_at_identity q _ hAll
  have hfun (x : HopfLieVector k A k) (y : HopfLieVector k B k) (z : HopfLieVector k C k)
      (a : H) :
      q (tripleProductDerivation x y z (f a)) =
        x (hopfCotangentProjection k A (πA a)) + y (hopfCotangentProjection k B (πB a)) +
          z (hopfCotangentProjection k C (πC a)) := by
    change q (tripleProductDerivation x y z (hopfPointListProduct [fA, fB, fC] a)) = _
    rw [derivative_hopfPointListProduct_at_identity _ _ _ hAll]
    change q (tripleProductDerivation x y z ((πA a ⊗ₜ[k] (1 : B)) ⊗ₜ[k] (1 : C))) +
      (q (tripleProductDerivation x y z (((1 : A) ⊗ₜ[k] πB a) ⊗ₜ[k] (1 : C))) +
      (q (tripleProductDerivation x y z (((1 : A) ⊗ₜ[k] (1 : B)) ⊗ₜ[k] πC a)) + 0)) = _
    simp only [tripleProductDerivation, mixedRelativeTensorDerivation_tmul, Derivation.map_one_eq_zero,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero, q, tensorPoint_tmul,
      map_one, one_mul, mul_one, hopfLieVectorInvariantDerivations_counit, add_assoc]
  letI := hopfCotangent_finiteDimensional k H
  let b := Module.finBasis k (HopfCotangent k H)
  choose s hs using fun i => hopfCotangentProjection_surjective k H (b i)
  choose x y z hz using fun i => hSpan (b.coord i)
  let D (i : Fin (Module.finrank k (HopfCotangent k H))) := tripleProductDerivation (x i) (y i) (z i)
  refine injective_hopfMap_of_tangent_jacobian b f q hq s hs D ?_
  have hEq : Matrix.of (fun r i => q (D r (f (s i)))) = 1 := by
    apply Matrix.ext
    intro r i
    change q (tripleProductDerivation (x r) (y r) (z r) (f (s i))) = _
    rw [hfun]
    have hProjected := congrArg (fun v : HopfLieVector k H k =>
      v (hopfCotangentProjection k H (s i))) (hz r)
    simp only [LinearMap.add_apply, hopfLiePullback_projection] at hProjected
    rw [hs] at hProjected
    refine hProjected.trans ?_
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [hEq, Matrix.det_one]
  exact one_ne_zero

end

end EValuesFactorization
