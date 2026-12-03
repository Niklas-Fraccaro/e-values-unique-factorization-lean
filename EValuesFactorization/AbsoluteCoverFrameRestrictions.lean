import EValuesFactorization.AbsoluteCoverFundamentalFrame
import EValuesFactorization.AbsoluteCoverKernelFrame

/-! One absolute fundamental frame restricts to the finite kernel and to
the connected cover through their respective original inclusions. -/

namespace EValuesFactorization

noncomputable section

open Function StrictEUnit WideE
open scoped TensorProduct Matrix

variable {k R S G H J : Type*} [Field k]
  [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [CommRing G] [HopfAlgebra k G] [Algebra.FiniteType k G]
  [CommRing H] [Algebra k H] [CommRing J] [Algebra k J]

local notation "I" => fun d : ℕ => Fin (d + 1)

set_option maxHeartbeats 1300000 in
/-- The same positive frame supplies the matrix used for finite-cover
arithmetic and the generating matrix used for the later connected quotient. -/
theorem exists_absoluteCoverFrame_on_both_restrictions
    (T : AffineHopfTorsor k R S G) (D : Derivation k S S)
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (r : G →ₐ[k] H) (hr : Surjective r) (s : G →ₐ[k] J) (hs : Surjective s)
    (ρ : S →ₐ[k] S ⊗[k] H) (σ : S →ₐ[k] S ⊗[k] J)
    (hρ : ∀ a, Algebra.TensorProduct.map (AlgHom.id k S) r (T.coaction a) = ρ a)
    (hσ : ∀ a, Algebra.TensorProduct.map (AlgHom.id k S) s (T.coaction a) = σ a) :
    ∃ (d : ℕ) (U : (Matrix (I d) (I d) H)ˣ) (V : (Matrix (I d) (I d) J)ˣ)
      (Y : (Matrix (I d) (I d) S)ˣ) (C : Matrix (I d) (I d) R),
      Algebra.adjoin k (Set.range fun ij : I d × I d => U.val ij.1 ij.2) = ⊤ ∧
      Algebra.adjoin k (Set.range fun ij : I d × I d => V.val ij.1 ij.2) = ⊤ ∧
      matrixDerivative D Y.val = (algebraMap R S).mapMatrix C * Y.val ∧
      Y.val.map ρ.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
          U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom ∧
      Y.val.map σ.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] J).toRingHom *
          V.val.map (Algebra.TensorProduct.includeRight : J →ₐ[k] S ⊗[k] J).toRingHom := by
  obtain ⟨d, W, Y, C, hGen, hY, hC⟩ := exists_absoluteCoverPositiveFundamentalFrame T D hT
  let U := Units.map r.toRingHom.mapMatrix.toMonoidHom W
  let V := Units.map s.toRingHom.mapMatrix.toMonoidHom W
  exact ⟨d, U, V, Y, C, coverFrame_restrict_generation r hr W.val hGen,
    coverFrame_restrict_generation s hs W.val hGen, hC,
    coverFrame_restrict_coaction (T.coaction.restrictScalars k) r ρ hρ Y.val W.val hY,
    coverFrame_restrict_coaction (T.coaction.restrictScalars k) s σ hσ Y.val W.val hY⟩

end

end EValuesFactorization
