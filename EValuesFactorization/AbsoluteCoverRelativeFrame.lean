import EValuesFactorization.AbsoluteCoverFundamentalFrame

/-! The generating absolute matrix remains generating on the selected connected cover. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct Matrix

variable {k B S J H : Type*} [Field k] [CommRing B] [CommRing S] [CommRing J] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k J] [Algebra k H]
  [IsDomain B] [IsPrincipalIdealRing B] [Algebra.FiniteType k J]

set_option synthInstance.maxHeartbeats 85000

/-- The positive-rank absolute frame on the selected branch keeps its
differential matrix and generates the relative coordinates. -/
theorem exists_absoluteCoverRelativePositiveFundamentalFrame (X : AffineHopfTorsor k B S J)
    (D : Derivation k S S)
    (hX : ∀ s, tensorDerivation D (X.coaction s) = X.coaction (D s))
    (ρ : S →ₐ[k] S ⊗[k] H) (f : J →ₐ[k] H) (hf : Function.Surjective f)
    (hρ : ∀ s, Algebra.TensorProduct.map (AlgHom.id k S) f (X.coaction s) = ρ s) :
    ∃ (d : ℕ) (U : (Matrix (Fin (d + 1)) (Fin (d + 1)) H)ˣ)
      (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) S)ˣ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) B),
      Algebra.adjoin k (Set.range fun ij : Fin (d + 1) × Fin (d + 1) => U.val ij.1 ij.2) = ⊤ ∧
      Y.val.map ρ.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom ∧
      matrixDerivative D Y.val = (algebraMap B S).mapMatrix A * Y.val := by
  obtain ⟨d, V, Y, A, hGen, hY, hA⟩ := exists_absoluteCoverPositiveFundamentalFrame X D hX
  let n := d + 1
  let U := Units.map f.toRingHom.mapMatrix.toMonoidHom V
  refine ⟨d, U, Y, A, ?_, ?_, hA⟩
  · have hSet : Set.range (fun ij : Fin n × Fin n => U.val ij.1 ij.2) =
        f '' Set.range (fun ij : Fin n × Fin n => V.val ij.1 ij.2) :=
      Set.range_comp f _
    rw [hSet, Algebra.adjoin_image, hGen, Algebra.map_top]
    exact (AlgHom.range_eq_top f).mpr hf
  · let μ := (Algebra.TensorProduct.map (AlgHom.id k S) f).toRingHom
    let M : Matrix (Fin n) (Fin n) (S ⊗[k] J) →+* Matrix (Fin n) (Fin n) (S ⊗[k] H) := μ.mapMatrix
    let LJ := (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] J).toRingHom
    let LH := (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom
    let RJ := (Algebra.TensorProduct.includeRight : J →ₐ[k] S ⊗[k] J).toRingHom
    let RH := (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom
    have hC : M (Y.val.map X.coaction.toRingHom) = Y.val.map ρ.toRingHom :=
      Matrix.ext fun i j => hρ (Y.val i j)
    have hL : M (Y.val.map LJ) = Y.val.map LH := by
      apply Matrix.ext
      intro i j
      change Algebra.TensorProduct.map (AlgHom.id k S) f (Y.val i j ⊗ₜ[k] (1 : J)) = Y.val i j ⊗ₜ[k] (1 : H)
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    have hR : M (V.val.map RJ) = U.val.map RH := by
      apply Matrix.ext
      intro i j
      change Algebra.TensorProduct.map (AlgHom.id k S) f ((1 : S) ⊗ₜ[k] V.val i j) =
        (1 : S) ⊗ₜ[k] f (V.val i j)
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have h := congrArg M hY
    change M (Y.val.map X.coaction.toRingHom) = M (Y.val.map LJ * V.val.map RJ) at h
    rw [map_mul M, hC, hL, hR] at h
    exact h

/-- Restriction to a connected branch keeps the same differential matrix
and sends the absolute matrix coordinates to generating relative coordinates. -/
theorem exists_absoluteCoverRelativeFundamentalFrame (X : AffineHopfTorsor k B S J)
    (D : Derivation k S S)
    (hX : ∀ s, tensorDerivation D (X.coaction s) = X.coaction (D s))
    (ρ : S →ₐ[k] S ⊗[k] H) (f : J →ₐ[k] H) (hf : Function.Surjective f)
    (hρ : ∀ s, Algebra.TensorProduct.map (AlgHom.id k S) f (X.coaction s) = ρ s) :
    ∃ (n : ℕ) (U : (Matrix (Fin n) (Fin n) H)ˣ) (Y : (Matrix (Fin n) (Fin n) S)ˣ)
      (A : Matrix (Fin n) (Fin n) B),
      Algebra.adjoin k (Set.range fun ij : Fin n × Fin n => U.val ij.1 ij.2) = ⊤ ∧
      Y.val.map ρ.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom ∧
      matrixDerivative D Y.val = (algebraMap B S).mapMatrix A * Y.val := by
  obtain ⟨d, U, Y, A, hGen, hY, hA⟩ := exists_absoluteCoverRelativePositiveFundamentalFrame X D hX ρ f hf hρ
  exact ⟨d + 1, U, Y, A, hGen, hY, hA⟩

end EValuesFactorization
