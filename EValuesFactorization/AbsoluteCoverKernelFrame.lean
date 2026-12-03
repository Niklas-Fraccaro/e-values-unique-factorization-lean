import EValuesFactorization.AbsoluteCoverRelativeFrame

/-! One frame for the connected cover and its finite kernel. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct Matrix

variable {k B S J H : Type*} [Field k] [CommRing B] [CommRing S] [CommRing J] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k J] [Algebra k H]
  [IsDomain B] [IsPrincipalIdealRing B] [Algebra.FiniteType k J]

set_option synthInstance.maxHeartbeats 85000

/-- Restriction of the group coordinates acts on the same matrix. -/
theorem coverFrame_restrict_coaction
    {K ι : Type*} [CommRing K] [Algebra k K] [Fintype ι] [DecidableEq ι]
    (ρ : S →ₐ[k] S ⊗[k] H) (γ : H →ₐ[k] K) (ρK : S →ₐ[k] S ⊗[k] K)
    (hρK : ∀ s, Algebra.TensorProduct.map (AlgHom.id k S) γ (ρ s) = ρK s)
    (Y : Matrix ι ι S) (U : Matrix ι ι H)
    (hY : Y.map ρ.toRingHom =
      Y.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom) :
    Y.map ρK.toRingHom =
      Y.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] K).toRingHom *
        (U.map γ.toRingHom).map
          (Algebra.TensorProduct.includeRight : K →ₐ[k] S ⊗[k] K).toRingHom := by
  let j := (Algebra.TensorProduct.map (AlgHom.id k S) γ).toRingHom
  let LH : S →ₐ[k] S ⊗[k] H := Algebra.TensorProduct.includeLeft
  let RH : H →ₐ[k] S ⊗[k] H := Algebra.TensorProduct.includeRight
  let LK : S →ₐ[k] S ⊗[k] K := Algebra.TensorProduct.includeLeft
  let RK : K →ₐ[k] S ⊗[k] K := Algebra.TensorProduct.includeRight
  have hL (s : S) : j (LH s) = LK s := by
    change (Algebra.TensorProduct.map (AlgHom.id k S) γ) (s ⊗ₜ[k] (1 : H)) =
      s ⊗ₜ[k] (1 : K)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  have hR (u : H) : j (RH u) = RK (γ u) := by
    change (Algebra.TensorProduct.map (AlgHom.id k S) γ) ((1 : S) ⊗ₜ[k] u) =
      (1 : S) ⊗ₜ[k] γ u
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have h := congrArg j.mapMatrix hY
  rw [map_mul] at h
  exact (Matrix.ext fun i j => (hρK (Y i j)).symm).trans <|
    h.trans <| congrArg₂ (· * ·)
      (Matrix.ext fun i j => hL (Y i j))
      (Matrix.ext fun i j => hR (U i j))

/-- A surjective restriction keeps the group matrix generating on
the restricted coordinate algebra. -/
theorem coverFrame_restrict_generation
    {K ι : Type*} [CommRing K] [Algebra k K]
    (γ : H →ₐ[k] K) (hγ : Function.Surjective γ) (U : Matrix ι ι H)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U ij.1 ij.2) = ⊤) :
    Algebra.adjoin k (Set.range fun ij : ι × ι => (U.map γ.toRingHom) ij.1 ij.2) = ⊤ := by
  have hSet : Set.range (fun ij : ι × ι => (U.map γ.toRingHom) ij.1 ij.2) =
      γ '' Set.range (fun ij : ι × ι => U ij.1 ij.2) := Set.range_comp γ _
  rw [hSet, Algebra.adjoin_image, hGen, Algebra.map_top]
  exact (AlgHom.range_eq_top γ).mpr hγ

/-- On the selected branch a single positive frame is equivariant for the
connected cover and its finite kernel. -/
theorem exists_absoluteCoverRelativePositiveFundamentalFrame_with_kernel
    {K : Type*} [CommRing K] [Algebra k K] (X : AffineHopfTorsor k B S J)
    (D : Derivation k S S)
    (hX : ∀ s, tensorDerivation D (X.coaction s) = X.coaction (D s))
    (ρ : S →ₐ[k] S ⊗[k] H) (f : J →ₐ[k] H) (hf : Function.Surjective f)
    (hρ : ∀ s, Algebra.TensorProduct.map (AlgHom.id k S) f (X.coaction s) = ρ s)
    (γ : H →ₐ[k] K) (ρK : S →ₐ[k] S ⊗[k] K)
    (hρK : ∀ s, Algebra.TensorProduct.map (AlgHom.id k S) γ (ρ s) = ρK s) :
    ∃ (d : ℕ) (U : (Matrix (Fin (d + 1)) (Fin (d + 1)) H)ˣ)
      (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) S)ˣ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) B),
      Algebra.adjoin k (Set.range fun ij : Fin (d + 1) × Fin (d + 1) => U.val ij.1 ij.2) = ⊤ ∧
      matrixDerivative D Y.val = (algebraMap B S).mapMatrix A * Y.val ∧
      Y.val.map ρ.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
          U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom ∧
      Y.val.map ρK.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] K).toRingHom *
          (U.val.map γ.toRingHom).map
            (Algebra.TensorProduct.includeRight : K →ₐ[k] S ⊗[k] K).toRingHom := by
  obtain ⟨d, U, Y, A, hGen, hY, hA⟩ :=
    exists_absoluteCoverRelativePositiveFundamentalFrame X D hX ρ f hf hρ
  exact ⟨d, U, Y, A, hGen, hA, hY, coverFrame_restrict_coaction ρ γ ρK hρK Y.val U.val hY⟩

/-- Restriction of the group coordinates preserves the differential
coaction used by the same frame. -/
theorem coverCoaction_restrict_differential
    {L : Type*} [CommRing L] [Algebra k L] (D : Derivation k S S)
    (ρ : S →ₐ[k] S ⊗[k] H) (hρ : ∀ s, tensorDerivation D (ρ s) = ρ (D s))
    (γ : H →ₐ[k] L) (ρL : S →ₐ[k] S ⊗[k] L)
    (hρL : ∀ s, Algebra.TensorProduct.map (AlgHom.id k S) γ (ρ s) = ρL s) :
    ∀ s, tensorDerivation D (ρL s) = ρL (D s) := by
  let j := Algebra.TensorProduct.map (AlgHom.id k S) γ
  have hj (z : S ⊗[k] H) : tensorDerivation D (j z) = j (tensorDerivation D z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul s h =>
      simp only [j, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorDerivation_tmul]
  intro s
  rw [← hρL s, hj, hρ s]
  exact hρL (D s)

end EValuesFactorization
