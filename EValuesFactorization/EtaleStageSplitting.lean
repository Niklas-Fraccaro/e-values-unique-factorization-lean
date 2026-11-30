import EValuesFactorization.EtaleStageDescent
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.TensorProduct.Pi

/-! Extending stagewise classifications of finite étale algebras to a union. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

universe u

/-- If each finite étale algebra becomes split on a later stage, then all
finite étale algebras on the union split. -/
theorem exists_split_finiteEtale_of_stages
    {R : Type u} [CommRing R] (B : ℕ → Subring R) (hB : Monotone B)
    (hUnion : (⨆ n, B n) = ⊤)
    (hFlat : ∀ n, Module.FaithfullyFlat (B n) R)
    (hSplit : ∀ (n : ℕ) (A : Type u) [CommRing A] [Algebra (B n) A]
      [Module.Finite (B n) A] [Algebra.Etale (B n) A],
      ∃ (m : ℕ) (hnm : n ≤ m) (q : ℕ),
        letI := (Subring.inclusion (hB hnm)).toAlgebra
        Nonempty ((B m ⊗[B n] A) ≃ₐ[B m] (Fin q → B m)))
    (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A] :
    ∃ q : ℕ, Nonempty (A ≃ₐ[R] (Fin q → R)) := by
  obtain ⟨n, d, j, r, hFinite, hEtale, ⟨e⟩⟩ :=
    exists_finiteEtale_algebra_stage B hB hUnion hFlat A
  let C := algebraOfPolynomialRelations r
  letI : Module.Finite (B n) C := hFinite
  letI : Algebra.Etale (B n) C := hEtale
  obtain ⟨m, hnm, q, ⟨s⟩⟩ := hSplit n C
  letI := (Subring.inclusion (hB hnm)).toAlgebra
  letI : IsScalarTower (B n) (B m) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eBase := Algebra.TensorProduct.cancelBaseChange (B n) (B m) R R C
  let eSplit := Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) s
  let ePi := (Algebra.TensorProduct.piRight (B m) R R (fun _ : Fin q => B m)).trans
    (AlgEquiv.piCongrRight (fun _ : Fin q => Algebra.TensorProduct.rid (B m) R R))
  exact ⟨q, ⟨e.symm.trans (eBase.symm.trans (eSplit.trans ePi))⟩⟩

/-- If finite étale algebras at the stages come from the scalar base, then
finite étale algebras over the union also come from the scalar base. -/
theorem exists_scalar_model_finiteEtale_of_stages
    {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (B : ℕ → Subalgebra K R) (hB : Monotone B)
    (hUnion : (⨆ n, (B n).toSubring) = ⊤)
    (hFlat : ∀ n, Module.FaithfullyFlat (B n).toSubring R)
    (hModel : ∀ (n : ℕ) (A : Type u) [CommRing A] [Algebra (B n) A]
      [Module.Finite (B n) A] [Algebra.Etale (B n) A],
      ∃ (D : Type u) (hD : CommRing D),
        letI : CommRing D := hD
        ∃ hAlg : Algebra K D,
          letI : Algebra K D := hAlg
          Module.Finite K D ∧ Algebra.Etale K D ∧ Nonempty ((B n ⊗[K] D) ≃ₐ[B n] A))
    (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A] :
    ∃ (D : Type u) (hD : CommRing D),
      letI : CommRing D := hD
      ∃ hAlg : Algebra K D,
        letI : Algebra K D := hAlg
        Module.Finite K D ∧ Algebra.Etale K D ∧ Nonempty ((R ⊗[K] D) ≃ₐ[R] A) := by
  let B' (n : ℕ) := (B n).toSubring
  have hB' : Monotone B' := fun _ _ h => hB h
  obtain ⟨n, d, j, r, hFinite, hEtale, ⟨e⟩⟩ :=
    exists_finiteEtale_algebra_stage B' hB' hUnion hFlat A
  let C := algebraOfPolynomialRelations r
  letI : Algebra (B n) C := (inferInstance : Algebra (B' n) C)
  letI : Module.Finite (B n) C := hFinite
  letI : Algebra.Etale (B n) C := hEtale
  obtain ⟨D, hD, hAlg, hFiniteD, hEtaleD, ⟨eD⟩⟩ := hModel n C
  letI : CommRing D := hD
  letI : Algebra K D := hAlg
  letI : Algebra (B n) R := (inferInstance : Algebra (B' n) R)
  letI : IsScalarTower K (B n) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eBase := Algebra.TensorProduct.cancelBaseChange K (B n) R R D
  let eModel := Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) eD
  exact ⟨D, hD, hAlg, hFiniteD, hEtaleD, ⟨eBase.symm.trans (eModel.trans e)⟩⟩

/-- A finite algebra over a field is itself a field if a nonzero scalar
extension of that algebra is a domain. -/
theorem isField_of_finite_scalar_model_of_domain
    {K R D A : Type*} [Field K] [CommRing R] [Nontrivial R] [Algebra K R]
    [CommRing D] [Algebra K D] [Module.Finite K D]
    [CommRing A] [IsDomain A] [Algebra R A]
    (e : (R ⊗[K] D) ≃ₐ[R] A) : IsField D := by
  let f : D →+* A := e.toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := D)).toRingHom
  have hf : Function.Injective f := e.injective.comp
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := R) D)
  letI : IsDomain D := hf.isDomain f
  exact isField_of_isIntegral_of_isField' (Field.toIsField K)

end EValuesFactorization
