import EValuesFactorization.HopfKernelMap
import WideE.TorsorWeightDescent
import PointedTorsor

/-! A section trivializes an actual group quotient as a product of varieties.
The product coordinates are natural for compatible sections. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit
open scoped TensorProduct

universe u

section AffineTorsor

variable {k Q A H : Type*} [Field k] [CommRing Q] [CommRing A] [CommRing H]
  [Algebra k Q] [Algebra k A] [Algebra Q A] [IsScalarTower k Q A] [HopfAlgebra k H]

/-- The product chart of a torsor with a section. -/
def affineTorsorSectionProduct (T : AffineHopfTorsor k Q A H) (σ : A →ₐ[Q] Q) :
    A ≃ₐ[Q] Q ⊗[k] H :=
  pointedTorsorEquiv (scalarTargetCoaction T.coaction) σ
    (scalarTargetCoaction_canonical_bijective T.coaction T.canonical_bijective)

theorem affineTorsorSectionProduct_apply (T : AffineHopfTorsor k Q A H) (σ : A →ₐ[Q] Q) (x : A) :
    affineTorsorSectionProduct T σ x =
      Algebra.TensorProduct.map (σ.restrictScalars k) (AlgHom.id k H) (T.coaction x) := by
  let e := Algebra.TensorProduct.cancelBaseChange k Q Q A H
  have h (z : A ⊗[k] H) :
      pointTensorEval σ (Q ⊗[k] H) (e.symm z) =
        Algebra.TensorProduct.map (σ.restrictScalars k) (AlgHom.id k H) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      have he : e.symm (a ⊗ₜ[k] b) = a ⊗ₜ[Q] ((1 : Q) ⊗ₜ[k] b) := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        change a ⊗ₜ[k] b = Algebra.TensorProduct.cancelBaseChange k Q Q A H
          (a ⊗ₜ[Q] ((1 : Q) ⊗ₜ[k] b))
        rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
      rw [he, pointTensorEval_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
  exact h (T.coaction x)

end AffineTorsor

section GroupQuotient

variable {k Q A : Type u} [Field k] [CommRing Q] [HopfAlgebra k Q]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  (j : Q →ₐc[k] A)
  (hFlat : letI : Algebra Q A := (j : Q →ₐ[k] A).toRingHom.toAlgebra; Module.FaithfullyFlat Q A)
  (σ : A →ₐ[k] Q) (hσ : σ.comp (j : Q →ₐ[k] A) = AlgHom.id k Q)

local notation "K" => A ⧸ hopfKernelIdeal j

/-- The product coordinate algebra of the quotient and its actual kernel. -/
def hopfKernelProductOfSection : A ≃ₐ[k] Q ⊗[k] K := by
  let j₀ : Q →ₐ[k] A := j
  letI : Algebra Q A := j₀.toRingHom.toAlgebra
  letI : IsScalarTower k Q A := IsScalarTower.of_algHom j₀
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  let τ : A →ₐ[Q] Q := { toRingHom := σ.toRingHom, commutes' := DFunLike.congr_fun hσ }
  exact (affineTorsorSectionProduct (regularKernelTorsor j hFlat) τ).restrictScalars k

/-- The product chart evaluates the first factor of comultiplication by the
section and the second by the identity-fiber quotient. -/
theorem hopfKernelProductOfSection_apply (x : A) :
    hopfKernelProductOfSection j hFlat σ hσ x =
      Algebra.TensorProduct.map σ (Ideal.Quotient.mkₐ k (hopfKernelIdeal j))
        (Coalgebra.comul (R := k) x) := by
  let j₀ : Q →ₐ[k] A := j
  letI : Algebra Q A := j₀.toRingHom.toAlgebra
  letI : IsScalarTower k Q A := IsScalarTower.of_algHom j₀
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  let τ : A →ₐ[Q] Q := { toRingHom := σ.toRingHom, commutes' := DFunLike.congr_fun hσ }
  change affineTorsorSectionProduct (regularKernelTorsor j hFlat) τ x = _
  rw [affineTorsorSectionProduct_apply]
  let π := Ideal.Quotient.mkₐ k (hopfKernelIdeal j)
  change ((Algebra.TensorProduct.map σ (AlgHom.id k K)).comp
    (Algebra.TensorProduct.map (AlgHom.id k A) π)) (Coalgebra.comul (R := k) x) = _
  simp only [← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp]
  rfl

/-- The quotient map is the inclusion of the first factor of the product. -/
theorem hopfKernelProductOfSection_quotient (x : Q) :
    hopfKernelProductOfSection j hFlat σ hσ (j x) = x ⊗ₜ[k] (1 : K) := by
  let j₀ : Q →ₐ[k] A := j
  letI : Algebra Q A := j₀.toRingHom.toAlgebra
  letI : IsScalarTower k Q A := IsScalarTower.of_algHom j₀
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  let τ : A →ₐ[Q] Q := { toRingHom := σ.toRingHom, commutes' := DFunLike.congr_fun hσ }
  exact (affineTorsorSectionProduct (regularKernelTorsor j hFlat) τ).commutes x

end GroupQuotient

section Naturality

variable {k Q A S B : Type u} [Field k]
  [CommRing Q] [HopfAlgebra k Q] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing S] [HopfAlgebra k S] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

/-- Compatible sections give the literal tensor product of the quotient
and kernel transitions in the product charts. -/
theorem hopfKernelProductOfSection_natural
    (j : Q →ₐc[k] A) (j' : S →ₐc[k] B) (i : A →ₐc[k] B) (r : Q →ₐc[k] S)
    (hSquare : i.comp j = j'.comp r)
    (hFlat : letI : Algebra Q A := (j : Q →ₐ[k] A).toRingHom.toAlgebra; Module.FaithfullyFlat Q A)
    (hFlat' : letI : Algebra S B := (j' : S →ₐ[k] B).toRingHom.toAlgebra; Module.FaithfullyFlat S B)
    (σ : A →ₐ[k] Q) (hσ : σ.comp (j : Q →ₐ[k] A) = AlgHom.id k Q)
    (τ : B →ₐ[k] S) (hτ : τ.comp (j' : S →ₐ[k] B) = AlgHom.id k S)
    (hSections : τ.comp (i : A →ₐ[k] B) = (r : Q →ₐ[k] S).comp σ) :
    let K := A ⧸ hopfKernelIdeal j
    let L := B ⧸ hopfKernelIdeal j'
    letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
    letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf j').quotientHopf
    let F := hopfKernelMap j j' i r hSquare
    (Algebra.TensorProduct.map (r : Q →ₐ[k] S) (F : K →ₐ[k] L)).comp
        (hopfKernelProductOfSection j hFlat σ hσ).toAlgHom =
      (hopfKernelProductOfSection j' hFlat' τ hτ).toAlgHom.comp (i : A →ₐ[k] B) := by
  let K := A ⧸ hopfKernelIdeal j
  let L := B ⧸ hopfKernelIdeal j'
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf j').quotientHopf
  let F : K →ₐ[k] L := hopfKernelMap j j' i r hSquare
  let a : A →ₐ[k] B := i
  let b : Q →ₐ[k] S := r
  let π := Ideal.Quotient.mkₐ k (hopfKernelIdeal j)
  let π' := Ideal.Quotient.mkₐ k (hopfKernelIdeal j')
  have hπ : F.comp π = π'.comp a := AlgHom.ext (hopfKernelMap_apply j j' i r hSquare)
  apply AlgHom.ext
  intro x
  change Algebra.TensorProduct.map b F (hopfKernelProductOfSection j hFlat σ hσ x) =
    hopfKernelProductOfSection j' hFlat' τ hτ (i x)
  rw [hopfKernelProductOfSection_apply, hopfKernelProductOfSection_apply]
  change ((Algebra.TensorProduct.map b F).comp (Algebra.TensorProduct.map σ π))
      (Coalgebra.comul (R := k) x) =
    Algebra.TensorProduct.map τ π' (Coalgebra.comul (R := k) (i x))
  rw [← Algebra.TensorProduct.map_comp, hπ, ← hSections, Algebra.TensorProduct.map_comp]
  exact congrArg (Algebra.TensorProduct.map τ π')
    (CoalgHomClass.map_comp_comul_apply (R := k) i x)

end Naturality

end

end EValuesFactorization
