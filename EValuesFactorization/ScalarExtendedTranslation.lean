import EValuesFactorization.GeometricOpenGeneration
import EValuesFactorization.PrincipalChartTranslations

/-! A scalar-extended lower translation is the original coproduct evaluated at its larger-field point. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k H S J : Type*} [Field k] [Field J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [CommRing S] [Algebra k S]

set_option maxHeartbeats 1300000 in
/-- The translated map after scalar extension restricts to the original
group law, evaluated at the indicated coefficient-field point in its first factor. -/
theorem scalarExtendedTranslation_restrict (p : H →ₐ[k] J) (i : H →ₐ[k] S) :
    letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
    let q : J ⊗[k] H →ₐ[J] J ⊗[k] S := Algebra.TensorProduct.map (AlgHom.id J J) i
    let p' := scalarExtendPoint (A := J) p
    ((q.comp (hopfTranslation p').toAlgHom).restrictScalars k).comp Algebra.TensorProduct.includeRight =
      (Algebra.TensorProduct.map p i).comp (Bialgebra.comulAlgHom k H) := by
  letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
  let T := J ⊗[k] S
  intro q p'
  rw [eval_hopfTranslation, scalarExtendedPoint_restrict_mul]
  let l : J →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let r : S →ₐ[k] T := Algebra.TensorProduct.includeRight
  have hl : ((((Algebra.ofId J T).comp p').restrictScalars k).comp
      Algebra.TensorProduct.includeRight) = l.comp p := by
    apply AlgHom.ext
    intro a
    change (Algebra.ofId J T) (scalarExtendPoint p ((1 : J) ⊗ₜ[k] a)) = l (p a)
    rw [scalarExtendPoint_one_tmul]
    rfl
  have hr : (q.restrictScalars k).comp Algebra.TensorProduct.includeRight = r.comp i := by
    apply AlgHom.ext
    intro a
    change Algebra.TensorProduct.map (AlgHom.id J J) i ((1 : J) ⊗ₜ[k] a) = (1 : J) ⊗ₜ[k] i a
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hTensor : tensorPoint (l.comp p) (r.comp i) = Algebra.TensorProduct.map p i := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [tensorPoint_tmul, Algebra.TensorProduct.map_tmul]
    change (p a ⊗ₜ[k] (1 : S)) * ((1 : J) ⊗ₜ[k] i b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hl, hr]
  exact congrArg (fun h => h.comp (Bialgebra.comulAlgHom k H)) hTensor

end EValuesFactorization
