import Mathlib.Algebra.Algebra.Hom

namespace EValuesFactorization

/-- The same injective coordinate map into a marked algebra determines one
source scalar structure. -/
theorem algebra_eq_of_injective_algHom_ringHom_eq
    {k J G : Type*} [CommSemiring k] [Semiring J] [Semiring G] [Algebra k G]
    (A B : Algebra k J) (f : letI := A; J →ₐ[k] G) (g : letI := B; J →ₐ[k] G)
    (hf : letI := A; Function.Injective f)
    (h : (letI := A; f.toRingHom) = (letI := B; g.toRingHom)) : A = B := by
  let fR := (letI := A; f.toRingHom)
  let gR := (letI := B; g.toRingHom)
  have hfR : Function.Injective fR := hf
  apply Algebra.algebra_ext
  intro a
  apply hfR
  have hFa : fR (A.algebraMap a) = algebraMap k G a := by
    letI := A
    exact f.commutes a
  have hGa : gR (B.algebraMap a) = algebraMap k G a := by
    letI := B
    exact g.commutes a
  exact hFa.trans (hGa.symm.trans (RingHom.congr_fun h _).symm)

end EValuesFactorization
