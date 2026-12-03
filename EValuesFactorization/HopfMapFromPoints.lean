import EValuesFactorization.GeometricIntegrality
import WideE.GaloisTorsor
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.FiniteStability

/-! An actual coordinate map respecting multiplication on separating
points respects the comultiplication. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k H J : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing J] [HopfAlgebra k J]

omit [IsAlgClosed k] in
/-- Every point of the tensor square evaluates at the two points obtained
from its factor restrictions. -/
theorem tensorPoint_of_squarePoint (r : H ⊗[k] H →ₐ[k] k) :
    tensorPoint
      (r.comp (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H))
      (r.comp (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)) = r := by
  apply Algebra.TensorProduct.ext'
  intro a b
  rw [tensorPoint_tmul]
  change r (a ⊗ₜ[k] (1 : H)) * r ((1 : H) ⊗ₜ[k] b) = r (a ⊗ₜ[k] b)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

omit [IsAlgClosed k] in
/-- The pointwise group map on a separating family determines a bialgebra
map on the same coordinate homomorphism. -/
def bialgHom_of_separatingPoints
    (f : J →ₐ[k] H)
    (hε : (Bialgebra.counitAlgHom k H).comp f = Bialgebra.counitAlgHom k J)
    (hSep : ∀ z : H ⊗[k] H, z ≠ 0 →
      ∃ p q : H →ₐ[k] k, tensorPoint p q z ≠ 0)
    (hMul : ∀ p q : H →ₐ[k] k,
      (hopfPointMul p q).comp f = hopfPointMul (p.comp f) (q.comp f)) : J →ₐc[k] H := by
  refine BialgHom.ofAlgHom f (LinearMap.ext fun a => AlgHom.congr_fun hε a) ?_
  apply LinearMap.ext
  intro a
  let x := Algebra.TensorProduct.map f f (Bialgebra.comulAlgHom k J a)
  let y := Bialgebra.comulAlgHom k H (f a)
  change x = y
  by_contra h
  obtain ⟨p, q, hpq⟩ := hSep (x - y) (sub_ne_zero.mpr h)
  apply hpq
  rw [map_sub]
  apply sub_eq_zero.mpr
  have hTensor : (tensorPoint p q).comp (Algebra.TensorProduct.map f f) =
      tensorPoint (p.comp f) (q.comp f) := by
    apply Algebra.TensorProduct.ext'
    intro b c
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, tensorPoint_tmul]
  have hRight : tensorPoint p q x =
      tensorPoint (p.comp f) (q.comp f) (Bialgebra.comulAlgHom k J a) :=
    AlgHom.congr_fun hTensor (Bialgebra.comulAlgHom k J a)
  exact hRight.trans (AlgHom.congr_fun (hMul p q) a).symm

/-- In the connected finite-type case the rational point evaluations
separate the comultiplication automatically. -/
def bialgHom_of_groupPoints [IsDomain H] [Algebra.FiniteType k H]
    (f : J →ₐ[k] H)
    (hε : (Bialgebra.counitAlgHom k H).comp f = Bialgebra.counitAlgHom k J)
    (hMul : ∀ p q : H →ₐ[k] k,
      (hopfPointMul p q).comp f = hopfPointMul (p.comp f) (q.comp f)) : J →ₐc[k] H := by
  letI : IsDomain (H ⊗[k] H) := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType k (H ⊗[k] H) :=
    Algebra.FiniteType.trans (S := H) inferInstance inferInstance
  refine bialgHom_of_separatingPoints f hε (fun z hz => ?_) hMul
  obtain ⟨r, hr⟩ := exists_algHom_ne_zero_of_finiteType (k := k) hz
  refine ⟨r.comp Algebra.TensorProduct.includeLeft, r.comp Algebra.TensorProduct.includeRight, ?_⟩
  rw [tensorPoint_of_squarePoint]
  exact hr

omit [IsAlgClosed k] in
/-- Separating scalar points of the two factors separate their tensor product. -/
theorem tensorPoint_separates_of_separates_left_right {A C : Type*}
    [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]
    (hA : ∀ a : A, a ≠ 0 → ∃ p : A →ₐ[k] k, p a ≠ 0)
    (hC : ∀ c : C, c ≠ 0 → ∃ q : C →ₐ[k] k, q c ≠ 0)
    (z : A ⊗[k] C) (hz : z ≠ 0) :
    ∃ (p : A →ₐ[k] k) (q : C →ₐ[k] k), tensorPoint p q z ≠ 0 := by
  let b := Basis.ofVectorSpace k C
  have hCoeff : ∃ i, (b.baseChange A).repr z i ≠ 0 := by
    by_contra! h
    apply hz
    apply (b.baseChange A).repr.injective
    rw [LinearEquiv.map_zero]
    exact Finsupp.ext h
  obtain ⟨i, hi⟩ := hCoeff
  obtain ⟨p, hp⟩ := hA _ hi
  let f := Algebra.TensorProduct.map p (AlgHom.id k C)
  have hf : f z ≠ 0 := by
    intro h
    apply hp
    rw [← tensorProduct_baseChange_repr_map b p z i]
    change (b.baseChange k).repr (f z) i = 0
    rw [h, LinearEquiv.map_zero, Finsupp.zero_apply]
  let l := Algebra.TensorProduct.lid k C
  obtain ⟨q, hq⟩ := hC (l (f z)) (fun h => hf (l.injective (h.trans (map_zero l).symm)))
  have he : tensorPoint p q = q.comp (l.toAlgHom.comp f) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [tensorPoint_tmul]
    change p a * q b = q (l (p a ⊗ₜ[k] b))
    rw [Algebra.TensorProduct.lid_tmul, Algebra.smul_def, map_mul, q.commutes]
    rfl
  exact ⟨p, q, fun h => hq ((AlgHom.congr_fun he z).symm.trans h)⟩

omit [IsAlgClosed k] in
/-- Point separation passes to the tensor square, including when the
coordinate algebra has several connected components. -/
theorem tensorPoint_separates_of_separates
    (hPoint : ∀ a : H, a ≠ 0 → ∃ p : H →ₐ[k] k, p a ≠ 0)
    (z : H ⊗[k] H) (hz : z ≠ 0) :
    ∃ p q : H →ₐ[k] k, tensorPoint p q z ≠ 0 :=
  tensorPoint_separates_of_separates_left_right hPoint hPoint z hz

/-- A finite collection of integral charts supplies the point separation
needed to certify a regular coordinate map of a disconnected group. -/
def bialgHom_of_productGroupPoints {ι A : Type*} [CommRing A] [Algebra k A]
    [IsDomain A] [Algebra.FiniteType k A]
    (e : H ≃ₐ[k] (ι → A)) (f : J →ₐ[k] H)
    (hε : (Bialgebra.counitAlgHom k H).comp f = Bialgebra.counitAlgHom k J)
    (hMul : ∀ p q : H →ₐ[k] k,
      (hopfPointMul p q).comp f = hopfPointMul (p.comp f) (q.comp f)) : J →ₐc[k] H := by
  apply bialgHom_of_separatingPoints f hε (tensorPoint_separates_of_separates ?_) hMul
  intro a ha
  have h : ∃ i, e a i ≠ 0 := by
    by_contra! h
    apply ha
    apply e.injective
    rw [map_zero]
    exact funext h
  obtain ⟨i, hi⟩ := h
  obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) hi
  exact ⟨p.comp ((Pi.evalAlgHom k (fun _ : ι => A) i).comp e.toAlgHom), hp⟩

end EValuesFactorization
