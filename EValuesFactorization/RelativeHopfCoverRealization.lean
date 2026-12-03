import EValuesFactorization.FiniteKernelLiftUniqueness
import EValuesFactorization.IntegralDominantMap
import EValuesFactorization.RelativeHopfTensor
import Mathlib.RingTheory.RingHom.Finite

/-! A realized adjoint cover induces the finite cover of the whole original
group by the relative tensor product over its reductive quotient. -/

noncomputable section

open WideE Function
open scoped TensorProduct

namespace EValuesFactorization

universe u

variable {k D Q B H L : Type u} [Field k] [IsAlgClosed k]
  [CommRing D] [HopfAlgebra k D] [CommRing Q] [HopfAlgebra k Q]
  [CommRing B] [HopfAlgebra k B] [CommRing H] [HopfAlgebra k H]
  [CommRing L] [IsDomain L] [HopfAlgebra k L]
  [Algebra Q B] [Algebra Q H] [IsScalarTower k Q B] [IsScalarTower k Q H]

local notation "P" => B ⊗[Q] H

private theorem relativeTensorAlgHom_ext_of_literalInclusions
    {E : Type u} [CommRing E] [Algebra k E]
    (I : HopfAlgebra k P) :
    letI : Algebra k P := I.toBialgebra.toAlgebra
    ∀ (l : B →ₐ[k] P) (r : H →ₐ[k] P),
      l.toRingHom = Algebra.TensorProduct.includeLeftRingHom →
      r.toRingHom = (Algebra.TensorProduct.includeRight : H →ₐ[Q] P).toRingHom →
      ∀ {f g : P →ₐ[k] E}, f.comp l = g.comp l → f.comp r = g.comp r → f = g := by
  intro l r hl hr f g hL hR
  letI : Algebra k P := I.toBialgebra.toAlgebra
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add z w hz hw => rw [map_add, map_add, hz, hw]
  | tmul a b =>
    have h : (a ⊗ₜ[Q] b) = l a * r b := by
      rw [show l a = a ⊗ₜ[Q] (1 : H) from RingHom.congr_fun hl a,
        show r b = (1 : B) ⊗ₜ[Q] b from RingHom.congr_fun hr b,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, map_mul, map_mul]
    exact congrArg₂ (· * ·) (AlgHom.congr_fun hL a) (AlgHom.congr_fun hR b)

set_option maxHeartbeats 1300000 in
/-- Agreement on the adjoint group gives agreement on the reductive group
through its finite kernel. The induced map of whole-group covers is injective
when its original-stage restriction is injective. -/
theorem exists_relativeHopfCoverRealization
    (i : D →ₐc[k] Q) [Module.Finite k (Q ⧸ hopfKernelIdeal i)]
    (j : Q →ₐc[k] B) (q : Q →ₐc[k] H)
    (hj : (j : Q →ₐ[k] B) = IsScalarTower.toAlgHom k Q B)
    (hq : (q : Q →ₐ[k] H) = IsScalarTower.toAlgHom k Q H)
    (t : H →ₐc[k] L) (v : B →ₐc[k] L) (ht : Injective t)
    (hSquare : (v.comp j).comp i = (t.comp q).comp i)
    (I : HopfAlgebra k P) (hAlg : I.toBialgebra.toAlgebra = (inferInstance : Algebra k P))
    [IsDomain P] :
    letI : Algebra k P := I.toBialgebra.toAlgebra
    letI : HopfAlgebra k P := I
    ∀ (l : B →ₐc[k] P) (r : H →ₐc[k] P),
      (l : B →ₐ[k] P).toRingHom = Algebra.TensorProduct.includeLeftRingHom →
      (r : H →ₐ[k] P).toRingHom = (Algebra.TensorProduct.includeRight : H →ₐ[Q] P).toRingHom →
      (r : H →ₐ[k] P).toRingHom.Finite →
      ∃ w : P →ₐc[k] L, Injective w ∧ w.comp l = v ∧ w.comp r = t := by
  intro l r hl hr hFin
  letI : Algebra k P := I.toBialgebra.toAlgebra
  letI : Module k P := Algebra.toModule
  letI : SMul k P := Algebra.toSMul
  letI : HopfAlgebra k P := I
  letI : IsScalarTower k k P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hBase : (v : B →ₐ[k] L).comp (IsScalarTower.toAlgHom k Q B) =
      (t : H →ₐ[k] L).comp (IsScalarTower.toAlgHom k Q H) := by
    rw [← hj, ← hq]
    exact congrArg (fun z : Q →ₐc[k] L => (z : Q →ₐ[k] L))
      (bialgHom_eq_of_comp_eq_of_finiteHopfKernel i (v.comp j) (t.comp q) hSquare)
  let a := (v : B →ₐ[k] L).comp (IsScalarTower.toAlgHom k Q B)
  letI : Algebra Q L := a.toRingHom.toAlgebra
  let v' : B →ₐ[Q] L := ⟨(v : B →ₐ[k] L).toRingHom, fun _ => rfl⟩
  let t' : H →ₐ[Q] L := ⟨(t : H →ₐ[k] L).toRingHom, fun x => (AlgHom.congr_fun hBase x).symm⟩
  let w₀ : P →+* L := (Algebra.TensorProduct.lift v' t' fun _ _ => Commute.all _ _).toRingHom
  have hw₀ (a : B) (b : H) : w₀ (a ⊗ₜ[Q] b) = v a * t b := rfl
  let w : P →ₐ[k] L :=
    ⟨w₀, fun c => by
      change w₀ (@algebraMap k P _ _ I.toBialgebra.toAlgebra c) = _
      rw [hAlg]
      change w₀ ((algebraMap k B c) ⊗ₜ[Q] (1 : H)) = _
      rw [hw₀, map_one, mul_one]
      exact (v : B →ₐ[k] L).commutes c⟩
  have hL : w.comp (l : B →ₐ[k] P) = (v : B →ₐ[k] L) := by
    apply AlgHom.ext
    intro a
    change w₀ (l a) = v a
    rw [show l a = a ⊗ₜ[Q] (1 : H) from RingHom.congr_fun hl a,
      hw₀, map_one, mul_one]
  have hR : w.comp (r : H →ₐ[k] P) = (t : H →ₐ[k] L) := by
    apply AlgHom.ext
    intro a
    change w₀ (r a) = t a
    rw [show r a = (1 : B) ⊗ₜ[Q] a from RingHom.congr_fun hr a,
      hw₀, map_one, one_mul]
  have hε : (Bialgebra.counitAlgHom k L).comp w = Bialgebra.counitAlgHom k P := by
    apply relativeTensorAlgHom_ext_of_literalInclusions I (l : B →ₐ[k] P) (r : H →ₐ[k] P) hl hr
    · rw [AlgHom.comp_assoc, hL, BialgHomClass.counitAlgHom_comp v, BialgHomClass.counitAlgHom_comp l]
    · rw [AlgHom.comp_assoc, hR, BialgHomClass.counitAlgHom_comp t, BialgHomClass.counitAlgHom_comp r]
  have hΔ : (Algebra.TensorProduct.map w w).comp (Bialgebra.comulAlgHom k P) =
      (Bialgebra.comulAlgHom k L).comp w := by
    have hFactor {A : Type u} [CommRing A] [HopfAlgebra k A] (p : A →ₐc[k] P) (g : A →ₐc[k] L)
        (h : w.comp (p : A →ₐ[k] P) = (g : A →ₐ[k] L)) :
        ((Algebra.TensorProduct.map w w).comp (Bialgebra.comulAlgHom k P)).comp (p : A →ₐ[k] P) =
          ((Bialgebra.comulAlgHom k L).comp w).comp (p : A →ₐ[k] P) := by
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, ← BialgHomClass.map_comp_comulAlgHom p,
        ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, h,
        BialgHomClass.map_comp_comulAlgHom g]
    exact relativeTensorAlgHom_ext_of_literalInclusions I (l : B →ₐ[k] P) (r : H →ₐ[k] P) hl hr
      (hFactor l v hL) (hFactor r t hR)
  let f : P →ₐc[k] L := BialgHom.ofAlgHom w (LinearMap.ext fun a => AlgHom.congr_fun hε a)
    (LinearMap.ext fun a => AlgHom.congr_fun hΔ a)
  have hfc : f.comp l = v := BialgHom.coe_algHom_injective hL
  have htc : f.comp r = t := BialgHom.coe_algHom_injective hR
  have hInj : Injective f := by
    letI : Algebra H P := (r : H →ₐ[k] P).toRingHom.toAlgebra
    letI : Module H P := Algebra.toModule
    letI : Module.Finite H P := hFin
    apply ringHom_injective_of_integral_of_base_injective (A := H) (f : P →ₐ[k] L).toRingHom
    change Injective ((f.comp r : H →ₐc[k] L) : H → L)
    exact htc.symm ▸ ht
  exact ⟨f, hInj, hfc, htc⟩

end EValuesFactorization
