import EValuesFactorization.NormalizationMultiplicationDescent
import EValuesFactorization.NormalizationGenericInverse
import EValuesFactorization.UnramifiedHopfCoordinates

/-! A normalized lift of the geometric generic translation gives the Hopf cover. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k K L A S A' S' : Type*} [Field k] [IsAlgClosed k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [IsGalois K L]
  [CommRing A] [HopfAlgebra k A] [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S]
  [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K] [Algebra A S] [IsScalarTower k A S]
  [Algebra.IsIntegral A S] [IsIntegrallyClosed S] [IsIntegrallyClosed (S ⊗[k] S)]
  [CommRing A'] [CommRing S'] [Algebra A A'] [Algebra S S'] [Algebra A S'] [Algebra A' S']
  [IsScalarTower A A' S'] [IsScalarTower A S S'] [Algebra.FormallyUnramified A' S']

set_option maxHeartbeats 1500000 in
/-- A geometric lift of the generic left translation, with the prescribed
value at the identity, gives a Hopf structure on the normalization and an
actual bialgebra map from the lower coordinate ring. -/
theorem exists_normalizationHopfStructure_withCounit_of_geometricGenericTranslation (d : A) [IsLocalization.Away d A']
    [IsLocalization.Away (algebraMap A S d) S'] (e : S →ₐ[k] k)
    (hd : Bialgebra.counitAlgHom k A d ≠ 0) (F : (L ⊗[k] S) ≃ₐ[L] (L ⊗[k] S)) :
    let i := IsScalarTower.toAlgHom k A S
    let j := IsScalarTower.toAlgHom k S K
    let q := IsScalarTower.toAlgHom k K L
    let t := Algebra.TensorProduct.map j (AlgHom.id k S)
    let w := Algebra.TensorProduct.map q (AlgHom.id k S)
    let b := (Algebra.TensorProduct.map i i).comp (Bialgebra.comulAlgHom k A)
    let p := tensorPoint (AlgHom.id k L) ((Algebra.ofId k L).comp e)
    let u : S →ₐ[k] L ⊗[k] S := Algebra.TensorProduct.includeRight
    let f := (F.toAlgHom.restrictScalars k).comp u
    let ιRing := i.toRingHom
    let eRing := e.toRingHom
    e.comp i = Bialgebra.counitAlgHom k A →
    f.comp i = w.comp (t.comp b) → p.comp f = q.comp j →
      ∃ I : HopfAlgebra k S,
        letI : Algebra k S := I.toBialgebra.toAlgebra
        letI : HopfAlgebra k S := I
        ∃ h : A →ₐc[k] S, (h : A →ₐ[k] S).toRingHom = ιRing ∧
          (Bialgebra.counitAlgHom k S).toRingHom = eRing := by
  intro i j q t w b p u f ιRing eRing he hf hp
  have hd' : e (algebraMap A S d) ≠ 0 := by
    change (e.comp i) d ≠ 0
    rw [he]
    exact hd
  obtain ⟨D, hD, hRight, hLift⟩ :=
    exists_normalizationMultiplication_of_geometricGenericTranslation (A' := A') (S' := S') d e hd' f hf hp
  obtain ⟨hLeft, heD⟩ := leftIdentity_of_unramifiedMultiplication (A' := A') (S' := S') d e hd D hD he hRight
  have hMap : w.comp t = Algebra.TensorProduct.map (q.comp j) (AlgHom.id k S) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [w, t, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hF : (F.toAlgHom.restrictScalars k).comp u =
      (Algebra.TensorProduct.map (q.comp j) (AlgHom.id k S)).comp D := by
    change f = _
    rw [← hLift, ← AlgHom.comp_assoc, hMap]
  obtain ⟨v, hv⟩ := exists_genericInversePoint_of_translationEquiv D e j F hF
  obtain ⟨s, _, hs, hes⟩ := exists_normalizationInverse_of_genericInversePoint D e v hD he hLeft hv
  let I := hopfAlgebraOfUnramifiedOperations (A' := A') (S' := S') d hd e D s he hD hs heD hes
  letI : Algebra k S := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k S := I
  let j₀ : A →ₐc[k] S := BialgHom.ofAlgHom i
    (LinearMap.ext fun x => AlgHom.congr_fun he x)
    (LinearMap.ext fun x => (AlgHom.congr_fun hD x).symm)
  exact ⟨I, j₀, rfl, rfl⟩

set_option maxHeartbeats 900000 in
/-- The literal lower coordinate inclusion is a Hopf map in the normalized
group law supplied by the geometric generic translation. -/
theorem exists_normalizationHopfStructure_of_geometricGenericTranslation (d : A) [IsLocalization.Away d A']
    [IsLocalization.Away (algebraMap A S d) S'] (e : S →ₐ[k] k)
    (hd : Bialgebra.counitAlgHom k A d ≠ 0) (F : (L ⊗[k] S) ≃ₐ[L] (L ⊗[k] S)) :
    let i := IsScalarTower.toAlgHom k A S
    let j := IsScalarTower.toAlgHom k S K
    let q := IsScalarTower.toAlgHom k K L
    let t := Algebra.TensorProduct.map j (AlgHom.id k S)
    let w := Algebra.TensorProduct.map q (AlgHom.id k S)
    let b := (Algebra.TensorProduct.map i i).comp (Bialgebra.comulAlgHom k A)
    let p := tensorPoint (AlgHom.id k L) ((Algebra.ofId k L).comp e)
    let u : S →ₐ[k] L ⊗[k] S := Algebra.TensorProduct.includeRight
    let f := (F.toAlgHom.restrictScalars k).comp u
    let ιRing := i.toRingHom
    e.comp i = Bialgebra.counitAlgHom k A →
    f.comp i = w.comp (t.comp b) → p.comp f = q.comp j →
      ∃ I : HopfAlgebra k S,
        letI : Algebra k S := I.toBialgebra.toAlgebra
        letI : HopfAlgebra k S := I
        ∃ h : A →ₐc[k] S, (h : A →ₐ[k] S).toRingHom = ιRing := by
  intro i j q t w b p u f ιRing he hf hp
  obtain ⟨I, h, hh, _⟩ := exists_normalizationHopfStructure_withCounit_of_geometricGenericTranslation
    (K := K) (A' := A') (S' := S') d e hd F he hf hp
  exact ⟨I, h, hh⟩

end EValuesFactorization
