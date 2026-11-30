import EValuesFactorization.SplitHopfTorsor
import WideE.HopfAntipode

/-! The canonical map of the affine factor of a split constant Hopf torsor. -/

noncomputable section

open scoped TensorProduct
open TensorProduct WideE StrictEUnit

namespace EValuesFactorization

attribute [local instance 2000] Algebra.toModule
set_option synthInstance.maxHeartbeats 90000

variable {k B S H J : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H] [CommRing J]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S]
  [HopfAlgebra k H] [HopfAlgebra k J]

variable (T : AffineHopfTorsor k B S H) (j : J →ₐc[k] H) (r : H →ₐc[k] J)

local notation "Q" => splitHopfFactorAlgebra T j r
local notation "M" => Algebra.TensorProduct.map

private theorem twoFactorBaseChange_ext {R A C D : Type*} [CommRing R] [CommRing A]
    [CommRing C] [CommRing D] [Algebra R A] [Algebra R C] [Algebra R D] [Algebra A D]
    [IsScalarTower R A D] {f g : A ⊗[R] (C ⊗[R] C) →ₐ[A] D}
    (hL : ∀ c : C, f ((1 : A) ⊗ₜ[R] (c ⊗ₜ[R] (1 : C))) =
      g ((1 : A) ⊗ₜ[R] (c ⊗ₜ[R] (1 : C))))
    (hR : ∀ c : C, f ((1 : A) ⊗ₜ[R] ((1 : C) ⊗ₜ[R] c)) =
      g ((1 : A) ⊗ₜ[R] ((1 : C) ⊗ₜ[R] c))) :
    f = g := by
  apply Algebra.TensorProduct.ext
  · exact AlgHom.ext fun a => (f.commutes a).trans (g.commutes a).symm
  · apply Algebra.TensorProduct.ext
    · exact AlgHom.ext hL
    · exact AlgHom.ext hR

set_option maxHeartbeats 1400000 in
/-- The canonical map of the factor coaction is an isomorphism. After base
change to the original torsor, it is multiplication on the regular group chart. -/
theorem splitHopfFactorCanonical_bijective (hr : Function.LeftInverse r j) :
    Function.Bijective (relativeCandidateCanonical (splitHopfFactorCoaction T j r hr)) := by
  let co := splitHopfFactorCoaction T j r hr
  let f := relativeCandidateCanonical co
  let fS : S ⊗[B] (Q ⊗[B] Q) →ₐ[S] S ⊗[B] (Q ⊗[k] J) :=
    M (AlgHom.id S S) f
  let e := splitHopfFactorChart T j r hr
  let eSource := (algebraTensorBaseChangeEquiv (k := B) S Q Q).symm.trans
    ((Algebra.TensorProduct.congr e e).trans (algebraTensorBaseChangeEquiv (k := k) S J J))
  let mix₁ := fiberMixedAssoc (k := k) (B := B) (A := S) (R := Q) (H := J)
  let mix₂ := fiberMixedAssoc (k := k) (B := k) (A := S) (R := J) (H := J)
  let eTarget := mix₁.symm.trans
    ((Algebra.TensorProduct.congr e (AlgEquiv.refl (R := k) (A₁ := J))).trans mix₂)
  let eRegular := eSource.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := S)) (hopfTranslationChart k J))
  let inL : J →ₐ[k] J ⊗[k] J := Algebra.TensorProduct.includeLeft
  let inR : J →ₐ[k] J ⊗[k] J := Algebra.TensorProduct.includeRight
  let Δ := Bialgebra.comulAlgHom k J
  let i := (Q).val.restrictScalars k
  have hSourceLeft (x : Q) :
      eSource ((1 : S) ⊗ₜ[B] (x ⊗ₜ[B] (1 : Q))) =
        M (AlgHom.id S S) inL (e ((1 : S) ⊗ₜ[B] x)) := by
    simp only [eSource, AlgEquiv.trans_apply, algebraTensorBaseChangeEquiv_symm_tmul]
    change algebraTensorBaseChangeEquiv (k := k) S J J
      (e ((1 : S) ⊗ₜ[B] x) ⊗ₜ[S] e ((1 : S) ⊗ₜ[B] (1 : Q))) = _
    rw [← Algebra.TensorProduct.one_def, map_one]
    generalize e ((1 : S) ⊗ₜ[B] x) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul s a =>
      rw [Algebra.TensorProduct.one_def, algebraTensorBaseChangeEquiv_tmul, mul_one]
      rfl
  have hSourceRight (x : Q) :
      eSource ((1 : S) ⊗ₜ[B] ((1 : Q) ⊗ₜ[B] x)) =
        M (AlgHom.id S S) inR (e ((1 : S) ⊗ₜ[B] x)) := by
    simp only [eSource, AlgEquiv.trans_apply, algebraTensorBaseChangeEquiv_symm_tmul]
    change algebraTensorBaseChangeEquiv (k := k) S J J
      (e ((1 : S) ⊗ₜ[B] (1 : Q)) ⊗ₜ[S] e ((1 : S) ⊗ₜ[B] x)) = _
    rw [← Algebra.TensorProduct.one_def, map_one]
    generalize e ((1 : S) ⊗ₜ[B] x) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul s a =>
      rw [Algebra.TensorProduct.one_def, algebraTensorBaseChangeEquiv_tmul, one_mul]
      rfl
  have hTargetPure (q : Q) (a : J) :
      eTarget ((1 : S) ⊗ₜ[B] (q ⊗ₜ[k] a)) =
        mix₂ (e ((1 : S) ⊗ₜ[B] q) ⊗ₜ[k] a) := by
    have hm : mix₁ (((1 : S) ⊗ₜ[B] q) ⊗ₜ[k] a) = (1 : S) ⊗ₜ[B] (q ⊗ₜ[k] a) :=
      fiberMixedAssoc_tmul _ _ _
    rw [← hm]
    simp only [eTarget, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rfl
  have hTargetLeft (q : Q) :
      eTarget ((1 : S) ⊗ₜ[B] (q ⊗ₜ[k] (1 : J))) =
        M (AlgHom.id S S) inL (e ((1 : S) ⊗ₜ[B] q)) := by
    rw [hTargetPure]
    generalize e ((1 : S) ⊗ₜ[B] q) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul s a => rfl
  have hTargetRight (q : Q) :
      eTarget ((1 : S) ⊗ₜ[B] co q) = M (AlgHom.id S S) Δ (e ((1 : S) ⊗ₜ[B] q)) := by
    have hMap (z : Q ⊗[k] J) :
        eTarget ((1 : S) ⊗ₜ[B] z) =
          M i (AlgHom.id k (J ⊗[k] J)) (Algebra.TensorProduct.assoc k Q J J
            (M (co.restrictScalars k) (AlgHom.id k J) z)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul q' a =>
        simp only [hTargetPure, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          AlgHom.restrictScalars_apply]
        change mix₂ (e ((1 : S) ⊗ₜ[B] q') ⊗ₜ[k] a) =
          M i (AlgHom.id k (J ⊗[k] J)) (Algebra.TensorProduct.assoc k Q J J (co q' ⊗ₜ[k] a))
        rw [show e ((1 : S) ⊗ₜ[B] q') = M (Q).val (AlgHom.id k J) (co q') from
          splitHopfFactorChart_one_tmul T j r hr q']
        generalize co q' = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add a' b' ha hb => simp only [add_tmul, map_add, ha, hb]
        | tmul q'' b => rfl
    rw [hMap, show Algebra.TensorProduct.assoc k Q J J
        (M (co.restrictScalars k) (AlgHom.id k J) (co q)) = M (AlgHom.id Q Q) Δ (co q) from
          splitHopfFactorCoaction_coassociative T j r hr q]
    rw [show e ((1 : S) ⊗ₜ[B] q) = M (Q).val (AlgHom.id k J) (co q) from
      splitHopfFactorChart_one_tmul T j r hr q]
    generalize co q = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul q' a => rfl
  have hRegularLeft (z : S ⊗[k] J) :
      M (AlgHom.id S S) (hopfTranslationChart k J).toAlgHom (M (AlgHom.id S S) inL z) =
        M (AlgHom.id S S) inL z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul s a =>
      change s ⊗ₜ[k] hopfTranslationChart k J (a ⊗ₜ[k] (1 : J)) =
        s ⊗ₜ[k] (a ⊗ₜ[k] (1 : J))
      change s ⊗ₜ[k] ((a ⊗ₜ[k] (1 : J)) * Δ 1) = _
      rw [map_one, mul_one]
  have hRegularRight (z : S ⊗[k] J) :
      M (AlgHom.id S S) (hopfTranslationChart k J).toAlgHom (M (AlgHom.id S S) inR z) =
        M (AlgHom.id S S) Δ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul s a =>
      change s ⊗ₜ[k] (((1 : J) ⊗ₜ[k] (1 : J)) * Δ a) = s ⊗ₜ[k] Δ a
      rw [← Algebra.TensorProduct.one_def, one_mul]
  have hFLeft (q : Q) :
      fS ((1 : S) ⊗ₜ[B] (q ⊗ₜ[B] (1 : Q))) = (1 : S) ⊗ₜ[B] (q ⊗ₜ[k] (1 : J)) := by
    simp only [fS, f, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      relativeCandidateCanonical_tmul, map_one, mul_one]
  have hFRight (q : Q) :
      fS ((1 : S) ⊗ₜ[B] ((1 : Q) ⊗ₜ[B] q)) = (1 : S) ⊗ₜ[B] co q := by
    simp only [fS, f, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      relativeCandidateCanonical_tmul, ← Algebra.TensorProduct.one_def, one_mul]
  have hCompare : eTarget.toAlgHom.comp fS = eRegular.toAlgHom := by
    apply twoFactorBaseChange_ext
    · intro q
      change eTarget (fS ((1 : S) ⊗ₜ[B] (q ⊗ₜ[B] (1 : Q)))) = eRegular _
      rw [hFLeft, hTargetLeft]
      change M (AlgHom.id S S) inL (e ((1 : S) ⊗ₜ[B] q)) =
        M (AlgHom.id S S) (hopfTranslationChart k J).toAlgHom
          (eSource ((1 : S) ⊗ₜ[B] (q ⊗ₜ[B] (1 : Q))))
      rw [hSourceLeft, hRegularLeft]
    · intro q
      change eTarget (fS ((1 : S) ⊗ₜ[B] ((1 : Q) ⊗ₜ[B] q))) = eRegular _
      rw [hFRight, hTargetRight]
      change M (AlgHom.id S S) Δ (e ((1 : S) ⊗ₜ[B] q)) =
        M (AlgHom.id S S) (hopfTranslationChart k J).toAlgHom
          (eSource ((1 : S) ⊗ₜ[B] ((1 : Q) ⊗ₜ[B] q)))
      rw [hSourceRight, hRegularRight]
  have hBase : Function.Bijective (f.toLinearMap.lTensor S) := by
    change Function.Bijective fS
    constructor
    · intro x y hxy
      apply eRegular.injective
      exact (AlgHom.congr_fun hCompare x).symm.trans
        ((congrArg eTarget hxy).trans (AlgHom.congr_fun hCompare y))
    · intro y
      obtain ⟨x, hx⟩ := eRegular.surjective (eTarget y)
      exact ⟨x, eTarget.injective ((AlgHom.congr_fun hCompare x).trans hx)⟩
  letI := T.faithfullyFlat
  exact ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective B S f.toLinearMap).mp hBase.1,
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective B S f.toLinearMap).mp hBase.2⟩

/-- The factor torsor of the original torsor associated with a split Hopf inclusion. -/
def splitHopfFactorTorsor (hr : Function.LeftInverse r j) :
    AffineHopfTorsor k B Q J where
  coaction := splitHopfFactorCoaction T j r hr
  coassociative := splitHopfFactorCoaction_coassociative T j r hr
  counital := splitHopfFactorCoaction_counital T j r hr
  canonical_bijective := splitHopfFactorCanonical_bijective T j r hr
  faithfullyFlat := splitHopfFactor_faithfullyFlat T j r hr
  group_finiteType := Algebra.FiniteType.of_surjective T.group_finiteType (r : H →ₐ[k] J) hr.surjective

theorem splitHopfFactorTorsor_compatible (hr : Function.LeftInverse r j) (x : Q) :
    T.coaction (x : S) =
      M ((Q).val.restrictScalars k) (j : J →ₐ[k] H) ((splitHopfFactorTorsor T j r hr).coaction x) :=
  (splitHopfFactorCoaction_compatible T j r hr x).symm

end EValuesFactorization
