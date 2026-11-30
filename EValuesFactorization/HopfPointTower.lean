import EValuesFactorization.CompatiblePoints
import WideE.AffineGroupQuotient

/-! Point transitions in a countable tower of connected affine group models. -/

namespace EValuesFactorization

open scoped TensorProduct

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

section Equivariance

variable {Q H : Type u} [CommRing Q] [CommRing H] [HopfAlgebra k Q] [HopfAlgebra k H]

omit [IsAlgClosed k] in
/-- A right-equivariant map in group coordinates is the group map after translation by
the image of the identity point. -/
theorem equivariantHopfCoordinates_eq_translation
    (f : Q →ₐ[k] H) (j : Q →ₐ[k] H)
    (h : (Bialgebra.comulAlgHom k H).comp f =
      (Algebra.TensorProduct.map f j).comp (Bialgebra.comulAlgHom k Q)) :
    f = j.comp (WideE.hopfTranslate ((Bialgebra.counitAlgHom k H).comp f)) := by
  let ε := Bialgebra.counitAlgHom k H
  let p := ε.comp f
  let evalH : H ⊗[k] H →ₐ[k] H := (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map ε (AlgHom.id k H))
  let evalQ : Q ⊗[k] Q →ₐ[k] Q := (Algebra.TensorProduct.lid k Q).toAlgHom.comp
    (Algebra.TensorProduct.map p (AlgHom.id k Q))
  have he : evalH.comp (Algebra.TensorProduct.map f j) = j.comp evalQ := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [evalH, evalQ, p, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lid_tmul, AlgHom.id_apply]
    exact (map_smul j _ _).symm
  have hc (y : H) : evalH (Bialgebra.comulAlgHom k H y) = y := by
    change (Algebra.TensorProduct.lid k H)
      (Algebra.TensorProduct.map ε (AlgHom.id k H) (Bialgebra.comulAlgHom k H y)) = y
    have hc' : Algebra.TensorProduct.map ε (AlgHom.id k H) (Bialgebra.comulAlgHom k H y) =
        (Algebra.TensorProduct.lid k H).symm y := Coalgebra.rTensor_counit_comul y
    rw [hc', AlgEquiv.apply_symm_apply]
  apply AlgHom.ext
  intro x
  change f x = j (evalQ (Bialgebra.comulAlgHom k Q x))
  calc
    f x = evalH (Bialgebra.comulAlgHom k H (f x)) := (hc (f x)).symm
    _ = evalH (Algebra.TensorProduct.map f j (Bialgebra.comulAlgHom k Q x)) :=
      congrArg evalH (DFunLike.congr_fun h x)
    _ = j (evalQ (Bialgebra.comulAlgHom k Q x)) :=
      DFunLike.congr_fun he (Bialgebra.comulAlgHom k Q x)

end Equivariance

section Restriction

variable {Q H : Type u} [CommRing Q] [CommRing H] [HopfAlgebra k Q] [HopfAlgebra k H]
  [Algebra.FiniteType k Q] [Algebra.FiniteType k H] [IsDomain H]

/-- An injective map between the indicated affine group coordinate rings induces a
surjection on rational points. -/
theorem hopfPointRestriction_surjective_of_injective
    (j : Q →ₐc[k] H) (hj : Function.Injective j) :
    Function.Surjective (fun q : H →ₐ[k] k => q.comp (j : Q →ₐ[k] H)) := by
  let f : Q →ₐ[k] H := j
  letI : Algebra Q H := f.toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom f
  letI : Module.FaithfullyFlat Q H := WideE.affineGroupQuotient_faithfullyFlat j hj
  intro p
  exact exists_kPoint_lift_of_faithfullyFlat p

/-- A transition realized by an affine group map in two coordinate charts is
surjective on points if the original coordinate map is injective. -/
theorem pointRestriction_surjective_of_hopf_coordinates
    {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (hf : Function.Injective f) (eR : R ≃ₐ[k] Q) (eS : S ≃ₐ[k] H)
    (j : Q →ₐc[k] H)
    (h : eS.toAlgHom.comp f = (j : Q →ₐ[k] H).comp eR.toAlgHom) :
    Function.Surjective (fun q : S →ₐ[k] k => q.comp f) := by
  have hchar (x : R) : eS (f x) = j (eR x) := DFunLike.congr_fun h x
  have hj : Function.Injective j := by
    intro a b hab
    obtain ⟨a, rfl⟩ := eR.surjective a
    obtain ⟨b, rfl⟩ := eR.surjective b
    exact congrArg eR (hf (eS.injective ((hchar a).trans (hab.trans (hchar b).symm))))
  intro p
  let p' := p.comp eR.symm.toAlgHom
  obtain ⟨q, hq⟩ := hopfPointRestriction_surjective_of_injective j hj p'
  refine ⟨q.comp eS.toAlgHom, AlgHom.ext fun x => ?_⟩
  change q (eS (f x)) = p x
  rw [hchar]
  have hx : q (j (eR x)) = p' (eR x) := DFunLike.congr_fun hq (eR x)
  rw [hx]
  change p (eR.symm (eR x)) = p x
  rw [AlgEquiv.symm_apply_apply]

/-- A dominant equivariant transition of affine torsor charts is surjective on rational points. -/
theorem pointRestriction_surjective_of_equivariant_hopf_coordinates
    (f : Q →ₐ[k] H) (hf : Function.Injective f) (j : Q →ₐc[k] H)
    (h : (Bialgebra.comulAlgHom k H).comp f =
      (Algebra.TensorProduct.map f (j : Q →ₐ[k] H)).comp (Bialgebra.comulAlgHom k Q)) :
    Function.Surjective (fun q : H →ₐ[k] k => q.comp f) := by
  let e := WideE.hopfTranslation ((Bialgebra.counitAlgHom k H).comp f)
  apply pointRestriction_surjective_of_hopf_coordinates f hf e (AlgEquiv.refl) j
  simpa only [e, AlgEquiv.refl_toAlgHom, AlgHom.id_comp, WideE.hopfTranslation_toAlgHom] using
    equivariantHopfCoordinates_eq_translation f (j : Q →ₐ[k] H) h

end Restriction

/-- An injective tower of finite-type Hopf algebras of domains admits compatible
rational points through any prescribed initial point. -/
theorem exists_compatibleHopfPoints_of_injective
    (S : ℕ → Type u) [∀ n, CommRing (S n)] [∀ n, HopfAlgebra k (S n)]
    [∀ n, IsDomain (S n)] [∀ n, Algebra.FiniteType k (S n)]
    (j : ∀ n, S n →ₐc[k] S (n + 1)) (hj : ∀ n, Function.Injective (j n))
    (p₀ : S 0 →ₐ[k] k) :
    ∃ p : ∀ n, S n →ₐ[k] k, p 0 = p₀ ∧
      ∀ n, (p (n + 1)).comp (j n : S n →ₐ[k] S (n + 1)) = p n :=
  exists_compatiblePoints_of_surjective S (fun n => (j n : S n →ₐ[k] S (n + 1))) p₀
    (fun n => hopfPointRestriction_surjective_of_injective (j n) (hj n))

/-- Compatible points in a tower whose transitions are dominant and equivariant in
independently chosen affine torsor coordinates. -/
theorem exists_compatiblePoints_of_equivariantHopfCoordinates
    (S : ℕ → Type u) [∀ n, CommRing (S n)] [∀ n, HopfAlgebra k (S n)]
    [∀ n, IsDomain (S n)] [∀ n, Algebra.FiniteType k (S n)]
    (f : ∀ n, S n →ₐ[k] S (n + 1)) (hf : ∀ n, Function.Injective (f n))
    (j : ∀ n, S n →ₐc[k] S (n + 1))
    (h : ∀ n, (Bialgebra.comulAlgHom k (S (n + 1))).comp (f n) =
      (Algebra.TensorProduct.map (f n) (j n : S n →ₐ[k] S (n + 1))).comp
        (Bialgebra.comulAlgHom k (S n)))
    (p₀ : S 0 →ₐ[k] k) :
    ∃ p : ∀ n, S n →ₐ[k] k, p 0 = p₀ ∧ ∀ n, (p (n + 1)).comp (f n) = p n :=
  exists_compatiblePoints_of_surjective S f p₀
    (fun n => pointRestriction_surjective_of_equivariant_hopf_coordinates
      (f n) (hf n) (j n) (h n))

end EValuesFactorization
