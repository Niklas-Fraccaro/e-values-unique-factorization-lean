import EValuesFactorization.FiniteTensorSupport
import EValuesFactorization.LatticeSmooth
import EValuesFactorization.LaurentBigCellWitness

/-! Compatible Laurent fraction models of finite-support tensor products. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

variable {k C I : Type} [Field k] [CommRing C] [IsDomain C] [Algebra k C]

private def laurentFactorInclusion (ι : I → Type) (i : I) :
    LaurentLattice (ι i) k →ₐ[k] LaurentLattice (Σ j, ι j) k :=
  AddMonoidAlgebra.mapDomainAlgHom k k (Finsupp.embDomain.addMonoidHom (Function.Embedding.sigmaMk i))

private theorem laurentFactorInclusion_injective (ι : I → Type) (i : I) :
    Function.Injective (laurentFactorInclusion (k := k) ι i) :=
  Finsupp.mapDomain_injective (Finsupp.embDomain_injective (Function.Embedding.sigmaMk i))

private theorem laurentFactorInclusion_single (ι : I → Type) (i : I) (j : ι i) :
    laurentFactorInclusion (k := k) ι i (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) 1) =
      AddMonoidAlgebra.single (Finsupp.single (⟨i, j⟩ : Σ l, ι l) (1 : ℤ)) 1 := by
  change Finsupp.mapDomain (Finsupp.embDomain (Function.Embedding.sigmaMk i))
    (Finsupp.single (Finsupp.single j (1 : ℤ)) (1 : k)) = _
  rw [Finsupp.mapDomain_single, Finsupp.embDomain_single]
  rfl

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Compatible Laurent fraction models of the factors give an embedded Laurent
model of their finite-support tensor product, including its whole fraction field. -/
theorem IsFiniteSupportTensor.exists_laurentFractionModel
    {F : I → Subalgebra k C} (h : IsFiniteSupportTensor F) (ι : I → Type)
    (f : ∀ i, F i →ₐ[k] LaurentLattice (ι i) k)
    (e : ∀ i, FractionRing (F i) ≃ₐ[k] FractionRing (LaurentLattice (ι i) k))
    (he : ∀ i (a : F i), e i (algebraMap (F i) (FractionRing (F i)) a) =
      algebraMap (LaurentLattice (ι i) k) (FractionRing (LaurentLattice (ι i) k)) (f i a)) :
    ∃ (j : C →ₐ[k] LaurentLattice (Σ i, ι i) k), Function.Injective j ∧
      ∃ (v : FractionRing C ≃ₐ[k] FractionRing (LaurentLattice (Σ i, ι i) k)),
        ∀ x : C, v (algebraMap C (FractionRing C) x) =
          algebraMap _ (FractionRing (LaurentLattice (Σ i, ι i) k)) (j x) := by
  classical
  let Λ := LaurentLattice (Σ i, ι i) k
  let L := FractionRing C
  let α : C →ₐ[k] L := IsScalarTower.toAlgHom k C L
  let iF₀ (i : I) := α.comp (F i).val
  have hiF₀ (i : I) : Function.Injective (iF₀ i) :=
    (IsFractionRing.injective C L).comp Subtype.val_injective
  let iF (i : I) : FractionRing (F i) →ₐ[k] L :=
    IsFractionRing.liftAlgHom (A := F i) (K := FractionRing (F i)) (g := iF₀ i) (hiF₀ i)
  let g (i : I) : LaurentLattice (ι i) k →ₐ[k] L :=
    (iF i).comp ((e i).symm.toAlgHom.comp
      (IsScalarTower.toAlgHom k (LaurentLattice (ι i) k) (FractionRing (LaurentLattice (ι i) k))))
  have hg (i : I) (a : F i) : g i (f i a) = algebraMap C L (a : C) := by
    change iF i ((e i).symm (algebraMap (LaurentLattice (ι i) k) (FractionRing (LaurentLattice (ι i) k)) (f i a))) = _
    rw [← he i a, (e i).symm_apply_apply]
    exact IsFractionRing.lift_algebraMap (hiF₀ i) a
  let units (p : Σ i, ι i) : Lˣ :=
    Units.map (g p.1).toMonoidHom (latticeMonomial k (ι p.1 →₀ ℤ) (.ofAdd (Finsupp.single p.2 1)))
  let eval : Λ →ₐ[k] L := latticeBasisAlgHom (Finsupp.basisSingleOne : Basis (Σ i, ι i) ℤ _) units
  have eval_i (i : I) : eval.comp (laurentFactorInclusion ι i) = g i := by
    apply latticeAlgHom_ext_basis (Finsupp.basisSingleOne : Basis (ι i) ℤ _)
    intro p
    change eval (laurentFactorInclusion ι i (AddMonoidAlgebra.single (Finsupp.single p (1 : ℤ)) 1)) = _
    rw [laurentFactorInclusion_single]
    change latticeBasisAlgHom Finsupp.basisSingleOne units
      (AddMonoidAlgebra.single (Finsupp.basisSingleOne (⟨i, p⟩ : Σ i, ι i)) 1) = _
    rw [latticeBasisAlgHom_basis]
    rfl
  obtain ⟨j, hj, _⟩ := h.existsUnique_lift fun i => (laurentFactorInclusion ι i).comp (f i)
  have hEval : eval.comp j = α := by
    apply ExistsUnique.unique (h.existsUnique_lift (fun i => α.comp (F i).val))
    · intro i
      rw [AlgHom.comp_assoc, hj i, ← AlgHom.comp_assoc, eval_i]
      exact AlgHom.ext (hg i)
    · intro i
      rfl
  have hInjective : Function.Injective j := by
    have hi : Function.Injective (eval.comp j) := by
      rw [hEval]
      exact IsFractionRing.injective C L
    intro a b hab
    exact hi (congrArg eval hab)
  have hv₀ : Function.Injective ((IsScalarTower.toAlgHom k Λ (FractionRing Λ)).comp j) :=
    (IsFractionRing.injective Λ (FractionRing Λ)).comp hInjective
  let v : L →ₐ[k] FractionRing Λ :=
    IsFractionRing.liftAlgHom (A := C) (K := L)
      (g := (IsScalarTower.toAlgHom k Λ (FractionRing Λ)).comp j) hv₀
  let iL (i : I) : LaurentLattice (ι i) k →ₐ[k] FractionRing Λ :=
    (IsScalarTower.toAlgHom k Λ (FractionRing Λ)).comp (laurentFactorInclusion ι i)
  have hiL (i : I) : Function.Injective (iL i) :=
    (IsFractionRing.injective Λ (FractionRing Λ)).comp (laurentFactorInclusion_injective ι i)
  let iFL (i : I) : FractionRing (LaurentLattice (ι i) k) →ₐ[k] FractionRing Λ :=
    IsFractionRing.liftAlgHom (A := LaurentLattice (ι i) k) (g := iL i) (hiL i)
  have hFrac (i : I) : v.comp (iF i) = (iFL i).comp (e i).toAlgHom := by
    suffices h : (v.comp (iF i)).toRingHom = ((iFL i).comp (e i).toAlgHom).toRingHom from
      AlgHom.ext (RingHom.congr_fun h)
    apply IsLocalization.ringHom_ext ((F i)⁰)
    apply RingHom.ext
    intro a
    change v (iF i (algebraMap (F i) (FractionRing (F i)) a)) =
      iFL i (e i (algebraMap (F i) (FractionRing (F i)) a))
    rw [he i a]
    change v (IsFractionRing.lift (hiF₀ i) (algebraMap (F i) (FractionRing (F i)) a)) =
      IsFractionRing.lift (hiL i) (algebraMap (LaurentLattice (ι i) k) (FractionRing (LaurentLattice (ι i) k)) (f i a))
    rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    have hn : j (a : C) = laurentFactorInclusion ι i (f i a) := AlgHom.congr_fun (hj i) a
    change IsFractionRing.lift hv₀ (algebraMap C L (a : C)) = algebraMap Λ (FractionRing Λ) _
    rw [IsFractionRing.lift_algebraMap]
    exact congrArg (algebraMap Λ (FractionRing Λ)) hn
  have hv_i (i : I) : v.comp (g i) = iL i := by
    apply AlgHom.ext
    intro z
    have h := AlgHom.congr_fun (hFrac i) ((e i).symm (algebraMap (LaurentLattice (ι i) k) (FractionRing (LaurentLattice (ι i) k)) z))
    change v (g i z) = iFL i (e i ((e i).symm (algebraMap (LaurentLattice (ι i) k) (FractionRing (LaurentLattice (ι i) k)) z))) at h
    rw [(e i).apply_symm_apply] at h
    exact h.trans (IsFractionRing.lift_algebraMap (hiL i) z)
  have hv : v.comp eval = IsScalarTower.toAlgHom k Λ (FractionRing Λ) := by
    apply latticeAlgHom_ext_basis (Finsupp.basisSingleOne : Basis (Σ i, ι i) ℤ _)
    rintro ⟨i, x⟩
    rw [AlgHom.comp_apply, latticeBasisAlgHom_basis]
    have h := AlgHom.congr_fun (hv_i i) (AddMonoidAlgebra.single (Finsupp.single x (1 : ℤ)) 1)
    change v (↑(units ⟨i, x⟩) : L) = _
    exact h.trans (congrArg (algebraMap Λ (FractionRing Λ)) (laurentFactorInclusion_single ι i x))
  have hSurj : Function.Surjective v := by
    intro y
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Λ) y
    refine ⟨eval a / eval b, ?_⟩
    rw [map_div₀]
    exact congrArg₂ (· / ·) (AlgHom.congr_fun hv a) (AlgHom.congr_fun hv b)
  exact ⟨j, hInjective, AlgEquiv.ofBijective v ⟨v.injective, hSurj⟩, fun x =>
    IsFractionRing.lift_algebraMap hv₀ x⟩

end

end EValuesFactorization
