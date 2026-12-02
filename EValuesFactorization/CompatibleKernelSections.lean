import EValuesFactorization.CompatibleKernelPoints
import EValuesFactorization.HopfPairImage
import EValuesFactorization.UnitriangularTorsorSections

/-! Compatible algebraic sections of quotients with unitriangular kernels. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct BigOperators

universe u

section FactorEvaluation

variable {k A S B : Type u} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [CommRing S] [HopfAlgebra k S]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k S] [IsReduced S]

private theorem exists_pairCoordinateEvaluation
    (i : A →ₐc[k] B) (j' : S →ₐc[k] B) (v : A →ₐ[k] S)
    (hLift : ∀ p : S →ₐ[k] k, ∃ q : B →ₐ[k] k,
      q.comp (i : A →ₐ[k] B) = p.comp v ∧ q.comp (j' : S →ₐ[k] B) = p) :
    ∃ σ : PairCoordinateImage i j' →ₐ[k] S,
      σ.comp (pairCoordinateLeft i j') = v ∧
      σ.comp (pairCoordinateRight i j') = AlgHom.id k S := by
  let F := pairCoordinateAlgHom i j'
  let f := F.rangeRestrict
  let ev : A ⊗[k] S →ₐ[k] S := Algebra.TensorProduct.lift v (AlgHom.id k S) (fun _ _ => Commute.all _ _)
  have hf : Surjective f := by
    intro x
    obtain ⟨z, hz⟩ := x.property
    exact ⟨z, Subtype.ext hz⟩
  have hKer : RingHom.ker f.toRingHom ≤ RingHom.ker ev.toRingHom := by
    intro z hz
    have hF : F z = 0 := congrArg Subtype.val hz
    change ev z = 0
    apply IsNilpotent.eq_zero
    apply isNilpotent_of_eq_zero_at_points (k := k)
    intro p
    obtain ⟨q, hqA, hqS⟩ := hLift p
    have hAgree : q.comp F = p.comp ev := by
      apply Algebra.TensorProduct.ext'
      intro a s
      change q (pairCoordinateAlgHom i j' (a ⊗ₜ[k] s)) =
        p (Algebra.TensorProduct.lift v (AlgHom.id k S) (fun _ _ => Commute.all _ _) (a ⊗ₜ[k] s))
      rw [pairCoordinateAlgHom_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_mul, map_mul]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun hqA a) (DFunLike.congr_fun hqS s)
    change (p.comp ev) z = 0
    rw [← hAgree]
    change q (F z) = 0
    rw [hF, map_zero]
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := f) hf
  let σ : PairCoordinateImage i j' →ₐ[k] S :=
    (Ideal.Quotient.liftₐ (RingHom.ker f.toRingHom) ev hKer).comp e.symm.toAlgHom
  have hσ (z : A ⊗[k] S) : σ (f z) = ev z := by
    change Ideal.Quotient.liftₐ (RingHom.ker f.toRingHom) ev hKer (e.symm (e (Ideal.Quotient.mk _ z))) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨σ, AlgHom.ext fun a => ?_, AlgHom.ext fun s => ?_⟩
  · change σ (f (a ⊗ₜ[k] (1 : S))) = v a
    rw [hσ]
    change Algebra.TensorProduct.lift v (AlgHom.id k S) (fun _ _ => Commute.all _ _) (a ⊗ₜ[k] (1 : S)) = _
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, mul_one]
  · change σ (f ((1 : A) ⊗ₜ[k] s)) = s
    rw [hσ]
    change Algebra.TensorProduct.lift v (AlgHom.id k S) (fun _ _ => Commute.all _ _) ((1 : A) ⊗ₜ[k] s) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, AlgHom.id_apply, one_mul]

end FactorEvaluation

section Presentation

variable {k A B : Type u} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- A closed subgroup inherits the generating unitriangular matrix of its ambient group. -/
def unitriangularPresentationOfSurjectiveHopf {n : ℕ} (P : UnitriangularHopfPresentation k A n)
    (f : A →ₐc[k] B) (hf : Surjective f) : UnitriangularHopfPresentation k B n := by
  let r := (f : A →ₐ[k] B).toRingHom
  let W := Units.map (r.mapMatrix : Matrix (Fin n) (Fin n) A →+* Matrix (Fin n) (Fin n) B).toMonoidHom P.matrix
  obtain ⟨hΔ, hε, hu⟩ := upperTriangularGroupMatrix_map P.matrix.val f P.comul P.counit P.upper
  refine ⟨W, hΔ, hε, hu, fun i => ?_, generatingMatrix_map P.matrix.val (f : A →ₐ[k] B) hf P.generates⟩
  change f (P.matrix.val i i) = 1
  rw [P.diagonal, map_one]

end Presentation

section Lift

variable {k Q A S B : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing S] [HopfAlgebra k S] [Algebra.FiniteType k S]
  [CommRing B] [IsDomain B] [HopfAlgebra k B] [Algebra.FiniteType k B]

set_option maxHeartbeats 1300000 in
/-- Any algebraic section downstairs lifts to a compatible one upstairs
when the upper kernel is unitriangular and the transition on kernels is dominant. -/
theorem exists_compatible_unitriangularKernel_section
    (j : Q →ₐc[k] A) (j' : S →ₐc[k] B) (hj' : Injective j')
    (i : A →ₐc[k] B) (r : Q →ₐc[k] S) (hSquare : i.comp j = j'.comp r)
    (hKernel : letI := (hopfKernelIdeal_isHopf j).quotientHopf
      letI := (hopfKernelIdeal_isHopf j').quotientHopf
      Injective (hopfKernelMap j j' i r hSquare))
    {n : ℕ} (P : letI := (hopfKernelIdeal_isHopf j').quotientHopf
      UnitriangularHopfPresentation k (B ⧸ hopfKernelIdeal j') n)
    (σ : A →ₐ[k] Q) (hσ : σ.comp (j : Q →ₐ[k] A) = AlgHom.id k Q) :
    ∃ τ : B →ₐ[k] S,
      τ.comp (j' : S →ₐ[k] B) = AlgHom.id k S ∧
      τ.comp (i : A →ₐ[k] B) = (r : Q →ₐ[k] S).comp σ := by
  let K := A ⧸ hopfKernelIdeal j
  let L := B ⧸ hopfKernelIdeal j'
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf j').quotientHopf
  letI : Algebra.FiniteType k K := Algebra.FiniteType.of_surjective inferInstance
    (Ideal.Quotient.mkₐ k (hopfKernelIdeal j)) (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal j))
  letI : Algebra.FiniteType k L := P.finiteType
  letI : IsReduced L := hopfIsReduced_of_charZero k L
  letI : ConnectedSpace (PrimeSpectrum L) :=
    unitriangular_connectedSpace P.matrix.val P.comul P.counit P.upper P.diagonal P.generates
  letI : IsDomain L := hopfDomain_of_connected_reduced (k := k) (H := L)
  let F := hopfKernelMap j j' i r hSquare
  have hFlatF := affineGroupQuotient_faithfullyFlat F hKernel
  have hLiftKernel : Surjective fun p : L →ₐ[k] k => p.comp (F : K →ₐ[k] L) :=
    fun p => exists_kPoint_lift_of_algHom_faithfullyFlat (F : K →ₐ[k] L) hFlatF p
  have hFlatj' := affineGroupQuotient_faithfullyFlat j' hj'
  let v := (r : Q →ₐ[k] S).comp σ
  have hLift (p : S →ₐ[k] k) : ∃ q : B →ₐ[k] k,
      q.comp (i : A →ₐ[k] B) = p.comp v ∧ q.comp (j' : S →ₐ[k] B) = p := by
    apply exists_kPoint_lift_of_quotient_square j j' i r hSquare hFlatj' hLiftKernel
    apply AlgHom.ext
    intro z
    change p (r (σ (j z))) = p (r z)
    have h : σ (j z) = z := DFunLike.congr_fun hσ z
    rw [h]
  letI : IsReduced S := hopfIsReduced_of_charZero k S
  obtain ⟨s, hsA, hsS⟩ := exists_pairCoordinateEvaluation i j' v hLift
  let C := PairCoordinateImage i j'
  let hC := pairCoordinateImage_isHopf i j'
  letI : HopfAlgebra k C := hC.hopfAlgebra
  let c := hC.bialgHom
  let f := pairCoordinateAlgHom i j'
  have hf : Surjective f.rangeRestrict := by
    intro x
    obtain ⟨y, hy⟩ := x.property
    exact ⟨y, Subtype.ext hy⟩
  letI : Algebra.FiniteType k (A ⊗[k] S) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  letI : Algebra.FiniteType k C := Algebra.FiniteType.of_surjective inferInstance f.rangeRestrict hf
  have hFlatC := affineGroupQuotient_faithfullyFlat c Subtype.val_injective
  let a := pairCoordinateRightBialgHom i j'
  have ha : (BialgHom.id k B).comp j' = c.comp a :=
    BialgHom.ext fun x => (pairCoordinateRight_val i j' x).symm
  let N := B ⧸ hopfKernelIdeal c
  letI : HopfAlgebra k N := (hopfKernelIdeal_isHopf c).quotientHopf
  let g := hopfKernelMap j' c (BialgHom.id k B) a ha
  have hg : Surjective g := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal c) x
    exact ⟨Ideal.Quotient.mkₐ k (hopfKernelIdeal j') b, rfl⟩
  let P' := unitriangularPresentationOfSurjectiveHopf P g hg
  letI : Algebra S C := (a : S →ₐ[k] C).toRingHom.toAlgebra
  letI : IsScalarTower k S C := IsScalarTower.of_algHom (a : S →ₐ[k] C)
  letI : Algebra S B := (j' : S →ₐ[k] B).toRingHom.toAlgebra
  letI : IsScalarTower k S B := IsScalarTower.of_algHom (j' : S →ₐ[k] B)
  letI : Algebra C B := (c : C →ₐ[k] B).toRingHom.toAlgebra
  letI : IsScalarTower k C B := IsScalarTower.of_algHom (c : C →ₐ[k] B)
  letI : IsScalarTower S C B := IsScalarTower.of_algebraMap_eq fun x =>
    (pairCoordinateRight_val i j' x).symm
  let s' : C →ₐ[S] S := { toRingHom := s.toRingHom, commutes' := DFunLike.congr_fun hsS }
  obtain ⟨t, ht⟩ := exists_section_extension_unitriangular s' (regularKernelTorsor c hFlatC) P'
  refine ⟨t.restrictScalars k, AlgHom.ext fun x => t.commutes x, AlgHom.ext fun x => ?_⟩
  change t (i x) = v x
  calc
    _ = t (algebraMap C B (pairCoordinateLeft i j' x)) :=
      congrArg t (pairCoordinateLeft_val i j' x).symm
    _ = s' (pairCoordinateLeft i j' x) := ht (pairCoordinateLeft i j' x)
    _ = _ := DFunLike.congr_fun hsA x

end Lift

end

end EValuesFactorization
