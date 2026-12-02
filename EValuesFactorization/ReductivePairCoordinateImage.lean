import EValuesFactorization.CompatibleUnitriangularQuotients
import EValuesFactorization.HopfDominantDifferential
import EValuesFactorization.SubdirectReductiveLie

/-! The common image of dominant maps to two reductive groups has reductive Lie algebra. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped TensorProduct

universe u

variable {k U V H : Type u} [Field k]
  [CommRing U] [HopfAlgebra k U] [CommRing V] [HopfAlgebra k V] [CommRing H] [HopfAlgebra k H]

/-- The left map into the common image is a Hopf map. -/
def pairCoordinateLeftBialgHom (f : U →ₐc[k] H) (g : V →ₐc[k] H) :
    letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
    U →ₐc[k] PairCoordinateImage f g := by
  letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
  let c := (pairCoordinateImage_isHopf f g).bialgHom
  exact bialgHomFactorOfInjective c Subtype.val_injective (pairCoordinateLeft f g) f
    (AlgHom.ext (pairCoordinateLeft_val f g))

set_option maxHeartbeats 850000 in
/-- Two tangents on the common coordinate image agree when both of their
restrictions agree. -/
theorem pairCoordinateImage_lie_jointlyInjective (f : U →ₐc[k] H) (g : V →ₐc[k] H) :
    letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
    Injective fun x : hopfInvariantDerivations k (PairCoordinateImage f g) =>
      (hopfInvariantDerivationsMap (pairCoordinateLeftBialgHom f g) x,
        hopfInvariantDerivationsMap (pairCoordinateRightBialgHom f g) x) := by
  let C := PairCoordinateImage f g
  letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
  let a := pairCoordinateLeftBialgHom f g
  let b := pairCoordinateRightBialgHom f g
  let F := (pairCoordinateAlgHom f g).rangeRestrict
  intro D E he
  have hl : hopfInvariantDerivationsMap a D = hopfInvariantDerivationsMap a E := congrArg Prod.fst he
  have hr : hopfInvariantDerivationsMap b D = hopfInvariantDerivationsMap b E := congrArg Prod.snd he
  have ha (x : U) : D.val (a x) = E.val (a x) := by
    rw [← hopfInvariantDerivationsMap_commutes a D x, ← hopfInvariantDerivationsMap_commutes a E x, hl]
  have hb (x : V) : D.val (b x) = E.val (b x) := by
    rw [← hopfInvariantDerivationsMap_commutes b D x, ← hopfInvariantDerivationsMap_commutes b E x, hr]
  apply Subtype.ext
  apply Derivation.ext
  intro z
  obtain ⟨w, hw⟩ := z.property
  have hz : F w = z := Subtype.ext hw
  rw [← hz]
  clear hz hw z
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | tmul s t =>
    have hF : F (s ⊗ₜ[k] t) = a s * b t := by
      apply Subtype.ext
      change pairCoordinateAlgHom f g (s ⊗ₜ[k] t) =
        (pairCoordinateLeft f g s : H) * (pairCoordinateRight f g t : H)
      rw [pairCoordinateAlgHom_tmul, pairCoordinateLeft_val, pairCoordinateRight_val]
    rw [hF, D.val.leibniz, E.val.leibniz, ha, hb]

variable [CharZero k] [IsAlgClosed k]
  [Algebra.FiniteType k U] [Algebra.FiniteType k V] [IsDomain H]

set_option maxHeartbeats 1050000 in
/-- The actual common Hopf image preserves reductivity when both projections
are dominant and both target Lie algebras are reductive. -/
theorem exists_killingComplement_pairCoordinateImage (f : U →ₐc[k] H) (g : V →ₐc[k] H)
    (hf : Injective f) (hg : Injective g)
    (S : LieIdeal k (hopfInvariantDerivations k U)) (T : LieIdeal k (hopfInvariantDerivations k V))
    [IsKilling k S] [IsKilling k T]
    (hS : IsCompl S (center k (hopfInvariantDerivations k U)))
    (hT : IsCompl T (center k (hopfInvariantDerivations k V))) :
    letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
    let L := hopfInvariantDerivations k (PairCoordinateImage f g)
    ∃ B : LieIdeal k L, IsCompl B (center k L) ∧ IsKilling k B := by
  let C := PairCoordinateImage f g
  letI : HopfAlgebra k C := (pairCoordinateImage_isHopf f g).hopfAlgebra
  letI : Algebra.FiniteType k C := pairCoordinateImage_finiteType f g
  letI : FiniteDimensional k (HopfCotangent k U) := hopfCotangent_finiteDimensional k U
  letI : FiniteDimensional k (HopfCotangent k V) := hopfCotangent_finiteDimensional k V
  letI : FiniteDimensional k (HopfCotangent k C) := hopfCotangent_finiteDimensional k C
  letI : FiniteDimensional k (hopfInvariantDerivations k U) :=
    (hopfLieVectorInvariantDerivations (k := k) (H := U)).finiteDimensional
  letI : FiniteDimensional k (hopfInvariantDerivations k V) :=
    (hopfLieVectorInvariantDerivations (k := k) (H := V)).finiteDimensional
  letI : FiniteDimensional k (hopfInvariantDerivations k C) :=
    (hopfLieVectorInvariantDerivations (k := k) (H := C)).finiteDimensional
  let a := pairCoordinateLeftBialgHom f g
  let b := pairCoordinateRightBialgHom f g
  have ha : Injective a := by
    intro x y he
    apply hf
    have h := congrArg (fun z : C => (z : H)) he
    exact (pairCoordinateLeft_val f g x).symm.trans (h.trans (pairCoordinateLeft_val f g y))
  have hb : Injective b := by
    intro x y he
    apply hg
    have h := congrArg (fun z : C => (z : H)) he
    exact (pairCoordinateRight_val f g x).symm.trans (h.trans (pairCoordinateRight_val f g y))
  exact exists_killingComplement_of_subdirect (hopfInvariantDerivationsMap a) (hopfInvariantDerivationsMap b)
    (hopfInvariantDerivationsMap_surjective_of_injective a ha)
    (hopfInvariantDerivationsMap_surjective_of_injective b hb)
    (pairCoordinateImage_lie_jointlyInjective f g) S T hS hT

end

end EValuesFactorization
