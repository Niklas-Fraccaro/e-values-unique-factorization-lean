import EValuesFactorization.BlockDiagonalKernelCoordinates
import EValuesFactorization.CompatibleKernelSections
import WideE.AffineGroupRepresentation
import WideE.CenterBlockDiagonal

/-! Compatible finite-type Hopf quotients with actual unitriangular kernels. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

section Factor

variable {k C A H : Type u} [Field k]
  [CommRing C] [HopfAlgebra k C] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]

/-- The common image of two finite-type Hopf algebras is finite type. -/
theorem pairCoordinateImage_finiteType [Algebra.FiniteType k C] [Algebra.FiniteType k A]
    (f : C →ₐc[k] H) (g : A →ₐc[k] H) : Algebra.FiniteType k (PairCoordinateImage f g) := by
  let F := pairCoordinateAlgHom f g
  letI : Algebra.FiniteType k (C ⊗[k] A) := Algebra.FiniteType.trans (S := C) inferInstance inferInstance
  apply Algebra.FiniteType.of_surjective inferInstance F.rangeRestrict
  intro x
  obtain ⟨y, hy⟩ := x.property
  exact ⟨y, Subtype.ext hy⟩

/-- An algebra factorization through an injective Hopf map is itself a Hopf map. -/
def bialgHomFactorOfInjective (c : C →ₐc[k] H) (hc : Injective c)
    (a : A →ₐ[k] C) (f : A →ₐc[k] H) (ha : (c : C →ₐ[k] H).comp a = f) : A →ₐc[k] C := by
  let g : C →ₐ[k] H := c
  have ha' (x : A) : c (a x) = f x := DFunLike.congr_fun ha x
  apply BialgHom.ofAlgHom a
  · apply LinearMap.ext
    intro x
    change Coalgebra.counit (R := k) (a x) = Coalgebra.counit (R := k) x
    rw [← CoalgHomClass.counit_comp_apply (R := k) c (a x), ha',
      CoalgHomClass.counit_comp_apply (R := k) f x]
  · apply LinearMap.ext
    intro x
    apply (tensorAlgHom_injective g g hc hc)
    change ((Algebra.TensorProduct.map g g).comp (Algebra.TensorProduct.map a a))
      (Coalgebra.comul (R := k) x) =
        Algebra.TensorProduct.map g g (Coalgebra.comul (R := k) (a x))
    rw [← Algebra.TensorProduct.map_comp, show g.comp a = (f : A →ₐ[k] H) from ha]
    calc
      _ = Coalgebra.comul (R := k) (f x) := CoalgHomClass.map_comp_comul_apply (R := k) f x
      _ = Coalgebra.comul (R := k) (c (a x)) := congrArg (Coalgebra.comul (R := k)) (ha' x).symm
      _ = _ := (CoalgHomClass.map_comp_comul_apply (R := k) c (a x)).symm

end Factor

private def HasUnitriangularKernel {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {Q : Subalgebra k H} (h : IsHopfSubalgebra Q) : Prop :=
    letI := h.hopfAlgebra
    let q := h.bialgHom
    letI := (hopfKernelIdeal_isHopf q).quotientHopf
    ∃ n : ℕ, Nonempty (UnitriangularHopfPresentation k (H ⧸ hopfKernelIdeal q) n)

/-- An actual quotient with a finite-type coordinate ring and a
unitriangular presentation of its identity fiber. -/
structure UnitriangularKernelQuotient (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] where
  base : Subalgebra k H
  isHopf : IsHopfSubalgebra base
  finiteType : Algebra.FiniteType k base
  unitriangular : HasUnitriangularKernel isHopf

namespace UnitriangularKernelQuotient

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]

/-- The coordinate inclusion of the quotient into the ambient Hopf algebra. -/
def projection (Q : UnitriangularKernelQuotient k H) :
    letI := Q.isHopf.hopfAlgebra
    Q.base →ₐc[k] H := Q.isHopf.bialgHom

theorem projection_injective (Q : UnitriangularKernelQuotient k H) :
    letI := Q.isHopf.hopfAlgebra
    Injective Q.projection := Subtype.val_injective

/-- A commuting square between actual quotient maps over a given group transition. -/
def HasTransition (Q : UnitriangularKernelQuotient k H) (S : UnitriangularKernelQuotient k A)
    (i : H →ₐc[k] A) : Prop :=
  letI := Q.isHopf.hopfAlgebra
  letI := S.isHopf.hopfAlgebra
  ∃ f : Q.base →ₐc[k] S.base, Injective f ∧ S.projection.comp f = i.comp Q.projection

variable [CharZero k] [IsAlgClosed k]

set_option maxHeartbeats 850000 in
/-- The generating matrix supplies an actual diagonal-block quotient. -/
theorem nonempty_of_finiteType [IsDomain H] [Algebra.FiniteType k H] :
    Nonempty (UnitriangularKernelQuotient k H) := by
  obtain ⟨n, U, hΔ, hε, hGen⟩ := exists_generatingHopfMatrix k H
  obtain ⟨_, b, P, hΔV, hεV, hUpper, hmono, hGenV, _⟩ :=
    exists_reductiveBlockDiagonalQuotient_with_matrix U hΔ hε hGen
  let V := conjugateMatrixUnit P U
  exact ⟨⟨blockDiagonalAlgebra (k := k) b V.val,
    blockDiagonalAlgebra_isHopf b V.val hΔV hUpper, blockDiagonalAlgebra_finiteType b V.val,
    ⟨n, ⟨blockDiagonalKernelUnitriangularPresentation b V hΔV hεV hUpper hmono hGenV⟩⟩⟩⟩

set_option maxHeartbeats 1300000 in
/-- Taking the joint image with the preceding quotient enforces compatibility
and keeps the new actual kernel unitriangular. -/
theorem exists_compatible_successor [IsDomain A] [Algebra.FiniteType k A]
    (Q : UnitriangularKernelQuotient k H) (i : H →ₐc[k] A) (hi : Injective i) :
    ∃ S : UnitriangularKernelQuotient k A, Q.HasTransition S i := by
  obtain ⟨D⟩ := nonempty_of_finiteType (k := k) (H := A)
  letI : Algebra.FiniteType k D.base := D.finiteType
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : HopfAlgebra k D.base := D.isHopf.hopfAlgebra
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  let a := D.projection
  let b := i.comp Q.projection
  let C := PairCoordinateImage a b
  let hC := pairCoordinateImage_isHopf a b
  letI : HopfAlgebra k C := hC.hopfAlgebra
  let c := hC.bialgHom
  let t := pairCoordinateRightBialgHom a b
  have ht : c.comp t = b := BialgHom.ext (pairCoordinateRight_val a b)
  have htInjective : Injective t := by
    intro x y he
    apply Q.projection_injective
    apply hi
    have h := congrArg c he
    exact (pairCoordinateRight_val a b x).symm.trans (h.trans (pairCoordinateRight_val a b y))
  let u := bialgHomFactorOfInjective c Subtype.val_injective (pairCoordinateLeft a b) a
    (AlgHom.ext (pairCoordinateLeft_val a b))
  have hu : (BialgHom.id k A).comp a = c.comp u :=
    BialgHom.ext fun x => (pairCoordinateLeft_val a b x).symm
  let J := A ⧸ hopfKernelIdeal a
  let L := A ⧸ hopfKernelIdeal c
  letI : HopfAlgebra k J := (hopfKernelIdeal_isHopf a).quotientHopf
  letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf c).quotientHopf
  let ψ := hopfKernelMap a c (BialgHom.id k A) u hu
  have hψ : Surjective ψ := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal c) x
    exact ⟨Ideal.Quotient.mkₐ k (hopfKernelIdeal a) y, rfl⟩
  let hFinite : Algebra.FiniteType k C := pairCoordinateImage_finiteType a b
  have hD : ∃ d, Nonempty (UnitriangularHopfPresentation k J d) := D.unitriangular
  obtain ⟨d, ⟨P⟩⟩ := hD
  have hL : ∃ d, Nonempty (UnitriangularHopfPresentation k L d) :=
    ⟨d, ⟨unitriangularPresentationOfSurjectiveHopf P ψ hψ⟩⟩
  let S : UnitriangularKernelQuotient k A :=
    ⟨C, hC, hFinite, hL⟩
  exact ⟨S, ⟨t, htInjective, ht⟩⟩

/-- Every countable injective tower has compatible actual quotients with finite
unitriangular kernels. -/
theorem exists_compatible_tower (D : ℕ → Type u)
    [∀ n, CommRing (D n)] [∀ n, IsDomain (D n)] [∀ n, HopfAlgebra k (D n)]
    [∀ n, Algebra.FiniteType k (D n)]
    (i : ∀ n, D n →ₐc[k] D (n + 1)) (hi : ∀ n, Injective (i n)) :
    ∃ Q : ∀ n, UnitriangularKernelQuotient k (D n),
      ∀ n, (Q n).HasTransition (Q (n + 1)) (i n) := by
  let Q : ∀ n, UnitriangularKernelQuotient k (D n) := Nat.rec
    (Classical.choice nonempty_of_finiteType) fun n T => (exists_compatible_successor T (i n) (hi n)).choose
  exact ⟨Q, fun n => (exists_compatible_successor (Q n) (i n) (hi n)).choose_spec⟩

end UnitriangularKernelQuotient

end

end EValuesFactorization
