import EValuesFactorization.GeometricStageFactorial
import EValuesFactorization.LinearRelationLocalization
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The split determinant-one group in rank one has a principal big cell
and an integral boundary. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped Polynomial nonZeroDivisors

variable (F : Type*) [CommRing F]

local notation "P" => MvPolynomial (Fin 2) F
local notation "R" => Polynomial P

private abbrev sl2RightSide : R :=
  Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1 + 1)

/-- The coordinate ring of the split group `SL₂`, in the presentation
`a d - b c = 1`. -/
abbrev SL2CoordinateRing :=
  LinearRelationAlgebra (Polynomial.X : R) (sl2RightSide F)

local notation "A" => SL2CoordinateRing F
local notation "u" => (algebraMap R A)

/-- The upper-left matrix entry, whose nonvanishing defines the big cell. -/
abbrev sl2BigCellCoordinate : A := u Polynomial.X

/-- The upper-right entry of the universal determinant-one matrix. -/
abbrev sl2UpperRight : A := u (Polynomial.C (MvPolynomial.X 0))

/-- The lower-left entry of the universal determinant-one matrix. -/
abbrev sl2LowerLeft : A := u (Polynomial.C (MvPolynomial.X 1))

/-- The lower-right entry of the universal determinant-one matrix. -/
abbrev sl2LowerRight : A := linearRelationVariable (Polynomial.X : R) (sl2RightSide F)

theorem sl2Coordinate_determinant :
    sl2BigCellCoordinate F * sl2LowerRight F - sl2UpperRight F * sl2LowerLeft F = 1 := by
  have h := linearRelation_eq (Polynomial.X : R) (sl2RightSide F)
  change sl2BigCellCoordinate F * sl2LowerRight F =
    u (Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1 + 1)) at h
  rw [h]
  simp only [map_add, map_mul, map_one, sl2UpperRight, sl2LowerLeft, add_sub_cancel_left]

theorem sl2CoordinateRing_isDomain [IsDomain F] : IsDomain A := by
  apply isDomain_linearRelationAlgebra_of_prime _ _ Polynomial.prime_X
  intro hd
  obtain ⟨p, hp⟩ := hd
  have h : (MvPolynomial.X 0 * MvPolynomial.X 1 + 1 : P) = 0 := by
    have h := congrArg (fun z : R => z.eval (0 : P)) hp
    simpa [sl2RightSide] using h
  have hz := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : F))) h
  simp at hz

/-- In the big cell, (d=(bc+1)/a), so the remaining entries are independent
polynomial coordinates with (a) inverted. -/
def sl2BigCellEquiv :
    Localization.Away (sl2BigCellCoordinate F) ≃+* Localization.Away (Polynomial.X : R) :=
  linearRelationAwayEquiv (Polynomial.X : R) (sl2RightSide F) _ _

local notation "a" => sl2BigCellCoordinate F
local notation "b" => sl2UpperRight F
local notation "c" => sl2LowerLeft F
local notation "d" => sl2LowerRight F
local notation "I" => Ideal.span ({a} : Set A)
local notation "Q" => A ⧸ I
local notation "π" => Ideal.Quotient.mk (I : Ideal A)
local notation "B" => Polynomial F
local notation "L" => Localization.Away (Polynomial.X : B)
local notation "T" => Polynomial L

private theorem sl2Boundary_zero : π a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem sl2Boundary_mul : π b * π c = -1 := by
  have h := congrArg π (sl2Coordinate_determinant F)
  rw [map_sub, map_mul, sl2Boundary_zero, zero_mul, zero_sub, map_one] at h
  exact neg_eq_iff_eq_neg.mp h

private def sl2BoundaryCoordinates : P →+* T :=
  MvPolynomial.eval₂Hom (algebraMap F T) (fun i =>
    if i = 0 then Polynomial.C (algebraMap B L Polynomial.X)
    else Polynomial.C (-IsLocalization.Away.invSelf (S := L) (Polynomial.X : B)))

private def sl2BoundaryBaseMap : R →+* T :=
  Polynomial.eval₂RingHom (sl2BoundaryCoordinates F) 0

private theorem sl2BoundaryBaseMap_a :
    sl2BoundaryBaseMap F Polynomial.X = 0 :=
  Polynomial.eval₂_X _ _

private theorem sl2BoundaryBaseMap_rhs :
    sl2BoundaryBaseMap F (sl2RightSide F) = 0 := by
  change (Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1 + 1 : P)).eval₂
    (sl2BoundaryCoordinates F) 0 = 0
  rw [Polynomial.eval₂_C, map_add, map_mul, map_one]
  simp only [sl2BoundaryCoordinates, MvPolynomial.eval₂Hom_X', if_pos rfl, if_true,
    show (1 : Fin 2) ≠ 0 by decide, if_false, map_neg]
  let x : L := algebraMap B L Polynomial.X
  let y : L := IsLocalization.Away.invSelf (S := L) (Polynomial.X : B)
  have hxy : x * -y = -1 := by
    rw [mul_neg]
    exact congrArg Neg.neg (IsLocalization.Away.mul_invSelf (S := L) (Polynomial.X : B))
  change (Polynomial.C x * -Polynomial.C y + 1 : T) = 0
  rw [← Polynomial.C_neg, ← Polynomial.C_mul, hxy, Polynomial.C_neg, Polynomial.C_1, neg_add_cancel]

private def sl2BoundaryForward : Q →+* T :=
  let g := linearRelationLift (Polynomial.X : R) (sl2RightSide F) (sl2BoundaryBaseMap F)
    Polynomial.X (by rw [sl2BoundaryBaseMap_a, sl2BoundaryBaseMap_rhs, zero_mul])
  Ideal.Quotient.lift I g (by
    change I ≤ RingHom.ker g
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    rw [linearRelationLift_algebraMap]
    exact sl2BoundaryBaseMap_a F)

private theorem sl2BoundaryForward_base (p : P) :
    sl2BoundaryForward F (π (u (Polynomial.C p))) = sl2BoundaryCoordinates F p := by
  unfold sl2BoundaryForward
  rw [Ideal.Quotient.lift_mk, linearRelationLift_algebraMap]
  exact Polynomial.eval₂_C _ _

private theorem sl2BoundaryForward_b :
    sl2BoundaryForward F (π b) = Polynomial.C (algebraMap B L Polynomial.X) := by
  rw [show b = u (Polynomial.C (MvPolynomial.X 0)) from rfl, sl2BoundaryForward_base]
  simp [sl2BoundaryCoordinates]

private theorem sl2BoundaryForward_c :
    sl2BoundaryForward F (π c) =
      Polynomial.C (-IsLocalization.Away.invSelf (S := L) (Polynomial.X : B)) := by
  rw [show c = u (Polynomial.C (MvPolynomial.X 1)) from rfl, sl2BoundaryForward_base]
  simp [sl2BoundaryCoordinates, show (1 : Fin 2) ≠ 0 by decide]

private theorem sl2BoundaryForward_d : sl2BoundaryForward F (π d) = Polynomial.X :=
  Polynomial.eval₂_X _ _

private def sl2BoundaryConstants : F →+* Q :=
  RingHom.comp π (RingHom.comp u (RingHom.comp Polynomial.C MvPolynomial.C))

private def sl2BoundaryBMap : B →+* Q :=
  Polynomial.eval₂RingHom (sl2BoundaryConstants F) (π b)

private theorem sl2BoundaryBMap_C (z : F) :
    sl2BoundaryBMap F (Polynomial.C z) = sl2BoundaryConstants F z :=
  Polynomial.eval₂_C _ _

private theorem sl2BoundaryBMap_X : sl2BoundaryBMap F Polynomial.X = π b :=
  Polynomial.eval₂_X _ _

private theorem sl2BoundaryBMap_unit : IsUnit (sl2BoundaryBMap F Polynomial.X) := by
  rw [sl2BoundaryBMap_X]
  refine isUnit_iff_exists_inv.mpr ⟨-π c, ?_⟩
  rw [mul_neg, sl2Boundary_mul, neg_neg]

private def sl2BoundaryBLocalMap : L →+* Q :=
  IsLocalization.Away.lift (Polynomial.X : B) (sl2BoundaryBMap_unit F)

private def sl2BoundaryBackward : T →+* Q :=
  Polynomial.eval₂RingHom (sl2BoundaryBLocalMap F) (π d)

private theorem sl2BoundaryBackward_C (z : L) :
    sl2BoundaryBackward F (Polynomial.C z) = sl2BoundaryBLocalMap F z :=
  Polynomial.eval₂_C _ _

private theorem sl2BoundaryBackward_b :
    sl2BoundaryBackward F (Polynomial.C (algebraMap B L Polynomial.X)) = π b := by
  rw [sl2BoundaryBackward_C, sl2BoundaryBLocalMap, IsLocalization.Away.lift_eq]
  exact Polynomial.eval₂_X _ _

private theorem sl2BoundaryBackward_c :
    sl2BoundaryBackward F (Polynomial.C (-IsLocalization.Away.invSelf (S := L) (Polynomial.X : B))) =
      π c := by
  have hb := sl2BoundaryBMap_unit F
  rw [sl2BoundaryBMap_X] at hb
  apply hb.mul_right_inj.mp
  calc
    π b * sl2BoundaryBackward F (Polynomial.C (-IsLocalization.Away.invSelf (S := L) (Polynomial.X : B))) =
      sl2BoundaryBackward F (Polynomial.C (-(algebraMap B L Polynomial.X *
        IsLocalization.Away.invSelf (S := L) (Polynomial.X : B)))) := by
      rw [← sl2BoundaryBackward_b F, ← map_mul, ← map_mul, mul_neg]
    _ = _ := by
      rw [IsLocalization.Away.mul_invSelf, map_neg, map_one, map_neg, map_one, sl2Boundary_mul]

private theorem sl2BoundaryBackward_d : sl2BoundaryBackward F Polynomial.X = π d :=
  Polynomial.eval₂_X _ _

private theorem sl2BoundaryForward_constants (z : F) :
    sl2BoundaryForward F (sl2BoundaryConstants F z) = algebraMap F T z := by
  change sl2BoundaryForward F (π (u (Polynomial.C (MvPolynomial.C z)))) = _
  rw [sl2BoundaryForward_base, sl2BoundaryCoordinates, MvPolynomial.eval₂Hom_C]

private theorem sl2BoundaryBackward_constants (z : F) :
    sl2BoundaryBackward F (algebraMap F T z) = sl2BoundaryConstants F z := by
  change sl2BoundaryBackward F (Polynomial.C (algebraMap B L (Polynomial.C z))) = _
  rw [sl2BoundaryBackward_C, sl2BoundaryBLocalMap, IsLocalization.Away.lift_eq]
  exact Polynomial.eval₂_C _ _

/-- The boundary (a=0) has Laurent coordinate (b) and free coordinate (d).
The relation forces (c=-1/b). -/
def sl2BoundaryEquiv : Q ≃+* T := by
  let f := sl2BoundaryForward F
  let g := sl2BoundaryBackward F
  apply RingEquiv.ofRingHom f g
  · apply Polynomial.ringHom_ext _ (by
      change f (g Polynomial.X) = Polynomial.X
      rw [sl2BoundaryBackward_d, sl2BoundaryForward_d])
    suffices h : f.comp (sl2BoundaryBLocalMap F) = Polynomial.C by
      intro z
      change f (g (Polynomial.C z)) = Polynomial.C z
      rw [sl2BoundaryBackward_C]
      exact DFunLike.congr_fun h z
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : B))
    apply Polynomial.ringHom_ext
    · intro z
      change f (sl2BoundaryBLocalMap F (algebraMap B L (Polynomial.C z))) =
        Polynomial.C (algebraMap B L (Polynomial.C z))
      rw [sl2BoundaryBLocalMap, IsLocalization.Away.lift_eq, sl2BoundaryBMap_C]
      change f (sl2BoundaryConstants F z) = algebraMap F T z
      exact sl2BoundaryForward_constants F z
    · change f (sl2BoundaryBLocalMap F (algebraMap B L Polynomial.X)) =
        Polynomial.C (algebraMap B L Polynomial.X)
      rw [sl2BoundaryBLocalMap, IsLocalization.Away.lift_eq, sl2BoundaryBMap_X]
      exact sl2BoundaryForward_b F
  · have h : (g.comp f).comp π = π := by
      apply linearRelationHom_ext (Polynomial.X : R) (sl2RightSide F)
      · suffices hb : (g.comp f).comp (RingHom.comp π u) = RingHom.comp π u from
          DFunLike.congr_fun hb
        apply Polynomial.ringHom_ext
        · suffices hh : (g.comp f).comp ((RingHom.comp π u).comp Polynomial.C) =
              (RingHom.comp π u).comp Polynomial.C from DFunLike.congr_fun hh
          apply MvPolynomial.ringHom_ext
          · intro z
            change g (f (sl2BoundaryConstants F z)) = sl2BoundaryConstants F z
            rw [sl2BoundaryForward_constants, sl2BoundaryBackward_constants]
          · intro i
            fin_cases i
            · change g (f (π b)) = π b
              rw [sl2BoundaryForward_b, sl2BoundaryBackward_b]
            · change g (f (π c)) = π c
              rw [sl2BoundaryForward_c, sl2BoundaryBackward_c]
        · change g (f (π a)) = π a
          rw [sl2Boundary_zero, map_zero, map_zero]
      · change g (f (π d)) = π d
        rw [sl2BoundaryForward_d, sl2BoundaryBackward_d]
    apply RingHom.ext
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h z

/-- The big-cell boundary in the rank-one determinant-one coordinate ring is prime. -/
theorem sl2BigCellCoordinate_prime [IsDomain F] : Prime a := by
  letI : IsDomain A := sl2CoordinateRing_isDomain F
  have ha : a ≠ 0 := by
    let f := linearRelationLift (Polynomial.X : R) (sl2RightSide F)
      (Polynomial.evalRingHom (1 : P)) (MvPolynomial.X 0 * MvPolynomial.X 1 + 1 : P)
      (by simp [sl2RightSide])
    intro h
    have h' := congrArg f h
    have hf : f a = 1 := by
      rw [show f a = (Polynomial.X : R).eval 1 from linearRelationLift_algebraMap _ _ _ _ _ _]
      simp
    rw [hf, map_zero] at h'
    exact one_ne_zero h'
  letI : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers (Polynomial.X : B)) B
    (by rintro _ ⟨n, rfl⟩; exact pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero) n)
  letI : IsDomain Q := Function.Injective.isDomain (sl2BoundaryEquiv F).toRingHom
    (sl2BoundaryEquiv F).injective
  exact (Ideal.span_singleton_prime ha).mp ((Ideal.Quotient.isDomain_iff_prime I).mp inferInstance)

/-- Nagata's criterion applied to the explicit big cell gives factoriality in
rank one, over every coefficient field. -/
theorem sl2CoordinateRing_uniqueFactorizationMonoid [IsDomain F] [UniqueFactorizationMonoid F]
    [IsNoetherianRing F] :
    letI : IsDomain A := sl2CoordinateRing_isDomain F
    UniqueFactorizationMonoid A := by
  letI : IsDomain A := sl2CoordinateRing_isDomain F
  let U := Localization.Away a
  let V := Localization.Away (Polynomial.X : R)
  have hV : Submonoid.powers (Polynomial.X : R) ≤ R⁰ := by
    rintro _ ⟨n, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero) n
  letI : IsDomain V := IsLocalization.isDomain_of_le_nonZeroDivisors _ hV
  letI : UniqueFactorizationMonoid V :=
    uniqueFactorizationMonoid_of_isLocalization (Submonoid.powers (Polynomial.X : R))
  letI : IsDomain U := Function.Injective.isDomain (sl2BigCellEquiv F).toRingHom
    (sl2BigCellEquiv F).injective
  letI : UniqueFactorizationMonoid U :=
    (sl2BigCellEquiv F).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  apply uniqueFactorizationMonoid_of_localization_primeBoundary (S := U)
    (Submonoid.powers a) ({a} : Set A)
  · intro p hp
    rw [Set.mem_singleton_iff.mp hp]
    exact sl2BigCellCoordinate_prime F
  · rintro _ ⟨n, rfl⟩
    exact pow_mem (Submonoid.subset_closure (Set.mem_singleton a)) n

end

end EValuesFactorization
