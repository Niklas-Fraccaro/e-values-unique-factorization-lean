import EValuesFactorization.SL2BigCell
import Mathlib.RingTheory.TensorProduct.Basic

/-! The determinant-one coordinate ring commutes with coefficient extension. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped Polynomial TensorProduct

variable {k : Type*} [CommRing k]

private abbrev sl2PresentationBase (k : Type*) [CommRing k] :=
  Polynomial (MvPolynomial (Fin 2) k)

private abbrev sl2PresentationRhs : sl2PresentationBase k :=
  Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1 + 1)

section Coordinates

variable {T : Type*} [CommRing T] (f : k →+* T) (x y z w : T)

private def sl2LiftCoefficients : MvPolynomial (Fin 2) k →+* T :=
  MvPolynomial.eval₂Hom f (fun i => if i = 0 then y else z)

private def sl2LiftPresentationBase : sl2PresentationBase k →+* T :=
  Polynomial.eval₂RingHom (sl2LiftCoefficients f y z) x

/-- A determinant-one matrix gives a map from the coordinate algebra. -/
def sl2CoordinateLift (h : x * w - y * z = 1) : SL2CoordinateRing k →+* T :=
  linearRelationLift (Polynomial.X : sl2PresentationBase k) sl2PresentationRhs
    (sl2LiftPresentationBase f x y z) w (by
      change Polynomial.X.eval₂ (sl2LiftCoefficients f y z) x * w =
        (Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1 + 1)).eval₂
          (sl2LiftCoefficients f y z) x
      rw [Polynomial.eval₂_X, Polynomial.eval₂_C, map_add, map_mul, map_one]
      simp only [sl2LiftCoefficients, MvPolynomial.eval₂Hom_X', if_pos rfl, if_true,
        show (1 : Fin 2) ≠ 0 by decide, if_false]
      exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

variable (h : x * w - y * z = 1)

@[simp] theorem sl2CoordinateLift_constants (c : k) :
    sl2CoordinateLift f x y z w h (algebraMap k (SL2CoordinateRing k) c) = f c := by
  have hC : (algebraMap k (SL2CoordinateRing k)) c =
      algebraMap (sl2PresentationBase k) (SL2CoordinateRing k)
        (Polynomial.C (MvPolynomial.C c)) := rfl
  rw [hC, sl2CoordinateLift, linearRelationLift_algebraMap]
  change (Polynomial.C (MvPolynomial.C c)).eval₂ (sl2LiftCoefficients f y z) x = f c
  rw [Polynomial.eval₂_C, sl2LiftCoefficients, MvPolynomial.eval₂Hom_C]

@[simp] theorem sl2CoordinateLift_upperLeft :
    sl2CoordinateLift f x y z w h (sl2BigCellCoordinate k) = x := by
  change sl2CoordinateLift f x y z w h (algebraMap (sl2PresentationBase k) _ Polynomial.X) = x
  rw [sl2CoordinateLift, linearRelationLift_algebraMap]
  exact Polynomial.eval₂_X _ _

@[simp] theorem sl2CoordinateLift_upperRight :
    sl2CoordinateLift f x y z w h (sl2UpperRight k) = y := by
  change sl2CoordinateLift f x y z w h
    (algebraMap (sl2PresentationBase k) _ (Polynomial.C (MvPolynomial.X 0))) = y
  rw [sl2CoordinateLift, linearRelationLift_algebraMap]
  change (Polynomial.C (MvPolynomial.X 0)).eval₂ (sl2LiftCoefficients f y z) x = y
  simp [sl2LiftCoefficients]

@[simp] theorem sl2CoordinateLift_lowerLeft :
    sl2CoordinateLift f x y z w h (sl2LowerLeft k) = z := by
  change sl2CoordinateLift f x y z w h
    (algebraMap (sl2PresentationBase k) _ (Polynomial.C (MvPolynomial.X 1))) = z
  rw [sl2CoordinateLift, linearRelationLift_algebraMap]
  change (Polynomial.C (MvPolynomial.X 1)).eval₂ (sl2LiftCoefficients f y z) x = z
  simp [sl2LiftCoefficients, show (1 : Fin 2) ≠ 0 by decide]

@[simp] theorem sl2CoordinateLift_lowerRight :
    sl2CoordinateLift f x y z w h (sl2LowerRight k) = w :=
  linearRelationLift_variable _ _ _ _ _

/-- The base ring and the four matrix entries determine a coordinate map. -/
theorem sl2CoordinateHom_ext {p q : SL2CoordinateRing k →+* T}
    (hC : ∀ c : k, p (algebraMap k (SL2CoordinateRing k) c) =
      q (algebraMap k (SL2CoordinateRing k) c))
    (h₁ : p (sl2BigCellCoordinate k) = q (sl2BigCellCoordinate k))
    (h₂ : p (sl2UpperRight k) = q (sl2UpperRight k))
    (h₃ : p (sl2LowerLeft k) = q (sl2LowerLeft k))
    (h₄ : p (sl2LowerRight k) = q (sl2LowerRight k)) : p = q := by
  apply linearRelationHom_ext (Polynomial.X : sl2PresentationBase k) sl2PresentationRhs _ h₄
  let c := algebraMap (sl2PresentationBase k) (SL2CoordinateRing k)
  suffices he : p.comp c = q.comp c from DFunLike.congr_fun he
  apply Polynomial.ringHom_ext _ h₁
  let e := c.comp (Polynomial.C : MvPolynomial (Fin 2) k →+* sl2PresentationBase k)
  suffices he : p.comp e = q.comp e from DFunLike.congr_fun he
  apply MvPolynomial.ringHom_ext hC
  intro i
  fin_cases i
  · exact h₂
  · exact h₃

end Coordinates

section BaseChange

variable (k) (S : Type*) [CommRing S] [Algebra k S]

set_option maxHeartbeats 850000

local notation "A" => SL2CoordinateRing k
local notation "B" => SL2CoordinateRing S
local notation "T" => S ⊗[k] A

/-- The coordinate ring of the split determinant-one group commutes with
arbitrary extension of the coefficient algebra. -/
def sl2CoordinateBaseChange : T ≃ₐ[S] B := by
  let i : A →ₐ[k] B :=
    ⟨sl2CoordinateLift (algebraMap k B) (sl2BigCellCoordinate S) (sl2UpperRight S)
      (sl2LowerLeft S) (sl2LowerRight S) (sl2Coordinate_determinant S),
      sl2CoordinateLift_constants _ _ _ _ _ _⟩
  let j : A →ₐ[k] T := Algebra.TensorProduct.includeRight
  let f : T →ₐ[S] B := Algebra.TensorProduct.lift (Algebra.ofId S B) i
    (fun _ _ => Commute.all _ _)
  have hdet : j (sl2BigCellCoordinate k) * j (sl2LowerRight k) -
      j (sl2UpperRight k) * j (sl2LowerLeft k) = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, sl2Coordinate_determinant, map_one]
  let g : B →ₐ[S] T :=
    ⟨sl2CoordinateLift (algebraMap S T) (j (sl2BigCellCoordinate k)) (j (sl2UpperRight k))
      (j (sl2LowerLeft k)) (j (sl2LowerRight k)) hdet, sl2CoordinateLift_constants _ _ _ _ _ _⟩
  have hf (u : A) : f (j u) = i u := by
    change f ((1 : S) ⊗ₜ[k] u) = i u
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  have hright : (g.restrictScalars k).comp i = j := by
    apply AlgHom.coe_ringHom_injective
    apply sl2CoordinateHom_ext
    · intro c
      change g (i (algebraMap k A c)) = j (algebraMap k A c)
      rw [i.commutes, j.commutes, IsScalarTower.algebraMap_apply k S B, g.commutes,
        IsScalarTower.algebraMap_apply k S T]
    · change g (i (sl2BigCellCoordinate k)) = j (sl2BigCellCoordinate k)
      simp only [i, g, AlgHom.coe_mk, RingHom.coe_coe, sl2CoordinateLift_upperLeft]
    · change g (i (sl2UpperRight k)) = j (sl2UpperRight k)
      simp only [i, g, AlgHom.coe_mk, RingHom.coe_coe, sl2CoordinateLift_upperRight]
    · change g (i (sl2LowerLeft k)) = j (sl2LowerLeft k)
      simp only [i, g, AlgHom.coe_mk, RingHom.coe_coe, sl2CoordinateLift_lowerLeft]
    · change g (i (sl2LowerRight k)) = j (sl2LowerRight k)
      simp only [i, g, AlgHom.coe_mk, RingHom.coe_coe, sl2CoordinateLift_lowerRight]
  apply AlgEquiv.ofAlgHom f g
  · apply AlgHom.coe_ringHom_injective
    apply sl2CoordinateHom_ext
    · exact (f.comp g).commutes
    · change f (g (sl2BigCellCoordinate S)) = sl2BigCellCoordinate S
      simp only [g, AlgHom.coe_mk, RingHom.coe_coe, sl2CoordinateLift_upperLeft, hf, i]
    · change f (g (sl2UpperRight S)) = sl2UpperRight S
      simp only [g, AlgHom.coe_mk, RingHom.coe_coe, sl2CoordinateLift_upperRight, hf, i]
    · change f (g (sl2LowerLeft S)) = sl2LowerLeft S
      simp only [g, AlgHom.coe_mk, RingHom.coe_coe, sl2CoordinateLift_lowerLeft, hf, i]
    · change f (g (sl2LowerRight S)) = sl2LowerRight S
      simp only [g, AlgHom.coe_mk, RingHom.coe_coe, sl2CoordinateLift_lowerRight, hf, i]
  · apply Algebra.TensorProduct.ext'
    intro s u
    rw [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_mul, Algebra.ofId_apply, g.commutes,
      show g (i u) = j u from DFunLike.congr_fun hright u]
    have hs : algebraMap S T s = s ⊗ₜ[k] (1 : A) := rfl
    have hu : j u = (1 : S) ⊗ₜ[k] u := rfl
    rw [hs, hu, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Projection to the original coefficient factor is the actual inclusion. -/
theorem sl2CoordinateBaseChange_tmul_one (s : S) :
    sl2CoordinateBaseChange k S (s ⊗ₜ[k] (1 : A)) = algebraMap S B s :=
  (sl2CoordinateBaseChange k S).commutes s

/-- Extending a determinant-one factor to any domain preserves integrality. -/
theorem sl2TensorBaseChange_isDomain [IsDomain S] : IsDomain T := by
  letI := sl2CoordinateRing_isDomain S
  let e := sl2CoordinateBaseChange k S
  exact Function.Injective.isDomain e.toRingHom e.injective

/-- Adjoining a determinant-one product factor preserves factoriality over
a noetherian factorial domain. -/
theorem sl2TensorBaseChange_uniqueFactorizationMonoid [IsDomain S] [IsNoetherianRing S]
    [UniqueFactorizationMonoid S] :
    letI := sl2TensorBaseChange_isDomain k S
    UniqueFactorizationMonoid T := by
  letI := sl2TensorBaseChange_isDomain k S
  letI := sl2CoordinateRing_isDomain S
  exact (sl2CoordinateBaseChange k S).symm.toMulEquiv.uniqueFactorizationMonoid
    (sl2CoordinateRing_uniqueFactorizationMonoid S)

end BaseChange

end

end EValuesFactorization
