import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! A derivation extends to a fraction field by localizing its graph in
the square-zero extension of that field. -/

noncomputable section

namespace EValuesFactorization

variable {k R F : Type*} [CommRing k] [CommRing R] [Field F]
  [Algebra k R] [Algebra R F] [IsFractionRing R F]

private def fractionDerivationGraph (D : Derivation k R R) : R →+* TrivSqZeroExt F F where
  toFun a := (algebraMap R F a, algebraMap R F (D a))
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_add' a b := TrivSqZeroExt.ext (map_add _ a b) (by simp)
  map_mul' a b := TrivSqZeroExt.ext (map_mul _ a b) (by
    change algebraMap R F (D (a * b)) =
      algebraMap R F a * algebraMap R F (D b) + algebraMap R F (D a) * algebraMap R F b
    simp only [D.leibniz, smul_eq_mul, map_add, map_mul]
    rw [mul_comm (algebraMap R F b)])

private theorem fractionDerivationGraph_isUnit (D : Derivation k R R) (s : nonZeroDivisors R) :
    IsUnit (fractionDerivationGraph (F := F) D s) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units F s)

private def fractionDerivationGraphLift (D : Derivation k R R) : F →+* TrivSqZeroExt F F :=
  IsLocalization.lift (M := nonZeroDivisors R) (fractionDerivationGraph_isUnit (F := F) D)

private theorem fractionDerivationGraphLift_algebraMap (D : Derivation k R R) (a : R) :
    fractionDerivationGraphLift D (algebraMap R F a) = fractionDerivationGraph D a :=
  IsLocalization.lift_eq (fractionDerivationGraph_isUnit (F := F) D) a

private theorem fractionDerivationGraphLift_fst (D : Derivation k R R) (a : F) :
    (fractionDerivationGraphLift D a).fst = a := by
  let fst := (TrivSqZeroExt.fstHom F F F).toRingHom
  have h : fst.comp (fractionDerivationGraphLift D) = RingHom.id F := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    apply RingHom.ext
    intro r
    change (fractionDerivationGraphLift D (algebraMap R F r)).fst = algebraMap R F r
    rw [fractionDerivationGraphLift_algebraMap]
    rfl
  exact DFunLike.congr_fun h a

variable [Algebra k F] [IsScalarTower k R F]

private theorem fractionDerivationGraphLift_constant_snd (D : Derivation k R R) (a : k) :
    (fractionDerivationGraphLift D (algebraMap k F a)).snd = 0 := by
  rw [IsScalarTower.algebraMap_apply k R F, fractionDerivationGraphLift_algebraMap]
  change algebraMap R F (D (algebraMap k R a)) = 0
  rw [Derivation.map_algebraMap, map_zero]

/-- The extension of a derivation to the fraction field, obtained from the
localization map into the trivial square-zero extension. -/
def derivationFractionField (D : Derivation k R R) : Derivation k F F where
  toFun a := (fractionDerivationGraphLift D a).snd
  map_add' a b := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' a b := by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul,
      fractionDerivationGraphLift_fst, fractionDerivationGraphLift_constant_snd]
    change algebraMap k F a * (fractionDerivationGraphLift D b).snd + 0 * b = _
    simp
  map_one_eq_zero' := by
    change (fractionDerivationGraphLift D (1 : F)).snd = 0
    rw [map_one, TrivSqZeroExt.snd_one]
  leibniz' a b := by
    change (fractionDerivationGraphLift D (a * b)).snd =
      a * (fractionDerivationGraphLift D b).snd + b * (fractionDerivationGraphLift D a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, fractionDerivationGraphLift_fst, fractionDerivationGraphLift_fst]
    change a * (fractionDerivationGraphLift D b).snd + (fractionDerivationGraphLift D a).snd * b =
      a * (fractionDerivationGraphLift D b).snd + b * (fractionDerivationGraphLift D a).snd
    rw [mul_comm (fractionDerivationGraphLift D a).snd]

@[simp] theorem derivationFractionField_algebraMap (D : Derivation k R R) (a : R) :
    derivationFractionField D (algebraMap R F a) = algebraMap R F (D a) := by
  change (fractionDerivationGraphLift D (algebraMap R F a)).snd = _
  rw [fractionDerivationGraphLift_algebraMap]
  rfl

end EValuesFactorization
