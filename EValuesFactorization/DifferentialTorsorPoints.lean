import EValuesFactorization.PVConstantBaseChange
import FormalAmbientDifferentialField
import WideE.GaloisTorsor

/-! The constant group point comparing two differential torsor points. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

open WideE StrictEUnit

section PointComparison

variable {k R S H L : Type*} [Field k] [CommRing R] [CommRing S] [CommRing H] [Field L]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [HopfAlgebra k H]
  [Algebra k L] [Algebra R L] [IsScalarTower k R L]
  (T : AffineHopfTorsor k R S H) (δ : Derivation k R R) (D : Derivation k S S)
  (d : Derivation k L L)
  (hD : ∀ r, D (algebraMap R S r) = algebraMap R S (δ r))
  (hT : ∀ s, tensorDerivation D (T.coaction s) = T.coaction (D s))
  (p q : S →ₐ[R] L) (hp : ∀ s, d (p s) = p (D s)) (hq : ∀ s, d (q s) = q (D s))

include hp hq in
omit [IsScalarTower k R L] in
private theorem differential_tensorPoint (z : S ⊗[R] S) :
    d (tensorPoint p q z) = tensorPoint p q (relativeTensorDerivation δ D hD z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s t =>
    simp only [tensorPoint_tmul, relativeTensorDerivation_tmul, Derivation.leibniz,
      smul_eq_mul, map_add, hp, hq]
    rw [mul_comm (q t), add_comm]

include δ D hD hT hp hq in
/-- The difference of two differential points of a differential torsor has
derivative zero on every element of the group coordinate algebra. -/
theorem deriv_pointDifference_eq_zero (h : H) : d (T.pointDifference p q h) = 0 := by
  change d (tensorPoint p q (T.chart ((1 : S) ⊗ₜ[k] h))) = 0
  rw [differential_tensorPoint δ D d hD p q hp hq,
    affineTorsorChart_differential T δ D hD hT]
  simp only [tensorDerivation_tmul, Derivation.map_one_eq_zero, TensorProduct.zero_tmul, map_zero]

variable (hConstants : ∀ x : L, d x = 0 → ∃ c : k, algebraMap k L c = x)

include δ D hD hT hp hq hConstants

/-- Over an ambient field with exactly the given constants, the difference
of two differential torsor points factors uniquely through a constant point. -/
theorem existsUnique_constant_pointDifference :
    ∃! g : H →ₐ[k] k, (Algebra.ofId k L).comp g = T.pointDifference p q := by
  let i := Algebra.ofId k L
  let e := AlgEquiv.ofInjective i (algebraMap k L).injective
  let a := T.pointDifference p q
  let a₀ := a.codRestrict i.range (fun h =>
    hConstants (a h) (deriv_pointDifference_eq_zero T δ D d hD hT p q hp hq h))
  let g := e.symm.toAlgHom.comp a₀
  have hg : i.comp g = a := by
    apply AlgHom.ext
    intro h
    exact congrArg Subtype.val (e.apply_symm_apply (a₀ h))
  refine ⟨g, hg, fun g' hg' => ?_⟩
  apply AlgHom.ext
  intro h
  apply (algebraMap k L).injective
  exact (AlgHom.congr_fun hg' h).trans (AlgHom.congr_fun hg h).symm

/-- The second differential point is the translate of the first by a unique
point of the group over the constant field. -/
theorem existsUnique_constant_translation_between_differential_points :
    ∃! g : H →ₐ[k] k, T.actPoint p ((Algebra.ofId k L).comp g) = q := by
  obtain ⟨g, hg, hUnique⟩ := existsUnique_constant_pointDifference T δ D d hD hT p q hp hq hConstants
  have hAct : T.actPoint p ((Algebra.ofId k L).comp g) = q := by rw [hg, T.actPoint_pointDifference]
  refine ⟨g, hAct, fun g' hg' => hUnique g' ?_⟩
  apply T.actPoint_injective p
  rw [hg', T.actPoint_pointDifference]

end PointComparison

section FormalAmbient

set_option maxHeartbeats 800000

variable {k R S H : Type*} [Field k] [CharZero k] [CommRing R] [CommRing S] [CommRing H]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [HopfAlgebra k H]
variable [baseAlgebra : Algebra R (RatFunc (LaurentSeries k))]
local instance : SMul R (RatFunc (LaurentSeries k)) := baseAlgebra.toSMul
variable [IsScalarTower k R (RatFunc (LaurentSeries k))]

/-- In the manuscript's formal Laurent–log field, two differential points
over the same base point differ by a unique constant group element. -/
theorem existsUnique_constant_translation_in_formalAmbient
    (T : AffineHopfTorsor k R S H) (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ r, D (algebraMap R S r) = algebraMap R S (δ r))
    (hT : ∀ s, tensorDerivation D (T.coaction s) = T.coaction (D s))
    (N : ℕ) (hN : N ≠ 0) (p q : S →ₐ[R] RatFunc (LaurentSeries k))
    (hp : ∀ s, formalAmbientDerivation N hN (p s) = p (D s))
    (hq : ∀ s, formalAmbientDerivation N hN (q s) = q (D s)) :
    ∃! g : H →ₐ[k] k,
      T.actPoint p ((Algebra.ofId k (RatFunc (LaurentSeries k))).comp g) = q :=
  existsUnique_constant_translation_between_differential_points (L := RatFunc (LaurentSeries k))
    T δ D (formalAmbientDerivation N hN) hD hT p q hp hq
    (fun x => (formalAmbientDerivation_constants N hN x).mp)

end FormalAmbient

section ExtendedConstants

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000

variable {k C R S H : Type*} [Field k] [Field C] [CharZero C] [Algebra k C]
  [CommRing R] [CommRing S] [CommRing H]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [HopfAlgebra k H]

local notation "F" => RatFunc (LaurentSeries C)

variable [groundAlgebra : Algebra k (RatFunc (LaurentSeries C))]
  [baseAlgebra : Algebra R (RatFunc (LaurentSeries C))]
local instance : SMul k F := groundAlgebra.toSMul
local instance : SMul R F := baseAlgebra.toSMul
local instance : SMul C F := (inferInstanceAs (Algebra C F)).toSMul
variable [IsScalarTower k C (RatFunc (LaurentSeries C))]
  [IsScalarTower k R (RatFunc (LaurentSeries C))]

/-- Over a formal Laurent–log field with extended constants, two horizontal
points over the same base differ by a group point over the extended field. -/
theorem existsUnique_constant_translation_in_formalAmbient_of_algebra
    (T : AffineHopfTorsor k R S H) (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ r, D (algebraMap R S r) = algebraMap R S (δ r))
    (hT : ∀ s, tensorDerivation D (T.coaction s) = T.coaction (D s))
    (N : ℕ) (hN : N ≠ 0) (p q : S →ₐ[R] F)
    (hp : ∀ s, formalAmbientDerivation N hN (p s) = p (D s))
    (hq : ∀ s, formalAmbientDerivation N hN (q s) = q (D s)) :
    ∃! g : H →ₐ[k] C, T.actPoint p ((IsScalarTower.toAlgHom k C F).comp g) = q := by
  let d := (formalAmbientDerivation (k := C) N hN).restrictScalars k
  let i := IsScalarTower.toAlgHom k C F
  let a := T.pointDifference p q
  let e := AlgEquiv.ofInjective i (algebraMap C F).injective
  let a₀ := a.codRestrict i.range (fun h => by
    have hZero : d (a h) = 0 := deriv_pointDifference_eq_zero T δ D d hD hT p q hp hq h
    exact (formalAmbientDerivation_constants N hN (a h)).mp hZero)
  let g := e.symm.toAlgHom.comp a₀
  have hg : i.comp g = a := by
    apply AlgHom.ext
    intro h
    exact congrArg Subtype.val (e.apply_symm_apply (a₀ h))
  refine ⟨g, ?_, ?_⟩
  · change T.actPoint p (i.comp g) = q
    rw [hg, T.actPoint_pointDifference]
  · intro g' hg'
    have hg'' : i.comp g' = a := by
      apply T.actPoint_injective p
      rw [hg', T.actPoint_pointDifference]
    apply AlgHom.ext
    intro h
    apply (algebraMap C F).injective
    exact (AlgHom.congr_fun hg'' h).trans (AlgHom.congr_fun hg h).symm

end ExtendedConstants

end EValuesFactorization
