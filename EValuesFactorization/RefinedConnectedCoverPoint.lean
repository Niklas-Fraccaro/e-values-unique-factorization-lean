import EValuesFactorization.CentralProductCoaction
import EValuesFactorization.FormalCoverDifferential
import EValuesFactorization.IntegralDominantMap

/-! Extending the same horizontal cover point to the common Kummer base. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE LaurentPolynomial
open scoped TensorProduct

attribute [local instance 2000] Algebra.toModule

variable {k H F : Type} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [IsDomain H]
  [CommRing F] [Algebra k F]

local notation "R" => LaurentPolynomial k
local notation "S" => R ⊗[k] H
local notation "Sᵣ" r:max => KummerExtension k r ⊗[k] H
local notation "L" => (Algebra.TensorProduct.includeLeft : R →ₐ[k] S)
local notation "P" => (Algebra.TensorProduct.includeRight : H →ₐ[k] S)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- Once the selected point has the marked Kummer coordinate, its
extension to the prescribed common refinement remains injective and
horizontal. The connected group and its coaction stay literal. -/
theorem exists_refinedConnectedCoverPoint
    {r : ℕ} (hr : 0 < r) (D : Derivation k S S) (d : Derivation k F F)
    (p : S →ₐ[k] F) (hp : Function.Injective p)
    (hpD : ∀ a, d (p a) = p (D a))
    (hCo : ∀ a, tensorDerivation D (productConstantCoaction k R H a) =
      productConstantCoaction k R H (D a))
    (g : R →ₐ[k] F) (hMark : g (kummerAlgHom k r (T 1)) = p (L (T 1))) :
    let f : S →ₐ[k] Sᵣ r := Algebra.TensorProduct.map (kummerAlgHom k r) (AlgHom.id k H)
    ∃ (D' : Derivation k (Sᵣ r) (Sᵣ r)) (p' : Sᵣ r →ₐ[k] F),
      Function.Injective p' ∧ p'.comp f = p ∧
      p'.comp (Algebra.TensorProduct.includeLeft : KummerExtension k r →ₐ[k] Sᵣ r) = g ∧
      (∀ a, D' (f a) = f (D a)) ∧ (∀ b, d (p' b) = p' (D' b)) ∧
      ∀ b, tensorDerivation D' (productConstantCoaction k (KummerExtension k r) H b) =
        productConstantCoaction k (KummerExtension k r) H (D' b) := by
  intro f
  let K := KummerExtension k r
  let e : R →ₐ[k] K := kummerAlgHom k r
  have hg : g.comp e = p.comp L := laurentAlgHom_ext hMark
  let p' : Sᵣ r →ₐ[k] F := Algebra.TensorProduct.lift g (p.comp P) (fun _ _ => Commute.all _ _)
  have hCompat : p'.comp f = p := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change p' (e a ⊗ₜ[k] b) = p (a ⊗ₜ[k] b)
    rw [Algebra.TensorProduct.lift_tmul]
    have h := AlgHom.congr_fun hg a
    change g (e a) = p (a ⊗ₜ[k] (1 : H)) at h
    change g (e a) * p ((1 : R) ⊗ₜ[k] b) = p (a ⊗ₜ[k] b)
    rw [h, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hBase : p'.comp (Algebra.TensorProduct.includeLeft : K →ₐ[k] Sᵣ r) = g := by
    apply AlgHom.ext
    intro a
    change p' (a ⊗ₜ[k] (1 : H)) = g a
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one] <;> rfl
  letI : Algebra S (Sᵣ r) := f.toAlgebra
  letI : Module S (Sᵣ r) := Algebra.toModule
  letI : IsScalarTower k S (Sᵣ r) := IsScalarTower.of_algHom f
  letI : Module.Finite R K := KummerExtension.finite k r hr
  letI : Algebra.Etale R K := KummerExtension.etale k r hr
  obtain ⟨hFin, hEtale⟩ := tensorLeft_finiteEtale (K := k) (A := R) (B := K) (C := H)
  letI : Module.Finite S (Sᵣ r) := hFin
  letI : Algebra.Etale S (Sᵣ r) := hEtale
  letI : Algebra.IsIntegral S (Sᵣ r) := Algebra.IsIntegral.of_finite S (Sᵣ r)
  letI : IsDomain (Sᵣ r) := centralKummerProduct_isDomain H
  have hComp : p'.toRingHom.comp (algebraMap S (Sᵣ r)) = p.toRingHom :=
    congrArg AlgHom.toRingHom hCompat
  have hp' : Function.Injective p' := by
    apply ringHom_injective_of_integral_of_base_injective (A := S) («S» := Sᵣ r) («L» := F) p'.toRingHom
    rw [hComp]
    exact hp
  obtain ⟨D', hD', _⟩ := existsUnique_derivationOverConstants_of_formallyEtale («S» := Sᵣ r) D
  have hD (a : S) : D' (f a) = f (D a) := hD' a
  have hPD : ∀ b, d (p' b) = p' (D' b) :=
    commutes_derivation_of_unramified_extension («R» := S) («S» := Sᵣ r) (E := F)
      D D' d p.toRingHom p'.toRingHom hComp hD' hpD
  refine ⟨D', p', hp', hCompat, hBase, hD, hPD, ?_⟩
  exact differential_coverCoaction_of_equivariant_unramified_lift
    (productConstantCoaction k R H) (productConstantCoaction k K H) (AlgHom.id k H)
    D D' hD hCo (productConstantCoaction_natural e (BialgHom.id k H))

end EValuesFactorization
