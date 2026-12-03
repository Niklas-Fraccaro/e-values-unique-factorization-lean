import EValuesFactorization.CentralKummerDifferential
import EValuesFactorization.FiniteCoverKernelCentral
import WideE.KummerCoordinates

/-! Endomorphisms of a central Kummer product over its marked lower product. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial
open scoped TensorProduct

universe u

variable {k J H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing J] [CommRing H] [HopfAlgebra k J] [HopfAlgebra k H] [IsDomain H]

local notation "R" => LaurentPolynomial k
local notation "S" => R ⊗[k] H
local notation "L" => (Algebra.TensorProduct.includeLeft : R →ₐ[k] S)
local notation "P" => (Algebra.TensorProduct.includeRight : H →ₐ[k] S)

set_option maxHeartbeats 1300000 in
/-- Over the lower product, an endomorphism scales the Kummer coordinate by
a constant root of unity and translates the connected factor by a constant
point of the original finite central kernel. -/
theorem exists_centralKummerProduct_endomorphism_components (j : J →ₐc[k] H)
    (hFinite : (j : J →ₐ[k] H).toRingHom.Finite) {e : ℕ} (he : 0 < e)
    (α : S →ₐ[k] S)
    (hα : α.comp (Algebra.TensorProduct.map (kummerAlgHom k e) (j : J →ₐ[k] H)) =
      Algebra.TensorProduct.map (kummerAlgHom k e) (j : J →ₐ[k] H)) :
    ∃ (c : k) (p : H →ₐ[k] k),
      c ^ e = 1 ∧ hopfPointPrecompose j p = hopfPointOne ∧
      α (L (T 1)) = algebraMap k S c * L (T 1) ∧
      α.comp P = hopfPointMul P ((Algebra.ofId k S).comp p) := by
  letI : IsDomain S := centralKummerProduct_isDomain H
  letI : IrreducibleSpace (PrimeSpectrum S) := PrimeSpectrum.irreducibleSpace («R» := S)
  letI : PreconnectedSpace (PrimeSpectrum S) := PreirreducibleSpace.preconnectedSpace (PrimeSpectrum S)
  letI : NeZero e := ⟨he.ne'⟩
  let x := L (T 1)
  let y := L (T (-1))
  have hxy : x * y = 1 := by
    change L (T 1) * L (T (-1)) = 1
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  have hPower : α (x ^ e) = x ^ e := by
    have h := AlgHom.congr_fun hα ((T 1 : R) ⊗ₜ[k] (1 : J))
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one, kummerAlgHom_apply, kummer_T, mul_one] at h
    have hx : x ^ e = L (T (e : ℤ)) := by
      rw [← map_pow, T_pow, mul_one]
    rw [hx]
    exact h
  have hRoot : (α x * y) ^ e = 1 := by
    rw [mul_pow, ← map_pow, hPower, ← mul_pow, hxy, one_pow]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k e
  obtain ⟨n, -, hn⟩ := (hζ.map_of_injective (algebraMap k S).injective).eq_pow_of_pow_eq_one hRoot
  have hs : α x = algebraMap k S (ζ ^ n) * x := by
    calc
      α x = (α x * y) * x := by
        rw [mul_assoc, mul_comm y x, hxy, mul_one]
      _ = algebraMap k S (ζ ^ n) * x := by rw [map_pow, hn]
  letI : Group (H →ₐ[k] S) := hopfPointGroup
  letI : Group (J →ₐ[k] S) := hopfPointGroup
  let r := hopfPointPrecompose (A := S) j
  let b := P⁻¹ * α.comp P
  have hRight : r (α.comp P) = r P := by
    apply AlgHom.ext
    intro a
    have h := AlgHom.congr_fun hα ((1 : R) ⊗ₜ[k] a)
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one] at h
    exact h
  have hb : r b = 1 := by
    change r (P⁻¹ * α.comp P) = 1
    rw [map_mul, map_inv, hRight, inv_mul_cancel]
  obtain ⟨p, hp, hp₀⟩ :=
    exists_constant_coverKernelPoint_of_kernelEtale j (coverKernel_etale_of_finite j hFinite) b hb
  have hαP : α.comp P = hopfPointMul P ((Algebra.ofId k S).comp p) := by
    change α.comp P = P * (Algebra.ofId k S).comp p
    rw [← hp₀]
    change α.comp P = P * (P⁻¹ * α.comp P)
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  exact ⟨ζ ^ n, p, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], hp, hs, hαP⟩

set_option maxHeartbeats 1300000 in
/-- In the actual product coordinates the finite refinement and central
translations commute, so any two endomorphisms over the lower ring commute. -/
theorem centralKummerProduct_endomorphisms_commute (j : J →ₐc[k] H)
    (hFinite : (j : J →ₐ[k] H).toRingHom.Finite) {e : ℕ} (he : 0 < e)
    (α β : S →ₐ[k] S)
    (hα : α.comp (Algebra.TensorProduct.map (kummerAlgHom k e) (j : J →ₐ[k] H)) =
      Algebra.TensorProduct.map (kummerAlgHom k e) (j : J →ₐ[k] H))
    (hβ : β.comp (Algebra.TensorProduct.map (kummerAlgHom k e) (j : J →ₐ[k] H)) =
      Algebra.TensorProduct.map (kummerAlgHom k e) (j : J →ₐ[k] H)) :
    α.comp β = β.comp α := by
  obtain ⟨a, p, -, hp, hαL, hαP⟩ := exists_centralKummerProduct_endomorphism_components j hFinite he α hα
  obtain ⟨b, q, -, -, hβL, hβP⟩ := exists_centralKummerProduct_endomorphism_components j hFinite he β hβ
  apply Algebra.TensorProduct.ext
  · apply laurentAlgHom_ext
    change α (β (L (T 1))) = β (α (L (T 1)))
    rw [hβL, hαL, map_mul, map_mul, α.commutes, β.commutes, hαL, hβL]
    ac_rfl
  · change (α.comp β).comp P = (β.comp α).comp P
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hαP, hβP,
      hopfPointMul_postcompose, hopfPointMul_postcompose, hαP, hβP]
    have hαq : α.comp ((Algebra.ofId k S).comp q) = (Algebra.ofId k S).comp q :=
      AlgHom.ext fun x => α.commutes (q x)
    have hβp : β.comp ((Algebra.ofId k S).comp p) = (Algebra.ofId k S).comp p :=
      AlgHom.ext fun x => β.commutes (p x)
    rw [hαq, hβp, hopfPointMul_assoc, hopfPointMul_assoc,
      constantCoverKernelPoint_commutes_of_finite j hFinite p hp ((Algebra.ofId k S).comp q)]

end EValuesFactorization
