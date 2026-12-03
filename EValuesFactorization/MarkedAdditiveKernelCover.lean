import EValuesFactorization.CoverBaseChangeEquivalence
import EValuesFactorization.PolynomialTensorRight
import WideE.ScalarKernelTorsor

/-! The kernel torsor over the given logarithm, written over the polynomial base. -/

noncomputable section

namespace EValuesFactorization

open WideE StrictEUnit
open scoped TensorProduct Polynomial

variable (k B : Type*) [CommRing k] [CommRing B] [Algebra k B]

/-- Tensor extension of the additive coordinate gives the polynomial ring
over the coefficient base. -/
def coverPolynomialBaseEquiv : B ⊗[k] Polynomial k ≃ₐ[k] Polynomial B :=
  ((polynomialTensorRightEquiv (R := k) (A := B) (B := k)).trans
    (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid k B B))).restrictScalars k

theorem coverPolynomialBaseEquiv_tmul_one (b : B) :
    coverPolynomialBaseEquiv k B (b ⊗ₜ[k] (1 : Polynomial k)) = Polynomial.C b := by
  change ((polynomialTensorRightEquiv (b ⊗ₜ[k] Polynomial.C (1 : k))).map
    (Algebra.TensorProduct.rid k B B).toRingHom) = Polynomial.C b
  rw [polynomialTensorRightEquiv_tmul_C, Polynomial.map_C]
  change Polynomial.C ((Algebra.TensorProduct.rid k B B) (b ⊗ₜ[k] (1 : k))) = Polynomial.C b
  rw [Algebra.TensorProduct.rid_tmul, one_smul]

theorem coverPolynomialBaseEquiv_one_tmul_X :
    coverPolynomialBaseEquiv k B ((1 : B) ⊗ₜ[k] (Polynomial.X : Polynomial k)) = Polynomial.X := by
  change ((polynomialTensorRightEquiv ((1 : B) ⊗ₜ[k] (Polynomial.X : Polynomial k))).map
    (Algebra.TensorProduct.rid k B B).toRingHom) = Polynomial.X
  rw [polynomialTensorRightEquiv_one_tmul_X, Polynomial.map_X]

private theorem coverPolynomialTensorGroundTower
    (k L Q S : Type*) [CommRing k] [CommRing L] [CommRing Q] [CommRing S]
    [Algebra k Q] [Algebra L Q] [Algebra L S] [SMulCommClass L k Q] :
    letI : Algebra k (Q ⊗[L] S) := Algebra.TensorProduct.leftAlgebra (R := L) (S := k) (A := Q) (B := S)
    IsScalarTower k Q (Q ⊗[L] S) := by
  letI : Algebra k (Q ⊗[L] S) := Algebra.TensorProduct.leftAlgebra (R := L) (S := k) (A := Q) (B := S)
  refine ⟨fun a b z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => simp only [smul_zero]
  | add z w hz hw => simp only [smul_add, hz, hw]
  | tmul q s => simp only [TensorProduct.smul_tmul', smul_assoc]

section Torsor

variable {k B S H J : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H] [CommRing J]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S]
  [HopfAlgebra k H] [HopfAlgebra k J]

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The kernel torsor over a marked logarithm uses the literal polynomial
base and preserves both the chosen logarithm and the coaction. -/
theorem exists_additiveKernelCover_at_markedLog
    (X : AffineHopfTorsor k B S H) (χ : Polynomial k →ₐ[k] H)
    (hχ : letI : Algebra (Polynomial k) H := χ.toRingHom.toAlgebra
      Module.FaithfullyFlat (Polynomial k) H)
    (π : H →ₐc[k] J) (hπ : Function.Surjective π)
    (hker : RingHom.ker (π : H →ₐ[k] J) = Ideal.span {χ Polynomial.X})
    (s : S) (hs : X.coaction s = s ⊗ₜ[k] (1 : H) + (1 : S) ⊗ₜ[k] χ Polynomial.X) :
    let L := B ⊗[k] Polynomial k
    let Q := Polynomial B
    let f := kernelScalarBaseMap (B := B) (Polynomial.aeval s : Polynomial k →ₐ[k] S)
    letI : Algebra L S := f.toRingHom.toAlgebra
    letI : IsScalarTower k L S := IsScalarTower.of_algHom (f.restrictScalars k)
    let e := coverPolynomialBaseEquiv k B
    letI : Algebra L Q := e.toRingHom.toAlgebra
    letI : IsScalarTower k L Q := IsScalarTower.of_algHom e.toAlgHom
    letI : SMulCommClass L k Q := ⟨fun a b x => by
      simp only [Algebra.smul_def]
      ac_rfl⟩
    let Arel := Q ⊗[L] S
    letI : Algebra k Arel := Algebra.TensorProduct.leftAlgebra (R := L) (S := k) (A := Q) (B := S)
    letI : IsScalarTower k Q Arel := coverPolynomialTensorGroundTower k L Q S
    ∃ (U : AffineHopfTorsor k Q Arel J) (c : Arel ≃ₐ[k] S),
      (∀ a, c.symm a = (1 : Q) ⊗ₜ[L] a) ∧
      (∀ a, U.coaction (c.symm a) =
        Algebra.TensorProduct.map c.symm.toAlgHom (AlgHom.id k J) (X.kernelAction π a)) ∧
      algebraMap Q Arel Polynomial.X = c.symm s ∧
      ∀ b : B, algebraMap Q Arel (Polynomial.C b) = c.symm (algebraMap B S b) := by
  let γ : Polynomial k →ₐ[k] S := Polynomial.aeval s
  let L := B ⊗[k] Polynomial k
  let Q := Polynomial B
  let f := kernelScalarBaseMap (B := B) γ
  letI : Algebra L S := f.toRingHom.toAlgebra
  letI : IsScalarTower k L S := IsScalarTower.of_algHom (f.restrictScalars k)
  let e := coverPolynomialBaseEquiv k B
  letI : Algebra L Q := e.toRingHom.toAlgebra
  letI : IsScalarTower k L Q := IsScalarTower.of_algHom e.toAlgHom
  letI : SMulCommClass L k Q := ⟨fun a b x => by
    simp only [Algebra.smul_def]
    ac_rfl⟩
  let Arel := Q ⊗[L] S
  letI : Algebra k Arel := Algebra.TensorProduct.leftAlgebra (R := L) (S := k) (A := Q) (B := S)
  letI : IsScalarTower k Q Arel := coverPolynomialTensorGroundTower k L Q S
  let V := X.scalarKernelTorsorOfFlat π hπ γ (X.additiveKernel_chart π hπ (χ Polynomial.X) hker s hs)
    (X.additiveKernel_faithfullyFlat χ hχ s hs)
  let U := V.baseChange (A := Q)
  obtain ⟨c, hc, hco⟩ := affineCover_baseChange_equivalence V e
  have hIncl (a : S) : c.symm a = (1 : Q) ⊗ₜ[L] a := DFunLike.congr_fun hc a
  have hCo (a : S) : U.coaction (c.symm a) =
      Algebra.TensorProduct.map c.symm.toAlgHom (AlgHom.id k J) (X.kernelAction π a) := by
    change U.coaction (c.symm.toAlgHom a) =
      Algebra.TensorProduct.map c.symm.toAlgHom (AlgHom.id k J) (V.coaction a)
    rw [hc]
    exact hco a
  have hBal (z : L) : e z ⊗ₜ[L] (1 : S) = (1 : Q) ⊗ₜ[L] f z := by
    simpa only [Algebra.smul_def, mul_one] using (TensorProduct.smul_tmul (R := L) z (1 : Q) (1 : S))
  refine ⟨U, c, hIncl, hCo, ?_, ?_⟩
  · have hlog : f ((1 : B) ⊗ₜ[k] (Polynomial.X : Polynomial k)) = s := by
      change (Algebra.ofId B S) 1 * γ Polynomial.X = s
      rw [map_one, one_mul, Polynomial.aeval_X]
    rw [hIncl]
    change (Polynomial.X : Q) ⊗ₜ[L] (1 : S) = (1 : Q) ⊗ₜ[L] s
    have he : e ((1 : B) ⊗ₜ[k] (Polynomial.X : Polynomial k)) = Polynomial.X :=
      coverPolynomialBaseEquiv_one_tmul_X k B
    calc
      _ = e ((1 : B) ⊗ₜ[k] (Polynomial.X : Polynomial k)) ⊗ₜ[L] (1 : S) := by rw [he]
      _ = _ := (hBal _).trans (congrArg (fun x : S => (1 : Q) ⊗ₜ[L] x) hlog)
  · intro b
    have hcoeff : f (b ⊗ₜ[k] (1 : Polynomial k)) = algebraMap B S b := by
      change (Algebra.ofId B S) b * γ 1 = algebraMap B S b
      rw [map_one, mul_one] <;> rfl
    rw [hIncl]
    change (Polynomial.C b : Q) ⊗ₜ[L] (1 : S) = (1 : Q) ⊗ₜ[L] algebraMap B S b
    have he : e (b ⊗ₜ[k] (1 : Polynomial k)) = Polynomial.C b :=
      coverPolynomialBaseEquiv_tmul_one k B b
    calc
      _ = e (b ⊗ₜ[k] (1 : Polynomial k)) ⊗ₜ[L] (1 : S) := by rw [he]
      _ = _ := (hBal _).trans (congrArg (fun x : S => (1 : Q) ⊗ₜ[L] x) hcoeff)

end Torsor

end EValuesFactorization
