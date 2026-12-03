import WideE.MatrixFlagRefinement

/-! Changing the columns of a generating cover frame retains its coaction. -/

noncomputable section

namespace EValuesFactorization

open WideE
open scoped TensorProduct

variable {k A H ι : Type*} [Field k] [CommRing A] [CommRing H]
  [Algebra k A] [Algebra k H] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 850000 in
/-- The origin basis change conjugates the Hopf matrix and right-multiplies
the cover frame. Its entries still generate the same Hopf algebra. -/
theorem coverFrame_constantBasis
    (ρ : A →ₐ[k] A ⊗[k] H) (U : (Matrix ι ι H)ˣ) (Y : (Matrix ι ι A)ˣ)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hY : Y.val.map ρ.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H).toRingHom)
    (P : (Matrix ι ι k)ˣ) :
    let V := conjugateMatrixUnit P U
    let Z := Y * Units.map (algebraMap k A).mapMatrix.toMonoidHom P
    Algebra.adjoin k (Set.range fun ij : ι × ι => V.val ij.1 ij.2) = ⊤ ∧
      Z.val.map ρ.toRingHom =
        Z.val.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H).toRingHom *
          V.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H).toRingHom := by
  let l : A →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.includeLeft
  let r : H →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.includeRight
  let L : Matrix ι ι A →* Matrix ι ι (A ⊗[k] H) := l.toRingHom.mapMatrix.toMonoidHom
  let R : Matrix ι ι H →* Matrix ι ι (A ⊗[k] H) := r.toRingHom.mapMatrix.toMonoidHom
  let ρ' : Matrix ι ι A →* Matrix ι ι (A ⊗[k] H) := ρ.toRingHom.mapMatrix.toMonoidHom
  let s := Units.map (algebraMap k A).mapMatrix.toMonoidHom P
  let C := Units.map (algebraMap k (A ⊗[k] H)).mapMatrix.toMonoidHom P
  have hL : Units.map L s = C := Units.ext (Matrix.ext fun i j => l.commutes (P.val i j))
  have hρ' : Units.map ρ' s = C := Units.ext (Matrix.ext fun i j => ρ.commutes (P.val i j))
  have hV : Units.map R (conjugateMatrixUnit P U) = C⁻¹ * Units.map R U * C :=
    conjugateMatrixUnit_map P U r
  have hY' : Units.map ρ' Y = Units.map L Y * Units.map R U := Units.ext hY
  refine ⟨conjugateMatrixUnit_generating P U hGen, ?_⟩
  change (Units.map ρ' (Y * s)).val = (Units.map L (Y * s) * Units.map R (conjugateMatrixUnit P U)).val
  apply congrArg Units.val
  rw [map_mul, map_mul, hL, hρ', hV, hY']
  simp only [← mul_assoc]
  rw [mul_assoc (Units.map L Y) C C⁻¹, mul_inv_cancel, mul_one]

end EValuesFactorization
