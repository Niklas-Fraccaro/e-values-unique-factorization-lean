import EValuesFactorization.QuotientFrameTorsor
import EValuesFactorization.QuotientFrameDerivation
import EValuesFactorization.PositiveCoverHopfMatrix

/-! A marked differential quotient of the original affine torsor. -/

open scoped TensorProduct Matrix

namespace EValuesFactorization

open StrictEUnit WideE

section Differential

variable {k B R P J H : Type*}
  [Field k] [CommRing B] [CommRing R] [CommRing P] [CommRing J] [CommRing H]
  [Algebra k B] [Algebra k R] [Algebra k P]
  [Algebra B R] [Algebra B P] [IsScalarTower k B R] [IsScalarTower k B P]
  [HopfAlgebra k J] [HopfAlgebra k H]

set_option maxHeartbeats 850000 in
/-- Differential equivariance restricts along an injective pair of
coordinate maps. -/
theorem differentialCoaction_of_injective (X : AffineHopfTorsor k B P H)
    (T : AffineHopfTorsor k B R J) (i : R →ₐ[B] P) (hi : Function.Injective i)
    (j : J →ₐ[k] H) (hj : Function.Injective j)
    (d : Derivation k R R) (D : Derivation k P P)
    (hD : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (hd : ∀ a, i (d a) = D (i a))
    (hρ : ∀ a, Algebra.TensorProduct.map i j (T.coaction a) = X.coaction (i a)) :
    ∀ a, tensorDerivation d (T.coaction a) = T.coaction (d a) := by
  let F : R ⊗[k] J →ₐ[B] P ⊗[k] H := Algebra.TensorProduct.map i j
  have hF : Function.Injective F := tensorAlgMap_injective i j hi hj
  have hTensor (z : R ⊗[k] J) : F (tensorDerivation d z) = tensorDerivation D (F z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a b =>
      change F (tensorDerivation d (a ⊗ₜ[k] b)) =
        tensorDerivation D (Algebra.TensorProduct.map i j (a ⊗ₜ[k] b))
      rw [tensorDerivation_tmul, Algebra.TensorProduct.map_tmul]
      change (i (d a) ⊗ₜ[k] j b) = tensorDerivation D (i a ⊗ₜ[k] j b)
      rw [tensorDerivation_tmul, hd a]
  intro a
  apply hF
  rw [hTensor]
  exact (congrArg (tensorDerivation D) (hρ a)).trans
    ((hD _).trans ((congrArg X.coaction (hd a)).symm.trans (hρ (d a)).symm))

end Differential

section Descent

variable {k B P J H : Type*}
  [Field k] [CommRing B] [CommRing P] [CommRing J] [CommRing H]
  [Algebra k B] [Algebra k P] [Algebra B P] [IsScalarTower k B P]
  [HopfAlgebra k J] [HopfAlgebra k H] [Algebra.FiniteType k J]
  [IsDomain B] [IsPrincipalIdealRing B]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- Over a Laurent PID, the prescribed coordinate inclusion produces the
actual differential quotient inside the original torsor. Its frame is a
positive-rank representation with literal entries in that subalgebra. -/
theorem exists_differentialFrameQuotient (X : AffineHopfTorsor k B P H)
    (j : J →ₐc[k] H) (hj : Function.Injective j)
    (δ : Derivation k B B) (D : Derivation k P P)
    (hB : ∀ b, D (algebraMap B P b) = algebraMap B P (δ b))
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (hconst : ∀ a, D a = 0 → ∃ c : k, algebraMap k P c = a) :
    ∃ (n : ℕ) (U : (Matrix (Fin (n + 1)) (Fin (n + 1)) J)ˣ)
      (Y : (Matrix (Fin (n + 1)) (Fin (n + 1)) P)ˣ)
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) B),
      let R := coverFrameSubalgebra B Y
      let Z := coverFrameSubalgebraUnit (B := B) Y
      let L : R →ₐ[k] R ⊗[k] J := Algebra.TensorProduct.includeLeft
      let M : J →ₐ[k] R ⊗[k] J := Algebra.TensorProduct.includeRight
      ∃ (T : AffineHopfTorsor k B R J) (d : Derivation k R R),
        Algebra.adjoin k (Set.range fun ij : Fin (n + 1) × Fin (n + 1) =>
          U.val ij.1 ij.2) = ⊤ ∧
        Z.val.map T.coaction.toRingHom = Z.val.map L.toRingHom * U.val.map M.toRingHom ∧
        Z.val.map d = A.map (algebraMap B R) * Z.val ∧
        (∀ b, d (algebraMap B R b) = algebraMap B R (δ b)) ∧
        (∀ a, R.val (d a) = D (R.val a)) ∧
        (∀ a, Algebra.TensorProduct.map R.val (j : J →ₐ[k] H) (T.coaction a) =
          X.coaction (R.val a)) ∧
        (∀ a, tensorDerivation d (T.coaction a) = T.coaction (d a)) ∧
        ∀ a, d a = 0 → ∃ c : k, algebraMap k R c = a := by
  obtain ⟨n, U, hU, hGen⟩ := exists_positiveGeneratingHopfMatrix k J
  let ι := Fin (n + 1)
  let u : J →ₐ[k] H := j
  let W : (Matrix ι ι H)ˣ := Units.map u.toRingHom.mapMatrix.toMonoidHom U
  have hΔ (a : J) : Coalgebra.comul (R := k) (u a) =
      Algebra.TensorProduct.map u u (Coalgebra.comul (R := k) a) :=
    DFunLike.congr_fun (BialgHomClass.map_comp_comulAlgHom j).symm a
  have hW (i m : ι) : Coalgebra.comul (R := k) (W.val i m) =
      ∑ v, W.val i v ⊗ₜ[k] W.val v m := by
    change Coalgebra.comul (R := k) (u (U.val i m)) =
      ∑ v, u (U.val i v) ⊗ₜ[k] u (U.val v m)
    rw [hΔ, hU, map_sum]
    exact Finset.sum_congr rfl fun v _ => Algebra.TensorProduct.map_tmul u u _ _
  obtain ⟨Y, A, hY, hA⟩ := exists_fundamentalCoverFrame X D hX W hW
  let R := coverFrameSubalgebra B Y
  let Z := coverFrameSubalgebraUnit (B := B) Y
  let lP : P →ₐ[k] P ⊗[k] H := Algebra.TensorProduct.includeLeft
  let rH : H →ₐ[k] P ⊗[k] H := Algebra.TensorProduct.includeRight
  have hMarked : Y.val.map X.coaction.toRingHom =
      Y.val.map lP.toRingHom * U.val.map (rH.comp u).toRingHom := hY
  obtain ⟨T, hρ, hZ⟩ := exists_coverFrameSubalgebraTorsor X j hj U Y hGen hMarked
  obtain ⟨d, hd, hdB⟩ := exists_coverFrameSubalgebraDerivation δ D hB Y A hA
  have hZA : Z.val.map d = A.map (algebraMap B R) * Z.val := by
    let f : Matrix ι ι R →+* Matrix ι ι P := R.val.toRingHom.mapMatrix
    have hf : Function.Injective f := Matrix.map_injective Subtype.val_injective
    apply hf
    rw [map_mul f]
    have ha : f (Z.val.map d) = Y.val.map D := Matrix.ext fun i m => hd (Z.val i m)
    have hb : f (A.map (algebraMap B R)) = A.map (algebraMap B P) :=
      Matrix.ext fun i m => R.val.commutes _
    have hc : f Z.val = Y.val := rfl
    rw [ha, hb, hc, hA]
  refine ⟨n, U, Y, A, T, d, hGen, hZ, hZA, hdB, hd, hρ,
    differentialCoaction_of_injective X T R.val Subtype.val_injective u hj d D hX hd hρ, ?_⟩
  intro a ha
  obtain ⟨c, hc⟩ := hconst (R.val a) ((hd a).symm.trans (by rw [ha, map_zero]))
  refine ⟨c, Subtype.ext ?_⟩
  exact hc

end Descent

end EValuesFactorization
