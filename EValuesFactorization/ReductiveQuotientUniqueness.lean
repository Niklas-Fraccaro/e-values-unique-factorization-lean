import EValuesFactorization.CompatibleReductiveQuotientTower
import WideE.TorsorWeightDescent

/-! Two reductive quotients with their actual unitriangular kernels
have the same coordinate subalgebra. -/

namespace EValuesFactorization.UnitriangularKernelQuotient

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix TensorProduct

universe u

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

set_option maxHeartbeats 2400000 in
private theorem kernelIdeal_le_of_reductiveData
    (Q S : UnitriangularKernelQuotient k H)
    (hQ : Q.HasReductiveMatrixData) (hS : S.HasReductiveMatrixData) :
    letI := Q.isHopf.hopfAlgebra
    letI := S.isHopf.hopfAlgebra
    hopfKernelIdeal S.projection ≤ hopfKernelIdeal Q.projection := by
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : Algebra.FiniteType k S.base := S.finiteType
  letI := Q.isHopf.hopfAlgebra
  letI := S.isHopf.hopfAlgebra
  obtain ⟨⟨J₁, hK₁, hC₁⟩, ⟨ι, _, _, P₁, hGen₁, hZ₁⟩, ⟨_, V₁, hV₁, hN₁⟩⟩ := hQ
  obtain ⟨⟨J₂, hK₂, hC₂⟩, ⟨κ, _, _, P₂, hGen₂, hZ₂⟩, _⟩ := hS
  letI : IsKilling k J₁ := hK₁
  letI : IsKilling k J₂ := hK₂
  let a := Q.projection
  let b := S.projection
  let C := PairCoordinateImage a b
  let hC := pairCoordinateImage_isHopf a b
  letI := hC.hopfAlgebra
  letI : Algebra.FiniteType k C := pairCoordinateImage_finiteType a b
  let c := hC.bialgHom
  let t := pairCoordinateLeftBialgHom a b
  let s := pairCoordinateRightBialgHom a b
  let id := BialgHom.id k H
  have ha : Injective a := Q.projection_injective
  have hb : Injective b := S.projection_injective
  have ht : id.comp a = c.comp t := (BialgHom.ext (pairCoordinateLeft_val a b)).symm
  have hs : id.comp b = c.comp s := (BialgHom.ext (pairCoordinateRight_val a b)).symm
  let K := H ⧸ hopfKernelIdeal a
  let L := H ⧸ hopfKernelIdeal c
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf a).quotientHopf
  letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf c).quotientHopf
  let ψ := hopfKernelMap a c id t ht
  have hψ : Surjective ψ := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal c) x
    exact ⟨Ideal.Quotient.mkₐ k (hopfKernelIdeal a) y, rfl⟩
  have hPresentation : ∃ d, Nonempty (UnitriangularHopfPresentation k K d) := Q.unitriangular
  obtain ⟨d, ⟨U⟩⟩ := hPresentation
  let U' := unitriangularPresentationOfSurjectiveHopf U ψ hψ
  obtain ⟨J, hJC, hJK⟩ := exists_killingComplement_pairCoordinateImage a b ha hb J₁ J₂ hC₁ hC₂
  letI : IsKilling k J := hJK
  let M := pairCoordinateMatrix a b P₁ P₂
  have hM : M.Generates := pairCoordinateMatrix_generates a b P₁ P₂ hGen₁ hGen₂
  have hMZ := pairCoordinateMatrix_center_diagonal a b ha hb P₁ P₂ hZ₁ hZ₂
  have hSemi (x : hopfInvariantDerivations k C)
      (hx : x ∈ center k (hopfInvariantDerivations k C)) :
      Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (hopfLieMatrix M.matrix.val x)) := by
    obtain ⟨ds, hd⟩ := hMZ x hx
    change Module.End.IsSemisimple (Matrix.toLinAlgEquiv'
      (hopfLieMatrix (pairCoordinateMatrix a b P₁ P₂).matrix.val x))
    rw [hd]
    exact matrixDiagonal_isSemisimple ds
  have hInj : Injective ψ :=
    hopfKernelMap_injective_of_reductive_quotient a c id t ht (fun _ _ h => h) Subtype.val_injective
      J hJC M hM hSemi V₁ hV₁ hN₁ U U'
  have he := (hopfKernelMap_injective_iff a c id t ht).mp hInj
  have hI : hopfKernelIdeal c = hopfKernelIdeal a := he
  have hLe := hopfKernelIdeal_map_le b c id s hs
  change (hopfKernelIdeal b).map (RingHom.id H) ≤ hopfKernelIdeal c at hLe
  rw [Ideal.map_id, hI] at hLe
  exact hLe

/-- Independently chosen reductive quotients have the same literal
kernel ideal of the original ambient group. -/
theorem kernelIdeal_eq_of_reductiveData
    (Q S : UnitriangularKernelQuotient k H)
    (hQ : Q.HasReductiveMatrixData) (hS : S.HasReductiveMatrixData) :
    letI := Q.isHopf.hopfAlgebra
    letI := S.isHopf.hopfAlgebra
    hopfKernelIdeal Q.projection = hopfKernelIdeal S.projection :=
  le_antisymm (kernelIdeal_le_of_reductiveData S Q hS hQ) (kernelIdeal_le_of_reductiveData Q S hQ hS)

set_option maxHeartbeats 1300000 in
private theorem base_le_of_kernelIdeal_le
    (Q S : UnitriangularKernelQuotient k H)
    (h : letI := Q.isHopf.hopfAlgebra; letI := S.isHopf.hopfAlgebra
      hopfKernelIdeal S.projection ≤ hopfKernelIdeal Q.projection) :
    S.base ≤ Q.base := by
  letI := Q.isHopf.hopfAlgebra
  letI := S.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : Algebra.FiniteType k S.base := S.finiteType
  let j := Q.projection
  let f := S.projection
  letI : Algebra Q.base H := (j : Q.base →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q.base H := IsScalarTower.of_algHom (j : Q.base →ₐ[k] H)
  let K := H ⧸ hopfKernelIdeal j
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  let π := (hopfKernelIdeal_isHopf j).quotientBialgHom
  let T := regularKernelTorsor j (affineGroupQuotient_faithfullyFlat j Q.projection_injective)
  have hKill : (π : H →ₐ[k] K).comp (f : S.base →ₐ[k] H) = hopfPointOne := by
    apply AlgHom.ext
    intro x
    let e := Bialgebra.counitAlgHom k S.base x
    have hε : x - algebraMap k S.base e ∈ (RingHom.ker (Bialgebra.counitAlgHom k S.base).toRingHom) := by
      change Bialgebra.counitAlgHom k S.base (x - algebraMap k S.base e) = 0
      rw [map_sub, AlgHom.commutes]
      change e - e = 0
      exact sub_self e
    have hM : f (x - algebraMap k S.base e) ∈ hopfKernelIdeal j :=
      h (Ideal.mem_map_of_mem (f : S.base →ₐ[k] H).toRingHom hε)
    have hπ : π (f (x - algebraMap k S.base e)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hM
    change π (f x) = algebraMap k K e
    apply sub_eq_zero.mp
    simpa only [map_sub, AlgHomClass.commutes] using hπ
  have hFixed (x : S.base) : T.coaction (f x) = f x ⊗ₜ[k] (1 : K) := by
    let B := H ⊗[k] K
    letI : Group (H →ₐ[k] B) := hopfPointGroup
    letI : Group (S.base →ₐ[k] B) := hopfPointGroup
    let l : H →ₐ[k] B := Algebra.TensorProduct.includeLeft
    let u : K →ₐ[k] B := Algebra.TensorProduct.includeRight
    let p : H →ₐ[k] B := u.comp (π : H →ₐ[k] K)
    let F := hopfPointPrecompose (A := B) f
    have hp : F p = 1 := by
      change (u.comp (π : H →ₐ[k] K)).comp (f : S.base →ₐ[k] H) = _
      rw [AlgHom.comp_assoc, hKill, hopfPointOne_postcompose]
      rfl
    have hMul : F (l * p) = F l := by rw [map_mul, hp, mul_one]
    have ht : tensorPoint l p = Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] K) := by
      apply Algebra.TensorProduct.ext'
      intro y z
      rw [tensorPoint_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change (y ⊗ₜ[k] (1 : K)) * ((1 : H) ⊗ₜ[k] π z) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
    have he := AlgHom.congr_fun hMul x
    change tensorPoint l p (Bialgebra.comulAlgHom k H (f x)) = _ at he
    rw [ht] at he
    exact he
  intro x hx
  let y : S.base := ⟨x, hx⟩
  obtain ⟨z, hz⟩ := T.exists_baseScalar_of_invariant (f y) (hFixed y)
  have he : z.val = x := hz
  exact he ▸ z.property

/-- Two reductive quotient choices give the same embedded coordinate
subalgebra of the original Hopf algebra. -/
theorem base_eq_of_reductiveData
    (Q S : UnitriangularKernelQuotient k H)
    (hQ : Q.HasReductiveMatrixData) (hS : S.HasReductiveMatrixData) :
    Q.base = S.base :=
  le_antisymm (base_le_of_kernelIdeal_le S Q (kernelIdeal_le_of_reductiveData S Q hS hQ))
    (base_le_of_kernelIdeal_le Q S (kernelIdeal_le_of_reductiveData Q S hQ hS))

end
end EValuesFactorization.UnitriangularKernelQuotient
