import EValuesFactorization.AffineKernelTransitionDominance
import EValuesFactorization.PairCoordinateMatrix

/-! Every countable tower of integral affine groups has compatible reductive quotients and dominant unipotent kernels. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE

universe u

namespace UnitriangularKernelQuotient

variable {k H A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]

/-- Matrix data for reductivity and for distinguishing semisimple and
unitriangular tangents in the two groups. -/
def HasReductiveMatrixData (Q : UnitriangularKernelQuotient k H) : Prop :=
  letI := Q.isHopf.hopfAlgebra
  let L := hopfInvariantDerivations k Q.base
  (∃ J : LieIdeal k L, IsKilling k J ∧ IsCompl J (center k L)) ∧
    (∃ (ι : Type) (hFin : Fintype ι) (hDec : DecidableEq ι) (P : FiniteHopfMatrix k Q.base ι),
      P.Generates ∧ (∀ D ∈ center k L, ∃ d : ι → k, hopfLieMatrix P.matrix.val D = Matrix.diagonal d)) ∧
    (∃ (n : ℕ) (T : FiniteHopfMatrix k H (Fin n)), T.Generates ∧
      ∀ D : hopfInvariantDerivations k H, hopfInvariantDerivationsMap Q.projection D = 0 →
        IsNilpotent (hopfLieMatrix T.matrix.val D))

/-- A commuting square whose quotient transition and actual kernel transition are dominant. -/
def HasDominantKernelTransition (Q : UnitriangularKernelQuotient k H)
    (S : UnitriangularKernelQuotient k A) (i : H →ₐc[k] A) : Prop :=
  letI := Q.isHopf.hopfAlgebra
  letI := S.isHopf.hopfAlgebra
  letI := (hopfKernelIdeal_isHopf Q.projection).quotientHopf
  letI := (hopfKernelIdeal_isHopf S.projection).quotientHopf
  ∃ (r : Q.base →ₐc[k] S.base) (h : i.comp Q.projection = S.projection.comp r),
    Injective r ∧ Injective (hopfKernelMap Q.projection S.projection i r h)

set_option maxHeartbeats 1300000 in
/-- The actual diagonal-block quotient supplies all of the reductive matrix data. -/
theorem exists_reductiveMatrixData [IsDomain H] [Algebra.FiniteType k H] :
    ∃ Q : UnitriangularKernelQuotient k H, Q.HasReductiveMatrixData := by
  obtain ⟨n, W, hΔ, hε, hGen⟩ := exists_generatingHopfMatrix k H
  obtain ⟨_, b, P, hΔV, hεV, hUpper, hmono, hGenV, hΔQ, hεQ, hGenQ, hK, hComp, hCenter, _⟩ :=
    exists_reductiveBlockDiagonalQuotient_with_matrix W hΔ hε hGen
  let V := conjugateMatrixUnit P W
  let C := blockDiagonalAlgebra (k := k) b V.val
  let hC := blockDiagonalAlgebra_isHopf b V.val hΔV hUpper
  letI : HopfAlgebra k C := hC.hopfAlgebra
  let q := hC.bialgHom
  let K := H ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf q).quotientHopf
  let T : UnitriangularHopfPresentation k K n :=
    blockDiagonalKernelUnitriangularPresentation b V hΔV hεV hUpper hmono hGenV
  let S : UnitriangularKernelQuotient k H :=
    ⟨C, hC, blockDiagonalAlgebra_finiteType b V.val, ⟨n, ⟨T⟩⟩⟩
  let R : FiniteHopfMatrix k H (Fin n) := ⟨V, hΔV, hεV⟩
  let Z : FiniteHopfMatrix k C (blockDiagonalGeneratingIndex b) :=
    ⟨blockDiagonalQuotientGeneratingUnit b V.val hΔV hUpper hεV, hΔQ, hεQ⟩
  let π := (hopfKernelIdeal_isHopf q).quotientBialgHom
  refine ⟨S, ⟨_, hK, hComp⟩, ⟨_, inferInstance, inferInstance, Z, hGenQ, hCenter⟩, n, R, hGenV, ?_⟩
  intro D hD
  change hopfInvariantDerivationsMap q D = 0 at hD
  obtain ⟨d, hd⟩ := (hopfInvariantDerivationsMap_exact_kernel q D).mp hD
  change IsNilpotent (hopfLieMatrix R.matrix.val D)
  rw [← hd, ← FiniteHopfMatrix.map_tangent R π]
  have hMatrix : (R.map π).matrix.val = T.matrix.val := by
    ext i j
    rfl
  rw [hMatrix]
  exact UnitriangularHopfPresentation.tangentMatrix_nilpotent (H := K) T d

set_option maxHeartbeats 2400000 in
/-- The common image of the new diagonal-block quotient and the old quotient
gives a compatible reductive quotient, with dominant transition on the actual kernels. -/
theorem exists_dominant_successor [IsDomain A] [Algebra.FiniteType k A] [Algebra.FiniteType k H]
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (i : H →ₐc[k] A) (hi : Injective i) :
    ∃ S : UnitriangularKernelQuotient k A, S.HasReductiveMatrixData ∧ Q.HasDominantKernelTransition S i := by
  obtain ⟨D, hD⟩ := exists_reductiveMatrixData (k := k) (H := A)
  letI : Algebra.FiniteType k D.base := D.finiteType
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : HopfAlgebra k D.base := D.isHopf.hopfAlgebra
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  obtain ⟨⟨J₁, hK₁, hC₁⟩, ⟨ι, _, _, P₁, hGen₁, hZ₁⟩, ⟨n₁, V₁, hV₁, hN₁⟩⟩ := hD
  obtain ⟨⟨J₂, hK₂, hC₂⟩, ⟨κ, _, _, P₂, hGen₂, hZ₂⟩, ⟨n₂, V₂, hV₂, hN₂⟩⟩ := hQ
  letI : IsKilling k J₁ := hK₁
  letI : IsKilling k J₂ := hK₂
  let a := D.projection
  let b := i.comp Q.projection
  let C := PairCoordinateImage a b
  let hC := pairCoordinateImage_isHopf a b
  letI : HopfAlgebra k C := hC.hopfAlgebra
  letI : Algebra.FiniteType k C := pairCoordinateImage_finiteType a b
  let c := hC.bialgHom
  let t := pairCoordinateRightBialgHom a b
  let s := pairCoordinateLeftBialgHom a b
  have ha : Injective a := D.projection_injective
  have hb : Injective b := hi.comp Q.projection_injective
  have ht : c.comp t = b := BialgHom.ext (pairCoordinateRight_val a b)
  have hs : c.comp s = a := BialgHom.ext (pairCoordinateLeft_val a b)
  have htInjective : Injective t := by
    intro x y he
    apply hb
    have h := congrArg c he
    exact (pairCoordinateRight_val a b x).symm.trans (h.trans (pairCoordinateRight_val a b y))
  let K₁ := A ⧸ hopfKernelIdeal a
  let K₂ := A ⧸ hopfKernelIdeal c
  let K₀ := H ⧸ hopfKernelIdeal Q.projection
  letI : HopfAlgebra k K₁ := (hopfKernelIdeal_isHopf a).quotientHopf
  letI : HopfAlgebra k K₂ := (hopfKernelIdeal_isHopf c).quotientHopf
  letI : HopfAlgebra k K₀ := (hopfKernelIdeal_isHopf Q.projection).quotientHopf
  let ψ := hopfKernelMap a c (BialgHom.id k A) s hs.symm
  have hψ : Surjective ψ := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal c) x
    exact ⟨Ideal.Quotient.mkₐ k (hopfKernelIdeal a) y, rfl⟩
  have hP₁ : ∃ d, Nonempty (UnitriangularHopfPresentation k K₁ d) := D.unitriangular
  have hP₀ : ∃ d, Nonempty (UnitriangularHopfPresentation k K₀ d) := Q.unitriangular
  obtain ⟨d₁, ⟨U₁⟩⟩ := hP₁
  obtain ⟨d₀, ⟨U₀⟩⟩ := hP₀
  let U₂ := unitriangularPresentationOfSurjectiveHopf U₁ ψ hψ
  let S : UnitriangularKernelQuotient k A := ⟨C, hC, inferInstance, ⟨d₁, ⟨U₂⟩⟩⟩
  obtain ⟨J, hJC, hJK⟩ := exists_killingComplement_pairCoordinateImage a b ha hb J₁ J₂ hC₁ hC₂
  letI : IsKilling k J := hJK
  let M := pairCoordinateMatrix a b P₁ P₂
  have hM : M.Generates := pairCoordinateMatrix_generates a b P₁ P₂ hGen₁ hGen₂
  have hMZ := pairCoordinateMatrix_center_diagonal a b ha hb P₁ P₂ hZ₁ hZ₂
  have hNewNil (x : hopfInvariantDerivations k A) (hx : hopfInvariantDerivationsMap c x = 0) :
      IsNilpotent (hopfLieMatrix V₁.matrix.val x) := by
    apply hN₁
    change hopfInvariantDerivationsMap a x = 0
    rw [← hs, hopfInvariantDerivationsMap_comp_apply, hx, LieHom.map_zero]
  have hSemisimple (x : hopfInvariantDerivations k C)
      (hx : x ∈ center k (hopfInvariantDerivations k C)) :
      Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (hopfLieMatrix M.matrix.val x)) := by
    obtain ⟨d, hd⟩ := hMZ x hx
    change Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (hopfLieMatrix (pairCoordinateMatrix a b P₁ P₂).matrix.val x))
    rw [hd]
    exact matrixDiagonal_isSemisimple d
  refine ⟨S, ?_, ?_⟩
  · exact ⟨⟨J, hJK, hJC⟩, ⟨ι ⊕ κ, inferInstance, inferInstance, M, hM, hMZ⟩,
      ⟨n₁, V₁, hV₁, hNewNil⟩⟩
  · refine ⟨t, ht.symm, htInjective, ?_⟩
    exact hopfKernelMap_injective_of_reductive_quotient Q.projection c i t ht.symm hi Subtype.val_injective
      J hJC M hM hSemisimple V₂ hV₂ hN₂ U₀ U₂

set_option maxHeartbeats 900000 in
/-- An injective countable tower of finite-type Hopf domains has actual
compatible reductive quotients and dominant transitions of the unitriangular kernels. -/
theorem exists_dominant_reductive_tower (H : ℕ → Type u)
    [∀ n, CommRing (H n)] [∀ n, IsDomain (H n)] [∀ n, HopfAlgebra k (H n)]
    [∀ n, Algebra.FiniteType k (H n)]
    (i : ∀ n, H n →ₐc[k] H (n + 1)) (hi : ∀ n, Injective (i n)) :
    ∃ Q : ∀ n, UnitriangularKernelQuotient k (H n),
      (∀ n, (Q n).HasReductiveMatrixData) ∧
      ∀ n, (Q n).HasDominantKernelTransition (Q (n + 1)) (i n) := by
  let Ready (n : ℕ) := {Q : UnitriangularKernelQuotient k (H n) // Q.HasReductiveMatrixData}
  have h₀ : Nonempty (Ready 0) := by
    obtain ⟨Q, hQ⟩ := exists_reductiveMatrixData (k := k) (H := H 0)
    exact ⟨⟨Q, hQ⟩⟩
  have hNext (n : ℕ) (Q : Ready n) :
      ∃ S : Ready (n + 1), Q.val.HasDominantKernelTransition S.val (i n) := by
    obtain ⟨S, hS, h⟩ := exists_dominant_successor Q.val Q.property (i n) (hi n)
    exact ⟨⟨S, hS⟩, h⟩
  let Q : ∀ n, Ready n := Nat.rec (Classical.choice h₀) fun n T => (hNext n T).choose
  exact ⟨fun n => (Q n).val, fun n => (Q n).property, fun n => (hNext n (Q n)).choose_spec⟩

end UnitriangularKernelQuotient

end

end EValuesFactorization
