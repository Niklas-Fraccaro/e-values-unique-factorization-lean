import EValuesFactorization.ActualBruhatRootFamily
import EValuesFactorization.UpperBorelWeylGeneration
import EValuesFactorization.WeylRootPointTransport

/-! The first strict block factor and the chosen positive simple curves contain a Cartan flip. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H : Type u} {ι η : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 2600000 in
/-- Any nonzero choice of the positive simple root curves can be used to
produce a Cartan flip. Their parameterizations agree with the corresponding
Bruhat root curves up to a scalar, since each root space is a line. -/
theorem exists_actualCartanFlip_mem_of_strictBlockAndSimpleCurves
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (LieAlgebra.IsKilling.rootSystem C).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)))
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d)
    (e : b.support → S) (he : ∀ i, e i ∈ rootVectorSpace i.val) (he₀ : ∀ i, e i ≠ 0)
    (γ : b.support → (H →ₐ[k] k[X]))
    (hγ : ∀ i (t : k), U.val.map ((Polynomial.aeval t).comp (γ i)) =
      IsNilpotent.exp (t • hopfLieMatrix U.val (S.incl (e i)))) :
    letI : Group G := hopfPointGroup
    ∀ K : Subgroup G,
      (∀ p : H ⧸ blockUnitriangularIdeal w U.val →ₐ[k] k,
        p.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val)) ∈ K) →
      (∀ i (t : k), (Polynomial.aeval t).comp (γ i) ∈ K) →
      ∃ n ∈ K, U.val.map n * Matrix.diagonal (fun i => (w i : k)) =
        -Matrix.diagonal (fun i => (w i : k)) * U.val.map n := by
  letI : Group G := hopfPointGroup
  intro K hKBlock hKSimple
  let Φ := LieAlgebra.IsKilling.rootSystem C
  let F := S.incl
  let ρ := (hopfLieMatrixHom U.val hΔ).comp F
  let h := principalCartanElement b
  let R (i : b.support) := Classical.choice
    (nonempty_actualBruhatRootFamily c U hΔ hε hGen S C hCartanDiagonal i.val)
  let n (i : b.support) := (R i).negativePoint 1 * (R i).positivePoint (-1) * (R i).negativePoint 1
  have hNeg (i : b.support) (t : k) : (R i).negativePoint t ∈ K := by
    let v := (R i).negativeDirection
    have hVal : Φ.root (R i).oppositeRoot h = -(2 : k) := by
      rw [(R i).oppositeRoot_eq, LinearMap.neg_apply, show Φ.root i.val h = 2 from principalCartanElement_simpleRoot b i]
    have hLie : ⁅(h : S), v⁆ = (-(2 : k)) • v :=
      (lie_eq_smul_of_mem_rootSpace (R i).negative_mem h).trans (congrArg (fun s : k => s • v) hVal)
    have hMat : ⁅Matrix.diagonal (fun i => (w i : k)), ρ v⁆ = ((-2 : ℤ) : k) • ρ v := by
      rw [← hDiag]
      change ⁅ρ (h : S), ρ v⁆ = _
      rw [← LieHom.map_lie, hLie, LieHom.map_smul, Int.cast_neg, Int.cast_ofNat]
    let p := (R i).negativePoint t
    have hp : BlockUnitriangular w (U.val.map p) := by
      rw [show U.val.map p = _ from (R i).negative_matrix t]
      exact blockUnitriangular_exponential_of_negativeWeight w (ρ v) (-2) (by decide) hMat t
    let q := blockUnitriangularPointLift w U.val p hp
    have hq : q.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val)) = p :=
      AlgHom.ext (blockUnitriangularPointLift_mk w U.val p hp)
    change p ∈ K
    exact hq ▸ hKBlock q
  have hPos (i : b.support) (t : k) : (R i).positivePoint t ∈ K := by
    let v : rootVectorSpace i.val := ⟨e i, he i⟩
    have hv : v ≠ 0 := fun h => he₀ i (congrArg Subtype.val h)
    have hDim : Module.finrank k (rootVectorSpace i.val) = 1 :=
      finrank_rootSpace_eq_one i.val.val (Finset.mem_filter.mp i.val.property).2
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) v hv).mp hDim
      ⟨(R i).positiveDirection, (R i).positive_mem⟩
    have ha' : a • e i = (R i).positiveDirection := congrArg Subtype.val ha
    have hMat : U.val.map ((R i).positivePoint t) = U.val.map ((Polynomial.aeval (a * t)).comp (γ i)) := by
      rw [(R i).positive_matrix, hγ]
      change IsNilpotent.exp (t • ρ (R i).positiveDirection) = IsNilpotent.exp ((a * t) • ρ (e i))
      rw [← ha', LieHom.map_smul, smul_smul, mul_comm t a]
    have hPoint : (R i).positivePoint t = (Polynomial.aeval (a * t)).comp (γ i) := by
      apply AlgHom.ext_of_adjoin_eq_top hGen
      rintro _ ⟨⟨j, l⟩, rfl⟩
      exact congrArg (fun M : Matrix ι ι k => M j l) hMat
    rw [hPoint]
    exact hKSimple i _
  have hnK (i : b.support) : n i ∈ K :=
    K.mul_mem (K.mul_mem (hNeg i 1) (hPos i (-1))) (hNeg i 1)
  have hAct (i : b.support) (z : C) :
      hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (n i) (F z) =
        F (Φ.coreflection i.val z : C) := (R i).coreflection z
  obtain ⟨p, hp, hFlip⟩ :=
    exists_actualCartanFlip_of_simpleRepresentatives c U hΔ hε hGen F b n hAct
  have hN : Subgroup.closure (Set.range n) ≤ K :=
    (Subgroup.closure_le K).mpr (by rintro _ ⟨i, rfl⟩; exact hnK i)
  exact ⟨p, hN hp, pointMatrix_mul_of_actualCartanFlip c U hΔ hε hGen p (F h) w hDiag hFlip⟩

end

end EValuesFactorization
