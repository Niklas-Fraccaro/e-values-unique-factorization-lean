import EValuesFactorization.DerivedAdjointCoordinates
import EValuesFactorization.MatrixHopfCoordinateImage
import EValuesFactorization.HopfInvariantDifferentialTransport
import EValuesFactorization.HopfPointTower
import WideE.AdjointCentralizerTransport
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Relative conjugations descend regularly to the literal derived
adjoint coordinate image. -/

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

namespace EValuesFactorization

universe u v

variable {k H : Type u} {ι η μ : Type v} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype μ] [DecidableEq μ]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

private theorem hopfAntipode_commutes_bialgHom (b : H →ₐc[k] H) (x : H) :
    b (hopfAntipodeAlgHom k H x) = hopfAntipodeAlgHom k H (b x) := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let B := hopfPointPrecompose (A := k) b
  by_contra hn
  obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr hn)
  apply hp
  rw [map_sub]
  exact sub_eq_zero.mpr (AlgHom.congr_fun (map_inv B p).symm x)

set_option maxHeartbeats 3000000 in
/-- An automorphism of the actual relative reductive group sends the same
derived adjoint coordinate algebra into itself. Its restriction is a
regular bialgebra map with the expected coordinate square. -/
theorem exists_derivedAdjointBialgRestriction
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (b : Basis η k (HopfCotangent k H)) (s : Basis μ k 𝔰)
    (c : μ → Matrix ι ι k →ₗ[k] k)
    (hPoint : ∀ (p : H →ₐ[k] k) (i j : μ),
      p (conjugationCoordinateMatrix c (fun j => (hopfLieMatrixHom U.val hΔ) (s j).val) U i j) =
        s.coord i (derivedLieRestriction (hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p).toLieHom
          (s j)))
    (hHopf : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k)
      (conjugationCoordinateMatrix c (fun j => (hopfLieMatrixHom U.val hΔ) (s j).val) U)))
    (q : H →ₐc[k] H) (hq : Bijective (hopfInvariantDerivationsMap q)) :
    let D := matrixHopfCoordinateImage (k := k)
      (conjugationCoordinateMatrix c (fun j => (hopfLieMatrixHom U.val hΔ) (s j).val) U)
    letI : HopfAlgebra k D := hHopf.hopfAlgebra
    ∃ B : D →ₐc[k] D, hHopf.bialgHom.comp B = q.comp hHopf.bialgHom := by
  let M := hopfLieMatrixHom U.val hΔ
  let A := conjugationCoordinateMatrix c (fun j => M (s j).val) U
  let D := matrixHopfCoordinateImage (k := k) A
  letI : HopfAlgebra k D := hHopf.hopfAlgebra
  letI : Group (D →ₐ[k] k) := hopfPointGroup
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  letI : IsDomain D := Function.Injective.isDomain D.val Subtype.val_injective
  letI : Algebra.FiniteType k D := (D.fg_iff_finiteType).mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩)
  let Ad (p : H →ₐ[k] k) := hopfAdjointInvariantDerivationsLieEquiv b U hΔ hε hGen p
  let S (p : H →ₐ[k] k) := derivedLieRestriction (Ad p).toLieHom
  let F := LieEquiv.ofBijective (hopfInvariantDerivationsMap q) hq
  let T := derivedLieRestriction F.toLieHom
  let Ti := derivedLieRestriction F.symm.toLieHom
  let P := LinearMap.toMatrix s s T
  let Pi := LinearMap.toMatrix s s Ti
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let ψ := hopfLiePullback (A := k) (q : H →ₐ[k] H) (BialgHomClass.counitAlgHom_comp q)
  have hF (x : 𝔤) : F x = E (ψ (E.symm x)) :=
    congrFun (hopfInvariantDerivationsMap_eq_cotangentPullback q) x
  have hNatural (p : H →ₐ[k] k) (x : 𝔤) : F (Ad p x) = Ad (p.comp (q : H →ₐ[k] H)) (F x) := by
    rw [hF, hF, hopfAdjointInvariantDerivationsLieEquiv_apply, E.symm_apply_apply,
      hopfLiePullback_adjoint_bialg, hopfAdjointInvariantDerivationsLieEquiv_apply, E.symm_apply_apply]
  have hMat (p : H →ₐ[k] k) : A.map p = LinearMap.toMatrix s s (S p) := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    exact hPoint p i j
  have hCov (p : H →ₐ[k] k) : A.map (p.comp (q : H →ₐ[k] H)) = P * A.map p * Pi := by
    have hAct : S (p.comp (q : H →ₐ[k] H)) = (T.comp (S p)).comp Ti := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change Ad (p.comp (q : H →ₐ[k] H)) x.val = F (Ad p (F.symm x.val))
      rw [hNatural p, F.apply_symm_apply]
    rw [hMat, hMat, hAct, LinearMap.toMatrix_comp s s s, LinearMap.toMatrix_comp s s s]
  let C := (P.map (algebraMap k H)) * A * (Pi.map (algebraMap k H))
  have hUniversal : A.map (q : H →ₐ[k] H) = C := by
    apply Matrix.ext
    intro i j
    by_contra hn
    obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr hn)
    apply hp
    rw [map_sub]
    apply sub_eq_zero.mpr
    let e := p.toRingHom.mapMatrix (m := μ)
    have hP : e (P.map (algebraMap k H)) = P := Matrix.ext fun i j => p.commutes (P i j)
    have hPi : e (Pi.map (algebraMap k H)) = Pi := Matrix.ext fun i j => p.commutes (Pi i j)
    have hC : e C = P * A.map p * Pi := by
      change e (P.map (algebraMap k H) * A * Pi.map (algebraMap k H)) = _
      rw [map_mul e, map_mul e, hP, hPi]
      rfl
    exact congrArg (fun Z : Matrix μ μ k => Z i j) ((hCov p).trans hC.symm)
  have hA (i j : μ) : A i j ∈ D := Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
  have hPos (i j : μ) : q (A i j) ∈ D := by
    rw [show q (A i j) = C i j from congrArg (fun Z : Matrix μ μ H => Z i j) hUniversal]
    change (P.map (algebraMap k H) * A * Pi.map (algebraMap k H)) i j ∈ D
    rw [Matrix.mul_apply]
    refine D.sum_mem fun l _ => D.mul_mem ?_ (D.algebraMap_mem (Pi l j))
    rw [Matrix.mul_apply]
    exact D.sum_mem fun m _ => D.mul_mem (D.algebraMap_mem (P i m)) (hA m l)
  have hStay : D ≤ D.comap (q : H →ₐ[k] H) := by
    apply Algebra.adjoin_le
    rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact hPos i j
    · change q (hopfAntipodeAlgHom k H (A i j)) ∈ D
      rw [hopfAntipode_commutes_bialgHom]
      exact hHopf.antipode ⟨_, hPos i j⟩
  let B : D →ₐ[k] D := ((q : H →ₐ[k] H).comp D.val).codRestrict D fun x => hStay x.property
  let R := hopfPointPrecompose (A := k) hHopf.bialgHom
  let Q := hopfPointPrecompose (A := k) q
  have hE (p : H →ₐ[k] k) : (R p).comp B = R (Q p) := rfl
  have hOne : (Bialgebra.counitAlgHom k D).comp B = Bialgebra.counitAlgHom k D := by
    simpa only [map_one] using hE (1 : H →ₐ[k] k)
  have hSurj : Surjective R :=
    hopfPointRestriction_surjective_of_injective hHopf.bialgHom Subtype.val_injective
  have hMul (p q : D →ₐ[k] k) :
      (hopfPointMul p q).comp B = hopfPointMul (p.comp B) (q.comp B) := by
    obtain ⟨u, rfl⟩ := hSurj p
    obtain ⟨v, rfl⟩ := hSurj q
    change (R u * R v).comp B = (R u).comp B * (R v).comp B
    calc
      (R u * R v).comp B = (R (u * v)).comp B := congrArg (fun p => p.comp B) (map_mul R u v).symm
      _ = R (Q (u * v)) := hE (u * v)
      _ = R (Q u) * R (Q v) := (congrArg R (map_mul Q u v)).trans (map_mul R (Q u) (Q v))
      _ = _ := congrArg₂ (· * ·) (hE u).symm (hE v).symm
  exact ⟨bialgHom_of_groupPoints B hOne hMul, BialgHom.ext fun x => rfl⟩

end EValuesFactorization
