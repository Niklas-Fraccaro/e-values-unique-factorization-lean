import EValuesFactorization.FormalCoverLevelt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Laurent prefactors descend from the diagonal deck columns of a formal frame. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Polynomial Matrix

variable {k : Type*} [Field k]

/-- In the deck weight basis, the Laurent matrix unit is a pullback from the
original coordinate times the diagonal monomials of the covering coordinate. -/
theorem exists_formalLaurentPrefactor_of_deckColumns
    {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ} (hq : 0 < q)
    (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (w : I → ℤ)
    (P : (Matrix I I k⸨X⸩)ˣ)
    (hP : ∀ i j, formalLaurentRescale ζ (P.val i j) = (ζ : k) ^ w j • P.val i j) :
    ∃ F : (Matrix I I k⸨X⸩)ˣ,
      P.val = F.val.map (TateDisk.formalLaurentExpand k q hq) * Matrix.diagonal (fun j => single (w j) 1) := by
  have hDesc (i j : I) := exists_formalLaurentExpand_of_rescale_eigen hq ζ hζ (w j) (P.val i j) (hP i j)
  choose f hf using hDesc
  let F : Matrix I I k⸨X⸩ := f
  let E := TateDisk.formalLaurentExpand k q hq
  have hFactor : P.val = E.mapMatrix F * Matrix.diagonal (fun j => single (w j) 1) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    exact (hf i j).trans (mul_comm _ _)
  have hDet : Matrix.det F ≠ 0 := by
    intro h
    have hPDet : Matrix.det P.val ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit).ne_zero
    apply hPDet
    rw [hFactor, Matrix.det_mul, ← RingHom.map_det, h, map_zero, zero_mul]
  have hUnit : IsUnit F := (Matrix.isUnit_iff_isUnit_det F).mpr (isUnit_iff_ne_zero.mpr hDet)
  exact ⟨hUnit.unit, by
    change P.val = E.mapMatrix hUnit.unit.val * _
    rw [hUnit.unit_spec]
    exact hFactor⟩

/-- The logarithm-zero evaluation of a deck-diagonal formal frame has an
ordinary Laurent prefactor with an inverse in the original coordinate. -/
theorem exists_formalLaurentPrefactor_of_diagonalCoverFrame
    {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ} (hq : 0 < q)
    (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (w : I → ℤ)
    (Y : (Matrix I I ((k⸨X⸩)[X]))ˣ)
    (hY : Y.val.map (formalLogRescale ζ) =
      Y.val * Matrix.diagonal (fun j => algebraMap k ((k⸨X⸩)[X]) ((ζ : k) ^ w j))) :
    ∃ F : (Matrix I I k⸨X⸩)ˣ,
      Polynomial.constantCoeff.mapMatrix Y.val =
        F.val.map (TateDisk.formalLaurentExpand k q hq) * Matrix.diagonal (fun j => single (w j) 1) := by
  let r := Polynomial.constantCoeff (R := k⸨X⸩)
  let P := Units.map r.mapMatrix.toMonoidHom Y
  have hP (i j : I) : formalLaurentRescale ζ (P.val i j) = (ζ : k) ^ w j • P.val i j := by
    have h := congrArg (fun M : Matrix I I ((k⸨X⸩)[X]) => r (M i j)) hY
    change r ((Y.val i j).map (formalLaurentRescale ζ)) =
      r ((Y.val * Matrix.diagonal (fun l => algebraMap k ((k⸨X⸩)[X]) ((ζ : k) ^ w l))) i j) at h
    rw [Matrix.mul_diagonal, map_mul, formalLaurentLog_algebraMap] at h
    have hr (c : k) : r (Polynomial.C (single (0 : ℤ) c)) = algebraMap k k⸨X⸩ c := by
      change (Polynomial.C (single (0 : ℤ) c)).coeff 0 = _
      rw [Polynomial.coeff_C_zero, LaurentSeries.algebraMap_apply, C_apply]
    rw [hr] at h
    have hLeft (b : (k⸨X⸩)[X]) : r (b.map (formalLaurentRescale ζ)) =
        formalLaurentRescale ζ (r b) := Polynomial.coeff_map _ _
    rw [hLeft, mul_comm, LaurentSeries.algebraMap_apply] at h
    simpa only [HahnSeries.C_mul_eq_smul] using h
  exact exists_formalLaurentPrefactor_of_deckColumns hq ζ hζ w P hP

end EValuesFactorization
