import EValuesFactorization.FormalDeckHorizontal
import WideE.SemisimpleEigenbasis
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Basis

/-! Rational weights for the formal cover frame in the original coordinate. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped LaurentSeries Polynomial Matrix

variable {k : Type*} [Field k]

private theorem formalLaurentRescale_powerCover (ζ : kˣ) {q : ℕ} (hq : 0 < q)
    (hζ : (ζ : k) ^ q = 1) (a : k⸨X⸩) :
    formalLaurentRescale ζ (TateDisk.formalLaurentExpand k q hq a) =
      TateDisk.formalLaurentExpand k q hq a := by
  apply HahnSeries.ext
  funext n
  rw [formalLaurentRescale_coeff]
  by_cases hn : n ∈ Set.range (fun j : ℤ => (q : ℤ) * j)
  · obtain ⟨j, rfl⟩ := hn
    rw [zpow_mul, zpow_natCast, hζ, one_zpow, one_mul]
  · rw [TateDisk.formalLaurentExpand_coeff_notin_range q hq a hn, mul_zero]

/-- In the presence of a primitive root of unity, a finite-order deck matrix
diagonalizes with explicit integer weights between zero and the cover degree. -/
theorem exists_formalCoverDeckWeights [CharZero k] [IsAlgClosed k]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : 0 < q)
    (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (G : Matrix ι ι k) (hG : G ^ q = 1) :
    ∃ (P : (Matrix ι ι k)ˣ) (j : ι → Fin q),
      P.inv * G * P.val = Matrix.diagonal (fun i => (ζ : k) ^ (j i).val) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  let E : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := Matrix.toLinAlgEquiv'
  have hOrder : E G ^ q = 1 := by
    simpa only [map_pow, map_one] using congrArg E hG
  have hSep : ((Polynomial.X : k[X]) ^ q - Polynomial.C 1).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hq.ne') one_ne_zero
  have hSemi : (E G).IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hSep.squarefree
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, Polynomial.aeval_C, hOrder,
      Algebra.algebraMap_eq_smul_one, one_smul, sub_self]
  obtain ⟨b₀, d₀, hb₀⟩ := exists_eigenbasis_of_isSemisimple (E G) hSemi
  let std := Pi.basisFun k ι
  let re := b₀.indexEquiv std
  let b := b₀.reindex re
  let d (i : ι) := d₀ (re.symm i)
  have hb (i : ι) : E G (b i) = d i • b i := by
    simpa only [b, d, Basis.reindex_apply] using hb₀ (re.symm i)
  let P : (Matrix ι ι k)ˣ :=
    ⟨std.toMatrix b, b.toMatrix std, std.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip std⟩
  have hDiagonal : P.inv * G * P.val = Matrix.diagonal d := by
    change b.toMatrix std * G * std.toMatrix b = _
    have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b std b std
      (Matrix.toLin std std G)
    rw [LinearMap.toMatrix_toLin] at h
    rw [h, Matrix.toLin_eq_toLin']
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply, show Matrix.toLin' G (b j) = d j • b j from hb j,
      map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  have hDp : (Matrix.diagonal d) ^ q = 1 := by
    have hPres (r : ℕ) : (P.inv * G * P.val) ^ r = P.inv * G ^ r * P.val := by
      induction r with
      | zero =>
        rw [pow_zero, pow_zero, mul_one]
        exact P.inv_mul.symm
      | succ r hr =>
        rw [pow_succ, hr, pow_succ]
        calc
          _ = P.inv * (G ^ r * ((P.val * P.inv) * G)) * P.val := by simp only [mul_assoc]
          _ = _ := by rw [show P.val * P.inv = 1 from P.mul_inv, one_mul]
    rw [← hDiagonal, hPres, hG, mul_one]
    exact P.inv_mul
  have hWi (i : ι) : ∃ n < q, (ζ : k) ^ n = d i := by
    apply hζ.eq_pow_of_pow_eq_one
    have h := congrArg (fun M : Matrix ι ι k => M i i) hDp
    change ((Matrix.diagonal d) ^ q) i i = (1 : Matrix ι ι k) i i at h
    rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
    exact h
  choose n hn hval using hWi
  refine ⟨P, fun i => ⟨n i, hn i⟩, ?_⟩
  rw [hDiagonal]
  exact congrArg Matrix.diagonal (funext fun i => (hval i).symm)

/-- A horizontal frame for a connection in the original coordinate has a
constant deck action with rational weights represented by integers modulo q. -/
theorem exists_formalCoverDeckWeights_of_frame [CharZero k] [IsAlgClosed k]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : 0 < q)
    (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q)
    (A : Matrix ι ι (LaurentSeries k)) (Y : (Matrix ι ι ((k⸨X⸩)[X]))ˣ)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val =
      (A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C * Y.val) :
    ∃ (G : Matrix ι ι k) (P : (Matrix ι ι k)ˣ) (j : ι → Fin q),
      Y.val.map (formalLogRescale ζ) = Y.val * G.map (algebraMap k ((k⸨X⸩)[X])) ∧
      P.inv * G * P.val = Matrix.diagonal (fun i => (ζ : k) ^ (j i).val) := by
  let A' := A.map (TateDisk.formalLaurentExpand k q hq)
  have hA' : A'.map (formalLaurentRescale ζ) = A' :=
    Matrix.ext fun i j => formalLaurentRescale_powerCover ζ hq hζ.pow_eq_one (A i j)
  obtain ⟨G, hG, hGY⟩ := exists_formalCoverDeckTransition_of_root ζ q hq.ne' hζ.pow_eq_one A' Y hA' hY
  obtain ⟨P, j, hP⟩ := exists_formalCoverDeckWeights hq ζ hζ G hG
  exact ⟨G, P, j, hGY, hP⟩

end EValuesFactorization
