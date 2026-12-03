import EValuesFactorization.FormalCoverLevelt
import WideE.SemisimpleEigenbasis

/-! Phase weights and finite deck weights admit one common basis. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1300000 in
/-- A finite-order deck matrix preserving the phase spaces has a
diagonalization in which the phases remain diagonal. -/
theorem exists_infinityPhaseDeckDiagonalization
    {q : ℕ} (hq : 0 < q) (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q)
    (G : Matrix ι ι k) (hG : G ^ q = 1) (phase : ι → k)
    (hComm : Commute G (Matrix.diagonal phase)) :
    ∃ (P : (Matrix ι ι k)ˣ) (phase' : ι → k) (w : ι → Fin q),
      G * P.val = P.val * Matrix.diagonal (fun j => (ζ : k) ^ (w j).val) ∧
      Matrix.diagonal phase * P.val = P.val * Matrix.diagonal phase' := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  let E : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := Matrix.toLinAlgEquiv'
  let X : Bool → Matrix ι ι k := fun b => cond b (Matrix.diagonal phase) G
  let std := Pi.basisFun k ι
  have hOrder : E G ^ q = 1 := by simpa only [map_pow, map_one] using congrArg E hG
  have hSep : ((Polynomial.X : k[X]) ^ q - Polynomial.C 1).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hq.ne') one_ne_zero
  have hSemiG : (E G).IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hSep.squarefree
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, Polynomial.aeval_C, hOrder,
      Algebra.algebraMap_eq_smul_one, one_smul, sub_self]
  have hSemiPhase : (E (Matrix.diagonal phase)).IsSemisimple := by
    apply isSemisimple_of_eigenbasis _ std phase
    intro j
    change (Matrix.diagonal phase) *ᵥ (std j) = phase j • std j
    simp only [std, Pi.basisFun_apply, Matrix.diagonal_mulVec_single, mul_one]
    ext i
    simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hX (r s : Bool) : Commute (X r) (X s) := by
    cases r <;> cases s
    · exact Commute.refl _
    · exact hComm
    · exact hComm.symm
    · exact Commute.refl _
  have hSemi (r : Bool) : (E (X r)).IsSemisimple := by
    cases r
    · exact hSemiG
    · exact hSemiPhase
  obtain ⟨b₀, d₀, hb₀⟩ := exists_simultaneousEigenbasis_of_isSemisimple (fun r => E (X r))
    (fun r s => (hX r s).map E.toAlgHom) hSemi
  let re := b₀.indexEquiv std
  let b := b₀.reindex re
  let d (i : ι) := d₀ (re.symm i)
  have hb (i : ι) (r : Bool) : E (X r) (b i) = d i r • b i := by
    simpa only [b, d, Basis.reindex_apply] using hb₀ (re.symm i) r
  let P : (Matrix ι ι k)ˣ :=
    ⟨std.toMatrix b, b.toMatrix std, std.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip std⟩
  have hD (r : Bool) : P.inv * X r * P.val = Matrix.diagonal (fun j => d j r) := by
    change b.toMatrix std * X r * std.toMatrix b = _
    have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b std b std
      (Matrix.toLin std std (X r))
    rw [LinearMap.toMatrix_toLin] at h
    rw [h, Matrix.toLin_eq_toLin']
    ext i j
    rw [LinearMap.toMatrix_apply, show Matrix.toLin' (X r) (b j) = d j r • b j from hb j r,
      map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  have hRight (r : Bool) : X r * P.val = P.val * Matrix.diagonal (fun j => d j r) := by
    rw [← hD r, ← mul_assoc, ← mul_assoc, show P.val * P.inv = 1 from P.mul_inv, one_mul]
  have hRoot (j : ι) : (d j false) ^ q = 1 := by
    have hPow (n : ℕ) : ((E G) ^ n) (b j) = (d j false) ^ n • b j := by
      induction n with
      | zero => simp
      | succ n h =>
        rw [pow_succ', Module.End.mul_apply, h, map_smul,
          show E G (b j) = d j false • b j from hb j false, smul_smul, pow_succ]
    have h := hPow q
    rw [hOrder, Module.End.one_apply] at h
    exact (smul_left_injective k (b.ne_zero j) ((one_smul k (b j)).trans h)).symm
  have hRoots (j : ι) : ∃ n < q, (ζ : k) ^ n = d j false := hζ.eq_pow_of_pow_eq_one (hRoot j)
  choose n hn hpow using hRoots
  refine ⟨P, fun j => d j true, fun j => ⟨n j, hn j⟩, ?_, hRight true⟩
  simpa only [hpow] using hRight false

end EValuesFactorization
