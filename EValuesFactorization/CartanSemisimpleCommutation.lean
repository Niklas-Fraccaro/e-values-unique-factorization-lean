import Mathlib.Algebra.Lie.Nilpotent
import WideE.HopfLieJordan
import WideE.SemisimpleEigenbasis

/-! Semisimple parts of a nilpotent Lie subalgebra commute in a faithful matrix representation. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra Module WideE
open scoped Matrix TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

section Endomorphisms

variable {k V : Type*} [Field k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private theorem ad_isSemisimple_of_isSemisimple (s : End k V) (hs : s.IsSemisimple) :
    (ad k (End k V) s).IsSemisimple := by
  obtain ⟨b, d, hb⟩ := exists_eigenbasis_of_isSemisimple s hs
  apply isSemisimple_of_eigenbasis _ b.end (fun ij => d ij.1 - d ij.2)
  rintro ⟨i, j⟩
  apply b.ext
  intro l
  simp only [ad_apply, Ring.lie_def, LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply,
    hb, Basis.end_apply_apply, map_smul]
  by_cases h : j = l
  · subst l
    simp only [if_true, hb, sub_smul]
  · simp [h, Ne.symm h]

private theorem commute_semisimplePart_of_ad_pow_apply_eq_zero {x y s n : End k V}
    (hx : x = s + n) (hs : s.IsSemisimple) (hn : IsNilpotent n) (hComm : Commute s n)
    (hxy : ∃ m : ℕ, (ad k (End k V) x ^ m) y = 0) : Commute s y := by
  let F := ad k (End k V) x
  let S := ad k (End k V) s
  have hN : F - S = ad k (End k V) n := by
    change ad k (End k V) x - ad k (End k V) s = _
    rw [hx, LieHom.map_add, add_sub_cancel_left]
  have hF : Commute F S := by
    have hSN : Commute (ad k (End k V) s) (ad k (End k V) n) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, commute_iff_lie_eq.mp hComm, LieHom.map_zero]
    change Commute (ad k (End k V) x) (ad k (End k V) s)
    rw [hx, LieHom.map_add]
    exact (Commute.refl _).add_left hSN.symm
  have hE : y ∈ F.maxGenEigenspace 0 := by
    obtain ⟨m, hm⟩ := hxy
    exact (End.mem_maxGenEigenspace _ _ _).mpr ⟨m, by simpa only [zero_smul, sub_zero] using hm⟩
  have hS : S y = (0 : k) • y :=
    End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hE hF
      (ad_isSemisimple_of_isSemisimple s hs).isFinitelySemisimple (hN ▸ ad_nilpotent_of_nilpotent k hn)
  apply commute_iff_lie_eq.mpr
  change S y = 0
  rw [hS, zero_smul]

end Endomorphisms

section HopfLie

variable {k H ι : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]

local notation "𝔤" => hopfInvariantDerivations k H

/-- In a generating Hopf matrix representation, the semisimple parts of all
elements of a nilpotent Lie subalgebra commute with one another. -/
theorem hopfLieMatrix_semisimple_parts_commute_of_nilpotent (U : Matrix ι ι H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U i j) = ∑ l, U i l ⊗ₜ[k] U l j)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U ij.1 ij.2) = ⊤)
    (C : LieSubalgebra k 𝔤) [LieRing.IsNilpotent C]
    (s n : C → 𝔤) (hSum : ∀ x : C, x.val = s x + n x)
    (hS : ∀ x, End.IsSemisimple (Matrix.toLinAlgEquiv' (hopfLieMatrix U (s x))))
    (hN : ∀ x, IsNilpotent (hopfLieMatrix U (n x)))
    (hComm : ∀ x, ⁅s x, n x⁆ = 0) (x y : C) :
    ⁅s x, s y⁆ = 0 := by
  let A := End k (ι → k)
  let E : Matrix ι ι k ≃ₐ[k] A := Matrix.toLinAlgEquiv'
  let ρ := E.toLieEquiv.toLieHom.comp (hopfLieMatrixHom U hΔ)
  let r := ρ.comp C.incl
  have hr (z : C) : r z = ρ z.val := rfl
  have hSum' (z : C) : r z = ρ (s z) + ρ (n z) := by
    rw [hr, hSum z, LieHom.map_add]
  have hN' (z : C) : IsNilpotent (ρ (n z)) := (hN z).map E.toAlgHom
  have hComm' (z : C) : Commute (ρ (s z)) (ρ (n z)) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, hComm z, LieHom.map_zero]
  have hIter (m : ℕ) : (ad k A (r x) ^ m) (r y) = r ((ad k C x ^ m) y) := by
    induction m with
    | zero => simp
    | succ m ih => simp only [pow_succ', End.mul_apply, ih, ad_apply, LieHom.map_lie]
  obtain ⟨m, hm⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra (R := k) (L := C)
  have hxy : (ad k A (r x) ^ m) (r y) = 0 := by
    rw [hIter, hm x, LinearMap.zero_apply, LieHom.map_zero]
  have hsy := commute_semisimplePart_of_ad_pow_apply_eq_zero
    (hSum' x) (hS x) (hN' x) (hComm' x) ⟨m, hxy⟩
  have hys : (ad k A (r y) ^ 1) (ρ (s x)) = 0 := by
    rw [pow_one, ad_apply]
    exact commute_iff_lie_eq.mp hsy.symm
  have hts := commute_semisimplePart_of_ad_pow_apply_eq_zero
    (hSum' y) (hS y) (hN' y) (hComm' y) ⟨1, hys⟩
  apply E.injective.comp (hopfLieMatrixHom_injective U hΔ hGen)
  change ρ ⁅s x, s y⁆ = ρ 0
  rw [LieHom.map_lie, LieHom.map_zero]
  exact commute_iff_lie_eq.mp hts.symm

end HopfLie

end

end EValuesFactorization
