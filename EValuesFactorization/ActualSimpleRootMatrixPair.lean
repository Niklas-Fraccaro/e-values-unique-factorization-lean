import EValuesFactorization.PrincipalBlockDirections
import EValuesFactorization.PrincipalSimpleRootCoordinate

/-! Simple Lie root pairs and their integral diagonal coroot in the faithful matrix representation. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct
universe u

variable {k H : Type u} {J ι : Type*} [Field k] [CharZero k] [Field J] [CharZero J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "Φ" => LieAlgebra.IsKilling.rootSystem
local notation "Mat" => Matrix ι ι k
local notation "MatJ" => Matrix ι ι J

private theorem isSl2Triple_map_of_injective
    {L L' : Type*} [LieRing L] [LieAlgebra k L] [LieRing L'] [LieAlgebra k L']
    (f : L →ₗ⁅k⁆ L') (hf : Injective f) {h e x : L} (ht : IsSl2Triple h e x) :
    IsSl2Triple (f h) (f e) (f x) := by
  refine ⟨fun hh => ht.h_ne_zero (hf (hh.trans f.map_zero.symm)), ?_, ?_, ?_⟩
  · rw [← f.map_lie, ht.lie_e_f]
  · rw [← f.map_lie, ht.lie_h_e_nsmul, two_nsmul, f.map_add, two_nsmul]
  · rw [← f.map_lie, ht.lie_h_f_nsmul, f.map_neg, two_nsmul, f.map_add, two_nsmul]

set_option maxHeartbeats 3200000 in
/-- The given simple root supplies a nonzero pair of actual Lie directions,
whose faithful matrices form an integral coroot triple over any coefficient field. -/
theorem exists_actualSimpleRootMatrixPair
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d)
    (i : C.root) :
    ∃ (e f : S) (r : C.root) (u : ι → ℤ),
      (Φ C).root r = -(Φ C).root i ∧ e ∈ rootVectorSpace i ∧ e ≠ 0 ∧
      f ∈ rootVectorSpace r ∧ f ≠ 0 ∧
      hopfLieMatrix U.val (S.incl ((Φ C).coroot i : C)) = Matrix.diagonal (fun j => (u j : k)) ∧
      IsSl2Triple (Matrix.diagonal (fun j => (u j : J)))
        ((hopfLieMatrix U.val (S.incl e)).map (algebraMap k J))
        ((hopfLieMatrix U.val (S.incl f)).map (algebraMap k J)) := by
  let ρ := (hopfLieMatrixHom U.val hΔ).comp S.incl
  let M : Mat →ₐ[k] MatJ := (Algebra.ofId k J).mapMatrix
  let ρJ := M.toLieHom.comp ρ
  have hρ : Injective ρ := (hopfLieMatrixHom_injective U.val hΔ hGen).comp Subtype.val_injective
  have hM : Injective M := fun _ _ h => Matrix.ext fun j l =>
    (algebraMap k J).injective (congrArg (fun X : MatJ => X j l) h)
  have hρJ : Injective ρJ := hM.comp hρ
  let ϕ := Φ C
  let a : Weight k C S := i.val
  have ha : a.IsNonZero := (Finset.mem_filter.mp i.property).2
  obtain ⟨z, e, f, hz, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero ha
  let z₀ := ϕ.coroot i
  have hz₀ : z = (z₀ : S) := hz.h_eq_coroot ha he hf
  obtain ⟨d, hd⟩ := hCartanDiagonal z₀
  have hzDiag : hopfLieMatrix U.val (z : g) = Matrix.diagonal d := by
    change hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d
    rw [hz₀]
    exact hd
  obtain ⟨u, hu⟩ := integralRepresentationWeights (k := k) U hΔ S hz d hzDiag
  have hCoroot : ρ (z₀ : S) = Matrix.diagonal (fun j => (u j : k)) :=
    hd.trans (congrArg Matrix.diagonal (funext hu))
  have hCorootJ : M (ρ z) = Matrix.diagonal (fun j => (u j : J)) := by
    rw [hz₀, hCoroot]
    ext j l
    by_cases hjl : j = l <;> simp [M, hjl]
  have hSl2 : IsSl2Triple (Matrix.diagonal (fun j => (u j : J))) (ρJ e) (ρJ f) := by
    rw [← hCorootJ]
    exact isSl2Triple_map_of_injective ρJ hρJ hz
  obtain ⟨r, hr⟩ := ϕ.neg_root_mem i
  have hfR : f ∈ rootVectorSpace r := by
    change f ∈ rootSpace C (((ϕ.root r : C →ₗ[k] k) : C → k))
    rw [hr]
    exact hf
  exact ⟨e, f, r, u, hr, he, hz.e_ne_zero, hfR, hz.f_ne_zero, hCoroot, hSl2⟩

end

end EValuesFactorization
