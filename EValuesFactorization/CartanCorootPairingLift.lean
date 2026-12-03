import EValuesFactorization.CartanCorootPairing
import WideE.HopfLieMap

/-! Literal Cartan tangent lifts determine the integer coroot pairing on its full lattice. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k H W ι : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup W]

set_option maxHeartbeats 1350000 in
/-- A literal diagonal torus Lie lift whose matrix entries are integers
induces the integral pairing on the entire literal character lattice. -/
theorem exists_diagonalWeightPairing_of_CartanLift
    (U : Matrix ι ι H) (d : ι → W)
    (π : H →ₐc[k] diagonalWeightAlgebra k d) (hπ : ∀ i, π (U i i) = diagonalWeightMonomial k d i)
    (D : hopfInvariantDerivations k H) (V : hopfInvariantDerivations k (diagonalWeightAlgebra k d))
    (hLift : hopfInvariantDerivationsMap π V = D) (w : ι → ℤ)
    (hw : ∀ i, hopfLieMatrix U D i i = (w i : k)) :
    ∃ ν : diagonalCharacterLattice d →+ ℤ,
      (∀ a, (ν a : k) = Bialgebra.counitAlgHom k (diagonalWeightAlgebra k d)
        (V.val (MonoidAlgebra.of k _ (Multiplicative.ofAdd a)))) ∧
      (∀ i, ν (diagonalCharacter d i) = w i) ∧
      ∀ i, (ν (diagonalCharacter d i) : k) = hopfLieMatrix U D i i := by
  let Λ := diagonalCharacterLattice d
  let Q := diagonalWeightAlgebra k d
  let ε := Bialgebra.counitAlgHom k Q
  let μ (a : Λ) : Q := MonoidAlgebra.of k _ (Multiplicative.ofAdd a)
  let γ : Λ →+ k :=
    { toFun := fun a => ε (V.val (μ a))
      map_zero' := by
        have hμ : μ 0 = 1 := (MonoidAlgebra.of k _).map_one
        rw [hμ, Derivation.map_one_eq_zero, map_zero]
      map_add' := fun a b => by
        have hμ : μ (a + b) = μ a * μ b := (MonoidAlgebra.of k _).map_mul
          (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
        have hε (x : Λ) : ε (μ x) = 1 := counit_monoidAlgebra_of (Multiplicative.ofAdd x)
        rw [hμ, V.val.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hε, hε, one_mul, one_mul,
          add_comm] }
  have hVal (i : ι) : γ (diagonalCharacter d i) = hopfLieMatrix U D i i := by
    have h := hopfInvariantDerivationsMap_counit π V (U i i)
    rw [hLift, hπ] at h
    exact h.symm
  let Z := Int.castAddHom k
  let V₀ := AddSubgroup.closure (Set.range (diagonalCharacter d))
  have hLe : Λ ≤ V₀.map Λ.subtype := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨diagonalCharacter d i, AddSubgroup.subset_closure (Set.mem_range_self i), rfl⟩
  have hTop (a : Λ) : a ∈ V₀ := by
    obtain ⟨x, hx, h⟩ := AddSubgroup.mem_map.mp (hLe a.prop)
    have h' : x = a := Subtype.ext h
    exact h' ▸ hx
  have hInt : V₀ ≤ Z.range.comap γ := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨w i, ((hVal i).trans (hw i)).symm⟩
  let g : Λ →+ Z.range := γ.codRestrict Z.range fun a => hInt (hTop a)
  let e : ℤ ≃+ Z.range := AddEquiv.ofBijective Z.rangeRestrict
    ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h), Z.rangeRestrict_surjective⟩
  let ν := e.symm.toAddMonoidHom.comp g
  have hν (a : Λ) : (ν a : k) = γ a := congrArg Subtype.val (e.apply_symm_apply (g a))
  exact ⟨ν, hν, fun i => Int.cast_injective ((hν _).trans ((hVal i).trans (hw i))),
    fun i => (hν _).trans (hVal i)⟩

end

end EValuesFactorization
