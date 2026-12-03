import EValuesFactorization.SplitTorusWeightBasis
import WideE.DiagonalDerivationTorus

/-! The weight basis of a specified split torus realizes it as the literal diagonal character torus. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k H W ι : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup W] [Fintype ι] [DecidableEq ι]

/-- In a weight basis of a faithful generating matrix, the diagonal
character lattice identifies with the specified split torus lattice by its
inclusion, and the corresponding literal diagonal quotient is the original
torus quotient under that identification. -/
theorem exists_actualSplitTorus_weightBasis
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (π : H →ₐc[k] MonoidAlgebra k (Multiplicative W)) (hπ : Surjective π) :
    ∃ (P : (Matrix ι ι k)ˣ) (d : ι → W) (e : diagonalCharacterLattice d ≃+ W)
      (f : H →ₐc[k] diagonalWeightAlgebra k d),
      (∀ a, e a = a.val) ∧ Surjective f ∧
      f = (MonoidAlgebra.mapDomainBialgHom k e.symm.toMultiplicative.toMonoidHom).comp π ∧
      ∀ i j, f ((conjugateMatrixUnit P U).val i j) =
        if i = j then diagonalWeightMonomial k d i else 0 := by
  obtain ⟨P, w, hw, hClosure⟩ :=
    exists_splitTorus_weightBasis_of_generatingMatrix U hΔ hε hGen π hπ
  let d (i : ι) := (w i).toAdd
  have hFull (a : W) : a ∈ diagonalCharacterLattice d := by
    change a ∈ AddSubgroup.closure (Set.range d)
    have hRange : Set.range d = Multiplicative.ofAdd ⁻¹' Set.range w := by
      ext z
      change (∃ i, (w i).toAdd = z) ↔ ∃ i, w i = Multiplicative.ofAdd z
      rfl
    rw [hRange, ← Subgroup.toAddSubgroup'_closure, hClosure]
    change Multiplicative.ofAdd a ∈ (⊤ : Subgroup (Multiplicative W))
    exact Subgroup.mem_top _
  let e : diagonalCharacterLattice d ≃+ W :=
    AddEquiv.ofBijective (diagonalCharacterLattice d).subtype
      ⟨Subtype.val_injective, fun a => ⟨⟨a, hFull a⟩, rfl⟩⟩
  let φ := MonoidAlgebra.mapDomainBialgHom k e.symm.toMultiplicative.toMonoidHom
  have hφ : Surjective φ := by
    have h := MonoidAlgebra.domCongr_toAlgHom k k e.symm.toMultiplicative
    change _ = (φ : MonoidAlgebra k (Multiplicative W) →ₐ[k] diagonalWeightAlgebra k d) at h
    intro a
    obtain ⟨b, hb⟩ := (MonoidAlgebra.domCongr k k e.symm.toMultiplicative).surjective a
    exact ⟨b, (DFunLike.congr_fun h b).symm.trans hb⟩
  let f := φ.comp π
  refine ⟨P, d, e, f, fun _ => rfl, hφ.comp hπ, rfl, ?_⟩
  intro i j
  change φ (π ((conjugateMatrixUnit P U).val i j)) = _
  rw [hw]
  split_ifs
  · have hWeight : e.symm (d i) = diagonalCharacter d i := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    change Finsupp.mapDomain e.symm.toMultiplicative (Finsupp.single (w i) 1) =
      Finsupp.single (Multiplicative.ofAdd (diagonalCharacter d i)) 1
    rw [Finsupp.mapDomain_single]
    exact congrArg (fun a => Finsupp.single (Multiplicative.ofAdd a) (1 : k)) hWeight
  · exact map_zero φ

end

end EValuesFactorization
