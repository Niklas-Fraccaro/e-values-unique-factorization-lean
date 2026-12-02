import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Ascending spaces of linear coordinates generate a polynomial algebra.
This is the linear-coordinate passage used for the unipotent part of Theorem 9. -/

namespace EValuesFactorization

noncomputable section

open Function

universe uA

variable {k ι κ : Type*} {A : Type uA} [Field k] [CommRing A] [Algebra k A]

private theorem aeval_linearCombination (v : ι → A) (c : ι →₀ k) :
    MvPolynomial.aeval (R := k) v (Finsupp.linearCombination k MvPolynomial.X c) =
      Finsupp.linearCombination k v c := by
  have h : (MvPolynomial.aeval (R := k) v).toLinearMap.comp
      (Finsupp.linearCombination k MvPolynomial.X) = Finsupp.linearCombination k v := by
    apply Finsupp.lhom_ext
    intro i a
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, AlgHom.toLinearMap_apply,
      map_smul, MvPolynomial.aeval_X]
  exact LinearMap.congr_fun h c

/-- Substitution by linear forms is injective when the linear map on the
spaces of formal linear combinations is injective. -/
theorem mvPolynomial_aeval_linearForms_injective
    (f : (κ →₀ k) →ₗ[k] (ι →₀ k)) (hf : Injective f) :
    Injective (MvPolynomial.aeval (R := k) (fun j : κ =>
      Finsupp.linearCombination k (MvPolynomial.X (R := k)) (f (Finsupp.single j 1)))) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let σ : MvPolynomial κ k →ₐ[k] MvPolynomial ι k :=
    MvPolynomial.aeval (fun j => Finsupp.linearCombination k MvPolynomial.X (f (Finsupp.single j 1)))
  let τ : MvPolynomial ι k →ₐ[k] MvPolynomial κ k :=
    MvPolynomial.aeval (fun i => Finsupp.linearCombination k MvPolynomial.X (g (Finsupp.single i 1)))
  have hτ (c : ι →₀ k) : τ (Finsupp.linearCombination k MvPolynomial.X c) =
      Finsupp.linearCombination k MvPolynomial.X (g c) := by
    dsimp only [τ]
    rw [aeval_linearCombination]
    have h : Finsupp.linearCombination k
        (fun i => Finsupp.linearCombination k (MvPolynomial.X (R := k)) (g (Finsupp.single i 1))) =
        (Finsupp.linearCombination k (MvPolynomial.X (R := k))).comp g := by
      apply Finsupp.lhom_ext
      intro i a
      rw [Finsupp.linearCombination_single, LinearMap.comp_apply,
        ← Finsupp.smul_single_one i a, map_smul, map_smul]
    exact LinearMap.congr_fun h c
  have hστ : τ.comp σ = AlgHom.id k (MvPolynomial κ k) := by
    apply MvPolynomial.algHom_ext
    intro j
    change τ (σ (MvPolynomial.X j)) = MvPolynomial.X j
    dsimp only [σ]
    rw [MvPolynomial.aeval_X, hτ]
    have hgf : g (f (Finsupp.single j 1)) = Finsupp.single j 1 :=
      LinearMap.congr_fun hg (Finsupp.single j 1)
    rw [hgf, Finsupp.linearCombination_single, one_smul]
  have hinv : LeftInverse τ σ := fun x => DFunLike.congr_fun hστ x
  exact hinv.injective

/-- A linearly independent family in a space with algebraically independent
linear coordinates is algebraically independent in the ambient algebra. -/
theorem algebraicIndependent_of_basis_linearCoordinates {V : Submodule k A}
    (b : Basis ι k V) (hb : AlgebraicIndependent k (fun i => (b i : A)))
    (v : κ → V) (hv : LinearIndependent k v) :
    AlgebraicIndependent k (fun j => (v j : A)) := by
  let f : (κ →₀ k) →ₗ[k] (ι →₀ k) := b.repr.toLinearMap.comp (Finsupp.linearCombination k v)
  have hf : Injective f :=
    b.repr.injective.comp (linearIndependent_iff_injective_finsuppLinearCombination.mp hv)
  let σ : MvPolynomial κ k →ₐ[k] MvPolynomial ι k :=
    MvPolynomial.aeval (fun j => Finsupp.linearCombination k MvPolynomial.X (f (Finsupp.single j 1)))
  have h : (MvPolynomial.aeval (fun i => (b i : A))).comp σ =
      MvPolynomial.aeval (fun j => (v j : A)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, σ, MvPolynomial.aeval_X, aeval_linearCombination]
    change Finsupp.linearCombination k (V.subtype ∘ b) (f (Finsupp.single j 1)) = v j
    rw [← LinearMap.map_finsupp_linearCombination]
    change V.subtype (Finsupp.linearCombination k b (b.repr
      (Finsupp.linearCombination k v (Finsupp.single j 1)))) = v j
    rw [Finsupp.linearCombination_single, one_smul, b.linearCombination_repr]
    rfl
  rw [algebraicIndependent_iff_injective_aeval, ← h]
  exact (algebraicIndependent_iff_injective_aeval.mp hb).comp
    (mvPolynomial_aeval_linearForms_injective f hf)

variable {J : Type*} {I : ℕ → Type*}

/-- A basis of the union of an ascending sequence of polynomial coordinate
spaces is algebraically independent. -/
theorem algebraicIndependent_iSup_linearCoordinates
    (V : ℕ → Submodule k A) (hV : Monotone V)
    (b : ∀ n, Basis (I n) k (V n))
    (hb : ∀ n, AlgebraicIndependent k (fun i => (b n i : A)))
    (d : Basis J k ↥(⨆ n, V n)) : AlgebraicIndependent k (fun j => (d j : A)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  have hcover (j : s) : ∃ n, (d j.val : A) ∈ V n :=
    (Submodule.mem_iSup_of_directed V hV.directed_le).mp (d j.val).property
  choose n hn using hcover
  letI : Fintype s := hs.fintype
  let N := Finset.univ.sup n
  let v (j : s) : V N := ⟨d j.val, hV (Finset.le_sup (f := n) (Finset.mem_univ j)) (hn j)⟩
  have hv : LinearIndependent k v := by
    apply LinearIndependent.of_comp (Submodule.inclusion (le_iSup V N))
    exact d.linearIndependent.comp (fun j : s => j.val) Subtype.val_injective
  exact algebraicIndependent_of_basis_linearCoordinates (b N) (hb N) v hv

/-- The algebra generated by all the stages is a polynomial algebra on a
basis of the union of their linear coordinate spaces. -/
def polynomialAlgebraOfLinearCoordinateUnion
    (V : ℕ → Submodule k A) (hV : Monotone V)
    (b : ∀ n, Basis (I n) k (V n))
    (hb : ∀ n, AlgebraicIndependent k (fun i => (b n i : A)))
    (d : Basis J k ↥(⨆ n, V n)) :
    MvPolynomial J k ≃ₐ[k] ↥(⨆ n, Algebra.adjoin k (V n : Set A)) := by
  let e := (algebraicIndependent_iSup_linearCoordinates V hV b hb d).aevalEquiv
  have hspan : Submodule.span k (Set.range (fun j => (d j : A))) = ⨆ n, V n := by
    rw [show (Set.range (fun j => (d j : A))) =
        (⨆ n, V n).subtype '' Set.range d from Set.range_comp _ _,
      ← Submodule.map_span, d.span_eq, Submodule.map_subtype_top]
  have hUnion : Algebra.adjoin k (Set.range (fun j => (d j : A))) =
      ⨆ n, Algebra.adjoin k (V n : Set A) := by
    rw [← Algebra.adjoin_span, hspan, Submodule.coe_iSup_of_directed V hV.directed_le,
      Algebra.adjoin_iUnion]
  exact e.trans (Subalgebra.equivOfEq _ _ hUnion)

theorem polynomialAlgebraOfLinearCoordinateUnion_X
    (V : ℕ → Submodule k A) (hV : Monotone V)
    (b : ∀ n, Basis (I n) k (V n))
    (hb : ∀ n, AlgebraicIndependent k (fun i => (b n i : A)))
    (d : Basis J k ↥(⨆ n, V n)) (j : J) :
    (polynomialAlgebraOfLinearCoordinateUnion V hV b hb d (MvPolynomial.X j) : A) = d j := by
  change MvPolynomial.aeval (R := k) (fun i => (d i : A)) (MvPolynomial.X j) = d j
  rw [MvPolynomial.aeval_X]

/-- Polynomial coordinates of a specified stage can be retained as variables
of the polynomial algebra at the union. -/
theorem exists_polynomialAlgebraOfLinearCoordinateUnion_extend_stage
    (V : ℕ → Submodule k A) (hV : Monotone V)
    (b : ∀ n, Basis (I n) k (V n))
    (hb : ∀ n, AlgebraicIndependent k (fun i => (b n i : A))) (n : ℕ) :
    ∃ (C : Type uA) (e : MvPolynomial (I n ⊕ C) k ≃ₐ[k] ↥(⨆ m, Algebra.adjoin k (V m : Set A))),
      ∀ i : I n, (e (MvPolynomial.X (Sum.inl i)) : A) = b n i := by
  classical
  let l : V n →ₗ[k] ↥(⨆ m, V m) := Submodule.inclusion (le_iSup V n)
  let v : I n → ↥(⨆ m, V m) := l ∘ b n
  have hv : LinearIndependent k v :=
    (b n).linearIndependent.map' l (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  refine ⟨↥(Basis.sumExtendIndex hv), polynomialAlgebraOfLinearCoordinateUnion V hV b hb
    (Basis.sumExtend hv), fun i => ?_⟩
  rw [polynomialAlgebraOfLinearCoordinateUnion_X]
  have hi : Basis.sumExtend hv (Sum.inl i) = v i := by
    simp only [Basis.sumExtend, Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumDiffSubset_apply_inl, Basis.extend_apply_self]
    rfl
  exact congrArg Subtype.val hi

end

end EValuesFactorization
