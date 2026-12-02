import EValuesFactorization.PolynomialCoordinateUnion
import EValuesFactorization.UnitriangularPolynomialCoordinates
import Mathlib.LinearAlgebra.Dual.Basis

/-! A union of unitriangular coordinate algebras is polynomial in the
ascending spaces of its regular linear logarithmic coordinates. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

universe u

variable {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [Algebra k A]

set_option maxHeartbeats 600000 in
/-- Natural logarithmic coordinates make the union polynomial. The logarithmic
basis coordinates at any chosen stage can be retained as individual variables. -/
theorem exists_polynomialAlgebra_of_unitriangularCoordinateTower
    (H : ℕ → Type u) [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
    (s d : ℕ → ℕ) (P : ∀ n, UnitriangularHopfPresentation k (H n) (s n))
    (B : ∀ n, Basis (Fin (d n)) k (hopfInvariantDerivations k (H n)))
    (j : ∀ n, H n →ₐc[k] H (n + 1)) (f : ∀ n, H n →ₐ[k] A)
    (hInj : ∀ n, Injective (f n))
    (hComp : ∀ n, (f (n + 1)).comp (j n : H n →ₐ[k] H (n + 1)) = f n)
    (hTop : (⨆ n, (f n).range) = ⊤) (n₀ : ℕ) :
    ∃ (J : Type u) (e : MvPolynomial (Fin (d n₀) ⊕ J) k ≃ₐ[k] A),
      ∀ i, e (MvPolynomial.X (.inl i)) = f n₀ ((P n₀).logarithmCoordinates ((B n₀).coord i)) := by
  let ρ (n : ℕ) := (f n).toLinearMap.comp (P n).logarithmCoordinates
  let V (n : ℕ) := LinearMap.range (ρ n)
  have hρ (n : ℕ) : Injective (ρ n) := (hInj n).comp (P n).logarithmCoordinates_injective
  let b (n : ℕ) : Basis (Fin (d n)) k (V n) :=
    (B n).dualBasis.map (LinearEquiv.ofInjective (ρ n) (hρ n))
  have hb (n : ℕ) (i : Fin (d n)) :
      (b n i : A) = f n ((P n).logarithmCoordinates ((B n).coord i)) := by
    change ρ n ((B n).dualBasis i) = _
    have h : (B n).dualBasis i = (B n).coord i :=
      LinearMap.ext fun D => (B n).dualBasis_apply i D
    rw [h]
    rfl
  have hV : Monotone V := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨ℓ, rfl⟩
    refine ⟨ℓ.comp (hopfInvariantDerivationsMap (j n)).toLinearMap, ?_⟩
    change f (n + 1) ((P (n + 1)).logarithmCoordinates
      (ℓ.comp (hopfInvariantDerivationsMap (j n)).toLinearMap)) = f n ((P n).logarithmCoordinates ℓ)
    rw [← (P (n + 1)).logarithmCoordinates_natural (P n) (j n) ℓ]
    exact DFunLike.congr_fun (hComp n) ((P n).logarithmCoordinates ℓ)
  have hIndep (n : ℕ) : AlgebraicIndependent k (fun i => (b n i : A)) := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    have h : MvPolynomial.aeval (R := k) (fun i => (b n i : A)) =
        (f n).comp ((P n).logarithmPolynomialMap (B n)) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X, AlgHom.comp_apply,
        UnitriangularHopfPresentation.logarithmPolynomialMap, MvPolynomial.aeval_X]
      exact hb n i
    rw [h]
    exact (hInj n).comp ((P n).logarithmPolynomialMap_injective (B n))
  have hAdjoin (n : ℕ) : Algebra.adjoin k (V n : Set A) = (f n).range := by
    have hDom : Algebra.adjoin k (Set.range (P n).logarithmCoordinates) = ⊤ := by
      have hBasis : Algebra.adjoin k (Set.range fun i => (P n).logarithmCoordinates ((B n).coord i)) = ⊤ :=
        (Algebra.adjoin_range_eq_range_aeval k _).trans
          ((AlgHom.range_eq_top _).mpr ((P n).logarithmPolynomialMap_surjective (B n)))
      apply top_unique
      rw [← hBasis]
      exact Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨(B n).coord i, rfl⟩)
    have hSet : (V n : Set A) = f n '' Set.range (P n).logarithmCoordinates := by
      ext x
      constructor
      · rintro ⟨ℓ, rfl⟩
        exact ⟨(P n).logarithmCoordinates ℓ, ⟨ℓ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩
        exact ⟨ℓ, rfl⟩
    rw [hSet, Algebra.adjoin_image, hDom, Algebra.map_top]
  have hUnion : (⨆ n, Algebra.adjoin k (V n : Set A)) = ⊤ := by
    simp only [hAdjoin, hTop]
  obtain ⟨J, e, he⟩ := exists_polynomialAlgebraOfLinearCoordinateUnion_extend_stage V hV b hIndep n₀
  let g := e.trans ((Subalgebra.equivOfEq _ _ hUnion).trans Subalgebra.topEquiv)
  refine ⟨J, g, fun i => ?_⟩
  change (e (MvPolynomial.X (.inl i)) : A) = _
  rw [he, hb]

end

end EValuesFactorization
