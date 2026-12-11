import EValuesFactorization.EtaleCountableCurves
import EValuesFactorization.KummerSplitChart
import EValuesFactorization.RamifiedStageRefinement

/-! Splitting of all finite étale Laurent algebras by a single power map. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct BigOperators

private theorem split_kummer_of_dvd {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {d n : ℕ} (hd : 0 < d) (hdn : d ∣ n) :
    Nonempty (KummerExtension K n ⊗[LaurentPolynomial K] KummerExtension K d ≃ₐ[KummerExtension K n]
      (Fin d → KummerExtension K n)) := by
  let R := LaurentPolynomial K
  let U := KummerExtension K d
  let V := KummerExtension K n
  let f := ramifiedKummerRefinement K hdn
  letI : Algebra U V := f.toRingHom.toAlgebra
  letI : IsScalarTower R U V := IsScalarTower.of_algHom f
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K d
  obtain ⟨e, _⟩ := exists_kummerSplitChart hd ζ hζ
  let e₀ := (Algebra.TensorProduct.cancelBaseChange R U V V U).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : V ≃ₐ[V] V) e)
  let e₁ := Algebra.TensorProduct.piRight U V V (fun _ : Fin d => U)
  exact ⟨(e₀.trans e₁).trans (AlgEquiv.piCongrRight fun _ : Fin d => Algebra.TensorProduct.rid U V V)⟩

/-- Every finite étale algebra over the one-variable Laurent polynomial ring
over a countable algebraically closed field of characteristic zero splits
after a single positive power base change. -/
theorem finiteEtale_laurent_split_by_power_of_countable
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Countable K]
    (A : Type) [CommRing A] [Algebra (LaurentPolynomial K) A] [Module.Finite (LaurentPolynomial K) A]
    [Algebra.Etale (LaurentPolynomial K) A] :
    ∃ (n : ℕ) (_ : 0 < n) (J : Type) (_ : Finite J),
      Nonempty (KummerExtension K n ⊗[LaurentPolynomial K] A ≃ₐ[KummerExtension K n]
        (J → KummerExtension K n)) := by
  classical
  obtain ⟨I, hI, d, hd, ⟨e⟩⟩ := finiteEtale_laurent_components_of_countable (K := K) A
  letI : Finite I := hI
  letI : Fintype I := Fintype.ofFinite I
  let n := ∏ i : I, d i
  let V := KummerExtension K n
  let R := LaurentPolynomial K
  let J := (i : I) × Fin (d i)
  have hn : 0 < n := Finset.prod_pos fun i _ => hd i
  let v (i : I) : V ⊗[R] KummerExtension K (d i) ≃ₐ[V] (Fin (d i) → V) :=
    (split_kummer_of_dvd (hd i) (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).some
  let uncurry : ((i : I) → Fin (d i) → V) ≃ₐ[V] (J → V) :=
    { (Equiv.piCurry fun (i : I) (_ : Fin (d i)) => V).symm with
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact ⟨n, hn, J, inferInstance, ⟨(((Algebra.TensorProduct.congr (AlgEquiv.refl : V ≃ₐ[V] V) e).trans
    (Algebra.TensorProduct.piRight R V V (fun i => KummerExtension K (d i)))).trans
    (AlgEquiv.piCongrRight v)).trans uncurry⟩⟩

end

end EValuesFactorization
