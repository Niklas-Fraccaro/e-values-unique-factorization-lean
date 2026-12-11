import EValuesFactorization.EtaleBigCellSplitting
import EValuesFactorization.RadicalGaloisCover
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Polynomial coordinates and radicals of a finite Laurent power cover. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

/-- In polynomial coordinates, the mixed power cover changes the Laurent
coefficients by the lattice map and fixes the affine variables. -/
def affineLaurentPowerCoverEquiv (k : Type) [CommRing k] (r n : ℕ) (m : Fin r → ℕ) :
    let R := LaurentLattice (Fin r) k
    let T := LaurentLatticePowerExtension k r m
    let P := MvPolynomial (Fin n) R
    let V := MvPolynomial (Fin n) T
    letI : Algebra P V := MvPolynomial.algebraMvPolynomial
    letI : Algebra P (T ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
    (T ⊗[R] P) ≃ₐ[P] V := by
  let R := LaurentLattice (Fin r) k
  let T := LaurentLatticePowerExtension k r m
  let P := MvPolynomial (Fin n) R
  let V := MvPolynomial (Fin n) T
  letI : Algebra P V := MvPolynomial.algebraMvPolynomial
  letI : Algebra P (T ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
  let e : (T ⊗[R] P) ≃ₐ[T] V := MvPolynomial.algebraTensorAlgEquiv R T
  refine { e.toRingEquiv with commutes' := fun p => ?_ }
  change e ((1 : T) ⊗ₜ[R] p) = MvPolynomial.map (algebraMap R T) p
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

/-- A standard Laurent coordinate scales to its specified power. -/
theorem laurentLatticePowerMap_X (k : Type) [CommRing k] (r : ℕ) (m : Fin r → ℕ) (i : Fin r) :
    laurentLatticePowerMap k r m (polynomialToLaurentLattice (MvPolynomial.X i)) =
      polynomialToLaurentLattice (MvPolynomial.X i : MvPolynomial (Fin r) k) ^ m i := by
  have hX : polynomialToLaurentLattice (MvPolynomial.X i : MvPolynomial (Fin r) k) =
      AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) 1 := by
    change Finsupp.mapDomain _ (AddMonoidAlgebra.single (Finsupp.single i (1 : ℕ)) (1 : k)) = _
    rw [Finsupp.mapDomain_single]
    congr 1
    ext j
    change ((Finsupp.single i (1 : ℕ) j : ℕ) : ℤ) = Finsupp.single i 1 j
    by_cases h : i = j <;> simp [Finsupp.single_apply, h]
  rw [hX, laurentLatticePowerMap_single, AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Finsupp.single_apply, Ne.symm h]

private theorem polynomial_image_mem
    {F L R ι : Type} [Field F] [Field L] [Algebra F L] [CommRing R]
    (E : IntermediateField F L) (f : MvPolynomial ι R →+* L)
    (hC : ∀ a, f (MvPolynomial.C a) ∈ E) (hX : ∀ i, f (MvPolynomial.X i) ∈ E)
    (p : MvPolynomial ι R) : f p ∈ E := by
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => exact (map_add f p q).symm ▸ E.add_mem hp hq
  | mul_X p i hp => exact (map_mul f p (MvPolynomial.X i)).symm ▸ E.mul_mem hp (hX i)

private theorem localization_image_mem
    {F L R S : Type} [Field F] [Field L] [Algebra F L] [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (E : IntermediateField F L) (f : S →+* L)
    (h : ∀ a : R, f (algebraMap R S a) ∈ E) (x : S) : f x ∈ E := by
  let z := IsLocalization.sec M x
  have hmul := congrArg f (IsLocalization.sec_spec M x)
  change f (x * algebraMap R S (z.2 : R)) = f (algebraMap R S z.1) at hmul
  rw [map_mul] at hmul
  have hn := ((IsLocalization.map_units S z.2).map f).ne_zero
  rw [(eq_div_iff hn).mpr hmul]
  exact E.div_mem (h z.1) (h z.2)

/-- The images of the scalars and the affine and Laurent coordinates
generate the image of the mixed coordinate algebra in a field. -/
theorem mixedLaurent_image_mem
    {k F L : Type} [Field k] [Field F] [Field L] [Algebra F L]
    (r n : ℕ) (E : IntermediateField F L)
    (f : MvPolynomial (Fin n) (LaurentLattice (Fin r) k) →+* L)
    (hScalar : ∀ a : k, f (MvPolynomial.C (algebraMap k (LaurentLattice (Fin r) k) a)) ∈ E)
    (hAffine : ∀ i, f (MvPolynomial.X i) ∈ E)
    (hLaurent : ∀ i, f (MvPolynomial.C (polynomialToLaurentLattice (MvPolynomial.X i))) ∈ E)
    (x : MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) : f x ∈ E := by
  let R := LaurentLattice (Fin r) k
  let P := MvPolynomial (Fin n) R
  let g : R →+* L := f.comp (MvPolynomial.C : R →+* P)
  apply polynomial_image_mem E f _ hAffine x
  intro y
  apply localization_image_mem (laurentMonomialDenominators (Fin r) k) E g _ y
  apply polynomial_image_mem E (g.comp (algebraMap (MvPolynomial (Fin r) k) R)) _ hLaurent
  intro a
  letI : IsScalarTower k (MvPolynomial (Fin r) k) R := laurentLattice_scalarTower
  change f (MvPolynomial.C (algebraMap (MvPolynomial (Fin r) k) R
    (algebraMap k (MvPolynomial (Fin r) k) a))) ∈ E
  rw [← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k) R]
  exact hScalar a

/-- The extension of the mixed power map to the fraction fields. -/
def affineLaurentPowerFractionMap (k : Type) [Field k]
    (r n : ℕ) (m : Fin r → ℕ) (hm : ∀ i, 0 < m i) (F : Type) [Field F]
    [Algebra (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) F]
    [IsFractionRing (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) F] :
    F →+* FractionRing (MvPolynomial (Fin n) (LaurentLatticePowerExtension k r m)) := by
  let R := LaurentLattice (Fin r) k
  let T := LaurentLatticePowerExtension k r m
  let P := MvPolynomial (Fin n) R
  let V := MvPolynomial (Fin n) T
  let f : P →+* V := MvPolynomial.map (laurentLatticePowerMap k r m)
  let j := algebraMap V (FractionRing V)
  exact IsFractionRing.lift (g := j.comp f) ((IsFractionRing.injective V (FractionRing V)).comp
    (MvPolynomial.map_injective (laurentLatticePowerMap k r m)
      (laurentLatticePowerMap_injective k r m hm)))

/-- On the original coordinate algebra, the fraction field map agrees
with the polynomial coefficient map. -/
theorem affineLaurentPowerFractionMap_algebraMap (k : Type) [Field k]
    (r n : ℕ) (m : Fin r → ℕ) (hm : ∀ i, 0 < m i) (F : Type) [Field F]
    [Algebra (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) F]
    [IsFractionRing (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) F]
    (p : MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) :
    affineLaurentPowerFractionMap k r n m hm F
      (algebraMap (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) F p) =
        algebraMap (MvPolynomial (Fin n) (LaurentLatticePowerExtension k r m)) _
          (MvPolynomial.map (laurentLatticePowerMap k r m) p) := by
  unfold affineLaurentPowerFractionMap
  exact IsFractionRing.lift_algebraMap _ _

set_option maxHeartbeats 1300000 in
/-- The mixed power cover has an abelian Galois fraction field extension.
The images of the Laurent variables generate it over the original fraction field. -/
theorem affineLaurentPowerCover_isGalois_and_commute (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (r n : ℕ) (m : Fin r → ℕ) (hm : ∀ i, 0 < m i) (F : Type) [Field F]
    [Algebra (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) F]
    [IsFractionRing (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) F] :
    let Q := FractionRing (MvPolynomial (Fin n) (LaurentLatticePowerExtension k r m))
    letI : Algebra F Q := (affineLaurentPowerFractionMap k r n m hm F).toAlgebra
    IsGalois F Q ∧ ∀ σ τ : Q ≃ₐ[F] Q, Commute σ τ := by
  let R := LaurentLattice (Fin r) k
  let T := LaurentLatticePowerExtension k r m
  let P := MvPolynomial (Fin n) R
  let V := MvPolynomial (Fin n) T
  let Q := FractionRing V
  letI : Algebra F Q := (affineLaurentPowerFractionMap k r n m hm F).toAlgebra
  let j := algebraMap V Q
  let f : P →+* V := MvPolynomial.map (laurentLatticePowerMap k r m)
  have hf (p : P) : algebraMap F Q (algebraMap P F p) = j (f p) :=
    affineLaurentPowerFractionMap_algebraMap k r n m hm F p
  let t (i : Fin r) : R := polynomialToLaurentLattice (MvPolynomial.X i)
  let z (i : Fin r) := j (MvPolynomial.C (t i))
  have hPow (i : Fin r) : z i ^ m i ∈ (⊥ : IntermediateField F Q) := by
    refine IntermediateField.mem_bot.mpr ⟨algebraMap P F (MvPolynomial.C (t i)), ?_⟩
    rw [hf]
    change j (MvPolynomial.map (laurentLatticePowerMap k r m) (MvPolynomial.C (t i))) = _
    rw [MvPolynomial.map_C, laurentLatticePowerMap_X, map_pow, map_pow]
    rfl
  let E := IntermediateField.adjoin F (Set.range z)
  have hBase (p : P) : j (f p) ∈ E := by rw [← hf]; exact E.algebraMap_mem _
  have hC (a : k) : j (MvPolynomial.C (algebraMap k R a)) ∈ E := by
    have h := hBase (MvPolynomial.C (algebraMap k R a))
    change j (MvPolynomial.map (laurentLatticePowerMap k r m) (MvPolynomial.C (algebraMap k R a))) ∈ E at h
    rwa [MvPolynomial.map_C, laurentLatticePowerMap_algebraMap] at h
  have hX (i : Fin n) : j (MvPolynomial.X i) ∈ E := by
    have h := hBase (MvPolynomial.X i)
    change j (MvPolynomial.map (laurentLatticePowerMap k r m) (MvPolynomial.X i)) ∈ E at h
    rwa [MvPolynomial.map_X] at h
  have hL (i : Fin r) : z i ∈ E := IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
  have hImage (x : V) : j x ∈ E := mixedLaurent_image_mem (k := k) r n E j hC hX hL x
  have hTop : E = ⊤ := by
    apply top_unique
    intro x _
    exact localization_image_mem (nonZeroDivisors V) E (RingHom.id Q) hImage x
  letI : Algebra k F := ((algebraMap P F).comp (algebraMap k P)).toAlgebra
  exact isGalois_and_commute_of_adjoin_radicals (k := k) z m hm hPow hTop

end

end EValuesFactorization
