import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Integral

/-! Differential simplicity and constants in the lifted coordinate algebra
and its function field in Proposition 8. -/

open scoped Differential

namespace EValuesFactorization

section DerivationLift

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

private def derivationGraph (f : R →+* S) (δ : Derivation ℤ R R) : R →+* TrivSqZeroExt S S where
  toFun x := (f x, f (δ x))
  map_zero' := TrivSqZeroExt.ext (map_zero f) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one f) (by simp)
  map_add' x y := TrivSqZeroExt.ext (map_add f x y) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f x y) (by
    change f (δ (x * y)) = f x * f (δ y) + f (δ x) * f y
    simp only [δ.leibniz, smul_eq_mul, map_add, map_mul]
    rw [mul_comm (f y)])

/-- The square-zero lifting property extends a derivation uniquely along a
formally étale map, hence along the finite étale lift in Proposition 8. -/
theorem existsUnique_derivation_of_formallyEtale [Algebra R S] [Algebra.FormallyEtale R S]
    (δ : Derivation ℤ R R) :
    ∃! D : Derivation ℤ S S, ∀ x, D (algebraMap R S x) = algebraMap R S (δ x) := by
  let T := TrivSqZeroExt S S
  let α := derivationGraph (algebraMap R S) δ
  letI : Algebra R T := α.toAlgebra
  let I := RingHom.ker (TrivSqZeroExt.fstHom S S S).toRingHom
  have hI : I ^ 2 = ⊥ := by
    apply le_antisymm _ bot_le
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    have ha₀ : a.fst = 0 := ha
    have hb₀ : b.fst = 0 := hb
    apply Ideal.mem_bot.mpr
    apply TrivSqZeroExt.ext <;> simp [ha₀, hb₀]
  have hquot (a b : T) : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔ a.fst = b.fst := by
    rw [Ideal.Quotient.eq]
    change a.fst - b.fst = 0 ↔ _
    exact sub_eq_zero
  let p : S →ₐ[R] T ⧸ I :=
    { (Ideal.Quotient.mk I).comp (TrivSqZeroExt.inlHom S S) with
      commutes' := fun x => (hquot _ _).mpr rfl }
  have hlift := Algebra.FormallyEtale.comp_bijective (R := R) (A := S) I hI
  obtain ⟨s, hs⟩ := hlift.surjective p
  have hfst (x : S) : (s x).fst = x :=
    (hquot _ _).mp (DFunLike.congr_fun hs x)
  let ds : S →+ S :=
    { toFun x := (s x).snd
      map_zero' := by simp
      map_add' := by simp }
  let D : Derivation ℤ S S := Derivation.mk' ds.toIntLinearMap (by
    intro x y
    change (s (x * y)).snd = x * (s y).snd + y * (s x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    change x * (s y).snd + (s x).snd * y = _
    rw [mul_comm (s x).snd y])
  refine ⟨D, fun x => congrArg TrivSqZeroExt.snd (s.commutes x), ?_⟩
  intro D' hD'
  let s' : S →ₐ[R] T :=
    { derivationGraph (RingHom.id S) D' with
      commutes' := fun x => TrivSqZeroExt.ext rfl (hD' x) }
  have hs' : (Ideal.Quotient.mkₐ R I).comp s' = p :=
    AlgHom.ext fun x => (hquot _ _).mpr rfl
  have hsame : s' = s := hlift.injective (hs'.trans hs.symm)
  exact Derivation.ext fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hsame x)

/-- The unique étale extension of a derivation over a field of parameters
still kills those parameters. -/
theorem existsUnique_derivationOverConstants_of_formallyEtale
    {k : Type*} [CommRing k] [Algebra k R] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [Algebra.FormallyEtale R S] (δ : Derivation k R R) :
    ∃! D : Derivation k S S, ∀ x, D (algebraMap R S x) = algebraMap R S (δ x) := by
  obtain ⟨d, hd, hu⟩ := existsUnique_derivation_of_formallyEtale (S := S) (δ.restrictScalars ℤ)
  have hConst (c : k) : d (algebraMap k S c) = 0 := by
    rw [IsScalarTower.algebraMap_apply k R S, hd, Derivation.restrictScalars_apply,
      Derivation.map_algebraMap, map_zero]
  let D : Derivation k S S :=
    { d.toLinearMap.toAddMonoidHom with
      map_smul' c x := by
        change d (c • x) = c • d x
        rw [Algebra.smul_def, d.leibniz, hConst, smul_zero, add_zero, smul_eq_mul]
        exact (Algebra.smul_def c (d x)).symm
      map_one_eq_zero' := d.map_one_eq_zero
      leibniz' := d.leibniz }
  refine ⟨D, hd, fun D' hD' => ?_⟩
  have hEq : D'.restrictScalars ℤ = d := hu (D'.restrictScalars ℤ) hD'
  exact Derivation.ext fun x => DFunLike.congr_fun hEq x

end DerivationLift

/-- A nonzero differential ideal in an integral domain extension contracts
to a nonzero differential ideal. Thus differential simplicity ascends. -/
theorem eq_top_of_differentialIdeal_of_integral {R S : Type*}
    [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Differential R] [Differential S] [DifferentialAlgebra R S]
    (hsimple : ∀ I : Ideal R, (∀ x ∈ I, x′ ∈ I) → I ≠ ⊥ → I = ⊤)
    (I : Ideal S) (hstable : ∀ x ∈ I, x′ ∈ I) (hI : I ≠ ⊥) : I = ⊤ := by
  let J := I.comap (algebraMap R S)
  have hJ : J ≠ ⊥ := fun h => hI (Ideal.eq_bot_of_comap_eq_bot h)
  have hder (x : R) (hx : x ∈ J) : x′ ∈ J := by
    change algebraMap R S x′ ∈ I
    rw [← deriv_algebraMap]
    exact hstable _ hx
  have htop := hsimple J hder hJ
  have h1 : (1 : R) ∈ J := htop.symm ▸ Submodule.mem_top
  exact (Ideal.eq_top_iff_one I).mpr (by simpa using (show algebraMap R S 1 ∈ I from h1))

section Constants

variable {F L : Type*} [Field F] [Field L] [Algebra F L]
  [Differential F] [Differential L] [DifferentialAlgebra F L]

/-- The minimal polynomial of a constant in an algebraic differential
field extension has constant coefficients. -/
theorem deriv_minpoly_coeff_eq_zero {x : L} (hx : IsIntegral F x) (hDx : x′ = 0) (i : ℕ) :
    ((minpoly F x).coeff i)′ = 0 := by
  let p := minpoly F x
  have hp : p.Monic := minpoly.monic hx
  have hEval : Polynomial.aeval x (Differential.mapCoeffs p) = 0 := by
    have h := Differential.deriv_aeval_eq x p
    rw [show Polynomial.aeval x p = 0 from minpoly.aeval F x, hDx, mul_zero, add_zero, map_zero] at h
    exact h.symm
  have hDeg : (Differential.mapCoeffs p).degree < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    rw [Differential.coeff_mapCoeffs]
    rcases eq_or_lt_of_le hn with heq | hlt
    · rw [← heq, hp.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
  have hZero : Differential.mapCoeffs p = 0 :=
    Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.dvd F x hEval) hDeg
  simpa using congrArg (fun q : Polynomial F => q.coeff i) hZero

variable {K : Type*} [Field K] [IsAlgClosed K] [Algebra K F] [Algebra K L]
  [IsScalarTower K F L] [Differential.ContainConstants K F]

/-- An algebraic extension of a function field with algebraically closed
constant field has no new differential constants. -/
theorem containConstants_of_algebraic_extension [Algebra.IsAlgebraic F L] :
    Differential.ContainConstants K L := by
  constructor
  intro x hDx
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hLift : minpoly F x ∈ Polynomial.lifts (algebraMap K F) := by
    apply (Polynomial.lifts_iff_coeffs_subset_range _).mpr
    intro a ha
    obtain ⟨i, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    exact mem_range_of_deriv_eq_zero K (deriv_minpoly_coeff_eq_zero hx hDx i)
  obtain ⟨q, hq, _, hMonic⟩ := Polynomial.lifts_and_degree_eq_and_monic hLift (minpoly.monic hx)
  have hxK : IsIntegral K x := by
    refine ⟨q, hMonic, ?_⟩
    change Polynomial.aeval x q = 0
    rw [← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]
  let E := IntermediateField.adjoin K ({x} : Set L)
  letI : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_adjoin_simple hxK
  have hE : E = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic E
  have hxE : x ∈ E := IntermediateField.subset_adjoin K _ (Set.mem_singleton x)
  exact IntermediateField.mem_bot.mp (hE ▸ hxE)

end Constants

/-- An integral lift over the lower coordinate ring has no new constants
in its function field once the function-field derivations are compatible. -/
theorem containConstants_of_integral_fraction_extension
    {K R S F L : Type*} [Field K] [IsAlgClosed K] [CommRing R] [CommRing S]
    [Field F] [Field L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra R S] [Algebra R F] [Algebra R L] [Algebra S L] [IsFractionRing S L]
    [IsScalarTower R F L] [IsScalarTower R S L] [Algebra.IsIntegral R S]
    [Differential F] [Differential L] [DifferentialAlgebra F L]
    [Differential.ContainConstants K F] : Differential.ContainConstants K L := by
  letI : Algebra.IsAlgebraic F L := isAlgebraic_of_isFractionRing (R := R) (S := S) F L
  exact containConstants_of_algebraic_extension (F := F)

end EValuesFactorization
