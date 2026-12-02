import EValuesFactorization.RadicalExponentLimit
import EValuesFactorization.CoherentPrimitiveRoots
import EValuesFactorization.FiniteAbelianRadicals
import EValuesFactorization.FractionDivisorLimit
import EValuesFactorization.FieldUnitRoots
import WideE.CharacterClassification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The maximal abelian subextension in an algebraic closure from the unit basis. -/

noncomputable section

namespace EValuesFactorization

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The compositum of the finite abelian Galois subextensions in the given overfield. -/
def maximalAbelianSubfield : IntermediateField K L :=
  ⨆ E : {F : FiniteGaloisIntermediateField K L // IsMulCommutative (F ≃ₐ[K] F)},
    E.val.toIntermediateField

namespace RadicalExponentSystem

variable {K L} {J : Type*} [CharZero K] {a : J → Kˣ}

/-- An algebraically closed overfield and primitive roots at each order provide the
actual tower. -/
def ofRootsOfUnity [IsAlgClosed L] (a : J → Kˣ)
    (hζ : ∀ n : ℕ+, ∃ ζ : K, IsPrimitiveRoot ζ (n : ℕ)) :
    RadicalExponentSystem K L J a :=
  let h := exists_coherent_primitiveRoots K hζ
  { roots := fun n => (exists_finiteRadicalUnits (K := K) (L := L) (n := (n : ℕ)) a).choose
    roots_pow := fun n => (exists_finiteRadicalUnits (K := K) (L := L) (n := (n : ℕ)) a).choose_spec
    primitive := h.choose
    isPrimitiveRoot := h.choose_spec.1
    primitive_compatible := h.choose_spec.2 }

variable (S : RadicalExponentSystem K L J a)
  (q : Additive Kˣ →+ (J →₀ ℤ))
  (hq : ∀ i, q (Additive.ofMul (a i)) = Finsupp.single i 1)

omit [CharZero K] in
include hq in
theorem powerIndependent (n : ℕ+) (s : Finset J) :
    KummerPowerIndependent (n : ℕ) (fun i : s => a i) :=
  kummerPowerIndependent_of_basisCoordinates q ⟨Subtype.val, Subtype.val_injective⟩
    (fun i : s => a i) (fun i => hq i)

variable (hdiv : ∀ n : ℕ+, ∀ b : Additive Kˣ, q b = 0 →
  ∃ w : Additive Kˣ, (n : ℕ) • w = b)

include hq hdiv in
/-- The all-exponent basis radical fields exhaust the maximal abelian subextension. -/
theorem field_eq_maximalAbelianSubfield : S.field = maximalAbelianSubfield K L := by
  apply le_antisymm
  · apply iSup_le
    intro n
    change finiteRadicalField (K := K) (S.roots n) ≤ _
    rw [← iSup_finiteRadicalField]
    apply iSup_le
    intro s
    let T := finiteKummerIntermediateField (S.isPrimitiveRoot n) a
      (S.roots n) (S.roots_pow n) s
    let e : (T ≃ₐ[K] T) ≃* Multiplicative (s → ZMod (n : ℕ)) :=
      finiteAdjoinRadicalsEquiv (S.isPrimitiveRoot n) (fun i : s => a i)
        (fun i : s => S.roots n i) (fun i => S.roots_pow n i) (powerIndependent q hq n s)
    have hT : IsMulCommutative (T ≃ₐ[K] T) :=
      ⟨⟨fun σ τ => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    exact le_iSup (fun E : {F : FiniteGaloisIntermediateField K L //
      IsMulCommutative (F ≃ₐ[K] F)} => E.val.toIntermediateField) ⟨T, hT⟩
  · apply iSup_le
    intro E
    letI : IsMulCommutative (E.val ≃ₐ[K] E.val) := E.property
    apply finiteAbelianIntermediateField_le_of_radicals E.val.toIntermediateField S.field
    · intro n hn
      let p : ℕ+ := ⟨n, hn⟩
      exact ⟨S.primitive p, (mem_primitiveRoots hn).mpr (S.isPrimitiveRoot p)⟩
    · intro n hn x hx
      let p : ℕ+ := ⟨n, hn⟩
      apply le_iSup S.stage p
      exact mem_radicalField_of_basisCoordinates q a hq (hdiv p) (S.isPrimitiveRoot p)
        (S.roots p) (S.roots_pow p) hx

/-- The Galois group of the maximal abelian subextension is a product of profinite
integers indexed by the chosen basis of the unit quotient. -/
def maximalAbelianContinuousEquiv :
    (maximalAbelianSubfield K L ≃ₐ[K] maximalAbelianSubfield K L) ≃ₜ*
      Multiplicative (J → ProfiniteInteger) := by
  rw [← S.field_eq_maximalAbelianSubfield q hq hdiv]
  exact S.compositumContinuousEquiv (powerIndependent q hq)

/-- The abstract maximal abelian group identification, without prescribing a lift of
the basis or compatible choices of roots. -/
theorem nonempty_maximalAbelianContinuousEquiv [IsAlgClosed L]
    (hζ : ∀ n : ℕ+, ∃ ζ : K, IsPrimitiveRoot ζ (n : ℕ))
    (q : Additive Kˣ →+ (J →₀ ℤ)) (hq : Function.Surjective q)
    (hdiv : ∀ n : ℕ+, ∀ b : Additive Kˣ, q b = 0 →
      ∃ w : Additive Kˣ, (n : ℕ) • w = b) :
    Nonempty ((maximalAbelianSubfield K L ≃ₐ[K] maximalAbelianSubfield K L) ≃ₜ*
      Multiplicative (J → ProfiniteInteger)) := by
  classical
  have H (i : J) : ∃ a : Additive Kˣ, q a = Finsupp.single i 1 := hq _
  choose b hb using H
  let a (i : J) : Kˣ := (b i).toMul
  let S := ofRootsOfUnity (L := L) a hζ
  exact ⟨S.maximalAbelianContinuousEquiv q (fun i => hb i) hdiv⟩

end RadicalExponentSystem

/-- A free fraction-unit quotient with divisible integral units yields the abelian
Galois group of the fraction field. -/
theorem fraction_maximalAbelianContinuousEquiv {R F Ω J : Type*}
    [CommRing R] [Field F] [CharZero F] [Field Ω] [Algebra R F] [Algebra F Ω] [IsAlgClosed Ω]
    (e : FractionUnitQuotient R F ≃+ (J →₀ ℤ))
    (hζ : ∀ n : ℕ+, ∃ ζ : F, IsPrimitiveRoot ζ (n : ℕ))
    (hunit : ∀ n : ℕ+, Function.Surjective (fun v : Rˣ => v ^ (n : ℕ))) :
    Nonempty ((maximalAbelianSubfield F Ω ≃ₐ[F] maximalAbelianSubfield F Ω) ≃ₜ*
      Multiplicative (J → ProfiniteInteger)) := by
  let p : Additive Fˣ →+ FractionUnitQuotient R F :=
    QuotientAddGroup.mk' (integralUnitSubgroup R F)
  let q := e.toAddMonoidHom.comp p
  apply RadicalExponentSystem.nonempty_maximalAbelianContinuousEquiv hζ q
    (e.surjective.comp (QuotientAddGroup.mk'_surjective (integralUnitSubgroup R F)))
  intro n x hx
  have hp : p x = 0 := e.injective (hx.trans (map_zero e).symm)
  obtain ⟨u, hu⟩ := AddMonoidHom.mem_range.mp ((QuotientAddGroup.eq_zero_iff x).mp hp)
  obtain ⟨v, hv⟩ := hunit n (Additive.toMul u)
  refine ⟨ringAdditiveUnitsMap (algebraMap R F) (Additive.ofMul v), ?_⟩
  have hpv : (n : ℕ) • Additive.ofMul v = u := hv
  rw [← map_nsmul, hpv, hu]



/-- For a numerical value ring with the exponential unit classification, the
fraction-unit basis is the sole remaining algebraic input to the abelian Galois group. -/
theorem subringComplex_fraction_maximalAbelianContinuousEquiv {J : Type*}
    (R : Subring ℂ) (hexp : exponentialAlgebra.toSubring ≤ R)
    (classify : ∀ x : R, IsUnit x ↔ WideE.IsAlgebraicScalarExp (x : ℂ))
    (e : FractionUnitQuotient R (FractionRing R) ≃+ (J →₀ ℤ)) :
    let F := FractionRing R
    let A := maximalAbelianSubfield F (AlgebraicClosure F)
    Nonempty ((A ≃ₐ[F] A) ≃ₜ* Multiplicative (J → ProfiniteInteger)) := by
  let F := FractionRing R
  let k := WideE.AlgebraicComplex
  letI : Algebra k exponentialAlgebra := exponentialAlgebra.algebra
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let f : k →+* F :=
    (algebraMap R F).comp ((Subring.inclusion hexp).comp (algebraMap k exponentialAlgebra))
  have hζ (n : ℕ+) : ∃ ζ : F, IsPrimitiveRoot ζ (n : ℕ) := by
    letI : NeZero ((n : ℕ) : k) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne (n : ℕ))⟩
    obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (n : ℕ)
    exact ⟨f ζ, hz.map_of_injective f.injective⟩
  exact fraction_maximalAbelianContinuousEquiv (Ω := AlgebraicClosure F) e hζ
    (fun n => unit_power_surjective_of_exponential_units R hexp classify n n.2)

/-- The maximal abelian Galois group of the actual wide E-value fraction field,
given the countably infinite free basis of its fraction-unit quotient. -/
theorem wideMaximalAbelianContinuousEquiv
    (e : Nonempty (FractionUnitQuotient WideE.valueSubring (FractionRing WideE.valueSubring) ≃+
      (ℕ →₀ ℤ))) :
    let F := FractionRing WideE.valueSubring
    let A := maximalAbelianSubfield F (AlgebraicClosure F)
    Nonempty ((A ≃ₐ[F] A) ≃ₜ* Multiplicative (ℕ → ProfiniteInteger)) := by
  obtain ⟨q⟩ := e
  exact subringComplex_fraction_maximalAbelianContinuousEquiv WideE.valueSubring
    exponentialAlgebra_le_wide WideE.isUnit_valueSubring_iff_algebraicScalarExp q


end EValuesFactorization
