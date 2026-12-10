import Mathlib.RingTheory.Localization.AtPrime

/-! Compatible local rings and their union at a prime of the ambient domain. -/

namespace EValuesFactorization

noncomputable section

variable {R : Type*} [CommRing R]

/-- Localize a subring at the contraction of the specified prime. -/
abbrev subringAtPrime (A : Subring R) (P : Ideal R) [P.IsPrime] :=
  Localization.AtPrime (P.comap A.subtype)

/-- The local ring of a subring maps into the local ring of the ambient ring. -/
def subringAtPrimeMap (A : Subring R) (P : Ideal R) [P.IsPrime] :
    subringAtPrime A P →+* Localization.AtPrime P :=
  IsLocalization.map (M := (P.comap A.subtype).primeCompl) (T := P.primeCompl) _ A.subtype
    (fun _ hx => hx)

/-- Inclusion of the two local rings at the contractions of the same prime. -/
def subringAtPrimeInclusion {A B : Subring R} (h : A ≤ B) (P : Ideal R) [P.IsPrime] :
    subringAtPrime A P →+* subringAtPrime B P :=
  IsLocalization.map (M := (P.comap A.subtype).primeCompl) (T := (P.comap B.subtype).primeCompl)
    _ (Subring.inclusion h) (fun _ hx => hx)

@[simp] theorem subringAtPrimeMap_algebraMap (A : Subring R) (P : Ideal R) [P.IsPrime] (a : A) :
    subringAtPrimeMap A P (algebraMap A (subringAtPrime A P) a) =
      algebraMap R (Localization.AtPrime P) a :=
  IsLocalization.map_eq _ a

@[simp] theorem subringAtPrimeInclusion_algebraMap {A B : Subring R} (h : A ≤ B)
    (P : Ideal R) [P.IsPrime] (a : A) :
    subringAtPrimeInclusion h P (algebraMap A (subringAtPrime A P) a) =
      algebraMap B (subringAtPrime B P) (Subring.inclusion h a) :=
  IsLocalization.map_eq _ a

/-- The local maps into the ambient localization commute with the stage inclusions. -/
theorem subringAtPrimeMap_comp {A B : Subring R} (h : A ≤ B) (P : Ideal R) [P.IsPrime] :
    (subringAtPrimeMap B P).comp (subringAtPrimeInclusion h P) = subringAtPrimeMap A P := by
  apply IsLocalization.ringHom_ext (P.comap A.subtype).primeCompl
  apply RingHom.ext
  intro a
  change subringAtPrimeMap B P (subringAtPrimeInclusion h P (algebraMap A (subringAtPrime A P) a)) =
    subringAtPrimeMap A P (algebraMap A (subringAtPrime A P) a)
  rw [subringAtPrimeInclusion_algebraMap, subringAtPrimeMap_algebraMap, subringAtPrimeMap_algebraMap]
  rfl

theorem subringAtPrimeMap_injective [IsDomain R] (A : Subring R) (P : Ideal R) [P.IsPrime] :
    Function.Injective (subringAtPrimeMap A P) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (M := (P.comap A.subtype).primeCompl)
    (subringAtPrimeMap A P)).mpr
  intro x y
  rw [subringAtPrimeMap_algebraMap, subringAtPrimeMap_algebraMap]
  have hg := IsLocalization.injective (subringAtPrime A P) (P.comap A.subtype).primeCompl_le_nonZeroDivisors
  have hf := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  exact ⟨fun h => congrArg (algebraMap R (Localization.AtPrime P)) (congrArg (fun z : A => (z : R)) (hg h)),
    fun h => congrArg (algebraMap A (subringAtPrime A P)) (Subtype.ext (hf h))⟩

/-- The local rings of an ascending cofinal family exhaust the localization
at the ambient prime through their original inclusions. -/
theorem subringAtPrimeMap_cover (A : ℕ → Subring R) (hA : Monotone A)
    (hcover : ∀ a : R, ∃ n, a ∈ A n) (P : Ideal R) [P.IsPrime] (i : ℕ) (z : Localization.AtPrime P) :
    ∃ n ≥ i, ∃ y : subringAtPrime (A n) P, subringAtPrimeMap (A n) P y = z := by
  obtain ⟨a, b, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
  obtain ⟨n, hn⟩ := hcover a
  obtain ⟨m, hm⟩ := hcover (b : R)
  let j := max (max n m) i
  let a' : A j := ⟨a, hA ((le_max_left n m).trans (le_max_left (max n m) i)) hn⟩
  let b' : (P.comap (A j).subtype).primeCompl :=
    ⟨⟨b, hA ((le_max_right n m).trans (le_max_left (max n m) i)) hm⟩, b.property⟩
  exact ⟨j, le_max_right (max n m) i, IsLocalization.mk' _ a' b', IsLocalization.map_mk' _ a' b'⟩

end

end EValuesFactorization
