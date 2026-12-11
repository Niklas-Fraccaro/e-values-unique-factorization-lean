import EValuesFactorization.LocalizationRamification

/-! The projection to a product factor as localization at its idempotent. -/

namespace EValuesFactorization

noncomputable section

/-- Projecting to a factor in a product of commutative rings localizes
the product at the idempotent of that factor. -/
theorem isLocalization_away_pi_single
    {ι : Type*} [DecidableEq ι] (D : ι → Type*) [∀ i, CommRing (D i)] (i : ι) :
    letI : Algebra (∀ j, D j) (D i) := (Pi.evalRingHom D i).toAlgebra
    IsLocalization.Away (Pi.single i (1 : D i)) (D i) := by
  let f := Pi.evalRingHom D i
  letI : Algebra (∀ j, D j) (D i) := f.toAlgebra
  let b := Pi.single i (1 : D i)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨n, hn⟩ := s.property
    change IsUnit (f (s : ∀ j, D j))
    rw [← hn, map_pow]
    simp [f, b]
  · intro x
    refine ⟨⟨Pi.single i x, 1⟩, ?_⟩
    change x * f 1 = f (Pi.single i x)
    simp [f]
  · intro x y heq
    change x i = y i at heq
    refine ⟨⟨b, ⟨1, pow_one _⟩⟩, ?_⟩
    funext j
    by_cases h : j = i
    · subst j
      simpa [b] using heq
    · simp [b, h]

/-- The factors of a product with no height-one ramification likewise
have no height-one ramification over the same base. -/
theorem heightOneRamificationPrimes_eq_empty_of_pi_factor
    {R ι : Type} [CommRing R] (D : ι → Type) [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]
    (h : heightOneRamificationPrimes R (∀ i, D i) = ∅) (i : ι) :
    heightOneRamificationPrimes R (D i) = ∅ := by
  classical
  letI : Algebra (∀ j, D j) (D i) := (Pi.evalRingHom D i).toAlgebra
  letI : IsScalarTower R (∀ j, D j) (D i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M := Submonoid.powers (Pi.single i (1 : D i))
  letI : IsLocalization M (D i) := isLocalization_away_pi_single D i
  exact heightOneRamificationPrimes_eq_empty_of_localizationTarget M h

end

end EValuesFactorization
