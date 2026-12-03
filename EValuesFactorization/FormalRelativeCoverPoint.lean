import EValuesFactorization.FormalCoverDifferential

/-! The selected lower branch embeds the upper cover in the formal Laurent–log algebra. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE HahnSeries
open scoped LaurentSeries Polynomial TensorProduct

universe u

variable {k : Type u} [Field k] [CharZero k]

local notation "B" => (k⸨X⸩)[X]

local instance (priority := 2500) formalRelativeCoverSelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) formalRelativeCoverGroundModule : Module k B := Algebra.toModule

set_option synthInstance.maxHeartbeats 85000

set_option maxHeartbeats 850000 in
/-- Base change along the chosen lower solution and split a finite abelian
cover on the formal ramified Laurent–log ring. The point on the original
upper algebra is injective by differential simplicity. -/
theorem exists_injectiveFormalCoverPoint
    [IsAlgClosed k] {H R S : Type u} [CommRing H] [CommRing R] [CommRing S]
    [Nontrivial R] [IsDomain S] [Algebra k R] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [HopfAlgebra k H] [Module.Finite k H]
    [Module.Finite R S] [Algebra.Etale R S]
    (T : AffineHopfTorsor k R S H)
    (hAbelian : ∀ a b : H →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hDegree : Module.finrank k H ∣ m)
    (δ : Derivation k R R) (b : R →ₐ[k] B)
    (hb : ∀ a, formalLaurentLogDerivation q (b a) = b (δ a))
    (hsimple : ∀ I : Ideal R, (∀ x ∈ I, δ x ∈ I) → I ≠ ⊥ → I = ⊤) :
    ∃ (D : Derivation k S S) (s : S →ₐ[k] B),
      (∀ a, D (algebraMap R S a) = algebraMap R S (δ a)) ∧
      (∀ a, s (algebraMap R S a) = (b a).map (TateDisk.formalLaurentExpand k m hm)) ∧
      (∀ a, formalLaurentLogDerivation (q * m) (s a) = s (D a)) ∧
      Function.Injective s := by
  letI : Algebra R B := b.toRingHom.toAlgebra
  letI : IsScalarTower k R B := IsScalarTower.of_algHom b
  letI : SMulCommClass R k B := IsScalarTower.to_smulCommClass'
  let V := B ⊗[R] S
  letI : Algebra k V := Algebra.TensorProduct.leftAlgebra (R := R) (S := k) (A := B) («B» := S)
  letI : IsScalarTower k B V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : S →ₐ[R] V := Algebra.TensorProduct.includeRight
  let β := Polynomial.mapRingHom (TateDisk.formalLaurentExpand k m hm)
  obtain ⟨w, hw⟩ := exists_formalSection_under_powerCover_of_finiteAbelianGroup
    (T.baseChange (A := B)) hAbelian hm hDegree
  let s₀ := w.comp i.toRingHom
  have hs₀ (a : R) : s₀ (algebraMap R S a) = β (b a) := by
    change w (i (algebraMap R S a)) = β (b a)
    rw [i.commutes, IsScalarTower.algebraMap_apply R B V]
    exact RingHom.congr_fun hw (b a)
  have hβ (c : B) : β c = stage38_logRamification m hm.ne' c := rfl
  have hc (c : k) : β (algebraMap k B c) = algebraMap k B c :=
    (hβ _).trans ((stage38_logRamification m hm.ne').commutes c)
  let s : S →ₐ[k] B :=
    { s₀ with
      commutes' c := by
        change s₀ (algebraMap k S c) = algebraMap k B c
        rw [IsScalarTower.algebraMap_apply k R S, hs₀, b.commutes, hc] }
  obtain ⟨D, hD, _⟩ := existsUnique_derivationOverConstants_of_formallyEtale (S := S) δ
  have hDiff : ∀ a, formalLaurentLogDerivation (q * m) (s a) = s (D a) := by
    apply commutes_derivation_of_unramified_extension δ D _ (β.comp b.toRingHom) s.toRingHom
      (RingHom.ext hs₀) hD
    intro a
    change formalLaurentLogDerivation (q * m) (β (b a)) = β (b (δ a))
    rw [hβ, formalLaurentLogDerivation_powerCover q m hm, hb, hβ]
  letI : Differential R := ⟨δ.restrictScalars ℤ⟩
  letI : Differential S := ⟨D.restrictScalars ℤ⟩
  letI : DifferentialAlgebra R S := ⟨hD⟩
  letI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  exact ⟨D, s, hD, hs₀, hDiff, injective_differential_evaluation s.toRingHom D _ hDiff
    (eq_top_of_differentialIdeal_of_integral hsimple)⟩

end EValuesFactorization
