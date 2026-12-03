import EValuesFactorization.FormalPhaseDifferential

/-! Lift a selected infinity realization along the original finite cover. -/

noncomputable section

open StrictEUnit WideE
open scoped LaurentSeries Polynomial TensorProduct

namespace EValuesFactorization

universe u

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {α : Type*}

local notation "B" => (LaurentSeries k)[X]
local notation "P" => LaurentLattice α B

private theorem formalPhasePowerCover_algebraMap {m : ℕ} (hm : 0 < m) (c : k) :
    formalPhasePowerCover m hm (algebraMap k P c) = algebraMap k P c := by
  change formalPhasePowerCover m hm (AddMonoidAlgebra.single 0 (algebraMap k B c)) =
    AddMonoidAlgebra.single 0 (algebraMap k B c)
  rw [formalPhasePowerCover_single, nsmul_zero]
  exact congrArg (AddMonoidAlgebra.single 0) ((stage38_logRamification m hm.ne').commutes c)

set_option maxHeartbeats 850000 in
/-- A chosen lower point and the required roots split the pullback of a
finite abelian torsor over the indicated factorial target. -/
theorem exists_section_after_lowerPoint_of_unitRoots
    {H R S : Type u} {L : Type*} [CommRing H] [CommRing R] [CommRing S] [CommRing L]
    [IsDomain L] [UniqueFactorizationMonoid L]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra k L]
    [HopfAlgebra k H] [Module.Finite k H]
    (T : AffineHopfTorsor k R S H)
    (hAbelian : ∀ a b : H →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    {m : ℕ} (hDegree : Module.finrank k H ∣ m) (b : R →ₐ[k] L) (β : L →ₐ[k] L)
    (hRoots : ∀ n : ℕ, n ∣ m → ∀ a : Lˣ, ∃ x : L, x ^ n = β a.val) :
    ∃ s : S →ₐ[k] L, ∀ a, s (algebraMap R S a) = β (b a) := by
  letI : Algebra R L := b.toRingHom.toAlgebra
  letI : IsScalarTower k R L := IsScalarTower.of_algHom b
  letI : SMulCommClass R k L := IsScalarTower.to_smulCommClass'
  let V := L ⊗[R] S
  letI : Algebra k V := Algebra.TensorProduct.leftAlgebra (R := R) (S := k) (A := L) («B» := S)
  letI : IsScalarTower k L V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : S →ₐ[R] V := Algebra.TensorProduct.includeRight
  obtain ⟨v, hv⟩ := exists_section_of_finiteAbelianGroup_of_unitRoots
    (T.baseChange (A := L)) hAbelian hDegree β.toRingHom hRoots
  let s₀ := v.comp i.toRingHom
  have hs₀ (a : R) : s₀ (algebraMap R S a) = β (b a) := by
    change v (i (algebraMap R S a)) = β (b a)
    rw [i.commutes, IsScalarTower.algebraMap_apply R L V]
    exact RingHom.congr_fun hv (b a)
  let s : S →ₐ[k] L :=
    { s₀ with
      commutes' c := by
        change s₀ (algebraMap k S c) = algebraMap k L c
        rw [IsScalarTower.algebraMap_apply k R S, hs₀, b.commutes, β.commutes] }
  exact ⟨s, hs₀⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The same finite abelian cover and the same lifted derivation admit a
horizontal infinity realization after simultaneous ramification. -/
theorem exists_formalInfinityRelativeCoverPoint
    {H R S : Type u} [CommRing H] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [HopfAlgebra k H] [Module.Finite k H] [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor k R S H)
    (hAbelian : ∀ a b : H →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    (q : ℕ) {m : ℕ} (hm : 0 < m) (hDegree : Module.finrank k H ∣ m)
    (w : (α →₀ ℤ) →+ k) (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (b : R →ₐ[k] P)
    (hb : ∀ a, phaseDerivation (formalInfinityLaurentLogDerivation q) w (b a) = b (δ a)) :
    ∃ s : S →ₐ[k] P,
      (∀ a, s (algebraMap R S a) = formalPhasePowerCover m hm (b a)) ∧
      ∀ a, phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) ((m : k)⁻¹ • w) (s a) =
        s (D a) := by
  letI : UniqueFactorizationMonoid P := formalPhaseAlgebra_uniqueFactorizationMonoid
  let β : P →ₐ[k] P :=
    { formalPhasePowerCover m hm with commutes' := formalPhasePowerCover_algebraMap hm }
  have hRoots (n : ℕ) (hn : n ∣ m) (a : Pˣ) : ∃ x : P, x ^ n = β a.val := by
    obtain ⟨b, hb⟩ := exists_formalPhaseRoot_under_powerCover m hm a
    obtain ⟨e, he⟩ := hn
    refine ⟨b ^ e, ?_⟩
    rw [← pow_mul, mul_comm e n, ← he]
    exact hb
  obtain ⟨s, hs⟩ := exists_section_after_lowerPoint_of_unitRoots (k := k) (H := H) (R := R)
    (S := S) (L := P) (m := m) T hAbelian hDegree b β hRoots
  refine ⟨s, hs, ?_⟩
  have hMatch : s.toRingHom.comp (algebraMap R S) = β.toRingHom.comp b.toRingHom :=
    RingHom.ext fun a => hs a
  apply commutes_derivation_of_unramified_extension (R := R) (S := S) (E := P) δ D _
    (β.toRingHom.comp b.toRingHom) s.toRingHom hMatch hD
  intro a
  change phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) ((m : k)⁻¹ • w)
    (formalPhasePowerCover m hm (b a)) = formalPhasePowerCover m hm (b (δ a))
  rw [formalPhasePowerCover_differential_atInfinity q hm w, hb]

end EValuesFactorization
