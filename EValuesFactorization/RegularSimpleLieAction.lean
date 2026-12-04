import EValuesFactorization.SemisimpleLieFactorMaps
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A regular family of Lie automorphisms over an integral base cannot
permute the simple ideals if it fixes them at one point. -/

namespace EValuesFactorization

open Function LieAlgebra

variable {k H L : Type*} [Field k] [CommRing H] [Algebra k H] [IsDomain H]
  [LieRing L] [LieAlgebra k L] [IsSemisimple k L]

set_option maxHeartbeats 900000 in
/-- The simple ideals are preserved as subspaces under a
regular family of Lie automorphisms with an identity value. The coefficient
separation assumption is satisfied by finite-type domains over an
algebraically closed field. -/
theorem regularLieAction_preserves_atom
    (A : (H →ₐ[k] k) → L ≃ₗ⁅k⁆ L) (ε : H →ₐ[k] k) (hOne : ∀ x, A ε x = x)
    (hSeparate : ∀ a : H, a ≠ 0 → ∃ p : H →ₐ[k] k, p a ≠ 0)
    (hRegular : ∀ (ℓ : Module.Dual k L) (x : L), ∃ a : H, ∀ p : H →ₐ[k] k, p a = ℓ (A p x))
    (I : LieIdeal k L) (hI : IsAtom I) (p : H →ₐ[k] k) {x : L} (hx : x ∈ I) :
    A p x ∈ I := by
  by_contra hp
  have hx₀ : x ≠ 0 := by
    rintro rfl
    apply hp
    change (A p).toLieHom 0 ∈ I
    rw [LieHom.map_zero]
    exact I.zero_mem
  let J := sSup ({K : LieIdeal k L | IsAtom K} \ {I})
  have hxJ : x ∉ (J : Submodule k L) := by
    intro hxJ
    have hDis : Disjoint I J := IsSemisimple.sSupIndep_isAtom hI
    have hxBot : x ∈ (⊥ : LieIdeal k L) := hDis.eq_bot ▸ (show x ∈ I ⊓ J from ⟨hx, hxJ⟩)
    exact hx₀ ((LieSubmodule.mem_bot _).mp hxBot)
  obtain ⟨ℓ, hℓ, hℓI⟩ := (I : Submodule k L).exists_dual_map_eq_bot_of_nmem hp inferInstance
  obtain ⟨μ, hμ, hμJ⟩ := (J : Submodule k L).exists_dual_map_eq_bot_of_nmem hxJ inferInstance
  obtain ⟨a, ha⟩ := hRegular μ x
  obtain ⟨b, hb⟩ := hRegular ℓ x
  have ha₀ : a ≠ 0 := by
    intro h
    have he := ha ε
    rw [h, map_zero, hOne] at he
    exact hμ he.symm
  have hb₀ : b ≠ 0 := fun h => hℓ ((hb p).symm.trans (h ▸ map_zero p))
  obtain ⟨q, hq⟩ := hSeparate (a * b) (mul_ne_zero ha₀ hb₀)
  have hImage : A q x ∈ I.map (A q).toLieHom := LieIdeal.mem_map hx
  have hNe : I.map (A q).toLieHom ≠ ⊥ := by
    intro h
    rw [h, LieSubmodule.mem_bot] at hImage
    exact hx₀ ((A q).injective (hImage.trans (A q).map_zero.symm))
  rw [map_mul, ha, hb] at hq
  by_cases h : I.map (A q).toLieHom = I
  · have hZero : ℓ (A q x) = 0 := by
      have hMem := Submodule.mem_map_of_mem (f := ℓ)
        (show A q x ∈ (I : Submodule k L) from h ▸ hImage)
      rwa [hℓI, Submodule.mem_bot] at hMem
    exact hq (by rw [hZero, mul_zero])
  · have hAtom := atomLieIdeal_map_isAtom (A q).toLieHom (A q).surjective I hI hNe
    have hLe : I.map (A q).toLieHom ≤ J := le_sSup ⟨hAtom, h⟩
    have hZero : μ (A q x) = 0 := by
      have hMem := Submodule.mem_map_of_mem (f := μ)
        (show A q x ∈ (J : Submodule k L) from hLe hImage)
      rwa [hμJ, Submodule.mem_bot] at hMem
    exact hq (by rw [hZero, zero_mul])

end EValuesFactorization
