import EValuesFactorization.CharacterPhases

/-! Numerical character algebras and the exponential coefficient algebra in Proposition 5. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

local notation "k₀" => WideE.AlgebraicComplex
local notation "Γ[" A "]" => normalizedGrouplikeUnits (k := k₀) (H := A)

section CoefficientAlgebra

variable {I : Type*} {H : I → Type*} [∀ i, CommRing (H i)] [∀ i, Bialgebra k₀ (H i)]
  (j : ∀ i, H i →ₐ[k₀] ℂ)

/-- The numerical values of all normalized grouplike units in a family of stages. -/
def numericalGrouplikeValues : Set ℂ :=
  {z | ∃ (i : I) (g : Γ[H i]), j i (g.val : H i) = z}

variable (classify : ∀ i (u : (H i)ˣ), WideE.IsAlgebraicScalarExp (j i (u : H i)))

include classify in
/-- The numerical values of classified characters lie in the exponential coefficient algebra. -/
theorem numericalGrouplikeValues_subset_exponentialAlgebra :
    numericalGrouplikeValues j ⊆ exponentialAlgebra := by
  rintro _ ⟨i, g, rfl⟩
  exact scalarExp_mem_exponentialAlgebra (classify i g.val)

include classify in
/-- A family of stages representing every phase generates exactly the exponential coefficient
algebra. A nonzero algebraic multiple of each exponential monomial suffices. -/
theorem adjoin_numericalGrouplikeValues_eq_exponentialAlgebra
    (hphase : ∀ b : k₀, ∃ a : k₀, a ≠ 0 ∧
      (a : ℂ) * Complex.exp (b : ℂ) ∈ numericalGrouplikeValues j) :
    Algebra.adjoin k₀ (numericalGrouplikeValues j) = exponentialAlgebra := by
  refine le_antisymm (Algebra.adjoin_le
    (numericalGrouplikeValues_subset_exponentialAlgebra j classify)) ?_
  rw [exponentialAlgebra_eq_adjoin]
  apply Algebra.adjoin_le
  rintro _ ⟨b, rfl⟩
  obtain ⟨a, ha, hvalue⟩ := hphase b
  let C := Algebra.adjoin k₀ (numericalGrouplikeValues j)
  have hmon : (a : ℂ) * Complex.exp (b : ℂ) ∈ C := Algebra.subset_adjoin hvalue
  have hcoeff : (↑(a⁻¹) : ℂ) ∈ C := C.algebraMap_mem a⁻¹
  have hcancel : (↑(a⁻¹) : ℂ) * (a : ℂ) = 1 :=
    congrArg (fun c : k₀ => (c : ℂ)) (inv_mul_cancel₀ ha)
  have h := C.mul_mem hcoeff hmon
  rwa [← mul_assoc, hcancel, one_mul] at h

/-- The same algebra identification, with phase coverage stated in terms of the phase maps. -/
theorem adjoin_numericalGrouplikeValues_eq_exponentialAlgebra_of_phase_cover
    (hcover : ∀ b : k₀, ∃ (i : I) (g : Additive (Γ[H i])),
      normalizedGrouplikePhase (j i) (classify i) g = b) :
    Algebra.adjoin k₀ (numericalGrouplikeValues j) = exponentialAlgebra := by
  apply adjoin_numericalGrouplikeValues_eq_exponentialAlgebra j classify
  intro b
  obtain ⟨i, g, hg⟩ := hcover b
  obtain ⟨a, ha, h⟩ := normalizedGrouplikePhase_spec (j i) (classify i) g
  exact ⟨a, ha, i, Additive.toMul g, by simpa only [hg] using h⟩

end CoefficientAlgebra

section Functoriality

variable {H K : Type*} [CommRing H] [CommRing K] [Bialgebra k₀ H] [Bialgebra k₀ K]

/-- An algebra map preserving normalized grouplikes induces a homomorphism of character groups. -/
def normalizedGrouplikeUnitsMap (f : H →ₐ[k₀] K)
    (hf : ∀ g : Γ[H], Units.map f.toMonoidHom g.val ∈ Γ[K]) :
    Γ[H] →* Γ[K] where
  toFun g := ⟨Units.map f.toMonoidHom g.val, hf g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

/-- Bialgebra homomorphisms preserve normalized grouplike units. -/
theorem map_mem_normalizedGrouplikeUnits (f : H →ₐc[k₀] K) (g : Γ[H]) :
    Units.map (f : H →ₐ[k₀] K).toMonoidHom g.val ∈ Γ[K] := by
  obtain ⟨hΔ, hε⟩ := (mem_normalizedGrouplikeUnits (k := k₀) g.val).mp g.property
  apply (mem_normalizedGrouplikeUnits (k := k₀) _).mpr
  change Coalgebra.comul (R := k₀) (f (g.val : H)) =
    f (g.val : H) ⊗ₜ[k₀] f (g.val : H) ∧ Coalgebra.counit (R := k₀) (f (g.val : H)) = 1
  constructor
  · simpa only [hΔ, TensorProduct.map_tmul] using
      (CoalgHomClass.map_comp_comul_apply (R := k₀) f (g.val : H)).symm
  · exact (CoalgHomClass.counit_comp_apply f _).trans hε

variable (j : H →ₐ[k₀] ℂ) (j' : K →ₐ[k₀] ℂ)
  (classify : ∀ u : Hˣ, WideE.IsAlgebraicScalarExp (j (u : H)))
  (classify' : ∀ u : Kˣ, WideE.IsAlgebraicScalarExp (j' (u : K)))

/-- Character phases are unchanged under maps commuting with numerical evaluation. -/
theorem normalizedGrouplikePhase_comp_map (f : H →ₐ[k₀] K)
    (hf : ∀ g : Γ[H], Units.map f.toMonoidHom g.val ∈ Γ[K]) (hj : j'.comp f = j) :
    (normalizedGrouplikePhase j' classify').comp
        (MonoidHom.toAdditive (normalizedGrouplikeUnitsMap f hf)) =
      normalizedGrouplikePhase j classify := by
  apply AddMonoidHom.ext
  intro g
  obtain ⟨a, ha, hg⟩ := normalizedGrouplikePhase_spec j classify g
  change exponentialPhaseOfUnit j' classify'
      (Units.map f.toMonoidHom (Additive.toMul g).val) = _
  apply exponentialPhaseOfUnit_eq j' classify' _ ha
  change j' (f ((Additive.toMul g).val : H)) = _
  exact (DFunLike.congr_fun hj ((Additive.toMul g).val : H)).trans hg

end Functoriality

end EValuesFactorization