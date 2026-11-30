import EValuesFactorization.Units

/-! Normalizing exponential monomials at an algebraic point, as in Proposition 5. -/

namespace EValuesFactorization

noncomputable section

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra

local instance normalizedExponentialAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra
local instance normalizedExponentialModule : Module k₀ B₀ := normalizedExponentialAlgebra.toModule

set_option synthInstance.maxHeartbeats 120000

private theorem exponentialValue_mul_law (a b : k₀) :
    exponentialValue (a + b) = exponentialValue a * exponentialValue b := by
  apply Subtype.ext
  exact Complex.exp_add _ _

private theorem exponentialValue_isUnit (b : k₀) : IsUnit (exponentialValue b) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨exponentialValue (-b), ?_⟩
  rw [← exponentialValue_mul_law, add_neg_cancel]
  exact Subtype.ext Complex.exp_zero

variable {E : Type*} [CommRing E] [Algebra k₀ E]
  (f : B₀ →ₐ[k₀] E) (ε : E →ₐ[k₀] k₀)

private theorem exponentialPoint_ne_zero (b : k₀) : ε (f (exponentialValue b)) ≠ 0 :=
  (((exponentialValue_isUnit b).map f).map ε).ne_zero

/-- The image of an exponential monomial with counit normalized to one. -/
def normalizedExponential (b : k₀) : E :=
  f (algebraMap k₀ B₀ (ε (f (exponentialValue b)))⁻¹ * exponentialValue b)

theorem normalizedExponential_point (b : k₀) : ε (normalizedExponential f ε b) = 1 := by
  simp only [normalizedExponential, map_mul, f.commutes, ε.commutes]
  exact inv_mul_cancel₀ (exponentialPoint_ne_zero f ε b)

theorem normalizedExponential_add (a b : k₀) :
    normalizedExponential f ε (a + b) =
      normalizedExponential f ε a * normalizedExponential f ε b := by
  have h : (ε (f (exponentialValue a)) * ε (f (exponentialValue b)))⁻¹ =
      (ε (f (exponentialValue a)))⁻¹ * (ε (f (exponentialValue b)))⁻¹ := by
    field_simp [exponentialPoint_ne_zero f ε a, exponentialPoint_ne_zero f ε b]
  simp only [normalizedExponential, exponentialValue_mul_law, map_mul, h]
  ac_rfl

/-- Different exponential exponents give different normalized coordinates. -/
theorem normalizedExponential_injective (hf : Function.Injective f) :
    Function.Injective (normalizedExponential f ε) := by
  classical
  intro a b h
  let c := (ε (f (exponentialValue a)))⁻¹
  let d := (ε (f (exponentialValue b)))⁻¹
  have hs : AddMonoidAlgebra.single a c = AddMonoidAlgebra.single b d := by
    apply exponentialEval_injective exponentialIndependence
    rw [exponentialEval_single, exponentialEval_single]
    exact congrArg (fun t : B₀ => (t : ℂ)) (hf h)
  by_contra hab
  have hba : b ≠ a := fun h => hab h.symm
  have h0 : c = 0 := by
    have hcoeff := congrArg (fun v : AddMonoidAlgebra k₀ k₀ => v a) hs
    simpa [AddMonoidAlgebra.single, Finsupp.single_apply, hba] using hcoeff
  exact (inv_ne_zero (exponentialPoint_ne_zero f ε a)) h0

/-- Among the scalar exponential monomials the normalization leaves precisely
one representative for each exponent. -/
theorem existsUnique_normalizedExponential_of_scalar (hf : Function.Injective f) (x : E)
    (hx : ε x = 1) (hs : ∃ a b : k₀, f (algebraMap k₀ B₀ a * exponentialValue b) = x) :
    ∃! b, normalizedExponential f ε b = x := by
  obtain ⟨a, b, rfl⟩ := hs
  have hp : a * ε (f (exponentialValue b)) = 1 := by
    simp only [map_mul, f.commutes, ε.commutes] at hx
    exact hx
  have ha : a = (ε (f (exponentialValue b)))⁻¹ := by
    calc
      a = a * ε (f (exponentialValue b)) * (ε (f (exponentialValue b)))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (exponentialPoint_ne_zero f ε b), mul_one]
      _ = _ := by rw [hp, one_mul]
  have hb : normalizedExponential f ε b = f (algebraMap k₀ B₀ a * exponentialValue b) := by
    rw [normalizedExponential, ← ha]
  exact ⟨b, hb, fun c hc => normalizedExponential_injective f ε hf (hc.trans hb.symm)⟩

/-- The normalized coordinates still generate the image of the exponential
coefficient algebra. -/
theorem adjoin_normalizedExponentials_eq_range :
    Algebra.adjoin k₀ (Set.range (normalizedExponential f ε)) = f.range := by
  let A := Algebra.adjoin k₀ (Set.range (normalizedExponential f ε))
  have hmon (b : k₀) : f (exponentialValue b) ∈ A := by
    have he : f (exponentialValue b) =
        algebraMap k₀ E (ε (f (exponentialValue b))) * normalizedExponential f ε b := by
      rw [normalizedExponential, map_mul, f.commutes, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (exponentialPoint_ne_zero f ε b), map_one, one_mul]
    rw [he]
    exact A.mul_mem (A.algebraMap_mem _) (Algebra.subset_adjoin ⟨b, rfl⟩)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨b, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := algebraicExponentialGroupAlgebraEquiv.surjective y
    induction p using Finsupp.induction_linear with
    | zero => simpa only [map_zero] using A.zero_mem
    | add p q hp hq =>
      simpa only [map_add] using A.add_mem hp hq
    | single b c =>
      have hp : algebraicExponentialGroupAlgebraEquiv (AddMonoidAlgebra.single b c) =
          algebraMap k₀ B₀ c * exponentialValue b := by
        apply Subtype.ext
        exact exponentialEval_single b c
      change f (algebraicExponentialGroupAlgebraEquiv (AddMonoidAlgebra.single b c)) ∈ A
      rw [hp, map_mul, f.commutes]
      exact A.mul_mem (A.algebraMap_mem _) (hmon b)

/-- The unit description identifies a normalized unit of any of the complex
value algebras with a unique algebraic exponential exponent. -/
theorem existsUnique_pointNormalized_complexExponential
    (E' : Subalgebra k₀ ℂ) (hB : B₀ ≤ E') (p : E' →ₐ[k₀] k₀)
    (x : E') (hx : p x = 1) (hexp : WideE.IsAlgebraicScalarExp (x : ℂ)) :
    ∃! b, normalizedExponential (Subalgebra.inclusion hB) p b = x := by
  apply existsUnique_normalizedExponential_of_scalar _ _ (Subalgebra.inclusion_injective hB) x hx
  obtain ⟨a, b, ha, _, hb, h⟩ := hexp
  refine ⟨⟨a, mem_algebraicClosure_iff.mpr ha⟩, ⟨b, mem_algebraicClosure_iff.mpr hb⟩, ?_⟩
  exact Subtype.ext h.symm

end

end EValuesFactorization
