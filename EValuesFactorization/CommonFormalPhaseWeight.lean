import EValuesFactorization.FiniteFormalPhaseLattice
import EValuesFactorization.FormalPhaseDifferential
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Two finite formal phase lattices embed compatibly into one phase lattice. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries

namespace EValuesFactorization

variable {K α β : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem phaseWeight_latticeHom_of_generators (w : (α →₀ ℤ) →+ K)
    {m : ℕ} (wt : (Fin m →₀ ℤ) →+ K) (z : α → (Fin m →₀ ℤ))
    (hz : ∀ i, wt (z i) = w (Finsupp.single i 1)) :
    ∃ g : (α →₀ ℤ) →+ (Fin m →₀ ℤ), wt.comp g = w := by
  let g := Finsupp.liftAddHom (fun i => zmultiplesHom (Fin m →₀ ℤ) (z i))
  refine ⟨g, ?_⟩
  apply Finsupp.addHom_ext'
  intro i
  apply AddMonoidHom.ext_int
  change wt (g (Finsupp.single i 1)) = w (Finsupp.single i 1)
  rw [show g (Finsupp.single i 1) = z i by simp [g, Finsupp.liftAddHom_apply_single]]
  exact hz i

/-- A single injective weight contains the images of both original finite
phase lattices, and preserves every original weight. -/
theorem exists_commonFormalPhaseWeight [Fintype α] [Fintype β]
    (w₀ : (α →₀ ℤ) →+ K) (w₁ : (β →₀ ℤ) →+ K) :
    ∃ (m : ℕ) (wt : (Fin m →₀ ℤ) →+ K)
      (g₀ : (α →₀ ℤ) →+ (Fin m →₀ ℤ)) (g₁ : (β →₀ ℤ) →+ (Fin m →₀ ℤ)),
      Function.Injective wt ∧ wt.comp g₀ = w₀ ∧ wt.comp g₁ = w₁ := by
  let a : α ⊕ β → K := Sum.elim (fun i => w₀ (Finsupp.single i 1)) (fun j => w₁ (Finsupp.single j 1))
  obtain ⟨m, wt, z, hwt, hz⟩ := exists_injective_formalPhaseWeight a
  obtain ⟨g₀, hg₀⟩ := phaseWeight_latticeHom_of_generators w₀ wt (z ∘ Sum.inl) (fun i => hz (.inl i))
  obtain ⟨g₁, hg₁⟩ := phaseWeight_latticeHom_of_generators w₁ wt (z ∘ Sum.inr) (fun j => hz (.inr j))
  exact ⟨m, wt, g₀, g₁, hwt, hg₀, hg₁⟩

local notation "B" => Polynomial (LaurentSeries K)

local instance (priority := 2500) commonFormalPhaseGround : Module K B := Algebra.toModule

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
omit [CharZero K] in
/-- A weight-preserving domain map transports the actual phase derivation. -/
theorem formalPhaseMapDomain_differential (D : Derivation K B B)
    (w : (α →₀ ℤ) →+ K) (wt : (β →₀ ℤ) →+ K) (g : (α →₀ ℤ) →+ (β →₀ ℤ))
    (hg : wt.comp g = w) (f : LaurentLattice α B) :
    let e := AddMonoidAlgebra.mapDomainRingHom B g
    phaseDerivation D wt (e f) = e (phaseDerivation D w f) := by
  let e := AddMonoidAlgebra.mapDomainRingHom B g
  change phaseDerivation D wt (e f) = e (phaseDerivation D w f)
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a b =>
    have hsingle (z : B) : e (AddMonoidAlgebra.single a z) = AddMonoidAlgebra.single (g a) z :=
      Finsupp.mapDomain_single
    have ha : wt (g a) = w a := DFunLike.congr_fun hg a
    change phaseDerivation D wt (e (AddMonoidAlgebra.single a b)) =
      e (phaseDerivation D w (AddMonoidAlgebra.single a b))
    rw [hsingle, phaseDerivation_single, phaseDerivation_single, hsingle, ha]

end EValuesFactorization
