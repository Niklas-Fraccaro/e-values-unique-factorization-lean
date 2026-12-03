import DomainUnitCharacters
import EValuesFactorization.KillingMatrixNormalizerInner
import EValuesFactorization.HopfDominantDifferential
import EValuesFactorization.ReductiveLieAdjointDerivation
import EValuesFactorization.CompatibleReductiveQuotientTower
import EValuesFactorization.TorusCharacterRestriction

/-! The proper derived adjoint coordinate algebra has only scalar units. -/

noncomputable section

open Function LieAlgebra StrictEUnit WideE
open scoped TensorProduct

namespace EValuesFactorization

universe u

variable {k H D : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing D] [HopfAlgebra k D] [IsDomain D] [Algebra.FiniteType k D]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

omit [IsDomain H] [Algebra.FiniteType k H] in
/-- The first derived ideal of the chosen reductive quotient is Killing
and complementary to its center. -/
theorem UnitriangularKernelQuotient.derived_isKilling_and_isCompl
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData) :
    letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
    let L := hopfInvariantDerivations k Q.base
    IsKilling k (derivedSeries k L 1) ∧ IsCompl (derivedSeries k L 1) (center k L) := by
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : FiniteDimensional k (HopfCotangent k Q.base) := hopfCotangent_finiteDimensional k Q.base
  let L := hopfInvariantDerivations k Q.base
  letI : FiniteDimensional k L := (hopfLieVectorInvariantDerivations (k := k) (H := Q.base)).finiteDimensional
  obtain ⟨⟨J, hJ, hComp⟩, _⟩ := hQ
  letI : IsKilling k J := hJ
  change IsKilling k (derivedSeries k L 1) ∧ IsCompl (derivedSeries k L 1) (center k L)
  rw [reductiveDerived_eq_killingComplement J hComp]
  exact ⟨hJ, hComp⟩

omit [IsDomain D] in
/-- The derived adjoint quotient identifies the original derived ideal
with the entire quotient Lie algebra. -/
def derivedAdjointLieEquiv
    (q : D →ₐc[k] H) (hq : Injective q)
    (hSplit : IsCompl 𝔰 (center k 𝔤))
    (hKer : (hopfInvariantDerivationsMap q).ker = center k 𝔤) :
    𝔰 ≃ₗ⁅k⁆ hopfInvariantDerivations k D := by
  let f := hopfInvariantDerivationsMap q
  let g := f.comp (LieIdeal.incl 𝔰)
  have hf : Surjective f := hopfInvariantDerivationsMap_surjective_of_injective q hq
  have hg : Surjective g := by
    intro x
    obtain ⟨y, rfl⟩ := hf x
    have hy : y ∈ 𝔰 ⊔ center k 𝔤 := hSplit.sup_eq_top ▸ LieSubmodule.mem_top y
    obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ y).mp hy
    have hb' : f b = 0 := LieHom.mem_ker.mp (hKer.symm ▸ hb)
    refine ⟨⟨a, ha⟩, ?_⟩
    change f a = f (a + b)
    rw [LieHom.map_add, hb', add_zero]
  have hgKer : g.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hxZ : x.val ∈ center k 𝔤 :=
      hKer ▸ (LieHom.mem_ker.mpr (LieHom.mem_ker.mp hx))
    have hBoth : x.val ∈ 𝔰 ⊓ center k 𝔤 :=
      (LieSubmodule.mem_inf _ _ _).mpr ⟨x.property, hxZ⟩
    have hx₀ : x.val = 0 := (LieSubmodule.mem_bot _).mp (hSplit.disjoint.le_bot hBoth)
    exact (LieSubmodule.mem_bot _).mpr (Subtype.ext hx₀)
  exact LieEquiv.ofBijective g ⟨g.ker_eq_bot.mp hgKer, hg⟩

omit [IsDomain D] in
/-- The quotient Lie algebra is Killing in the actual derived adjoint
representation. -/
theorem derivedAdjointLie_isKilling
    (q : D →ₐc[k] H) (hq : Injective q)
    (hSplit : IsCompl 𝔰 (center k 𝔤))
    (hKer : (hopfInvariantDerivationsMap q).ker = center k 𝔤)
    [IsKilling k 𝔰] : IsKilling k (hopfInvariantDerivations k D) :=
  (derivedAdjointLieEquiv q hq hSplit hKer).isKilling

omit [IsDomain D] in
/-- The actual derived adjoint quotient has perfect Lie algebra. -/
theorem derivedAdjointLie_is_perfect
    (q : D →ₐc[k] H) (hq : Injective q)
    (hSplit : IsCompl 𝔰 (center k 𝔤))
    (hKer : (hopfInvariantDerivationsMap q).ker = center k 𝔤)
    [FiniteDimensional k 𝔰] [IsKilling k 𝔰] :
    derivedSeries k (hopfInvariantDerivations k D) 1 = ⊤ := by
  let e := derivedAdjointLieEquiv q hq hSplit hKer
  let g := e.toLieHom
  have hg : Surjective g := e.surjective
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := hg x
  have hSource : derivedSeries k 𝔰 1 = ⊤ := derivedSeries_eq_top_of_semisimple
  have hy : y ∈ derivedSeries k 𝔰 1 := hSource.symm ▸ LieSubmodule.mem_top y
  exact LieIdeal.derivedSeries_map_eq (f := g) 1 hg ▸ LieIdeal.mem_map (f := g) hy

set_option maxHeartbeats 1300000 in
/-- On an integral affine group with perfect Lie algebra every unit
is a scalar. Its normalized character has zero Lie differential. -/
theorem constantUnits_of_perfectHopfLie
    (hPerfect : derivedSeries k (hopfInvariantDerivations k D) 1 = ⊤) :
    ∀ u : Dˣ, ∃ a : k, algebraMap k D a = (u : D) := by
  intro u
  let v := normalizedRegularUnit (k := k) u
  have hΔ : Coalgebra.comul (R := k) (v : D) = (v : D) ⊗ₜ[k] (v : D) :=
    normalized_unit_grouplike_of_domain u
  have hε : Coalgebra.counit (R := k) (v : D) = 1 :=
    congrArg Units.val (normalizedRegularUnit_counit (k := k) u)
  let χ : normalizedGrouplikeUnits (k := k) (H := D) :=
    ⟨v, (mem_normalizedGrouplikeUnits (k := k) v).mpr ⟨hΔ, hε⟩⟩
  let ℓ := characterDifferential k χ
  let R := hopfInvariantDerivations k D
  let J : LieIdeal k R :=
    { LinearMap.ker ℓ with lie_mem := fun {x y} _ => characterDifferential_lie k χ x y }
  have hDer : derivedSeries k R 1 ≤ J := by
    change ⁅(⊤ : LieIdeal k R), (⊤ : LieIdeal k R)⁆ ≤ J
    exact (LieSubmodule.lie_le_iff _ _ _).mpr fun x _ y _ => characterDifferential_lie k χ x y
  have hZero : ℓ = 0 := by
    apply LinearMap.ext
    intro x
    change ℓ x = 0
    exact hDer (hPerfect.symm ▸ (LieSubmodule.mem_top x : x ∈ (⊤ : LieIdeal k R)))
  have hv : v = 1 := congrArg Subtype.val (character_eq_one_of_differential_eq_zero k χ hZero)
  have hu : scalarUnit (counitUnit (k := k) u) * v = u := by
    let s := Units.map (algebraMap k D).toMonoidHom
    let a := counitUnit (k := k) u
    change s a * (s a⁻¹ * u) = u
    rw [← mul_assoc, ← s.map_mul, mul_inv_cancel, s.map_one, one_mul]
  refine ⟨(counitUnit (k := k) u : k), ?_⟩
  rw [hv, mul_one] at hu
  exact congrArg Units.val hu

end EValuesFactorization
