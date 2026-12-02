import EValuesFactorization.CharacterHopfAlgebra
import WideE.HopfLieMap
import WideE.InvariantIdeal
import WideE.TorusHopfCoordinates
import Mathlib.Algebra.Lie.Solvable

/-! Tangent faithfulness of character restriction and the character lattice of a split torus. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

section Differential

variable (k : Type*) [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

local notation "Γ" => normalizedGrouplikeUnits (k := k) (H := H)
local notation "𝔤" => hopfInvariantDerivations k H
local notation "ε" => Bialgebra.counitAlgHom k H

/-- The differential of a character is its invariant derivative at the counit. -/
def characterDifferential (u : Γ) : 𝔤 →ₗ[k] k where
  toFun D := ε (D.val (u.val : H))
  map_add' D E := by
    change ε (D.val (u.val : H) + E.val (u.val : H)) = _
    exact (ε).map_add _ _
  map_smul' a D := by
    change ε (a • D.val (u.val : H)) = a • ε (D.val (u.val : H))
    exact map_smul ε a _

/-- An invariant derivation acts on a normalized grouplike by its differential weight. -/
theorem invariantDerivation_apply_character (u : Γ) (D : 𝔤) :
    D.val (u.val : H) = characterDifferential k u D • (u.val : H) := by
  let x : H := u.val
  have hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] x :=
    ((mem_normalizedGrouplikeUnits (k := k) u.val).mp u.property).1
  have hD := D.property x
  change Coalgebra.comul (R := k) (D.val x) =
    D.val.toLinearMap.lTensor H (Coalgebra.comul (R := k) x) at hD
  rw [hx, LinearMap.lTensor_tmul] at hD
  calc
    D.val x = TensorProduct.rid k H
        ((Coalgebra.counit (R := k)).lTensor H (Coalgebra.comul (R := k) (D.val x))) := by
      rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
    _ = characterDifferential k u D • x := by
      rw [hD, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      rfl

/-- Character differentials vanish on Lie commutators. -/
theorem characterDifferential_lie (u : Γ) (D E : 𝔤) :
    characterDifferential k u ⁅D, E⁆ = 0 := by
  let x : H := u.val
  let a : k := characterDifferential k u D
  let b : k := characterDifferential k u E
  have hD : D.val x = a • x := invariantDerivation_apply_character k u D
  have hE : E.val x = b • x := invariantDerivation_apply_character k u E
  have hDE : D.val (E.val x) = b • (a • x) := calc
    _ = D.val (b • x) := congrArg D.val hE
    _ = b • D.val x := map_smul D.val.toLinearMap b x
    _ = _ := congrArg (b • ·) hD
  have hED : E.val (D.val x) = a • (b • x) := calc
    _ = E.val (a • x) := congrArg E.val hD
    _ = a • E.val x := map_smul E.val.toLinearMap a x
    _ = _ := congrArg (a • ·) hE
  have hz : (⁅D, E⁆ : 𝔤).val x = 0 := by
    change D.val (E.val x) - E.val (D.val x) = 0
    rw [hDE, hED, smul_smul, smul_smul, mul_comm b a, sub_self]
  change ε ((⁅D, E⁆ : 𝔤).val x) = 0
  rw [hz, map_zero]

variable [CharZero k] [IsDomain H] [Algebra.FiniteType k H]

/-- A character of a finite-type Hopf domain in characteristic zero is determined by its
differential at the identity. -/
theorem character_eq_one_of_differential_eq_zero (u : Γ)
    (hu : characterDifferential k u = 0) : u = 1 := by
  let x : H := u.val
  let w := x - 1
  let J : Ideal H := Ideal.span {w}
  have hε : ε x = 1 := ((mem_normalizedGrouplikeUnits (k := k) u.val).mp u.property).2
  have hJ : J ≤ hopfAugmentationIdeal k H := by
    change Ideal.span {w} ≤ hopfAugmentationIdeal k H
    rw [Ideal.span_singleton_le_iff_mem]
    change ε (x - 1) = 0
    rw [map_sub, hε, map_one, sub_self]
  have hGen : w ∈ J := Ideal.subset_span (by simp)
  have hD (D : 𝔤) : D.val w = 0 := by
    change D.val (x - 1) = 0
    have h : characterDifferential k u D = 0 := LinearMap.congr_fun hu D
    have hx : D.val x = characterDifferential k u D • x := invariantDerivation_apply_character k u D
    rw [map_sub, D.val.map_one_eq_zero, hx, h, zero_smul, sub_zero]
  have hStable (D : 𝔤) (y : H) (hy : y ∈ J) : D.val y ∈ J := by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [D.val.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
    exact J.mul_mem_right _ hGen
  have hbot := hopfInvariantIdeal_eq_bot J hJ hStable
  rw [hbot] at hGen
  apply Subtype.ext
  apply Units.ext
  exact sub_eq_zero.mp (Ideal.mem_bot.mp hGen)

end Differential

section Restriction

variable {k H A : Type*} [Field k] [CommRing H] [CommRing A]
  [HopfAlgebra k H] [HopfAlgebra k A]

local notation "Γ[" V "]" => normalizedGrouplikeUnits (k := k) (H := V)
local notation "𝔤[" V "]" => hopfInvariantDerivations k V

/-- Pullback of characters along a map of affine group schemes. -/
def hopfCharacterRestriction (f : H →ₐc[k] A) : Γ[H] →* Γ[A] where
  toFun g := ⟨Units.map (f : H →ₐ[k] A).toMonoidHom g.val, by
    obtain ⟨hΔ, hε⟩ := (mem_normalizedGrouplikeUnits (k := k) g.val).mp g.property
    apply (mem_normalizedGrouplikeUnits (k := k) _).mpr
    change Coalgebra.comul (R := k) (f (g.val : H)) =
      f (g.val : H) ⊗ₜ[k] f (g.val : H) ∧ Coalgebra.counit (R := k) (f (g.val : H)) = 1
    constructor
    · simpa only [hΔ, TensorProduct.map_tmul] using
        (CoalgHomClass.map_comp_comul_apply (R := k) f (g.val : H)).symm
    · exact (CoalgHomClass.counit_comp_apply f _).trans hε⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

@[simp] theorem hopfCharacterRestriction_val (f : H →ₐc[k] A) (g : Γ[H]) :
    ((hopfCharacterRestriction f g).val : A) = f (g.val : H) := rfl

/-- Character restriction is injective if the differential hits the Lie algebra modulo
its derived ideal. -/
theorem hopfCharacterRestriction_injective_of_tangent_span
    [CharZero k] [IsDomain H] [Algebra.FiniteType k H] (f : H →ₐc[k] A)
    (hspan : LinearMap.range (hopfInvariantDerivationsMap f).toLinearMap ⊔
      (LieAlgebra.derivedSeries k 𝔤[H] 1).toSubmodule = ⊤) :
    Function.Injective (hopfCharacterRestriction f) := by
  apply (injective_iff_map_eq_one (hopfCharacterRestriction f)).mpr
  intro u hu
  have hf : f (u.val : H) = 1 := congrArg (fun g : Γ[A] => (g.val : A)) hu
  let ℓ := characterDifferential k u
  have hrange : LinearMap.range (hopfInvariantDerivationsMap f).toLinearMap ≤ LinearMap.ker ℓ := by
    rintro _ ⟨D, rfl⟩
    change Bialgebra.counitAlgHom k H ((hopfInvariantDerivationsMap f D).val (u.val : H)) = 0
    calc
      _ = Bialgebra.counitAlgHom k A (D.val (f (u.val : H))) :=
        hopfInvariantDerivationsMap_counit f D (u.val : H)
      _ = 0 := by rw [hf, D.val.map_one_eq_zero, map_zero]
  let K : LieIdeal k 𝔤[H] :=
    { LinearMap.ker ℓ with lie_mem := fun {D E} _ => characterDifferential_lie k u D E }
  have hder : LieAlgebra.derivedSeries k 𝔤[H] 1 ≤ K := by
    change ⁅(⊤ : LieIdeal k 𝔤[H]), (⊤ : LieIdeal k 𝔤[H])⁆ ≤ K
    exact (LieSubmodule.lie_le_iff (⊤ : LieIdeal k 𝔤[H]) K ⊤).mpr
      fun D _ E _ => characterDifferential_lie k u D E
  have hbracket : (LieAlgebra.derivedSeries k 𝔤[H] 1).toSubmodule ≤ LinearMap.ker ℓ :=
    fun _ h => hder h
  have htop : (⊤ : Submodule k 𝔤[H]) ≤ LinearMap.ker ℓ := hspan ▸ sup_le hrange hbracket
  apply character_eq_one_of_differential_eq_zero k u
  ext D
  exact htop (Submodule.mem_top : D ∈ (⊤ : Submodule k 𝔤[H]))

/-- Lifting the center suffices when the Lie algebra is the sum of its center and derived ideal. -/
theorem hopfCharacterRestriction_injective_of_tangent_center
    [CharZero k] [IsDomain H] [Algebra.FiniteType k H] (f : H →ₐc[k] A)
    (hcenter : (LieAlgebra.center k 𝔤[H]).toSubmodule ≤
      LinearMap.range (hopfInvariantDerivationsMap f).toLinearMap)
    (hcompl : IsCompl (LieAlgebra.derivedSeries k 𝔤[H] 1) (LieAlgebra.center k 𝔤[H])) :
    Function.Injective (hopfCharacterRestriction f) := by
  apply hopfCharacterRestriction_injective_of_tangent_span f
  have h : IsCompl (LieAlgebra.center k 𝔤[H]).toSubmodule
      (LieAlgebra.derivedSeries k 𝔤[H] 1).toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr hcompl.symm
  apply top_unique
  rw [← h.sup_eq_top]
  exact sup_le_sup_right hcenter _

end Restriction

section SplitTorus

variable (k : Type*) [Field k] {Λ : Type*} [CommGroup Λ]

local notation "Γ[" V "]" => normalizedGrouplikeUnits (k := k) (H := V)
local notation "T" => MonoidAlgebra k Λ

/-- A lattice element gives the corresponding torus monomial as a character. -/
def splitTorusMonomial : Λ →* Γ[T] where
  toFun a := ⟨(MonoidAlgebra.of k Λ).toHomUnits a,
    (mem_normalizedGrouplikeUnits (k := k) _).mpr
      ⟨comul_monoidAlgebra_of a, counit_monoidAlgebra_of a⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)

@[simp] theorem splitTorusMonomial_val (a : Λ) :
    ((splitTorusMonomial k a).val : T) = MonoidAlgebra.of k Λ a := rfl

/-- The character group of a split torus is its literal monomial lattice. -/
def splitTorusCharacterGroupEquiv : Λ ≃* Γ[T] :=
  MulEquiv.ofBijective (splitTorusMonomial k) ⟨by
    intro a b h
    exact MonoidAlgebra.of_injective (congrArg (fun g : Γ[T] => (g.val : T)) h), by
    intro g
    obtain ⟨hΔ, hε⟩ := (mem_normalizedGrouplikeUnits (k := k) g.val).mp g.property
    obtain ⟨a, ha⟩ := exists_monoidAlgebra_of_of_grouplike (g.val : T) hΔ hε
    exact ⟨a, Subtype.ext (Units.ext ha)⟩⟩

variable {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- Restriction to a split torus takes each character to its actual lattice exponent. -/
def splitTorusCharacterRestriction (f : H →ₐc[k] T) : Γ[H] →* Λ :=
  (splitTorusCharacterGroupEquiv k).symm.toMonoidHom.comp (hopfCharacterRestriction f)

@[simp] theorem splitTorusCharacterRestriction_monomial (f : H →ₐc[k] T) (u : Γ[H]) :
    MonoidAlgebra.of k Λ (splitTorusCharacterRestriction k f u) = f (u.val : H) :=
  congrArg (fun g : Γ[T] => (g.val : T))
    ((splitTorusCharacterGroupEquiv k).apply_symm_apply (hopfCharacterRestriction f u))

/-- Under the tangent-span criterion, every character embeds in the torus lattice. -/
theorem splitTorusCharacterRestriction_injective_of_tangent_span
    [CharZero k] [IsDomain H] [Algebra.FiniteType k H] (f : H →ₐc[k] T)
    (hspan : LinearMap.range (hopfInvariantDerivationsMap f).toLinearMap ⊔
      (LieAlgebra.derivedSeries k (hopfInvariantDerivations k H) 1).toSubmodule = ⊤) :
    Function.Injective (splitTorusCharacterRestriction k f) :=
  (splitTorusCharacterGroupEquiv k).symm.injective.comp
    (hopfCharacterRestriction_injective_of_tangent_span f hspan)

variable {Λ' : Type*} [CommGroup Λ']

@[simp] theorem splitTorus_mapDomain_monomial (f : Λ →* Λ') (a : Λ) :
    MonoidAlgebra.mapDomainBialgHom k f (MonoidAlgebra.of k Λ a) =
      MonoidAlgebra.of k Λ' (f a) := MonoidAlgebra.mapDomain_single

/-- Every Hopf map of split torus coordinate algebras comes from its lattice map. -/
def splitTorusLatticeMap (f : T →ₐc[k] MonoidAlgebra k Λ') : Λ →* Λ' :=
  (splitTorusCharacterRestriction k f).comp (splitTorusMonomial k)

@[simp] theorem mapDomainBialgHom_splitTorusLatticeMap (f : T →ₐc[k] MonoidAlgebra k Λ') :
    MonoidAlgebra.mapDomainBialgHom k (splitTorusLatticeMap k f) = f := by
  apply BialgHom.coe_algHom_injective
  apply MonoidAlgebra.algHom_ext
  intro a
  change MonoidAlgebra.mapDomainBialgHom k (splitTorusLatticeMap k f) (MonoidAlgebra.of k Λ a) =
    f (MonoidAlgebra.of k Λ a)
  rw [splitTorus_mapDomain_monomial]
  exact splitTorusCharacterRestriction_monomial k f (splitTorusMonomial k a)

@[simp] theorem splitTorusLatticeMap_mapDomainBialgHom (f : Λ →* Λ') :
    splitTorusLatticeMap k (MonoidAlgebra.mapDomainBialgHom k f) = f := by
  apply MonoidHom.ext
  intro a
  apply MonoidAlgebra.of_injective (k := k)
  calc
    _ = MonoidAlgebra.mapDomainBialgHom k f (MonoidAlgebra.of k Λ a) :=
      splitTorusCharacterRestriction_monomial k _ (splitTorusMonomial k a)
    _ = _ := splitTorus_mapDomain_monomial k f a

/-- The lattice maps and the Hopf maps between split torus coordinates are equivalent. -/
def splitTorusHopfHomEquiv : (Λ →* Λ') ≃ (T →ₐc[k] MonoidAlgebra k Λ') where
  toFun := MonoidAlgebra.mapDomainBialgHom k
  invFun := splitTorusLatticeMap k
  left_inv := splitTorusLatticeMap_mapDomainBialgHom k
  right_inv := mapDomainBialgHom_splitTorusLatticeMap k

variable {H' : Type*} [CommRing H'] [HopfAlgebra k H']

/-- Restriction commutes with compatible stage and split-torus maps. -/
theorem splitTorusCharacterRestriction_natural
    (f : H →ₐc[k] T) (f' : H' →ₐc[k] MonoidAlgebra k Λ')
    (g : H →ₐc[k] H') (r : Λ →* Λ')
    (h : (MonoidAlgebra.mapDomainBialgHom k r).comp f = f'.comp g) :
    r.comp (splitTorusCharacterRestriction k f) =
      (splitTorusCharacterRestriction k f').comp (hopfCharacterRestriction g) := by
  apply MonoidHom.ext
  intro a
  apply MonoidAlgebra.of_injective (k := k)
  calc
    _ = MonoidAlgebra.mapDomainBialgHom k r
        (MonoidAlgebra.of k Λ (splitTorusCharacterRestriction k f a)) :=
      (splitTorus_mapDomain_monomial k r (splitTorusCharacterRestriction k f a)).symm
    _ = MonoidAlgebra.mapDomainBialgHom k r (f (a.val : H)) := by
      rw [splitTorusCharacterRestriction_monomial]
    _ = f' (g (a.val : H)) := DFunLike.congr_fun h _
    _ = _ := (splitTorusCharacterRestriction_monomial k f' (hopfCharacterRestriction g a)).symm

end SplitTorus

end

end EValuesFactorization
