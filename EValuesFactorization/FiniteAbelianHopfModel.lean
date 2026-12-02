import EValuesFactorization.ProductMuHopfModel
import EValuesFactorization.CharacterHopfAlgebra
import WideE.HopfCartier
import WideE.LaurentEtaleFiber
import WideE.HopfPointGroup
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Characters give the split cyclic Hopf model of a finite abelian group scheme. -/

noncomputable section

open scoped TensorProduct
open WideE

namespace EValuesFactorization

universe u

section FiniteHopf

variable (k H : Type u) [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Module.Finite k H]

/-- In characteristic zero a finite Hopf algebra over an algebraically closed field is étale. -/
theorem finiteHopfEtale : Algebra.Etale k H := by
  letI : Algebra.FiniteType k H := inferInstance
  letI : IsReduced H := WideE.hopfIsReduced_of_charZero k H
  letI : IsArtinianRing H := isArtinian_of_tower k (inferInstance : IsArtinian k H)
  let e : H ≃ₐ[k] (∀ i : MaximalSpectrum H, H ⧸ i.asIdeal) :=
    { IsArtinianRing.equivPi H with commutes' := fun _ => rfl }
  let split (i : MaximalSpectrum H) : (H ⧸ i.asIdeal) ≃ₐ[k] k := by
    letI : Field (H ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal
    letI : Module.Finite k (H ⧸ i.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k i.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
    exact (AlgEquiv.ofBijective (Algebra.ofId k (H ⧸ i.asIdeal))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  apply (Algebra.Etale.iff_exists_algEquiv_prod (K := k) (A := H)).mpr
  exact ⟨MaximalSpectrum H, inferInstance, fun _ => k, fun _ => inferInstance,
    fun _ => inferInstance, e.trans (AlgEquiv.piCongrRight split), fun _ => ⟨inferInstance, inferInstance⟩⟩

end FiniteHopf

section PointCharacters

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.Etale k H]

local notation "Points" => (H →ₐ[k] k)

private theorem tensor_eq_of_all_point_evaluations {x y : H ⊗[k] H}
    (h : ∀ p q : Points, tensorPoint p q x = tensorPoint p q y) : x = y := by
  classical
  letI : Finite Points := WideE.finite_etalePoints
  letI : Fintype Points := Fintype.ofFinite Points
  let e : H ≃ₐ[k] (Points → k) := WideE.etalePointProductEquiv
  let E : H ⊗[k] H ≃ₗ[k] (Points → H) :=
    (TensorProduct.congr (LinearEquiv.refl k H) e.toLinearEquiv).trans
      (TensorProduct.piScalarRight k k H Points)
  have hE (p q : Points) (z : H ⊗[k] H) : p (E z q) = tensorPoint p q z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
        simp only [E, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, AlgEquiv.toLinearEquiv_apply,
          e, WideE.etalePointProductEquiv_apply, tensorPoint_tmul, map_smul, smul_eq_mul, mul_comm]
    | add z w hz hw => simp only [map_add, Pi.add_apply, hz, hw]
  apply E.injective
  funext q
  apply e.injective
  funext p
  change p (E x q) = p (E y q)
  rw [hE, hE, h]

local instance : Group Points := hopfPointGroup

private def pointCharacterUnits : (Points →* kˣ) →* Hˣ := by
  let e : H ≃ₐ[k] (Points → k) := WideE.etalePointProductEquiv
  let pointwise : (Points →* kˣ) →* (Points → k)ˣ := {
    toFun χ := ⟨fun p => χ p, fun p => ↑((χ p)⁻¹),
      funext fun p => Units.mul_inv (χ p), funext fun p => Units.inv_mul (χ p)⟩
    map_one' := Units.ext (funext fun _ => rfl)
    map_mul' _ _ := Units.ext (funext fun _ => rfl)
  }
  exact (Units.map e.symm.toMonoidHom).comp pointwise

private theorem apply_pointCharacterUnits (χ : Points →* kˣ) (p : Points) :
    p (pointCharacterUnits χ : H) = χ p := by
  let e : H ≃ₐ[k] (Points → k) := WideE.etalePointProductEquiv
  change e (e.symm (fun p => (χ p : k))) p = _
  rw [e.apply_symm_apply]

private theorem pointCharacterUnits_injective :
    Function.Injective (pointCharacterUnits (k := k) (H := H)) := by
  intro χ ψ h
  apply MonoidHom.ext
  intro p
  apply Units.ext
  rw [← apply_pointCharacterUnits χ p, ← apply_pointCharacterUnits ψ p, h]

private theorem comul_pointCharacterUnits (χ : Points →* kˣ) :
    Coalgebra.comul (R := k) (pointCharacterUnits χ : H) =
      (pointCharacterUnits χ : H) ⊗ₜ[k] (pointCharacterUnits χ : H) := by
  apply tensor_eq_of_all_point_evaluations
  intro p q
  rw [tensorPoint_tmul, apply_pointCharacterUnits, apply_pointCharacterUnits]
  change (p * q) (pointCharacterUnits χ : H) = _
  rw [apply_pointCharacterUnits, map_mul, Units.val_mul]

private theorem counit_pointCharacterUnits (χ : Points →* kˣ) :
    Coalgebra.counit (R := k) (pointCharacterUnits χ : H) = 1 := by
  change (1 : Points) (pointCharacterUnits χ : H) = 1
  rw [apply_pointCharacterUnits, map_one, Units.val_one]

end PointCharacters

section MultiplicativeCharacterAlgebra

variable {k H G : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Monoid G]
  (γ : G →* Hˣ)

private def multiplicativeCharacterAlgebraHom : MonoidAlgebra k G →ₐ[k] H :=
  MonoidAlgebra.lift k G H ((Units.coeHom H).comp γ)

private theorem multiplicativeCharacterAlgebraHom_single (a : G) (c : k) :
    multiplicativeCharacterAlgebraHom γ (MonoidAlgebra.single a c) = c • (γ a : H) :=
  MonoidAlgebra.lift_single _ _ _

variable
  (hΔ : ∀ a : G, Coalgebra.comul (R := k) (γ a : H) = (γ a : H) ⊗ₜ[k] (γ a : H))
  (hε : ∀ a : G, Coalgebra.counit (R := k) (γ a : H) = 1)

private def multiplicativeCharacterAlgebraBialgHom : MonoidAlgebra k G →ₐc[k] H :=
  BialgHom.ofAlgHom (multiplicativeCharacterAlgebraHom γ) (by
    apply Finsupp.lhom_ext'
    intro a
    apply LinearMap.ext_ring
    change Coalgebra.counit (R := k) (multiplicativeCharacterAlgebraHom γ (MonoidAlgebra.single a 1)) =
      Coalgebra.counit (R := k) (MonoidAlgebra.single a (1 : k))
    rw [multiplicativeCharacterAlgebraHom_single, one_smul, hε, MonoidAlgebra.counit_single,
      Bialgebra.counit_one])
    (by
      apply Finsupp.lhom_ext'
      intro a
      apply LinearMap.ext_ring
      let f := multiplicativeCharacterAlgebraHom (k := k) γ
      change TensorProduct.map f.toLinearMap f.toLinearMap
          (Coalgebra.comul (R := k) (MonoidAlgebra.single a (1 : k))) =
        Coalgebra.comul (R := k) (f (MonoidAlgebra.single a 1))
      simp only [f, MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply, AlgHom.toLinearMap_apply,
        multiplicativeCharacterAlgebraHom_single, one_smul, hΔ])

private theorem multiplicativeCharacterAlgebraBialgHom_injective (h : Function.Injective γ) :
    Function.Injective (multiplicativeCharacterAlgebraBialgHom γ hΔ hε) := by
  let χ (a : G) : H := γ a
  let f := multiplicativeCharacterAlgebraHom (k := k) γ
  have hf : f.toLinearMap = Finsupp.linearCombination k χ := by
    apply Finsupp.lhom_ext'
    intro a
    apply LinearMap.ext_ring
    change f (MonoidAlgebra.single a 1) = Finsupp.linearCombination k χ (Finsupp.single a 1)
    rw [Finsupp.linearCombination_single]
    exact multiplicativeCharacterAlgebraHom_single γ a 1
  change Function.Injective f.toLinearMap
  rw [hf]
  exact (linearIndependent_of_distinct_grouplikes χ
    (fun _ _ h₁ => h (Units.ext h₁)) hΔ hε).finsuppLinearCombination_injective

private def multiplicativeCharacterAlgebraBialgEquiv [Fintype G] [Module.Finite k H]
    (h : Function.Injective γ) (hDim : Module.finrank k H = Fintype.card G) :
    MonoidAlgebra k G ≃ₐc[k] H := by
  let F := multiplicativeCharacterAlgebraBialgHom γ hΔ hε
  let f : MonoidAlgebra k G →ₐ[k] H := F
  letI : Module.Finite k (MonoidAlgebra k G) := inferInstanceAs (Module.Finite k (G →₀ k))
  have hInj : Function.Injective f := multiplicativeCharacterAlgebraBialgHom_injective γ hΔ hε h
  have hRank : Module.finrank k (MonoidAlgebra k G) = Module.finrank k H :=
    (Module.finrank_finsupp_self k).trans hDim.symm
  have hSurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRank (f := f.toLinearMap)).mp hInj
  let a := AlgEquiv.ofBijective f ⟨hInj, hSurj⟩
  let c : MonoidAlgebra k G ≃ₗc[k] H :=
    { a.toLinearEquiv with
      counit_comp := F.counit_comp
      map_comp_comul := F.map_comp_comul }
  exact { c, a.toMulEquiv with }

end MultiplicativeCharacterAlgebra

section Product

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Module.Finite k H]

/-- A finite abelian group scheme over the algebraically closed characteristic-zero
field has a coordinate bialgebra isomorphic to that of a product of cyclic μ groups. -/
theorem exists_muProductCoordinateAlgebra_equiv_of_abelianPoints
    (hAbelian : ∀ p q : H →ₐ[k] k, hopfPointMul p q = hopfPointMul q p) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ),
      (∀ i, 1 < n i) ∧ (∏ i, n i) = Module.finrank k H ∧
      Nonempty (H ≃ₐc[k] MuProductCoordinateAlgebra k n) := by
  classical
  letI : Algebra.Etale k H := finiteHopfEtale k H
  let Points := H →ₐ[k] k
  letI : CommGroup Points := { (hopfPointGroup : Group Points) with mul_comm := hAbelian }
  letI : Finite Points := WideE.finite_etalePoints
  letI : Fintype Points := Fintype.ofFinite Points
  letI : NeZero ((Monoid.exponent Points : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let Characters := Points →* kˣ
  obtain ⟨dual⟩ : Nonempty (Characters ≃* Points) :=
    CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Points k
  letI : Finite Characters := Finite.of_injective dual dual.injective
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Characters
  let G := ∀ i, Multiplicative (ZMod (n i))
  letI : Fintype G := Fintype.ofEquiv Points (dual.symm.trans e).toEquiv
  have hDim : Module.finrank k H = Fintype.card G := calc
    _ = Module.finrank k (Points → k) := WideE.etalePointProductEquiv.toLinearEquiv.finrank_eq
    _ = Fintype.card Points := Module.finrank_fintype_fun_eq_card k
    _ = _ := Fintype.card_congr (dual.symm.trans e).toEquiv
  have hOrder : Nat.card G = ∏ i, n i := by
    letI : ∀ i, NeZero (n i) := fun i => NeZero.of_gt (hn i)
    rw [show Nat.card G = Nat.card (∀ i, Multiplicative (ZMod (n i))) from rfl, Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hFactors : (∏ i, n i) = Module.finrank k H :=
    hOrder.symm.trans ((Nat.card_eq_fintype_card (α := G)).trans hDim.symm)
  let γ : G →* Hˣ := pointCharacterUnits.comp e.symm.toMonoidHom
  have hInj : Function.Injective γ := pointCharacterUnits_injective.comp e.symm.injective
  have hΔ (a : G) : Coalgebra.comul (R := k) (γ a : H) = (γ a : H) ⊗ₜ[k] (γ a : H) :=
    comul_pointCharacterUnits (e.symm a)
  have hε (a : G) : Coalgebra.counit (R := k) (γ a : H) = 1 :=
    counit_pointCharacterUnits (e.symm a)
  let μ := multiplicativeCharacterAlgebraBialgEquiv γ hΔ hε hInj hDim
  exact ⟨ι, inferInstance, n, hn, hFactors, ⟨μ.symm⟩⟩

end Product

namespace TateDisk

open Polynomial
open scoped NNReal

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] [CharZero K] {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

/-- A finite abelian torsor admits the tame analytic section whenever the covering degree
is a positive prime-to-`p` multiple of the rank of its coordinate algebra. -/
theorem exists_section_under_powerCover_of_finiteAbelianGroup
    (L₀ L₁ : Type*) [CommRing L₀] [CommRing L₁]
    [Algebra (TateDisk K (r ^ m)) L₀] [Algebra (TateDisk K r) L₁]
    [IsLocalization.Away (coordinate (K := K) (r ^ m)) L₀]
    [IsLocalization.Away (coordinate (K := K) r) L₁]
    {H : Type u} {S : Type*} [CommRing S] [CommRing H] [Algebra K L₀[X]]
    [Algebra K S] [Algebra L₀[X] S] [IsScalarTower K L₀[X] S] [HopfAlgebra K H]
    [Module.Finite K H] (T : AffineHopfTorsor K L₀[X] S H)
    (hAbelian : ∀ a b : H →ₐ[K] K, hopfPointMul a b = hopfPointMul b a)
    (hm : 0 < m) (htame : ¬ p ∣ m) (hDegree : Module.finrank K H ∣ m) :
    ∃ s : S →+* L₁[X], s.comp (algebraMap L₀[X] S) =
      Polynomial.mapRingHom (laurentExpand (K := K) r m L₀ L₁ hm) := by
  obtain ⟨ι, _, n, _, hOrder, ⟨e⟩⟩ := exists_muProductCoordinateAlgebra_equiv_of_abelianPoints hAbelian
  have hD (i : ι) : n i ∣ Module.finrank K H :=
    hOrder ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  exact exists_section_under_powerCover_of_product_mu L₀ L₁ T n e hm htame
    (fun i => (hD i).trans hDegree)

end TateDisk

end EValuesFactorization
