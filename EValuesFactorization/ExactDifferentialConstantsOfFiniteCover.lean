import EValuesFactorization.DifferentialCover
import EValuesFactorization.FractionFieldDerivation

/-! A finite differential cover has exact constants before one selects a
point of the upper cover. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped Differential

universe u

attribute [local instance 4000] Algebra.toSMul
attribute [local instance 4000] Algebra.toModule

section FractionField

variable {k R F L : Type u} [CommRing k] [CommRing R] [Field F] [CommRing L]
  [Algebra k R] [Algebra R F] [IsFractionRing R F] [Algebra k F] [IsScalarTower k R F]
  [Algebra k L]

private def mappedDerivationGraph (p : F →+* L) (d : Derivation k F F) : F →+* TrivSqZeroExt L L where
  toFun x := (p x, p (d x))
  map_zero' := TrivSqZeroExt.ext (map_zero p) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one p) (by simp)
  map_add' x y := TrivSqZeroExt.ext (map_add p x y) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (map_mul p x y) (by
    change p (d (x * y)) = p x * p (d y) + p (d x) * p y
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, mul_comm (p y)])

private def derivationGraphOfComposition (p : F →+* L) (d : Derivation k L L) :
    F →+* TrivSqZeroExt L L where
  toFun x := (p x, d (p x))
  map_zero' := TrivSqZeroExt.ext (map_zero p) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one p) (by simp)
  map_add' x y := TrivSqZeroExt.ext (map_add p x y) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (map_mul p x y) (by
    change d (p (x * y)) = p x * d (p y) + d (p x) * p y
    rw [map_mul, d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (p y)])

/-- Commutation with the derivation on the original ring determines
commutation on its fraction field. -/
theorem derivationFractionField_commutes_of_base (p : F →+* L)
    (δ : Derivation k R R) (d : Derivation k L L)
    (h : ∀ a : R, d (p (algebraMap R F a)) = p (algebraMap R F (δ a))) (x : F) :
    d (p x) = p (derivationFractionField δ x) := by
  have hGraph : derivationGraphOfComposition p d =
      mappedDerivationGraph p (derivationFractionField δ) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    apply RingHom.ext
    intro a
    change (⟨p (algebraMap R F a), d (p (algebraMap R F a))⟩ : TrivSqZeroExt L L) =
      ⟨p (algebraMap R F a), p (derivationFractionField δ (algebraMap R F a))⟩
    refine TrivSqZeroExt.ext rfl ?_
    change d (p (algebraMap R F a)) = p (derivationFractionField δ (algebraMap R F a))
    rw [derivationFractionField_algebraMap]
    exact h a
  exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun hGraph x)

end FractionField

private def differentialOfDerivation {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (d : Derivation k F F) : Differential F :=
  ⟨{ toFun := d
     map_add' := d.map_add
     map_smul' := fun n x => map_zsmul d n x
     map_one_eq_zero' := d.map_one_eq_zero
     leibniz' := d.leibniz }⟩

set_option maxHeartbeats 2000000 in
/-- The injective differential origin point of the lower quotient
determines the exact constants of every integral domain covering it. -/
theorem exactCoverConstants_of_integral_of_lowerPoint
    {k R S V : Type u} [Field k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [Algebra k R] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S] [Algebra.IsIntegral R S] [Field V] [Algebra k V]
    (hRS : Injective (algebraMap R S)) (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (p : R →ₐ[k] V) (hp : Injective p) (d : Derivation k V V)
    (hPoint : ∀ a, d (p a) = p (δ a)) (hV : ∀ x, d x = 0 → ∃ c : k, algebraMap k V c = x) :
    ∀ x, D x = 0 → ∃ c : k, algebraMap k S c = x := by
  let F := FractionRing R
  let L := FractionRing S
  letI : Algebra k F := ((algebraMap R F).comp (algebraMap k R)).toAlgebra
  letI : Algebra k L := ((algebraMap S L).comp (algebraMap k S)).toAlgebra
  letI : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : R →+* L := (algebraMap S L).comp (algebraMap R S)
  letI : Algebra R L := f.toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf : Injective f := (IsFractionRing.injective S L).comp hRS
  let g : F →+* L := IsFractionRing.lift (K := F) (g := f) hf
  letI : Algebra F L := g.toAlgebra
  have hg (a : R) : g (algebraMap R F a) = f a := IsFractionRing.lift_algebraMap hf a
  letI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun a => (hg a).symm
  letI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap S L (algebraMap k S a) = g (algebraMap R F (algebraMap k R a))
    rw [hg, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k R S]
  let δF : Derivation k F F := derivationFractionField (F := F) δ
  let DL : Derivation k L L := derivationFractionField (F := L) D
  let pF : F →+* V := IsFractionRing.lift (K := F) (g := p.toRingHom) hp
  have hpF (a : R) : pF (algebraMap R F a) = p a := IsFractionRing.lift_algebraMap hp a
  letI : Differential F := differentialOfDerivation δF
  letI : Differential L := differentialOfDerivation DL
  letI : DifferentialAlgebra F L := ⟨fun x => by
    change DL (g x) = g (δF x)
    apply derivationFractionField_commutes_of_base g δ DL _ x
    intro a
    rw [hg, hg]
    change derivationFractionField D (algebraMap S L (algebraMap R S a)) =
      algebraMap S L (algebraMap R S (δ a))
    rw [derivationFractionField_algebraMap, hD]⟩
  letI : Differential.ContainConstants k F := ⟨fun {x} hx => by
    change δF x = 0 at hx
    have h : d (pF x) = pF (δF x) := by
      apply derivationFractionField_commutes_of_base pF δ d _ x
      intro a
      rw [hpF, hpF, hPoint]
    obtain ⟨c, hc⟩ := hV (pF x) (h.trans (hx ▸ map_zero pF))
    refine ⟨c, pF.injective ?_⟩
    change pF (algebraMap R F (algebraMap k R c)) = pF x
    rw [hpF, p.commutes]
    exact hc⟩
  letI : Differential.ContainConstants k L :=
    containConstants_of_integral_fraction_extension (K := k) (R := R) (S := S) (F := F)
  intro x hx
  have hConst : (algebraMap S L x)′ = 0 := by
    change derivationFractionField D (algebraMap S L x) = 0
    rw [derivationFractionField_algebraMap, hx, map_zero]
  obtain ⟨c, hc⟩ := mem_range_of_deriv_eq_zero k hConst
  exact ⟨c, (IsFractionRing.injective S L) hc⟩

end

end EValuesFactorization
