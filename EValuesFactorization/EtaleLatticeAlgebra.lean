import EValuesFactorization.FiniteLatticeAlgebraExtension
import EValuesFactorization.SquareZeroUnitRoots
import EValuesFactorization.UnramifiedLatticeAlgebra
import Mathlib.RingTheory.Etale.Basic

/-! A finite enlargement of a split character lattice is étale. -/

noncomputable section

namespace EValuesFactorization

universe u

variable {k G W : Type u} [Field k] [CharZero k] [AddCommGroup G] [AddCommGroup W]

private def characterUnits (k M : Type*) [CommRing k] [AddCommGroup M] :
    Multiplicative M →* (AddMonoidAlgebra k M)ˣ where
  toFun x :=
    ⟨AddMonoidAlgebra.single x.toAdd 1, AddMonoidAlgebra.single (-x.toAdd) 1,
      by simp [AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def],
      by simp [AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]⟩
  map_one' := Units.ext (by
    change AddMonoidAlgebra.single (0 : M) (1 : k) = 1
    exact AddMonoidAlgebra.one_def.symm)
  map_mul' x y := Units.ext (by
    change AddMonoidAlgebra.single (x.toAdd + y.toAdd) (1 : k) = _
    rw [Units.val_mul, AddMonoidAlgebra.single_mul_single, mul_one])

set_option maxHeartbeats 3300000 in
/-- The prescribed powers in the original torus determine unique lifts of all
the enlarged characters across square-zero quotients. -/
theorem formallySmooth_addMonoidAlgebra_of_finite_latticeQuotient
    (i : G →+ W) (hi : Function.Injective i) [Finite (W ⧸ i.range)] :
    letI : Algebra (AddMonoidAlgebra k G) (AddMonoidAlgebra k W) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k i).toRingHom.toAlgebra
    Algebra.FormallySmooth (AddMonoidAlgebra k G) (AddMonoidAlgebra k W) := by
  classical
  let R := AddMonoidAlgebra k G
  let T := AddMonoidAlgebra k W
  let j := AddMonoidAlgebra.mapDomainAlgHom k k i
  letI : Algebra R T := j.toRingHom.toAlgebra
  letI : IsScalarTower k R T := IsScalarTower.of_algHom j
  let n := i.range.index
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.card_pos (α := W ⧸ i.range))
  have hRange (w : W) : ∃ a : G, i a = n • w := i.range.nsmul_index_mem w
  choose pre hpre using hRange
  have hPreAdd (a b : W) : pre (a + b) = pre a + pre b := by
    apply hi
    rw [hpre, map_add, hpre, hpre, nsmul_add]
  have hPreZero : pre 0 = 0 := hi (by rw [hpre, nsmul_zero, map_zero])
  have hPreIncl (a : G) : pre (i a) = n • a := hi (by rw [hpre, map_nsmul])
  constructor
  intro B _ _ I hI f
  letI : Algebra k B := (algebraMap R B).comp (algebraMap k R) |>.toAlgebra
  letI : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let r := Ideal.Quotient.mk I
  let q := Units.map r.toMonoidHom
  let low := (Units.map ((algebraMap R B).toMonoidHom)).comp (characterUnits k G)
  let up := (Units.map f.toRingHom.toMonoidHom).comp (characterUnits k W)
  have hUnit : IsUnit (n : B) := by
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : k) ≠ 0)).map (algebraMap k B)
  have hIncl (a : G) : q (low (Multiplicative.ofAdd a)) = up (Multiplicative.ofAdd (i a)) := by
    apply Units.ext
    change (algebraMap R (B ⧸ I)) (AddMonoidAlgebra.single a 1) =
      f (AddMonoidAlgebra.single (i a) 1)
    rw [← f.commutes]
    change f (AddMonoidAlgebra.mapDomain i (AddMonoidAlgebra.single a 1)) = _
    rw [AddMonoidAlgebra.mapDomain_single]
  have hPow (w : W) :
      q (low (Multiplicative.ofAdd (pre w))) = up (Multiplicative.ofAdd w) ^ n := by
    rw [hIncl, hpre]
    change up (Multiplicative.ofAdd w ^ n) = _
    rw [map_pow]
  have hLift (w : W) :=
    existsUnique_unitRoot_lift_of_squareZero I hI n hUnit
      (up (Multiplicative.ofAdd w)) (low (Multiplicative.ofAdd (pre w))) (hPow w)
  choose χ hχ using hLift
  have hχOne : χ 0 = 1 := by
    symm
    apply (hχ 0).2
    constructor
    · change q 1 = up 1
      rw [map_one, map_one]
    · rw [hPreZero, one_pow, show Multiplicative.ofAdd (0 : G) = 1 from rfl, map_one]
  have hχAdd (a b : W) : χ (a + b) = χ a * χ b := by
    symm
    apply (hχ (a + b)).2
    constructor
    · rw [map_mul, (hχ a).1.1, (hχ b).1.1]
      exact (map_mul up _ _).symm
    · rw [mul_pow, (hχ a).1.2, (hχ b).1.2, hPreAdd]
      exact (map_mul low _ _).symm
  have hχIncl (a : G) : χ (i a) = low (Multiplicative.ofAdd a) := by
    symm
    apply (hχ (i a)).2
    refine ⟨hIncl a, ?_⟩
    rw [hPreIncl]
    exact (map_pow low _ _).symm
  let ψ : Multiplicative W →* Bˣ :=
    { toFun := fun w => χ w.toAdd
      map_one' := hχOne
      map_mul' := fun a b => hχAdd a.toAdd b.toAdd }
  let ψ₀ := (Units.coeHom B).comp ψ
  let L := AddMonoidAlgebra.lift k W B ψ₀
  let la : T →ₐ[k] B := L
  have hScalar : la.comp j = IsScalarTower.toAlgHom k R B := by
    apply AddMonoidAlgebra.algHom_ext
    intro a
    change la (AddMonoidAlgebra.mapDomain i (AddMonoidAlgebra.single a 1)) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    have h := AddMonoidAlgebra.lift_of (k := k) ψ₀ (Multiplicative.ofAdd (i a))
    exact h.trans (congrArg Units.val (hχIncl a))
  let l : T →ₐ[R] B := { la.toRingHom with commutes' := fun a => AlgHom.congr_fun hScalar a }
  refine ⟨l, ?_⟩
  apply AlgHom.coe_ringHom_injective
  suffices hh : ((Ideal.Quotient.mkₐ R I).comp l).restrictScalars k = f.restrictScalars k from
    congrArg AlgHom.toRingHom hh
  apply AddMonoidAlgebra.algHom_ext
  intro a
  change r (la (AddMonoidAlgebra.single a 1)) = f (AddMonoidAlgebra.single a 1)
  have h := AddMonoidAlgebra.lift_of (k := k) ψ₀ (Multiplicative.ofAdd a)
  rw [show la (AddMonoidAlgebra.single a 1) = ((χ a) : B) from h]
  exact congrArg Units.val (hχ a).1.1

/-- The finite lattice inclusion gives an étale map of coordinate rings. -/
theorem etale_addMonoidAlgebra_of_finite_latticeQuotient (i : G →+ W) (hi : Function.Injective i)
    [Finite (W ⧸ i.range)] [Algebra.FiniteType k (AddMonoidAlgebra k G)] :
    letI : Algebra (AddMonoidAlgebra k G) (AddMonoidAlgebra k W) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k i).toRingHom.toAlgebra
    Algebra.Etale (AddMonoidAlgebra k G) (AddMonoidAlgebra k W) := by
  let R := AddMonoidAlgebra k G
  let T := AddMonoidAlgebra k W
  letI : Algebra R T := (AddMonoidAlgebra.mapDomainAlgHom k k i).toRingHom.toAlgebra
  letI : Module.Finite R T := finite_addMonoidAlgebra_of_finite_latticeQuotient i hi
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  letI : Algebra.FinitePresentation R T := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : Algebra.FormallyUnramified R T := formallyUnramified_addMonoidAlgebra_of_finite_latticeQuotient i
  letI : Algebra.FormallySmooth R T := formallySmooth_addMonoidAlgebra_of_finite_latticeQuotient i hi
  letI : Algebra.FormallyEtale R T := Algebra.FormallyEtale.iff_unramified_and_smooth.mpr
    ⟨inferInstance, inferInstance⟩
  exact ⟨inferInstance, inferInstance⟩

end EValuesFactorization
