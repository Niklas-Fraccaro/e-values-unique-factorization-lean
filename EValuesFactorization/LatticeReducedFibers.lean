import EValuesFactorization.DivisorFiberTransitions
import EValuesFactorization.LatticeSmooth

/-! Reduced fibers for the finite-index part of a Laurent lattice transition. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

section UnramifiedMonomials

private theorem add_pow_squareZero_for_unramified {B : Type*} [CommRing B]
    (x d : B) (hd : d ^ 2 = 0) (n : ℕ) :
    (x + d) ^ n = x ^ n + (n : B) * x ^ (n - 1) * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ (x + d), ih]
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      linear_combination ((n : B) + 1) * x ^ n * hd

private theorem eq_of_pow_eq_of_squareZero {B : Type*} [CommRing B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) {n : ℕ} (hn : IsUnit (n : B))
    {x y : B} (hy : IsUnit y)
    (hq : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) (hp : x ^ n = y ^ n) : x = y := by
  have hd : x - y ∈ I := (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mp hq
  have hd2 : (x - y) ^ 2 = 0 := by
    have h := Ideal.pow_mem_pow hd 2
    rwa [hI, Ideal.mem_bot] at h
  have hxy : y + (x - y) = x := by abel
  have hz := add_pow_squareZero_for_unramified y (x - y) hd2 n
  rw [hxy, hp] at hz
  have hz' : (n : B) * y ^ (n - 1) * (x - y) = 0 :=
    add_left_cancel (hz.symm.trans (add_zero _).symm)
  exact sub_eq_zero.mp ((hn.mul (hy.pow (n - 1))).mul_right_eq_zero.mp hz')

universe u

variable {k R S : Type u} [Field k] [CharZero k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  {G : Type*} [AddCommGroup G]

/-- A Laurent map is formally unramified if each target monomial has a positive
power from the source. -/
theorem formallyUnramified_of_monomial_powers
    (e : AddMonoidAlgebra k G ≃ₐ[k] S)
    (hpowers : ∀ g : G, ∃ n : ℕ, 0 < n ∧ ∃ a : R,
      e (AddMonoidAlgebra.single g 1) ^ n = algebraMap R S a) :
    Algebra.FormallyUnramified R S := by
  apply Algebra.FormallyUnramified.iff_comp_injective.mpr
  intro B _ _ I hI f g hq
  letI : Algebra k B := Algebra.compHom B (algebraMap k R)
  letI : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have he : (f.restrictScalars k).comp e.toAlgHom = (g.restrictScalars k).comp e.toAlgHom := by
    apply AddMonoidAlgebra.algHom_ext
    intro b
    let x := e (AddMonoidAlgebra.single b 1)
    change f x = g x
    obtain ⟨n, hn, a, ha⟩ := hpowers b
    have hn' : IsUnit (n : B) := by
      rw [← map_natCast (algebraMap k B) n]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')).map (algebraMap k B)
    have hx : IsUnit x := by
      have hu := ((AddMonoidAlgebra.of k G).toHomUnits (Multiplicative.ofAdd b)).isUnit
      exact hu.map e.toAlgHom.toRingHom
    apply eq_of_pow_eq_of_squareZero I hI hn' (hx.map g.toRingHom)
    · exact DFunLike.congr_fun hq x
    · change x ^ n = algebraMap R S a at ha
      calc
        (f x) ^ n = f (x ^ n) := (map_pow f x n).symm
        _ = algebraMap R B a := (congrArg f ha).trans (f.commutes a)
        _ = g (x ^ n) := ((congrArg g ha).trans (g.commutes a)).symm
        _ = (g x) ^ n := map_pow g x n
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun he y

end UnramifiedMonomials

section ActualLattice

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

local notation "k" => WideE.AlgebraicComplex

local instance latticeStageAlgebra (H : AddSubgroup k) :
    Algebra k (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra

/-- An inclusion with torsion exponent quotient is unramified in characteristic zero. -/
theorem exponentialSubgroupExtension_formallyUnramified_of_torsion
    {H J : AddSubgroup k} (h : H ≤ J)
    (htorsion : ∀ j : J, ∃ n : ℕ, 0 < n ∧ n • (j : k) ∈ H) :
    letI : Algebra (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
      exponentialSubgroupExtension h
    Algebra.FormallyUnramified (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) := by
  let R := exponentialSubgroupAlgebra H
  let S := exponentialSubgroupAlgebra J
  letI : Algebra k R := (exponentialSubgroupAlgebra H).algebra
  letI : Algebra k S := (exponentialSubgroupAlgebra J).algebra
  letI : Algebra R S := exponentialSubgroupExtension h
  letI : IsScalarTower k R S := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    exact Subtype.ext rfl
  let eH := exponentialSubgroupEquiv H exponentialIndependence
  let eJ := exponentialSubgroupEquiv J exponentialIndependence
  apply formallyUnramified_of_monomial_powers eJ
  intro j
  obtain ⟨n, hn, hj⟩ := htorsion j
  let a : H := ⟨n • (j : k), hj⟩
  refine ⟨n, hn, eH (AddMonoidAlgebra.single a 1), ?_⟩
  rw [← map_pow]
  have he : (AddMonoidAlgebra.single j (1 : k)) ^ n = AddMonoidAlgebra.single (n • j) 1 :=
    ((AddMonoidAlgebra.of k J).map_pow (Multiplicative.ofAdd j) n).symm
  rw [he]
  apply Subtype.ext
  change exponentialEval (Finsupp.mapDomain J.subtype (Finsupp.single (n • j) (1 : k))) =
    exponentialEval (Finsupp.mapDomain H.subtype (Finsupp.single a (1 : k)))
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

/-- Domain-valued base changes of finite-index exponential lattice maps are reduced. -/
theorem isReduced_exponentialLatticeTensor_of_torsion
    {H J : AddSubgroup k} (h : H ≤ J) (hJ : J.FG)
    (htorsion : ∀ j : J, ∃ n : ℕ, 0 < n ∧ n • (j : k) ∈ H)
    (B : Type*) [CommRing B] [IsDomain B] [Algebra (exponentialSubgroupAlgebra H) B] :
    letI : Algebra (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
      exponentialSubgroupExtension h
    IsReduced (B ⊗[exponentialSubgroupAlgebra H] exponentialSubgroupAlgebra J) := by
  let R := exponentialSubgroupAlgebra H
  let S := exponentialSubgroupAlgebra J
  letI : Algebra k R := (exponentialSubgroupAlgebra H).algebra
  letI : Algebra k S := (exponentialSubgroupAlgebra J).algebra
  letI : Algebra R S := exponentialSubgroupExtension h
  letI : IsScalarTower k R S := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    exact Subtype.ext rfl
  letI : Module.FaithfullyFlat R S := exponentialSubgroupExtension_faithfullyFlat h
  letI : Algebra.FiniteType k S := exponentialSubgroup_finiteType hJ
  letI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType k R S
  letI : Algebra.FormallyUnramified R S :=
    exponentialSubgroupExtension_formallyUnramified_of_torsion h htorsion
  exact isReduced_tensor_of_flat_formallyUnramified

/-- Principal prime fibers are reduced for a finite exponential lattice enlargement
within the rational span of the lower lattice. -/
theorem isReduced_exponentialPrincipalFiber_of_span
    {H J : AddSubgroup k} (h : H ≤ J) (hJ : J.FG)
    (hspan : ∀ j : J, (j : k) ∈ Submodule.span ℚ (H : Set k))
    {p : exponentialSubgroupAlgebra H} (hp : Prime p) :
    letI : Algebra (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
      exponentialSubgroupExtension h
    IsReduced (exponentialSubgroupAlgebra J ⧸
      Ideal.span ({algebraMap (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) p} :
        Set (exponentialSubgroupAlgebra J))) := by
  let R := exponentialSubgroupAlgebra H
  let S := exponentialSubgroupAlgebra J
  letI : Algebra k R := (exponentialSubgroupAlgebra H).algebra
  letI : Algebra k S := (exponentialSubgroupAlgebra J).algebra
  letI : Algebra R S := exponentialSubgroupExtension h
  letI : IsScalarTower k R S := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    exact Subtype.ext rfl
  letI : Module.FaithfullyFlat R S := exponentialSubgroupExtension_faithfullyFlat h
  letI : Algebra.FiniteType k S := exponentialSubgroup_finiteType hJ
  letI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType k R S
  letI : Algebra.FormallyUnramified R S :=
    exponentialSubgroupExtension_formallyUnramified_of_torsion h
      (fun j => exists_pos_nsmul_mem_of_mem_span H (hspan j))
  let I := Ideal.span ({p} : Set R)
  letI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hred := isReduced_quotient_map_prime_of_flat_formallyUnramified (S := S) I
  change IsReduced (S ⧸ (Ideal.span ({p} : Set R)).map (algebraMap R S)) at hred
  have he : (Ideal.span ({p} : Set R)).map (algebraMap R S) =
      Ideal.span ({algebraMap R S p} : Set S) := by
    calc
      _ = Ideal.span ((algebraMap R S) '' ({p} : Set R)) :=
        Ideal.map_span (algebraMap R S) ({p} : Set R)
      _ = _ := congrArg Ideal.span (Set.image_singleton)
  rw [he] at hred
  exact hred



end ActualLattice
end EValuesFactorization
