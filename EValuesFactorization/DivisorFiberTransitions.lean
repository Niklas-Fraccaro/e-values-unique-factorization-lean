import EValuesFactorization.DivisorStageTransitions
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

/-! Divisor transition criteria for flat maps and reduced principal fibers. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

section PrimeFactors

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [UniqueFactorizationMonoid R] [UniqueFactorizationMonoid S] [Algebra R S]

private theorem prime_eq_span_irreducible_of_le {Q : Ideal S} (hQ : Q.IsPrime)
    (hnz : Q ≠ ⊥) {p : S} (hp : Irreducible p) (hle : Q ≤ Ideal.span ({p} : Set S)) :
    Q = Ideal.span ({p} : Set S) := by
  obtain ⟨r, hrQ, hr⟩ := hQ.exists_mem_prime_of_ne_bot hnz
  have hdiv : p ∣ r := Ideal.mem_span_singleton.mp (hle hrQ)
  have hdiv' : r ∣ p := Irreducible.dvd_symm hp hr.irreducible hdiv
  refine le_antisymm hle ((Ideal.span_singleton_le_iff_mem Q).mpr ?_)
  obtain ⟨t, rfl⟩ := hdiv'
  exact Q.mul_mem_right t hrQ

/-- An irreducible factor of the image of an irreducible lies exactly over
the original principal prime under an injective going-down map. -/
theorem comap_span_irreducible_of_dvd [Algebra.HasGoingDown R S]
    (hinj : Function.Injective (algebraMap R S)) {a : R} {p : S}
    (ha : Irreducible a) (hp : Irreducible p) (hd : p ∣ algebraMap R S a) :
    (Ideal.span ({p} : Set S)).comap (algebraMap R S) = Ideal.span ({a} : Set R) := by
  let P := Ideal.span ({a} : Set R)
  let Q := Ideal.span ({p} : Set S)
  letI : P.IsPrime := (Ideal.span_singleton_prime ha.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp ha)
  letI : Q.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp)
  letI : (Q.under R).IsPrime := Ideal.IsPrime.comap (algebraMap R S)
  letI : Q.LiesOver (Q.under R) := ⟨rfl⟩
  have hPQ : P ≤ Q.under R :=
    (Ideal.span_singleton_le_iff_mem (Q.under R)).mpr (Ideal.mem_span_singleton.mpr hd)
  obtain ⟨D, hDQ, hD, hDP⟩ := Ideal.exists_ideal_le_liesOver_of_le Q hPQ
  letI : D.LiesOver P := hDP
  have hmem : algebraMap R S a ∈ D := by
    change a ∈ D.under R
    rw [← D.over_def P]
    exact Ideal.subset_span (Set.mem_singleton a)
  have hDne : D ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hmem
    exact ha.ne_zero (hinj (hmem.trans (map_zero _).symm))
  have he := prime_eq_span_irreducible_of_le hD hDne hp hDQ
  change Q.under R = P
  rw [← show D = Q from he, ← D.over_def P]

/-- Images of two nonassociated lower irreducibles have disjoint prime supports. -/
theorem associated_of_common_irreducible_factor_map [Algebra.HasGoingDown R S]
    (hinj : Function.Injective (algebraMap R S)) {a b : R} {p : S}
    (ha : Irreducible a) (hb : Irreducible b) (hp : Irreducible p)
    (hpa : p ∣ algebraMap R S a) (hpb : p ∣ algebraMap R S b) :
    Associated a b := by
  have he := (comap_span_irreducible_of_dvd hinj ha hp hpa).symm.trans
    (comap_span_irreducible_of_dvd hinj hb hp hpb)
  exact associated_of_dvd_dvd
    (Ideal.mem_span_singleton.mp (he.symm ▸ Ideal.subset_span (Set.mem_singleton b)))
    (Ideal.mem_span_singleton.mp (he ▸ Ideal.subset_span (Set.mem_singleton a)))

omit [IsDomain R] [IsDomain S] [UniqueFactorizationMonoid R] [UniqueFactorizationMonoid S] in
/-- Faithful flatness prevents an irreducible from becoming a unit. -/
theorem irreducible_map_not_isUnit_of_faithfullyFlat [Module.FaithfullyFlat R S]
    {a : R} (ha : Irreducible a) : ¬ IsUnit (algebraMap R S a) := by
  intro hu
  let P := Ideal.span ({a} : Set R)
  have ht : P.map (algebraMap R S) = ⊤ := by
    rw [show P = Ideal.span ({a} : Set R) from rfl, Ideal.map_span, Set.image_singleton]
    exact Ideal.span_singleton_eq_top.mpr hu
  have he := P.comap_map_eq_self_of_faithfullyFlat (B := S)
  rw [ht, Ideal.comap_top] at he
  exact ha.not_isUnit (Ideal.span_singleton_eq_top.mp he.symm)

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- Reducedness of the principal fiber is exactly the squarefreeness input
once the image element is nonzero. -/
theorem squarefree_map_of_reduced_principalFiber
    (hinj : Function.Injective (algebraMap R S)) {a : R} (ha : a ≠ 0)
    (hred : IsReduced (S ⧸ Ideal.span ({algebraMap R S a} : Set S))) :
    Squarefree (algebraMap R S a) := by
  apply (isRadical_iff_squarefree_of_ne_zero ((map_ne_zero_iff _ hinj).mpr ha)).mp
  apply isRadical_iff_span_singleton.mpr
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr hred

end PrimeFactors

section UnramifiedFibers

variable {R B S : Type*} [CommRing R] [CommRing B] [CommRing S]
  [IsDomain B] [Algebra R B] [Algebra R S] [Module.Flat R S]
  [Algebra.FormallyUnramified R S] [Algebra.FiniteType R S]

omit [IsDomain B] in
private theorem isReduced_tensor_of_flat_formallyUnramified_of_embedding
    (F : Type*) [Field F] [Algebra R F] (f : B →ₐ[R] F) (hf : Function.Injective f) :
    IsReduced (B ⊗[R] S) := by
  let j : B ⊗[R] S →ₐ[R] F ⊗[R] S := Algebra.TensorProduct.map f (AlgHom.id R S)
  have hlin : j.toLinearMap = f.toLinearMap.rTensor S := by
    apply TensorProduct.ext'
    intro x y
    rfl
  have hj : Function.Injective j := by
    change Function.Injective j.toLinearMap
    rw [hlin]
    exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf
  letI : IsReduced (F ⊗[R] S) :=
    Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[R] S)
  exact isReduced_of_injective j hj

/-- Flatness embeds a domain-valued base change into its generic fiber.
A finite-type formally unramified generic fiber over a field is reduced. -/
theorem isReduced_tensor_of_flat_formallyUnramified : IsReduced (B ⊗[R] S) := by
  let F := FractionRing B
  letI : Algebra R F := Algebra.compHom F (algebraMap R B)
  let f : B →ₐ[R] F := { (algebraMap B F) with commutes' := fun _ => rfl }
  exact isReduced_tensor_of_flat_formallyUnramified_of_embedding F f (IsFractionRing.injective B F)



/-- Finite-type flat unramified maps have reduced fibers over prime quotients. -/
theorem isReduced_quotient_map_prime_of_flat_formallyUnramified
    (I : Ideal R) [I.IsPrime] : IsReduced (S ⧸ I.map (algebraMap R S)) := by
  letI : IsDomain (R ⧸ I) := Ideal.Quotient.isDomain I
  letI : IsReduced ((R ⧸ I) ⊗[R] S) :=
    isReduced_tensor_of_flat_formallyUnramified (R := R)
  let f := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).restrictScalars R
  let e := f.trans (Algebra.TensorProduct.comm R S (R ⧸ I))
  exact isReduced_of_injective e e.injective

end UnramifiedFibers
end EValuesFactorization
