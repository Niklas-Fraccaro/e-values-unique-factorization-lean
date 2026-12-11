import EValuesFactorization.EtaleLaurentCoefficientStep
import EValuesFactorization.LaurentLatticeCoordinates
import EValuesFactorization.EtaleAffineSpace

/-! Iterating the Laurent power pullback over a finite exponent lattice. -/

namespace EValuesFactorization

noncomputable section

open WideE LaurentPolynomial
open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

/-- Apply a positive power in each coordinate of a finite Laurent lattice. -/
def laurentLatticePowerMap (k : Type) [CommRing k] :
    (n : ℕ) → (Fin n → ℕ) → LaurentLattice (Fin n) k →+* LaurentLattice (Fin n) k
  | 0, _ => RingHom.id _
  | n + 1, m =>
      let R := LaurentLattice (Fin n) k
      let e := laurentLatticeFinSuccEquiv k n
      e.symm.toRingEquiv.toRingHom.comp
        ((mapLaurentCoefficients (laurentLatticePowerMap k n fun i => m i.succ)).comp
          ((kummer R (m 0)).comp e.toRingEquiv.toRingHom))

/-- The coordinatewise multiplication of the Laurent exponents. -/
def scaleLaurentExponents {n : ℕ} (m : Fin n → ℕ) : (Fin n →₀ ℤ) →+ (Fin n →₀ ℤ) where
  toFun d := Finsupp.onFinset Finset.univ (fun i => (m i : ℤ) * d i) (fun _ _ => Finset.mem_univ _)
  map_zero' := by ext i; simp
  map_add' d e := by ext i; simp [mul_add]

@[simp] theorem scaleLaurentExponents_apply {n : ℕ} (m : Fin n → ℕ) (d : Fin n →₀ ℤ) (i : Fin n) :
    scaleLaurentExponents m d i = (m i : ℤ) * d i := rfl

/-- In the original lattice coordinates each monomial is sent to the monomial
with its coordinatewise scaled exponents. -/
theorem laurentLatticePowerMap_single (k : Type) [CommRing k] (n : ℕ) (m : Fin n → ℕ) (d : Fin n →₀ ℤ) :
    laurentLatticePowerMap k n m (AddMonoidAlgebra.single d 1) =
      AddMonoidAlgebra.single (scaleLaurentExponents m d) 1 := by
  induction n with
  | zero =>
      have h : scaleLaurentExponents m d = d := by ext i; exact Fin.elim0 i
      rw [h]
      rfl
  | succ n ih =>
      let e := laurentLatticeFinSuccEquiv k n
      have hTail : (finSuccLaurentExponents n (scaleLaurentExponents m d)).1 =
          scaleLaurentExponents (fun i => m i.succ) (finSuccLaurentExponents n d).1 := by
        ext i
        simp
      apply e.injective
      change e (e.symm (mapLaurentCoefficients (laurentLatticePowerMap k n fun i => m i.succ)
        (kummer _ (m 0) (e (AddMonoidAlgebra.single d 1))))) = _
      rw [e.apply_symm_apply]
      simp only [e, laurentLatticeFinSuccEquiv_single, map_mul, kummer_C, kummer_T,
        mapLaurentCoefficients_C, mapLaurentCoefficients_T, ih, hTail, scaleLaurentExponents_apply]

/-- The lattice power map fixes every scalar. -/
theorem laurentLatticePowerMap_algebraMap (k : Type) [CommRing k]
    (n : ℕ) (m : Fin n → ℕ) (a : k) :
    laurentLatticePowerMap k n m (algebraMap k (LaurentLattice (Fin n) k) a) =
      algebraMap k (LaurentLattice (Fin n) k) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let R := LaurentLattice (Fin n) k
      let e := laurentLatticeFinSuccEquiv k n
      apply e.injective
      change e (e.symm (mapLaurentCoefficients (laurentLatticePowerMap k n fun i => m i.succ)
        (kummer R (m 0) (e (algebraMap k _ a))))) = e (algebraMap k _ a)
      simp only [e.apply_symm_apply, e.commutes]
      change mapLaurentCoefficients (laurentLatticePowerMap k n fun i => m i.succ)
        (kummer R (m 0) (C (algebraMap k R a))) = C (algebraMap k R a)
      rw [kummer_C, mapLaurentCoefficients_C, ih]

/-- The coordinate power map is the group algebra map of the exponent scaling. -/
theorem laurentLatticePowerMap_eq_mapDomain (k : Type) [CommRing k] (n : ℕ) (m : Fin n → ℕ) :
    laurentLatticePowerMap k n m =
      (AddMonoidAlgebra.mapDomainAlgHom k k (scaleLaurentExponents m)).toRingHom := by
  let f : LaurentLattice (Fin n) k →ₐ[k] LaurentLattice (Fin n) k :=
    { laurentLatticePowerMap k n m with commutes' := laurentLatticePowerMap_algebraMap k n m }
  change f.toRingHom = _
  congr 1
  apply AddMonoidAlgebra.algHom_ext
  intro d
  change laurentLatticePowerMap k n m (AddMonoidAlgebra.single d 1) = _
  exact (laurentLatticePowerMap_single k n m d).trans Finsupp.mapDomain_single.symm

/-- Positive powers induce an injection of the original Laurent rings. -/
theorem laurentLatticePowerMap_injective (k : Type) [CommRing k]
    (n : ℕ) (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Function.Injective (laurentLatticePowerMap k n m) := by
  rw [laurentLatticePowerMap_eq_mapDomain]
  apply Finsupp.mapDomain_injective
  intro d e h
  ext i
  have hi : (m i : ℤ) * d i = (m i : ℤ) * e i := congrArg (fun x : Fin n →₀ ℤ => x i) h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (hm i).ne') hi

/-- The Laurent lattice with the algebra structure given by the coordinate powers. -/
def LaurentLatticePowerExtension (k : Type) [CommRing k] (n : ℕ) (_m : Fin n → ℕ) :=
  LaurentLattice (Fin n) k

instance {k : Type} [CommRing k] {n : ℕ} {m : Fin n → ℕ} :
    CommRing (LaurentLatticePowerExtension k n m) :=
  inferInstanceAs (CommRing (LaurentLattice (Fin n) k))

instance {k : Type} [CommRing k] [IsDomain k] {n : ℕ} {m : Fin n → ℕ} :
    IsDomain (LaurentLatticePowerExtension k n m) :=
  inferInstanceAs (IsDomain (LaurentLattice (Fin n) k))

instance {k : Type} [CommRing k] {n : ℕ} {m : Fin n → ℕ} :
    Algebra (LaurentLattice (Fin n) k) (LaurentLatticePowerExtension k n m) :=
  (laurentLatticePowerMap k n m : LaurentLattice (Fin n) k →+* LaurentLatticePowerExtension k n m).toAlgebra

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem split_of_conjugateBaseChange
    {A P T V D : Type} [CommRing A] [CommRing P] [CommRing T] [CommRing V] [CommRing D]
    [Algebra A D] [Algebra P V] [Algebra A T] (e : A ≃+* P) (v : T ≃+* V) (q : ℕ)
    (hv : ∀ a : A, v (algebraMap A T a) = algebraMap P V (e a)) :
    letI : Algebra A P := e.toRingHom.toAlgebra
    Nonempty (V ⊗[P] (P ⊗[A] D) ≃ₐ[V] (Fin q → V)) →
      Nonempty (T ⊗[A] D ≃ₐ[T] (Fin q → T)) := by
  letI : Algebra A P := e.toRingHom.toAlgebra
  let u := (algebraMap P V).comp e.toRingHom
  letI : Algebra A V := u.toAlgebra
  letI : Algebra T V := v.toRingHom.toAlgebra
  letI : IsScalarTower A P V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A T V := IsScalarTower.of_algebraMap_eq fun a => (hv a).symm
  let f : T ≃ₐ[A] V := AlgEquiv.ofRingEquiv (f := v) hv
  let g : V ≃ₐ[T] T := AlgEquiv.ofRingEquiv (f := v.symm) v.symm_apply_apply
  let i := Algebra.TensorProduct.congr f (AlgEquiv.refl : D ≃ₐ[A] D)
  let j : T ⊗[A] D ≃ₐ[T] V ⊗[A] D := AlgEquiv.ofRingEquiv (f := i.toRingEquiv) (by
    intro a
    change i (a ⊗ₜ[A] (1 : D)) = v a ⊗ₜ[A] 1
    rfl)
  let c := (Algebra.TensorProduct.cancelBaseChange A P V V D).symm
  change Nonempty (V ⊗[P] (P ⊗[A] D) ≃ₐ[V] (Fin q → V)) →
    Nonempty (T ⊗[A] D ≃ₐ[T] (Fin q → T))
  rintro ⟨h⟩
  exact ⟨j.trans ((c.trans h).restrictScalars T |>.trans (AlgEquiv.piCongrRight fun _ => g))⟩

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Every finite étale algebra over a finite Laurent lattice over a countable
algebraically closed field of characteristic zero splits after coordinate powers. -/
theorem finiteEtale_laurentLattice_split_by_powers
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k] (n : ℕ)
    (D : Type) [CommRing D] [Algebra (LaurentLattice (Fin n) k) D]
    [Module.Finite (LaurentLattice (Fin n) k) D] [Algebra.Etale (LaurentLattice (Fin n) k) D] :
    ∃ (m : Fin n → ℕ) (_ : ∀ i, 0 < m i) (q : ℕ),
      let T := LaurentLatticePowerExtension k n m
      Nonempty (T ⊗[LaurentLattice (Fin n) k] D ≃ₐ[T] (Fin q → T)) := by
  induction n generalizing D with
  | zero =>
      let A := LaurentLattice (Fin 0) k
      let m : Fin 0 → ℕ := fun i => Fin.elim0 i
      let T := LaurentLatticePowerExtension k 0 m
      let e : A ≃+* k := (laurentLatticeZeroEquiv k).toRingEquiv
      let v : T ≃+* k := e
      letI : Algebra A k := e.toRingHom.toAlgebra
      obtain ⟨q, ⟨h⟩⟩ := finiteEtale_split_of_isAlgClosed (k := k) (C := k ⊗[A] D)
      refine ⟨m, fun i => Fin.elim0 i, q, ?_⟩
      exact split_of_conjugateBaseChange e v q (fun _ => rfl)
        ⟨(Algebra.TensorProduct.lid k (k ⊗[A] D)).trans h⟩
  | succ n ih =>
      let R := LaurentLattice (Fin n) k
      let A := LaurentLattice (Fin (n + 1)) k
      let P := LaurentPolynomial R
      let e : A ≃+* P := (laurentLatticeFinSuccEquiv k n).toRingEquiv
      letI : Algebra A P := e.toRingHom.toAlgebra
      let D' := P ⊗[A] D
      letI : CommRing D' := Algebra.TensorProduct.instCommRing
      letI : Algebra P D' := Algebra.TensorProduct.leftAlgebra
      letI : Countable R := inferInstanceAs (Countable ((Fin n →₀ ℤ) →₀ k))
      letI : IsNoetherianRing R := IsLocalization.isNoetherianRing (S := R)
        (laurentMonomialDenominators (Fin n) k) inferInstance
      letI : IsIntegrallyClosed (MvPolynomial (Fin n) k) :=
        isIntegrallyClosed_mvPolynomial_of_infinite_field (k := k)
      letI : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R
        (laurentMonomialDenominators (Fin n) k) (laurentMonomialDenominators_le_nonZeroDivisors (Fin n) k)
      letI : IsIntegrallyClosed (Polynomial R) := isIntegrallyClosed_polynomial_of_infinite_field (k := k)
      letI : Countable (FractionRing R) := countable_fractionRing R
      letI : CharZero R := charZero_of_injective_algebraMap (Finsupp.single_injective (0 : Fin n →₀ ℤ))
      letI : CharZero (FractionRing R) := charZero_of_injective_algebraMap
        (IsFractionRing.injective R (FractionRing R))
      obtain ⟨a, ha, he⟩ := finiteEtale_laurentVariable_scalarModel (R := R) D'
      let U := KummerExtension R a
      letI : Algebra U R := (kummerAugmentation R a).toRingHom.toAlgebra
      let B := U ⊗[LaurentPolynomial R] D'
      letI : CommRing B := inferInstanceAs (CommRing (U ⊗[LaurentPolynomial R] D'))
      letI : Algebra U B := Algebra.TensorProduct.leftAlgebra
      let C := R ⊗[U] B
      letI : CommRing C := Algebra.TensorProduct.instCommRing
      letI : Algebra R C := Algebra.TensorProduct.leftAlgebra
      change Nonempty (U ⊗[R] C ≃ₐ[U] B) at he
      obtain ⟨u⟩ := he
      obtain ⟨m, hm, q, hh⟩ := ih C
      let S := LaurentLatticePowerExtension k n m
      let d : Fin (n + 1) → ℕ := Fin.cons (α := fun _ => ℕ) a m
      let T := LaurentLatticePowerExtension k (n + 1) d
      let V := KummerExtension S a
      letI : Algebra P (LaurentPolynomial S) := laurentCoefficientAlgebra R S
      letI : Algebra P V := ((algebraMap (LaurentPolynomial S) V).comp
        (algebraMap P (LaurentPolynomial S))).toAlgebra
      letI : Algebra U V := kummerScalarExtensionAlgebra a
      letI : IsScalarTower P U V := kummerScalarExtensionAlgebra_tower a
      let v : T ≃+* V := e
      change Nonempty (S ⊗[R] C ≃ₐ[S] (Fin q → S)) at hh
      obtain ⟨h⟩ := hh
      have hv (x : A) : v (algebraMap A T x) = algebraMap P V (e x) := by
        rw [IsScalarTower.algebraMap_apply P U V]
        apply e.symm.injective
        rw [show e.symm (v (algebraMap A T x)) = algebraMap A T x from e.symm_apply_apply _]
        rfl
      refine ⟨d, ?_, q, split_of_conjugateBaseChange e v q hv
        (splitLaurentPullback_of_splitEvaluation (S := S) a q u h)⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha
      · exact hm j

end

end EValuesFactorization
