import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! Scalar extension and decompositions of Laurent group algebras. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

/-- Extending scalars in a group algebra changes its coefficient ring. -/
def addMonoidAlgebraBaseChangeEquiv (R B G : Type*) [CommRing R] [CommRing B]
    [Algebra R B] [AddCommGroup G] :
    B ⊗[R] AddMonoidAlgebra R G ≃ₐ[B] AddMonoidAlgebra B G := by
  let A := AddMonoidAlgebra R G
  let D := AddMonoidAlgebra B G
  let C := B ⊗[R] A
  let ψ : A →ₐ[R] D := AddMonoidAlgebra.lift R G D (AddMonoidAlgebra.of B G)
  let f : C →ₐ[B] D := Algebra.TensorProduct.lift (Algebra.ofId B D) ψ fun _ _ => Commute.all _ _
  let incl : A →ₐ[R] C := Algebra.TensorProduct.includeRight
  let g : D →ₐ[B] C := AddMonoidAlgebra.lift B G C
    (incl.toMonoidHom.comp (AddMonoidAlgebra.of R G))
  have hψ (x : G) : ψ (AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single x 1 :=
    AddMonoidAlgebra.lift_of (k := R) (AddMonoidAlgebra.of B G) (Multiplicative.ofAdd x)
  have hg (x : G) : g (AddMonoidAlgebra.single x 1) = 1 ⊗ₜ[R] AddMonoidAlgebra.single x 1 :=
    AddMonoidAlgebra.lift_of (k := B)
      (incl.toMonoidHom.comp (AddMonoidAlgebra.of R G)) (Multiplicative.ofAdd x)
  have hf (x : G) : f (1 ⊗ₜ[R] AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single x 1 := by
    unfold f
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, hψ]
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AddMonoidAlgebra.algHom_ext
    intro x
    change f (g (AddMonoidAlgebra.single x 1)) = AddMonoidAlgebra.single x 1
    rw [hg, hf]
  · apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro b
      exact (g.comp f).commutes b
    · apply AddMonoidAlgebra.algHom_ext
      intro x
      change g (f (1 ⊗ₜ[R] AddMonoidAlgebra.single x 1)) = 1 ⊗ₜ[R] AddMonoidAlgebra.single x 1
      rw [hf, hg]



section Product

variable (k H J : Type*) [CommRing k] [AddCommGroup H] [AddCommGroup J]

/-- Inclusion of the first factor of an exponent product. -/
def addMonoidAlgebraProdIncl :
    AddMonoidAlgebra k H →ₐ[k] AddMonoidAlgebra k (H × J) :=
  AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl H J)

/-- A split exponent enlargement is a group algebra over the lower ring. -/
def addMonoidAlgebraProdEquiv :
    letI : Algebra (AddMonoidAlgebra k H) (AddMonoidAlgebra k (H × J)) :=
      (addMonoidAlgebraProdIncl k H J).toRingHom.toAlgebra
    AddMonoidAlgebra k (H × J) ≃ₐ[AddMonoidAlgebra k H]
      AddMonoidAlgebra (AddMonoidAlgebra k H) J := by
  let A := AddMonoidAlgebra k (H × J)
  let R := AddMonoidAlgebra k H
  let D := AddMonoidAlgebra R J
  let i := addMonoidAlgebraProdIncl k H J
  letI : Algebra R A := i.toRingHom.toAlgebra
  letI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)
  let φ₁ : Multiplicative (H × J) →* D :=
    (algebraMap R D).toMonoidHom.comp
      ((AddMonoidAlgebra.of k H).comp (AddMonoidHom.fst H J).toMultiplicative'')
  let φ₂ : Multiplicative (H × J) →* D :=
    (AddMonoidAlgebra.of R J).comp (AddMonoidHom.snd H J).toMultiplicative''
  let f₀ : A →ₐ[k] D := AddMonoidAlgebra.lift k (H × J) D (φ₁ * φ₂)
  have hi (h : H) : i (AddMonoidAlgebra.single h 1) = AddMonoidAlgebra.single (h, 0) 1 :=
    Finsupp.mapDomain_single
  have hf (h : H) (j : J) : f₀ (AddMonoidAlgebra.single (h, j) 1) =
      algebraMap R D (AddMonoidAlgebra.single h 1) * AddMonoidAlgebra.single j 1 :=
    AddMonoidAlgebra.lift_of (k := k) (φ₁ * φ₂) (Multiplicative.ofAdd (h, j))
  have he : f₀.comp i = IsScalarTower.toAlgHom k R D := by
    apply AddMonoidAlgebra.algHom_ext
    intro h
    change f₀ (i (AddMonoidAlgebra.single h 1)) = algebraMap R D (AddMonoidAlgebra.single h 1)
    rw [hi, hf, ← AddMonoidAlgebra.one_def, mul_one]
  let f : A →ₐ[R] D :=
    { f₀.toRingHom with commutes' := fun x => DFunLike.congr_fun he x }
  let g : D →ₐ[R] A := AddMonoidAlgebra.lift R J A
    ((AddMonoidAlgebra.of k (H × J)).comp (AddMonoidHom.inr H J).toMultiplicative'')
  have hg (j : J) : g (AddMonoidAlgebra.single j 1) = AddMonoidAlgebra.single (0, j) 1 :=
    AddMonoidAlgebra.lift_of (k := R)
      ((AddMonoidAlgebra.of k (H × J)).comp (AddMonoidHom.inr H J).toMultiplicative'')
      (Multiplicative.ofAdd j)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AddMonoidAlgebra.algHom_ext
    intro j
    change f₀ (g (AddMonoidAlgebra.single j 1)) = AddMonoidAlgebra.single j 1
    rw [hg, hf, ← AddMonoidAlgebra.one_def, map_one, one_mul]
  · apply AlgHom.restrictScalars_injective k
    apply AddMonoidAlgebra.algHom_ext
    rintro ⟨h, j⟩
    change g (f₀ (AddMonoidAlgebra.single (h, j) 1)) = AddMonoidAlgebra.single (h, j) 1
    rw [hf, map_mul, g.commutes, hg]
    change i (AddMonoidAlgebra.single h 1) * AddMonoidAlgebra.single (0, j) 1 =
      AddMonoidAlgebra.single (h, j) 1
    rw [hi, AddMonoidAlgebra.single_mul_single]
    simp

/-- The product-coordinate equivalence sends a monomial to the corresponding
monomial with its first coordinate in the coefficients. -/
theorem addMonoidAlgebraProdEquiv_single (h : H) (j : J) :
    letI : Algebra (AddMonoidAlgebra k H) (AddMonoidAlgebra k (H × J)) :=
      (addMonoidAlgebraProdIncl k H J).toRingHom.toAlgebra
    addMonoidAlgebraProdEquiv k H J (AddMonoidAlgebra.single (h, j) 1) =
      algebraMap (AddMonoidAlgebra k H) (AddMonoidAlgebra (AddMonoidAlgebra k H) J)
        (AddMonoidAlgebra.single h 1) * AddMonoidAlgebra.single j 1 := by
  let R := AddMonoidAlgebra k H
  let D := AddMonoidAlgebra R J
  let f₁ : Multiplicative (H × J) →* D :=
    (algebraMap R D).toMonoidHom.comp
      ((AddMonoidAlgebra.of k H).comp (AddMonoidHom.fst H J).toMultiplicative'')
  let f₂ : Multiplicative (H × J) →* D :=
    (AddMonoidAlgebra.of R J).comp (AddMonoidHom.snd H J).toMultiplicative''
  exact AddMonoidAlgebra.lift_of (k := k) (f₁ * f₂) (Multiplicative.ofAdd (h, j))



end Product

section Coefficients

variable {R S : Type*} [CommRing R] [CommRing S] (G : Type*) [AddCommGroup G]

/-- Apply a ring homomorphism to the coefficients of a group algebra. -/
def addMonoidAlgebraCoeffHom (f : R →+* S) :
    AddMonoidAlgebra R G →+* AddMonoidAlgebra S G :=
  letI : Algebra R S := f.toAlgebra
  (AddMonoidAlgebra.lift R G (AddMonoidAlgebra S G) (AddMonoidAlgebra.of S G)).toRingHom

private theorem addMonoidAlgebraCoeffHom_zero (f : R →+* S) (r : R) :
    addMonoidAlgebraCoeffHom G f (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 (f r) := by
  letI : Algebra R S := f.toAlgebra
  exact (AddMonoidAlgebra.lift R G (AddMonoidAlgebra S G) (AddMonoidAlgebra.of S G)).commutes r

private theorem addMonoidAlgebraCoeffHom_monomial (f : R →+* S) (g : G) :
    addMonoidAlgebraCoeffHom G f (AddMonoidAlgebra.single g 1) = AddMonoidAlgebra.single g 1 := by
  letI : Algebra R S := f.toAlgebra
  exact AddMonoidAlgebra.lift_of (k := R) (AddMonoidAlgebra.of S G) (Multiplicative.ofAdd g)

@[simp] theorem addMonoidAlgebraCoeffHom_single (f : R →+* S) (g : G) (r : R) :
    addMonoidAlgebraCoeffHom G f (AddMonoidAlgebra.single g r) =
      AddMonoidAlgebra.single g (f r) := by
  have hr : (AddMonoidAlgebra.single (0 : G) r) * AddMonoidAlgebra.single g 1 =
      AddMonoidAlgebra.single g r := by
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [← hr, map_mul, addMonoidAlgebraCoeffHom_zero, addMonoidAlgebraCoeffHom_monomial,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

/-- A coefficient-ring isomorphism induces a group-algebra isomorphism. -/
def addMonoidAlgebraCoeffEquiv (e : R ≃+* S) :
    AddMonoidAlgebra R G ≃+* AddMonoidAlgebra S G := by
  let f := addMonoidAlgebraCoeffHom G e.toRingHom
  let g := addMonoidAlgebraCoeffHom G e.symm.toRingHom
  have hf₀ (r : R) : f (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 (e r) :=
    addMonoidAlgebraCoeffHom_zero G e.toRingHom r
  have hg₀ (s : S) : g (AddMonoidAlgebra.single 0 s) = AddMonoidAlgebra.single 0 (e.symm s) :=
    addMonoidAlgebraCoeffHom_zero G e.symm.toRingHom s
  have hf₁ (x : G) : f (AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single x 1 :=
    addMonoidAlgebraCoeffHom_monomial G e.toRingHom x
  have hg₁ (x : G) : g (AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single x 1 :=
    addMonoidAlgebraCoeffHom_monomial G e.symm.toRingHom x
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply AddMonoidAlgebra.ringHom_ext
    · intro s
      change f (g (AddMonoidAlgebra.single 0 s)) = AddMonoidAlgebra.single 0 s
      exact (congrArg f (hg₀ s)).trans ((hf₀ _).trans
        (congrArg (AddMonoidAlgebra.single (0 : G)) (e.apply_symm_apply s)))
    · intro x
      exact (congrArg f (hg₁ x)).trans (hf₁ x)
  · apply AddMonoidAlgebra.ringHom_ext
    · intro r
      change g (f (AddMonoidAlgebra.single 0 r)) = AddMonoidAlgebra.single 0 r
      exact (congrArg g (hf₀ r)).trans ((hg₀ _).trans
        (congrArg (AddMonoidAlgebra.single (0 : G)) (e.symm_apply_apply r)))
    · intro x
      exact (congrArg g (hf₁ x)).trans (hg₁ x)

@[simp]
theorem addMonoidAlgebraCoeffEquiv_single_zero (e : R ≃+* S) (r : R) :
    addMonoidAlgebraCoeffEquiv G e (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 (e r) :=
  addMonoidAlgebraCoeffHom_zero G e.toRingHom r



end Coefficients


end EValuesFactorization
