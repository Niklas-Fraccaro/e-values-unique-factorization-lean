import EValuesFactorization.ExponentialIndependence
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Basic

/-! Character-group splitting and the corresponding coordinate algebra splitting
in Proposition 5. -/

namespace EValuesFactorization

open scoped TensorProduct

noncomputable section

section Retraction

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- An injective map out of a divisible character group admits a retraction. -/
theorem exists_characterRetraction [DivisibleBy G ℤ] (i : G →+ H)
    (hi : Function.Injective i) : ∃ r : H →+ G, r.comp i = AddMonoidHom.id G :=
  (Module.Baer.of_divisible G).extension_property_addMonoidHom i hi (AddMonoidHom.id G)

/-- A choice of retraction for an inclusion of divisible characters. -/
def characterRetraction [DivisibleBy G ℤ] (i : G →+ H) (hi : Function.Injective i) : H →+ G :=
  (exists_characterRetraction i hi).choose

@[simp]
theorem characterRetraction_apply_embedding [DivisibleBy G ℤ] (i : G →+ H)
    (hi : Function.Injective i) (x : G) : characterRetraction i hi (i x) = x :=
  DFunLike.congr_fun (exists_characterRetraction i hi).choose_spec x

/-- A retraction on characters splits the maps of points given by precomposition. -/
theorem characterPointSection_leftInverse {U : Type*} [Monoid U]
    (i : G →+ H) (r : H →+ G) (hr : Function.LeftInverse r i) :
    Function.LeftInverse (fun x : Multiplicative H →* U => x.comp i.toMultiplicative)
      (fun x : Multiplicative G →* U => x.comp r.toMultiplicative) := by
  intro x
  ext g
  exact congrArg (fun a : G => x (Multiplicative.ofAdd a)) (hr g.toAdd)

/-- A split inclusion identifies the larger character group with the source and the
kernel of the retraction. -/
def characterProductEquiv (i : G →+ H) (r : H →+ G) (hr : Function.LeftInverse r i) :
    H ≃+ G × r.ker where
  toFun x := (r x, ⟨x - i (r x), by
    change r (x - i (r x)) = 0
    rw [map_sub, hr, sub_self]⟩)
  invFun x := i x.1 + x.2
  left_inv x := by simp [add_comm, sub_add_cancel]
  right_inv := by
    rintro ⟨x, y⟩
    have hy : r y = 0 := y.property
    have h : r (i x + y) = x := by rw [map_add, hr, hy, add_zero]
    apply Prod.ext h
    apply Subtype.ext
    change i x + (y : H) - i (r (i x + y)) = (y : H)
    rw [h, add_sub_cancel_left]
  map_add' x y := by
    apply Prod.ext (map_add r x y)
    apply Subtype.ext
    change (x + y) - i (r (x + y)) = (x - i (r x)) + (y - i (r y))
    simp only [map_add, add_sub_add_comm]

@[simp]
theorem characterProductEquiv_apply_embedding (i : G →+ H) (r : H →+ G)
    (hr : Function.LeftInverse r i) (x : G) :
    characterProductEquiv i r hr (i x) = (x, 0) := by
  apply Prod.ext (hr x)
  apply Subtype.ext
  change i x - i (r (i x)) = 0
  rw [hr, sub_self]

/-- A retraction of characters induces a retraction preserving comultiplication and counit. -/
theorem characterGroupBialgebra_retraction (k : Type*) [CommSemiring k]
    (i : G →+ H) (r : H →+ G) (hr : Function.LeftInverse r i) :
    (AddMonoidAlgebra.mapDomainBialgHom k r).comp (AddMonoidAlgebra.mapDomainBialgHom k i) =
      BialgHom.id k (AddMonoidAlgebra k G) := by
  have h : r.comp i = AddMonoidHom.id G := AddMonoidHom.ext hr
  rw [← AddMonoidAlgebra.mapDomainBialgHom_comp, h, AddMonoidAlgebra.mapDomainBialgHom_id]

/-- A retraction of characters induces an algebra retraction on their group algebras. -/
theorem characterGroupAlgebra_retraction (k : Type*) [CommSemiring k]
    (i : G →+ H) (r : H →+ G) (hr : Function.LeftInverse r i) :
    (AddMonoidAlgebra.mapDomainAlgHom k k r).comp (AddMonoidAlgebra.mapDomainAlgHom k k i) =
      AlgHom.id k (AddMonoidAlgebra k G) := by
  simpa only [BialgHom.comp_toAlgHom, BialgHom.id_toAlgHom] using
    congrArg (fun f : AddMonoidAlgebra k G →ₐc[k] AddMonoidAlgebra k G =>
      (f : AddMonoidAlgebra k G →ₐ[k] AddMonoidAlgebra k G))
      (characterGroupBialgebra_retraction k i r hr)

end Retraction

section Tensor

variable (k : Type*) [CommSemiring k]
variable (G H : Type*) [AddCommMonoid G] [AddCommMonoid H]

private def groupAlgebraTensorMonomials :
    Multiplicative (G × H) →* (AddMonoidAlgebra k G ⊗[k] AddMonoidAlgebra k H) where
  toFun x := AddMonoidAlgebra.single x.toAdd.1 1 ⊗ₜ[k] AddMonoidAlgebra.single x.toAdd.2 1
  map_one' := rfl
  map_mul' x y := by
    change (AddMonoidAlgebra.single (x.toAdd.1 + y.toAdd.1) (1 : k) ⊗ₜ[k]
      AddMonoidAlgebra.single (x.toAdd.2 + y.toAdd.2) (1 : k)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, one_mul]

private def groupAlgebraProdToTensor :
    AddMonoidAlgebra k (G × H) →ₐ[k] AddMonoidAlgebra k G ⊗[k] AddMonoidAlgebra k H :=
  AddMonoidAlgebra.lift k (G × H) _ (groupAlgebraTensorMonomials k G H)

private def groupAlgebraTensorToProd :
    (AddMonoidAlgebra k G ⊗[k] AddMonoidAlgebra k H) →ₐ[k] AddMonoidAlgebra k (G × H) :=
  Algebra.TensorProduct.lift (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl G H))
    (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inr G H)) (fun _ _ => Commute.all _ _)

private theorem groupAlgebraProdToTensor_single (a : G) (b : H) :
    groupAlgebraProdToTensor k G H (AddMonoidAlgebra.single (a, b) 1) =
      AddMonoidAlgebra.single a 1 ⊗ₜ[k] AddMonoidAlgebra.single b 1 := by
  simp [groupAlgebraProdToTensor, groupAlgebraTensorMonomials]

private theorem groupAlgebraTensorToProd_monomials (a : G) (b : H) :
    groupAlgebraTensorToProd k G H
      (AddMonoidAlgebra.single a 1 ⊗ₜ[k] AddMonoidAlgebra.single b 1) =
      AddMonoidAlgebra.single (a, b) 1 := by
  simp [groupAlgebraTensorToProd, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.single_mul_single]

/-- The algebra of the product of two additive monoids is the tensor product of their algebras. -/
def groupAlgebraProdEquivTensor :
    AddMonoidAlgebra k (G × H) ≃ₐ[k] AddMonoidAlgebra k G ⊗[k] AddMonoidAlgebra k H :=
  AlgEquiv.ofAlgHom (groupAlgebraProdToTensor k G H) (groupAlgebraTensorToProd k G H)
    (by
      apply Algebra.TensorProduct.ext
      · apply AddMonoidAlgebra.algHom_ext
        intro x
        change groupAlgebraProdToTensor k G H
          (groupAlgebraTensorToProd k G H (AddMonoidAlgebra.single x 1 ⊗ₜ[k] 1)) = _
        rw [show (1 : AddMonoidAlgebra k H) = AddMonoidAlgebra.single 0 1 from rfl,
          groupAlgebraTensorToProd_monomials, groupAlgebraProdToTensor_single]
        rfl
      · apply AddMonoidAlgebra.algHom_ext
        intro y
        change groupAlgebraProdToTensor k G H
          (groupAlgebraTensorToProd k G H (1 ⊗ₜ[k] AddMonoidAlgebra.single y 1)) = _
        rw [show (1 : AddMonoidAlgebra k G) = AddMonoidAlgebra.single 0 1 from rfl,
          groupAlgebraTensorToProd_monomials, groupAlgebraProdToTensor_single]
        rfl)
    (by
      apply AddMonoidAlgebra.algHom_ext
      rintro ⟨a, b⟩
      change groupAlgebraTensorToProd k G H
        (groupAlgebraProdToTensor k G H (AddMonoidAlgebra.single (a, b) 1)) = _
      rw [groupAlgebraProdToTensor_single, groupAlgebraTensorToProd_monomials]
      rfl)

@[simp]
theorem groupAlgebraProdEquivTensor_single (a : G) (b : H) :
    groupAlgebraProdEquivTensor k G H (AddMonoidAlgebra.single (a, b) 1) =
      AddMonoidAlgebra.single a 1 ⊗ₜ[k] AddMonoidAlgebra.single b 1 :=
  groupAlgebraProdToTensor_single k G H a b

end Tensor

section SplitAlgebra

variable (k : Type*) [CommSemiring k]
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The coordinate algebra of a split character inclusion decomposes as a tensor product. -/
def characterGroupAlgebraSplit (i : G →+ H) (r : H →+ G) (hr : Function.LeftInverse r i) :
    AddMonoidAlgebra k H ≃ₐ[k] AddMonoidAlgebra k G ⊗[k] AddMonoidAlgebra k r.ker :=
  (AddMonoidAlgebra.domCongr k k (characterProductEquiv i r hr)).trans
    (groupAlgebraProdEquivTensor k G r.ker)

@[simp]
theorem characterGroupAlgebraSplit_apply_embedding (i : G →+ H) (r : H →+ G)
    (hr : Function.LeftInverse r i) (z : AddMonoidAlgebra k G) :
    characterGroupAlgebraSplit k i r hr (AddMonoidAlgebra.mapDomainAlgHom k k i z) =
      z ⊗ₜ[k] 1 := by
  let f := (characterGroupAlgebraSplit k i r hr).toAlgHom.comp
    (AddMonoidAlgebra.mapDomainAlgHom k k i)
  let j : AddMonoidAlgebra k G →ₐ[k] AddMonoidAlgebra k G ⊗[k] AddMonoidAlgebra k r.ker :=
    Algebra.TensorProduct.includeLeft
  have h : f = j := by
    apply AddMonoidAlgebra.algHom_ext
    intro x
    change groupAlgebraProdEquivTensor k G r.ker
      (AddMonoidAlgebra.domCongr k k (characterProductEquiv i r hr)
        (AddMonoidAlgebra.mapDomain i (AddMonoidAlgebra.single x 1))) = _
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.domCongr_single,
      characterProductEquiv_apply_embedding, groupAlgebraProdEquivTensor_single]
    rfl
  exact DFunLike.congr_fun h z

end SplitAlgebra

section ExponentialCharacters

local notation "kₐ" => WideE.AlgebraicComplex

local instance characterSplittingExponentialAlgebra : Algebra kₐ exponentialAlgebra :=
  exponentialAlgebra.algebra

local instance characterSplittingExponentialModule : Module kₐ exponentialAlgebra :=
  exponentialAlgebra.algebra.toModule

variable {H : Type*} [AddCommGroup H]

set_option synthInstance.maxHeartbeats 120000 in
/-- For the actual exponential coefficient algebra, an inclusion of its character group
exhibits it as the left tensor factor of the larger character algebra. -/
def exponentialCharacterGroupAlgebraSplit (i : kₐ →+ H) (hi : Function.Injective i) :
    AddMonoidAlgebra kₐ H ≃ₐ[kₐ]
      exponentialAlgebra ⊗[kₐ] AddMonoidAlgebra kₐ (characterRetraction i hi).ker :=
  (characterGroupAlgebraSplit kₐ i (characterRetraction i hi)
    (characterRetraction_apply_embedding i hi)).trans
      (Algebra.TensorProduct.congr algebraicExponentialGroupAlgebraEquiv (AlgEquiv.refl))

set_option synthInstance.maxHeartbeats 120000 in
@[simp]
theorem exponentialCharacterGroupAlgebraSplit_apply_embedding (i : kₐ →+ H)
    (hi : Function.Injective i) (z : exponentialAlgebra) :
    exponentialCharacterGroupAlgebraSplit i hi
      (AddMonoidAlgebra.mapDomainAlgHom kₐ kₐ i
        (algebraicExponentialGroupAlgebraEquiv.symm z)) = z ⊗ₜ[kₐ] 1 := by
  simp only [exponentialCharacterGroupAlgebraSplit, AlgEquiv.trans_apply,
    characterGroupAlgebraSplit_apply_embedding, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change algebraicExponentialGroupAlgebraEquiv (algebraicExponentialGroupAlgebraEquiv.symm z)
    ⊗ₜ[kₐ] (1 : AddMonoidAlgebra kₐ (characterRetraction i hi).ker) = _
  rw [AlgEquiv.apply_symm_apply]

/-- The exponential coefficient algebra acts on the larger character algebra through its
given character inclusion. -/
def exponentialCharacterAlgebra (i : kₐ →+ H) :
    Algebra exponentialAlgebra (AddMonoidAlgebra kₐ H) :=
  ((AddMonoidAlgebra.mapDomainAlgHom kₐ kₐ i).comp
    algebraicExponentialGroupAlgebraEquiv.symm.toAlgHom).toRingHom.toAlgebra

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
/-- The coordinate splitting is an isomorphism over the exponential coefficient algebra. -/
def exponentialCharacterTensorDecomposition (i : kₐ →+ H) (hi : Function.Injective i) :
    letI := exponentialCharacterAlgebra i
    (exponentialAlgebra ⊗[kₐ] AddMonoidAlgebra kₐ (characterRetraction i hi).ker)
      ≃ₐ[exponentialAlgebra] AddMonoidAlgebra kₐ H := by
  letI := exponentialCharacterAlgebra i
  refine (AlgEquiv.ofRingEquiv (R := exponentialAlgebra)
    (f := (exponentialCharacterGroupAlgebraSplit i hi).toRingEquiv) ?_).symm
  exact exponentialCharacterGroupAlgebraSplit_apply_embedding i hi

end ExponentialCharacters

end

end EValuesFactorization
