import EValuesFactorization.ConnectedProductTorsor

/-! Compare the two realizations on the connected proper quotient over
the common Laurent–logarithm base. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

variable {k Q A P₀ P₁ D H₀ H₁ V : Type*} [Field k]
  [CommRing Q] [CommRing A] [CommRing P₀] [CommRing P₁] [CommRing V]
  [Algebra k Q] [Algebra k A] [Algebra k P₀] [Algebra k P₁] [Algebra k V]
  [Algebra Q P₀] [Algebra Q P₁] [IsScalarTower k Q P₀] [IsScalarTower k Q P₁]
  [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D]
  [CommRing H₀] [Algebra k H₀] [CommRing H₁] [Algebra k H₁]

omit [Algebra.FiniteType k D] in
/-- The connected coordinates defined by the proper quotient's marked
product are equivariant for its original relative coaction. -/
theorem properQuotient_connectedCoordinates_coaction
    {B : Type*} [CommRing B] [Algebra k B]
    (p : A ≃ₐ[k] B ⊗[k] D) (ρ : A →ₐ[k] A ⊗[k] D)
    (hp : ∀ a, productConstantCoaction k B D (p a) =
      Algebra.TensorProduct.map p.toAlgHom (AlgHom.id k D) (ρ a)) :
    let e : D →ₐ[k] A := p.symm.toAlgHom.comp Algebra.TensorProduct.includeRight
    ∀ a, ρ (e a) = Algebra.TensorProduct.map e (AlgHom.id k D) (Bialgebra.comulAlgHom k D a) := by
  intro e a
  let F := Algebra.TensorProduct.map p.toAlgHom (AlgHom.id k D)
  have hF : Function.Injective F := TensorProduct.map_injective_of_flat_flat _ _ p.injective fun _ _ h => h
  apply hF
  change F (ρ (e a)) = (F.comp (Algebra.TensorProduct.map e (AlgHom.id k D))) (Bialgebra.comulAlgHom k D a)
  rw [← hp, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have h : p.toAlgHom.comp e = (Algebra.TensorProduct.includeRight : D →ₐ[k] B ⊗[k] D) :=
    AlgHom.ext fun x => p.apply_symm_apply ((1 : B) ⊗ₜ[k] x)
  change productConstantCoaction k B D (p (e a)) = _
  rw [show p (e a) = (1 : B) ⊗ₜ[k] a from AlgHom.congr_fun h a, h, productConstantCoaction_tmul]
  generalize Bialgebra.comulAlgHom k D a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
  | tmul b c => rw [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul]; rfl

private theorem commonBaseProduct_equivariant
    {P H : Type*} [CommRing P] [CommRing H] [Algebra k P] [Algebra k H]
    [Algebra Q P] [IsScalarTower k Q P]
    (ρ : P →ₐ[Q] P ⊗[k] H) (h : D →ₐ[k] P) (j : D →ₐ[k] H)
    (hρ : ∀ a, ρ (h a) = Algebra.TensorProduct.map h j (Bialgebra.comulAlgHom k D a)) :
    let i : Q ⊗[k] D →ₐ[Q] P := tensorPoint (Algebra.ofId Q P) h
    ∀ z, ρ (i z) = Algebra.TensorProduct.map (i.restrictScalars k) j
      (productConstantCoaction k Q D z) := by
  intro i z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul q a =>
    change ρ (algebraMap Q P q * h a) =
      Algebra.TensorProduct.map (i.restrictScalars k) j (productConstantCoaction k Q D (q ⊗ₜ[k] a))
    rw [map_mul, ρ.commutes, hρ, productConstantCoaction_tmul]
    generalize Bialgebra.comulAlgHom k D a = z
    induction z using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, mul_zero]
    | add z w hz hw =>
      simp only [TensorProduct.tmul_add, map_add, mul_add, hz, hw]
    | tmul b c =>
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.assoc_symm_tmul]
      change (algebraMap Q P q ⊗ₜ[k] (1 : H)) * (h b ⊗ₜ[k] j c) =
        (algebraMap Q P q * h b) ⊗ₜ[k] j c
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

set_option maxHeartbeats 1300000 in
/-- The connected factor of the marked lower quotient extends over the
common logarithmic base. Its two maps have equal selected evaluations. -/
theorem exists_properQuotient_commonBaseDiagram
    (e : D →ₐ[k] A) (a₀ : A →ₐ[k] P₀) (a₁ : A →ₐ[k] P₁)
    (ρ₀ : P₀ →ₐ[Q] P₀ ⊗[k] H₀) (ρ₁ : P₁ →ₐ[Q] P₁ ⊗[k] H₁)
    (j₀ : D →ₐ[k] H₀) (j₁ : D →ₐ[k] H₁)
    (h₀ : ∀ z, ρ₀ (a₀ (e z)) =
      Algebra.TensorProduct.map (a₀.comp e) j₀ (Bialgebra.comulAlgHom k D z))
    (h₁ : ∀ z, ρ₁ (a₁ (e z)) =
      Algebra.TensorProduct.map (a₁.comp e) j₁ (Bialgebra.comulAlgHom k D z))
    (p₀ : P₀ →ₐ[k] V) (p₁ : P₁ →ₐ[k] V)
    (hQ : ∀ q : Q, p₀ (algebraMap Q P₀ q) = p₁ (algebraMap Q P₁ q))
    (hA : ∀ a : A, p₀ (a₀ a) = p₁ (a₁ a)) :
    ∃ (Z : AffineHopfTorsor k Q (Q ⊗[k] D) D)
      (i₀ : Q ⊗[k] D →ₐ[Q] P₀) (i₁ : Q ⊗[k] D →ₐ[Q] P₁),
      (∀ z, ρ₀ (i₀ z) = Algebra.TensorProduct.map (i₀.restrictScalars k) j₀ (Z.coaction z)) ∧
      (∀ z, ρ₁ (i₁ z) = Algebra.TensorProduct.map (i₁.restrictScalars k) j₁ (Z.coaction z)) ∧
      ∀ z, p₀ (i₀ z) = p₁ (i₁ z) := by
  obtain ⟨Z, hZ⟩ := exists_connectedProductTorsor (k := k) (B := Q) (H := D)
  let i₀ : Q ⊗[k] D →ₐ[Q] P₀ := tensorPoint (Algebra.ofId Q P₀) (a₀.comp e)
  let i₁ : Q ⊗[k] D →ₐ[Q] P₁ := tensorPoint (Algebra.ofId Q P₁) (a₁.comp e)
  refine ⟨Z, i₀, i₁, ?_, ?_, ?_⟩
  · intro z
    change ρ₀ (i₀ z) = Algebra.TensorProduct.map (i₀.restrictScalars k) j₀
      ((Z.coaction.restrictScalars k) z)
    rw [hZ]
    exact commonBaseProduct_equivariant ρ₀ (a₀.comp e) j₀ h₀ z
  · intro z
    change ρ₁ (i₁ z) = Algebra.TensorProduct.map (i₁.restrictScalars k) j₁
      ((Z.coaction.restrictScalars k) z)
    rw [hZ]
    exact commonBaseProduct_equivariant ρ₁ (a₁.comp e) j₁ h₁ z
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul q a =>
      change p₀ (algebraMap Q P₀ q * a₀ (e a)) =
        p₁ (algebraMap Q P₁ q * a₁ (e a))
      rw [map_mul, map_mul, hQ, hA]

set_option maxHeartbeats 850000 in
/-- The two relative coaction squares on the original proper quotient
therefore give the common-base square on its connected group. -/
theorem exists_properQuotient_commonBaseDiagram_of_product
    {B : Type*} [CommRing B] [Algebra k B]
    (e : A ≃ₐ[k] B ⊗[k] D) (ρ : A →ₐ[k] A ⊗[k] D)
    (he : ∀ a, productConstantCoaction k B D (e a) =
      Algebra.TensorProduct.map e.toAlgHom (AlgHom.id k D) (ρ a))
    (a₀ : A →ₐ[k] P₀) (a₁ : A →ₐ[k] P₁)
    (ρ₀ : P₀ →ₐ[Q] P₀ ⊗[k] H₀) (ρ₁ : P₁ →ₐ[Q] P₁ ⊗[k] H₁)
    (j₀ : D →ₐ[k] H₀) (j₁ : D →ₐ[k] H₁)
    (h₀ : ∀ a, ρ₀ (a₀ a) = Algebra.TensorProduct.map a₀ j₀ (ρ a))
    (h₁ : ∀ a, ρ₁ (a₁ a) = Algebra.TensorProduct.map a₁ j₁ (ρ a))
    (p₀ : P₀ →ₐ[k] V) (p₁ : P₁ →ₐ[k] V)
    (hQ : ∀ q : Q, p₀ (algebraMap Q P₀ q) = p₁ (algebraMap Q P₁ q))
    (hA : ∀ a : A, p₀ (a₀ a) = p₁ (a₁ a)) :
    ∃ (Z : AffineHopfTorsor k Q (Q ⊗[k] D) D)
      (i₀ : Q ⊗[k] D →ₐ[Q] P₀) (i₁ : Q ⊗[k] D →ₐ[Q] P₁),
      (∀ z, ρ₀ (i₀ z) = Algebra.TensorProduct.map (i₀.restrictScalars k) j₀ (Z.coaction z)) ∧
      (∀ z, ρ₁ (i₁ z) = Algebra.TensorProduct.map (i₁.restrictScalars k) j₁ (Z.coaction z)) ∧
      ∀ z, p₀ (i₀ z) = p₁ (i₁ z) := by
  let g : D →ₐ[k] A := e.symm.toAlgHom.comp Algebra.TensorProduct.includeRight
  have hg (a : D) : ρ (g a) =
      Algebra.TensorProduct.map g (AlgHom.id k D) (Bialgebra.comulAlgHom k D a) :=
    properQuotient_connectedCoordinates_coaction e ρ he a
  refine exists_properQuotient_commonBaseDiagram g a₀ a₁ ρ₀ ρ₁ j₀ j₁ ?_ ?_ p₀ p₁ hQ hA
  · intro a
    rw [h₀, hg]
    change ((Algebra.TensorProduct.map a₀ j₀).comp (Algebra.TensorProduct.map g (AlgHom.id k D)))
      (Bialgebra.comulAlgHom k D a) = _
    rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  · intro a
    rw [h₁, hg]
    change ((Algebra.TensorProduct.map a₁ j₁).comp (Algebra.TensorProduct.map g (AlgHom.id k D)))
      (Bialgebra.comulAlgHom k D a) = _
    rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

end

end EValuesFactorization
