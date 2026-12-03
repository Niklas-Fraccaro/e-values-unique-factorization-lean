import EValuesFactorization.CoverGroupInclusionSquare
import EValuesFactorization.PVTransition

/-! Compare a realized cover and the old transition on their proper common quotient. -/

open scoped TensorProduct

namespace EValuesFactorization

open StrictEUnit WideE

/-- The ground action obtained from the left tensor factor is compatible
with extension of scalars along that factor. -/
theorem coverLeftTensorGroundTower
    (k B Q S : Type*) [CommRing k] [CommRing B] [CommRing Q] [CommRing S]
    [Algebra k Q] [Algebra B Q] [Algebra B S] [SMulCommClass B k Q] :
    letI : Algebra k (Q ⊗[B] S) := Algebra.TensorProduct.leftAlgebra (R := B) (S := k) (A := Q) (B := S)
    IsScalarTower k Q (Q ⊗[B] S) := by
  letI : Algebra k (Q ⊗[B] S) := Algebra.TensorProduct.leftAlgebra (R := B) (S := k) (A := Q) (B := S)
  refine ⟨fun a b z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => simp only [smul_zero]
  | add z w hz hw => simp only [smul_add, hz, hw]
  | tmul q s => simp only [TensorProduct.smul_tmul', smul_assoc]

section BaseChange

variable {k Q A L P H J : Type*}
  [CommRing k] [CommRing Q] [CommRing A] [CommRing L] [CommRing P] [CommRing H] [CommRing J]
  [Algebra k Q] [Algebra k A] [Algebra k L] [Algebra k P] [Algebra k H] [Algebra k J]
  [Algebra Q A] [Algebra Q L] [Algebra Q P]
  [IsScalarTower k Q A] [IsScalarTower k Q L] [IsScalarTower k Q P]

/-- Pointwise equivariance over the ground field is retained after a
change of the scalar base. -/
theorem coverCoactionBaseChange_map
    (ρ : L →ₐ[Q] L ⊗[k] H) (σ : P →ₐ[Q] P ⊗[k] J)
    (f : L →ₐ[Q] P) (j : H →ₐ[k] J)
    (h : ∀ a, σ (f a) = Algebra.TensorProduct.map (f.restrictScalars k) j (ρ a))
    (z : A ⊗[Q] L) :
    let m := Algebra.TensorProduct.map (AlgHom.id A A) f
    coactionBaseChange (A := A) σ (m z) =
      Algebra.TensorProduct.map (m.restrictScalars k) j (coactionBaseChange (A := A) ρ z) := by
  intro m
  exact DFunLike.congr_fun (coactionBaseChange_natural (A := A) ρ σ f j (AlgHom.ext h)) z

variable {T K : Type*} [CommRing T] [CommRing K] [Algebra k T] [Algebra k K]
  [Algebra A T] [IsScalarTower k A T]

/-- Compose the base change of a marked equivariant map with a
transport of its target coaction, retaining both coordinate maps. -/
theorem coverCoactionBaseChange_comp_map
    (ρ : L →ₐ[Q] L ⊗[k] H) (σ : P →ₐ[Q] P ⊗[k] J) (τ : T →ₐ[A] T ⊗[k] K)
    (f : L →ₐ[Q] P) (e : A ⊗[Q] P →ₐ[A] T) (j : H →ₐ[k] J) (g : J →ₐ[k] K)
    (h : ∀ a, σ (f a) = Algebra.TensorProduct.map (f.restrictScalars k) j (ρ a))
    (he : ∀ z, τ (e z) = Algebra.TensorProduct.map (e.restrictScalars k) g
      (coactionBaseChange (A := A) σ z)) (z : A ⊗[Q] L) :
    let m := Algebra.TensorProduct.map (AlgHom.id A A) f
    let u := e.comp m
    τ (u z) = Algebra.TensorProduct.map (u.restrictScalars k) (g.comp j)
      (coactionBaseChange (A := A) ρ z) := by
  intro m u
  have hNat := coverCoactionBaseChange_map (A := A) ρ σ f j h z
  let t := Algebra.TensorProduct.map (e.restrictScalars k) g
  have hMap : t.comp (Algebra.TensorProduct.map (m.restrictScalars k) j) =
      Algebra.TensorProduct.map (u.restrictScalars k) (g.comp j) := by
    change (Algebra.TensorProduct.map (e.restrictScalars k) g).comp _ = _
    rw [← Algebra.TensorProduct.map_comp]
    rfl
  exact (he (m z)).trans ((congrArg t hNat).trans
    (DFunLike.congr_fun hMap (coactionBaseChange (A := A) ρ z)))

end BaseChange

set_option maxHeartbeats 850000 in
/-- Two equivariant maps from the proper lower torsor identify their group
coordinates inside a later stage when their total-space maps agree there. -/
theorem exists_coverHopfEmbedding_over_properQuotient
    {k B L P A T K G H J : Type} [Field k]
    [CommRing B] [CommRing L] [CommRing P] [CommRing A] [CommRing T] [Nontrivial A] [Nontrivial T]
    [CommRing K] [CommRing G] [CommRing H] [CommRing J]
    [Algebra k B] [Algebra k L] [Algebra k P] [Algebra k A] [Algebra k T]
    [Algebra B L] [Algebra B P] [Algebra B A] [Algebra B T]
    [IsScalarTower k B L] [IsScalarTower k B P] [IsScalarTower k B A] [IsScalarTower k B T]
    [HopfAlgebra k K] [HopfAlgebra k G] [HopfAlgebra k H] [HopfAlgebra k J]
    (X : AffineHopfTorsor k B L K) (Y₀ : AffineHopfTorsor k B P G)
    (Y₁ : AffineHopfTorsor k B A H) (Z : AffineHopfTorsor k B T J)
    (i₀ : L →ₐ[B] P) (i₁ : L →ₐ[B] A) (s : P →ₐ[B] T) (b : A →ₐ[B] T)
    (j₀ : K →ₐc[k] G) (j₁ : K →ₐc[k] H) (g : G →ₐc[k] J)
    (hSquare : b.comp i₁ = s.comp i₀)
    (h₀ : ∀ a, Y₀.coaction (i₀ a) =
      Algebra.TensorProduct.map (i₀.restrictScalars k) (j₀ : K →ₐ[k] G) (X.coaction a))
    (h₁ : ∀ a, Y₁.coaction (i₁ a) =
      Algebra.TensorProduct.map (i₁.restrictScalars k) (j₁ : K →ₐ[k] H) (X.coaction a))
    (hs : ∀ a, Z.coaction (s a) =
      Algebra.TensorProduct.map (s.restrictScalars k) (g : G →ₐ[k] J) (Y₀.coaction a))
    (dB : Derivation k B B) (dA : Derivation k A A) (dT : Derivation k T T)
    (hA : ∀ a, dA (algebraMap B A a) = algebraMap B A (dB a))
    (hT : ∀ a, dT (algebraMap B T a) = algebraMap B T (dB a))
    (hY : ∀ a, tensorDerivation dA (Y₁.coaction a) = Y₁.coaction (dA a))
    (hZ : ∀ a, tensorDerivation dT (Z.coaction a) = Z.coaction (dT a))
    (cT : ∀ a, dT a = 0 → ∃ c : k, algebraMap k T c = a)
    (hb : Function.Injective b) (hDiff : ∀ a, dT (b a) = b (dA a)) :
    ∃ v : H →ₐc[k] J, Function.Injective v ∧ v.comp j₁ = g.comp j₀ := by
  have hNat : ∀ a, Z.coaction ((s.comp i₀) a) =
      Algebra.TensorProduct.map ((s.comp i₀).restrictScalars k) (g.comp j₀ : K →ₐ[k] J)
        (X.coaction a) := by
    intro a
    change Z.coaction (s (i₀ a)) = _
    rw [hs, h₀ a]
    have hMap : (Algebra.TensorProduct.map (s.restrictScalars k) (g : G →ₐ[k] J)).comp
        (Algebra.TensorProduct.map (i₀.restrictScalars k) (j₀ : K →ₐ[k] G)) =
        Algebra.TensorProduct.map ((s.comp i₀).restrictScalars k) (g.comp j₀ : K →ₐ[k] J) := by
      rw [← Algebra.TensorProduct.map_comp]
      rfl
    exact DFunLike.congr_fun hMap (X.coaction a)
  exact exists_coverHopfEmbedding_over_inclusion X Y₁ Z b i₁ (s.comp i₀)
    j₁ (g.comp j₀) hSquare h₁ hNat dB dA dT hA hT hY hZ cT hb hDiff

end EValuesFactorization
