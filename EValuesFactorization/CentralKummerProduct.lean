import EValuesFactorization.KummerCover

/-! The product morphism in the central Kummer cover is finite étale. -/

noncomputable section

namespace EValuesFactorization

open WideE
open scoped TensorProduct

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000

private theorem tensorRight_finiteEtale
    {K A B C : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra A B] [IsScalarTower K A B]
    [Module.Finite A B] [Algebra.Etale A B] :
    letI : Algebra (C ⊗[K] A) (C ⊗[K] B) :=
      (Algebra.TensorProduct.map (AlgHom.id K C) (IsScalarTower.toAlgHom K A B)).toAlgebra
    Module.Finite (C ⊗[K] A) (C ⊗[K] B) ∧ Algebra.Etale (C ⊗[K] A) (C ⊗[K] B) := by
  let R := C ⊗[K] A
  let R' := A ⊗[K] C
  let S := C ⊗[K] B
  let S' := B ⊗[K] C
  let i := IsScalarTower.toAlgHom K A B
  let f : R' →ₐ[K] S' := Algebra.TensorProduct.map i (AlgHom.id K C)
  let g : R →ₐ[K] S := Algebra.TensorProduct.map (AlgHom.id K C) i
  let r : R ≃ₐ[K] R' := Algebra.TensorProduct.comm K C A
  let s : S' ≃ₐ[K] S := Algebra.TensorProduct.comm K B C
  have hr : (s.toAlgHom.comp f).comp r.toAlgHom = g := by
    apply Algebra.TensorProduct.ext'
    intro c a
    rfl
  letI : Algebra R R' := r.toRingHom.toAlgebra
  letI : Algebra R' S' := f.toAlgebra
  letI : Algebra R S' := (f.toRingHom.comp r.toRingHom).toAlgebra
  letI : Algebra R S := g.toAlgebra
  letI : IsScalarTower R R' S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eR : R ≃ₐ[R] R' := {r.toRingEquiv with commutes' := fun _ => rfl}
  let eS : S' ≃ₐ[R] S :=
    {s.toRingEquiv with
      commutes' := fun a => DFunLike.congr_fun hr a}
  haveI : Module.Finite R R' := Module.Finite.equiv eR.toLinearEquiv
  letI : Algebra.FormallyEtale R R :=
    { comp_bijective := by
        intro X _ _ _ _
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Algebra.ofId R X, Subsingleton.elim _ _⟩⟩ }
  letI : Algebra.Etale R R := { finitePresentation := Algebra.FinitePresentation.self R }
  haveI : Algebra.Etale R R' := Algebra.Etale.of_equiv eR
  obtain ⟨hFin, hEtale⟩ := tensorLeft_finiteEtale (K := K) (A := A) (B := B) (C := C)
  letI : Module.Finite R' S' := hFin
  letI : Algebra.Etale R' S' := hEtale
  letI : Module.Finite R S' := Module.Finite.trans (R := R) R' S'
  letI : Algebra.Etale R S' := Algebra.Etale.comp R R' S'
  exact ⟨Module.Finite.equiv eS.toLinearEquiv, Algebra.Etale.of_equiv eS⟩

local notation "k₀" => WideE.AlgebraicComplex

/-- Refining the cyclic component cover and applying the finite étale
semisimple cover give a finite étale morphism on the product coordinates. -/
theorem centralKummerProduct_finiteEtale
    {A B : Type} [CommRing A] [CommRing B] [Algebra k₀ A] [Algebra k₀ B]
    [Algebra A B] [IsScalarTower k₀ A B] [Module.Finite A B] [Algebra.Etale A B]
    (q e : ℕ) (he : 0 < e) :
    letI : Algebra ((KummerExtension k₀ q) ⊗[k₀] A) ((KummerExtension k₀ (q * e)) ⊗[k₀] B) :=
      (Algebra.TensorProduct.map ((kummerRefinement q e).restrictScalars k₀)
        (IsScalarTower.toAlgHom k₀ A B)).toAlgebra
    Module.Finite ((KummerExtension k₀ q) ⊗[k₀] A) ((KummerExtension k₀ (q * e)) ⊗[k₀] B) ∧
      Algebra.Etale ((KummerExtension k₀ q) ⊗[k₀] A) ((KummerExtension k₀ (q * e)) ⊗[k₀] B) := by
  let Q := KummerExtension k₀ q
  let V := KummerExtension k₀ (q * e)
  let j : Q →ₐ[k₀] V := (kummerRefinement q e).restrictScalars k₀
  letI : Algebra Q V := j.toAlgebra
  letI : IsScalarTower k₀ Q V := IsScalarTower.of_algHom j
  obtain ⟨hQFin, hQEtale⟩ := kummerRefinement_finiteEtale q e he
  letI : Module.Finite Q V := hQFin
  letI : Algebra.Etale Q V := hQEtale
  let R := Q ⊗[k₀] A
  let T := V ⊗[k₀] A
  let S := V ⊗[k₀] B
  let π := IsScalarTower.toAlgHom k₀ A B
  let f : R →ₐ[k₀] T := Algebra.TensorProduct.map j (AlgHom.id k₀ A)
  let g : T →ₐ[k₀] S := Algebra.TensorProduct.map (AlgHom.id k₀ V) π
  let h : R →ₐ[k₀] S := Algebra.TensorProduct.map j π
  have hComp : g.comp f = h := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rfl
  letI : Algebra R T := f.toAlgebra
  letI : Algebra T S := g.toAlgebra
  letI : Algebra R S := h.toAlgebra
  letI : IsScalarTower R T S := IsScalarTower.of_algebraMap_eq fun a =>
    (DFunLike.congr_fun hComp a).symm
  obtain ⟨hF₁, hE₁⟩ := tensorLeft_finiteEtale (K := k₀) (A := Q) (B := V) (C := A)
  obtain ⟨hF₂, hE₂⟩ := tensorRight_finiteEtale (K := k₀) (A := A) (B := B) (C := V)
  letI : Module.Finite R T := hF₁
  letI : Algebra.Etale R T := hE₁
  letI : Module.Finite T S := hF₂
  letI : Algebra.Etale T S := hE₂
  exact ⟨Module.Finite.trans (R := R) T S, Algebra.Etale.comp R T S⟩

end EValuesFactorization
