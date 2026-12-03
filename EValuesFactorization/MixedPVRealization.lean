import EValuesFactorization.MixedPVPoint
import Mathlib.RingTheory.Flat.Localization

/-! A formal matrix over a subring gives a realization in that subring. -/

noncomputable section

open StrictEUnit
open scoped TensorProduct

namespace EValuesFactorization

attribute [local instance 2000] Algebra.toModule Subalgebra.toCommRing

section Comparison

variable {k B E P R n : Type*} [Field k] [IsAlgClosed k] [CommRing B]
  [Field E] [CommRing P] [CommRing R] [Algebra k B] [Algebra k E] [Algebra k P] [Algebra k R]
  [Algebra B E] [Algebra B P] [Algebra B R]
  [IsScalarTower k B E] [IsScalarTower k B P] [IsScalarTower k B R]
  [Nontrivial (E ⊗[B] R)] [Fintype n] [DecidableEq n]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The marked comparison over the fraction field descends to the ring of
the second fundamental matrix, including the inverse determinant. -/
theorem exists_mixedPVRealization
    (dB : Derivation k B B) (dP : Derivation k P P) (dE : Derivation k E E)
    (dR : Derivation k R R)
    (hP : ∀ b, dP (algebraMap B P b) = algebraMap B P (dB b))
    (hR : ∀ b, dR (algebraMap B R b) = algebraMap B R (dB b))
    (i : P →ₐ[B] E) (hi : Function.Injective i) (hDiff : ∀ p, dE (i p) = i (dP p))
    (hconst : ∀ a, dE a = 0 → ∃ c : k, algebraMap k E c = a)
    (A : Matrix n n B) (U : (Matrix n n P)ˣ) (Y : (Matrix n n R)ˣ)
    (hU : matrixDerivative dP (U : Matrix n n P) =
      (algebraMap B P).mapMatrix A * (U : Matrix n n P))
    (hY : matrixDerivative dR (Y : Matrix n n R) =
      (algebraMap B R).mapMatrix A * (Y : Matrix n n R))
    (hgen : Algebra.adjoin B
      (insert (Matrix.det (↑Y⁻¹ : Matrix n n R))
        (Set.range (fun ij : n × n => (Y : Matrix n n R) ij.1 ij.2))) = ⊤) :
    ∃ (f : R →ₐ[B] P) (G : (Matrix n n k)ˣ),
      (∀ a, dP (f a) = f (dR a)) ∧
      Units.map f.toRingHom.mapMatrix.toMonoidHom Y =
        U * Units.map (algebraMap k P).mapMatrix.toMonoidHom G := by
  let e := i.toRingHom
  let u := Units.map e.mapMatrix.toMonoidHom U
  have hE (b : B) : dE (algebraMap B E b) = algebraMap B E (dB b) := by
    rw [← i.commutes b, hDiff, hP, i.commutes]
  have hAu : e.mapMatrix ((algebraMap B P).mapMatrix A) = (algebraMap B E).mapMatrix A :=
    Matrix.ext fun a b => i.commutes (A a b)
  have hde : matrixDerivative dE (u : Matrix n n E) =
      e.mapMatrix (matrixDerivative dP (U : Matrix n n P)) :=
    Matrix.ext fun a b => hDiff (U.val a b)
  have hu : matrixDerivative dE (u : Matrix n n E) = (algebraMap B E).mapMatrix A * u.val := by
    rw [hde, hU, map_mul, hAu]
    rfl
  obtain ⟨f, G, hf, hYf⟩ := exists_mixedPVPoint dB dE dR hE hR hconst A u Y hu hY hgen
  let U' := U * Units.map (algebraMap k P).mapMatrix.toMonoidHom G
  have hG : Units.map e.mapMatrix.toMonoidHom
      (Units.map (algebraMap k P).mapMatrix.toMonoidHom G) =
      Units.map (algebraMap k E).mapMatrix.toMonoidHom G := by
    apply Units.ext
    exact Matrix.ext fun a b => (i.restrictScalars k).commutes (G.val a b)
  have hmark : Units.map e.mapMatrix.toMonoidHom U' = Units.map f.toRingHom.mapMatrix.toMonoidHom Y := by
    change Units.map e.mapMatrix.toMonoidHom
        (U * Units.map (algebraMap k P).mapMatrix.toMonoidHom G) = _
    rw [map_mul, hG, hYf]
  have hentries (a b : n) : i (U'.val a b) = f (Y.val a b) :=
    congrArg (fun M : (Matrix n n E)ˣ => M.val a b) hmark
  have hinverse (a b : n) : i (U'⁻¹.val a b) = f (Y⁻¹.val a b) :=
    congrArg (fun M : (Matrix n n E)ˣ => M⁻¹.val a b) hmark
  have hdet : i (Matrix.det U'⁻¹.val) = f (Matrix.det Y⁻¹.val) := by
    rw [i.map_det, f.map_det]
    exact congrArg Matrix.det (Matrix.ext hinverse)
  let C : Subalgebra B R := i.range.comap f
  have hC : C = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    intro a ha
    rcases Set.mem_insert_iff.mp ha with hd | ⟨⟨j, l⟩, rfl⟩
    · subst a
      exact ⟨_, hdet⟩
    · exact ⟨_, hentries j l⟩
  have hmem (a : R) : f a ∈ i.range := by
    change a ∈ C
    rw [hC]
    trivial
  let g := (AlgEquiv.ofInjective i hi).symm.toAlgHom.comp (f.codRestrict i.range hmem)
  have hg (a : R) : i (g a) = f a := by
    change ((AlgEquiv.ofInjective i hi) ((AlgEquiv.ofInjective i hi).symm
      (⟨f a, hmem a⟩ : i.range)) : E) = _
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨g, G, fun a => ?_, ?_⟩
  · apply hi
    rw [← hDiff, hg, hg, hf]
  · change Units.map g.toRingHom.mapMatrix.toMonoidHom Y = U'
    apply Units.ext
    apply Matrix.ext
    intro a b
    apply hi
    change i (g (Y.val a b)) = i (U'.val a b)
    rw [hg, hentries]

end Comparison

section BaseMap

variable {k B E P R n : Type*} [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
  [Field E] [CommRing P] [CommRing R] [Algebra k B] [Algebra k E] [Algebra k P] [Algebra k R]
  [Algebra B R] [IsScalarTower k B R] [Fintype n] [DecidableEq n]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The comparison applies to a concrete embedding of the Laurent base.
Flatness across its fraction field gives a nonzero mixed tensor product. -/
theorem exists_mixedPVRealization_of_baseMap
    (dB : Derivation k B B) (dP : Derivation k P P) (dE : Derivation k E E)
    (dR : Derivation k R R)
    (j : B →ₐ[k] P) (hj : Function.Injective j) (hP : ∀ b, dP (j b) = j (dB b))
    (hR₀ : Function.Injective (algebraMap B R))
    (hR : ∀ b, dR (algebraMap B R b) = algebraMap B R (dB b))
    (i : P →ₐ[k] E) (hi : Function.Injective i) (hDiff : ∀ p, dE (i p) = i (dP p))
    (hconst : ∀ a, dE a = 0 → ∃ c : k, algebraMap k E c = a)
    (A : Matrix n n B) (U : (Matrix n n P)ˣ) (Y : (Matrix n n R)ˣ)
    (hU : matrixDerivative dP (U : Matrix n n P) =
      j.toRingHom.mapMatrix A * (U : Matrix n n P))
    (hY : matrixDerivative dR (Y : Matrix n n R) =
      (algebraMap B R).mapMatrix A * (Y : Matrix n n R))
    (hgen : Algebra.adjoin B
      (insert (Matrix.det (↑Y⁻¹ : Matrix n n R))
        (Set.range (fun ij : n × n => (Y : Matrix n n R) ij.1 ij.2))) = ⊤) :
    ∃ (f : R →ₐ[k] P) (G : (Matrix n n k)ˣ),
      (∀ a, dP (f a) = f (dR a)) ∧ (∀ b, f (algebraMap B R b) = j b) ∧
      Units.map f.toRingHom.mapMatrix.toMonoidHom Y =
        U * Units.map (algebraMap k P).mapMatrix.toMonoidHom G := by
  letI : Algebra B P := j.toRingHom.toAlgebra
  letI : Algebra B E := (i.comp j).toRingHom.toAlgebra
  letI : IsScalarTower k B P := IsScalarTower.of_algHom j
  letI : IsScalarTower k B E := IsScalarTower.of_algHom (i.comp j)
  let i₀ : P →ₐ[B] E := { i.toRingHom with commutes' := fun _ => rfl }
  letI : FaithfulSMul B E := (faithfulSMul_iff_algebraMap_injective B E).mpr (hi.comp hj)
  letI : Algebra (FractionRing B) E := FractionRing.liftAlgebra B E
  letI : IsScalarTower B (FractionRing B) E := FractionRing.isScalarTower_liftAlgebra B E
  letI : Module.Flat B E := Module.Flat.trans B (FractionRing B) E
  letI : Nontrivial (E ⊗[B] R) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left B E R hR₀
  obtain ⟨f, G, hf, hmark⟩ :=
    exists_mixedPVRealization dB dP dE dR hP hR i₀ hi hDiff hconst A U Y hU hY hgen
  exact ⟨f.restrictScalars k, G, hf, f.commutes, hmark⟩

end BaseMap

end EValuesFactorization
