import EValuesFactorization.AbsoluteKummerQuotientMark
import EValuesFactorization.MarkedTorsorQuotientBase

/-! The proper quotient contains the original Kummer generator with
its marked component character. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped TensorProduct Polynomial

variable {k P H D G C : Type} [Field k]
  [CommRing P] [Algebra k P] [Algebra (LaurentPolynomial k) P] [IsScalarTower k (LaurentPolynomial k) P]
  [CommRing H] [HopfAlgebra k H] [CommRing D] [HopfAlgebra k D]
  [CommRing G] [HopfAlgebra k G] [Group C] [Fintype C] [DecidableEq C]
  [I : HopfAlgebra k (C → D)] {q : ℕ}

local instance markedKummerQuotientAlgebra : Algebra k (C → D) := I.toBialgebra.toAlgebra
attribute [local instance 4000] Algebra.toModule

local notation "R" => LaurentPolynomial k
local notation "β" => KummerExtension.power k q 1

set_option maxHeartbeats 2200000 in
/-- The marked Kummer map factors through the actual proper quotient,
and the descended coaction uses the exact original component character. -/
theorem exists_absoluteKummerMark_of_properQuotient
    (X : AffineHopfTorsor k R P G) (A : Subalgebra R P) (Y : AffineHopfTorsor k R A (C → D))
    (f : (C → D) →ₐc[k] G) (hf : Injective f)
    (hρ : ∀ a, Algebra.TensorProduct.map A.val (f : (C → D) →ₐ[k] G) (Y.coaction a) =
      X.coaction (A.val a))
    (e : Fin q ≃ C) (chart : (Fin q → H[X]) ≃ₐ[k] G)
    (j : D →ₐ[k] H) (d : D →ₐ[k] k[X])
    (hF : (f : (C → D) →ₐ[k] G).toRingHom =
      (letI : Algebra k (C → D) := Pi.algebra C (fun _ => D)
       (chart.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e j d)).toRingHom))
    (f₀ : KummerExtension k q →ₐ[R] P) (hq : 0 < q) (a : C → k)
    (hMark : X.coaction (f₀ β) = f₀ β ⊗ₜ[k] chart (fun i => algebraMap k H[X] (a (e i)))) :
    ∃ g : KummerExtension k q →ₐ[R] A, A.val.comp g = f₀ ∧
      Y.coaction (g β) = g β ⊗ₜ[k] (fun c => algebraMap k D (a c)) := by
  let χ : C → D := fun c => algebraMap k D (a c)
  have hχ : (f : (C → D) →ₐ[k] G) χ = chart (fun i => algebraMap k H[X] (a (e i))) :=
    (RingHom.congr_fun hF χ).trans (congrArg chart (absoluteFiniteSemidirectCoordinate_component e j d a))
  have hPreimage : ∃ z : P ⊗[k] (C → D),
      Algebra.TensorProduct.map (AlgHom.id k P) (f : (C → D) →ₐ[k] G) z = X.coaction (f₀ β) := by
    refine ⟨f₀ β ⊗ₜ[k] χ, ?_⟩
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hχ, hMark]
  obtain ⟨g, hg⟩ := exists_markedKummerMap_of_torsorQuotient X A Y f hρ f₀ hq hPreimage
  refine ⟨g, hg, ?_⟩
  let i : A →ₐ[k] P := A.val.restrictScalars k
  let f' : (C → D) →ₐ[k] G := f
  let F := Algebra.TensorProduct.map i f'
  have hi : Injective i := Subtype.val_injective
  have hInj : Injective F :=
    TensorProduct.map_injective_of_flat_flat i.toLinearMap f'.toLinearMap hi hf
  apply hInj
  have hβ : i (g β) = f₀ β := AlgHom.congr_fun hg β
  calc
    F (Y.coaction (g β)) = X.coaction (i (g β)) := hρ (g β)
    _ = f₀ β ⊗ₜ[k] chart (fun j => algebraMap k H[X] (a (e j))) := by rw [hβ, hMark]
    _ = i (g β) ⊗ₜ[k] f' χ := (congrArg₂ (TensorProduct.tmul k) hβ hχ).symm
    _ = F (g β ⊗ₜ[k] χ) := (Algebra.TensorProduct.map_tmul i f' _ _).symm

end

end EValuesFactorization
