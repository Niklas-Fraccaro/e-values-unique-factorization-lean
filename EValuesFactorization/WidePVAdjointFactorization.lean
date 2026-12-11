import EValuesFactorization.HopfPointTower
import EValuesFactorization.WidePVUniversalAdjointCover
import Mathlib.RingTheory.Ideal.GoingUp

/-! The marked adjoint factorization is surjective on geometric points. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k" => WideE.AlgebraicComplex

attribute [local instance 4000] widePVGroupCoordinateRing Algebra.toModule

local instance adjointFactorizationGroundClosed : IsAlgClosed k := stage17_algebraicTaylorField_isAlgClosed

private theorem injective_of_integral_comp {D B H : Type} [CommRing D] [IsDomain D]
    [CommRing B] [IsDomain B] [CommRing H]
    (j : D →+* B) (v : B →+* H) (hFin : j.Finite) (h : Function.Injective (v.comp j)) :
    Function.Injective v := by
  letI : Algebra D B := j.toAlgebra
  letI : Module.Finite D B := hFin
  apply (RingHom.injective_iff_ker_eq_bot v).mpr
  apply Ideal.eq_bot_of_comap_eq_bot (R := D)
  rw [show (RingHom.ker v).comap (algebraMap D B) = RingHom.ker (v.comp j) from RingHom.comap_ker v j]
  exact (RingHom.injective_iff_ker_eq_bot _).mp h

private theorem surjective_on_points_of_factorization
    {K D C G H : Type} [Field K] [IsAlgClosed K] [CommRing D] [IsDomain D] [Algebra K D]
    [CommRing C] [IsDomain C] [HopfAlgebra K C] [Algebra.FiniteType K C]
    [CommRing G] [Algebra K G]
    [CommRing H] [IsDomain H] [HopfAlgebra K H] [Algebra.FiniteType K H]
    (b : D →ₐ[K] G) (hb : Injective b) (j : D →ₐ[K] C) (hFin : j.toRingHom.Finite)
    (t : G →ₐ[K] H) (ht : Injective t) (v : C →ₐc[K] H)
    (hSquare : (v : C →ₐ[K] H).comp j = t.comp b) :
    Function.Surjective (fun z : H →ₐ[K] K => z.comp (v : C →ₐ[K] H)) := by
  have htb : Function.Injective (t.comp b) := ht.comp hb
  have hvj : Function.Injective ((v : C →ₐ[K] H).comp j) := hSquare.symm ▸ htb
  have hv : Function.Injective v := injective_of_integral_comp
    j.toRingHom (v : C →ₐ[K] H).toRingHom hFin hvj
  exact hopfPointRestriction_surjective_of_injective v hv

variable {d : ℕ → ℕ} (frames : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (stages : ∀ n, RamifiedFundamental (frames n) 0)

local notation "H" => (fun n => widePVGroup (stages n))

local instance adjointFactorizationStageHopf (n : ℕ) : HopfAlgebra k (H n) := widePVGroupHopf (stages n)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 135000 in
set_option maxRecDepth 4096 in
/-- In a marked numerical transition that factors through a finite cover,
the later stage maps surjectively to the cover on geometric points. -/
theorem widePVAdjointFactorization_surjective_on_points
    {n m : ℕ} (hV : wideFrobeniusAlgebra (frames n) ≤ wideFrobeniusAlgebra (frames m))
    {D C : Type} [CommRing D] [IsDomain D] [Algebra k D]
    [CommRing C] [IsDomain C] [HopfAlgebra k C] [Algebra.FiniteType k C]
    (b : D →ₐ[k] H n) (hb : Injective b)
    (j : D →ₐ[k] C) (hFin : j.toRingHom.Finite)
    (t : H n →ₐ[k] H m) (v : C →ₐc[k] H m)
    (hSquare : (v : C →ₐ[k] H m).comp j = t.comp b)
    (hMarked : IsWidePVNumericalTransition (stages n) (stages m) hV t) :
    Function.Surjective (fun z : H m →ₐ[k] k => z.comp (v : C →ₐ[k] H m)) := by
  letI : Algebra.FiniteType k (H m) := widePVGroup_finiteType (stages m)
  letI : IsDomain (H m) := widePVGroup_isDomain (stages m)
  let z := (Bialgebra.counitAlgHom k (H m)).comp (widePVValueAlgEquiv (stages m)).toAlgHom
  let inc := Subalgebra.inclusion (wideStageValues_mono hV)
  let p := z.comp inc
  let e := widePVActualNumericalChart (stages n) p
  let g := widePVActualNumericalChart (stages m) z
  have ht : Function.Injective t := by
    intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    exact congrArg e ((Subalgebra.inclusion_injective (wideStageValues_mono hV)) (g.injective
      ((hMarked p z rfl a).trans (hab.trans (hMarked p z rfl b).symm))))
  exact surjective_on_points_of_factorization b hb j hFin t ht v hSquare

end

end EValuesFactorization
