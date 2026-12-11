import EValuesFactorization.NormalizedExponentials
import EValuesFactorization.NumericalCharacterHopfSection

/-! The character monomials in the Hopf section are the counit-normalized exponentials. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local notation "M" => AddMonoidAlgebra.mapDomainBialgHom k

local instance numericalSectionCoefficients : Algebra k B := exponentialAlgebra.algebra

variable {A : Type} [CommRing A] [HopfAlgebra k A]
  {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  (ev : A →ₐ[k] ℂ) (hev : Injective ev)
  (j : ∀ n, H n →ₐc[k] A) (hj : ∀ n, Injective (j n))
  (classify : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (ev (j n (u : H n))))

local notation "evₙ" => (fun n => ev.comp (j n : H n →ₐ[k] A))
local notation "V" => (fun n => numericalCharacterLattice (evₙ n) (classify n))
local notation "b" => (fun n => numericalCharacterGroupBialgHom (evₙ n) (classify n) (hev.comp (hj n)))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Compatibility on the finite lattices identifies the full section on every
exponential monomial, including the normalization at the original counit. -/
theorem numericalCharacterSection_single_eq_normalizedExponential
    (coverV : ∀ a : k, ∃ n, a ∈ V n)
    (jB : B →ₐ[k] A) (hjB : ev.comp jB = exponentialAlgebra.val)
    (f : AddMonoidAlgebra k k →ₐc[k] A)
    (hf : ∀ n, f.comp (M (V n).subtype) = (j n).comp (b n)) (β : k) :
    f (AddMonoidAlgebra.single β 1) = normalizedExponential jB (Bialgebra.counitAlgHom k A) β := by
  obtain ⟨n, hn⟩ := coverV β
  let a : V n := ⟨β, hn⟩
  let i := hev.comp (hj n)
  let e := numericalCharacterPhaseEquiv (evₙ n) (classify n) i
  let u := e.symm a
  have ha : e u = a := e.apply_symm_apply a
  have hStage : b n (AddMonoidAlgebra.single a 1) = (u.toMul.val : H n) := by
    have hu := numericalCharacterGroupBialgHom_single_phase (evₙ n) (classify n) i u.toMul
    change b n (AddMonoidAlgebra.single (e u) 1) = _ at hu
    simpa only [ha] using hu
  have hMap : f (AddMonoidAlgebra.single β 1) = j n (u.toMul.val : H n) := by
    have h := DFunLike.congr_fun (hf n) (AddMonoidAlgebra.single a 1)
    change f (AddMonoidAlgebra.mapDomain (V n).subtype (AddMonoidAlgebra.single a 1)) =
      j n (b n (AddMonoidAlgebra.single a 1)) at h
    rw [AddMonoidAlgebra.mapDomain_single, hStage] at h
    exact h
  obtain ⟨c, _, hc⟩ := normalizedGrouplikePhase_spec (evₙ n) (classify n) u
  have hβ : normalizedGrouplikePhase (evₙ n) (classify n) u = β := congrArg Subtype.val ha
  rw [hβ] at hc
  let x := f (AddMonoidAlgebra.single β 1)
  have hx : jB (algebraMap k B c * exponentialValue β) = x := by
    apply hev
    change (ev.comp jB) (algebraMap k B c * exponentialValue β) = ev (f (AddMonoidAlgebra.single β 1))
    rw [hjB, hMap, map_mul, exponentialAlgebra.val.commutes]
    exact hc.symm
  let ε := Bialgebra.counitAlgHom k A
  have hε : ε x = 1 := by
    have h := DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp f) (AddMonoidAlgebra.single β (1 : k))
    change ε x = Coalgebra.counit (R := k) (AddMonoidAlgebra.single β (1 : k)) at h
    rw [AddMonoidAlgebra.counit_single, Bialgebra.counit_one] at h
    exact h
  have hCoeff : c * ε (jB (exponentialValue β)) = 1 := by
    rw [← hx, map_mul, jB.commutes, map_mul, ε.commutes] at hε
    exact hε
  have hC : c = (ε (jB (exponentialValue β)))⁻¹ := by
    have hne : ε (jB (exponentialValue β)) ≠ 0 := fun h => by
      rw [h, mul_zero] at hCoeff
      exact zero_ne_one hCoeff
    calc
      c = c * ε (jB (exponentialValue β)) * (ε (jB (exponentialValue β)))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ = _ := by rw [hCoeff, one_mul]
  change x = normalizedExponential jB ε β
  rw [← hx, normalizedExponential, ← hC]

/-- The phase pullback is determined by its maps on the finite lattices. -/
theorem numericalCharacterSection_eq_of_stage_maps
    (coverV : ∀ a : k, ∃ n, a ∈ V n)
    (f g : AddMonoidAlgebra k k →ₐc[k] A)
    (hf : ∀ n, f.comp (M (V n).subtype) = (j n).comp (b n))
    (hg : ∀ n, g.comp (M (V n).subtype) = (j n).comp (b n)) : f = g := by
  apply BialgHom.coe_algHom_injective
  apply AddMonoidAlgebra.algHom_ext
  intro β
  obtain ⟨n, hn⟩ := coverV β
  let a : V n := ⟨β, hn⟩
  have h := DFunLike.congr_fun ((hf n).trans (hg n).symm) (AddMonoidAlgebra.single a 1)
  change f (AddMonoidAlgebra.mapDomain (V n).subtype (AddMonoidAlgebra.single a 1)) =
    g (AddMonoidAlgebra.mapDomain (V n).subtype (AddMonoidAlgebra.single a 1)) at h
  rw [AddMonoidAlgebra.mapDomain_single] at h
  exact h

end

end EValuesFactorization
