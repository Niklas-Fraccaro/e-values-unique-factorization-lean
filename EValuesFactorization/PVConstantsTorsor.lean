import WideE.GaloisTorsor
import WideE.TorsorBaseChange

/-! The affine torsor of the actual constants in a relative PV tensor square. -/

noncomputable section

open scoped TensorProduct
open StrictEUnit

namespace EValuesFactorization

attribute [local instance 2000] Algebra.toModule Subalgebra.toCommRing

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 65000

variable {k B S : Type*} [Field k] [CommRing B] [CommRing S] [Nontrivial S]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S]
  (dB : Derivation k B B) (dS : Derivation k S S)
  (hd : ∀ b, dS (algebraMap B S b) = algebraMap B S (dB b))
  (hm : Function.Bijective (pvConstantMultiplication dB dS hd))
  (hc : ∀ s, dS s = 0 → ∃ c : k, algebraMap k S c = s)

local notation "C" => pvConstantAlgebra dB dS hd
local notation "e" => AlgEquiv.ofBijective (pvConstantMultiplication dB dS hd) hm

include hm in
/-- Finite type of the relative PV algebra implies finite type of its actual
constant coordinate algebra. -/
theorem pvConstants_finiteType [Algebra.FiniteType B S] : Algebra.FiniteType k C := by
  letI : Module.FaithfullyFlat k S := inferInstance
  let h : Algebra.FiniteType S (S ⊗[B] S) := Algebra.FiniteType.baseChange (R := B) S
  letI : Algebra.FiniteType S (S ⊗[k] C) := h.equiv (e).symm
  exact WideE.finiteType_of_faithfullyFlat_baseChange (A := S)

variable (hf : Module.FaithfullyFlat B S) (hfinite : Algebra.FiniteType k (pvConstantAlgebra dB dS hd))

/-- The actual relative constants act on the PV algebra via its canonical chart. -/
def pvConstantsTorsor :
    letI := pvConstantHopfAlgebra dB dS hd hm hc
    WideE.AffineHopfTorsor k B S C := by
  letI := pvConstantHopfAlgebra dB dS hd hm hc
  exact
    { coaction := inverseMultiplicationCoaction e
      coassociative := inverseMultiplicationCoaction_coassoc dB dS hd hm hc
      counital := candidateCounit_identity dB dS hd hc hm
      canonical_bijective := relativeCandidateCanonical_bijective e
      faithfullyFlat := hf
      group_finiteType := hfinite }

@[simp] theorem pvConstantsTorsor_coaction :
    letI := pvConstantHopfAlgebra dB dS hd hm hc
    (pvConstantsTorsor dB dS hd hm hc hf hfinite).coaction = inverseMultiplicationCoaction e :=
  rfl

/-- The torsor multiplication chart is the given constant-multiplication equivalence. -/
theorem pvConstantsTorsor_chart :
    letI := pvConstantHopfAlgebra dB dS hd hm hc
    (pvConstantsTorsor dB dS hd hm hc hf hfinite).chart = e := by
  letI := pvConstantHopfAlgebra dB dS hd hm hc
  apply AlgEquiv.symm_bijective.injective
  apply AlgEquiv.ext
  intro z
  change relativeCandidateCanonical (inverseMultiplicationCoaction e) z = (e).symm z
  exact DFunLike.congr_fun (relativeCandidateCanonical_eq_inverse e) z

/-- The infinitesimal action on the actual torsor commutes with its derivation. -/
theorem pvConstantsTorsor_coaction_differential (s : S) :
    letI := pvConstantHopfAlgebra dB dS hd hm hc
    let T := pvConstantsTorsor dB dS hd hm hc hf hfinite
    tensorDerivation dS (T.coaction s) = T.coaction (dS s) :=
  inverseMultiplicationCoaction_differential dB dS hd hm s

/-- The multiplication chart intertwines the diagonal and one-factor derivations. -/
theorem pvConstantsTorsor_chart_differential (z : S ⊗[k] C) :
    letI := pvConstantHopfAlgebra dB dS hd hm hc
    let T := pvConstantsTorsor dB dS hd hm hc hf hfinite
    relativeTensorDerivation dB dS hd (T.chart z) = T.chart (tensorDerivation dS z) := by
  letI := pvConstantHopfAlgebra dB dS hd hm hc
  change relativeTensorDerivation dB dS hd ((pvConstantsTorsor dB dS hd hm hc hf hfinite).chart z) =
    (pvConstantsTorsor dB dS hd hm hc hf hfinite).chart (tensorDerivation dS z)
  rw [pvConstantsTorsor_chart]
  exact pvConstantMultiplication_differential dB dS hd z

/-- At an algebraic point of the base, the relative PV torsor specializes to a
torsor over the constant field for the same group. -/
def pvConstantsFiberTorsor (p : B →ₐ[k] k) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    letI : IsScalarTower k B k := IsScalarTower.of_algHom p
    letI := pvConstantHopfAlgebra dB dS hd hm hc
    WideE.AffineHopfTorsor k k (k ⊗[B] S) C := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  letI : IsScalarTower k B k := IsScalarTower.of_algHom p
  letI := pvConstantHopfAlgebra dB dS hd hm hc
  exact (pvConstantsTorsor dB dS hd hm hc hf hfinite).baseChange (A := k)

end EValuesFactorization
