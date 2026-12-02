import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel

/-! The rational Fourier connection can be constructed as a linear cokernel. -/

noncomputable section

namespace EValuesFactorization

variable {K L V : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module L V]

/-- Localizing the transformed multiplication action imposes
`D v + ξ v = 0` at the rational parameter ξ. -/
def fourierRelationOperator (D : Module.End L V) (ξ : L) : Module.End L V :=
  D + ξ • LinearMap.id

abbrev GenericFourierSpace (D : Module.End L V) (ξ : L) :=
  V ⧸ LinearMap.range (fourierRelationOperator D ξ)

/-- The quotient imposes exactly the transformed coordinate relation. -/
theorem existsUnique_genericFourier_lift {W : Type*} [AddCommGroup W] [Module L W]
    (D : Module.End L V) (ξ : L) (s : V →ₗ[L] W)
    (hs : ∀ v, s (D v) = -(ξ • s v)) :
    ∃! q : GenericFourierSpace D ξ →ₗ[L] W,
      q.comp (LinearMap.range (fourierRelationOperator D ξ)).mkQ = s := by
  let R := fourierRelationOperator D ξ
  let P := LinearMap.range R
  have hP : P ≤ LinearMap.ker s := by
    rintro v ⟨w, rfl⟩
    change s (D w + ξ • w) = 0
    rw [map_add, map_smul, hs, neg_add_cancel]
  refine ⟨P.liftQ s hP, ?_, ?_⟩
  · exact P.liftQ_mkQ s hP
  · intro q hq
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := P.mkQ_surjective w
    change (q.comp P.mkQ) v = s v
    rw [hq]

variable [Module K V] [IsScalarTower K L V]

private theorem fourierCovariantOperator_commutes (D Z : Module.End L V)
    (δ : Derivation K L L) (Dparam : Module.End K V) (ξ : L)
    (hξ : δ ξ = 1) (hWeyl : ∀ v, D (Z v) = Z (D v) + v)
    (hComm : ∀ v, Dparam (D v) = D (Dparam v))
    (hLeibniz : ∀ (c : L) v, Dparam (c • v) = c • Dparam v + δ c • v) (v : V) :
    (Dparam + Z.restrictScalars K) (fourierRelationOperator D ξ v) =
      fourierRelationOperator D ξ ((Dparam + Z.restrictScalars K) v) := by
  change Dparam (D v + ξ • v) + Z (D v + ξ • v) =
    D (Dparam v + Z v) + ξ • (Dparam v + Z v)
  rw [map_add Dparam, map_add Z, map_add D, map_smul Z, hComm, hLeibniz, hξ, one_smul,
    hWeyl, smul_add]
  abel

/-- Differentiation in the rational parameter plus multiplication by the
original coordinate descends to the Fourier quotient. -/
def genericFourierDifferentiation (D Z : Module.End L V)
    (δ : Derivation K L L) (Dparam : Module.End K V) (ξ : L)
    (hξ : δ ξ = 1) (hWeyl : ∀ v, D (Z v) = Z (D v) + v)
    (hComm : ∀ v, Dparam (D v) = D (Dparam v))
    (hLeibniz : ∀ (c : L) v, Dparam (c • v) = c • Dparam v + δ c • v) :
    Module.End K (GenericFourierSpace D ξ) := by
  let R := fourierRelationOperator D ξ
  let P := (LinearMap.range R).restrictScalars K
  let C := Dparam + Z.restrictScalars K
  refine P.mapQ P C ?_
  rintro v ⟨w, rfl⟩
  exact ⟨C w, (fourierCovariantOperator_commutes D Z δ Dparam ξ hξ hWeyl hComm hLeibniz w).symm⟩

@[simp] theorem genericFourierDifferentiation_mk (D Z : Module.End L V)
    (δ : Derivation K L L) (Dparam : Module.End K V) (ξ : L)
    (hξ : δ ξ = 1) (hWeyl : ∀ v, D (Z v) = Z (D v) + v)
    (hComm : ∀ v, Dparam (D v) = D (Dparam v))
    (hLeibniz : ∀ (c : L) v, Dparam (c • v) = c • Dparam v + δ c • v) (v : V) :
    genericFourierDifferentiation D Z δ Dparam ξ hξ hWeyl hComm hLeibniz (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (Dparam v + Z v) := rfl

/-- The descended operator satisfies the connection Leibniz rule over the
rational parameter field. -/
theorem genericFourierDifferentiation_smul (D Z : Module.End L V)
    (δ : Derivation K L L) (Dparam : Module.End K V) (ξ : L)
    (hξ : δ ξ = 1) (hWeyl : ∀ v, D (Z v) = Z (D v) + v)
    (hComm : ∀ v, Dparam (D v) = D (Dparam v))
    (hLeibniz : ∀ (c : L) v, Dparam (c • v) = c • Dparam v + δ c • v)
    (c : L) (v : GenericFourierSpace D ξ) :
    let F := genericFourierDifferentiation D Z δ Dparam ξ hξ hWeyl hComm hLeibniz
    F (c • v) = c • F v + δ c • v := by
  obtain ⟨w, rfl⟩ := (LinearMap.range (fourierRelationOperator D ξ)).mkQ_surjective v
  let q := (LinearMap.range (fourierRelationOperator D ξ)).mkQ
  let F := genericFourierDifferentiation D Z δ Dparam ξ hξ hWeyl hComm hLeibniz
  change F (c • q w) = c • F (q w) + δ c • q w
  rw [← map_smul q]
  change q (Dparam (c • w) + Z (c • w)) = c • q (Dparam w + Z w) + δ c • q w
  rw [hLeibniz, map_smul Z, ← map_smul q, ← map_smul q, ← map_add q, smul_add]
  congr 1
  abel

end EValuesFactorization
