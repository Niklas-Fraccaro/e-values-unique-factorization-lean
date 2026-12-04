import EValuesFactorization.DerivedAdjointRegularAction
import EValuesFactorization.RegularSimpleLieAction

/-! Each simple ideal of the derived Lie algebra gives an actual Hopf
coordinate subalgebra inside the derived adjoint ring. -/

namespace EValuesFactorization.DerivedAdjointMatrixImage

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix

universe u v w

variable {k H : Type u} {ι : Type v} {η : Type w} [Field k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]
  [Fintype η] [DecidableEq η]

local notation "𝔰" => derivedSeries k (hopfInvariantDerivations k H) 1

private def idealRetraction (I : LieIdeal k 𝔰) : 𝔰 →ₗ[k] I :=
  (LinearMap.exists_leftInverse_of_injective I.toSubmodule.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).choose

private theorem idealRetraction_apply (I : LieIdeal k 𝔰) (x : I) :
    idealRetraction I x.val = x :=
  DFunLike.congr_fun
    (LinearMap.exists_leftInverse_of_injective I.toSubmodule.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).choose_spec x

/-- In the chosen basis of an ideal, the entries of the restricted action
are the corresponding linear coefficients of the original adjoint matrix. -/
def simpleFactorMatrix (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (b : Basis η k I) : Matrix η η H :=
  fun i j => M.linearCoefficient ((b.coord i).comp (idealRetraction I)) (b j).val

omit [Fintype η] [DecidableEq η] in
/-- A factor entry uses an extension of the corresponding coordinate
functional of its simple ideal. -/
theorem simpleFactorMatrix_entry (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (b : Basis η k I) (i j : η) :
    ∃ ℓ : Module.Dual k 𝔰, M.simpleFactorMatrix I b i j = M.linearCoefficient ℓ (b j).val ∧
      ∀ x : I, ℓ x.val = b.coord i x :=
  ⟨(b.coord i).comp (idealRetraction I), rfl,
    fun x => congrArg (b.coord i) (idealRetraction_apply I x)⟩

/-- The literal matrix coordinate subalgebra of the action on the chosen ideal. -/
def simpleFactorBase (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (b : Basis η k I) : Subalgebra k H :=
  matrixHopfCoordinateImage (k := k) (M.simpleFactorMatrix I b)

omit [Fintype η] [DecidableEq η] in
/-- The factor coordinates, including the inverse coordinates, already
belong to the adjoint subalgebra. -/
theorem simpleFactorBase_le (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (b : Basis η k I) : M.simpleFactorBase I b ≤ M.base := by
  have h (i j : η) : M.simpleFactorMatrix I b i j ∈ M.base :=
    M.linearCoefficient_mem ((b.coord i).comp (idealRetraction I)) (b j).val
  apply Algebra.adjoin_le
  rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · exact h i j
  · exact M.isHopf.antipode ⟨M.simpleFactorMatrix I b i j, h i j⟩

variable [Algebra.FiniteType k H] [IsAlgClosed k] [IsDomain H]
  [IsSemisimple k (derivedSeries k (hopfInvariantDerivations k H) 1)]

/-- Each actual derived adjoint action preserves every simple Lie ideal.
Regularity is supplied by the coefficients in the original matrix model. -/
theorem lieAction_preserves_atom (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (hI : IsAtom I) (p : H →ₐ[k] k) {x : 𝔰} (hx : x ∈ I) :
    M.lieAction p x ∈ I :=
  regularLieAction_preserves_atom M.lieAction (Bialgebra.counitAlgHom k H) M.lieAction_counit
    (fun _ ha => exists_algHom_ne_zero_of_finiteType (k := k) ha)
    (fun ℓ x => ⟨M.linearCoefficient ℓ x, M.linearCoefficient_apply ℓ x⟩) I hI p hx

/-- The actual adjoint action restricted to an individual simple Lie ideal. -/
def simpleFactorAction (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (hI : IsAtom I) (p : H →ₐ[k] k) : I →ₗ[k] I :=
  ((M.lieAction p).toLinearMap.comp I.toSubmodule.subtype).codRestrict I.toSubmodule
    fun x => M.lieAction_preserves_atom I hI p x.property

theorem simpleFactorAction_val (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (hI : IsAtom I) (p : H →ₐ[k] k) (x : I) :
    (M.simpleFactorAction I hI p x).val = derivedLieRestriction (M.adjoint p) x.val := rfl

theorem simpleFactorAction_mul (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (hI : IsAtom I) (p q : H →ₐ[k] k) :
    M.simpleFactorAction I hI (hopfPointMul p q) =
      (M.simpleFactorAction I hI p).comp (M.simpleFactorAction I hI q) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact M.lieAction_mul p q x.val

set_option maxHeartbeats 650000 in
/-- Evaluation of the literal factor matrix gives the matrix of the
restricted adjoint action. -/
theorem simpleFactorMatrix_map (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (hI : IsAtom I) (b : Basis η k I) (p : H →ₐ[k] k) :
    (M.simpleFactorMatrix I b).map p =
      LinearMap.toMatrix b b (M.simpleFactorAction I hI p) := by
  apply Matrix.ext
  intro i j
  let ℓ := (b.coord i).comp (idealRetraction I)
  let a : I := M.simpleFactorAction I hI p (b j)
  change p (M.linearCoefficient ℓ (b j).val) = _
  have ha : derivedLieRestriction (M.adjoint p) (b j).val = a.val :=
    (M.simpleFactorAction_val I hI p (b j)).symm
  calc
    _ = ℓ (derivedLieRestriction (M.adjoint p) (b j).val) :=
      M.linearCoefficient_apply ℓ (b j).val p
    _ = ℓ a.val := congrArg ℓ ha
    _ = b.coord i a := congrArg (b.coord i) (idealRetraction_apply I a)
    _ = _ := (LinearMap.toMatrix_apply b b (M.simpleFactorAction I hI p) i j).symm

set_option maxHeartbeats 650000 in
/-- A simple ideal produces a Hopf subalgebra of the original ambient
coordinate ring through its actual adjoint representation. -/
theorem simpleFactorBase_isHopf (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (hI : IsAtom I) (b : Basis η k I) : IsHopfSubalgebra (M.simpleFactorBase I b) := by
  apply matrixHopfCoordinateImage_isHopf
  · intro a ha
    exact exists_algHom_ne_zero_of_finiteType (k := k) ha
  · intro p q
    calc
      _ = LinearMap.toMatrix b b (M.simpleFactorAction I hI (hopfPointMul p q)) :=
        M.simpleFactorMatrix_map I hI b (hopfPointMul p q)
      _ = LinearMap.toMatrix b b ((M.simpleFactorAction I hI p).comp (M.simpleFactorAction I hI q)) :=
        congrArg (LinearMap.toMatrix b b) (M.simpleFactorAction_mul I hI p q)
      _ = LinearMap.toMatrix b b (M.simpleFactorAction I hI p) *
          LinearMap.toMatrix b b (M.simpleFactorAction I hI q) :=
        LinearMap.toMatrix_comp b b b _ _
      _ = _ := congrArg₂ (· * ·) (M.simpleFactorMatrix_map I hI b p).symm
        (M.simpleFactorMatrix_map I hI b q).symm

/-- The literal Hopf inclusion of the simple adjoint factor into the
literal derived adjoint coordinate algebra. -/
def simpleFactorInclusion (M : DerivedAdjointMatrixImage k H ι)
    (I : LieIdeal k 𝔰) (hI : IsAtom I) (b : Basis η k I) :
    letI := (M.simpleFactorBase_isHopf I hI b).hopfAlgebra
    letI := M.isHopf.hopfAlgebra
    M.simpleFactorBase I b →ₐc[k] M.base :=
  hopfSubalgebraInclusion (M.simpleFactorBase_isHopf I hI b) M.isHopf (M.simpleFactorBase_le I b)

end
end EValuesFactorization.DerivedAdjointMatrixImage
