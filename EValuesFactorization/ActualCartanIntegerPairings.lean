import EValuesFactorization.ActualBruhatRootFamily
import EValuesFactorization.CartanCorootPairingLift
import EValuesFactorization.CoveredCartanLieData

/-! The positive integer pairings of a literal Cartan. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

universe u

variable {k H : Type u} {W ι : Type*}
  [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup W] [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "Φ" => LieAlgebra.IsKilling.rootSystem

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
set_option maxHeartbeats 170000 in
private theorem exists_positiveCorootPairing_of_actualFamily {η : Type*} [Fintype η] [DecidableEq η]
    (c : Basis η k (HopfCotangent k H))
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (i : C.root) (R : ActualBruhatRootFamily c U hΔ hε hGen S.incl i)
    (d : ι → W) (π : H →ₐc[k] diagonalWeightAlgebra k d)
    (hπ : ∀ j, π (U.val j j) = diagonalWeightMonomial k d j)
    (v : hopfInvariantDerivations k (diagonalWeightAlgebra k d))
    (hv : hopfInvariantDerivationsMap π v = S.incl (-(Φ C).coroot i : C)) :
    ∃ ν : diagonalCharacterLattice d →+ ℤ,
      hopfLieMatrix U.val (S.incl ((Φ C).coroot i : C)) =
        Matrix.diagonal (fun l => (ν (diagonalCharacter d l) : k)) := by
  let J : C := (Φ C).coroot i
  let w := R.coroot_weight.choose
  have hw : hopfLieMatrix U.val (S.incl (-J : C)) = Matrix.diagonal (fun l => (w l : k)) :=
    R.coroot_weight.choose_spec.1
  have hEntry (j : ι) : hopfLieMatrix U.val (S.incl (-J : C)) j j = (w j : k) :=
    (congrArg (fun M : Matrix ι ι k => M j j) hw).trans (Matrix.diagonal_apply_eq _ _)
  have hPair := exists_diagonalWeightPairing_of_CartanLift (k := k) (H := H) U.val d π
    hπ (S.incl (-J : C)) v hv w hEntry
  let ν := hPair.choose
  have hν (j : ι) : ν (diagonalCharacter d j) = w j := hPair.choose_spec.2.1 j
  let ρ : S →ₗ⁅k⁆ Matrix ι ι k := (hopfLieMatrixHom U.val hΔ).comp S.incl
  have hw' : ρ (-J.val) = Matrix.diagonal (fun l => (w l : k)) := hw
  have hM : ρ J.val = -Matrix.diagonal (fun l => (w l : k)) :=
    ((congrArg Neg.neg (ρ.map_neg J.val)).trans (neg_neg _)).symm.trans (congrArg Neg.neg hw')
  have hCoeff (j : ι) : (((-ν) (diagonalCharacter d j) : ℤ) : k) = -(w j : k) := by
    have h : (-ν) (diagonalCharacter d j) = -w j := congrArg Neg.neg (hν j)
    exact (congrArg (Int.cast : ℤ → k) h).trans (Int.cast_neg _)
  exact ⟨-ν, hM.trans ((Matrix.diagonal_neg (fun j : ι => (w j : k))).trans
    (congrArg (fun a : ι → k => Matrix.diagonal a) (funext fun j => (hCoeff j).symm)))⟩

set_option maxHeartbeats 140000 in
/-- The faithful matrix of the group reads the literal positive integer coroot pairings. -/
theorem exists_literalCartanIntegerPairings
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (Φ C).Base) (d : ι → W)
    (π : H →ₐc[k] diagonalWeightAlgebra k d)
    (hπ : ∀ i j, π (U.val i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (hLift : ∀ z : C, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = S.incl z) :
    ∃ ν : b.support → diagonalCharacterLattice d →+ ℤ, ∀ i,
      hopfLieMatrix U.val (S.incl ((Φ C).coroot i.val : C)) =
        Matrix.diagonal (fun l => (ν i (diagonalCharacter d l) : k)) := by
  classical
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  let c := Module.finBasis k (HopfCotangent k H)
  have hDiag (z : C) : ∃ w : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal w := by
    obtain ⟨v, hv⟩ := hLift z
    obtain ⟨w, hw⟩ := hopfLieMatrix_diagonal_of_coveringTorusLift U.val π
      (fun a l h => (hπ a l).trans (if_neg h)) v
    rw [hv] at hw
    exact ⟨w, hw⟩
  have hPair (i : b.support) : ∃ ν : diagonalCharacterLattice d →+ ℤ,
      hopfLieMatrix U.val (S.incl ((Φ C).coroot i.val : C)) =
        Matrix.diagonal (fun l => (ν (diagonalCharacter d l) : k)) := by
    let J : C := (Φ C).coroot i.val
    let R : ActualBruhatRootFamily c U hΔ hε hGen S.incl i.val :=
      Classical.choice (nonempty_actualBruhatRootFamily (k := k) (H := H)
        c U hΔ hε hGen S C hDiag i.val)
    let v : hopfInvariantDerivations k (diagonalWeightAlgebra k d) := (hLift (-J)).choose
    have hv : hopfInvariantDerivationsMap π v = S.incl (-J : C) := (hLift (-J)).choose_spec
    exact exists_positiveCorootPairing_of_actualFamily (k := k) (H := H) (W := W) (ι := ι)
      c U hΔ hε hGen S C i.val R d π (fun j => (hπ j j).trans (if_pos rfl)) v hv
  choose ν hν using hPair
  exact ⟨ν, hν⟩

end

end EValuesFactorization
