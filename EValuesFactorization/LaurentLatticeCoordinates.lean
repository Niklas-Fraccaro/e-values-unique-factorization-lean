import EValuesFactorization.LaurentLattice
import EValuesFactorization.LaurentSplitBaseChange
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fin.Tuple.Basic

/-! Removing one coordinate from a finite Laurent lattice. -/

namespace EValuesFactorization

noncomputable section

/-- A Laurent lattice with no coordinates is the coefficient ring. -/
def laurentLatticeZeroEquiv (k : Type) [CommRing k] :
    LaurentLattice (Fin 0) k ≃ₐ[k] k := by
  let H := Fin 0 →₀ ℤ
  let A := LaurentLattice (Fin 0) k
  let f : A →ₐ[k] k := AddMonoidAlgebra.lift k H k 1
  let g := Algebra.ofId k A
  refine AlgEquiv.ofAlgHom f g (AlgHom.ext fun a => f.commutes a) ?_
  apply AddMonoidAlgebra.algHom_ext
  intro d
  have hd : d = 0 := by
    ext i
    exact Fin.elim0 i
  subst d
  change g (f (AddMonoidAlgebra.single (0 : H) 1)) = AddMonoidAlgebra.single (0 : H) 1
  rw [← AddMonoidAlgebra.one_def, map_one, map_one]

/-- Split a Laurent exponent into the tail and the first coordinate. -/
def finSuccLaurentExponents (n : ℕ) :
    (Fin (n + 1) →₀ ℤ) ≃+ (Fin n →₀ ℤ) × ℤ := by
  let e : (Fin (n + 1) → ℤ) ≃+ ℤ × (Fin n → ℤ) :=
    { (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).symm with map_add' := fun _ _ => rfl }
  exact Finsupp.addEquivFunOnFinite.trans
    (e.trans ((AddEquiv.prodCongr (AddEquiv.refl ℤ) Finsupp.addEquivFunOnFinite.symm).trans
      AddEquiv.prodComm))

@[simp] theorem finSuccLaurentExponents_fst (n : ℕ) (d : Fin (n + 1) →₀ ℤ) (i : Fin n) :
    (finSuccLaurentExponents n d).1 i = d i.succ := rfl

@[simp] theorem finSuccLaurentExponents_snd (n : ℕ) (d : Fin (n + 1) →₀ ℤ) :
    (finSuccLaurentExponents n d).2 = d 0 := rfl

/-- A Laurent lattice with one additional coordinate is the one-variable
Laurent polynomial ring over the lower lattice. -/
def laurentLatticeFinSuccEquiv (k : Type) [CommRing k] (n : ℕ) :
    LaurentLattice (Fin (n + 1)) k ≃ₐ[k] LaurentPolynomial (LaurentLattice (Fin n) k) := by
  let H := Fin n →₀ ℤ
  let R := LaurentLattice (Fin n) k
  let T := AddMonoidAlgebra k (H × ℤ)
  let i := addMonoidAlgebraProdIncl k H ℤ
  letI : Algebra R T := i.toRingHom.toAlgebra
  letI : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  exact (AddMonoidAlgebra.domCongr k k (finSuccLaurentExponents n)).trans
    ((addMonoidAlgebraProdEquiv k H ℤ).restrictScalars k)

/-- The monomial in the first coordinate becomes a Laurent power, with the
tail monomial in the coefficient ring. -/
theorem laurentLatticeFinSuccEquiv_single (k : Type) [CommRing k] (n : ℕ) (d : Fin (n + 1) →₀ ℤ) :
    laurentLatticeFinSuccEquiv k n (AddMonoidAlgebra.single d 1) =
      LaurentPolynomial.C (AddMonoidAlgebra.single (finSuccLaurentExponents n d).1 1) *
        LaurentPolynomial.T (d 0) := by
  let H := Fin n →₀ ℤ
  let R := LaurentLattice (Fin n) k
  let A := AddMonoidAlgebra k (H × ℤ)
  let i := addMonoidAlgebraProdIncl k H ℤ
  letI : Algebra R A := i.toRingHom.toAlgebra
  change addMonoidAlgebraProdEquiv k H ℤ (AddMonoidAlgebra.domCongr k k
      (finSuccLaurentExponents n) (AddMonoidAlgebra.single d 1)) = _
  rw [AddMonoidAlgebra.domCongr_single]
  exact addMonoidAlgebraProdEquiv_single k H ℤ _ _

end

end EValuesFactorization
