import EValuesFactorization.ActualBlockBigCell
import EValuesFactorization.AffineBigCellFactorial
import EValuesFactorization.PrincipalBlockDirections
import EValuesFactorization.LaurentLattice
import EValuesFactorization.LocalizedFactorial
import WideE.CartanToricLocus
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! A reductive faithful matrix group has a factorial principal open around the identity. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule Module WideE
open scoped Matrix TensorProduct

universe u

variable {k H : Type u} {ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "z" => center k g

private def diagonalTorusLaurentEquiv {W : Type*} [AddCommGroup W]
    {d : ι → W} {n : ℕ} (b : Basis (Fin n) ℤ (diagonalCharacterLattice d)) :
    diagonalWeightAlgebra k d ≃ₐ[k] LaurentLattice (Fin n) k :=
  (AddMonoidAlgebra.toMultiplicativeAlgEquiv
    (R := k) (k := k) (G := diagonalCharacterLattice d)).symm.trans
      (AddMonoidAlgebra.domCongr k k b.repr.toAddEquiv)

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The actual matrix group with a nontrivial semisimple part admits a principal
open isomorphic to affine space over its split torus. -/
theorem exists_reductiveFactorialBigCell (s : LieIdeal k g) [Nontrivial s] (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hK : IsKilling k s) (hCompl : IsCompl s z)
    (hNil : ∀ D ∈ z, IsNilpotent (hopfLieMatrix U.val D) → D = 0) :
    ∃ (P : (Matrix ι ι k)ˣ) (w : ι → ℤ) (r m n : ℕ),
      Nonempty (Localization.Away (blockLeadingDetProduct w (conjugateMatrixUnit P U).val)
        ≃ₐ[k] MvPolynomial (Fin m) (MvPolynomial (Fin n) (LaurentLattice (Fin r) k))) := by
  classical
  letI : IsKilling k s := hK
  letI := hopfCotangent_finiteDimensional k H
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  letI : FiniteDimensional k g := FiniteDimensional.of_surjective E.toLinearMap E.surjective
  letI : FiniteDimensional k s := FiniteDimensional.of_injective
    (s).toSubmodule.subtype Subtype.val_injective
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := k) (L := s)
  let C := LieSubalgebra.engel k x
  letI : C.IsCartanSubalgebra := hx
  letI : IsTriangularizable k C s := inferInstance
  let Φ := LieAlgebra.IsKilling.rootSystem C
  obtain ⟨B, e, f, ht⟩ := exists_principalSl2Triple (H := C)
  let h := principalCartanElement B
  have hr (α : C.root) : Φ.root α h ≠ 0 := by
    obtain ⟨m, hm, hα⟩ := principalCartanElement_root_height B α
    rw [hα]
    exact Int.cast_ne_zero.mpr (mul_ne_zero (by decide) hm)
  obtain ⟨l, m, P, d, π, hSurj, hπ, hLift, n, ⟨basis⟩⟩ :=
    exists_diagonalTorus_of_reductiveCartan U hΔ hε hGen hNil s hCompl C
  let Q := diagonalWeightAlgebra k d
  let QL : Q ≃ₐ[k] LaurentLattice (Fin n) k := diagonalTorusLaurentEquiv basis
  letI : IsDomain Q := Equiv.isDomain QL.toRingEquiv
  let V := conjugateMatrixUnit P U
  obtain ⟨hΔV, hεV⟩ := conjugateMatrixUnit_hopf P U hΔ hε
  have hGenV := conjugateMatrixUnit_generating P U hGen
  have hπV (i j : ι) (hij : i ≠ j) : π (V.val i j) = 0 := (hπ i j).trans (if_neg hij)
  have hZero (y : C) : cartanCenterDirection C y 0 = ((y : s) : g) := by simp [cartanCenterDirection]
  have hDiag : hopfLieMatrix V.val ((h : s) : g) =
      Matrix.diagonal (fun i => hopfLieMatrix V.val ((h : s) : g) i i) := by
    obtain ⟨a, ha⟩ := hLift h 0
    rw [hZero] at ha
    rw [← ha]
    exact hopfLieMatrix_lift_to_diagonal V.val π hπV a
  obtain ⟨w, _, _, _, xL, xR, hL, hR, hSpan⟩ :=
    exists_blockDirections_of_principalTriple V hΔV s hCompl ht
      (isSemisimple_ad_of_mem_isCartanSubalgebra (K := k) (H := C) h.property)
      _ hDiag π
      (fun y hy => by
        let b : C := ⟨y, (lie_regularCartan_eq_zero_iff_mem h hr y).mp hy⟩
        obtain ⟨a, ha⟩ := hLift b 0
        exact ⟨a, ha.trans (hZero b)⟩)
      (fun a => by simpa only [cartanCenterDirection, ZeroMemClass.coe_zero, zero_add] using hLift 0 a)
  obtain ⟨dL, dR, ⟨chart⟩⟩ := exists_actualBlockBigCell w V hΔV hεV hGenV π hSurj
    (fun i j h => hπV i j (fun e => h (congrArg w e))) xL xR hL hR hSpan
  let eL := MvPolynomial.mapAlgEquiv (Fin dL) QL
  let eR := MvPolynomial.mapAlgEquiv (Fin dR) eL
  exact ⟨P, w, n, dR, dL, ⟨chart.trans eR⟩⟩

set_option maxHeartbeats 700000 in
/-- Thus reductive stage geometry supplies an actual factorial localization, before
establishing the prime equations of its complement. -/
private theorem exists_factorialLocalization_of_nontrivial_reductiveLie
    (s : LieIdeal k g) [Nontrivial s] (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hK : IsKilling k s) (hCompl : IsCompl s z)
    (hNil : ∀ D ∈ z, IsNilpotent (hopfLieMatrix U.val D) → D = 0) :
    ∃ (a : H) (ha : a ≠ 0),
      letI := away_isDomain ha
      UniqueFactorizationMonoid (Localization.Away a) := by
  obtain ⟨P, w, r, m, n, ⟨e⟩⟩ := exists_reductiveFactorialBigCell s U hΔ hε hGen hK hCompl hNil
  let a := blockLeadingDetProduct w (conjugateMatrixUnit P U).val
  letI : UniqueFactorizationMonoid (LaurentLattice (Fin r) k) :=
    uniqueFactorizationMonoid_of_isLocalization (laurentMonomialDenominators (Fin r) k)
  have ha : a ≠ 0 := by
    intro ha
    have hzero := (IsLocalization.Away.algebraMap_isUnit a).map e.toRingHom
    rw [ha, map_zero, map_zero] at hzero
    exact not_isUnit_zero hzero
  letI := away_isDomain ha
  have hUfd : UniqueFactorizationMonoid (Localization.Away a) :=
    MulEquiv.uniqueFactorizationMonoid
      (α := MvPolynomial (Fin m) (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)))
      (β := Localization.Away a) e.symm.toMulEquiv inferInstance
  exact ⟨a, ha, hUfd⟩

set_option maxHeartbeats 1500000 in
/-- The coordinate ring is Laurent polynomial when the reductive Lie algebra
is central. In the nonabelian case the principal open is factorial. -/
theorem exists_factorialLocalization_of_reductiveLie (s : LieIdeal k g) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hK : IsKilling k s) (hCompl : IsCompl s z)
    (hNil : ∀ D ∈ z, IsNilpotent (hopfLieMatrix U.val D) → D = 0) :
    ∃ (a : H) (ha : a ≠ 0),
      letI := away_isDomain ha
      UniqueFactorizationMonoid (Localization.Away a) := by
  by_cases hs : Nontrivial s
  · letI := hs
    exact exists_factorialLocalization_of_nontrivial_reductiveLie s U hΔ hε hGen hK hCompl hNil
  letI : Subsingleton s := not_nontrivial_iff_subsingleton.mp hs
  have hBot : s = ⊥ := LieSubmodule.toSubmodule_injective (Submodule.subsingleton_iff_eq_bot.mp inferInstance)
  have hCenter : z = ⊤ := by simpa only [hBot, bot_sup_eq] using hCompl.sup_eq_top
  letI : IsKilling k s := hK
  letI : FiniteDimensional k s := FiniteDimensional.of_fintype_basis (Basis.empty s : Basis Empty k s)
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := k) (L := s)
  let C := LieSubalgebra.engel k x
  letI : C.IsCartanSubalgebra := hx
  obtain ⟨l, m, _, d, π, hSurj, _, hLift, n, ⟨basis⟩⟩ :=
    exists_diagonalTorus_of_reductiveCartan U hΔ hε hGen hNil s hCompl C
  have hInj : Injective π := by
    apply (RingHom.injective_iff_ker_eq_bot (π : H →ₐ[k] diagonalWeightAlgebra k d).toRingHom).mpr
    apply hopfInvariantIdeal_eq_bot (k := k)
    · intro a ha
      change π a = 0 at ha
      have h := DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp π) a
      rwa [AlgHom.comp_apply, show (π : H →ₐ[k] diagonalWeightAlgebra k d) a = 0 from ha, map_zero,
        eq_comm] at h
    · intro D a ha
      obtain ⟨E, hE⟩ := hLift (0 : C) ⟨D, hCenter.symm ▸ LieSubmodule.mem_top D⟩
      have hED : hopfInvariantDerivationsMap π E = D := by
        simpa only [cartanCenterDirection, ZeroMemClass.coe_zero, zero_add] using hE
      change π a = 0 at ha
      change π (D.val a) = 0
      rw [← hED, hopfInvariantDerivationsMap_commutes, ha, map_zero]
  let e := (AlgEquiv.ofBijective (π : H →ₐ[k] diagonalWeightAlgebra k d) ⟨hInj, hSurj⟩).trans
    (diagonalTorusLaurentEquiv (k := k) basis)
  letI : UniqueFactorizationMonoid (LaurentLattice (Fin n) k) :=
    uniqueFactorizationMonoid_of_isLocalization (laurentMonomialDenominators (Fin n) k)
  letI : UniqueFactorizationMonoid H := e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  letI := away_isDomain (one_ne_zero : (1 : H) ≠ 0)
  exact ⟨1, one_ne_zero, uniqueFactorizationMonoid_of_isLocalization (Submonoid.powers (1 : H))⟩

end

end EValuesFactorization
