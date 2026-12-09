import EValuesFactorization.DerivedAdjointSimpleFactors
import EValuesFactorization.HopfSubalgebraSup

/-! The simple adjoint factor coordinates generate the entire literal
derived adjoint coordinate algebra. -/

namespace EValuesFactorization.DerivedAdjointMatrixImage

noncomputable section

open LieAlgebra WideE
open scoped BigOperators Matrix

universe u v

variable {k H : Type u} {ι : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι] [Algebra.FiniteType k H] [IsAlgClosed k] [IsDomain H]
  [IsSemisimple k (derivedSeries k (hopfInvariantDerivations k H) 1)]

local notation "𝔰" => derivedSeries k (hopfInvariantDerivations k H) 1

omit [IsSemisimple k 𝔰] in
private theorem scalar_ext {a b : H} (h : ∀ p : H →ₐ[k] k, p a = p b) : a = b := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr hn)
  exact hp (by rw [map_sub, h, sub_self])

/-- Every ambient coefficient of the orbit of a vector in a simple
ideal belongs to that simple factor's literal coordinate algebra. -/
theorem linearCoefficient_mem_simpleFactorBase {η : Type*} [Fintype η] [DecidableEq η]
    (M : DerivedAdjointMatrixImage k H ι) (I : LieIdeal k 𝔰) (hI : IsAtom I)
    (b : Basis η k I) (ℓ : Module.Dual k 𝔰) (x : I) :
    M.linearCoefficient ℓ x.val ∈ M.simpleFactorBase I b := by
  let ψ : Module.Dual k I := ℓ.comp I.toSubmodule.subtype
  let a := ∑ i, algebraMap k H (ψ (b i)) *
    ∑ j, algebraMap k H (b.repr x j) * M.simpleFactorMatrix I b i j
  have ha : a ∈ M.simpleFactorBase I b := by
    change (∑ i, algebraMap k H (ψ (b i)) *
      ∑ j, algebraMap k H (b.repr x j) * M.simpleFactorMatrix I b i j) ∈ _
    exact (M.simpleFactorBase I b).sum_mem fun i _ =>
      (M.simpleFactorBase I b).mul_mem ((M.simpleFactorBase I b).algebraMap_mem _) <|
        (M.simpleFactorBase I b).sum_mem fun j _ =>
          (M.simpleFactorBase I b).mul_mem ((M.simpleFactorBase I b).algebraMap_mem _)
            (Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩))
  have he : a = M.linearCoefficient ℓ x.val := by
    apply scalar_ext (k := k)
    intro p
    let F : I →ₗ[k] I := M.simpleFactorAction I hI p
    have hEntry (i j : η) : p (M.simpleFactorMatrix I b i j) = b.repr (F (b j)) i := by
      have hMap : (M.simpleFactorMatrix I b).map p = LinearMap.toMatrix b b F :=
        M.simpleFactorMatrix_map I hI b p
      have h := congrArg (fun Z : Matrix η η k => Z i j) hMap
      simpa only [Matrix.map_apply, LinearMap.toMatrix_apply, Basis.coord_apply] using h
    have hRow (i : η) :
        p (∑ j, algebraMap k H (b.repr x j) * M.simpleFactorMatrix I b i j) = b.repr (F x) i := by
      simp only [map_sum, map_mul, AlgHom.commutes, hEntry]
      have h := congrArg ((b.coord i).comp F) (b.sum_repr x)
      simpa only [LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, Basis.coord_apply] using h
    calc
      p a = ψ (F x) := by
        change p (∑ i, algebraMap k H (ψ (b i)) *
          ∑ j, algebraMap k H (b.repr x j) * M.simpleFactorMatrix I b i j) = _
        simp only [map_sum, map_mul, AlgHom.commutes, hRow]
        have h := congrArg ψ (b.sum_repr (F x))
        simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h
      _ = ℓ (derivedLieRestriction (M.adjoint p) x.val) :=
        congrArg ℓ (M.simpleFactorAction_val I hI p x)
      _ = _ := (M.linearCoefficient_apply ℓ x.val p).symm
  exact he ▸ ha

omit [IsSemisimple k 𝔰] in
private def linearCoefficientMap (M : DerivedAdjointMatrixImage k H ι) (ℓ : Module.Dual k 𝔰) :
    𝔰 →ₗ[k] H where
  toFun := M.linearCoefficient ℓ
  map_add' x y := scalar_ext (k := k) fun p => by
    rw [map_add, M.linearCoefficient_apply, M.linearCoefficient_apply,
      M.linearCoefficient_apply, map_add, map_add]
  map_smul' t x := scalar_ext (k := k) fun p => by
    change p (M.linearCoefficient ℓ (t • x)) = p (t • M.linearCoefficient ℓ x)
    rw [M.linearCoefficient_apply, map_smul, map_smul, map_smul, M.linearCoefficient_apply]

private theorem linearCoefficient_mem_adjointFactorSup (M : DerivedAdjointMatrixImage k H ι)
    (d : {I : LieIdeal k 𝔰 // IsAtom I} → ℕ)
    (b : ∀ I : {I : LieIdeal k 𝔰 // IsAtom I}, Basis (Fin (d I)) k I.val)
    (ℓ : Module.Dual k 𝔰) (x : 𝔰) :
    M.linearCoefficient ℓ x ∈ ⨆ I : {I : LieIdeal k 𝔰 // IsAtom I}, M.simpleFactorBase I.val (b I) := by
  let S := {I : LieIdeal k 𝔰 // IsAtom I}
  let B : Subalgebra k H := ⨆ I : S, M.simpleFactorBase I.val (b I)
  let P : Submodule k 𝔰 := B.toSubmodule.comap (M.linearCoefficientMap ℓ)
  have hFactor (I : S) : I.val.toSubmodule ≤ P := by
    intro y hy
    change M.linearCoefficient ℓ y ∈ B
    exact (le_iSup (fun J : S => M.simpleFactorBase J.val (b J)) I)
      (M.linearCoefficient_mem_simpleFactorBase I.val I.property (b I) ℓ ⟨y, hy⟩)
  have hSup : (⨆ I : S, I.val) = (⊤ : LieIdeal k 𝔰) := by
    have hRange : Set.range (fun I : S => I.val) = {I : LieIdeal k 𝔰 | IsAtom I} := by
      ext I
      exact ⟨fun ⟨J, hJ⟩ => hJ ▸ J.property, fun hI => ⟨⟨I, hI⟩, rfl⟩⟩
    rw [← sSup_range, hRange, IsSemisimple.sSup_atoms_eq_top]
  have hSub : (⨆ I : S, I.val.toSubmodule) = (⊤ : Submodule k 𝔰) :=
    (LieSubmodule.iSup_toSubmodule (fun I : S => I.val)).symm.trans
      (congrArg LieSubmodule.toSubmodule hSup)
  have hTop : (⊤ : Submodule k 𝔰) ≤ P := hSub ▸ iSup_le hFactor
  exact hTop (show x ∈ (⊤ : Submodule k 𝔰) by trivial)

omit [IsSemisimple k 𝔰] in
private theorem linearCoefficient_basis_pair (M : DerivedAdjointMatrixImage k H ι) (i j : ι) :
    M.linearCoefficient (M.basis.coord i) (M.basis j) = M.matrix i j := by
  apply scalar_ext (k := k)
  intro p
  have h := congrArg (fun Z : Matrix ι ι k => Z i j) (M.matrix_apply p)
  rw [M.linearCoefficient_apply (M.basis.coord i) (M.basis j) p]
  exact (h.trans (LinearMap.toMatrix_apply M.basis M.basis (derivedLieRestriction (M.adjoint p)) i j)).symm

set_option maxHeartbeats 1400000 in
/-- The supremum of the actual simple-factor coordinate subalgebras is
the whole derived adjoint coordinate ring. -/
theorem simpleFactorBase_iSup (M : DerivedAdjointMatrixImage k H ι)
    (d : {I : LieIdeal k 𝔰 // IsAtom I} → ℕ)
    (b : ∀ I : {I : LieIdeal k 𝔰 // IsAtom I}, Basis (Fin (d I)) k I.val) :
    (⨆ I : {I : LieIdeal k 𝔰 // IsAtom I}, M.simpleFactorBase I.val (b I)) = M.base := by
  let S := {I : LieIdeal k 𝔰 // IsAtom I}
  let D (I : S) : Subalgebra k H := M.simpleFactorBase I.val (b I)
  let B : Subalgebra k H := ⨆ I : S, D I
  let hB : IsHopfSubalgebra B :=
    isHopfSubalgebra_iSup D (fun I => M.simpleFactorBase_isHopf I.val I.property (b I))
  have hPos (i j : ι) : M.matrix i j ∈ B := by
    rw [← M.linearCoefficient_basis_pair i j]
    exact M.linearCoefficient_mem_adjointFactorSup d b (M.basis.coord i) (M.basis j)
  change B = M.base
  have hLe : B ≤ M.base := iSup_le (fun I : S => M.simpleFactorBase_le I.val (b I))
  refine le_antisymm hLe ?_
  change Algebra.adjoin k
    (Set.range (fun ij : ι × ι => M.matrix ij.1 ij.2) ∪
      Set.range (fun ij : ι × ι => hopfAntipodeAlgHom k H (M.matrix ij.1 ij.2))) ≤ B
  apply Algebra.adjoin_le
  rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · exact hPos i j
  · exact hB.antipode ⟨M.matrix i j, hPos i j⟩

end
end EValuesFactorization.DerivedAdjointMatrixImage
