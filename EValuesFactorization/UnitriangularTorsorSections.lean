import EValuesFactorization.UnitriangularLinearCoordinates
import WideE.HopfConnectedDomain
import WideE.ScalarHopfIdeal
import WideE.TorsorFiltration
import WideE.TorsorWeightDescent

/-! Every affine torsor under a unitriangular group admits a section.
Only additive quotients are needed in its triangular filtration. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped Matrix Polynomial TensorProduct BigOperators

universe u

section ScalarGroup

variable {k B S H : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H]
    [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]

private theorem scalarGroupTorsor_has_section (T : AffineHopfTorsor k B S H)
    (h : Function.Surjective (algebraMap k H)) : Nonempty (S →ₐ[B] B) := by
  have hTensor (z : S ⊗[k] H) : z = coactionCounit z ⊗ₜ[k] (1 : H) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, TensorProduct.add_tmul]
      exact congrArg₂ (· + ·) hx hy
    | tmul s a =>
      obtain ⟨c, rfl⟩ := h a
      have hc : Bialgebra.counitAlgHom k H (algebraMap k H c) = c := by simp
      change s ⊗ₜ[k] algebraMap k H c =
        (s * algebraMap k S (Bialgebra.counitAlgHom k H (algebraMap k H c))) ⊗ₜ[k] (1 : H)
      rw [hc, mul_comm s, ← Algebra.smul_def, TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one]
  have hFixed (s : S) : T.coaction s = s ⊗ₜ[k] (1 : H) := by
    simpa only [T.counital] using hTensor (T.coaction s)
  let e := AlgEquiv.ofBijective (Algebra.ofId B S)
    ⟨T.algebraMap_injective, fun s => T.exists_baseScalar_of_invariant s (hFixed s)⟩
  exact ⟨e.symm.toAlgHom⟩

end ScalarGroup

section AdditiveFiltration

variable {k B : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [Algebra k B]

attribute [local instance] additivePolynomialHopf

omit [CharZero k] [IsAlgClosed k] in
private theorem section_of_additiveKernelTorsor {S J : Type u} [CommRing S] [CommRing J]
    [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k J] (s : S)
    (U : let Q := B ⊗[k] Polynomial k
      let f := kernelScalarBaseMap (B := B) (Polynomial.aeval (R := k) s)
      letI : Algebra Q S := f.toRingHom.toAlgebra
      letI : IsScalarTower k Q S := IsScalarTower.of_algHom (f.restrictScalars k)
      AffineHopfTorsor k Q S J)
    (hJ : ∀ (S' : Type u) [CommRing S'] [Algebra k S'] [Algebra B S'] [IsScalarTower k B S'],
      AffineHopfTorsor k B S' J → Nonempty (S' →ₐ[B] B)) : Nonempty (S →ₐ[B] B) := by
  let Q := B ⊗[k] Polynomial k
  let f := kernelScalarBaseMap (B := B) (Polynomial.aeval (R := k) s)
  letI : Algebra Q S := f.toRingHom.toAlgebra
  letI : IsScalarTower k Q S := IsScalarTower.of_algHom (f.restrictScalars k)
  letI : IsScalarTower B Q S := IsScalarTower.of_algHom f
  let σ : Q →ₐ[B] B := Algebra.TensorProduct.lift (AlgHom.id B B)
    ((Algebra.ofId k B).comp (Polynomial.aeval (0 : k))) (fun _ _ => Commute.all _ _)
  letI : Algebra Q B := σ.toRingHom.toAlgebra
  letI : IsScalarTower k Q B := IsScalarTower.of_algHom (σ.restrictScalars k)
  letI : SMulCommClass Q k B := ⟨fun a c b => by
    simp only [Algebra.smul_def]
    rw [← mul_assoc, ← mul_assoc, mul_comm (algebraMap Q B a)]⟩
  let S' := B ⊗[Q] S
  letI : Algebra k S' := Algebra.TensorProduct.leftAlgebra
  letI : Algebra B S' := Algebra.TensorProduct.leftAlgebra
  letI : IsScalarTower k B S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨τ⟩ := hJ S' (U.overSection σ)
  exact ⟨sectionFromPullback σ τ⟩

set_option maxHeartbeats 1300000 in
private theorem unitriangularTorsor_has_section_of_count (d : ℕ) {S H : Type u}
    [CommRing S] [CommRing H] [HopfAlgebra k H]
    [Algebra k S] [Algebra B S] [IsScalarTower k B S]
    (T : AffineHopfTorsor k B S H) {n : ℕ} (M : Matrix (Fin n) (Fin n) H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (M i j) = ∑ l, M i l ⊗ₜ[k] M l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (M i j) = if i = j then 1 else 0)
    (hUpper : M.BlockTriangular id) (hDiag : ∀ i, M i i = 1)
    (hGen : Algebra.adjoin k (Set.range fun ij : Fin n × Fin n => M ij.1 ij.2) = ⊤)
    (hCount : matrixNonidentityEntryCount M ≤ d) : Nonempty (S →ₐ[B] B) := by
  induction d using Nat.strong_induction_on generalizing S H with
  | h d ih =>
    classical
    by_cases hM : M = 1
    · exact scalarGroupTorsor_has_section T (algebraMap_surjective_of_identity_generatingMatrix M hGen hM)
    letI : Algebra.FiniteType k H := T.group_finiteType
    letI : IsReduced H := hopfIsReduced_of_charZero k H
    letI : ConnectedSpace (PrimeSpectrum H) := unitriangular_connectedSpace M hΔ hε hUpper hDiag hGen
    letI : IsDomain H := hopfDomain_of_connected_reduced (k := k) (H := H)
    obtain ⟨i, j, hij, hx, hPrim⟩ := exists_upperTriangular_primitiveEntry M hΔ hUpper hDiag hM
    let x := M i j
    have hεx : Coalgebra.counit (R := k) x = 0 := (hε i j).trans (if_neg hij.ne)
    let I : Ideal H := Ideal.span {x}
    let hI : IsHopfIdeal k I := primitiveIdeal_isHopf x (by simpa only [add_comm] using hPrim) hεx
    let J := H ⧸ I
    letI : HopfAlgebra k J := hI.quotientHopf
    let π := hI.quotientBialgHom
    have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
    let g := additiveScalarMap x hεx hPrim
    have hgX : g Polynomial.X = x := additiveScalarMap_X x hεx hPrim
    have hker : RingHom.ker (π : H →ₐ[k] J).toRingHom = Ideal.span {g Polynomial.X} := by
      rw [hgX]
      exact Ideal.mk_ker
    have hFlat := additiveGroupQuotient_faithfullyFlat g
      (additiveGroupQuotient_injective g (hgX.symm ▸ hx))
    obtain ⟨s, _, U, _⟩ := T.exists_additiveKernelTorsor g hFlat π hπ hker
    have hkill : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton x))
    apply section_of_additiveKernelTorsor s U
    intro S' _ _ _ _ U'
    let f : H →ₐ[k] J := π
    let N := M.map f.toRingHom
    have hne : M i j ≠ (1 : Matrix (Fin n) (Fin n) H) i j := by
      rwa [Matrix.one_apply, if_neg hij.ne]
    have hDecrease : matrixNonidentityEntryCount N < d :=
      (matrixNonidentityEntryCount_map_lt M f.toRingHom i j hne (by
        rw [Matrix.one_apply, if_neg hij.ne]
        exact hkill)).trans_le hCount
    obtain ⟨hΔ', hε', hUpper'⟩ := upperTriangularGroupMatrix_map M π hΔ hε hUpper
    have hDiag' (i : Fin n) : N i i = 1 := by
      change f (M i i) = 1
      rw [hDiag, map_one]
    exact ih _ hDecrease U' N hΔ' hε' hUpper' hDiag' (generatingMatrix_map M f hπ hGen) le_rfl

/-- Every affine torsor under a group with generating unitriangular
coordinates has an algebraic section. -/
theorem unitriangularTorsor_has_section {S H : Type u} [CommRing S] [CommRing H]
    [HopfAlgebra k H] [Algebra k S] [Algebra B S] [IsScalarTower k B S]
    (T : AffineHopfTorsor k B S H) {n : ℕ} (P : UnitriangularHopfPresentation k H n) :
    Nonempty (S →ₐ[B] B) :=
  unitriangularTorsor_has_section_of_count (matrixNonidentityEntryCount P.matrix.val)
    T P.matrix.val P.comul P.counit P.upper P.diagonal P.generates le_rfl

end AdditiveFiltration

section Lifting

variable {k B Q S H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing B] [CommRing Q] [CommRing S] [CommRing H] [HopfAlgebra k H]
  [Algebra k B] [Algebra k Q] [Algebra k S] [Algebra B Q] [Algebra B S] [Algebra Q S]
  [IsScalarTower k B Q] [IsScalarTower k Q S] [IsScalarTower B Q S]

/-- A specified section of the base extends across an affine torsor under a
unitriangular group. -/
theorem exists_section_extension_unitriangular (σ : Q →ₐ[B] B)
    (T : AffineHopfTorsor k Q S H) {n : ℕ} (P : UnitriangularHopfPresentation k H n) :
    ∃ τ : S →ₐ[B] B, ∀ q : Q, τ (algebraMap Q S q) = σ q := by
  letI := σ.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom (σ.restrictScalars k)
  obtain ⟨t⟩ := unitriangularTorsor_has_section (T.overSection σ) P
  exact ⟨sectionFromPullback σ t, sectionFromPullback_algebraMap σ t⟩

end Lifting

end

end EValuesFactorization
