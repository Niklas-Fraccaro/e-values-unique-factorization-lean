import EValuesFactorization.ActualBruhatDecomposition
import EValuesFactorization.ActualBruhatBoundaryPrimes
import EValuesFactorization.OppositeBruhatCells
import EValuesFactorization.ReductiveBigCell

/-! Bruhat coverage for the literal reductive matrix groups obtained from the stages. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule Module WideE
open scoped Matrix TensorProduct

universe u

variable {k H : Type u} {ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "Points" => (H →ₐ[k] k)

set_option maxHeartbeats 3600000 in
/-- Finitely many opposite Bruhat cells cover the literal reductive group
with nontrivial semisimple part. Its principal big-cell boundary is the union
of those cells whose Weyl representatives have vanishing leading minors. -/
theorem exists_actualBruhatBoundary_of_reductiveLie
    (S : LieIdeal k g) [Nontrivial S] (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hK : IsKilling k S) (hCompl : IsCompl S (center k g))
    (hNil : ∀ D ∈ center k g, IsNilpotent (hopfLieMatrix U.val D) → D = 0) :
    letI : Group Points := hopfPointGroup
    ∃ (P : (Matrix ι ι k)ˣ) (w : ι → ℤ) (m : ℕ) (n : Fin m → Points),
      let V := conjugateMatrixUnit P U
      let h := conjugateMatrixUnit_hopf P U hΔ hε
      let B : Subgroup Points := blockTriangularPoints (k := k) w V h.1 h.2
      let B' : Subgroup Points :=
        blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) V h.1 h.2
      let a := blockLeadingDetProduct w V.val
      (∀ p : Points, ∃ i : Fin m, ∃ l ∈ B', ∃ r ∈ B, p = l * n i * r) ∧
      (∀ p : Points, p a = 0 ↔ ∃ i : Fin m, ∃ l ∈ B', ∃ r ∈ B, p = l * n i * r ∧ (n i) a = 0) ∧
      ∃ I : {i : Fin m // n i a = 0} → Ideal H,
        (∀ i, (I i).IsPrime ∧ ∀ x : H, x ∈ I i ↔ ∀ l ∈ B', ∀ r ∈ B, (l * n i.val * r) x = 0) ∧
        (Ideal.span ({a} : Set H)).radical = ⨅ i, I i := by
  classical
  letI : Group Points := hopfPointGroup
  letI : IsKilling k S := hK
  letI := hopfCotangent_finiteDimensional k H
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  letI : FiniteDimensional k g := FiniteDimensional.of_surjective E.toLinearMap E.surjective
  letI : FiniteDimensional k S := FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
  obtain ⟨a, ha⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := k) (L := S)
  let C := LieSubalgebra.engel k a
  letI : C.IsCartanSubalgebra := ha
  letI : IsTriangularizable k C S := inferInstance
  let Φ := LieAlgebra.IsKilling.rootSystem C
  obtain ⟨b, e, f, ht⟩ := exists_principalSl2Triple (H := C)
  let h := principalCartanElement b
  have hr (j : C.root) : Φ.root j h ≠ 0 := by
    obtain ⟨n, hn, hValue⟩ := principalCartanElement_root_height b j
    rw [hValue]
    exact Int.cast_ne_zero.mpr (mul_ne_zero (by decide) hn)
  obtain ⟨l, m, P, d, π, hπ, hd, hLift, n, ⟨basis⟩⟩ :=
    exists_diagonalTorus_of_reductiveCartan U hΔ hε hGen hNil S hCompl C
  let Q := diagonalWeightAlgebra k d
  let QL : Q ≃ₐ[k] LaurentLattice (Fin n) k :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv
      (R := k) (k := k) (G := diagonalCharacterLattice d)).symm.trans
        (AddMonoidAlgebra.domCongr k k basis.repr.toAddEquiv)
  letI : IsDomain Q := Equiv.isDomain QL.toRingEquiv
  let V := conjugateMatrixUnit P U
  let hV := conjugateMatrixUnit_hopf P U hΔ hε
  have hGenV := conjugateMatrixUnit_generating P U hGen
  have hTorus (i j : ι) (hij : i ≠ j) : π (V.val i j) = 0 := (hd i j).trans (if_neg hij)
  have hZero (z : C) : cartanCenterDirection C z 0 = ((z : S) : g) := by simp [cartanCenterDirection]
  have hCartan (z : C) :
      hopfLieMatrix V.val ((z : S) : g) =
        Matrix.diagonal (fun i => hopfLieMatrix V.val ((z : S) : g) i i) := by
    obtain ⟨d, hd⟩ := hLift z 0
    rw [hZero] at hd
    rw [← hd]
    exact hopfLieMatrix_lift_to_diagonal V.val π hTorus d
  obtain ⟨w, _, _, _, xL, xR, hWeight, hL, hR, hSpan⟩ :=
    exists_blockDirections_of_principalTriple_with_weights V hV.1 S hCompl ht
      (isSemisimple_ad_of_mem_isCartanSubalgebra (K := k) (H := C) h.property)
      _ (hCartan h) π
      (fun z hz => by
        let u : C := ⟨z, (lie_regularCartan_eq_zero_iff_mem h hr z).mp hz⟩
        obtain ⟨d, hd⟩ := hLift u 0
        exact ⟨d, hd.trans (hZero u)⟩)
      (fun z => by simpa only [cartanCenterDirection, ZeroMemClass.coe_zero, zero_add] using hLift 0 z)
  have hSplit (D : g) : ∃ d z, z ∈ center k g ∧ D = S.incl d + z := by
    have hD : D ∈ S ⊔ center k g := hCompl.sup_eq_top ▸ LieSubmodule.mem_top D
    obtain ⟨d, hd, z, hz, he⟩ := (LieSubmodule.mem_sup _ _ _).mp hD
    exact ⟨⟨d, hd⟩, z, hz, he.symm⟩
  let c := Module.finBasis k (HopfCotangent k H)
  obtain ⟨n₀, hn₀, hCells⟩ := exists_actualBruhatDoubleCoset c
    V hV.1 hV.2 hGenV S C b w hWeight (fun z => ⟨_, hCartan z⟩) hSplit π hπ hTorus xL xR hL hR hSpan
  have hOpp := exists_oppositeBruhatCell_of_upperCoverage c V hV.1 hV.2 hGenV S.incl b w hWeight n₀ hn₀ hCells
  obtain ⟨repr, _, hFinite⟩ :=
    exists_finite_representatives_for_oppositeCells c V hV.1 hV.2 hGenV S.incl b w hWeight n₀ hn₀ hOpp
  let W := Subgroup.closure (Set.range fun i : b.support => Φ.reflection_perm i.val)
  letI : Fintype C.root := Fintype.ofFinite _
  letI : Fintype W := Fintype.ofFinite _
  let e := Fintype.equivFin W
  let n₁ := repr ∘ e.symm
  let B : Subgroup Points := blockTriangularPoints (k := k) w V hV.1 hV.2
  let B' : Subgroup Points := blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) V hV.1 hV.2
  let d₀ := blockLeadingDetProduct w V.val
  have hCover (p : Points) : ∃ i : Fin (Fintype.card W), ∃ l ∈ B', ∃ r ∈ B, p = l * n₁ i * r := by
    obtain ⟨i, l, hl, r, hr, hEq⟩ := hFinite p
    refine ⟨e i, l, hl, r, hr, ?_⟩
    change p = l * repr (e.symm (e i)) * r
    rwa [e.symm_apply_apply]
  have hZero {l : Points} (hl : l ∈ B') (i : Fin (Fintype.card W)) {r : Points} (hr : r ∈ B) :
      (l * n₁ i * r) d₀ = 0 ↔ (n₁ i) d₀ = 0 := by
    simpa only [not_not] using not_congr
      (blockLeadingDetProduct_ne_zero_iff_oppositeBorel w V hV.1 hV.2 l (n₁ i) r hl hr)
  refine ⟨P, w, Fintype.card W, n₁, hCover, fun p => ?_, ?_⟩
  ·
    change p d₀ = 0 ↔ ∃ i : Fin (Fintype.card W), ∃ l ∈ B', ∃ r ∈ B, p = l * n₁ i * r ∧ (n₁ i) d₀ = 0
    constructor
    · intro hp
      obtain ⟨i, l, hl, r, hr, hEq⟩ := hCover p
      exact ⟨i, l, hl, r, hr, hEq, (hZero hl i hr).mp (hEq ▸ hp)⟩
    · rintro ⟨i, l, hl, r, hr, rfl, hi⟩
      exact (hZero hl i hr).mpr hi
  · exact exists_prime_family_of_actualBruhatBoundary w V hV.1 hV.2 hGenV π hπ
      (fun i j h => hTorus i j fun e => h (congrArg w e)) xL xR hL hR hSpan n₁ hCover

end

end EValuesFactorization
