import WideE.PrincipalCartanCentralizer

/-! The signs in a principal grading supply triangular tangents in the faithful representation. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra Module WideE
open scoped Matrix TensorProduct

universe u

variable {k H Q : Type u} {ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing Q] [HopfAlgebra k Q] [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "v" => HopfLieVector k H k

private theorem matrix_entry_zero_of_weight_ne (w : ι → ℤ) (X : Matrix ι ι k) (n : ℤ)
    (h : ⁅Matrix.diagonal (fun i => (w i : k)), X⁆ = (n : k) • X)
    (i j : ι) (hw : w i - w j ≠ n) : X i j = 0 := by
  have hv := congrArg (fun M : Matrix ι ι k => M i j) h
  change (Matrix.diagonal (fun i => (w i : k)) * X -
    X * Matrix.diagonal (fun i => (w i : k))) i j = ((n : k) • X) i j at hv
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    mul_comm (X i j), ← sub_mul, ← Int.cast_sub] at hv
  exact (mul_eq_mul_right_iff.mp hv).resolve_left (fun he => hw (Int.cast_injective he))

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A diagonal matrix of an sl₂ Cartan direction has integral weights in
the faithful representation. -/
theorem integralRepresentationWeights (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (S : LieIdeal k g) {h e f : S} (t : IsSl2Triple h e f)
    (s : ι → k) (hDiag : hopfLieMatrix U.val (h : g) = Matrix.diagonal s) :
    ∃ w : ι → ℤ, ∀ i, s i = w i := by
  classical
  let T : Matrix ι ι k ≃ₐ[k] End k (ι → k) := Matrix.toLinAlgEquiv'
  let ρ := (T.toLieEquiv.toLieHom.comp (hopfLieMatrixHom U.val hΔ)).comp S.incl
  letI := LieRingModule.compLieHom (ι → k) ρ
  letI := LieModule.compLieHom (ι → k) ρ
  have hInt (i : ι) : ∃ n : ℤ, s i = n := by
    have hn : (Pi.single i (1 : k) : ι → k) ≠ 0 :=
      fun hz => (one_ne_zero : (1 : k) ≠ 0) (by simpa using congrFun hz i)
    apply exists_int_of_sl2Cartan_eigenvector t hn
    change T (hopfLieMatrix U.val (h : g)) (Pi.single i (1 : k)) = s i • Pi.single i (1 : k)
    rw [hDiag]
    change Matrix.diagonal s *ᵥ Pi.single i (1 : k) = _
    exact (Matrix.diagonal_mulVec_single s i 1).trans (Pi.single_smul' i (s i) 1)
  exact ⟨fun i => (hInt i).choose, fun i => (hInt i).choose_spec⟩

private theorem lieWeightMatrix (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (S : LieIdeal k g) (h x : S) (a : ℤ) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (h : g) = Matrix.diagonal (fun i => (w i : k)))
    (hx : ⁅h, x⁆ = (a : k) • x) :
    let M := hopfCotangentMatrix U.val ((hopfLieVectorInvariantDerivations (k := k) (H := H)).symm x.val)
    ⁅Matrix.diagonal (fun j => (w j : k)), M⁆ = (a : k) • M := by
  have hM := congrArg ((hopfLieMatrixHom U.val hΔ).comp S.incl) hx
  rw [LieHom.map_lie, LieHom.map_smul] at hM
  change ⁅hopfLieMatrix U.val h.val, hopfLieMatrix U.val x.val⁆ =
    (a : k) • hopfLieMatrix U.val x.val at hM
  simp only [← hopfLieMatrix_invariantDerivations, LinearEquiv.apply_symm_apply, ← hDiag, hM]

private theorem pullback_invariantDerivation (π : H →ₐc[k] Q) (z : hopfInvariantDerivations k Q) :
    hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π)
        ((hopfLieVectorInvariantDerivations (k := k) (H := Q)).symm z) =
      (hopfLieVectorInvariantDerivations (k := k) (H := H)).symm (hopfInvariantDerivationsMap π z) := by
  apply LinearMap.ext
  intro a
  obtain ⟨u, rfl⟩ := hopfCotangentProjection_surjective k H a
  rw [hopfLiePullback_projection, ← hopfLieVectorInvariantDerivations_counit,
    ← hopfLieVectorInvariantDerivations_counit, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, hopfInvariantDerivationsMap_counit]
  rfl

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Extract the strict triangular directions and their spanning property from a principal triple.
The torus must contain the degree-zero part, including the center. -/
theorem exists_blockDirections_of_principalTriple_with_weights (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (S : LieIdeal k g) (hC : IsCompl S (center k g))
    {h e f : S} (t : IsSl2Triple h e f) (hS : Module.End.IsSemisimple (ad k S h))
    (s : ι → k) (hDiag : hopfLieMatrix U.val (h : g) = Matrix.diagonal s)
    (π : H →ₐc[k] Q)
    (hLiftZero : ∀ x : S, ⁅h, x⁆ = 0 → ∃ z : hopfInvariantDerivations k Q,
      hopfInvariantDerivationsMap π z = (x : g))
    (hLiftCenter : ∀ x : center k g, ∃ z : hopfInvariantDerivations k Q,
      hopfInvariantDerivationsMap π z = (x : g)) :
    ∃ (w : ι → ℤ) (n : ℕ) (Ipos Ineg : Finset (Fin n))
      (xL : Ipos → v) (xR : Ineg → v),
      hopfLieMatrix U.val (h : g) = Matrix.diagonal (fun i => (w i : k)) ∧
      (∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0) ∧
      (∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0) ∧
      Surjective (fun z : (HopfLieVector k Q k) × (Ipos → k) × (Ineg → k) =>
        (∑ r, z.2.1 r • xL r) +
          hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
          ∑ r, z.2.2 r • xR r) := by
  classical
  letI := hopfCotangent_finiteDimensional k H
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  letI : FiniteDimensional k g := FiniteDimensional.of_surjective E.toLinearMap E.surjective
  letI : FiniteDimensional k S := FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
  obtain ⟨w, hw⟩ := integralRepresentationWeights U hΔ S t s hDiag
  have hW : hopfLieMatrix U.val (h : g) = Matrix.diagonal (fun i => (w i : k)) :=
    hDiag.trans (congrArg Matrix.diagonal (funext hw))
  obtain ⟨B, d, hd⟩ := exists_eigenbasis_of_isSemisimple (ad k S h) hS
  have hIntB (i : Fin (finrank k S)) : ∃ n : ℤ, d i = n :=
    exists_int_of_sl2Cartan_eigenvector t (B.ne_zero i) (hd i)
  choose a ha using hIntB
  let Ipos := Finset.univ.filter fun i => 0 < a i
  let Ineg := Finset.univ.filter fun i => a i < 0
  let y (i : Fin (finrank k S)) : v := E.symm ((B i : S) : g)
  let xL (i : Ipos) := y i.val
  let xR (i : Ineg) := y i.val
  have hBracket (i : Fin (finrank k S)) :
      ⁅Matrix.diagonal (fun j => (w j : k)), hopfCotangentMatrix U.val (y i)⁆ =
        (a i : k) • hopfCotangentMatrix U.val (y i) := by
    exact lieWeightMatrix U hΔ S h (B i) (a i) w hW ((hd i).trans (by rw [ha]))
  refine ⟨w, _, Ipos, Ineg, xL, xR, hW, ?_, ?_, ?_⟩
  · intro r i j hij
    have hr : 0 < a r.val := (Finset.mem_filter.mp r.prop).2
    exact matrix_entry_zero_of_weight_ne w _ _ (hBracket r.val) i j (by omega)
  · intro r i j hij
    have hr : a r.val < 0 := (Finset.mem_filter.mp r.prop).2
    exact matrix_entry_zero_of_weight_ne w _ _ (hBracket r.val) i j (by omega)
  let p := hopfLiePullback (A := k) (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π)
  let G : ((Ipos ⊕ Ineg) → k) →ₗ[k] v := ∑ j,
    (LinearMap.toSpanSingleton k v (Sum.elim xL xR j)).comp (LinearMap.proj j)
  have hG (c : (Ipos ⊕ Ineg) → k) : G c = ∑ j, c j • Sum.elim xL xR j := by
    simp only [G, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.toSpanSingleton_apply]
  let F := p.coprod G
  have hLift (b : g) (hb : ∃ z : hopfInvariantDerivations k Q, hopfInvariantDerivationsMap π z = b) :
      E.symm b ∈ LinearMap.range F := by
    obtain ⟨z, rfl⟩ := hb
    exact ⟨((hopfLieVectorInvariantDerivations (k := k) (H := Q)).symm z, 0), by
      rw [LinearMap.coprod_apply, map_zero, add_zero]
      exact pullback_invariantDerivation π z⟩
  have hGMem (j : Ipos ⊕ Ineg) : Sum.elim xL xR j ∈ LinearMap.range F := by
    refine ⟨(0, Pi.single j (1 : k)), ?_⟩
    rw [LinearMap.coprod_apply, map_zero, zero_add, hG]
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_apply]
    · intro i _ hi
      simp [Pi.single_apply, hi, Ne.symm hi]
    · exact fun h => (h (Finset.mem_univ j)).elim
  have hAll (i : Fin (finrank k S)) : y i ∈ LinearMap.range F := by
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · exact hGMem (Sum.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    · apply hLift
      apply hLiftZero
      exact (hd i).trans (by rw [ha i, hi, Int.cast_zero, zero_smul])
    · exact hGMem (Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  intro x
  have hx : E x ∈ S ⊔ center k g := hC.sup_eq_top ▸ LieSubmodule.mem_top (E x)
  obtain ⟨b, hb, z, hz, hSum⟩ := (LieSubmodule.mem_sup _ _ _).mp hx
  have hb' : E.symm b ∈ LinearMap.range F := by
    let b' : S := ⟨b, hb⟩
    let G' : S →ₗ[k] v := E.symm.toLinearMap.comp S.toSubmodule.subtype
    change G' b' ∈ LinearMap.range F
    have hSum' := congrArg G' (B.sum_repr b')
    simp only [map_sum, map_smul] at hSum'
    rw [← hSum']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hAll i)
  have hz' : E.symm z ∈ LinearMap.range F := hLift z (hLiftCenter ⟨z, hz⟩)
  have hx' : x ∈ LinearMap.range F := by
    rw [← E.symm_apply_apply x, ← hSum, map_add]
    exact Submodule.add_mem _ hb' hz'
  obtain ⟨⟨t, c⟩, hc⟩ := hx'
  refine ⟨(t, c ∘ Sum.inl, c ∘ Sum.inr), ?_⟩
  simpa only [F, LinearMap.coprod_apply, hG, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, add_left_comm, add_assoc, Function.comp_apply] using hc

/-- The strict triangular tangent families together with the middle subgroup
span the ambient Lie algebra. -/
theorem exists_blockDirections_of_principalTriple (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (S : LieIdeal k g) (hC : IsCompl S (center k g))
    {h e f : S} (t : IsSl2Triple h e f) (hS : Module.End.IsSemisimple (ad k S h))
    (s : ι → k) (hDiag : hopfLieMatrix U.val (h : g) = Matrix.diagonal s)
    (π : H →ₐc[k] Q)
    (hLiftZero : ∀ x : S, ⁅h, x⁆ = 0 → ∃ z : hopfInvariantDerivations k Q,
      hopfInvariantDerivationsMap π z = (x : g))
    (hLiftCenter : ∀ x : center k g, ∃ z : hopfInvariantDerivations k Q,
      hopfInvariantDerivationsMap π z = (x : g)) :
    ∃ (w : ι → ℤ) (n : ℕ) (Ipos Ineg : Finset (Fin n))
      (xL : Ipos → v) (xR : Ineg → v),
      (∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0) ∧
      (∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0) ∧
      Surjective (fun z : (HopfLieVector k Q k) × (Ipos → k) × (Ineg → k) =>
        (∑ r, z.2.1 r • xL r) +
          hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
          ∑ r, z.2.2 r • xR r) := by
  obtain ⟨w, n, Ipos, Ineg, xL, xR, _, hL, hR, hSpan⟩ :=
    exists_blockDirections_of_principalTriple_with_weights U hΔ S hC t hS s hDiag π hLiftZero hLiftCenter
  exact ⟨w, n, Ipos, Ineg, xL, xR, hL, hR, hSpan⟩

end

end EValuesFactorization
