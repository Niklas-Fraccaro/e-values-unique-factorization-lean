import CandidateFaithfullyFlat
import Mathlib.RingTheory.Unramified.Basic
import WideE.AffineGroupRepresentation
import WideE.Horizontal
import WideE.TorsorRepresentationDescent
import WideE.TorsorWeightDescent

/-! Fundamental matrices on the lifted differential torsor in Proposition 8. -/

open scoped TensorProduct Matrix

namespace EValuesFactorization

open WideE StrictEUnit

section DerivationCompatibility

variable {k R S L : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing L]
  [Algebra k S] [Algebra k L] [Algebra R S] [Algebra.FormallyUnramified R S]

/-- Differential compatibility with a map out of an unramified algebra can
be checked downstairs. This applies to the coaction on the étale lift. -/
theorem differential_compatibility_of_unramified (f : S →+* L)
    (D : Derivation k S S) (d : Derivation k L L)
    (hbase : ∀ r : R, d (f (algebraMap R S r)) = f (D (algebraMap R S r)))
    (x : S) : d (f x) = f (D x) := by
  letI : Algebra S L := f.toAlgebra
  letI : Algebra R L := (f.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Δ : S →+ L := d.toLinearMap.toAddMonoidHom.comp f.toAddMonoidHom -
    f.toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom
  have hΔ (x y : S) : Δ (x * y) = f x * Δ y + f y * Δ x := by
    change d (f (x * y)) - f (D (x * y)) =
      f x * (d (f y) - f (D y)) + f y * (d (f x) - f (D x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, mul_sub, add_sub_add_comm]
  let E : Derivation R S L :=
    { Δ with
      map_smul' r y := by
        change Δ (r • y) = _
        rw [Algebra.smul_def, hΔ]
        change f (algebraMap R S r) * Δ y +
          f y * (d (f (algebraMap R S r)) - f (D (algebraMap R S r))) = f (algebraMap R S r) * Δ y
        rw [hbase, sub_self, mul_zero, add_zero]
      map_one_eq_zero' := by change d (f 1) - f (D 1) = 0; simp
      leibniz' := hΔ }
  have hZero : E x = 0 := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D R S x) 0,
      map_zero]
  exact sub_eq_zero.mp hZero

end DerivationCompatibility

section CoactionLift

variable {k R S H J : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing H] [CommRing J]
  [Algebra k R] [Algebra k S] [Algebra k H] [Algebra k J]
  [Algebra R S] [IsScalarTower k R S] [Algebra.FormallyUnramified R S]

/-- Equivariance of the lift and differentiality of the lower coaction imply
differentiality of the upper coaction. -/
theorem differential_coverCoaction_of_equivariant_unramified_lift
    (ρ : R →ₐ[k] R ⊗[k] H) (σ : S →ₐ[k] S ⊗[k] J) (j : H →ₐ[k] J)
    (δ : Derivation k R R) (D : Derivation k S S)
    (hExt : ∀ x, D (algebraMap R S x) = algebraMap R S (δ x))
    (hρ : ∀ x, tensorDerivation δ (ρ x) = ρ (δ x))
    (hEquiv : ∀ x, σ (algebraMap R S x) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R S) j (ρ x)) :
    ∀ x, tensorDerivation D (σ x) = σ (D x) := by
  let f := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R S) j
  have hTensor (z : R ⊗[k] H) : tensorDerivation D (f z) = f (tensorDerivation δ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x h => simp [f, hExt]
  apply differential_compatibility_of_unramified (R := R) σ.toRingHom D (tensorDerivation D)
  intro x
  change tensorDerivation D (σ (algebraMap R S x)) = σ (D (algebraMap R S x))
  rw [hExt, hEquiv, hEquiv]
  exact (hTensor (ρ x)).trans (congrArg f (hρ x))

end CoactionLift

section Evaluation

variable {k S L : Type*} [CommRing k] [CommRing S] [CommRing L]
  [Algebra k S] [Algebra k L]

/-- The selected differential point embeds the solution ring into its value
algebra once the latter is nonzero. In Proposition 8 this is the germ field. -/
theorem injective_differential_evaluation [Nontrivial L] (e : S →+* L)
    (D : Derivation k S S) (d : Derivation k L L) (he : ∀ x, d (e x) = e (D x))
    (hsimple : ∀ I : Ideal S, (∀ x ∈ I, D x ∈ I) → I ≠ ⊥ → I = ⊤) :
    Function.Injective e := by
  letI := e.toAlgebra
  exact differential_simple_algebraMap_injective D d he hsimple

end Evaluation

section Frame

variable {k R S H ι : Type*}
  [CommRing k] [CommRing R] [CommRing S] [CommRing H]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι]

local notation "iS" => (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H)
local notation "iH" => (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H)

/-- A right-equivariant solution frame for a differential affine torsor has
its logarithmic derivative over the base. -/
theorem exists_differentialMatrix_of_coverFrame (T : AffineHopfTorsor k R S H)
    (D : Derivation k S S) (hD : ∀ s, tensorDerivation D (T.coaction s) = T.coaction (D s))
    (U : (Matrix ι ι H)ˣ) (Y : (Matrix ι ι S)ˣ)
    (hY : Y.val.map T.coaction.toRingHom = Y.val.map (iS).toRingHom * U.val.map (iH).toRingHom) :
    ∃ A : Matrix ι ι R, Y.val.map D = A.map (algebraMap R S) * Y.val := by
  let d := tensorDerivation (H := H) D
  let ψ : Matrix ι ι S →* Matrix ι ι (S ⊗[k] H) := T.coaction.toRingHom.mapMatrix.toMonoidHom
  let l : Matrix ι ι S →* Matrix ι ι (S ⊗[k] H) := (iS).toRingHom.mapMatrix.toMonoidHom
  let r : Matrix ι ι H →* Matrix ι ι (S ⊗[k] H) := (iH).toRingHom.mapMatrix.toMonoidHom
  have hYunit : Units.map ψ Y = Units.map l Y * Units.map r U := Units.ext hY
  have hInvUnit : Units.map ψ Y⁻¹ = Units.map r U⁻¹ * Units.map l Y⁻¹ := by
    simpa only [map_inv, mul_inv_rev] using congrArg Inv.inv hYunit
  have hInv : (Y⁻¹).val.map T.coaction.toRingHom =
      (U⁻¹).val.map (iH).toRingHom * (Y⁻¹).val.map (iS).toRingHom :=
    congrArg Units.val hInvUnit
  have hYDer : (Y.val.map D).map T.coaction.toRingHom =
      (Y.val.map D).map (iS).toRingHom * U.val.map (iH).toRingHom := by
    have hComm : (Y.val.map D).map T.coaction.toRingHom =
        (Y.val.map T.coaction.toRingHom).map d := Matrix.ext fun _ _ => (hD _).symm
    have hLeft : (Y.val.map (iS).toRingHom).map d = (Y.val.map D).map (iS).toRingHom := by
      apply Matrix.ext
      intro i j
      exact tensorDerivation_tmul D (Y.val i j) (1 : H)
    have hRight : (U.val.map (iH).toRingHom).map d = 0 := by
      apply Matrix.ext
      intro i j
      change d ((1 : S) ⊗ₜ[k] U.val i j) = 0
      simp [d]
    rw [hComm, hY, matrix_deriv_mul, hLeft, hRight, Matrix.mul_zero, add_zero]
  let C := Y.val.map D * (Y⁻¹).val
  have hC : C.map T.coaction.toRingHom = C.map (iS).toRingHom := by
    dsimp only [C]
    rw [Matrix.map_mul, Matrix.map_mul, hYDer, hInv]
    have hu : U.val.map (iH).toRingHom * (U⁻¹).val.map (iH).toRingHom = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero (iH).toRingHom) (map_one (iH).toRingHom)]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U.val.map (iH).toRingHom), hu, Matrix.one_mul]
  have hScalar (i j : ι) : ∃ a : R, algebraMap R S a = C i j :=
    T.exists_baseScalar_of_invariant _ (congrArg (fun M : Matrix ι ι (S ⊗[k] H) => M i j) hC)
  choose A hA using hScalar
  refine ⟨(Matrix.of A), ?_⟩
  have hAMap : (Matrix.of A).map (algebraMap R S) = C := Matrix.ext hA
  rw [hAMap]
  simp only [C, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- The representation descent theorem provides the frame, and the invariant
logarithmic derivative supplies a base matrix for its differential equation. -/
theorem exists_fundamentalCoverFrame [IsDomain R] [IsPrincipalIdealRing R]
    (T : AffineHopfTorsor k R S H) (D : Derivation k S S)
    (hD : ∀ s, tensorDerivation D (T.coaction s) = T.coaction (D s))
    (U : (Matrix ι ι H)ˣ)
    (hU : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j) :
    ∃ (Y : (Matrix ι ι S)ˣ) (A : Matrix ι ι R),
      Y.val.map T.coaction.toRingHom = Y.val.map (iS).toRingHom * U.val.map (iH).toRingHom ∧
      Y.val.map D = A.map (algebraMap R S) * Y.val := by
  obtain ⟨g, hg⟩ := T.exists_equivariantRepresentationFrame U hU
  let ψ : Matrix ι ι S →* Matrix ι ι (S ⊗[k] H) := T.coaction.toRingHom.mapMatrix.toMonoidHom
  let l : Matrix ι ι S →* Matrix ι ι (S ⊗[k] H) := (iS).toRingHom.mapMatrix.toMonoidHom
  let r : Matrix ι ι H →* Matrix ι ι (S ⊗[k] H) := (iH).toRingHom.mapMatrix.toMonoidHom
  have hgUnit : Units.map ψ g = Units.map r U⁻¹ * Units.map l g := Units.ext hg
  have hYUnit : Units.map ψ g⁻¹ = Units.map l g⁻¹ * Units.map r U := by
    simpa only [map_inv, mul_inv_rev, inv_inv] using congrArg Inv.inv hgUnit
  have hY : (g⁻¹).val.map T.coaction.toRingHom =
    (g⁻¹).val.map (iS).toRingHom * U.val.map (iH).toRingHom := congrArg Units.val hYUnit
  obtain ⟨A, hA⟩ := exists_differentialMatrix_of_coverFrame T D hD U g⁻¹ hY
  exact ⟨g⁻¹, A, hY, hA⟩

/-- If the representation coefficients generate the group algebra, the entries
of the right-equivariant frame generate the torsor algebra over its base. -/
theorem coverFrame_entries_generate (T : AffineHopfTorsor k R S H)
    (U : (Matrix ι ι H)ˣ) (Y : (Matrix ι ι S)ˣ)
    (hU : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hY : Y.val.map T.coaction.toRingHom = Y.val.map (iS).toRingHom * U.val.map (iH).toRingHom) :
    Algebra.adjoin R (Set.range fun ij : ι × ι => Y.val ij.1 ij.2) = ⊤ := by
  let P := Algebra.adjoin R (Set.range fun ij : ι × ι => Y.val ij.1 ij.2)
  let f : S ⊗[R] P →ₐ[S] S ⊗[R] S := Algebra.TensorProduct.map (AlgHom.id S S) P.val
  let j := T.chart.symm.toAlgHom.comp f
  have hYMem (a b : ι) : T.coaction (Y.val a b) ∈ j.range := by
    refine j.mem_range.mpr ⟨(1 : S) ⊗ₜ[R] ⟨Y.val a b, Algebra.subset_adjoin ⟨(a, b), rfl⟩⟩, ?_⟩
    change T.chart.symm ((1 : S) ⊗ₜ[R] Y.val a b) = _
    rw [T.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul]
  have hMatrix : U.val.map (iH).toRingHom =
      (Y⁻¹).val.map (iS).toRingHom * Y.val.map T.coaction.toRingHom := by
    rw [hY, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ (map_zero (iS).toRingHom) (map_one (iS).toRingHom), Matrix.one_mul]
  have hGroupEntry (a b : ι) : (iH) (U.val a b) ∈ j.range := by
    change (U.val.map (iH).toRingHom) a b ∈ j.range
    rw [hMatrix, Matrix.mul_apply]
    exact Subalgebra.sum_mem _ fun l _ => j.range.mul_mem
      (j.range.algebraMap_mem ((Y⁻¹).val a l)) (hYMem l b)
  have hAdjoin : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) ≤
      (j.range.restrictScalars k).comap (iH) := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact hGroupEntry a b
  have hGroup (u : H) : (iH) u ∈ j.range := hAdjoin (by rw [hU]; exact Set.mem_univ u)
  have hSurj : Function.Surjective j := by
    intro z
    apply j.mem_range.mp
    induction z using TensorProduct.induction_on with
    | zero => exact j.range.zero_mem
    | add x y hx hy => exact j.range.add_mem hx hy
    | tmul s u =>
        have ht : (s ⊗ₜ[k] u) = algebraMap S (S ⊗[k] H) s * (iH) u := by
          change _ = (s ⊗ₜ[k] (1 : H)) * ((1 : S) ⊗ₜ[k] u)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [ht]
        exact j.range.mul_mem (j.range.algebraMap_mem s) (hGroup u)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨p, hp⟩ := hSurj (T.chart.symm z)
    exact ⟨p, T.chart.symm.injective hp⟩
  letI := T.faithfullyFlat
  have hLinear : (f.restrictScalars R).toLinearMap = P.val.toLinearMap.lTensor S :=
    TensorProduct.ext' fun _ _ => rfl
  have hPSurj : Function.Surjective P.val.toLinearMap :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S P.val.toLinearMap).mp
      (hLinear ▸ hf)
  apply top_unique
  intro s _
  obtain ⟨p, hp⟩ := hPSurj s
  exact hp ▸ p.property

end Frame

section Realization

variable {k R S H : Type*} [Field k] [CommRing R] [CommRing S] [CommRing H]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [HopfAlgebra k H]

/-- Over the Laurent base, represented here by a PID, the affine differential
torsor has a fundamental matrix whose entries generate its coordinate ring. -/
theorem exists_generatingDifferentialCoverFrame [IsDomain R] [IsPrincipalIdealRing R]
    (T : AffineHopfTorsor k R S H) (D : Derivation k S S)
    (hD : ∀ s, tensorDerivation D (T.coaction s) = T.coaction (D s)) :
    ∃ (n : ℕ) (Y : (Matrix (Fin n) (Fin n) S)ˣ) (A : Matrix (Fin n) (Fin n) R),
      Y.val.map D = A.map (algebraMap R S) * Y.val ∧
      Algebra.adjoin R (Set.range fun ij : Fin n × Fin n => Y.val ij.1 ij.2) = ⊤ := by
  letI := T.group_finiteType
  obtain ⟨n, U, hU, _, hGen⟩ := exists_generatingHopfMatrix k H
  obtain ⟨Y, A, hY, hEq⟩ := exists_fundamentalCoverFrame T D hD U hU
  exact ⟨n, Y, A, hEq, coverFrame_entries_generate T U Y hGen hY⟩

variable {L ι : Type*} [Field L] [Algebra k L] [Algebra R L]
  [Fintype ι] [DecidableEq ι]

omit [Algebra k R] [IsScalarTower k R S] in
/-- Once a differential germ point has been chosen, the torsor ring is the
actual algebra of the evaluated fundamental matrix and inverse determinant. -/
theorem realize_differentialCoverFrame (e : S →ₐ[R] L)
    (D : Derivation k S S) (d : Derivation k L L) (he : ∀ x, d (e x) = e (D x))
    (hsimple : ∀ I : Ideal S, (∀ x ∈ I, D x ∈ I) → I ≠ ⊥ → I = ⊤)
    (Y : (Matrix ι ι S)ˣ) (A : Matrix ι ι R)
    (hY : Y.val.map D = A.map (algebraMap R S) * Y.val)
    (hGen : Algebra.adjoin R (Set.range fun ij : ι × ι => Y.val ij.1 ij.2) = ⊤) :
    let Z := Y.val.map e.toRingHom
    Z.map d = A.map (algebraMap R L) * Z ∧
      ∃ F : S ≃ₐ[R] matrixGeneratedAlgebra (B := R) Z, ∀ s, (F s : L) = e s := by
  let Z := Y.val.map e.toRingHom
  have hEq : Z.map d = A.map (algebraMap R L) * Z := by
    have hComm : Z.map d = (Y.val.map D).map e.toRingHom := Matrix.ext fun _ _ => he _
    have hBase : (A.map (algebraMap R S)).map e.toRingHom = A.map (algebraMap R L) :=
      Matrix.ext fun _ _ => e.commutes _
    rw [hComm, hY, Matrix.map_mul, hBase]
  have hEntry : matrixEntryAlgebra (B := R) Z = e.range := by
    unfold matrixEntryAlgebra
    rw [show (Set.range fun ij : ι × ι => Z ij.1 ij.2) =
      e '' (Set.range fun ij : ι × ι => Y.val ij.1 ij.2) from by
        ext t
        constructor
        · rintro ⟨ij, rfl⟩
          exact ⟨Y.val ij.1 ij.2, ⟨ij, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨ij, rfl⟩, rfl⟩
          exact ⟨ij, rfl⟩]
    rw [Algebra.adjoin_image, hGen, Algebra.map_top]
  have hMul : (Y⁻¹).val.map e.toRingHom * Z = 1 := by
    dsimp only [Z]
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero e.toRingHom) (map_one e.toRingHom)]
  have hDet : ((Y⁻¹).val.map e.toRingHom).det * Z.det = 1 := by
    rw [← Matrix.det_mul, hMul, Matrix.det_one]
  have hDetNZ : Z.det ≠ 0 := fun hz => by rw [hz, mul_zero] at hDet; exact zero_ne_one hDet
  have hInverse : e (Y⁻¹).val.det = Z.det⁻¹ := by
    apply mul_right_cancel₀ hDetNZ
    rw [inv_mul_cancel₀ hDetNZ]
    exact (congrArg (fun c => c * Z.det) (e.toRingHom.map_det (Y⁻¹).val)).trans hDet
  have hImage : e.range = matrixGeneratedAlgebra (B := R) Z := by
    apply le_antisymm
    · rw [← hEntry]
      exact matrixEntryAlgebra_le Z
    · apply Algebra.adjoin_le
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact e.mem_range.mpr ⟨(Y⁻¹).val.det, hInverse⟩
      · exact hEntry ▸ Algebra.subset_adjoin hx
  let F := (AlgEquiv.ofInjective e (injective_differential_evaluation e.toRingHom D d he hsimple)).trans
    (Subalgebra.equivOfEq _ _ hImage)
  exact ⟨hEq, F, fun _ => rfl⟩

end Realization

end EValuesFactorization
