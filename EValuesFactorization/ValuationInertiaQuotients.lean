import EValuesFactorization.ClosedNormalGeneration
import EValuesFactorization.ValuationComapLocal
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Valuation.RamificationGroup

/-! Closed normal generation by inertia and its finite Galois restrictions. -/

namespace EValuesFactorization

noncomputable section

open scoped Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Restriction to a normal intermediate field takes the stabilizer of a
valuation subring into the stabilizer of the restricted valuation subring. -/
theorem map_valuationDecomposition_restrict_le_of_tower (W : ValuationSubring L)
    (F : Type*) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F] :
    (W.decompositionSubgroup K).map (AlgEquiv.restrictNormalHom (K₁ := L) F) ≤
      (W.comap (algebraMap F L)).decompositionSubgroup K := by
  rintro _ ⟨σ, hσ, rfl⟩
  let U := W.comap (algebraMap F L)
  let f := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F
  have hW : σ • W = W := hσ
  change f σ • U = U
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change algebraMap F L ((f σ)⁻¹ x) ∈ W ↔ algebraMap F L x ∈ W
  rw [← map_inv f σ]
  change algebraMap F L ((σ⁻¹).restrictNormal F x) ∈ W ↔ algebraMap F L x ∈ W
  rw [(σ⁻¹).restrictNormal_commutes F x]
  change σ⁻¹ • (algebraMap F L x) ∈ W ↔ algebraMap F L x ∈ W
  exact ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.symm.trans (by rw [hW])

theorem map_valuationDecomposition_restrict_le (W : ValuationSubring L)
    (F : IntermediateField K L) [Normal K F] :
    (W.decompositionSubgroup K).map (AlgEquiv.restrictNormalHom (K₁ := L) F) ≤
      (W.comap (algebraMap F L)).decompositionSubgroup K :=
  map_valuationDecomposition_restrict_le_of_tower W F

/-- Inertia embedded into the whole Galois group through the decomposition group. -/
def valuationInertia (W : ValuationSubring L) : Subgroup (L ≃ₐ[K] L) :=
  (W.inertiaSubgroup K).map (W.decompositionSubgroup K).subtype

set_option maxHeartbeats 850000 in
/-- The image of inertia is contained in the inertia group of the restricted
valuation. This holds for every normal intermediate field. -/
theorem map_valuationInertia_restrict_le_of_tower (W : ValuationSubring L)
    (F : Type*) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F] :
    (valuationInertia (K := K) W).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) ≤
      valuationInertia (K := K) (W.comap (algebraMap F L)) := by
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  let U := W.comap (algebraMap F L)
  let f := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F
  let τ : U.decompositionSubgroup K :=
    ⟨f g.val, map_valuationDecomposition_restrict_le_of_tower W F ⟨g.val, g.property, rfl⟩⟩
  let i := valuationComapHom W (algebraMap F L)
  letI : IsLocalHom i := isLocalHom_valuationComapHom W (algebraMap F L)
  refine ⟨τ, ?_, rfl⟩
  change MulSemiringAction.toRingAut (U.decompositionSubgroup K) (IsLocalRing.ResidueField U) τ = 1
  apply RingEquiv.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply (IsLocalRing.ResidueField.map i).injective
  change IsLocalRing.ResidueField.map i (IsLocalRing.residue U (τ • a)) =
    IsLocalRing.ResidueField.map i (IsLocalRing.residue U a)
  rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
  have he : i (τ • a) = g • i a := by
    apply Subtype.ext
    change algebraMap F L ((g.val.restrictNormal F) (a : F)) = g.val (algebraMap F L (a : F))
    exact g.val.restrictNormal_commutes F (a : F)
  rw [he]
  change (MulSemiringAction.toRingAut (W.decompositionSubgroup K) (IsLocalRing.ResidueField W) g)
      (IsLocalRing.residue W (i a)) = _
  have hAct : MulSemiringAction.toRingAut (W.decompositionSubgroup K) (IsLocalRing.ResidueField W) g = 1 := hg
  rw [hAct]
  rfl

theorem map_valuationInertia_restrict_le (W : ValuationSubring L)
    (F : IntermediateField K L) [Normal K F] :
    (valuationInertia (K := K) W).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) ≤
      valuationInertia (K := K) (W.comap (algebraMap F L)) :=
  map_valuationInertia_restrict_le_of_tower W F

set_option maxHeartbeats 1050000 in
/-- Inertia in an algebraic Galois extension is detected by its restrictions
to all finite Galois subextensions. -/
theorem valuationInertia_eq_iInf_finiteRestrictions [IsGalois K L] (W : ValuationSubring L) :
    valuationInertia (K := K) W =
      ⨅ F : FiniteGaloisIntermediateField K L,
        (valuationInertia (K := K) (W.comap (algebraMap F L))).comap
          (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F.toIntermediateField) := by
  apply le_antisymm
  · refine le_iInf fun F σ hσ => ?_
    exact map_valuationInertia_restrict_le W F.toIntermediateField ⟨σ, hσ, rfl⟩
  · intro σ hσ
    rw [Subgroup.mem_iInf] at hσ
    have hPres (g : L ≃ₐ[K] L)
        (hg : ∀ F : FiniteGaloisIntermediateField K L,
          g.restrictNormal F.toIntermediateField ∈ valuationInertia (K := K) (W.comap (algebraMap F L)))
        (x : L) (hx : x ∈ W) : g x ∈ W := by
      let F := FiniteGaloisIntermediateField.adjoin K ({x} : Set L)
      let a : F := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {x} (by simp)⟩
      let U := W.comap (algebraMap F L)
      obtain ⟨τ, _, hτ⟩ := hg F
      let b : U := ⟨a, hx⟩
      have hb : τ.val a ∈ U := (τ • b).property
      change algebraMap F L (τ.val a) ∈ W at hb
      change τ.val = g.restrictNormal F.toIntermediateField at hτ
      rw [hτ, g.restrictNormal_commutes] at hb
      exact hb
    have hσInv (F : FiniteGaloisIntermediateField K L) :
        (σ⁻¹).restrictNormal F.toIntermediateField ∈ valuationInertia (K := K) (W.comap (algebraMap F L)) := by
      let I := (valuationInertia (K := K) (W.comap (algebraMap F L))).comap
        (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F.toIntermediateField)
      exact I.inv_mem (hσ F)
    have hd : σ ∈ W.decompositionSubgroup K := by
      change σ • W = W
      ext x
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      change σ⁻¹ x ∈ W ↔ x ∈ W
      refine ⟨fun h => ?_, hPres σ⁻¹ hσInv x⟩
      have hm := hPres σ hσ (σ⁻¹ x) h
      change σ (σ.symm x) ∈ W at hm
      rwa [σ.apply_symm_apply] at hm
    let g : W.decompositionSubgroup K := ⟨σ, hd⟩
    refine ⟨g, ?_, rfl⟩
    change MulSemiringAction.toRingAut (W.decompositionSubgroup K) (IsLocalRing.ResidueField W) g = 1
    apply RingEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    let F := FiniteGaloisIntermediateField.adjoin K ({(x : L)} : Set L)
    let a : F := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {(x : L)} (by simp)⟩
    let U := W.comap (algebraMap F L)
    let b : U := ⟨a, x.property⟩
    obtain ⟨τ, hτ, hτg⟩ := hσ F
    let i := valuationComapHom W (algebraMap F L)
    letI : IsLocalHom i := isLocalHom_valuationComapHom W (algebraMap F L)
    have hAct : MulSemiringAction.toRingAut (U.decompositionSubgroup K) (IsLocalRing.ResidueField U) τ = 1 := hτ
    have hResidue : IsLocalRing.residue U (τ • b) = IsLocalRing.residue U b :=
      DFunLike.congr_fun hAct (IsLocalRing.residue U b)
    have hAction : i (τ • b) = g • x := by
      apply Subtype.ext
      change algebraMap F L (τ.val a) = σ (x : L)
      change τ.val = σ.restrictNormal F.toIntermediateField at hτg
      rw [hτg, σ.restrictNormal_commutes]
      rfl
    have hRes := congrArg (IsLocalRing.ResidueField.map i) hResidue
    rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue, hAction] at hRes
    exact hRes

/-- The transition homomorphism in the finite Galois restriction system. -/
def finiteValuationRestriction {F G : FiniteGaloisIntermediateField K L} (h : F ≤ G) :
    (G ≃ₐ[K] G) →* (F ≃ₐ[K] F) :=
  letI : Algebra F G := (Subsemiring.inclusion h).toAlgebra
  letI : IsScalarTower K F G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  AlgEquiv.restrictNormalHom F

private theorem finiteValuationRestriction_comp {F G : FiniteGaloisIntermediateField K L}
    (h : F ≤ G) (σ : L ≃ₐ[K] L) :
    finiteValuationRestriction h (AlgEquiv.restrictNormalHom G σ) = AlgEquiv.restrictNormalHom F σ := by
  letI : Algebra F G := (Subsemiring.inclusion h).toAlgebra
  letI : IsScalarTower K F G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower F G L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply F G σ).symm

private theorem finiteValuationRestriction_map_le (W : ValuationSubring L)
    {F G : FiniteGaloisIntermediateField K L} (h : F ≤ G) :
    (valuationInertia (K := K) (W.comap (algebraMap G L))).map (finiteValuationRestriction h) ≤
      valuationInertia (K := K) (W.comap (algebraMap F L)) := by
  letI : Algebra F G := (Subsemiring.inclusion h).toAlgebra
  letI : IsScalarTower K F G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower F G L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he : (W.comap (algebraMap G L)).comap (algebraMap F G) = W.comap (algebraMap F L) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  rw [← he]
  exact map_valuationInertia_restrict_le_of_tower (W.comap (algebraMap G L)) F

set_option maxHeartbeats 1300000 in
/-- Surjectivity of the finite inertia transitions implies that the absolute
inertia group maps onto inertia in each finite Galois intermediate field. -/
theorem map_valuationInertia_restrict_eq_of_finiteSurjectivity [IsGalois K L]
    (W : ValuationSubring L)
    (hSurj : ∀ {F G : FiniteGaloisIntermediateField K L} (h : F ≤ G),
      (valuationInertia (K := K) (W.comap (algebraMap G L))).map (finiteValuationRestriction h) =
        valuationInertia (K := K) (W.comap (algebraMap F L)))
    (F : FiniteGaloisIntermediateField K L) :
    (valuationInertia (K := K) W).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) =
      valuationInertia (K := K) (W.comap (algebraMap F L)) := by
  classical
  refine le_antisymm (map_valuationInertia_restrict_le W F.toIntermediateField) ?_
  intro τ hτ
  let I (G : FiniteGaloisIntermediateField K L) :=
    valuationInertia (K := K) (W.comap (algebraMap G L))
  let r (G : FiniteGaloisIntermediateField K L) := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) G
  let t (G : FiniteGaloisIntermediateField K L) : Set (L ≃ₐ[K] L) := r G ⁻¹' (I G : Set _)
  let s : Set (L ≃ₐ[K] L) := r F ⁻¹' {τ}
  have hClosed (G : FiniteGaloisIntermediateField K L) : IsClosed (t G) :=
    (isClosed_discrete _).preimage (InfiniteGalois.restrictNormalHom_continuous G.toIntermediateField)
  have hCompact : IsCompact s := (isClosed_singleton.preimage
    (InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField)).isCompact
  have hFinite (u : Finset (FiniteGaloisIntermediateField K L)) :
      (s ∩ ⋂ G ∈ u, t G).Nonempty := by
    let M := (insert F u).sup id
    have hFM : F ≤ M := Finset.le_sup (f := id) (Finset.mem_insert_self F u)
    obtain ⟨γ, hγ, hγτ⟩ := (show τ ∈ (I M).map (finiteValuationRestriction hFM) by
      rw [hSurj hFM]
      exact hτ)
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) L γ
    refine ⟨σ, ?_, ?_⟩
    · change r F σ = τ
      rw [← finiteValuationRestriction_comp hFM, hσ]
      exact hγτ
    · refine Set.mem_iInter.mpr fun G => Set.mem_iInter.mpr fun hG => ?_
      have hGM : G ≤ M := Finset.le_sup (f := id) (Finset.mem_insert_of_mem hG)
      change r G σ ∈ I G
      rw [← finiteValuationRestriction_comp hGM, hσ]
      exact finiteValuationRestriction_map_le W hGM ⟨γ, hγ, rfl⟩
  obtain ⟨σ, hστ, hσ⟩ := hCompact.inter_iInter_nonempty t hClosed hFinite
  refine ⟨σ, ?_, hστ⟩
  change σ ∈ valuationInertia (K := K) W
  rw [valuationInertia_eq_iInf_finiteRestrictions, Subgroup.mem_iInf]
  exact Set.mem_iInter.mp hσ

/-- The closed normal subgroup generated by inertia at the selected valuations. -/
def closedValuationInertia (W : Set (ValuationSubring L)) : Subgroup (L ≃ₐ[K] L) :=
  closedNormalSubgroupGenerated (fun w : W => valuationInertia (K := K) w.val)

theorem closedValuationInertia_normal (W : Set (ValuationSubring L)) :
    (closedValuationInertia (K := K) W).Normal :=
  closedNormalSubgroupGenerated_normal _

/-- A Galois intermediate field is contained in the fixed field of closed normal
inertia exactly when each of the selected inertia groups fixes it. -/
theorem le_fixedField_closedValuationInertia_iff [IsGalois K L]
    (W : Set (ValuationSubring L)) (F : IntermediateField K L) [IsGalois K F] :
    F ≤ IntermediateField.fixedField (closedValuationInertia (K := K) W) ↔
      ∀ w ∈ W, valuationInertia (K := K) w ≤ F.fixingSubgroup := by
  rw [IntermediateField.le_iff_le, closedValuationInertia,
    closedNormalSubgroupGenerated_le_iff _ _ (InfiniteGalois.fixingSubgroup_isClosed F)]
  exact ⟨fun h w hw => h ⟨w, hw⟩, fun h w => h w w.property⟩

/-- Restriction to a finite Galois intermediate field sends closed normal
generation by inertia to normal generation by the images of the same inertia groups. -/
theorem map_closedValuationInertia_restrict [IsGalois K L]
    (W : Set (ValuationSubring L)) (F : FiniteGaloisIntermediateField K L) :
    let f := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F.toIntermediateField
    (closedValuationInertia (K := K) W).map f =
      Subgroup.normalClosure (⋃ w : W, ((valuationInertia (K := K) w.val).map f : Set (F ≃ₐ[K] F))) :=
  map_closedNormalSubgroupGenerated _
    (AlgEquiv.restrictNormalHom F.toIntermediateField)
    (InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField)
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F.toIntermediateField) L)

/-- The fixed field of closed normal inertia meets a finite Galois intermediate
field in the field fixed by the normal span of the restricted inertia. -/
theorem fixedField_closedValuationInertia_inf [IsGalois K L]
    (W : Set (ValuationSubring L)) (F : FiniteGaloisIntermediateField K L) :
    let f := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F.toIntermediateField
    IntermediateField.fixedField (closedValuationInertia (K := K) W) ⊓ F.toIntermediateField =
      IntermediateField.lift (IntermediateField.fixedField
        (Subgroup.normalClosure (⋃ w : W, ((valuationInertia (K := K) w.val).map f : Set (F ≃ₐ[K] F))))) := by
  rw [InfiniteGalois.restrict_fixedField, map_closedValuationInertia_restrict]

/-- Equality of the images in all finite Galois restrictions suffices to
identify the fixed fields in the original extension. -/
theorem fixedField_eq_of_finiteGaloisRestrictions [IsGalois K L]
    (H J : Subgroup (L ≃ₐ[K] L))
    (h : ∀ F : FiniteGaloisIntermediateField K L,
      let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F.toIntermediateField
      H.map r = J.map r) :
    IntermediateField.fixedField H = IntermediateField.fixedField J := by
  apply SetLike.ext
  intro x
  let F := FiniteGaloisIntermediateField.adjoin K ({x} : Set L)
  have hx : x ∈ F.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K {x} (by simp)
  have hInf : IntermediateField.fixedField H ⊓ F.toIntermediateField =
      IntermediateField.fixedField J ⊓ F.toIntermediateField := by
    rw [InfiniteGalois.restrict_fixedField, InfiniteGalois.restrict_fixedField, h F]
  constructor
  · intro hm
    have hmem : x ∈ IntermediateField.fixedField H ⊓ F.toIntermediateField := ⟨hm, hx⟩
    exact (hInf ▸ hmem).1
  · intro hm
    have hmem : x ∈ IntermediateField.fixedField J ⊓ F.toIntermediateField := ⟨hm, hx⟩
    exact (hInf.symm ▸ hmem).1

end

end EValuesFactorization
