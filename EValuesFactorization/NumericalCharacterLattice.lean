import EValuesFactorization.CharacterCoefficientAlgebra
import EValuesFactorization.ExponentialLaurentStage

/-! Compatible numerical charts realize the character lattices in the same
additive group of algebraic exponential phases. -/

namespace EValuesFactorization

noncomputable section

local notation "k₀" => WideE.AlgebraicComplex
local notation "Γ[" A "]" => normalizedGrouplikeUnits (k := k₀) (H := A)

variable {H J : Type*} [CommRing H] [CommRing J] [HopfAlgebra k₀ H] [HopfAlgebra k₀ J]
  (j : H →ₐ[k₀] ℂ) (j' : J →ₐ[k₀] ℂ)
  (classify : ∀ u : Hˣ, WideE.IsAlgebraicScalarExp (j (u : H)))
  (classify' : ∀ u : Jˣ, WideE.IsAlgebraicScalarExp (j' (u : J)))

/-- The subgroup of phases represented by the characters of a given stage. -/
def numericalCharacterLattice : AddSubgroup k₀ :=
  (normalizedGrouplikePhase j classify).range

/-- Distinct normalized characters give distinct phases in a numerical embedding. -/
def numericalCharacterPhaseEquiv (hi : Function.Injective j) :
    Additive Γ[H] ≃+ numericalCharacterLattice j classify := by
  let f := normalizedGrouplikePhase j classify
  refine AddEquiv.ofBijective f.rangeRestrict ⟨?_, f.rangeRestrict_surjective⟩
  exact fun _ _ h => normalizedGrouplikePhase_injective j classify hi (congrArg Subtype.val h)

@[simp] theorem numericalCharacterPhaseEquiv_apply (hi : Function.Injective j)
    (x : Additive Γ[H]) :
    (numericalCharacterPhaseEquiv j classify hi x : k₀) = normalizedGrouplikePhase j classify x :=
  rfl

private def numericalCharacterUnits (hi : Function.Injective j) :
    Multiplicative (numericalCharacterLattice j classify) →* Hˣ :=
  (Subgroup.subtype Γ[H]).comp (numericalCharacterPhaseEquiv j classify hi).symm.toAddMonoidHom.toMultiplicative

private theorem numericalCharacterUnits_mem (hi : Function.Injective j)
    (b : numericalCharacterLattice j classify) :
    numericalCharacterUnits j classify hi (Multiplicative.ofAdd b) ∈ Γ[H] :=
  (Additive.toMul ((numericalCharacterPhaseEquiv j classify hi).symm b)).property

/-- Pullback from the numerical phase lattice into the Hopf coordinates of the stage. -/
def numericalCharacterGroupBialgHom (hi : Function.Injective j) :
    AddMonoidAlgebra k₀ (numericalCharacterLattice j classify) →ₐc[k₀] H :=
  characterGroupBialgHom (numericalCharacterUnits j classify hi)
    (fun b => ((mem_normalizedGrouplikeUnits _).mp (numericalCharacterUnits_mem j classify hi b)).1)
    (fun b => ((mem_normalizedGrouplikeUnits _).mp (numericalCharacterUnits_mem j classify hi b)).2)

theorem numericalCharacterGroupBialgHom_injective (hi : Function.Injective j) :
    Function.Injective (numericalCharacterGroupBialgHom j classify hi) :=
  characterGroupBialgHom_injective _ _ _ (Subtype.val_injective.comp
    (numericalCharacterPhaseEquiv j classify hi).symm.injective)

/-- In the numerical phase coordinates the monomial of a character's
actual phase maps back to that normalized character. -/
theorem numericalCharacterGroupBialgHom_single_phase (hi : Function.Injective j) (u : Γ[H]) :
    numericalCharacterGroupBialgHom j classify hi
      (AddMonoidAlgebra.single (numericalCharacterPhaseEquiv j classify hi (Additive.ofMul u)) 1) =
      (u.val : H) := by
  rw [numericalCharacterGroupBialgHom, characterGroupBialgHom_single, one_smul]
  change (((numericalCharacterPhaseEquiv j classify hi).symm
    (numericalCharacterPhaseEquiv j classify hi (Additive.ofMul u))).toMul.val : H) = u.val
  rw [AddEquiv.symm_apply_apply] <;> rfl

private theorem numericalCharacter_by_phase (hi : Function.Injective j)
    (b : numericalCharacterLattice j classify) :
    ∃ c : k₀, c ≠ 0 ∧
      j (numericalCharacterGroupBialgHom j classify hi (AddMonoidAlgebra.single b 1)) =
        (c : ℂ) * Complex.exp (b : ℂ) := by
  let e := numericalCharacterPhaseEquiv j classify hi
  obtain ⟨c, hc, hx⟩ := normalizedGrouplikePhase_spec j classify (e.symm b)
  refine ⟨c, hc, ?_⟩
  have hb : normalizedGrouplikePhase j classify (e.symm b) = b.val :=
    congrArg Subtype.val (e.apply_symm_apply b)
  rw [hb] at hx
  simpa only [numericalCharacterGroupBialgHom, characterGroupBialgHom_single, one_smul,
    numericalCharacterUnits] using hx

/-- Numerically the Hopf lattice map has image exactly the exponential subgroup algebra. -/
theorem numericalCharacterGroupBialgHom_numerical_range (hi : Function.Injective j) :
    (j.comp (numericalCharacterGroupBialgHom j classify hi :
      AddMonoidAlgebra k₀ (numericalCharacterLattice j classify) →ₐ[k₀] H)).range =
      exponentialSubgroupAlgebra (numericalCharacterLattice j classify) := by
  let L := numericalCharacterLattice j classify
  let f : AddMonoidAlgebra k₀ L →ₐ[k₀] H := numericalCharacterGroupBialgHom j classify hi
  let φ := j.comp f
  let B := exponentialSubgroupAlgebra L
  have hsingle (b : L) (c : k₀) : φ (AddMonoidAlgebra.single b c) =
      c • φ (AddMonoidAlgebra.single b 1) := by
    change j (numericalCharacterGroupBialgHom j classify hi (AddMonoidAlgebra.single b c)) =
      c • j (numericalCharacterGroupBialgHom j classify hi (AddMonoidAlgebra.single b 1))
    simp only [numericalCharacterGroupBialgHom,
      characterGroupBialgHom_single, map_smul, one_smul]
  have hgenerator (b : L) : Complex.exp (b : ℂ) ∈ B := by
    change Complex.exp (b : ℂ) ∈ exponentialSubgroupAlgebra L
    rw [exponentialSubgroupAlgebra_eq_adjoin]
    exact Algebra.subset_adjoin ⟨b, rfl⟩
  change φ.range = B
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact B.zero_mem
    | add x y hx hy => rw [map_add]; exact B.add_mem hx hy
    | single b d =>
      change φ (AddMonoidAlgebra.single b d) ∈ B
      rw [hsingle]
      apply B.smul_mem
      obtain ⟨c, _, hc⟩ := numericalCharacter_by_phase j classify hi b
      change φ (AddMonoidAlgebra.single b 1) = (c : ℂ) * Complex.exp (b : ℂ) at hc
      rw [hc]
      exact B.mul_mem (B.algebraMap_mem c) (hgenerator b)
  · change exponentialSubgroupAlgebra L ≤ φ.range
    rw [exponentialSubgroupAlgebra_eq_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨b, rfl⟩
    obtain ⟨c, hc, hb⟩ := numericalCharacter_by_phase j classify hi b
    refine ⟨AddMonoidAlgebra.single b c⁻¹, ?_⟩
    change φ (AddMonoidAlgebra.single b 1) = (c : ℂ) * Complex.exp (b : ℂ) at hb
    change φ (AddMonoidAlgebra.single b c⁻¹) = Complex.exp (b : ℂ)
    rw [hsingle, hb, Algebra.smul_def]
    change algebraMap k₀ ℂ c⁻¹ * (algebraMap k₀ ℂ c * Complex.exp (b : ℂ)) = _
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

/-- A transition commuting with numerical evaluation acts on phases by subgroup inclusion. -/
theorem numericalCharacterLattice_le (f : H →ₐc[k₀] J)
    (hf : j'.comp (f : H →ₐ[k₀] J) = j) :
    numericalCharacterLattice j classify ≤ numericalCharacterLattice j' classify' := by
  rintro a ⟨u, rfl⟩
  let m := MonoidHom.toAdditive (normalizedGrouplikeUnitsMap (f : H →ₐ[k₀] J)
    (map_mem_normalizedGrouplikeUnits f))
  exact ⟨m u, DFunLike.congr_fun
    (normalizedGrouplikePhase_comp_map j j' classify classify' _ (map_mem_normalizedGrouplikeUnits f) hf) u⟩

/-- The embeddings of the phase group algebras commute with transitions. -/
theorem numericalCharacterGroupBialgHom_natural
    (hi : Function.Injective j) (hi' : Function.Injective j') (f : H →ₐc[k₀] J)
    (hf : j'.comp (f : H →ₐ[k₀] J) = j) :
    (f.comp (numericalCharacterGroupBialgHom j classify hi)) =
      (numericalCharacterGroupBialgHom j' classify' hi').comp
        (AddMonoidAlgebra.mapDomainBialgHom k₀
          (AddSubgroup.inclusion (numericalCharacterLattice_le j j' classify classify' f hf))) := by
  let l := AddSubgroup.inclusion (numericalCharacterLattice_le j j' classify classify' f hf)
  let m := MonoidHom.toAdditive (normalizedGrouplikeUnitsMap (f : H →ₐ[k₀] J)
    (map_mem_normalizedGrouplikeUnits f))
  let e := numericalCharacterPhaseEquiv j classify hi
  let e' := numericalCharacterPhaseEquiv j' classify' hi'
  have hl (b : numericalCharacterLattice j classify) : m (e.symm b) = e'.symm (l b) := by
    apply e'.injective
    rw [e'.apply_symm_apply]
    apply Subtype.ext
    change normalizedGrouplikePhase j' classify' (m (e.symm b)) = (b : k₀)
    calc
      _ = normalizedGrouplikePhase j classify (e.symm b) :=
        DFunLike.congr_fun (normalizedGrouplikePhase_comp_map j j' classify classify' _
          (map_mem_normalizedGrouplikeUnits f) hf) (e.symm b)
      _ = (b : k₀) := congrArg Subtype.val (e.apply_symm_apply b)
  let F : AddMonoidAlgebra k₀ (numericalCharacterLattice j classify) →ₐ[k₀] J :=
    (f : H →ₐ[k₀] J).comp (numericalCharacterGroupBialgHom j classify hi : _ →ₐ[k₀] H)
  let t : AddMonoidAlgebra k₀ (numericalCharacterLattice j classify) →ₐ[k₀]
      AddMonoidAlgebra k₀ (numericalCharacterLattice j' classify') :=
    AddMonoidAlgebra.mapDomainBialgHom k₀ l
  let G : AddMonoidAlgebra k₀ (numericalCharacterLattice j classify) →ₐ[k₀] J :=
    (numericalCharacterGroupBialgHom j' classify' hi' :
      AddMonoidAlgebra k₀ (numericalCharacterLattice j' classify') →ₐ[k₀] J).comp t
  have hFG : F = G := by
    apply AddMonoidAlgebra.algHom_ext
    intro b
    change f (numericalCharacterGroupBialgHom j classify hi (AddMonoidAlgebra.single b 1)) =
      numericalCharacterGroupBialgHom j' classify' hi' (AddMonoidAlgebra.mapDomain l (AddMonoidAlgebra.single b 1))
    rw [AddMonoidAlgebra.mapDomain_single]
    simp only [numericalCharacterGroupBialgHom, characterGroupBialgHom_single, one_smul]
    exact congrArg (fun u : Additive Γ[J] => ((Additive.toMul u).val : J)) (hl b)
  apply DFunLike.ext
  intro x
  exact DFunLike.congr_fun hFG x

end

end EValuesFactorization
