import ActualStrictEFrameAvailability
import Stage27ZeroFrame

/-! Simultaneous arithmetic frames for finite families of strict E-functions. -/

namespace EValuesFactorization

open StrictEUnit

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

/-- A single actual strict arithmetic frame covers all members of a finite subfamily. -/
theorem exists_strictArithmeticFrame_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsStrictEFunction (f i)) :
    ∃ d : ℕ, ∃ F : Stage27ArithmeticFrame k₀ (Fin d),
      ∀ i ∈ s, Nonempty (Stage27CoveredFunction k₀ F (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, stage27_trivialFrame k₀, fun i hi => (Finset.not_mem_empty i hi).elim⟩
  | @insert a s ha ih =>
    obtain ⟨d, F, hF⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    obtain ⟨r, G, ⟨v⟩⟩ := (stage27_individualFrameAvailability_of_common
      actualStrictE_commonArithmeticFrameAvailability) (f a) (hf a (Finset.mem_insert_self a s))
    let e := Fintype.equivFin (Fin d ⊕ Fin r)
    let H := stage27_blockFrame F G
    refine ⟨_, stage27_reindexFrame e H, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨stage27_reindexCover e H (stage27_coverInr F G v)⟩
    · obtain ⟨w⟩ := hF i hi
      exact ⟨stage27_reindexCover e H (stage27_coverInl F G w)⟩

/-- Every finite family of strict E-functions has a simultaneous actual arithmetic frame. -/
theorem exists_strictArithmeticFrame_finite {ι : Type*} [Finite ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, IsStrictEFunction (f i)) :
    ∃ d : ℕ, ∃ F : Stage27ArithmeticFrame k₀ (Fin d),
      ∀ i, Nonempty (Stage27CoveredFunction k₀ F (f i)) := by
  letI := Fintype.ofFinite ι
  obtain ⟨d, F, hF⟩ := exists_strictArithmeticFrame_finset Finset.univ f (fun i _ => hf i)
  exact ⟨d, F, fun i => hF i (Finset.mem_univ i)⟩

end EValuesFactorization
