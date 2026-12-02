import EValuesFactorization.PurelyTranscendentalCoordinates

/-! A rational function constant in every coordinate lies in the coefficient field. -/

namespace EValuesFactorization

noncomputable section

open Function Polynomial

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F]

private theorem mem_of_mem_simpleAdjoin_of_transcendental
    (D H : IntermediateField K F) (hDH : D ≤ H) (t a : F)
    (ht : Transcendental H t) (haD : a ∈ IntermediateField.adjoin D {t}) (haH : a ∈ H) :
    a ∈ D := by
  classical
  let g : D →ₐ[K] H := IntermediateField.inclusion hDH
  let c : H := ⟨a, haH⟩
  obtain ⟨p, q, ha⟩ := (IntermediateField.mem_adjoin_simple_iff D a).mp haD
  by_cases hq : q = 0
  · have ha₀ : a = 0 := by simpa [hq] using ha
    exact ha₀ ▸ (show (0 : F) ∈ D from D.zero_mem)
  have hEval (r : D[X]) : aeval t (r.map (g : D →+* H)) = aeval t r := by
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  have heq : p.map (g : D →+* H) = C c * q.map (g : D →+* H) := by
    apply (transcendental_iff_injective.mp ht)
    rw [map_mul, aeval_C, hEval, hEval]
    have hnz : aeval t q ≠ 0 := by
      intro hz
      have hzero : aeval t (q.map (g : D →+* H)) = 0 := (hEval q).trans hz
      have hq₀ : q.map (g : D →+* H) = 0 := (transcendental_iff_injective.mp ht) (by simpa using hzero)
      exact hq ((Polynomial.map_injective _ g.injective) (by simpa using hq₀))
    exact ((eq_div_iff hnz).mp ha).symm
  obtain ⟨n, hn⟩ : ∃ n, q.coeff n ≠ 0 := by
    by_contra! h
    apply hq
    ext n
    rw [h, coeff_zero]
  have h := congrArg (fun r : H[X] => (r.coeff n : F)) heq
  have h' : (p.coeff n : F) = a * (q.coeff n : F) := by
    simpa only [coeff_C_mul, coeff_map, IntermediateField.coe_mul] using h
  have hqn : (q.coeff n : F) ≠ 0 := fun h =>
    hn (Subtype.ext h)
  have hval : a = (p.coeff n : F) / (q.coeff n : F) := (eq_div_iff hqn).mpr h'.symm
  rw [hval]
  exact D.div_mem (p.coeff n).property (q.coeff n).property

/-- In a purely transcendental presentation, the common intersection of all
coordinate complements consists exactly of the coefficient field. -/
theorem mem_base_of_mem_rationalCoordinateComplements
    (x : ι → F) (hx : AlgebraicIndependent K x)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (a : F) (ha : ∀ i, a ∈ rationalCoordinateComplement (K := K) x i) :
    a ∈ Set.range (algebraMap K F) := by
  classical
  let good (n : ℕ) := ∃ s : Finset F, (s : Set F) ⊆ Set.range x ∧
    a ∈ IntermediateField.adjoin K (s : Set F) ∧ s.card = n
  have hex : ∃ n, good n := by
    have h : a ∈ IntermediateField.adjoin K (Set.range x) := by
      rw [hgen]
      trivial
    obtain ⟨s, hs, hsa⟩ := IntermediateField.exists_finset_of_mem_adjoin h
    exact ⟨s.card, s, hs, hsa, rfl⟩
  obtain ⟨s, hs, hsa, hcard⟩ := Nat.find_spec hex
  by_cases hs0 : s = ∅
  · apply IntermediateField.mem_bot.mp
    simpa [hs0] using hsa
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
  obtain ⟨i, rfl⟩ := hs hy
  let D := IntermediateField.adjoin K ((s.erase (x i) : Finset F) : Set F)
  let H := rationalCoordinateComplement (K := K) x i
  have hDH : D ≤ H := by
    apply IntermediateField.adjoin.mono
    intro z hz
    obtain ⟨j, rfl⟩ := hs (Finset.mem_of_mem_erase hz)
    exact ⟨j, fun h => (Finset.ne_of_mem_erase hz) (congrArg x h), rfl⟩
  have ht : Transcendental H (x i) :=
    transcendental_of_independent_over_adjoin hx (by simp : i ∉ ({i} : Set ι)ᶜ)
  have hDs : (IntermediateField.adjoin D {x i}).restrictScalars K =
      IntermediateField.adjoin K (s : Set F) := by
    dsimp only [D]
    rw [IntermediateField.adjoin_adjoin_left]
    congr 1
    rw [Set.union_singleton, ← Finset.coe_insert, Finset.insert_erase hy]
  have hD : a ∈ D := mem_of_mem_simpleAdjoin_of_transcendental D H hDH (x i) a ht
    (show a ∈ (IntermediateField.adjoin D {x i}).restrictScalars K from hDs.symm ▸ hsa) (ha i)
  have hnum := Nat.find_min' hex (show good (s.erase (x i)).card from
    ⟨s.erase (x i), fun _ hz => hs (Finset.mem_of_mem_erase hz), hD, rfl⟩)
  have hlt : (s.erase (x i)).card < s.card := Finset.card_erase_lt_of_mem hy
  omega

end

end EValuesFactorization
