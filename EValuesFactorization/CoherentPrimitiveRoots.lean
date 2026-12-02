import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Compactness.Compact

/-! A choice of primitive roots compatible with all power reductions. -/

noncomputable section

open scoped BigOperators

namespace EValuesFactorization

/-- If every positive order has a primitive root, they can be chosen compatibly
under all power reductions. -/
theorem exists_coherent_primitiveRoots (K : Type*) [Field K]
    (hex : ∀ n : ℕ+, ∃ ζ : K, IsPrimitiveRoot ζ (n : ℕ)) :
    ∃ ζ : ℕ+ → K, (∀ n : ℕ+, IsPrimitiveRoot (ζ n) (n : ℕ)) ∧
      ∀ m n : ℕ+, (m : ℕ) ∣ (n : ℕ) → ζ n ^ ((n : ℕ) / (m : ℕ)) = ζ m := by
  classical
  choose ζ hζ using hex
  let P (n : ℕ+) := {x : K // x ∈ primitiveRoots (n : ℕ) K}
  letI (n : ℕ+) : TopologicalSpace (P n) := ⊥
  letI (n : ℕ+) : DiscreteTopology (P n) := ⟨rfl⟩
  letI (n : ℕ+) : Finite (P n) := by
    change Finite ↥(primitiveRoots (n : ℕ) K)
    infer_instance
  let X := ∀ n : ℕ+, P n
  let I := {p : ℕ+ × ℕ+ // (p.1 : ℕ) ∣ (p.2 : ℕ)}
  let t (i : I) : Set X :=
    {f | (f i.val.2).val ^ ((i.val.2 : ℕ) / (i.val.1 : ℕ)) = (f i.val.1).val}
  have ht (i : I) : IsClosed (t i) := by
    let m := i.val.1
    let n := i.val.2
    let U : Set (P n × P m) := {p | p.1.val ^ ((n : ℕ) / (m : ℕ)) = p.2.val}
    exact (isClosed_discrete U).preimage ((continuous_apply n).prodMk (continuous_apply m))
  have hs (s : Finset I) : ((Set.univ : Set X) ∩ ⋂ i ∈ s, t i).Nonempty := by
    let k : ℕ := ∏ i ∈ s, (i.val.2 : ℕ)
    have hk : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (i.val.2 : ℕ)
    let N : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
    let f (n : ℕ+) : P n :=
      if h : (n : ℕ) ∣ (N : ℕ) then
        ⟨ζ N ^ ((N : ℕ) / (n : ℕ)), (mem_primitiveRoots n.2).mpr
          ((hζ N).pow N.2 (Nat.div_mul_cancel h).symm)⟩
      else ⟨ζ n, (mem_primitiveRoots n.2).mpr (hζ n)⟩
    have hf (n : ℕ+) (h : (n : ℕ) ∣ (N : ℕ)) :
        (f n).val = ζ N ^ ((N : ℕ) / (n : ℕ)) := by
      unfold f
      rw [dif_pos h]
    refine ⟨f, Set.mem_univ _, ?_⟩
    rw [Set.mem_iInter₂]
    intro i hi
    let m := i.val.1
    let n := i.val.2
    have hmn : (m : ℕ) ∣ (n : ℕ) := i.property
    have hn : (n : ℕ) ∣ (N : ℕ) := Finset.dvd_prod_of_mem (fun j : I => (j.val.2 : ℕ)) hi
    have hm : (m : ℕ) ∣ (N : ℕ) := hmn.trans hn
    have hmul : (N : ℕ) / (n : ℕ) * ((n : ℕ) / (m : ℕ)) = (N : ℕ) / (m : ℕ) := by
      apply mul_right_cancel₀ (NeZero.ne (m : ℕ))
      rw [mul_assoc, Nat.div_mul_cancel hmn, Nat.div_mul_cancel hn, Nat.div_mul_cancel hm]
    change (f n).val ^ ((n : ℕ) / (m : ℕ)) = (f m).val
    rw [hf n hn, hf m hm, ← pow_mul, hmul]
  obtain ⟨f, _, hf⟩ := (isCompact_univ (X := X)).inter_iInter_nonempty t ht hs
  refine ⟨fun n => (f n).val, fun n => (mem_primitiveRoots n.2).mp (f n).property, ?_⟩
  intro m n h
  exact Set.mem_iInter.mp hf ⟨(m, n), h⟩

/-- Algebraically closed characteristic-zero fields admit compatible primitive roots. -/
theorem exists_coherent_primitiveRoots_of_isAlgClosed (K : Type*) [Field K] [CharZero K]
    [IsAlgClosed K] :
    ∃ ζ : ℕ+ → K, (∀ n : ℕ+, IsPrimitiveRoot (ζ n) (n : ℕ)) ∧
      ∀ m n : ℕ+, (m : ℕ) ∣ (n : ℕ) → ζ n ^ ((n : ℕ) / (m : ℕ)) = ζ m := by
  apply exists_coherent_primitiveRoots K
  intro n
  letI : NeZero ((n : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne (n : ℕ))⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot K (n : ℕ)

end EValuesFactorization
