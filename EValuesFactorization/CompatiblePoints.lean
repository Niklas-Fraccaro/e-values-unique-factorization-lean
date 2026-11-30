import AlgebraicPoint
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import WideE.ComponentPullback
import PointedTorsor

/-! Lifting and choosing compatible points in the tower of finite-type fibers of Proposition 3. -/

namespace EValuesFactorization

open scoped TensorProduct

noncomputable section

variable {k : Type*} [Field k]

section ResiduePoints

variable {R S : Type*} [IsAlgClosed k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra.FiniteType k S] [Algebra R S] [IsScalarTower k R S]

/-- A rational point lifts along a faithfully flat map with finite-type target over the
algebraically closed base. Faithful flatness makes the fiber ideal proper, so a maximal
residue field of that fiber supplies the lift. -/
theorem exists_kPoint_lift_of_faithfullyFlat [Module.FaithfullyFlat R S]
    (p : R →ₐ[k] k) : ∃ q : S →ₐ[k] k, q.comp (IsScalarTower.toAlgHom k R S) = p := by
  let I := RingHom.ker p.toRingHom
  let J := I.map (algebraMap R S)
  have hJ : J ≠ ⊤ := by
    intro h
    have hcontract : J.comap (algebraMap R S) = I :=
      I.comap_map_eq_self_of_faithfullyFlat
    rw [h, Ideal.comap_top] at hcontract
    exact (RingHom.ker_ne_top p.toRingHom) hcontract.symm
  obtain ⟨M, hM, hJM⟩ := J.exists_le_maximal hJ
  letI : M.IsMaximal := hM
  let q : S →ₐ[k] k := StrictEUnit.maximalIdealPoint M
  refine ⟨q, AlgHom.ext fun x => ?_⟩
  have hx : x - algebraMap k R (p x) ∈ I := by
    change p.toRingHom (x - algebraMap k R (p x)) = 0
    simp [p.commutes]
  have hxM : algebraMap R S (x - algebraMap k R (p x)) ∈ M :=
    hJM (Ideal.mem_map_of_mem (algebraMap R S) hx)
  have hz : q (algebraMap R S (x - algebraMap k R (p x))) = 0 := by
    apply RingHom.mem_ker.mp
    exact (StrictEUnit.maximalIdealPoint_ker (k := k) M).symm ▸ hxM
  have hscalar : q (algebraMap R S (algebraMap k R (p x))) = p x := by
    rw [← IsScalarTower.algebraMap_apply k R S, q.commutes]
    rfl
  change q (algebraMap R S x) = p x
  exact sub_eq_zero.mp (by simpa only [map_sub, hscalar] using hz)

end ResiduePoints

section Tower

variable (S : ℕ → Type*) [∀ n, CommRing (S n)] [∀ n, Algebra k (S n)]
  (f : ∀ n, S n →ₐ[k] S (n + 1))

/-- Surjectivity on rational points gives an entire compatible tower through a prescribed
initial point. -/
theorem exists_compatiblePoints_of_surjective (p₀ : S 0 →ₐ[k] k)
    (hsurj : ∀ n, Function.Surjective (fun q : S (n + 1) →ₐ[k] k => q.comp (f n))) :
    ∃ p : ∀ n, S n →ₐ[k] k, p 0 = p₀ ∧ ∀ n, (p (n + 1)).comp (f n) = p n := by
  let p : ∀ n, S n →ₐ[k] k := Nat.rec p₀ (fun n q => (hsurj n q).choose)
  exact ⟨p, rfl, fun n => (hsurj n (p n)).choose_spec⟩

variable [IsAlgClosed k]

/-- A faithfully flat tower of finite-type algebras admits compatible rational points through
any chosen initial rational point. -/
theorem exists_compatiblePoints_of_faithfullyFlat [∀ n, Algebra.FiniteType k (S n)]
    (flat : ∀ n, letI := (f n).toRingHom.toAlgebra; Module.FaithfullyFlat (S n) (S (n + 1)))
    (p₀ : S 0 →ₐ[k] k) :
    ∃ p : ∀ n, S n →ₐ[k] k, p 0 = p₀ ∧ ∀ n, (p (n + 1)).comp (f n) = p n := by
  apply exists_compatiblePoints_of_surjective S f p₀
  intro n p
  letI : Algebra (S n) (S (n + 1)) := (f n).toRingHom.toAlgebra
  letI : IsScalarTower k (S n) (S (n + 1)) := IsScalarTower.of_algHom (f n)
  letI : Module.FaithfullyFlat (S n) (S (n + 1)) := flat n
  exact exists_kPoint_lift_of_faithfullyFlat p

/-- Compatible rational points exist in such a tower with nonzero initial algebra. -/
theorem exists_compatiblePoints_of_faithfullyFlat_nontrivial
    [∀ n, Algebra.FiniteType k (S n)] [Nontrivial (S 0)]
    (flat : ∀ n, letI := (f n).toRingHom.toAlgebra; Module.FaithfullyFlat (S n) (S (n + 1))) :
    ∃ p : ∀ n, S n →ₐ[k] k, ∀ n, (p (n + 1)).comp (f n) = p n := by
  obtain ⟨p₀⟩ := StrictEUnit.nonempty_algebraic_point (k := k) (S := S 0)
  obtain ⟨p, _, hp⟩ := exists_compatiblePoints_of_faithfullyFlat S f flat p₀
  exact ⟨p, hp⟩

end Tower

section TorsorFiber

variable {R S H : Type*} [CommRing R] [CommRing S] [CommRing H]
  [Algebra k R] [Algebra k S] [Algebra k H] [Algebra R S] [IsScalarTower k R S]
  (chart : (S ⊗[k] H) ≃ₐ[S] (S ⊗[R] S)) (p : R →ₐ[k] k)

/-- A lifted point trivializes the fiber of a relative torsor over a rational point. -/
def torsorFiberChartOfLift (q : S →ₐ[k] k) (hq : q.comp (IsScalarTower.toAlgHom k R S) = p) :
    letI : Algebra R k := p.toRingHom.toAlgebra
    (k ⊗[R] S) ≃ₐ[k] H := by
  letI : Algebra R k := p.toRingHom.toAlgebra
  letI : IsScalarTower k R k := IsScalarTower.of_algHom p
  let sectionMap : S →ₐ[R] k :=
    { q.toRingHom with commutes' := DFunLike.congr_fun hq }
  let fiberChart := WideE.componentTorsorChart (A := k) chart
  let point := (WideE.componentSections R k S).symm sectionMap
  exact (StrictEUnit.pointedTorsorEquiv (StrictEUnit.inverseMultiplicationCoaction fiberChart)
    point (StrictEUnit.relativeCandidateCanonical_bijective (k := k) fiberChart)).trans
      (Algebra.TensorProduct.lid k H)

include chart in
/-- A faithfully flat finite-type torsor with the given relative chart has a trivial fiber
over every rational point of the algebraically closed base. -/
theorem nonempty_torsorFiberChart_of_faithfullyFlat
    [IsAlgClosed k] [Algebra.FiniteType k S] [Module.FaithfullyFlat R S] :
    letI : Algebra R k := p.toRingHom.toAlgebra
    Nonempty ((k ⊗[R] S) ≃ₐ[k] H) := by
  obtain ⟨q, hq⟩ := exists_kPoint_lift_of_faithfullyFlat (S := S) p
  exact ⟨torsorFiberChartOfLift chart p q hq⟩

end TorsorFiber

end

end EValuesFactorization
