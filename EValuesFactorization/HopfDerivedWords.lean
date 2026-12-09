import EValuesFactorization.GeometricIntegrality
import WideE.HopfPointGroup
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.FiniteStability

/-! The balanced derived words of an affine group and their algebra-valued points. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]

private local instance pointGroup (S : Type) [CommRing S] [Algebra k S] :
    Group (H →ₐ[k] S) := hopfPointGroup

private def pointPostcompose {S T : Type} [CommRing S] [CommRing T]
    [Algebra k S] [Algebra k T] (f : S →ₐ[k] T) : (H →ₐ[k] S) →* (H →ₐ[k] T) where
  toFun p := f.comp p
  map_one' := hopfPointOne_postcompose f
  map_mul' := hopfPointMul_postcompose f

/-- The values of the balanced commutator word at a given derived depth. -/
def balancedCommutatorPoints {S : Type} [CommRing S] [Algebra k S] :
    ℕ → Set (H →ₐ[k] S)
  | 0 => Set.univ
  | n + 1 => {z | ∃ x : H →ₐ[k] S, x ∈ balancedCommutatorPoints n ∧
      ∃ y : H →ₐ[k] S, y ∈ balancedCommutatorPoints n ∧ ⁅x, y⁆ = z}

theorem balancedCommutatorPoints_postcompose {S T : Type} [CommRing S] [CommRing T]
    [Algebra k S] [Algebra k T] (f : S →ₐ[k] T) {n : ℕ} {p : H →ₐ[k] S}
    (hp : p ∈ balancedCommutatorPoints n) : f.comp p ∈ balancedCommutatorPoints n := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hp
    exact ⟨f.comp x, ih hx, f.comp y, ih hy,
      (map_commutatorElement (pointPostcompose f) x y).symm⟩

private theorem exists_universalBalancedCommutator [IsAlgClosed k] [IsDomain H]
    [Algebra.FiniteType k H] (n : ℕ) :
    ∃ (A : Type) (ring : CommRing A) (alg : letI := ring; Algebra k A),
      letI := ring
      letI := alg
      IsDomain A ∧ Algebra.FiniteType k A ∧
      ∃ w : H →ₐ[k] A,
        (∀ q : A →ₐ[k] k, q.comp w ∈ _root_.derivedSeries (H →ₐ[k] k) n) ∧
        ∀ (S : Type) [CommRing S] [Algebra k S] (p : H →ₐ[k] S),
          p ∈ balancedCommutatorPoints n → ∃ q : A →ₐ[k] S, q.comp w = p := by
  induction n with
  | zero =>
    exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, AlgHom.id k H,
      fun q => Subgroup.mem_top (q.comp (AlgHom.id k H)), fun _ _ _ p _ => ⟨p, p.comp_id⟩⟩
  | succ n ih =>
    obtain ⟨A, ring, alg, hDom, hType, w, hDerived, hEval⟩ := ih
    letI := ring
    letI := alg
    letI := hDom
    letI := hType
    let T := A ⊗[k] A
    let l : A →ₐ[k] T := Algebra.TensorProduct.includeLeft
    let r : A →ₐ[k] T := Algebra.TensorProduct.includeRight
    let u : H →ₐ[k] T := ⁅l.comp w, r.comp w⁆
    letI : IsDomain T := tensorProduct_isDomain_of_isAlgClosed
    letI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := A) inferInstance
      (Algebra.FiniteType.baseChange (A := A) A)
    have hEvalU {S : Type} [CommRing S] [Algebra k S] (q : T →ₐ[k] S) :
        q.comp u = ⁅(q.comp l).comp w, (q.comp r).comp w⁆ :=
      map_commutatorElement (pointPostcompose q) (l.comp w) (r.comp w)
    refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, u, ?_, ?_⟩
    · intro q
      rw [hEvalU, _root_.derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator (hDerived (q.comp l)) (hDerived (q.comp r))
    · intro S _ _ p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := hp
      obtain ⟨f, hf⟩ := hEval S x hx
      obtain ⟨g, hg⟩ := hEval S y hy
      let q := Algebra.TensorProduct.productMap f g
      have hl : q.comp l = f := AlgHom.ext fun a => by
        change f a * g 1 = f a
        rw [map_one, mul_one]
      have hr : q.comp r = g := AlgHom.ext fun a => by
        change f 1 * g a = g a
        rw [map_one, one_mul]
      exact ⟨q, by rw [hEvalU, hl, hr, hf, hg]⟩

/-- Solvability on rational points forces a balanced commutator word
to be the identity over every commutative coefficient algebra. -/
theorem exists_balancedCommutatorPoints_eq_one [IsAlgClosed k] [IsDomain H]
    [Algebra.FiniteType k H] (h : _root_.IsSolvable (H →ₐ[k] k)) :
    ∃ n, ∀ (S : Type) [CommRing S] [Algebra k S] (p : H →ₐ[k] S),
      p ∈ balancedCommutatorPoints n → p = 1 := by
  obtain ⟨n, hn⟩ := h.solvable
  obtain ⟨A, ring, alg, hDom, hType, w, hDerived, hEval⟩ :=
    exists_universalBalancedCommutator (k := k) (H := H) n
  letI := ring
  letI := alg
  letI := hDom
  letI := hType
  have hOne : w = 1 := by
    apply AlgHom.ext
    intro x
    by_contra hNe
    obtain ⟨q, hq⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr hNe)
    have hq1 : q.comp w = 1 := Subgroup.mem_bot.mp (hn ▸ hDerived q)
    apply hq
    rw [map_sub, sub_eq_zero]
    exact (AlgHom.congr_fun hq1 x).trans
      (AlgHom.congr_fun (map_one (pointPostcompose (H := H) q)) x).symm
  refine ⟨n, fun S _ _ p hp => ?_⟩
  obtain ⟨q, rfl⟩ := hEval S p hp
  rw [hOne]
  exact map_one (pointPostcompose q)

end

end EValuesFactorization
