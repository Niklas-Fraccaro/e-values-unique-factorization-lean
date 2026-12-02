import EValuesFactorization.TateDiskDivision
import EValuesFactorization.TatePowerBasis
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Invariant analytic rows give a basis on the whole disk. -/

noncomputable section

open scoped NNReal PowerSeries Matrix

namespace EValuesFactorization.TateDisk

section BasisTransfer

variable {R S V I J : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V] [SMulCommClass R S V]
  [Fintype I] [Fintype J]

/-- If the coefficient ring and the ambient module have matching coordinate
decompositions, a basis of the invariant part extends to a basis over the larger ring. -/
private theorem exists_basis_of_coordinateDecomposition
    (N : Submodule R V) (b : Basis I R S) (c : Basis J R N)
    (h : Function.Bijective (fun w : I → N => ∑ i, b i • (w i : V))) :
    ∃ B : Basis J S V, ∀ j, B j = (c j : V) := by
  classical
  let e : (J → S) ≃ (I → N) :=
    (Equiv.piCongrRight fun _ : J => b.equivFun.toEquiv).trans <|
      (Equiv.piComm fun (_ : J) (_ : I) => R).trans <|
        Equiv.piCongrRight fun _ : I => c.equivFun.symm.toEquiv
  let L (a : J → S) : V := ∑ j, a j • (c j : V)
  have hCompare (a : J → S) : L a = ∑ i, b i • ((e a i : N) : V) := by
    have hc (i : I) : (e a i : V) = ∑ j, b.equivFun (a j) i • (c j : V) := by
      change (c.equivFun.symm (fun j => b.equivFun (a j) i) : N).val = _
      rw [Basis.equivFun_symm_apply]
      exact (map_sum N.subtype _ _).trans (Finset.sum_congr rfl fun _ _ => rfl)
    change (∑ j, a j • (c j : V)) = _
    calc
      _ = ∑ j, (∑ i, b.equivFun (a j) i • b i) • (c j : V) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [b.equivFun_apply, b.sum_repr]
      _ = ∑ j : J, ∑ i : I, b i • (b.equivFun (a j) i • (c j : V)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_assoc, smul_comm (b.equivFun (a j) i)]
      _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.smul_sum, ← hc]
  have hL : Function.Bijective L :=
    (show L = (fun w : I → N => ∑ i, b i • (w i : V)) ∘ e from
      funext hCompare) ▸ h.comp e.bijective
  exact exists_basis_of_bijective_sum (fun j => (c j : V)) hL

end BasisTransfer

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [Fintype ι] [DecidableEq ι] {r : ℝ≥0} [Fact (0 < r)] {ζ : K}

set_option maxHeartbeats 1500000 in
/-- The row module has an analytic basis consisting of invariant rows. This
uses the finite free power cover and the fact that the smaller Tate algebra is a PID. -/
theorem exists_invariantBasis_of_rotationTransport {m : ℕ} [Fact (0 < r ^ m)]
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (hu : ‖ζ‖₊ = 1)
    (B : Matrix ι ι (TateDisk K r)) (Y : Matrix ι ι K⟦X⟧)
    (hY : IsUnit Y) (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hBY : (taylor r).mapMatrix B * Y = (PowerSeries.rescale ζ).mapMatrix Y) :
    ∃ b : Basis ι (TateDisk K r) (ι → TateDisk K r), ∀ j, rotationTransportRow hu B (b j) = b j := by
  let R := TateDisk K (r ^ m)
  let S := TateDisk K r
  let V := ι → S
  let f : R →+* S := expand K r m hm
  letI : Algebra R S := f.toAlgebra
  let τ : V →ₗ[K] V := rotationTransportRow hu B
  have hτ (a : R) (v : V) : τ (a • v) = a • τ v := by
    have hf : rotate hu (f a) = f a :=
      (rotate_eq_self_iff_mem_range_expand hu hζ hm _).mpr ⟨a, rfl⟩
    have he : rotate hu ∘ (a • v) = f a • (rotate hu ∘ v) := by
      funext i
      change rotate hu (f a * v i) = f a * rotate hu (v i)
      rw [map_mul, hf]
    change (rotate hu ∘ (a • v)) ᵥ* B = f a • ((rotate hu ∘ v) ᵥ* B)
    rw [he, Matrix.vecMul_smul]
  let N : Submodule R V :=
    { carrier := {v | τ v = v}
      zero_mem' := map_zero τ
      add_mem' := fun {v w} hv hw => by
        change τ (v + w) = v + w
        rw [map_add, show τ v = v from hv, show τ w = w from hw]
      smul_mem' := fun a v hv => by
        change τ (a • v) = a • v
        rw [hτ, show τ v = v from hv] }
  obtain ⟨bS, hbS⟩ := exists_basis_expand_coordinatePow (r := r) hζ hm hu
  have hPower (i : Fin m) (v : V) :
      bS i • v = (coordinateRow (K := K) (r := r) ^ (i : ℕ)) v := by
    funext j
    rw [Pi.smul_apply, hbS]
    exact (coordinateRow_pow_apply (i : ℕ) v j).symm
  have hRows (v : V) := existsUnique_coordinateRows_of_rotationTransport hu hζ hm B Y hY hY₀ hBY v
  have hBijective : Function.Bijective (fun w : Fin m → N => ∑ i, bS i • (w i : V)) := by
    constructor
    · intro a b heq
      obtain ⟨q, _, hQ⟩ := hRows (∑ i, bS i • (a i : V))
      have ha := hQ (fun i => (a i : V)) ⟨fun i => (a i).property, by simp only [hPower]⟩
      have hb := hQ (fun i => (b i : V)) ⟨fun i => (b i).property, by simpa only [hPower] using heq.symm⟩
      exact funext fun i => Subtype.ext (congrFun (ha.trans hb.symm) i)
    · intro v
      obtain ⟨q, ⟨hq, hsum⟩, _⟩ := hRows v
      exact ⟨fun i => ⟨q i, hq i⟩, by simpa only [hPower] using hsum⟩
  letI : IsPrincipalIdealRing R := isPrincipalIdealRing
  let bV := Pi.basis (fun _ : ι => bS)
  obtain ⟨n, bN⟩ := Submodule.basisOfPid bV N
  obtain ⟨b, hb⟩ := exists_basis_of_coordinateDecomposition N bS bN hBijective
  let e := b.indexEquiv (Pi.basisFun S ι)
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply, hb]
  exact (bN (e.symm i)).property

end EValuesFactorization.TateDisk
