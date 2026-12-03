import EValuesFactorization.FiniteAbelianHopfModel
import EValuesFactorization.FormalPowerSeriesRoot
import EValuesFactorization.TateLaurentTaylor

/-! The formal starting point of a finite abelian cover over the Laurent–log ring. -/

namespace EValuesFactorization

noncomputable section

open WideE HahnSeries
open scoped LaurentSeries Polynomial

universe u

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

omit [CharZero k] [IsAlgClosed k] in
private theorem formalLaurentExpand_single (m : ℕ) (hm : 0 < m) (i : ℤ) (c : k) :
    TateDisk.formalLaurentExpand k m hm (single i c) = single ((m : ℤ) * i) c := by
  rw [TateDisk.formalLaurentExpand]
  exact embDomain_single

/-- After a positive formal power cover, every nonzero Laurent series has a
root of the covering degree over the original algebraically closed constants. -/
theorem exists_formalLaurentRoot_under_powerCover
    (m : ℕ) (hm : 0 < m) (a : k⸨X⸩) (ha : a ≠ 0) :
    ∃ b : k⸨X⸩, b ^ m = TateDisk.formalLaurentExpand k m hm a := by
  let F := a.powerSeriesPart
  have hF : PowerSeries.constantCoeff k F ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact coeff_order_ne_zero ha
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff k F) hm
  have hc' : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hc
    exact hF hc.symm
  obtain ⟨b, hb, _⟩ := existsUnique_formalPowerSeriesRoot F
    (Nat.cast_ne_zero.mpr hm.ne') hc' hc.symm
  let E := TateDisk.formalLaurentExpand k m hm
  refine ⟨(single a.order 1 : k⸨X⸩) * E (ofPowerSeries ℤ k b), ?_⟩
  rw [mul_pow, single_pow, one_pow, ← map_pow, ← map_pow, hb.1,
    show (m • a.order) = (m : ℤ) * a.order from nsmul_eq_mul m a.order,
    ← formalLaurentExpand_single m hm, ← map_mul]
  exact congrArg E (LaurentSeries.single_order_mul_powerSeriesPart a)

private theorem exists_formalLaurentLogRoot_under_powerCover
    (m n : ℕ) (hm : 0 < m) (hn : n ∣ m) (a : (k⸨X⸩)[X]ˣ) :
    ∃ b : (k⸨X⸩)[X], b ^ n = Polynomial.map (TateDisk.formalLaurentExpand k m hm) (a : (k⸨X⸩)[X]) := by
  obtain ⟨c, hc, hC⟩ := Polynomial.isUnit_iff.mp a.isUnit
  obtain ⟨b, hb⟩ := exists_formalLaurentRoot_under_powerCover m hm c hc.ne_zero
  obtain ⟨d, hd⟩ := hn
  refine ⟨Polynomial.C (b ^ d), ?_⟩
  rw [← hC, Polynomial.map_C, ← map_pow, ← pow_mul, mul_comm d n, ← hd, hb]

/-- Taking the appropriate roots of units splits a finite abelian torsor over
a factorial base after the prescribed extension of the base point. -/
theorem exists_section_of_finiteAbelianGroup_of_unitRoots
    {H : Type u} {B S A : Type*} [CommRing B] [CommRing S] [CommRing A] [CommRing H]
    [IsDomain B] [UniqueFactorizationMonoid B] [Algebra k B] [Algebra k S]
    [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]
    [Module.Finite k H] (T : AffineHopfTorsor k B S H)
    (hAbelian : ∀ a b : H →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    {m : ℕ} (hDegree : Module.finrank k H ∣ m) (f : B →+* A)
    (hRoots : ∀ n : ℕ, n ∣ m → ∀ a : Bˣ, ∃ b : A, b ^ n = f a.val) :
    ∃ s : S →+* A, s.comp (algebraMap B S) = f := by
  obtain ⟨ι, _, n, hn, hOrder, ⟨e⟩⟩ :=
    exists_muProductCoordinateAlgebra_equiv_of_abelianPoints (k := k) (H := H) hAbelian
  have hD (i : ι) : n i ∣ m :=
    (hOrder ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ i) : n i ∣ Module.finrank k H).trans hDegree
  obtain ⟨j, p, hSplit, hGroup⟩ := exists_split_cyclic_presentation n e
  let C := fun i => ↥(splitHopfFactorAlgebra T (j i) (p i))
  let Tᵢ : ∀ i, AffineHopfTorsor k B (C i) (MuCoordinateAlgebra k (n i)) :=
    fun i => splitHopfFactorTorsor T (j i) (p i) (hSplit i)
  let inc : ∀ i, C i →ₐ[B] S := fun i => (splitHopfFactorAlgebra T (j i) (p i)).val
  obtain ⟨E, _⟩ := affineTorsor_finiteProduct_tensor_equiv T Tᵢ inc
    (fun i => (j i : MuCoordinateAlgebra k (n i) →ₐ[k] H)) hGroup
    (fun i x => splitHopfFactorTorsor_compatible T (j i) (p i) (hSplit i) x)
  apply exists_section_of_finite_tensor_product C E
  intro i
  obtain ⟨a, ha⟩ := exists_muCoordinate_equiv_adjoinRoot k (Nat.zero_lt_one.trans (hn i))
  exact affineTorsor_section_of_cyclic_root_map (Tᵢ i) (n i) (muCoordinate k (n i))
    (muCoordinate_grouplike k (n i)) a ha f (hRoots (n i) (hD i))

/-- The formal power cover splits a finite abelian torsor over the given
Laurent–log point within the same coefficient field and finite ramification. -/
theorem exists_formalSection_under_powerCover_of_finiteAbelianGroup
    {H : Type u} {S : Type*} [CommRing H] [CommRing S] [Algebra k (k⸨X⸩)[X]] [Algebra k S]
    [Algebra (k⸨X⸩)[X] S] [IsScalarTower k (k⸨X⸩)[X] S] [HopfAlgebra k H]
    [Module.Finite k H] (T : AffineHopfTorsor k (k⸨X⸩)[X] S H)
    (hAbelian : ∀ a b : H →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    {m : ℕ} (hm : 0 < m) (hDegree : Module.finrank k H ∣ m) :
    ∃ s : S →+* (k⸨X⸩)[X], s.comp (algebraMap (k⸨X⸩)[X] S) =
      Polynomial.mapRingHom (TateDisk.formalLaurentExpand k m hm) :=
  exists_section_of_finiteAbelianGroup_of_unitRoots T hAbelian hDegree _
    (fun n hn => exists_formalLaurentLogRoot_under_powerCover m n hm hn)

end

end EValuesFactorization
