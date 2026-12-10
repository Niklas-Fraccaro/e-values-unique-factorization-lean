import EValuesFactorization.LatticeSmooth

/-! Separate each lattice inclusion into a finite-index enlargement and a free complement. -/

namespace EValuesFactorization

noncomputable section

private def intDiagonal {ι : Type*} (d : ι → ℤ) : (ι → ℤ) →+ (ι → ℤ) where
  toFun x i := d i * x i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; exact mul_add _ _ _

private theorem intDiagonal_injective {ι : Type*} {d : ι → ℤ} (hd : ∀ i, d i ≠ 0) :
    Function.Injective (intDiagonal d) := by
  intro x y h
  funext i
  exact mul_left_cancel₀ (hd i) (congrArg (fun u : ι → ℤ => u i) h)

private theorem intDiagonal_finite_quotient {ι : Type*} [Finite ι] {d : ι → ℤ} (hd : ∀ i, d i ≠ 0) :
    Finite ((ι → ℤ) ⧸ (intDiagonal d).range) := by
  let D := (intDiagonal d).range
  let f (z : ∀ i, Fin (d i).natAbs) : (ι → ℤ) ⧸ D := QuotientAddGroup.mk fun i => (z i : ℕ)
  apply Finite.of_surjective f
  intro q
  let x := q.out
  let y (i : ι) := x i % d i
  have hy₀ (i : ι) : 0 ≤ y i := Int.emod_nonneg _ (hd i)
  let z (i : ι) : Fin (d i).natAbs := ⟨(y i).toNat, by
    exact (Int.toNat_lt'' (Int.natAbs_ne_zero.mpr (hd i))).mpr (Int.emod_lt _ (hd i))⟩
  refine ⟨z, ?_⟩
  have hz : (fun i => (Int.ofNat (z i).val)) = y := funext fun i => Int.toNat_of_nonneg (hy₀ i)
  have hxy : x = y + intDiagonal d (fun i => x i / d i) := funext fun i => (Int.emod_add_ediv _ _).symm
  let π := QuotientAddGroup.mk' D
  have hmem : intDiagonal d (fun i => x i / d i) ∈ D := ⟨_, rfl⟩
  have hzero : π (intDiagonal d (fun i => x i / d i)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  change π (fun i => (Int.ofNat (z i).val)) = q
  rw [hz, ← show π x = q from Quotient.out_eq q, hxy, map_add, hzero, add_zero]

private def splitIntCoordinates {n m : ℕ} (e : Fin n ↪ Fin m) :
    (Fin m → ℤ) ≃+ ((Fin n → ℤ) × ({i : Fin m // i ∉ Set.range e} → ℤ)) := by
  classical
  let π : (Fin m → ℤ) →+ ((Fin n → ℤ) × ({i : Fin m // i ∉ Set.range e} → ℤ)) :=
    { toFun := fun x => (fun i => x (e i), fun i => x i.val)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine AddEquiv.ofBijective π ⟨?_, ?_⟩
  · intro x y heq
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      exact congrArg (fun p : (Fin n → ℤ) × ({i : Fin m // i ∉ Set.range e} → ℤ) => p.1 i) heq
    · exact congrArg (fun p : (Fin n → ℤ) × ({i : Fin m // i ∉ Set.range e} → ℤ) => p.2 ⟨j, hj⟩) heq
  · rintro ⟨x, y⟩
    let z (j : Fin m) := if hj : j ∈ Set.range e then x hj.choose else y ⟨j, hj⟩
    refine ⟨z, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
    · have h : e i ∈ Set.range e := ⟨i, rfl⟩
      change z (e i) = x i
      rw [show z (e i) = x h.choose from dif_pos h, e.injective h.choose_spec]
    · exact dif_neg j.property

/-- In compatible exponent coordinates, the lower group is a finite-index subgroup
of the constrained factor and is zero on the freely added coordinates. -/
theorem exists_exponentStage_product_coordinates {G : Type*} [AddCommGroup G] [NoZeroSMulDivisors ℤ G]
    {H J : AddSubgroup G} (h : H ≤ J) (hJ : J.FG) :
    ∃ (n m : ℕ) (e : Fin n ↪ Fin m) (D : AddSubgroup (Fin n → ℤ)),
      let ι := {i : Fin m // i ∉ Set.range e}
      ∃ (u : H ≃+ D) (v : J ≃+ ((Fin n → ℤ) × (ι →₀ ℤ))),
        Finite ((Fin n → ℤ) ⧸ D) ∧
          ∀ x : H, v (AddSubgroup.inclusion h x) = ((u x : Fin n → ℤ), 0) := by
  classical
  obtain ⟨n, m, bH, bJ, e, d, hd, he⟩ := exists_exponentStage_smith_basis h hJ
  let ι := {i : Fin m // i ∉ Set.range e}
  let D := (intDiagonal d).range
  let diag : (Fin n → ℤ) →+ D := (intDiagonal d).codRestrict D fun x => ⟨x, rfl⟩
  let eD : (Fin n → ℤ) ≃+ D := AddEquiv.ofBijective diag
    ⟨fun _ _ hxy => intDiagonal_injective hd (congrArg Subtype.val hxy),
      fun z => by obtain ⟨x, hx⟩ := z.property; exact ⟨x, Subtype.ext hx⟩⟩
  let cH := bH.equivFun.toAddEquiv
  let cJ := bJ.equivFun.toAddEquiv.trans (splitIntCoordinates e)
  let eW := (Finsupp.linearEquivFunOnFinite (R := ℤ) (M := ℤ) (α := ι)).toAddEquiv
  let u := cH.trans eD
  let v := cJ.trans ((AddEquiv.refl (Fin n → ℤ)).prodCongr eW.symm)
  refine ⟨n, m, e, D, u, v, intDiagonal_finite_quotient hd, ?_⟩
  let f : H →+ ((Fin n → ℤ) × (ι →₀ ℤ)) := v.toAddMonoidHom.comp (AddSubgroup.inclusion h)
  let g : H →+ ((Fin n → ℤ) × (ι →₀ ℤ)) :=
    (AddMonoidHom.inl (Fin n → ℤ) (ι →₀ ℤ)).comp ((intDiagonal d).comp cH.toAddMonoidHom)
  have hfg : f.toIntLinearMap = g.toIntLinearMap := by
    apply bH.ext
    intro i
    change v (AddSubgroup.inclusion h (bH i)) = (intDiagonal d (cH (bH i)), 0)
    rw [he i]
    apply Prod.ext
    · funext j
      change bJ.repr (d i • bJ (e i)) (e j) = d j * bH.repr (bH i) j
      rw [map_smul, Finsupp.smul_apply, Basis.repr_self_apply, Basis.repr_self_apply]
      by_cases hij : i = j
      · subst j; simp
      · have hh : e i ≠ e j := fun hh => hij (e.injective hh)
        simp [hij, hh]
    · apply eW.injective
      rw [map_zero]
      funext j
      change (eW (eW.symm fun j : ι => bJ.repr (d i • bJ (e i)) j.val)) j = 0
      rw [eW.apply_symm_apply, map_smul, Finsupp.smul_apply, Basis.repr_self_apply,
        if_neg (show e i ≠ j.val from fun heq => j.property ⟨i, heq⟩), smul_zero]
  intro x
  exact LinearMap.congr_fun hfg x

end

end EValuesFactorization
