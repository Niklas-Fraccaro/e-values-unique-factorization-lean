import EValuesFactorization.RittRefinement
import Mathlib.RingTheory.Smooth.Basic
import WideE.KummerCoordinates

/-! Smith coordinates and smooth transitions for finite exponent lattices. -/

namespace EValuesFactorization

noncomputable section

section Lattices

variable {G : Type*} [AddCommGroup G]

/-- A directed exhaustion contains each finitely generated exponent subgroup
in a single stage. -/
theorem exists_exponentStage_of_fg {I : Type*} (A : I → AddSubgroup G)
    (hd : Directed (· ≤ ·) A) (hc : ∀ x : G, ∃ i, x ∈ A i)
    {H : AddSubgroup G} (hH : H.FG) : ∃ i, H ≤ A i := by
  classical
  obtain ⟨s, rfl⟩ := hH
  have h : ∃ i, ∀ x ∈ s, x ∈ A i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨i, _⟩ := hc 0
      exact ⟨i, by simp⟩
    | insert x s hxs ih =>
      obtain ⟨i, hi⟩ := hc x
      obtain ⟨j, hj⟩ := ih
      obtain ⟨l, hil, hjl⟩ := hd i j
      exact ⟨l, fun y hy => (Finset.mem_insert.mp hy).elim
        (fun he => he.symm ▸ hil hi) (fun ht => hjl (hj y ht))⟩
  obtain ⟨i, hi⟩ := h
  exact ⟨i, (AddSubgroup.closure_le _).mpr hi⟩

variable [NoZeroSMulDivisors ℤ G]

/-- A finite exponent-lattice inclusion is diagonal in integral bases, with
one nonzero integer for each constrained coordinate. -/
theorem exists_exponentStage_smith_basis {H J : AddSubgroup G}
    (h : H ≤ J) (hJ : J.FG) :
    ∃ (n m : ℕ) (bH : Basis (Fin n) ℤ H) (bJ : Basis (Fin m) ℤ J)
      (e : Fin n ↪ Fin m) (d : Fin n → ℤ),
      (∀ i, d i ≠ 0) ∧
      ∀ i, AddSubgroup.inclusion h (bH i) = d i • bJ (e i) := by
  obtain ⟨m, ⟨b⟩⟩ := addSubgroup_exists_fin_basis J hJ
  let N := (H.addSubgroupOf J).toIntSubmodule
  let c : N ≃ₗ[ℤ] H := (AddSubgroup.addSubgroupOfEquivOfLe h).toIntLinearEquiv
  obtain ⟨n, s⟩ := N.smithNormalForm b
  refine ⟨n, m, s.bN.map c, s.bM, s.f, s.a, ?_, ?_⟩
  · intro i hz
    apply s.bN.ne_zero i
    apply Subtype.ext
    rw [s.snf i, hz, zero_smul]
    rfl
  · intro i
    rw [Basis.map_apply]
    exact s.snf i

end Lattices

section Divided

local notation "k" => WideE.AlgebraicComplex

/-- A directed exhaustive exponent family eventually contains every divided
finite lattice. -/
theorem exists_exponentStage_of_divided {I : Type*} (A : I → AddSubgroup k)
    (hd : Directed (· ≤ ·) A) (hc : ∀ x : k, ∃ i, x ∈ A i)
    {H : AddSubgroup k} (hH : H.FG) (n : ℕ) (hn : 0 < n) :
    ∃ i, dividedExponents H n ≤ A i := by
  letI : AddGroup.FG H := (AddGroup.fg_iff_addSubgroup_fg H).mpr hH
  let e := (dividedExponentsEquiv H n hn).symm
  have hD : (dividedExponents H n).FG :=
    (AddGroup.fg_iff_addSubgroup_fg _).mp (AddGroup.fg_of_surjective (f := e.toAddMonoidHom) e.surjective)
  exact exists_exponentStage_of_fg A hd hc hD

end Divided

section SquareZeroUnits

variable {B : Type*} [CommRing B]

private theorem units_quotient_surjective (I : Ideal B) (hI : I ^ 2 = ⊥) :
    Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom) := by
  intro v
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (v : B ⧸ I)
  have hrU := (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩).mp
    (hr.symm ▸ v.isUnit)
  refine ⟨hrU.unit, Units.ext ?_⟩
  change Ideal.Quotient.mk I (hrU.unit : B) = (v : B ⧸ I)
  rw [IsUnit.unit_spec, hr]

private theorem add_pow_squareZero (r d : B) (hd : d ^ 2 = 0) (n : ℕ) :
    (r + d) ^ n = r ^ n + (n : B) * r ^ (n - 1) * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ (r + d), ih]
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      linear_combination ((n : B) + 1) * r ^ n * hd

private theorem exists_lift_pow_unit (I : Ideal B) (hI : I ^ 2 = ⊥) {n : ℕ}
    (hn : IsUnit (n : B)) (b : Bˣ) (v : (B ⧸ I)ˣ)
    (hv : v ^ n = Units.map (Ideal.Quotient.mk I).toMonoidHom b) :
    ∃ u : Bˣ, Units.map (Ideal.Quotient.mk I).toMonoidHom u = v ∧ u ^ n = b := by
  obtain ⟨r, hr⟩ := units_quotient_surjective I hI v
  have hrn : Ideal.Quotient.mk I ((r : B) ^ n) = Ideal.Quotient.mk I (b : B) := by
    change (Units.map (Ideal.Quotient.mk I).toMonoidHom (r ^ n) : B ⧸ I) =
      (Units.map (Ideal.Quotient.mk I).toMonoidHom b : B ⧸ I)
    rw [map_pow, hr, hv]
  let w := (hn.mul (r.isUnit.pow (n - 1))).unit
  have hw : (w : B) = (n : B) * (r : B) ^ (n - 1) := IsUnit.unit_spec _
  let d := (↑w⁻¹ : B) * ((b : B) - (r : B) ^ n)
  have hd : d ∈ I := by
    apply I.mul_mem_left
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, hrn, sub_self]
  have hd2 : d ^ 2 = 0 := by
    have h := Ideal.pow_mem_pow hd 2
    rw [hI, Submodule.mem_bot] at h
    exact h
  have hxq : Ideal.Quotient.mk I ((r : B) + d) = (v : B ⧸ I) := by
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hd, add_zero]
    exact congrArg Units.val hr
  have hxU := (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩).mp
    (hxq.symm ▸ v.isUnit)
  refine ⟨hxU.unit, Units.ext ?_, Units.ext ?_⟩
  · change Ideal.Quotient.mk I (hxU.unit : B) = (v : B ⧸ I)
    rw [IsUnit.unit_spec, hxq]
  · change (hxU.unit : B) ^ n = ↑b
    have hd' : (w : B) * d = (b : B) - (r : B) ^ n := by simp [d, ← mul_assoc]
    rw [IsUnit.unit_spec, add_pow_squareZero _ _ hd2 n, ← hw, hd']
    ring

/-- A prescribed integral power of a unit can be lifted across a square-zero
ideal when the absolute value of the exponent is invertible. -/
theorem exists_lift_zpow_unit (I : Ideal B) (hI : I ^ 2 = ⊥) {n : ℤ}
    (hn : IsUnit (n.natAbs : B)) (b : Bˣ) (v : (B ⧸ I)ˣ)
    (hv : v ^ n = Units.map (Ideal.Quotient.mk I).toMonoidHom b) :
    ∃ u : Bˣ, Units.map (Ideal.Quotient.mk I).toMonoidHom u = v ∧ u ^ n = b := by
  cases n with
  | ofNat n =>
    change v ^ (n : ℤ) = _ at hv
    rw [zpow_natCast] at hv
    simpa only [zpow_natCast] using (exists_lift_pow_unit (n := n) I hI hn b v hv)
  | negSucc n =>
    have he : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    have hv' : v ^ (n + 1) = Units.map (Ideal.Quotient.mk I).toMonoidHom b⁻¹ := by
      simpa only [he, zpow_neg, zpow_natCast, inv_inv, map_inv] using congrArg Inv.inv hv
    obtain ⟨u, hu, hpow⟩ := exists_lift_pow_unit (n := n + 1) I hI hn b⁻¹ v hv'
    exact ⟨u, hu, by rw [he, zpow_neg, zpow_natCast, hpow, inv_inv]⟩

end SquareZeroUnits

section BasisMaps

variable {k B G ι : Type*} [CommRing k] [CommRing B] [Algebra k B] [AddCommGroup G]

/-- A lattice monomial regarded as a unit of its group algebra. -/
def latticeMonomial (k G : Type*) [CommRing k] [AddCommGroup G] :
    Multiplicative G →* (AddMonoidAlgebra k G)ˣ :=
  (AddMonoidAlgebra.of k G).toHomUnits

/-- The Laurent evaluation specified by the images of lattice basis monomials. -/
def latticeBasisAlgHom (b : Basis ι ℤ G) (v : ι → Bˣ) :
    AddMonoidAlgebra k G →ₐ[k] B :=
  let φ : (ι →₀ ℤ) →+ Additive Bˣ := Finsupp.liftAddHom
    (fun i => zmultiplesHom _ (Additive.ofMul (v i)))
  AddMonoidAlgebra.lift k G B <| (Units.coeHom B).comp
    (φ.comp b.repr.toLinearMap.toAddMonoidHom).toMultiplicative''

theorem latticeBasisAlgHom_basis (b : Basis ι ℤ G) (v : ι → Bˣ) (i : ι) :
    latticeBasisAlgHom (k := k) b v (AddMonoidAlgebra.single (b i) 1) = (v i : B) := by
  rw [latticeBasisAlgHom, AddMonoidAlgebra.lift_single, one_smul]
  change ((((Finsupp.liftAddHom (fun j => zmultiplesHom _ (Additive.ofMul (v j))))
    (b.repr (b i))).toMul) : B) = (v i : B)
  rw [Basis.repr_self, Finsupp.liftAddHom_apply_single]
  change (↑(v i ^ (1 : ℤ)) : B) = (v i : B)
  rw [zpow_one]

/-- A Laurent algebra homomorphism is determined by the lattice basis monomials. -/
theorem latticeAlgHom_ext_basis (b : Basis ι ℤ G)
    {f g : AddMonoidAlgebra k G →ₐ[k] B}
    (h : ∀ i, f (AddMonoidAlgebra.single (b i) 1) = g (AddMonoidAlgebra.single (b i) 1)) :
    f = g := by
  let f' : Multiplicative G →* Bˣ := (Units.map f.toMonoidHom).comp (latticeMonomial k G)
  let g' : Multiplicative G →* Bˣ := (Units.map g.toMonoidHom).comp (latticeMonomial k G)
  have h' : f'.toAdditive''.toIntLinearMap = g'.toAdditive''.toIntLinearMap := by
    apply b.ext
    intro i
    change f' (.ofAdd (b i)) = g' (.ofAdd (b i))
    apply Units.ext
    exact h i
  apply AddMonoidAlgebra.algHom_ext
  intro a
  have hval := LinearMap.congr_fun h' a
  exact congrArg (fun u : Additive Bˣ => (u.toMul : B)) hval

private theorem formallySmooth_addMonoidAlgebra_of_basis {k G : Type u} [Field k] [AddCommGroup G]
    (b : Basis ι ℤ G) :
    Algebra.FormallySmooth k (AddMonoidAlgebra k G) := by
  constructor
  intro D _ _ I hI f
  let v (i : ι) := Units.map f.toMonoidHom (latticeMonomial k G (.ofAdd (b i)))
  have hlift (i : ι) : ∃ u : Dˣ, Units.map (Ideal.Quotient.mk I).toMonoidHom u = v i :=
    units_quotient_surjective I hI (v i)
  choose u hu using hlift
  refine ⟨latticeBasisAlgHom b u, ?_⟩
  apply latticeAlgHom_ext_basis b
  intro i
  rw [AlgHom.comp_apply, latticeBasisAlgHom_basis]
  exact congrArg Units.val (hu i)

end BasisMaps

section SmoothCoordinates

universe u

variable {k R S G H : Type u} [Field k] [CharZero k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [AddCommGroup G] [AddCommGroup H] {ι κ : Type*}

private def latticeCoordinateUnit {A G : Type*} [CommRing A] [Algebra k A] [AddCommGroup G]
    (e : AddMonoidAlgebra k G ≃ₐ[k] A) (b : Basis ι ℤ G) (i : ι) : Aˣ :=
  Units.map e.toRingHom.toMonoidHom (latticeMonomial k G (.ofAdd (b i)))

/-- A Laurent-coordinate map in which every base coordinate is a nonzero
power of a distinct target coordinate is formally smooth in characteristic zero. -/
theorem formallySmooth_of_latticeCoordinates
    (eR : AddMonoidAlgebra k G ≃ₐ[k] R) (eS : AddMonoidAlgebra k H ≃ₐ[k] S)
    (bR : Basis ι ℤ G) (bS : Basis κ ℤ H) (j : ι ↪ κ) (d : ι → ℤ)
    (hd : ∀ i, d i ≠ 0)
    (hc : ∀ i, Units.map (algebraMap R S).toMonoidHom (latticeCoordinateUnit eR bR i) =
      latticeCoordinateUnit eS bS (j i) ^ d i) : Algebra.FormallySmooth R S := by
  classical
  constructor
  intro B _ _ I hI f
  letI : Algebra k B := Algebra.compHom B (algebraMap k R)
  letI : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let q := Units.map (Ideal.Quotient.mk I).toMonoidHom
  let r (i : ι) := latticeCoordinateUnit eR bR i
  let s (i : κ) := latticeCoordinateUnit eS bS i
  let w (i : ι) := Units.map (algebraMap R B).toMonoidHom (r i)
  let v (i : κ) := Units.map f.toMonoidHom (s i)
  have hv (i : ι) : v (j i) ^ d i = q (w i) := by
    have he := congrArg (Units.map f.toMonoidHom) (hc i)
    rw [map_zpow] at he
    apply Units.ext
    exact (congrArg Units.val he).symm.trans (f.commutes (r i : R))
  have hnum (i : ι) : IsUnit ((d i).natAbs : B) := by
    rw [← map_natCast (algebraMap k B) (d i).natAbs]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (hd i)))).map
      (algebraMap k B)
  have hLift (l : κ) : ∃ u : Bˣ, q u = v l ∧ ∀ i, j i = l → u ^ d i = w i := by
    by_cases hl : l ∈ Set.range j
    · obtain ⟨i, rfl⟩ := hl
      obtain ⟨u, hu, hp⟩ := exists_lift_zpow_unit I hI (hnum i) (w i) (v (j i)) (hv i)
      refine ⟨u, hu, fun i' hi' => ?_⟩
      obtain rfl := j.injective hi'
      exact hp
    · obtain ⟨u, hu⟩ := units_quotient_surjective I hI (v l)
      exact ⟨u, hu, fun i hi => False.elim (hl ⟨i, hi⟩)⟩
  choose u hu hpow using hLift
  let gk : S →ₐ[k] B := (latticeBasisAlgHom bS u).comp eS.symm.toAlgHom
  have hgk (l : κ) : Units.map gk.toMonoidHom (s l) = u l := by
    apply Units.ext
    change gk (eS (AddMonoidAlgebra.single (bS l) 1)) = (u l : B)
    simp only [gk, AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply,
      latticeBasisAlgHom_basis]
  let jS := IsScalarTower.toAlgHom k R S
  let jB := IsScalarTower.toAlgHom k R B
  have heg : (gk.comp jS).comp eR.toAlgHom = jB.comp eR.toAlgHom := by
    apply latticeAlgHom_ext_basis bR
    intro i
    have he := congrArg (Units.map gk.toMonoidHom) (hc i)
    rw [map_zpow] at he
    change Units.map gk.toMonoidHom (Units.map (algebraMap R S).toMonoidHom (r i)) =
      Units.map gk.toMonoidHom (s (j i)) ^ d i at he
    rw [hgk, hpow (j i) i rfl] at he
    exact congrArg Units.val he
  let g : S →ₐ[R] B :=
    { gk.toRingHom with
      commutes' := fun a => by
        obtain ⟨a', rfl⟩ := eR.surjective a
        exact DFunLike.congr_fun heg a' }
  have hq : (((Ideal.Quotient.mkₐ R I).comp g).restrictScalars k).comp eS.toAlgHom =
      (f.restrictScalars k).comp eS.toAlgHom := by
    apply latticeAlgHom_ext_basis bS
    intro l
    change Ideal.Quotient.mk I (gk (eS (AddMonoidAlgebra.single (bS l) 1))) =
      f (eS (AddMonoidAlgebra.single (bS l) 1))
    rw [show gk (eS (AddMonoidAlgebra.single (bS l) 1)) = (u l : B) from
      congrArg Units.val (hgk l)]
    exact congrArg Units.val (hu l)
  refine ⟨g, AlgHom.ext fun a => ?_⟩
  obtain ⟨a', rfl⟩ := eS.surjective a
  exact DFunLike.congr_fun hq a'

end SmoothCoordinates

section ExponentialSmooth

local notation "k₀" => WideE.AlgebraicComplex

local instance latticeSmoothStageAlgebra (H : AddSubgroup k₀) :
    Algebra k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra

/-- Each finitely generated exponential stage is of finite type over the constants. -/
theorem exponentialSubgroup_finiteType {H : AddSubgroup k₀} (hH : H.FG) :
    Algebra.FiniteType k₀ (exponentialSubgroupAlgebra H) := by
  have h := (AddMonoidAlgebra.finiteType_iff_group_fg (R := k₀) (G := H)).mpr
    ((AddGroup.fg_iff_addSubgroup_fg H).mpr hH)
  exact h.equiv (exponentialSubgroupEquiv H exponentialIndependence)

set_option synthInstance.maxHeartbeats 120000 in
/-- A finitely generated exponential lattice gives a smooth algebra over the constants. -/
theorem exponentialSubgroup_smooth {H : AddSubgroup k₀} (hH : H.FG) :
    Algebra.Smooth k₀ (exponentialSubgroupAlgebra H) := by
  letI : NoZeroSMulDivisors ℤ k₀ := NoZeroSMulDivisors.int_of_charZero k₀ k₀
  obtain ⟨_, _, _, b, _, _, _, _⟩ := exists_exponentStage_smith_basis (bot_le (a := H)) hH
  letI : Algebra.FiniteType k₀ (exponentialSubgroupAlgebra H) := exponentialSubgroup_finiteType hH
  letI := formallySmooth_addMonoidAlgebra_of_basis (k := k₀) b
  exact ⟨Algebra.FormallySmooth.of_equiv (exponentialSubgroupEquiv H exponentialIndependence),
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
/-- Inclusions of finite exponential lattices in characteristic zero are smooth. -/
theorem exponentialSubgroupExtension_smooth {H J : AddSubgroup k₀}
    (h : H ≤ J) (hH : H.FG) (hJ : J.FG) :
    letI : Algebra (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
      exponentialSubgroupExtension h
    Algebra.Smooth (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) := by
  let R := exponentialSubgroupAlgebra H
  let S := exponentialSubgroupAlgebra J
  letI : Algebra R S := exponentialSubgroupExtension h
  letI : IsScalarTower k₀ R S := IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
  letI : Algebra.FiniteType k₀ R := exponentialSubgroup_finiteType hH
  letI : Algebra.FiniteType k₀ S := exponentialSubgroup_finiteType hJ
  letI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType k₀ R S
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k₀ R
  letI : NoZeroSMulDivisors ℤ k₀ := NoZeroSMulDivisors.int_of_charZero k₀ k₀
  obtain ⟨n, m, bH, bJ, j, d, hd, hdiag⟩ := exists_exponentStage_smith_basis h hJ
  let eH := exponentialSubgroupEquiv H exponentialIndependence
  let eJ := exponentialSubgroupEquiv J exponentialIndependence
  refine ⟨formallySmooth_of_latticeCoordinates eH eJ bH bJ j d hd ?_,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  intro i
  change Units.map (algebraMap R S).toMonoidHom
    (Units.map eH.toRingHom.toMonoidHom (latticeMonomial k₀ H (.ofAdd (bH i)))) =
    Units.map eJ.toRingHom.toMonoidHom (latticeMonomial k₀ J (.ofAdd (bJ (j i)))) ^ d i
  rw [← map_zpow, ← map_zpow, ← ofAdd_zsmul, ← hdiag i]
  apply Units.ext
  apply Subtype.ext
  change exponentialEval (Finsupp.mapDomain H.subtype (Finsupp.single (bH i) (1 : k₀))) =
    exponentialEval (Finsupp.mapDomain J.subtype
      (Finsupp.single (AddSubgroup.inclusion h (bH i)) (1 : k₀)))
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

end ExponentialSmooth




end

end EValuesFactorization
