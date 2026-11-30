import EValuesFactorization.HopfPointTower
import WideE.PVTorsor

/-! Compatible points give compatible affine torsor coordinates for Proposition 3.
A scalar section of a relative chart gives the tensor coordinates used in Proposition 5. -/

namespace EValuesFactorization

open scoped TensorProduct

noncomputable section

universe u

section PointedNaturality

variable {k S T H J : Type*} [CommRing k] [CommRing S] [CommRing T] [CommRing H] [CommRing J]
  [Algebra k S] [Algebra k T] [Algebra k H] [Algebra k J]

/-- The orbit charts from compatible points intertwine an equivariant pair of
coordinate maps. -/
theorem pointedTorsorEquiv_natural
    (ρ : S →ₐ[k] S ⊗[k] H) (σ : T →ₐ[k] T ⊗[k] J)
    (p : S →ₐ[k] k) (q : T →ₐ[k] k)
    (hρ : Function.Bijective (StrictEUnit.torsorCanonical ρ))
    (hσ : Function.Bijective (StrictEUnit.torsorCanonical σ))
    (f : S →ₐ[k] T) (j : H →ₐ[k] J)
    (hpoint : q.comp f = p) (hcoaction : σ.comp f = (Algebra.TensorProduct.map f j).comp ρ) :
    (StrictEUnit.pointedTorsorEquiv σ q hσ).toAlgHom.comp f =
      j.comp (StrictEUnit.pointedTorsorEquiv ρ p hρ).toAlgHom := by
  let pEval := StrictEUnit.pointTensorEval p H
  let qEval := StrictEUnit.pointTensorEval q J
  have hEval : qEval.comp (Algebra.TensorProduct.map f j) = j.comp pEval := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change StrictEUnit.pointTensorEval q J (f a ⊗ₜ[k] j b) =
      j (StrictEUnit.pointTensorEval p H (a ⊗ₜ[k] b))
    rw [StrictEUnit.pointTensorEval_tmul, StrictEUnit.pointTensorEval_tmul, map_smul]
    exact congrArg (fun c : k => c • j b) (DFunLike.congr_fun hpoint a)
  apply AlgHom.ext
  intro x
  change qEval (σ (f x)) = j (pEval (ρ x))
  exact (congrArg qEval (DFunLike.congr_fun hcoaction x)).trans
    (DFunLike.congr_fun hEval (ρ x))

end PointedNaturality

section AffineCharts

variable {k S T H J : Type u} [Field k] [CommRing S] [CommRing T] [CommRing H] [CommRing J]
  [Algebra k S] [Algebra k T] [HopfAlgebra k H] [HopfAlgebra k J]

private theorem affineCanonical_bijective (X : WideE.AffineHopfTorsor k k S H) :
    Function.Bijective (StrictEUnit.torsorCanonical X.coaction) := by
  have h : (StrictEUnit.torsorCanonical X.coaction).restrictScalars k =
      StrictEUnit.relativeCandidateCanonical X.coaction :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  change Function.Bijective ((StrictEUnit.torsorCanonical X.coaction).restrictScalars k)
  rw [h]
  exact X.canonical_bijective

/-- Trivialize an affine torsor over the ground field using a specified rational point. -/
def affineTorsorChartOfPoint (X : WideE.AffineHopfTorsor k k S H) (p : S →ₐ[k] k) : S ≃ₐ[k] H :=
  StrictEUnit.pointedTorsorEquiv X.coaction p (affineCanonical_bijective X)

/-- The point chart transports the torsor action to the group comultiplication. -/
theorem affineTorsorChartOfPoint_coaction (X : WideE.AffineHopfTorsor k k S H) (p : S →ₐ[k] k) :
    (Bialgebra.comulAlgHom k H).comp (affineTorsorChartOfPoint X p).toAlgHom =
      (Algebra.TensorProduct.map (affineTorsorChartOfPoint X p).toAlgHom (AlgHom.id k H)).comp
        X.coaction := by
  apply AlgHom.ext
  intro x
  exact (StrictEUnit.pointedTorsorEquiv_coaction X.coaction p
    (affineCanonical_bijective X) X.coassociative x).symm

/-- Equivariant transitions are given by group maps in charts from compatible points. -/
theorem affineTorsorChartOfPoint_natural
    (X : WideE.AffineHopfTorsor k k S H) (Y : WideE.AffineHopfTorsor k k T J)
    (f : S →ₐ[k] T) (j : H →ₐ[k] J)
    (hcoaction : Y.coaction.comp f = (Algebra.TensorProduct.map f j).comp X.coaction)
    (p : S →ₐ[k] k) (q : T →ₐ[k] k) (hpoint : q.comp f = p) :
    (affineTorsorChartOfPoint Y q).toAlgHom.comp f =
      j.comp (affineTorsorChartOfPoint X p).toAlgHom :=
  pointedTorsorEquiv_natural X.coaction Y.coaction p q
    (affineCanonical_bijective X) (affineCanonical_bijective Y) f j hpoint hcoaction

/-- An injective equivariant transition of integral finite-type torsors lifts every
rational point of the earlier chart. -/
theorem affineTorsorPointRestriction_surjective
    [IsAlgClosed k] [Algebra.FiniteType k S] [Algebra.FiniteType k T] [IsDomain T]
    (X : WideE.AffineHopfTorsor k k S H) (Y : WideE.AffineHopfTorsor k k T J)
    (f : S →ₐ[k] T) (hf : Function.Injective f) (j : H →ₐc[k] J)
    (h : Y.coaction.comp f = (Algebra.TensorProduct.map f (j : H →ₐ[k] J)).comp X.coaction) :
    Function.Surjective (fun q : T →ₐ[k] k => q.comp f) := by
  letI : IsDomain S := Function.Injective.isDomain f.toRingHom hf
  obtain ⟨p₀⟩ := StrictEUnit.nonempty_algebraic_point (k := k) (S := S)
  obtain ⟨q₀⟩ := StrictEUnit.nonempty_algebraic_point (k := k) (S := T)
  let a := affineTorsorChartOfPoint X p₀
  let b := affineTorsorChartOfPoint Y q₀
  let g : H →ₐ[k] J := b.toAlgHom.comp (f.comp a.symm.toAlgHom)
  have hg (x : S) : g (a x) = b (f x) := by
    change b (f (a.symm (a x))) = b (f x)
    rw [AlgEquiv.symm_apply_apply]
  have hmaps :
      (Algebra.TensorProduct.map b.toAlgHom (AlgHom.id k J)).comp
        (Algebra.TensorProduct.map f (j : H →ₐ[k] J)) =
      (Algebra.TensorProduct.map g (j : H →ₐ[k] J)).comp
        (Algebra.TensorProduct.map a.toAlgHom (AlgHom.id k H)) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rw [show g (a.toAlgHom x) = b.toAlgHom (f x) from hg x]
  have hcoact : (Bialgebra.comulAlgHom k J).comp g =
      (Algebra.TensorProduct.map g (j : H →ₐ[k] J)).comp (Bialgebra.comulAlgHom k H) := by
    apply AlgHom.ext
    intro z
    obtain ⟨x, rfl⟩ := a.surjective z
    change Bialgebra.comulAlgHom k J (g (a x)) =
      Algebra.TensorProduct.map g (j : H →ₐ[k] J) (Bialgebra.comulAlgHom k H (a x))
    rw [hg]
    calc
      Bialgebra.comulAlgHom k J (b (f x)) =
          Algebra.TensorProduct.map b.toAlgHom (AlgHom.id k J) (Y.coaction (f x)) :=
        DFunLike.congr_fun (affineTorsorChartOfPoint_coaction Y q₀) (f x)
      _ = Algebra.TensorProduct.map b.toAlgHom (AlgHom.id k J)
          (Algebra.TensorProduct.map f (j : H →ₐ[k] J) (X.coaction x)) :=
        congrArg (Algebra.TensorProduct.map b.toAlgHom (AlgHom.id k J)) (DFunLike.congr_fun h x)
      _ = Algebra.TensorProduct.map g (j : H →ₐ[k] J)
          (Algebra.TensorProduct.map a.toAlgHom (AlgHom.id k H) (X.coaction x)) :=
        DFunLike.congr_fun hmaps (X.coaction x)
      _ = _ := congrArg (Algebra.TensorProduct.map g (j : H →ₐ[k] J))
        (DFunLike.congr_fun (affineTorsorChartOfPoint_coaction X p₀) x).symm
  letI : IsDomain J := Function.Injective.isDomain b.symm.toRingEquiv.toRingHom b.symm.injective
  letI : Algebra.FiniteType k H := X.group_finiteType
  letI : Algebra.FiniteType k J := Y.group_finiteType
  have hgInj : Function.Injective g := b.injective.comp (hf.comp a.symm.injective)
  have hs := pointRestriction_surjective_of_equivariant_hopf_coordinates g hgInj j hcoact
  intro p
  obtain ⟨q, hq⟩ := hs (p.comp a.symm.toAlgHom)
  refine ⟨q.comp b.toAlgHom, AlgHom.ext fun x => ?_⟩
  change q (b (f x)) = p x
  rw [← hg]
  have hx : q (g (a x)) = p (a.symm (a x)) := DFunLike.congr_fun hq (a x)
  rw [hx, AlgEquiv.symm_apply_apply]

end AffineCharts

section Stages

variable {k E : Type u} [Field k] [IsAlgClosed k] [CommRing E] [IsDomain E] [Algebra k E]

/-- A tower of embedded torsor algebras with equivariant inclusions has coherent
charts through any prescribed initial point. -/
theorem exists_coherentSubalgebraTorsorCharts
    (D : ℕ → Subalgebra k E) (hD : Monotone D)
    [∀ n, Algebra.FiniteType k (D n)]
    (H : ℕ → Type u) [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
    (X : ∀ n, WideE.AffineHopfTorsor k k (D n) (H n))
    (j : ∀ n, H n →ₐc[k] H (n + 1))
    (h : ∀ n, (X (n + 1)).coaction.comp (Subalgebra.inclusion (hD n.le_succ)) =
      (Algebra.TensorProduct.map (Subalgebra.inclusion (hD n.le_succ))
        (j n : H n →ₐ[k] H (n + 1))).comp (X n).coaction)
    (p₀ : D 0 →ₐ[k] k) :
    ∃ p : ∀ n, D n →ₐ[k] k, p 0 = p₀ ∧
      (∀ n, (p (n + 1)).comp (Subalgebra.inclusion (hD n.le_succ)) = p n) ∧
      ∀ n, (affineTorsorChartOfPoint (X (n + 1)) (p (n + 1))).toAlgHom.comp
        (Subalgebra.inclusion (hD n.le_succ)) =
        (j n : H n →ₐ[k] H (n + 1)).comp (affineTorsorChartOfPoint (X n) (p n)).toAlgHom := by
  let f (n : ℕ) : D n →ₐ[k] D (n + 1) := Subalgebra.inclusion (hD n.le_succ)
  have hs (n : ℕ) :
      Function.Surjective (fun q : D (n + 1) →ₐ[k] k => q.comp (f n)) :=
    affineTorsorPointRestriction_surjective (X n) (X (n + 1))
      (f n) (Subalgebra.inclusion_injective _) (j n) (h n)
  obtain ⟨p, hp₀, hp⟩ := exists_compatiblePoints_of_surjective (fun n => D n) f p₀ hs
  exact ⟨p, hp₀, hp, fun n => affineTorsorChartOfPoint_natural
    (X n) (X (n + 1)) (f n) (j n : H n →ₐ[k] H (n + 1)) (h n) (p n) (p (n + 1)) (hp n)⟩

end Stages

section ScalarStages

variable {k A B S H E : Type*}
  [CommRing k] [CommRing A] [CommRing B] [CommRing S] [CommRing H] [CommRing E]
  [Algebra k A] [Algebra k B] [Algebra k S] [Algebra k H]
  [Algebra A B] [Algebra A S] [IsScalarTower k A B] [IsScalarTower k A S]
  [Algebra B E]
  (chart : (S ⊗[k] H) ≃ₐ[S] (S ⊗[A] S)) (s : S →ₐ[A] B)

/-- A section over the new base identifies the scalar extension of a relative torsor
with the scalar extension of its group algebra. -/
def scalarStageChartOfSection : (B ⊗[A] S) ≃ₐ[B] B ⊗[k] H :=
  let pulledChart := WideE.componentTorsorChart (A := B) chart
  let point := (WideE.componentSections A B S).symm s
  StrictEUnit.pointedTorsorEquiv (StrictEUnit.inverseMultiplicationCoaction pulledChart)
    point (StrictEUnit.relativeCandidateCanonical_bijective (k := B) pulledChart)

variable (realize : (B ⊗[A] S) →ₐ[B] E)

/-- The section of a finite stage transports its realization to a tensor stage. -/
def scalarSplitStageMap : (B ⊗[k] H) →ₐ[B] E :=
  realize.comp (scalarStageChartOfSection chart s).symm.toAlgHom

/-- Injectivity of the base change realization transfers to the tensor stage. -/
theorem scalarSplitStageMap_injective (h : Function.Injective realize) :
    Function.Injective (scalarSplitStageMap chart s realize) :=
  h.comp (scalarStageChartOfSection chart s).symm.injective

/-- The image of the stage tensor product is generated over the scalar base by
the image of its original coordinate algebra. -/
theorem scalarSplitStageMap_range :
    (scalarSplitStageMap chart s realize).range =
      Algebra.adjoin B (Set.range (fun x : S => realize ((1 : B) ⊗ₜ[A] x))) := by
  have hrange : (scalarSplitStageMap chart s realize).range = realize.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(scalarStageChartOfSection chart s).symm x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨scalarStageChartOfSection chart s x,
        congrArg realize ((scalarStageChartOfSection chart s).symm_apply_apply x)⟩
  rw [hrange]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => exact realize.map_zero.symm ▸ (Algebra.adjoin B _).zero_mem
    | tmul b x =>
      have hscalar : realize (b ⊗ₜ[A] (1 : S)) = algebraMap B E b := realize.commutes b
      have hab : b ⊗ₜ[A] x = (b ⊗ₜ[A] (1 : S)) * ((1 : B) ⊗ₜ[A] x) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hab, map_mul]
      change realize (b ⊗ₜ[A] (1 : S)) * realize ((1 : B) ⊗ₜ[A] x) ∈ Algebra.adjoin B _
      rw [hscalar]
      exact (Algebra.adjoin B _).mul_mem ((Algebra.adjoin B _).algebraMap_mem b)
        (Algebra.subset_adjoin ⟨x, rfl⟩)
    | add x y hx hy =>
      rw [map_add]
      exact (Algebra.adjoin B _).add_mem hx hy
  · apply Algebra.adjoin_le
    rintro _ ⟨x, rfl⟩
    exact ⟨(1 : B) ⊗ₜ[A] x, rfl⟩

/-- Compatible sections, coactions, and realizations give compatible tensor stage maps. -/
theorem scalarSplitStageMap_natural
    {A' T J : Type*} [CommRing A'] [CommRing T] [CommRing J]
    [Algebra k A'] [Algebra k T] [Algebra k J] [Algebra A' B] [Algebra A' T]
    [IsScalarTower k A' B] [IsScalarTower k A' T]
    (chart' : (T ⊗[k] J) ≃ₐ[T] (T ⊗[A'] T)) (s' : T →ₐ[A'] B)
    (realize' : (B ⊗[A'] T) →ₐ[B] E)
    (f : (B ⊗[A] S) →ₐ[B] B ⊗[A'] T) (j : H →ₐ[k] J)
    (hpoint : ((WideE.componentSections A' B T).symm s').comp f =
      (WideE.componentSections A B S).symm s)
    (hcoaction :
      let ρ := StrictEUnit.inverseMultiplicationCoaction
        (WideE.componentTorsorChart (A := B) chart)
      let σ := StrictEUnit.inverseMultiplicationCoaction
        (WideE.componentTorsorChart (A := B) chart')
      σ.comp f = (Algebra.TensorProduct.map f
        (Algebra.TensorProduct.map (AlgHom.id B B) j)).comp ρ)
    (hrealize : realize'.comp f = realize) :
    (scalarSplitStageMap chart' s' realize').comp (Algebra.TensorProduct.map (AlgHom.id B B) j) =
      scalarSplitStageMap chart s realize := by
  let c := scalarStageChartOfSection chart s
  let c' := scalarStageChartOfSection chart' s'
  let jB := Algebra.TensorProduct.map (AlgHom.id B B) j
  let pulledChart := WideE.componentTorsorChart (A := B) chart
  let pulledChart' := WideE.componentTorsorChart (A := B) chart'
  have hc : c'.toAlgHom.comp f = jB.comp c.toAlgHom :=
    pointedTorsorEquiv_natural
      (StrictEUnit.inverseMultiplicationCoaction pulledChart)
      (StrictEUnit.inverseMultiplicationCoaction pulledChart')
      ((WideE.componentSections A B S).symm s) ((WideE.componentSections A' B T).symm s')
      (StrictEUnit.relativeCandidateCanonical_bijective (k := B) pulledChart)
      (StrictEUnit.relativeCandidateCanonical_bijective (k := B) pulledChart') f jB hpoint hcoaction
  apply AlgHom.ext
  intro x
  change realize' (c'.symm (jB x)) = realize (c.symm x)
  have hx : jB x = c' (f (c.symm x)) := by
    have hc' : c' (f (c.symm x)) = jB (c (c.symm x)) := DFunLike.congr_fun hc (c.symm x)
    rw [c.apply_symm_apply] at hc'
    exact hc'.symm
  rw [hx, c'.symm_apply_apply]
  exact DFunLike.congr_fun hrealize (c.symm x)

end ScalarStages

end

end EValuesFactorization
