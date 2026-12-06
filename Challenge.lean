module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.Topology.Maps.Proper.UniversallyClosed

@[expose] public section
set_option maxSynthPendingDepth 3

namespace Mathoverflow503523

open AlgebraicGeometry CategoryTheory Filter Limits Topology

/-- A map `g : E -> F` between topological spaces is universally closed (Stacks Project Tag 005O)
if `g` is continuous and, for every topological space `T` and every continuous map `h : T -> F`,
the second projection `E x_F T -> T` from the topological fiber product is a closed map. -/
def IsTopUniversallyClosed {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (g : E → F) : Prop :=
  Continuous g ∧
    ∀ (T : Type) [TopologicalSpace T] (h : T → F), Continuous h →
      IsClosedMap (fun p : {q : E × T // g q.1 = h q.2} ↦ p.1.2)

/-- A map `g : E -> F` between topological spaces is separated (Stacks Project Tag 0CY0) if `g` is
continuous and the diagonal `{p in E x_F E | p.1 = p.2}` is closed in the topological fiber product
`E x_F E`. -/
def IsTopSeparated {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (g : E → F) : Prop :=
  Continuous g ∧ IsClosed {p : {q : E × E // g q.1 = g q.2} | p.1.1 = p.1.2}

/-- Equivalence between pullback universal closedness (Stacks Project Tag 005O) and Bourbaki
properness `IsProperMap` (Stacks Project Tag 005R), with no separation assumptions on source or
target. -/
theorem isTopUniversallyClosed_iff_isProperMap {E F : Type}
    [TopologicalSpace E] [TopologicalSpace F] (g : E → F) :
    IsTopUniversallyClosed g ↔ IsProperMap g := by sorry

/-- Product characterization of `IsTopUniversallyClosed` and its equivalence with closedness plus
quasi-compact fibers (without Hausdorffness). -/
theorem isTopUniversallyClosed_iff_closed_and_compact_fibers {E F : Type}
    [TopologicalSpace E] [TopologicalSpace F] (g : E → F) :
    IsTopUniversallyClosed g ↔
      Continuous g ∧ IsClosedMap g ∧ ∀ y : F, IsCompact (g ⁻¹' {y}) := by sorry

/-- A topologically universally closed map remains universally closed after pulling back along
topological spaces in any universe level. -/
theorem IsTopUniversallyClosed.pullback_isClosedMap.{v} {E F : Type} {T : Type v}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace T]
    {g : E → F} (hg : IsTopUniversallyClosed g) {h : T → F} (hh : Continuous h) :
    IsClosedMap (fun p : {q : E × T // g q.1 = h q.2} ↦ p.1.2) := by sorry

/-- The underlying point set of the `K`-analytification of a `K`-scheme `pX : X -> Spec K`,
realized as the type of `K`-scheme sections `Spec K -> X` of `pX`. -/
def FieldAnalytification (K : Type) [Field K] {X : Scheme.{0}}
    (pX : X ⟶ Spec (.of K)) : Type :=
  {x : Spec (.of K) ⟶ X // x ≫ pX = 𝟙 (Spec (.of K))}

/-- Evaluation of a local regular section `a in Gamma(X, U)` at a `K`-valued point `x : Spec K -> X`
factoring through an open subscheme `U <= X`, obtained from
`Gamma(X, U) -> Gamma(Spec K, top) ~= K`. -/
noncomputable def evalFieldSection (K : Type) [Field K] {X : Scheme.{0}}
    (x : Spec (.of K) ⟶ X) (U : X.Opens)
    (hx : (⊤ : (Spec (.of K)).Opens) ≤ x ⁻¹ᵁ U) (a : Γ(X, U)) : K :=
  (Scheme.ΓSpecIso (.of K)).hom.hom ((x.appLE U ⊤ hx).hom a)

/-- The pointwise-evaluation topology on the chart `U(K) <= FieldAnalytification K pX` attached to
an open subscheme `U <= X` and a topological field `K`. -/
noncomputable abbrev fieldChartTopology (K : Type) [Field K] [TopologicalSpace K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (U : X.Opens) :
    TopologicalSpace {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} :=
  TopologicalSpace.induced (fun u (a : Γ(X, U)) ↦ evalFieldSection K u.1.1 U u.2 a)
    Pi.topologicalSpace

/-- The global `K`-analytic topology on `FieldAnalytification K pX`, glued across all affine open
subschemes `U <= X` by taking the finest topology making every affine chart inclusion continuous. -/
noncomputable instance instTopologicalSpaceFieldAnalytification (K : Type) [Field K]
    [TopologicalSpace K] {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) :
    TopologicalSpace (FieldAnalytification K pX) :=
  ⨆ U : {V : X.Opens // IsAffineOpen V},
    TopologicalSpace.coinduced Subtype.val (fieldChartTopology K pX U.1)

/-- The `K`-analytified map induced by a morphism `f : X -> Y` of `K`-schemes satisfying
`f >> pY = pX`. -/
noncomputable def fieldAnalytificationMap (K : Type) [Field K] {X Y : Scheme.{0}}
    {pX : X ⟶ Spec (.of K)} {pY : Y ⟶ Spec (.of K)}
    (f : X ⟶ Y) (hf : f ≫ pY = pX)
    (x : FieldAnalytification K pX) : FieldAnalytification K pY :=
  ⟨x.1 ≫ f, (Category.assoc x.1 f pY).trans ((congrArg (x.1 ≫ ·) hf).trans x.2)⟩

/-- The canonical comparison map `iota_X : FieldAnalytification K pX -> X` sending a `K`-point
`x : Spec K -> X` to the image of the unique prime ideal `bot` of `K`. -/
noncomputable def toZariski (K : Type) [Field K] {X : Scheme.{0}}
    (pX : X ⟶ Spec (.of K)) (x : FieldAnalytification K pX) : X :=
  x.1.base (⊥ : PrimeSpectrum K)

/-- The complex analytification `X^an` of a `C`-scheme `pX : X -> Spec C` (SGA 1, Expose XII,
1.1-1.2), realized as `FieldAnalytification C pX` equipped with its glued Euclidean topology. -/
abbrev ComplexAnalytification {X : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) : Type :=
  FieldAnalytification ℂ pX

/-- The complex analytification `f^an : X^an -> Y^an` of a morphism `f : X -> Y` of `C`-schemes. -/
noncomputable abbrev complexAnalytificationMap {X Y : Scheme.{0}}
    {pX : X ⟶ Spec (.of ℂ)} {pY : Y ⟶ Spec (.of ℂ)}
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    ComplexAnalytification pX → ComplexAnalytification pY :=
  fieldAnalytificationMap ℂ f hf

/-- Every affine open subscheme `U <= X` induces a topological open embedding of its evaluation
chart `U(K)` into the global `K`-analytification `FieldAnalytification K pX`, with open range
`{x | toZariski K pX x in U}`. -/
theorem affineChart_isOpenEmbedding (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) {U : X.Opens} (hU : IsAffineOpen U) :
    @Topology.IsOpenEmbedding
      {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U}
      (FieldAnalytification K pX)
      (fieldChartTopology K pX U)
      (instTopologicalSpaceFieldAnalytification K pX)
      Subtype.val := by sorry

/-- The canonical comparison map `toZariski K pX : FieldAnalytification K pX -> X` is continuous. -/
theorem toZariski_continuous (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) :
    Continuous (toZariski K pX) := by sorry

/-- Functoriality of `K`-analytification: every morphism `f : X -> Y` of `K`-schemes induces a
continuous map `fieldAnalytificationMap K f hf` (with no finite-type hypothesis). -/
theorem fieldAnalytificationMap_continuous (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X Y : Scheme.{0}} {pX : X ⟶ Spec (.of K)} {pY : Y ⟶ Spec (.of K)}
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    Continuous (fieldAnalytificationMap K f hf) := by sorry

/-- Evaluating the top-section map of `Spec.map psi : Spec K -> Spec A` against
the global-section isomorphism on `Spec A` recovers the underlying ring homomorphism `psi`. -/
theorem specMap_appLE_top_eq (K : Type) [Field K] (A : Type) [CommRing A]
    (ψ : CommRingCat.of A ⟶ CommRingCat.of K) :
    (Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map ψ).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (.of K)).hom = ψ := by sorry

/-- Any `K`-scheme section `x : Spec K -> Spec A` induces a `K`-algebra homomorphism on global
sections. -/
theorem affineSection_appLE_commutes (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A]
    (x : FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K A)))) (c : K) :
    ((Scheme.ΓSpecIso (.of A)).inv ≫ x.1.appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (.of K)).hom).hom (algebraMap K A c) = c := by sorry

/-- Reconstructing a morphism `x : Spec K -> Spec A` from its induced map on global sections
recovers `x`. -/
theorem affineSection_specMap_leftInv (K : Type) [Field K] (A : Type) [CommRing A]
    (f : Spec (.of K) ⟶ Spec (.of A)) :
    Spec.map (CommRingCat.ofHom
      ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appLE ⊤ ⊤ le_top ≫
        (Scheme.ΓSpecIso (.of K)).hom).hom) = f := by sorry

/-- Canonical equivalence between the `K`-analytification of an affine `K`-scheme `Spec A` and the
type `A ->a[K] K` of `K`-algebra homomorphisms. -/
noncomputable def affineAnalytificationEquiv (K : Type) [Field K] (A : Type) [CommRing A]
    [Algebra K A] :
    FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K A))) ≃ (A →ₐ[K] K) :=
  { toFun := fun x ↦
      { toRingHom :=
          ((Scheme.ΓSpecIso (.of A)).inv ≫ x.1.appLE ⊤ ⊤ le_top ≫
            (Scheme.ΓSpecIso (.of K)).hom).hom
        commutes' := affineSection_appLE_commutes K A x }
    invFun := fun φ ↦
      ⟨Spec.map (CommRingCat.ofHom φ.toRingHom),
        (Spec.map_comp (CommRingCat.ofHom (algebraMap K A))
          (CommRingCat.ofHom φ.toRingHom)).symm.trans
          ((congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))).trans
            (Spec.map_id (.of K)))⟩
    left_inv := fun x ↦ Subtype.ext (affineSection_specMap_leftInv K A x.1)
    right_inv := fun φ ↦
      AlgHom.ext (ConcreteCategory.congr_hom
        (specMap_appLE_top_eq K A (CommRingCat.ofHom φ.toRingHom))) }

/-- Exact agreement with the SGA 1, Expose XII, 1.1-1.2 affine model: for any surjective
`K`-algebra presentation `pi : K[T_1, ..., T_n] ->a[K] A`, evaluating on the coordinate generators
`pi(T_j)` is a topological closed embedding of `(Spec A)(K)` into `K^n` with exact image the closed
common zero locus `V(ker pi) <= K^n` (independent of presentation, allowing nilpotents in `A`). -/
theorem affinePresentation_isClosedEmbedding (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K]
    {A : Type} [CommRing A] [Algebra K A] {n : ℕ}
    (π : MvPolynomial (Fin n) K →ₐ[K] A) (hπ : Function.Surjective π) :
    let coords : FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K A))) →
        (Fin n → K) :=
      fun x j ↦ affineAnalytificationEquiv K A x (π (MvPolynomial.X j))
    Topology.IsClosedEmbedding coords ∧
      Set.range coords =
        {v : Fin n → K | ∀ P ∈ RingHom.ker π.toRingHom, MvPolynomial.eval v P = 0} := by sorry

/-- The `K`-analytification of affine `n`-space `A^n_K = Spec K[T_1, ..., T_n]` is canonically
homeomorphic to `K^n` with its product topology. -/
noncomputable def affineSpaceAnalytificationHomeomorph (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] (n : ℕ) :
    FieldAnalytification K
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))) ≃ₜ (Fin n → K) :=
  { toFun := fun x j ↦
      affineAnalytificationEquiv K (MvPolynomial (Fin n) K) x (MvPolynomial.X j)
    invFun := fun v ↦
      (affineAnalytificationEquiv K (MvPolynomial (Fin n) K)).symm (MvPolynomial.aeval v)
    left_inv := fun _ ↦
      (affineAnalytificationEquiv K (MvPolynomial (Fin n) K)).injective
        (((affineAnalytificationEquiv K (MvPolynomial (Fin n) K)).apply_symm_apply _).trans
          (MvPolynomial.algHom_ext fun j ↦ MvPolynomial.aeval_X _ j))
    right_inv := fun v ↦
      funext fun j ↦
        (AlgHom.congr_fun
          ((affineAnalytificationEquiv K (MvPolynomial (Fin n) K)).apply_symm_apply
            (MvPolynomial.aeval (R := K) v)) (MvPolynomial.X j)).trans
          (MvPolynomial.aeval_X v j)
    continuous_toFun :=
      (affinePresentation_isClosedEmbedding K (AlgHom.id K (MvPolynomial (Fin n) K))
        Function.surjective_id).1.continuous
    continuous_invFun :=
      (affinePresentation_isClosedEmbedding K (AlgHom.id K (MvPolynomial (Fin n) K))
        Function.surjective_id).1.isInducing.continuous_iff.mpr
        (continuous_id.congr fun v ↦ funext fun j ↦
          ((AlgHom.congr_fun
            ((affineAnalytificationEquiv K (MvPolynomial (Fin n) K)).apply_symm_apply
              (MvPolynomial.aeval (R := K) v)) (MvPolynomial.X j)).trans
            (MvPolynomial.aeval_X v j)).symm) }

/-- Continuity of the canonical map from the topological fiber product `X(K) x_{S(K)} Y(K)` to
the `K`-analytification of the scheme fiber product `X x_S Y`. -/
theorem pullbackAnalytification_inv_continuous (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X Y S : Scheme.{0}} {pX : X ⟶ Spec (.of K)} {pY : Y ⟶ Spec (.of K)}
    {pS : S ⟶ Spec (.of K)} (f : X ⟶ S) (g : Y ⟶ S)
    (hf : f ≫ pS = pX) (hg : g ≫ pS = pY) :
    @Continuous
      {r : FieldAnalytification K pX × FieldAnalytification K pY //
        fieldAnalytificationMap K f hf r.1 = fieldAnalytificationMap K g hg r.2}
      (FieldAnalytification K (pullback.fst f g ≫ pX))
      instTopologicalSpaceSubtype
      (instTopologicalSpaceFieldAnalytification K (pullback.fst f g ≫ pX))
      (fun q ↦
        ⟨pullback.lift q.1.1.1 q.1.2.1 (congrArg Subtype.val q.2),
          (Category.assoc _ (pullback.fst f g) pX).symm.trans
            ((congrArg (· ≫ pX) (pullback.lift_fst _ _ _)).trans q.1.1.2)⟩) := by sorry

/-- Compatibility with arbitrary scheme fiber products (SGA 1, Expose XII, 1.2): for any two
morphisms `f : X -> S` and `g : Y -> S` of `K`-schemes, the `K`-analytification of `X x_S Y` is
canonically homeomorphic to the topological fiber product `X(K) x_{S(K)} Y(K)`. -/
noncomputable def pullbackAnalytificationHomeomorph (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X Y S : Scheme.{0}} {pX : X ⟶ Spec (.of K)} {pY : Y ⟶ Spec (.of K)}
    {pS : S ⟶ Spec (.of K)} (f : X ⟶ S) (g : Y ⟶ S)
    (hf : f ≫ pS = pX) (hg : g ≫ pS = pY) :
    FieldAnalytification K (pullback.fst f g ≫ pX) ≃ₜ
      {q : FieldAnalytification K pX × FieldAnalytification K pY //
        fieldAnalytificationMap K f hf q.1 = fieldAnalytificationMap K g hg q.2} :=
  { toFun := fun z ↦
      ⟨(fieldAnalytificationMap K (pullback.fst f g) rfl z,
        fieldAnalytificationMap K (pullback.snd f g)
          ((congrArg (pullback.snd f g ≫ ·) hg.symm).trans
            ((Category.assoc (pullback.snd f g) g pS).symm.trans
              ((congrArg (· ≫ pS) pullback.condition.symm).trans
                ((Category.assoc (pullback.fst f g) f pS).trans
                  (congrArg (pullback.fst f g ≫ ·) hf))))) z),
        Subtype.ext ((Category.assoc z.1 (pullback.fst f g) f).trans
          ((congrArg (z.1 ≫ ·) pullback.condition).trans
            (Category.assoc z.1 (pullback.snd f g) g).symm))⟩
    invFun := fun q ↦
      ⟨pullback.lift q.1.1.1 q.1.2.1 (congrArg Subtype.val q.2),
        (Category.assoc _ (pullback.fst f g) pX).symm.trans
          ((congrArg (· ≫ pX) (pullback.lift_fst _ _ _)).trans q.1.1.2)⟩
    left_inv := fun _ ↦ Subtype.ext (pullback.hom_ext
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
    right_inv := fun _ ↦
      Subtype.ext (Prod.ext (Subtype.ext (pullback.lift_fst _ _ _))
        (Subtype.ext (pullback.lift_snd _ _ _)))
    continuous_toFun :=
      Continuous.subtype_mk
        ((fieldAnalytificationMap_continuous K (pullback.fst f g) rfl).prodMk
          (fieldAnalytificationMap_continuous K (pullback.snd f g)
            ((congrArg (pullback.snd f g ≫ ·) hg.symm).trans
              ((Category.assoc (pullback.snd f g) g pS).symm.trans
                ((congrArg (· ≫ pS) pullback.condition.symm).trans
                  ((Category.assoc (pullback.fst f g) f pS).trans
                    (congrArg (pullback.fst f g ≫ ·) hf)))))))
        (fun z ↦ Subtype.ext ((Category.assoc z.1 _ f).trans
          ((congrArg (z.1 ≫ ·) pullback.condition).trans (Category.assoc z.1 _ g).symm)))
    continuous_invFun := pullbackAnalytification_inv_continuous K f g hf hg }

/-- The maximal ideal of `I -> K` consisting of functions vanishing along an ultrafilter `U`. -/
def ultraZeroIdeal (K : Type) [Field K] {I : Type} (𝒰 : Ultrafilter I) : Ideal (I → K) :=
  { carrier := {z : I → K | {i : I | z i = 0} ∈ (𝒰 : Filter I)}
    add_mem' := fun ha hb ↦
      Filter.mem_of_superset (Filter.inter_mem ha hb)
        (fun _ ⟨hai, hbi⟩ ↦ (congrArg₂ (· + ·) hai hbi).trans (add_zero 0))
    zero_mem' := Filter.Eventually.of_forall fun _ ↦ rfl
    smul_mem' := fun c {a} ha ↦
      Filter.mem_of_superset ha
        (fun i (hai : a i = 0) ↦ (congrArg (c i * ·) hai).trans (mul_zero (c i))) }

/-- The ultrapower field `K_U = (I -> K) / ultraZeroIdeal K U`. -/
abbrev UltraField (K : Type) [Field K] {I : Type} (𝒰 : Ultrafilter I) : Type :=
  (I → K) ⧸ ultraZeroIdeal K 𝒰

/-- The ideal `ultraZeroIdeal K U` of functions vanishing along an ultrafilter `U` is maximal. -/
theorem ultraZeroIdeal_isMaximal (K : Type) [Field K] {I : Type} (𝒰 : Ultrafilter I) :
    (ultraZeroIdeal K 𝒰).IsMaximal := by sorry

/-- Field structure on the ultrapower `UltraField K U`. -/
noncomputable instance instFieldUltraField (K : Type) [Field K] {I : Type}
    (𝒰 : Ultrafilter I) : Field (UltraField K 𝒰) :=
  @Ideal.Quotient.field _ _ (ultraZeroIdeal K 𝒰) (ultraZeroIdeal_isMaximal K 𝒰)

/-- The `K`-subalgebra `O_U <= UltraField K U` of `U`-bounded classes in the ultrapower of a
normed field `K`. -/
noncomputable def boundedUltraSubalgebra (K : Type) [NormedField K] {I : Type}
    (𝒰 : Ultrafilter I) : Subalgebra K (UltraField K 𝒰) :=
  { carrier := {q : UltraField K 𝒰 |
      ∃ (z : I → K) (M : ℝ), Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) z = q ∧
        {i : I | ‖z i‖ ≤ M} ∈ (𝒰 : Filter I)}
    mul_mem' := fun {_ _} ⟨z₁, M₁, hz₁, hM₁⟩ ⟨z₂, M₂, hz₂, hM₂⟩ ↦
      ⟨z₁ * z₂, max M₁ 0 * max M₂ 0,
        (map_mul (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)) z₁ z₂).trans
          (congrArg₂ (· * ·) hz₁ hz₂),
        Filter.mem_of_superset (Filter.inter_mem hM₁ hM₂) fun i ⟨h₁, h₂⟩ ↦
          (norm_mul (z₁ i) (z₂ i)).le.trans
            (mul_le_mul (h₁.trans (le_max_left M₁ 0)) (h₂.trans (le_max_left M₂ 0))
              (norm_nonneg _) (le_max_right M₁ 0))⟩
    one_mem' := ⟨1, ‖(1 : K)‖, rfl, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
    add_mem' := fun {_ _} ⟨z₁, M₁, hz₁, hM₁⟩ ⟨z₂, M₂, hz₂, hM₂⟩ ↦
      ⟨z₁ + z₂, M₁ + M₂,
        (map_add (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)) z₁ z₂).trans
          (congrArg₂ (· + ·) hz₁ hz₂),
        Filter.mem_of_superset (Filter.inter_mem hM₁ hM₂) fun i ⟨h₁, h₂⟩ ↦
          (norm_add_le (z₁ i) (z₂ i)).trans (add_le_add h₁ h₂)⟩
    zero_mem' := ⟨0, 0, rfl, Filter.Eventually.of_forall fun _ ↦ norm_zero.le⟩
    algebraMap_mem' := fun c ↦
      ⟨fun _ ↦ c, ‖c‖, rfl, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩ }

/-- The bounded ultrapower valuation ring `O_U` of a normed field `K` along an ultrafilter `U`. -/
abbrev BoundedUltraRing (K : Type) [NormedField K] {I : Type} (𝒰 : Ultrafilter I) : Type :=
  boundedUltraSubalgebra K 𝒰

/-- Unconditional Chow-free preservation of universal closedness over any locally compact normed
field `K`: for arbitrary `K`-schemes `X` and `Y` (with no finite-type, separatedness,
quasi-separatedness, or Noetherian assumptions) and any universally closed `K`-morphism
`f : X -> Y`, the induced map `fieldAnalytificationMap K f hf : X(K) -> Y(K)` is topologically
universally closed (Stacks Project Tag 005O). -/
theorem universallyClosed_preserved_of_properSpace (K : Type) [NormedField K] [ProperSpace K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [UniversallyClosed f] :
    IsTopUniversallyClosed (fieldAnalytificationMap K f hf) := by sorry

/-- Unconditional complex preservation: for arbitrary `C`-schemes `X` and `Y` and any universally
closed `C`-morphism `f : X -> Y`, the complex analytification `f^an : X^an -> Y^an` is topologically
universally closed (with no finite-type or separatedness hypotheses). -/
theorem universallyClosed_implies_analytification_universallyClosed
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [UniversallyClosed f] :
    IsTopUniversallyClosed (complexAnalytificationMap f hf) := by sorry

/-- A fixed nonprincipal ultrafilter on `Nat` refining the cofinite filter `Filter.atTop`, used to
form a single countable bounded ultrapower test valuation ring. -/
noncomputable def natNonprincipalUltrafilter : Ultrafilter ℕ :=
  Ultrafilter.of (atTop : Filter ℕ)

/-- The single countable ultrapower field `K^Nat / m_U` of a field `K` along
`natNonprincipalUltrafilter`. -/
abbrev CountableUltraField (K : Type) [Field K] : Type :=
  UltraField K natNonprincipalUltrafilter

/-- The single countable bounded ultrapower valuation ring `O_U <= CountableUltraField K` of a
normed field `K` along `natNonprincipalUltrafilter`. -/
abbrev CountableUltraRing (K : Type) [NormedField K] : Type :=
  BoundedUltraRing K natNonprincipalUltrafilter

/-- Existence of diagonal lifts for a scheme morphism `f : X -> Y` against the single fixed
countable bounded ultrapower valuation ring `(CountableUltraRing K, CountableUltraField K)`. -/
def HasCountableUltraExistence (K : Type) [NormedField K] {X Y : Scheme.{0}} (f : X ⟶ Y) : Prop :=
  ∀ (ξ : Spec (.of (CountableUltraField K)) ⟶ X)
    (η : Spec (.of (CountableUltraRing K)) ⟶ Y),
    Spec.map (CommRingCat.ofHom
      (algebraMap (CountableUltraRing K) (CountableUltraField K))) ≫ η = ξ ≫ f →
    ∃ l : Spec (.of (CountableUltraRing K)) ⟶ X,
      Spec.map (CommRingCat.ofHom
        (algebraMap (CountableUltraRing K) (CountableUltraField K))) ≫ l = ξ ∧
      l ≫ f = η

/-- Uniqueness of diagonal lifts for a scheme morphism `f : X -> Y` against the single fixed
countable bounded ultrapower valuation ring `(CountableUltraRing K, CountableUltraField K)`. -/
def HasCountableUltraUniqueness (K : Type) [NormedField K] {X Y : Scheme.{0}} (f : X ⟶ Y) : Prop :=
  ∀ (l₁ l₂ : Spec (.of (CountableUltraRing K)) ⟶ X),
    Spec.map (CommRingCat.ofHom
      (algebraMap (CountableUltraRing K) (CountableUltraField K))) ≫ l₁ =
    Spec.map (CommRingCat.ofHom
      (algebraMap (CountableUltraRing K) (CountableUltraField K))) ≫ l₂ →
    l₁ ≫ f = l₂ ≫ f → l₁ = l₂

/-- Combined existence and uniqueness of diagonal lifts against the single fixed countable bounded
ultrapower valuation ring `(CountableUltraRing K, CountableUltraField K)`. -/
def HasCountableUltraCriterion (K : Type) [NormedField K] {X Y : Scheme.{0}} (f : X ⟶ Y) : Prop :=
  HasCountableUltraExistence K f ∧ HasCountableUltraUniqueness K f

/-- Algebraic structure of the single countable bounded ultrapower ring: it is a valuation ring
with fraction field `CountableUltraField K`, equipped with a surjective standard-part `K`-algebra
homomorphism onto `K` whose kernel is its unique maximal ideal. -/
theorem countableUltraRing_isValuationRing (K : Type) [NormedField K] [ProperSpace K] :
    ValuationRing (CountableUltraRing K) ∧
      IsFractionRing (CountableUltraRing K) (CountableUltraField K) ∧
      ∃ st : CountableUltraRing K →ₐ[K] K,
        Function.Surjective st ∧
        ∀ r : CountableUltraRing K, IsUnit r ↔ st r ≠ 0 := by sorry

/-- Hilbert Nullstellensatz bijection: for every scheme `X` locally of finite type over an
algebraically closed field `K`, `toZariski` maps `X(K)` injectively onto the set of Zariski-closed
points of `X`. -/
theorem toZariski_injective_and_range_closedPoints (K : Type) [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX] :
    Function.Injective (toZariski K pX) ∧
      Set.range (toZariski K pX) = {z : X | IsClosed ({z} : Set X)} := by sorry

/-- SGA 1, Expose XII, Corollary 2.3: for any scheme `X` locally of finite type over a locally
compact algebraically closed nontrivially normed field `K`, a locally constructible subset `E` of
`X` is Zariski-closed if and only if its preimage in `X(K)` is closed for the `K`-analytic
topology. -/
theorem isClosed_iff_analytification_isClosed_of_isLocallyConstructible (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX]
    {E : Set X} (hE : IsLocallyConstructible E) :
    IsClosed E ↔ IsClosed (toZariski K pX ⁻¹' E) := by sorry

/-- Complete characterization over any locally compact algebraically closed nontrivially normed
field `K`: a quasi-compact morphism `f : X -> Y` between schemes locally of finite type over `K`
is universally closed if and only if its `K`-analytification is topologically universally closed. -/
theorem universallyClosed_iff_fieldAnalytification_of_isAlgClosed (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f] :
    UniversallyClosed f ↔ IsTopUniversallyClosed (fieldAnalytificationMap K f hf) := by sorry

/-- Main theorem answering MathOverflow 503523 (Elias Guisado Villalgordo): a quasi-compact
morphism `f : X -> Y` locally of finite type between schemes locally of finite type over `C` is
universally closed in the category of schemes if and only if its complex analytification `f^an`
is topologically universally closed. -/
theorem mo_503523 {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [LocallyOfFiniteType f] [QuasiCompact f] :
    UniversallyClosed f ↔ IsTopUniversallyClosed (complexAnalytificationMap f hf) := by sorry

/-- Compact-preimage equivalence (without any separatedness assumption on `X` or `Y`): for any
morphism `f : X -> Y` between schemes locally of finite type over a locally compact normed field
`K`, `f^an` is topologically universally closed if and only if the preimage under `f^an` of every
compact subset of `Y(K)` is compact in `X(K)`. -/
theorem isTopUniversallyClosed_iff_isCompact_preimage (K : Type) [NormedField K] [ProperSpace K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    IsTopUniversallyClosed (fieldAnalytificationMap K f hf) ↔
      ∀ C : Set (FieldAnalytification K pY),
        IsCompact C → IsCompact (fieldAnalytificationMap K f hf ⁻¹' C) := by sorry

/-- Seven-way characterization of universal closedness under complex analytification for any
quasi-compact morphism `f : X -> Y` between schemes locally of finite type over `C`, including the
single-base-change criterion along `C = (A^1_C)^an`, Bourbaki properness, compact preimages, and
the single-valuation-ring valuative criterion over `CountableUltraRing C`. -/
theorem universallyClosed_analytification_tfae
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f] :
    List.TFAE
      [UniversallyClosed f,
       IsTopUniversallyClosed (complexAnalytificationMap f hf),
       IsProperMap (complexAnalytificationMap f hf),
       IsClosedMap (complexAnalytificationMap f hf) ∧
         ∀ y, IsCompact (complexAnalytificationMap f hf ⁻¹' {y}),
       IsClosedMap (Prod.map (complexAnalytificationMap f hf) (id : ℂ → ℂ)),
       ∀ C : Set (ComplexAnalytification pY),
         IsCompact C → IsCompact (complexAnalytificationMap f hf ⁻¹' C),
       HasCountableUltraExistence ℂ f] := by sorry

/-- Absolute specialization over `Spec C` (without separatedness): a finite-type `C`-scheme `X`
has universally closed structure morphism `pX : X -> Spec C` if and only if `X^an` is quasi-compact
(`CompactSpace`). -/
theorem universallyClosed_base_iff_compactSpace
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType pX] [QuasiCompact pX] :
    UniversallyClosed pX ↔ CompactSpace (ComplexAnalytification pX) := by sorry

/-- Complete characterization for arbitrary morphisms between schemes locally of finite type over
`C` (dropping the a priori quasi-compactness assumption): `f` is universally closed if and only if
`f` is quasi-compact and `f^an` is topologically universally closed. -/
theorem universallyClosed_iff_quasiCompact_and_analytification
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    UniversallyClosed f ↔
      QuasiCompact f ∧ IsTopUniversallyClosed (complexAnalytificationMap f hf) := by sorry

/-- Sharpness of quasi-compactness: `f : coprod_{n : Nat} Spec C -> A^1_C` sending the `n`-th
point to `n in C` is locally of finite type and separated between schemes locally of finite type
over `C`, and its analytification `f^an` is both topologically universally closed and topologically
separated (closed embedding `Nat -> C`), yet `f` is neither quasi-compact nor closed nor universally
closed. -/
theorem nonQuasiCompact_counterexample :
    ∃ (X Y : Scheme.{0}) (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
      (f : X ⟶ Y) (hf : f ≫ pY = pX),
      LocallyOfFiniteType pX ∧ LocallyOfFiniteType pY ∧
      LocallyOfFiniteType f ∧ IsSeparated f ∧
      IsTopUniversallyClosed (complexAnalytificationMap f hf) ∧
      IsTopSeparated (complexAnalytificationMap f hf) ∧
      ¬ QuasiCompact f ∧ ¬ IsClosedMap f.base ∧ ¬ UniversallyClosed f := by sorry

/-- Unconditional preservation of separatedness: for every topological `T1` field `K` (with
continuous inversion) and every separated morphism `f : X -> Y` of arbitrary `K`-schemes, the
induced map `f(K) : X(K) -> Y(K)` is topologically separated. -/
theorem isSeparated_preserved (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [IsSeparated f] :
    IsTopSeparated (fieldAnalytificationMap K f hf) := by sorry

/-- Separatedness comparison over any locally compact algebraically closed nontrivially normed
field `K` (SGA 1, Expose XII, Proposition 3.1): a `K`-morphism `f : X -> Y` between `K`-schemes
locally of finite type (with no quasi-compactness hypothesis on `f`) is separated if and only if
`f(K) : X(K) -> Y(K)` is topologically separated. -/
theorem isSeparated_iff_fieldAnalytification_of_isAlgClosed (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    IsSeparated f ↔ IsTopSeparated (fieldAnalytificationMap K f hf) := by sorry

/-- Three-way characterization of separatedness for any `C`-morphism `f : X -> Y` between
`C`-schemes locally of finite type (with no quasi-compactness hypothesis on `f`), combining
SGA 1, Expose XII, Proposition 3.1 with uniqueness of lifts against the single countable bounded
ultrapower valuation ring `(CountableUltraRing C, CountableUltraField C)`. -/
theorem isSeparated_analytification_tfae
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    List.TFAE
      [IsSeparated f,
       IsTopSeparated (complexAnalytificationMap f hf),
       HasCountableUltraUniqueness ℂ f] := by sorry

/-- A `C`-scheme `X` locally of finite type is separated over `Spec C` if and only if its complex
analytification `X^an` is Hausdorff (`T2Space`). -/
theorem isSeparated_base_iff_t2Space
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType pX] :
    IsSeparated pX ↔ T2Space (ComplexAnalytification pX) := by sorry

/-- Chow-free four-way characterization of properness (SGA 1, Expose XII, Proposition 3.2) for any
`C`-morphism `f : X -> Y` between `C`-schemes locally of finite type, obtained by intersecting the
universal-closedness and separatedness equivalences together with the combined single-valuation-ring
criterion against `(CountableUltraRing C, CountableUltraField C)`. -/
theorem isProper_analytification_tfae
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    List.TFAE
      [IsProper f,
       QuasiCompact f ∧ IsTopUniversallyClosed (complexAnalytificationMap f hf) ∧
         IsTopSeparated (complexAnalytificationMap f hf),
       QuasiCompact f ∧ IsProperMap (complexAnalytificationMap f hf) ∧
         IsTopSeparated (complexAnalytificationMap f hf),
       QuasiCompact f ∧ HasCountableUltraCriterion ℂ f] := by sorry

/-- Chow-free properness comparison for finite-type morphisms over `C` (SGA 1, Expose XII,
Proposition 3.2): a quasi-compact `C`-morphism `f : X -> Y` between `C`-schemes locally of finite
type is proper if and only if `f^an` is both topologically universally closed and topologically
separated. -/
theorem isProper_iff_analytification
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [hqc : QuasiCompact f] :
    IsProper f ↔
      IsTopUniversallyClosed (complexAnalytificationMap f hf) ∧
        IsTopSeparated (complexAnalytificationMap f hf) := by sorry

/-- A finite-type `C`-scheme `X` is proper over `Spec C` if and only if its complex analytification
`X^an` is compact and Hausdorff. -/
theorem isProper_base_iff_compactSpace_and_t2Space
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType pX] [QuasiCompact pX] :
    IsProper pX ↔
      CompactSpace (ComplexAnalytification pX) ∧ T2Space (ComplexAnalytification pX) := by sorry

/-- Complex projective `n`-space `Proj C[X_0, ..., X_n]` with the standard total-degree grading. -/
noncomputable def projectiveSpace (n : ℕ) : Scheme.{0} :=
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

/-- The canonical structure morphism from complex projective `n`-space to `Spec C`. -/
noncomputable def projectiveSpaceToSpec (n : ℕ) : projectiveSpace n ⟶ Spec (.of ℂ) :=
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  AlgebraicGeometry.Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom
      (Algebra.ofId ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)).toRingHom)

/-- For every `n : Nat`, complex projective `n`-space is proper over `Spec C` and its complex
analytification is compact and Hausdorff. -/
theorem projectiveSpace_analytification_compact_t2 (n : ℕ) :
    IsProper (projectiveSpaceToSpec n) ∧
      CompactSpace (ComplexAnalytification (projectiveSpaceToSpec n)) ∧
      T2Space (ComplexAnalytification (projectiveSpaceToSpec n)) := by sorry

/-- Surjectivity comparison for quasi-compact morphisms between `C`-schemes locally of finite type:
`f` is surjective on scheme-theoretic points if and only if `f^an` is surjective. -/
theorem surjective_iff_analytification_surjective
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f] :
    Function.Surjective f.base ↔ Function.Surjective (complexAnalytificationMap f hf) := by sorry

/-- Closure comparison for locally constructible sets (SGA 1, Expose XII, Corollary 2.2): on any
scheme `Y` locally of finite type over a locally compact algebraically closed nontrivially normed
field `K`, the `K`-analytic closure of the preimage of a locally constructible set `E` equals the
preimage of its Zariski closure. -/
theorem closure_analytification_eq_preimage_closure (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {Y : Scheme.{0}} (pY : Y ⟶ Spec (.of K)) [LocallyOfFiniteType pY]
    {E : Set Y} (hE : IsLocallyConstructible E) :
    closure (toZariski K pY ⁻¹' E) = toZariski K pY ⁻¹' closure E := by sorry

/-- Dominant-morphism comparison for quasi-compact morphisms between `C`-schemes locally of finite
type: `f` has Zariski-dense image if and only if `f^an` has analytically dense image. -/
theorem denseRange_iff_analytification_denseRange
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f] :
    DenseRange f.base ↔ DenseRange (complexAnalytificationMap f hf) := by sorry

/-- Contrast between closedness and universal closedness on the complex affine line: the structure
morphism `Spec C[T] -> Spec C` is of finite type, separated, and closed both Zariski-theoretically
and complex-analytically, yet fails to be universally closed on either side and has non-compact
analytification. -/
theorem affineLine_closed_not_universallyClosed :
    let pA : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of ℂ) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
    LocallyOfFiniteType pA ∧
      QuasiCompact pA ∧
      IsSeparated pA ∧
      IsClosedMap pA.base ∧
      IsClosedMap (complexAnalytificationMap pA (Category.comp_id pA)) ∧
      IsTopSeparated (complexAnalytificationMap pA (Category.comp_id pA)) ∧
      ¬ UniversallyClosed pA ∧
      ¬ IsTopUniversallyClosed (complexAnalytificationMap pA (Category.comp_id pA)) ∧
      ¬ CompactSpace (ComplexAnalytification pA) := by sorry

/-- The scheme obtained by doubling a scheme `X` along an open subscheme `U`, constructed as the
pushout of two copies of the open immersion `U.iota : U.toScheme -> X`. -/
noncomputable def doubleScheme (X : Scheme.{0}) (U : X.Opens) : Scheme.{0} :=
  Limits.pushout U.ι U.ι

/-- The first open-branch inclusion `X -> doubleScheme X U`. -/
noncomputable def doubleInl (X : Scheme.{0}) (U : X.Opens) : X ⟶ doubleScheme X U :=
  Limits.pushout.inl U.ι U.ι

/-- The second open-branch inclusion `X -> doubleScheme X U`. -/
noncomputable def doubleInr (X : Scheme.{0}) (U : X.Opens) : X ⟶ doubleScheme X U :=
  Limits.pushout.inr U.ι U.ι

/-- The canonical fold morphism `doubleScheme X U -> X` collapsing both branches via `id X`. -/
noncomputable def doubleFold (X : Scheme.{0}) (U : X.Opens) : doubleScheme X U ⟶ X :=
  Limits.pushout.desc (𝟙 X) (𝟙 X) rfl

/-- For every scheme `X` and every open subscheme `U` of `X`, the fold morphism
`doubleFold X U : doubleScheme X U -> X` is universally closed, quasi-compact, and locally of finite
type. -/
theorem doubleFold_universallyClosed (X : Scheme.{0}) (U : X.Opens) :
    UniversallyClosed (doubleFold X U) ∧
      QuasiCompact (doubleFold X U) ∧
      LocallyOfFiniteType (doubleFold X U) := by sorry

/-- Whenever `X` is reduced and `U` is a dense proper open subscheme of `X`, the fold morphism
`doubleFold X U : doubleScheme X U -> X` is non-separated (and therefore non-proper). -/
theorem doubleFold_not_isSeparated (X : Scheme.{0}) [IsReduced X] (U : X.Opens)
    (hdense : Dense (U : Set X)) (hne : U ≠ ⊤) :
    ¬ IsSeparated (doubleFold X U) := by sorry

/-- Relative non-separated universally closed witness over `C`: the fold morphism from the affine
line with doubled origin onto `A^1_C` is finite-type and universally closed (both algebraically and
complex-analytically), yet neither separated nor proper, and the total space `(A^1_dbl)^an` is
neither Hausdorff nor compact. -/
theorem doubledAffineLine_fold_witness :
    ∃ (X Y : Scheme.{0}) (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
      (f : X ⟶ Y) (hf : f ≫ pY = pX),
      LocallyOfFiniteType pX ∧
      LocallyOfFiniteType pY ∧
      LocallyOfFiniteType f ∧
      QuasiCompact f ∧
      UniversallyClosed f ∧
      IsTopUniversallyClosed (complexAnalytificationMap f hf) ∧
      ¬ IsSeparated f ∧
      ¬ IsTopSeparated (complexAnalytificationMap f hf) ∧
      ¬ IsProper f ∧
      ¬ T2Space (ComplexAnalytification pX) ∧
      ¬ CompactSpace (ComplexAnalytification pX) := by sorry

/-- Absolute non-separated universally closed witness over `C`: the projective line `P^1_C` with a
doubled point has finite-type universally closed structure morphism `pX : X -> Spec C` whose complex
analytification `X^an` is compact (and `pX^an` is universally closed), yet `pX` is neither
separated nor proper, `X^an` is non-Hausdorff, and `X^an` contains a compact non-closed subset. -/
theorem doubledProjectiveLine_witness :
    ∃ (X : Scheme.{0}) (pX : X ⟶ Spec (.of ℂ)),
      LocallyOfFiniteType pX ∧
      QuasiCompact pX ∧
      UniversallyClosed pX ∧
      IsTopUniversallyClosed (complexAnalytificationMap pX (Category.comp_id pX)) ∧
      CompactSpace (ComplexAnalytification pX) ∧
      ¬ IsSeparated pX ∧
      ¬ IsTopSeparated (complexAnalytificationMap pX (Category.comp_id pX)) ∧
      ¬ IsProper pX ∧
      ¬ T2Space (ComplexAnalytification pX) ∧
      ∃ C : Set (ComplexAnalytification pX), IsCompact C ∧ ¬ IsClosed C := by sorry

/-- A topological field `K` preserves universal closedness under `K`-analytification if every
universally closed `K`-morphism `f : X -> Y` between arbitrary `K`-schemes induces a topologically
universally closed map `f(K) : X(K) -> Y(K)`. -/
def PreservesUniversalClosedness (K : Type) [Field K] [TopologicalSpace K] : Prop :=
  ∀ {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    (f : X ⟶ Y) (hf : f ≫ pY = pX),
    UniversallyClosed f → IsTopUniversallyClosed (fieldAnalytificationMap K f hf)

/-- Every locally compact normed field `K` (Archimedean or non-Archimedean, algebraically closed or
not) unconditionally preserves universal closedness under `K`-analytification. -/
theorem preservesUniversalClosedness_of_properSpace (K : Type) [NormedField K] [ProperSpace K] :
    PreservesUniversalClosedness K := by sorry

/-- A topological field `K` reflects universal closedness for finite-type morphisms under
`K`-analytification if every finite-type `K`-morphism `f : X -> Y` between `K`-schemes locally of
finite type whose induced map `f(K) : X(K) -> Y(K)` is topologically universally closed is
algebraically universally closed. -/
def ReflectsFiniteTypeUniversalClosedness (K : Type) [Field K] [TopologicalSpace K] : Prop :=
  ∀ {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [LocallyOfFiniteType f] [QuasiCompact f],
    IsTopUniversallyClosed (fieldAnalytificationMap K f hf) → UniversallyClosed f

/-- The homogenized norm form `F_P(x, y) = sum_{j = 0}^d a_j x^j y^{d - j}` in `K[x, y]` attached to
a univariate polynomial `P(T) = sum_{j = 0}^d a_j T^j` of degree `d = P.natDegree`. -/
noncomputable def normHomogPoly {K : Type} [Field K] (P : Polynomial K) :
    MvPolynomial (Fin 2) K :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    MvPolynomial.C (P.coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (P.natDegree - j)

/-- The inhomogeneous affine norm-curve polynomial `G_P(x, y) = F_P(x, y) - x^{d - 1}` in `K[x, y]`
attached to `P in K[T]` of degree `d = P.natDegree`. -/
noncomputable def normCurvePoly {K : Type} [Field K] (P : Polynomial K) :
    MvPolynomial (Fin 2) K :=
  normHomogPoly P - MvPolynomial.X 0 ^ (P.natDegree - 1)

/-- All-characteristic geometric irreducibility of `normCurvePoly P`: for every field `K`, every
monic irreducible polynomial `P in K[T]` with `2 <= P.natDegree`, and every field extension `L / K`
(without separability or characteristic hypotheses), `G_P(x, y) = F_P(x, y) - x^{d - 1}` remains
irreducible in `L[x, y]`, and the quotient `L[x, y] / (G_P)` is an integral domain. -/
theorem normCurvePoly_geometricallyIrreducible {K : Type} [Field K] {P : Polynomial K}
    (hPmon : P.Monic) (hPirr : Irreducible P) (hd : 2 ≤ P.natDegree)
    (L : Type) [Field L] [Algebra K L] :
    Irreducible (MvPolynomial.map (algebraMap K L) (normCurvePoly P)) ∧
      IsDomain (MvPolynomial (Fin 2) L ⧸
        Ideal.span {MvPolynomial.map (algebraMap K L) (normCurvePoly P)}) := by sorry

/-- All-characteristic norm-curve counterexample to reflection over non-algebraically-closed locally
compact nontrivially normed fields: for every monic irreducible polynomial `P in K[T]` of degree
`d >= 2`, the affine plane curve `C_P = Spec (K[x, y] / (F_P(x, y) - x^{d - 1}))` is of finite type,
separated, and geometrically integral over `K`, and its `K`-point space `C_P(K)` is compact,
Hausdorff, and infinite (so `pC(K)` is surjective, universally closed, and separated), yet the
base change of `pC` to `A^1_K` fails to be closed, so `pC` is neither universally closed nor proper.
-/
theorem normCurve_counterexample (K : Type) [NontriviallyNormedField K] [ProperSpace K]
    (P : Polynomial K) (hPmon : P.Monic) (hPirr : Irreducible P) (hd : 2 ≤ P.natDegree) :
    let A := MvPolynomial (Fin 2) K ⧸ Ideal.span {normCurvePoly P}
    let pC : Spec (.of A) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K A))
    LocallyOfFiniteType pC ∧
      QuasiCompact pC ∧
      IsSeparated pC ∧
      IsDomain A ∧
      (∀ (L : Type) [Field L] [Algebra K L],
        IsDomain (MvPolynomial (Fin 2) L ⧸
          Ideal.span {MvPolynomial.map (algebraMap K L) (normCurvePoly P)})) ∧
      CompactSpace (FieldAnalytification K pC) ∧
      T2Space (FieldAnalytification K pC) ∧
      Infinite (FieldAnalytification K pC) ∧
      Function.Surjective (fieldAnalytificationMap K pC (Category.comp_id pC)) ∧
      IsTopUniversallyClosed (fieldAnalytificationMap K pC (Category.comp_id pC)) ∧
      IsTopSeparated (fieldAnalytificationMap K pC (Category.comp_id pC)) ∧
      ¬ IsClosedMap
        (pullback.snd pC (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))).base ∧
      ¬ UniversallyClosed pC ∧
      ¬ IsProper pC := by sorry

/-- Exact field dichotomy for reflection of universal closedness across all locally compact
nontrivially normed fields `K`: whereas preservation holds unconditionally for every such `K`,
reflection for finite-type morphisms holds if and only if `K` is algebraically closed. -/
theorem universalClosedness_reflection_iff_isAlgClosed (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] :
    ReflectsFiniteTypeUniversalClosedness K ↔ IsAlgClosed K := by sorry

/-- Concrete real-algebraic counterexample over `R` (`P(T) = T^2 + 1`): the affine plane circle
`C_R = Spec (R[x, y] / (x^2 + y^2 - x))` is of finite type, separated, and geometrically integral
over `R`, with `C_R(R)` homeomorphic to the compact Euclidean circle
`{(x, y) in R^2 : (x - 1/2)^2 + y^2 = 1/4}` (compact, Hausdorff, infinite, with universally closed
and separated projection to `(Spec R)(R)`), yet `C_R -> Spec R` has non-closed pullback to `A^1_R`
and is neither universally closed nor proper. -/
theorem realCircle_counterexample :
    let G : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0
    let A := MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {G}
    let pC : Spec (.of A) ⟶ Spec (.of ℝ) := Spec.map (CommRingCat.ofHom (algebraMap ℝ A))
    LocallyOfFiniteType pC ∧
      QuasiCompact pC ∧
      IsSeparated pC ∧
      IsDomain A ∧
      (∀ (L : Type) [Field L] [Algebra ℝ L],
        IsDomain (MvPolynomial (Fin 2) L ⧸
          Ideal.span {MvPolynomial.map (algebraMap ℝ L) G})) ∧
      Nonempty (FieldAnalytification ℝ pC ≃ₜ
        {q : ℝ × ℝ // (q.1 - 1 / 2) ^ 2 + q.2 ^ 2 = 1 / 4}) ∧
      CompactSpace (FieldAnalytification ℝ pC) ∧
      T2Space (FieldAnalytification ℝ pC) ∧
      Infinite (FieldAnalytification ℝ pC) ∧
      Function.Surjective (fieldAnalytificationMap ℝ pC (Category.comp_id pC)) ∧
      IsTopUniversallyClosed (fieldAnalytificationMap ℝ pC (Category.comp_id pC)) ∧
      IsTopSeparated (fieldAnalytificationMap ℝ pC (Category.comp_id pC)) ∧
      ¬ IsClosedMap
        (pullback.snd pC (Spec.map (CommRingCat.ofHom (algebraMap ℝ (Polynomial ℝ))))).base ∧
      ¬ UniversallyClosed pC ∧
      ¬ IsProper pC := by sorry

end Mathoverflow503523

end
