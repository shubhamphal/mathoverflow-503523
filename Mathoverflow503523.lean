module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.Topology.Maps.Proper.UniversallyClosed

@[expose] public section

/-!
# Preservation and reflection of universal closedness under analytification

We resolve MathOverflow question 503523 (posed by Elias Guisado Villalgordo): for any finite-type
morphism `f : X -> Y` between `C`-schemes `X` and `Y` locally of finite type, `f` is universally
closed (Stacks Project Tag 01KB) if and only if its complex analytification `f^an : X^an -> Y^an`
(SGA 1, Expose XII, 1.1-1.2) is topologically universally closed (Stacks Project Tag 005O).

Beyond the main equivalence (`mo_503523`), this module establishes:
1. A presentation-free construction of the `K`-analytification space `FieldAnalytification K pX`
   over any topological field `K`, its exact agreement with the closed zero locus `V(I) <= K^n` for
   every finite-type affine presentation `K[T_1, ..., T_n] / I ~= A`, its continuous comparison map
   to the Zariski spectrum (a bijection onto closed points when `K` is algebraically closed and
   `pX` is locally of finite type), and compatibility with arbitrary scheme fiber products.
2. Unconditional Chow-free preservation of universal closedness over every locally compact normed
   field `K` (`universallyClosed_preserved_of_properSpace`), with no finite-type, separatedness,
   quasi-separatedness, or Noetherian hypotheses, proved via bounded ultrapower valuation rings
   and their standard-part residue maps.
3. Norm density of nonempty Zariski opens, constructible reflection of closedness (SGA 1, Expose
   XII, Corollary 2.3), filtered-colimit descent from affine finite-type base changes, the full
   seven-way equivalence for finite-type `C`-morphisms (`universallyClosed_analytification_tfae`),
   including testing on the single complex manifold `C` and testing diagonal lifts against a single
   fixed countable bounded ultrapower valuation ring, and the exact characterization
   `UniversallyClosed f <-> QuasiCompact f and IsTopUniversallyClosed f^an` for arbitrary morphisms
   with an explicit non-quasi-compact counterexample (`nonQuasiCompact_counterexample`).
4. A complete Chow-free SGA 1, Expose XII, 3.1-3.2 comparison trinity (separatedness, universal
   closedness, and properness, plus single-valuation-ring criteria, surjectivity, dominance, and
   closedness reflection), together with explicit finite-type universally closed non-separated and
   non-proper witnesses built by scheme doubling (`doubledAffineLine_fold_witness` and
   `doubledProjectiveLine_witness`, including an explicit compact non-closed subset of
   `(P^1_dbl)^an`), alongside compactness and Hausdorffness of `(P^n_C)^an` and non-universal
   closedness of `A^1_C -> Spec C`.
5. An exact field dichotomy across all locally compact nontrivially normed fields `K`
   (`universalClosedness_reflection_iff_isAlgClosed`): while preservation holds unconditionally,
   reflection for finite-type `K`-morphisms holds if and only if `K` is algebraically closed,
   witnessed for every monic irreducible polynomial `P in K[T]` of degree at least `2` by a
   geometrically integral affine plane curve `C_P` with infinite compact Hausdorff `K`-point locus
   whose structure map `C_P -> Spec K` is not universally closed (instantiated over `R` at
   `P = T^2 + 1` by the real circle `x^2 + y^2 - x = 0`).
-/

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

private lemma pullbackSnd_isClosedMap_of_isProperMap.{v} {E F : Type} {T : Type v}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace T]
    {g : E → F} (hg : IsProperMap g) {h : T → F} (hh : Continuous h) :
    IsClosedMap (fun p : {q : E × T // g q.1 = h q.2} ↦ p.1.2) := by
  intro S hS
  rw [isClosed_induced_iff] at hS
  rcases hS with ⟨S', hS', rfl⟩
  have hClosed : IsClosed (Prod.map g (id : T → T) '' S') :=
    hg.universally_closed T S' hS'
  have hEq :
      (fun p : {q : E × T // g q.1 = h q.2} ↦ p.1.2) '' (Subtype.val ⁻¹' S') =
        (fun t : T ↦ (h t, t)) ⁻¹' (Prod.map g (id : T → T) '' S') := by
    ext t
    constructor
    · rintro ⟨⟨⟨e, t'⟩, hgt⟩, heS', rfl⟩
      exact ⟨(e, t'), heS', Prod.ext hgt rfl⟩
    · rintro ⟨⟨e, t'⟩, heS', hprod⟩
      have ht : t' = t := congrArg Prod.snd hprod
      subst ht
      have hgt : g e = h t' := congrArg Prod.fst hprod
      exact ⟨⟨(e, t'), hgt⟩, heS', rfl⟩
  rw [hEq]
  exact hClosed.preimage (hh.prodMk continuous_id)

/-- Equivalence between pullback universal closedness (Stacks Project Tag 005O) and Bourbaki
properness `IsProperMap` (Stacks Project Tag 005R), with no separation assumptions on source or
target. -/
theorem isTopUniversallyClosed_iff_isProperMap {E F : Type}
    [TopologicalSpace E] [TopologicalSpace F] (g : E → F) :
    IsTopUniversallyClosed g ↔ IsProperMap g := by
  constructor
  · rintro ⟨hg, huniv⟩
    rw [isProperMap_iff_universally_closed]
    refine ⟨hg, fun Z _ ↦ ?_⟩
    have hcl := huniv (F × Z) Prod.fst continuous_fst
    let e : E × Z → {q : E × (F × Z) // g q.1 = q.2.1} :=
      fun p ↦ ⟨(p.1, (g p.1, p.2)), rfl⟩
    have he_cont : Continuous e :=
      Continuous.subtype_mk (continuous_fst.prodMk ((hg.comp continuous_fst).prodMk continuous_snd))
        (fun _ ↦ rfl)
    intro S hS
    have hpre : e ⁻¹' {q | (q.1.1, q.1.2.2) ∈ S} = S := by
      ext ⟨x, z⟩
      rfl
    have hS' : IsClosed {q : {q : E × (F × Z) // g q.1 = q.2.1} | (q.1.1, q.1.2.2) ∈ S} :=
      hS.preimage ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
    have himg :
        (fun q : {q : E × (F × Z) // g q.1 = q.2.1} ↦ q.1.2) ''
            {q | (q.1.1, q.1.2.2) ∈ S} = Prod.map g (id : Z → Z) '' S := by
      ext ⟨y, z⟩
      constructor
      · rintro ⟨⟨⟨x, ⟨y', z'⟩⟩, hxy⟩, hxS, hpair⟩
        cases hpair
        exact ⟨(x, z), hxS, Prod.ext hxy rfl⟩
      · rintro ⟨⟨x, z'⟩, hxS, hpair⟩
        have hy : g x = y := congrArg Prod.fst hpair
        have hz : z' = z := congrArg Prod.snd hpair
        subst hy
        subst hz
        exact ⟨e (x, z'), by rw [← hpre] at hxS; exact hxS, rfl⟩
    rw [← himg]
    exact hcl _ hS'
  · intro hg
    exact ⟨hg.continuous, fun T _ _ hh ↦ pullbackSnd_isClosedMap_of_isProperMap hg hh⟩

/-- Product characterization of `IsTopUniversallyClosed` and its equivalence with closedness plus
quasi-compact fibers (without Hausdorffness). -/
theorem isTopUniversallyClosed_iff_closed_and_compact_fibers {E F : Type}
    [TopologicalSpace E] [TopologicalSpace F] (g : E → F) :
    IsTopUniversallyClosed g ↔
      Continuous g ∧ IsClosedMap g ∧ ∀ y : F, IsCompact (g ⁻¹' {y}) := by
  rw [isTopUniversallyClosed_iff_isProperMap, isProperMap_iff_isClosedMap_and_compact_fibers]

/-- A topologically universally closed map remains universally closed after pulling back along
topological spaces in any universe level. -/
theorem IsTopUniversallyClosed.pullback_isClosedMap.{v} {E F : Type} {T : Type v}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace T]
    {g : E → F} (hg : IsTopUniversallyClosed g) {h : T → F} (hh : Continuous h) :
    IsClosedMap (fun p : {q : E × T // g q.1 = h q.2} ↦ p.1.2) :=
  pullbackSnd_isClosedMap_of_isProperMap ((isTopUniversallyClosed_iff_isProperMap g).mp hg) hh

private lemma isProperMap_restrictPreimage {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {g : E → F} (hg : IsProperMap g) (V : Set F) :
    IsProperMap (V.restrictPreimage g) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers] at hg ⊢
  rcases hg with ⟨hcont, hcl, hfib⟩
  refine ⟨hcont.restrictPreimage, ?_, ?_⟩
  · intro S hS
    rw [isClosed_induced_iff] at hS
    rcases hS with ⟨S', hS', rfl⟩
    rw [isClosed_induced_iff]
    refine ⟨g '' S', hcl S' hS', ?_⟩
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨x, hxS', rfl⟩
      exact ⟨⟨x, hy⟩, hxS', rfl⟩
    · rintro ⟨⟨x, _⟩, hxS', hxy⟩
      exact ⟨x, hxS', congrArg Subtype.val hxy⟩
  · intro ⟨y, hy⟩
    have heq : Subtype.val '' (V.restrictPreimage g ⁻¹' {⟨y, hy⟩}) = g ⁻¹' {y} := by
      ext x
      constructor
      · rintro ⟨⟨x', _⟩, hx', rfl⟩
        exact congrArg Subtype.val hx'
      · intro hxy
        have hxV : g x ∈ V := hxy.symm ▸ hy
        exact ⟨⟨x, hxV⟩, Subtype.ext hxy, rfl⟩
    have hEmb : Topology.IsInducing (Subtype.val : g ⁻¹' V → E) := Topology.IsInducing.subtypeVal
    rw [hEmb.isCompact_iff, heq]
    exact hfib y

private lemma isProperMap_of_openCover {E F ι : Type} [TopologicalSpace E] [TopologicalSpace F]
    {g : E → F} (hcont : Continuous g) {V : ι → Set F} (hopen : ∀ i, IsOpen (V i))
    (hcov : ∀ y : F, ∃ i, y ∈ V i)
    (hloc : ∀ i, IsProperMap ((V i).restrictPreimage g)) :
    IsProperMap g := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hcont, ?_, ?_⟩
  · intro S hS
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    rcases hcov y with ⟨i, hyi⟩
    have hcl_i := (isProperMap_iff_isClosedMap_and_compact_fibers.mp (hloc i)).2.1
    have hSi : IsClosed ((Subtype.val : g ⁻¹' V i → E) ⁻¹' S) :=
      hS.preimage continuous_subtype_val
    have hImgClosed : IsClosed ((V i).restrictPreimage g '' (Subtype.val ⁻¹' S)) :=
      hcl_i _ hSi
    have hImgOpen : IsOpen (((V i).restrictPreimage g '' (Subtype.val ⁻¹' S))ᶜ) :=
      hImgClosed.isOpen_compl
    have hEmb : Topology.IsOpenEmbedding (Subtype.val : V i → F) :=
      (hopen i).isOpenEmbedding_subtypeVal
    refine ⟨Subtype.val '' (((V i).restrictPreimage g '' (Subtype.val ⁻¹' S))ᶜ), ?_,
      hEmb.isOpenMap _ hImgOpen, ?_⟩
    · rintro z ⟨⟨z', hz'⟩, hnot, rfl⟩ hzS
      rcases hzS with ⟨x, hxS, rfl⟩
      exact hnot ⟨⟨x, hz'⟩, hxS, rfl⟩
    · refine ⟨⟨y, hyi⟩, ?_, rfl⟩
      rintro ⟨⟨x, _⟩, hxS, hxy⟩
      exact hy ⟨x, hxS, congrArg Subtype.val hxy⟩
  · intro y
    rcases hcov y with ⟨i, hyi⟩
    have hfib_i := (isProperMap_iff_isClosedMap_and_compact_fibers.mp (hloc i)).2.2 ⟨y, hyi⟩
    have hsub : g ⁻¹' {y} = Subtype.val '' ((V i).restrictPreimage g ⁻¹' {⟨y, hyi⟩}) := by
      ext x
      constructor
      · intro hxy
        have hxV : g x ∈ V i := hxy.symm ▸ hyi
        exact ⟨⟨x, hxV⟩, Subtype.ext hxy, rfl⟩
      · rintro ⟨⟨x', _⟩, hx', rfl⟩
        exact congrArg Subtype.val hx'
    rw [hsub]
    exact hfib_i.image continuous_subtype_val

private lemma mapClusterPt_eq_of_tendsto {α β : Type} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {u : α → β} {a b : β} (hcl : MapClusterPt a l u) (hu : Tendsto u l (𝓝 b)) :
    a = b := by
  have hbot : NeBot (𝓝 a ⊓ map u l) := hcl
  have hle : 𝓝 a ⊓ map u l ≤ 𝓝 a ⊓ 𝓝 b := inf_le_inf_left (𝓝 a) hu
  exact @eq_of_nhds_neBot β _ _ a b (NeBot.mono hbot hle)

private lemma isProperMap_of_compact_preimage_t2_firstCountable {E F : Type}
    [TopologicalSpace E] [TopologicalSpace F] [T2Space F] [FirstCountableTopology F]
    {g : E → F} (hcont : Continuous g)
    (hcomp : ∀ K : Set F, IsCompact K → IsCompact (g ⁻¹' K)) :
    IsProperMap g := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hcont, ?_, fun y ↦ hcomp {y} isCompact_singleton⟩
  intro A hA
  rw [← closure_subset_iff_isClosed]
  intro y hy
  rcases mem_closure_iff_seq_limit.mp hy with ⟨u, huA, huy⟩
  choose x hxA hgx using huA
  have hK : IsCompact (insert y (Set.range u)) := huy.isCompact_insert_range
  have hL : IsCompact (g ⁻¹' insert y (Set.range u) ∩ A) :=
    (hcomp _ hK).inter_right hA
  have hxmem : ∀ n : ℕ, x n ∈ g ⁻¹' insert y (Set.range u) ∩ A :=
    fun n ↦ ⟨Set.mem_insert_of_mem y ⟨n, (hgx n).symm⟩, hxA n⟩
  rcases hL.exists_clusterPt (f := map x atTop)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hxmem))) with
    ⟨x₀, ⟨_, hx₀A⟩, hcl⟩
  have hcl_x : MapClusterPt x₀ atTop x := hcl
  have hcl_gx : MapClusterPt (g x₀) atTop (g ∘ x) := by
    rw [MapClusterPt, ClusterPt]
    have hle : map g (𝓝 x₀ ⊓ map x atTop) ≤ 𝓝 (g x₀) ⊓ map (g ∘ x) atTop :=
      le_inf ((hcont.tendsto x₀).mono_left inf_le_left)
        (by rw [← Filter.map_map]; exact map_mono inf_le_right)
    exact @Filter.NeBot.mono _ _ _ (@Filter.map_neBot _ _ _ g hcl_x) hle
  have hfun : g ∘ x = u := funext hgx
  rw [hfun] at hcl_gx
  exact ⟨x₀, hx₀A, mapClusterPt_eq_of_tendsto hcl_gx huy⟩

private lemma isClosed_inv_nat_succ_complex :
    IsClosed (insert (0 : ℂ) (Set.range fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹)) := by
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ ↦ ‖((n : ℂ) + 1)⁻¹‖) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
      ext n
      rw [norm_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact htend.isCompact_insert_range.isClosed

private lemma inv_nat_succ_complex_ne_zero (n : ℕ) : ((n : ℂ) + 1)⁻¹ ≠ 0 :=
  inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)

private lemma inv_nat_succ_complex_injective :
    Function.Injective (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) := by
  intro m n h
  have h1 : (m : ℂ) + 1 = (n : ℂ) + 1 := inv_injective h
  have h2 : (m : ℂ) = (n : ℂ) := add_right_cancel h1
  exact Nat.cast_injective h2

private lemma isCompact_of_seq_clusterPt {E : Type} [TopologicalSpace E]
    [SecondCountableTopology E] {s : Set E}
    (hseq : ∀ x : ℕ → E, (∀ n, x n ∈ s) → ∃ x₀ ∈ s, MapClusterPt x₀ atTop x) :
    IsCompact s := by
  refine isCompact_of_finite_subcover fun {ι} U hU hsU ↦ ?_
  rcases TopologicalSpace.isOpen_iUnion_countable U hU with ⟨t, htcount, htEq⟩
  have htsU : s ⊆ ⋃ i ∈ t, U i := htEq ▸ hsU
  let _ : DecidableEq ι := Classical.decEq ι
  by_cases htemp : t.Nonempty
  · rcases htcount.exists_eq_range htemp with ⟨e, rfl⟩
    by_contra hnofin
    have hex : ∀ n : ℕ, ∃ z ∈ s, ∀ k ≤ n, z ∉ U (e k) := by
      intro n
      by_contra hall
      refine hnofin ⟨(Finset.range (n + 1)).image e, fun z hzs ↦ ?_⟩
      have hnot : ¬ ∀ k ≤ n, z ∉ U (e k) := fun h ↦ hall ⟨z, hzs, h⟩
      simp only [not_forall, Classical.not_not] at hnot
      rcases hnot with ⟨k, hkn, hzk⟩
      exact Set.mem_iUnion₂.mpr
        ⟨e k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), rfl⟩, hzk⟩
    choose x hxs hxnot using hex
    rcases hseq x hxs with ⟨x₀, hx₀s, hcl⟩
    rcases Set.mem_iUnion₂.mp (htsU hx₀s) with ⟨_, ⟨k, rfl⟩, hx₀k⟩
    have hev : ∀ᶠ n in atTop, x n ∈ (U (e k))ᶜ :=
      eventually_atTop.mpr ⟨k, fun n hkn ↦ hxnot n k hkn⟩
    exact (hU (e k)).isClosed_compl.mem_of_mapClusterPt hcl hev hx₀k
  · rw [Set.not_nonempty_iff_eq_empty.mp htemp] at htsU
    refine ⟨∅, fun z hzs ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (htsU hzs) with ⟨_, hmem, _⟩
    exact False.elim hmem

private lemma isProperMap_of_prod_complex_isClosedMap {E F : Type}
    [TopologicalSpace E] [TopologicalSpace F]
    [T1Space E] [SecondCountableTopology E] [T1Space F]
    {g : E → F} (hcont : Continuous g)
    (hcl : IsClosedMap (Prod.map g (id : ℂ → ℂ))) :
    IsProperMap g := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hcont, ?_, ?_⟩
  · intro A hA
    have hA0 : IsClosed (A ×ˢ ({(0 : ℂ)} : Set ℂ)) := hA.prod isClosed_singleton
    have himg := hcl _ hA0
    have hpre : (fun y : F ↦ (y, (0 : ℂ))) ⁻¹' (Prod.map g (id : ℂ → ℂ) '' (A ×ˢ {0})) =
        g '' A := by
      ext y
      constructor
      · rintro ⟨⟨x, z⟩, ⟨hxA, hz⟩, hpair⟩
        exact ⟨x, hxA, congrArg Prod.fst hpair⟩
      · rintro ⟨x, hxA, rfl⟩
        exact ⟨(x, 0), ⟨hxA, rfl⟩, rfl⟩
    rw [← hpre]
    exact himg.preimage (continuous_id.prodMk continuous_const)
  · intro y
    refine isCompact_of_seq_clusterPt fun x hx ↦ ?_
    have hcl_exists : ∃ x₀ : E, MapClusterPt x₀ atTop x := by
      by_contra hno
      let S : Set (E × ℂ) := Set.range (fun n : ℕ ↦ (x n, ((n : ℂ) + 1)⁻¹))
      have hSclosed : IsClosed S := by
        rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
        rintro ⟨a, w⟩ haw
        by_cases hw0 : w = 0
        · subst hw0
          have hnotcl : ¬ MapClusterPt a atTop x := fun hc ↦ hno ⟨a, hc⟩
          rw [MapClusterPt, ClusterPt, not_neBot, inf_eq_bot_iff] at hnotcl
          rcases hnotcl with ⟨U, hUa, V, hV, hUV⟩
          rcases mem_nhds_iff.mp hUa with ⟨U₀, hU₀U, hU₀open, haU₀⟩
          rcases mem_atTop_sets.mp (mem_map.mp hV) with ⟨N, hN⟩
          refine ⟨U₀ ×ˢ Metric.ball (0 : ℂ) (((N : ℝ) + 1)⁻¹), ?_,
            hU₀open.prod Metric.isOpen_ball, haU₀,
            Metric.mem_ball_self (by positivity)⟩
          rintro ⟨a', w'⟩ ⟨ha'U₀, hw'ball⟩ ⟨n, hpair⟩
          have ha'eq : x n = a' := congrArg Prod.fst hpair
          have hw'eq : ((n : ℂ) + 1)⁻¹ = w' := congrArg Prod.snd hpair
          by_cases hnN : N ≤ n
          · have hxV : x n ∈ V := hN n hnN
            have hxU : x n ∈ U := hU₀U (ha'eq.symm ▸ ha'U₀)
            exact Set.eq_empty_iff_forall_notMem.mp hUV (x n) ⟨hxU, hxV⟩
          · have hlt : (n : ℝ) + 1 < (N : ℝ) + 1 := by
              exact_mod_cast Nat.succ_lt_succ (Nat.lt_of_not_ge hnN)
            have hinv : ((N : ℝ) + 1)⁻¹ < ((n : ℝ) + 1)⁻¹ :=
              inv_strictAnti₀ (by positivity) hlt
            rw [Metric.mem_ball, dist_zero_right, ← hw'eq, norm_inv,
              ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hw'ball
            exact lt_irrefl _ (lt_trans hw'ball hinv)
        · by_cases hwr : w ∈ Set.range (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹)
          · rcases hwr with ⟨k, rfl⟩
            have hax : a ≠ x k := fun h ↦ haw ⟨k, Prod.ext h.symm rfl⟩
            let Rk : Set ℂ :=
              insert (0 : ℂ) (Set.range fun n : ℕ ↦ if n = k then (0 : ℂ) else ((n : ℂ) + 1)⁻¹)
            have hRk_sub :
                Rk = (insert (0 : ℂ) (Set.range fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹)) \
                  {((k : ℂ) + 1)⁻¹} := by
              ext z
              constructor
              · rintro (rfl | ⟨n, rfl⟩)
                · exact ⟨Set.mem_insert 0 _, fun h ↦ inv_nat_succ_complex_ne_zero k h.symm⟩
                · dsimp only
                  by_cases hnk : n = k
                  · rw [if_pos hnk]
                    exact ⟨Set.mem_insert 0 _, fun h ↦ inv_nat_succ_complex_ne_zero k h.symm⟩
                  · rw [if_neg hnk]
                    exact ⟨Set.mem_insert_of_mem 0 ⟨n, rfl⟩,
                      fun h ↦ hnk (inv_nat_succ_complex_injective h)⟩
              · rintro ⟨rfl | ⟨n, rfl⟩, hz⟩
                · exact Or.inl rfl
                · have hnk : n ≠ k := fun h ↦ hz (congrArg (fun m : ℕ ↦ ((m : ℂ) + 1)⁻¹) h)
                  exact Or.inr ⟨n, if_neg hnk⟩
            have hRk_closed : IsClosed Rk := by
              have hOpen : IsOpen Rkᶜ := by
                rw [hRk_sub, Set.sdiff_eq, Set.compl_inter, compl_compl, isOpen_iff_forall_mem_open]
                intro z hz
                have hball : ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, n ≠ k →
                    r ≤ dist (((n : ℂ) + 1)⁻¹) (((k : ℂ) + 1)⁻¹) := by
                  refine ⟨(((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹, by positivity, fun n hnk ↦ ?_⟩
                  have hdist :
                      dist (((n : ℂ) + 1)⁻¹) (((k : ℂ) + 1)⁻¹) =
                        |((n : ℝ) + 1)⁻¹ - ((k : ℝ) + 1)⁻¹| := by
                    rw [dist_eq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
                      ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add,
                      ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
                      Complex.norm_real, Real.norm_eq_abs]
                  have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * ((k : ℝ) + 1) := by positivity
                  rw [hdist, inv_sub_inv (by positivity) (by positivity), abs_div,
                    abs_of_pos hden_pos]
                  have hdiff : (1 : ℝ) ≤ |(k : ℝ) + 1 - ((n : ℝ) + 1)| := by
                    have hne_z : (k : ℤ) ≠ (n : ℤ) := by exact_mod_cast hnk.symm
                    have habs_z : (1 : ℤ) ≤ |(k : ℤ) - (n : ℤ)| :=
                      Int.one_le_abs (sub_ne_zero.mpr hne_z)
                    have hsub_eq : (k : ℝ) + 1 - ((n : ℝ) + 1) = ((k : ℤ) - (n : ℤ) : ℤ) := by
                      simp only [Int.cast_sub, Int.cast_natCast]
                      ring
                    rw [hsub_eq, ← Int.cast_abs]
                    exact_mod_cast habs_z
                  rcases Nat.lt_or_gt_of_ne hnk with hlt | hgt
                  · have hle : ((n : ℝ) + 1) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
                      have hn1 : (n : ℝ) + 1 ≤ (k : ℝ) + 2 := by
                        have : n + 1 ≤ k + 2 := by omega
                        exact_mod_cast this
                      nlinarith
                    rw [inv_eq_one_div]
                    exact div_le_div₀ (abs_nonneg _) hdiff (by positivity) hle
                  · have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) + 1 := by
                      have : k + 2 ≤ n + 1 := by omega
                      exact_mod_cast this
                    have hnum : (n : ℝ) - (k : ℝ) = |(k : ℝ) + 1 - ((n : ℝ) + 1)| := by
                      rw [show (k : ℝ) + 1 - ((n : ℝ) + 1) = -((n : ℝ) - (k : ℝ)) by ring,
                        abs_neg, abs_of_nonneg (by linarith)]
                    rw [← hnum, inv_eq_one_div, div_le_div_iff₀ (by positivity) hden_pos]
                    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
                    have hcore : (n : ℝ) + 1 ≤ ((n : ℝ) - (k : ℝ)) * ((k : ℝ) + 2) := by
                      have hnn : (0 : ℝ) ≤ ((n : ℝ) - (k : ℝ) - 1) * ((k : ℝ) + 1) :=
                        mul_nonneg (by linarith) hk1.le
                      linarith
                    linarith [mul_le_mul_of_nonneg_right hcore hk1.le]
                rcases hball with ⟨r, hr, hsep⟩
                by_cases hzk : z = ((k : ℂ) + 1)⁻¹
                · subst hzk
                  have hr0 : min r (((k : ℝ) + 1)⁻¹) > 0 := lt_min hr (by positivity)
                  refine ⟨Metric.ball (((k : ℂ) + 1)⁻¹) (min r (((k : ℝ) + 1)⁻¹)), ?_,
                    Metric.isOpen_ball, Metric.mem_ball_self hr0⟩
                  intro u hu
                  by_cases huk : u = ((k : ℂ) + 1)⁻¹
                  · exact Or.inr huk
                  · refine Or.inl ?_
                    rintro (rfl | ⟨n, rfl⟩)
                    · rw [Metric.mem_ball, dist_zero_left, norm_inv,
                        ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
                        Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hu
                      exact lt_irrefl _ (lt_of_lt_of_le hu (min_le_right _ _))
                    · have hnk : n ≠ k := fun h ↦ huk (by rw [h])
                      rw [Metric.mem_ball] at hu
                      exact not_lt_of_ge (le_trans (min_le_left _ _) (hsep n hnk)) hu
                · exact ⟨(insert (0 : ℂ) (Set.range fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹))ᶜ,
                    fun u hu ↦ Or.inl hu, isClosed_inv_nat_succ_complex.isOpen_compl,
                    hz.resolve_right hzk⟩
              exact isOpen_compl_iff.mp hOpen
            have hUk : IsOpen (({x k} : Set E)ᶜ) := isClosed_singleton.isOpen_compl
            refine ⟨({x k} : Set E)ᶜ ×ˢ Rkᶜ, ?_, hUk.prod hRk_closed.isOpen_compl, hax, ?_⟩
            · rintro ⟨a', w'⟩ ⟨ha', hw'⟩ ⟨n, hpair⟩
              have ha'eq : x n = a' := congrArg Prod.fst hpair
              have hw'eq : ((n : ℂ) + 1)⁻¹ = w' := congrArg Prod.snd hpair
              by_cases hnk : n = k
              · subst hnk
                exact ha' ha'eq.symm
              · exact hw' (Or.inr ⟨n, (if_neg hnk).trans hw'eq⟩)
            · rw [hRk_sub]
              exact fun h ↦ h.2 rfl
          · have hnot : w ∉ insert (0 : ℂ) (Set.range fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) := by
              rintro (rfl | hr)
              · exact hw0 rfl
              · exact hwr hr
            refine ⟨Set.univ ×ˢ (insert (0 : ℂ) (Set.range fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹))ᶜ,
              ?_, isOpen_univ.prod isClosed_inv_nat_succ_complex.isOpen_compl, trivial, hnot⟩
            rintro ⟨_, w'⟩ ⟨_, hw'⟩ ⟨n, hpair⟩
            exact hw' (Set.mem_insert_of_mem 0 ⟨n, congrArg Prod.snd hpair⟩)
      have himg_closed : IsClosed (Prod.map g (id : ℂ → ℂ) '' S) := hcl S hSclosed
      have htend :
          Tendsto (fun n : ℕ ↦ (y, ((n : ℂ) + 1)⁻¹)) atTop (𝓝 (y, (0 : ℂ))) := by
        refine tendsto_const_nhds.prodMk_nhds ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun n : ℕ ↦ ‖((n : ℂ) + 1)⁻¹‖) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
          ext n
          rw [norm_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hnorm]
        simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hmem : ∀ n : ℕ, (y, ((n : ℂ) + 1)⁻¹) ∈ Prod.map g (id : ℂ → ℂ) '' S := by
        intro n
        exact ⟨(x n, ((n : ℂ) + 1)⁻¹), ⟨n, rfl⟩, Prod.ext (hx n) rfl⟩
      have hlim : (y, (0 : ℂ)) ∈ Prod.map g (id : ℂ → ℂ) '' S :=
        himg_closed.mem_of_tendsto htend (Eventually.of_forall hmem)
      rcases hlim with ⟨_, ⟨n, rfl⟩, hpair⟩
      exact inv_nat_succ_complex_ne_zero n (congrArg Prod.snd hpair)
    rcases hcl_exists with ⟨x₀, hx₀⟩
    have hfib_closed : IsClosed (g ⁻¹' {y}) := isClosed_singleton.preimage hcont
    have hx₀_mem : x₀ ∈ g ⁻¹' {y} :=
      hfib_closed.mem_of_mapClusterPt hx₀ (Eventually.of_forall hx)
    exact ⟨x₀, hx₀_mem, hx₀⟩

private lemma isTopSeparated_iff_t2Space_of_subsingleton {E F : Type}
    [TopologicalSpace E] [TopologicalSpace F] [Subsingleton F]
    {g : E → F} (hg : Continuous g) :
    IsTopSeparated g ↔ T2Space E := by
  rw [IsTopSeparated, t2_iff_isClosed_diagonal]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hg, ?_⟩⟩
  · let d : E × E → {q : E × E // g q.1 = g q.2} := fun q ↦ ⟨q, Subsingleton.elim (g q.1) (g q.2)⟩
    have hd : Continuous d :=
      Continuous.subtype_mk continuous_id (fun q ↦ Subsingleton.elim (g q.1) (g q.2))
    exact h.2.preimage hd
  · exact h.preimage continuous_subtype_val

/-! ### Presentation-free `K`-analytification over an arbitrary topological field -/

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

private lemma specField_unique (K : Type) [Field K] (pt : (Spec (.of K)).carrier) :
    pt = (⊥ : PrimeSpectrum K) :=
  Subsingleton.elim pt (⊥ : PrimeSpectrum K)

private lemma top_le_preimage_iff (K : Type) [Field K] {X : Scheme.{0}}
    (x : Spec (.of K) ⟶ X) (U : X.Opens) :
    (⊤ : (Spec (.of K)).Opens) ≤ x ⁻¹ᵁ U ↔ x.base (⊥ : PrimeSpectrum K) ∈ U := by
  constructor
  · intro h
    exact h (show (⊥ : PrimeSpectrum K) ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
  · intro h pt _
    rw [specField_unique K pt]
    exact h

private noncomputable def evalFieldRingHom (K : Type) [Field K] {X : Scheme.{0}}
    (x : Spec (.of K) ⟶ X) (U : X.Opens)
    (hx : (⊤ : (Spec (.of K)).Opens) ≤ x ⁻¹ᵁ U) : Γ(X, U) →+* K :=
  (x.appLE U ⊤ hx ≫ (Scheme.ΓSpecIso (.of K)).hom).hom

private lemma evalFieldRingHom_apply (K : Type) [Field K] {X : Scheme.{0}}
    (x : Spec (.of K) ⟶ X) (U : X.Opens)
    (hx : (⊤ : (Spec (.of K)).Opens) ≤ x ⁻¹ᵁ U) (a : Γ(X, U)) :
    evalFieldRingHom K x U hx a = evalFieldSection K x U hx a :=
  rfl

private lemma evalFieldSection_res (K : Type) [Field K] {X : Scheme.{0}}
    (x : Spec (.of K) ⟶ X) {U V : X.Opens} (hVU : V ≤ U)
    (hxV : (⊤ : (Spec (.of K)).Opens) ≤ x ⁻¹ᵁ V) (a : Γ(X, U)) :
    evalFieldSection K x V hxV ((X.presheaf.map (homOfLE hVU).op).hom a) =
      evalFieldSection K x U (hxV.trans (x.preimage_mono hVU)) a := by
  unfold evalFieldSection
  have hc := ConcreteCategory.congr_hom (x.map_appLE (e := hxV) (homOfLE hVU).op) a
  exact congrArg (Scheme.ΓSpecIso (.of K)).hom.hom hc

private lemma evalFieldSection_comp (K : Type) [Field K] {X Y : Scheme.{0}}
    (x : Spec (.of K) ⟶ X) (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) (hxU : (⊤ : (Spec (.of K)).Opens) ≤ x ⁻¹ᵁ U) (b : Γ(Y, V)) :
    evalFieldSection K x U hxU ((f.appLE V U hUV).hom b) =
      evalFieldSection K (x ≫ f) V (hxU.trans (x.preimage_mono hUV)) b := by
  unfold evalFieldSection
  have hc := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE x f V U ⊤ hUV hxU) b
  exact congrArg (Scheme.ΓSpecIso (.of K)).hom.hom hc

private lemma evalFieldSection_base (K : Type) [Field K] {X : Scheme.{0}}
    {pX : X ⟶ Spec (.of K)} (x : FieldAnalytification K pX) (U : X.Opens)
    (hx : (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U) (c : K) :
    evalFieldSection K x.1 U hx
      ((pX.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) = c := by
  rw [evalFieldSection_comp K x.1 pX ⊤ U le_top hx]
  have h1 : evalFieldSection K (x.1 ≫ pX) ⊤ le_rfl ((Scheme.ΓSpecIso (.of K)).inv.hom c) =
      evalFieldSection K (𝟙 (Spec (.of K))) ⊤ le_rfl ((Scheme.ΓSpecIso (.of K)).inv.hom c) := by
    rcases x with ⟨xm, hxm⟩
    dsimp only
    congr 1
  rw [h1]
  unfold evalFieldSection
  have hid : (𝟙 (Spec (.of K)) : Spec (.of K) ⟶ Spec (.of K)).appLE ⊤ ⊤ le_rfl = 𝟙 _ := by
    simp [Scheme.Hom.appLE]
  rw [hid, CommRingCat.id_apply, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]

private lemma gammaSpecIso_inv_specMap_appTop {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop = φ ≫ (Scheme.ΓSpecIso S).inv := by
  rw [← cancel_epi (Scheme.ΓSpecIso R).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (Scheme.ΓSpecIso S).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, SpecMap_ΓSpecIso_hom, SpecMap_ΓSpecIso_hom]
  exact (Scheme.toSpecΓ_naturality (Spec.map φ)).symm

private lemma evalFieldSection_specMap (K : Type) [Field K] {A : Type} [CommRing A]
    (φ : A →+* K) (a : A) :
    evalFieldSection K (Spec.map (CommRingCat.ofHom φ)) ⊤ le_rfl
      ((Scheme.ΓSpecIso (.of A)).inv.hom a) = φ a := by
  unfold evalFieldSection
  have hmap : (Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_rfl ≫
      (Scheme.ΓSpecIso (.of K)).hom = CommRingCat.ofHom φ := by
    change ((Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop) ≫
      (Scheme.ΓSpecIso (.of K)).hom = _
    rw [gammaSpecIso_inv_specMap_appTop (CommRingCat.ofHom φ), Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom hmap a

private lemma fromSpec_appLE_self {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (hle : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ hle = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [← cancel_mono (Scheme.ΓSpecIso Γ(X, U)).hom, Iso.inv_hom_id,
    Scheme.Hom.appLE, Category.assoc]
  have h1 : hU.fromSpec.app U =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫
        (Spec Γ(X, U)).presheaf.map (eqToHom hU.fromSpec_preimage_self).op :=
    hU.fromSpec_app_self
  rw [h1, Category.assoc, ← Functor.map_comp_assoc]
  have hid : (eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE hle).op = 𝟙 (Opposite.op ⊤) :=
    Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

private lemma evalFieldSection_fromSpec (K : Type) [Field K] {X : Scheme.{0}}
    {U : X.Opens} (hU : IsAffineOpen U) (φ : Γ(X, U) →+* K)
    (hx : (⊤ : (Spec (.of K)).Opens) ≤ (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ⁻¹ᵁ U)
    (a : Γ(X, U)) :
    evalFieldSection K (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) U hx a = φ a := by
  have hle : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    rw [hU.fromSpec_preimage_self]
  have heq : evalFieldSection K (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) U hx a =
      evalFieldSection K (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) U
        (le_rfl.trans ((Spec.map (CommRingCat.ofHom φ)).preimage_mono hle)) a := rfl
  rw [heq, ← evalFieldSection_comp K (Spec.map (CommRingCat.ofHom φ)) hU.fromSpec U ⊤ hle le_rfl a,
    fromSpec_appLE_self hU hle]
  exact evalFieldSection_specMap K φ a

private noncomputable def affineChartPointOfRingHom (K : Type) [Field K] {X : Scheme.{0}}
    (pX : X ⟶ Spec (.of K)) {U : X.Opens} (hU : IsAffineOpen U)
    (φ : Γ(X, U) →+* K)
    (hφ : ∀ c : K, φ ((pX.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) = c) :
    {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} := by
  refine ⟨⟨Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec, ?_⟩, ?_⟩
  · have hcomp : hU.fromSpec ≫ pX =
        Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appLE ⊤ U le_top) := by
      have hleK : U ≤ pX ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) := fun _ _ ↦ trivial
      have h1 : hU.fromSpec ≫ pX =
          Spec.map (pX.appLE ⊤ U hleK) ≫ (isAffineOpen_top (Spec (.of K))).fromSpec :=
        (IsAffineOpen.SpecMap_appLE_fromSpec pX (isAffineOpen_top (Spec (.of K))) hU hleK).symm
      have h2 : (isAffineOpen_top (Spec (.of K))).fromSpec =
          Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
        rw [IsAffineOpen.fromSpec_top]
        rw [← cancel_epi (Spec (.of K)).toSpecΓ, Scheme.toSpecΓ_isoSpec_inv,
          ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      exact h1.trans ((congrArg (Spec.map (pX.appLE ⊤ U hleK) ≫ ·) h2).trans
        (Spec.map_comp (Scheme.ΓSpecIso (.of K)).inv (pX.appLE ⊤ U hleK)).symm)
    rw [Category.assoc, hcomp, ← Spec.map_comp, Spec.map_eq_id]
    exact CommRingCat.hom_ext (RingHom.ext hφ)
  · rw [top_le_preimage_iff]
    change hU.fromSpec.base ((Spec.map (CommRingCat.ofHom φ)).base (⊥ : PrimeSpectrum K)) ∈ U
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact Set.mem_range_self _

private lemma factor_through_affineOpen {R : Type} [CommRing R] {X : Scheme.{0}}
    {U : X.Opens} (hU : IsAffineOpen U) (x : Spec (.of R) ⟶ X)
    (hx : (⊤ : (Spec (.of R)).Opens) ≤ x ⁻¹ᵁ U) :
    x = Spec.map (x.appLE U ⊤ hx ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ hU.fromSpec := by
  have hrange : Set.range x.base ⊆ U := by
    rintro _ ⟨pt, rfl⟩
    exact hx (show pt ∈ (⊤ : (Spec (.of R)).Opens) from trivial)
  let xU : Spec (.of R) ⟶ U.toScheme :=
    IsOpenImmersion.lift (Scheme.Opens.ι U) x (by simpa only [Scheme.Opens.range_ι] using hrange)
  have hxU : xU ≫ Scheme.Opens.ι U = x := IsOpenImmersion.lift_fac (Scheme.Opens.ι U) x _
  rcases Spec.map_surjective (xU ≫ hU.isoSpec.hom) with ⟨ψ, hψ⟩
  have hxeq : x = Spec.map ψ ≫ hU.fromSpec := by
    rw [← hxU, ← hU.isoSpec_hom_fromSpec, ← Category.assoc, hψ]
  have hψeq : ψ = x.appLE U ⊤ hx ≫ (Scheme.ΓSpecIso (.of R)).hom := by
    have hleU : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
      rw [hU.fromSpec_preimage_self]
    have happ : x.appLE U ⊤ hx =
        (Spec.map ψ ≫ hU.fromSpec).appLE U ⊤ (le_rfl.trans ((Spec.map ψ).preimage_mono hleU)) := by
      subst hxeq
      rfl
    rw [happ, ← Scheme.Hom.appLE_comp_appLE (Spec.map ψ) hU.fromSpec U ⊤ ⊤ hleU le_rfl,
      fromSpec_appLE_self hU hleU]
    change _ = ((Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec.map ψ).appTop) ≫
      (Scheme.ΓSpecIso (.of R)).hom
    rw [gammaSpecIso_inv_specMap_appTop ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hψeq, hxeq]

private lemma chartPoint_eq_of_eval_eq (K : Type) [Field K] {X : Scheme.{0}}
    {pX : X ⟶ Spec (.of K)} {U : X.Opens} (hU : IsAffineOpen U)
    {u v : {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U}}
    (h : ∀ a : Γ(X, U), evalFieldSection K u.1.1 U u.2 a = evalFieldSection K v.1.1 U v.2 a) :
    u = v := by
  suffices hhom : u.1.1 = v.1.1 from Subtype.ext (Subtype.ext hhom)
  rw [factor_through_affineOpen hU u.1.1 u.2, factor_through_affineOpen hU v.1.1 v.2]
  have heq : u.1.1.appLE U ⊤ u.2 ≫ (Scheme.ΓSpecIso (.of K)).hom =
      v.1.1.appLE U ⊤ v.2 ≫ (Scheme.ΓSpecIso (.of K)).hom :=
    CommRingCat.hom_ext (RingHom.ext h)
  rw [heq]

private lemma cont_congr {α β : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    {f g : α → β} (hf : @Continuous α β tα tβ f) (h : ∀ a, f a = g a) :
    @Continuous α β tα tβ g := by
  let _ := tα; let _ := tβ
  exact hf.congr h

private lemma cont_comp {α β γ : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (tγ : TopologicalSpace γ) {g : β → γ} {f : α → β}
    (hg : @Continuous β γ tβ tγ g) (hf : @Continuous α β tα tβ f) :
    @Continuous α γ tα tγ (g ∘ f) := by
  let _ := tα; let _ := tβ; let _ := tγ
  exact hg.comp hf

private lemma openEmb_isOpenMap {α β : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    {f : α → β} (hf : @Topology.IsOpenEmbedding α β tα tβ f) :
    @IsOpenMap α β tα tβ f := by
  let _ := tα; let _ := tβ
  exact hf.isOpenMap

private lemma openEmb_continuous {α β : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    {f : α → β} (hf : @Topology.IsOpenEmbedding α β tα tβ f) :
    @Continuous α β tα tβ f := by
  let _ := tα; let _ := tβ
  exact hf.continuous

private lemma openEmb_eq_induced {α β : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    {f : α → β} (hf : @Topology.IsOpenEmbedding α β tα tβ f) :
    tα = TopologicalSpace.induced f tβ := by
  let _ := tα; let _ := tβ
  exact hf.isInducing.eq_induced

private lemma openEmb_map_nhds {α β : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    {f : α → β} (hf : @Topology.IsOpenEmbedding α β tα tβ f) (a : α) :
    map f (@nhds α tα a) = @nhds β tβ (f a) := by
  let _ := tα; let _ := tβ
  exact hf.map_nhds_eq a

private lemma openEmb_of_cont_inj_open {α β : Type} (tα : TopologicalSpace α)
    (tβ : TopologicalSpace β) {f : α → β} (hc : @Continuous α β tα tβ f)
    (hi : Function.Injective f) (ho : @IsOpenMap α β tα tβ f) :
    @Topology.IsOpenEmbedding α β tα tβ f := by
  let _ := tα; let _ := tβ
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ho

private lemma le_induced_pi {α ι β : Type} (tα : TopologicalSpace α) [tβ : TopologicalSpace β]
    (F : α → ι → β) (h : ∀ i : ι, @Continuous α β tα tβ (fun a ↦ F a i)) :
    tα ≤ TopologicalSpace.induced F Pi.topologicalSpace := by
  let _ : TopologicalSpace α := tα
  exact continuous_iff_le_induced.mp (continuous_pi h)

private lemma continuous_to_induced_pi {α γ ι β : Type} (tα : TopologicalSpace α)
    [tβ : TopologicalSpace β] (F : γ → ι → β) (g : α → γ)
    (h : ∀ i : ι, @Continuous α β tα tβ (fun a ↦ F (g a) i)) :
    @Continuous α γ tα (TopologicalSpace.induced F Pi.topologicalSpace) g := by
  let _ : TopologicalSpace α := tα
  rw [continuous_iff_le_induced, induced_compose]
  exact le_induced_pi tα (F ∘ g) h

private lemma basicOpen_chart_isOpenEmbedding (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) {U : X.Opens} (hU : IsAffineOpen U) (g : Γ(X, U)) :
    @Topology.IsOpenEmbedding
      {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ X.basicOpen g}
      {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U}
      (fieldChartTopology K pX (X.basicOpen g))
      (fieldChartTopology K pX U)
      (fun u ↦ ⟨u.1, u.2.trans (u.1.1.preimage_mono (X.basicOpen_le g))⟩) := by
  let tD := fieldChartTopology K pX (X.basicOpen g)
  let tU := fieldChartTopology K pX U
  let j : {x : FieldAnalytification K pX //
      (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ X.basicOpen g} →
      {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} :=
    fun u ↦ ⟨u.1, u.2.trans (u.1.1.preimage_mono (X.basicOpen_le g))⟩
  have hmem_basic : ∀ u : {x : FieldAnalytification K pX //
      (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U},
      (⊤ : (Spec (.of K)).Opens) ≤ u.1.1 ⁻¹ᵁ X.basicOpen g ↔
        evalFieldSection K u.1.1 U u.2 g ≠ 0 := by
    intro u
    rw [top_le_preimage_iff]
    have hfac : u.1.1 =
        Spec.map (CommRingCat.ofHom (evalFieldRingHom K u.1.1 U u.2)) ≫ hU.fromSpec := by
      let u' := affineChartPointOfRingHom K pX hU (evalFieldRingHom K u.1.1 U u.2)
        (fun c ↦ evalFieldSection_base K u.1 U u.2 c)
      have heq : u' = u := chartPoint_eq_of_eval_eq K hU
        (fun a ↦ evalFieldSection_fromSpec K hU (evalFieldRingHom K u.1.1 U u.2) _ a)
      exact (congrArg (fun z ↦ z.1.1) heq).symm
    have hpre : u.1.1.base (⊥ : PrimeSpectrum K) ∈ X.basicOpen g ↔
        (Spec.map (CommRingCat.ofHom (evalFieldRingHom K u.1.1 U u.2))).base (⊥ : PrimeSpectrum K) ∈
          hU.fromSpec ⁻¹ᵁ X.basicOpen g := by
      conv_lhs => rw [hfac]
      rfl
    rw [hpre, hU.fromSpec_preimage_basicOpen]
    change ¬ (evalFieldRingHom K u.1.1 U u.2 g = 0) ↔ _
    rfl
  have hloc : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
  let _ : Algebra Γ(X, U) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  have halg : algebraMap Γ(X, U) Γ(X, X.basicOpen g) =
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom := rfl
  have hind : @Topology.IsInducing _ _ tD tU j := by
    refine ⟨le_antisymm ?_ ?_⟩
    · rw [induced_compose]
      refine le_induced_pi tD _ fun a ↦ ?_
      have hc : @Continuous _ _ tD _
          (fun u : {x : FieldAnalytification K pX //
              (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ X.basicOpen g} ↦
            evalFieldSection K u.1.1 (X.basicOpen g) u.2
              ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom a)) :=
        @Continuous.comp _ _ _ tD Pi.topologicalSpace _ _ _
          (continuous_apply _) continuous_induced_dom
      have heq : (fun u : {x : FieldAnalytification K pX //
              (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ X.basicOpen g} ↦
            evalFieldSection K u.1.1 (X.basicOpen g) u.2
              ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom a)) =
          fun u ↦ evalFieldSection K (j u).1.1 U (j u).2 a :=
        funext fun u ↦ evalFieldSection_res K u.1.1 (X.basicOpen_le g) u.2 a
      rwa [heq] at hc
    · refine le_induced_pi (tU.induced j) _ fun s ↦ ?_
      have hsurj : ∃ (a : Γ(X, U)) (n : ℕ),
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (g ^ n) * s =
            (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom a := by
        rcases IsLocalization.Away.surj (S := Γ(X, X.basicOpen g)) g s with ⟨n, a, hn⟩
        exact ⟨a, n, by rw [mul_comm, ← halg, map_pow]; exact hn⟩
      rcases hsurj with ⟨a, n, han⟩
      have hs_eq : (fun u : {x : FieldAnalytification K pX //
            (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ X.basicOpen g} ↦
            evalFieldSection K u.1.1 (X.basicOpen g) u.2 s) =
          fun u ↦ evalFieldSection K (j u).1.1 U (j u).2 a *
            (evalFieldSection K (j u).1.1 U (j u).2 g ^ n)⁻¹ := by
        ext u
        have hgn : evalFieldSection K (j u).1.1 U (j u).2 g ≠ 0 :=
          (hmem_basic (j u)).mp u.2
        have hmul : evalFieldSection K (j u).1.1 U (j u).2 g ^ n *
            evalFieldSection K u.1.1 (X.basicOpen g) u.2 s =
            evalFieldSection K (j u).1.1 U (j u).2 a := by
          have hm := congrArg (evalFieldRingHom K u.1.1 (X.basicOpen g) u.2) han
          rw [map_mul, evalFieldRingHom_apply, evalFieldRingHom_apply, evalFieldRingHom_apply,
            evalFieldSection_res, evalFieldSection_res] at hm
          have hpow : evalFieldSection K (j u).1.1 U (j u).2 (g ^ n) =
              evalFieldSection K (j u).1.1 U (j u).2 g ^ n :=
            map_pow (evalFieldRingHom K (j u).1.1 U (j u).2) g n
          rwa [hpow] at hm
        rw [← hmul, mul_comm (evalFieldSection K (j u).1.1 U (j u).2 g ^ n),
          mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hgn), mul_one]
      rw [hs_eq]
      have hcoord : ∀ b : Γ(X, U),
          @Continuous _ _ (tU.induced j) _ (fun u ↦ evalFieldSection K (j u).1.1 U (j u).2 b) := by
        intro b
        have h1 : @Continuous _ _ tU _ (fun v ↦ evalFieldSection K v.1.1 U v.2 b) :=
          cont_comp tU Pi.topologicalSpace _ (continuous_apply b)
            (continuous_induced_dom (t := Pi.topologicalSpace))
        exact cont_comp (tU.induced j) tU _ h1 (continuous_induced_dom (f := j) (t := tU))
      let _ : TopologicalSpace
          {x : FieldAnalytification K pX //
            (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ X.basicOpen g} := tU.induced j
      have ha_c : Continuous (fun u ↦ evalFieldSection K (j u).1.1 U (j u).2 a) := hcoord a
      have hg_c : Continuous (fun u ↦ evalFieldSection K (j u).1.1 U (j u).2 g) := hcoord g
      exact ha_c.mul ((hg_c.pow n).inv₀ (fun u ↦ pow_ne_zero n ((hmem_basic (j u)).mp u.2)))
  have hinj : Function.Injective j := fun _ _ h ↦ Subtype.ext (congrArg (fun w ↦ w.1) h)
  have hrange : Set.range j = {u | evalFieldSection K u.1.1 U u.2 g ≠ 0} := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact (hmem_basic (j v)).mp v.2
    · intro hg
      exact ⟨⟨u.1, (hmem_basic u).mpr hg⟩, rfl⟩
  have hopen : @IsOpen _ tU (Set.range j) := by
    rw [hrange]
    exact @IsOpen.preimage _ _ tU _ (fun u ↦ evalFieldSection K u.1.1 U u.2 g)
      (@Continuous.comp _ _ _ tU Pi.topologicalSpace _ _ _
        (continuous_apply g) continuous_induced_dom) _ isOpen_ne
  exact @Topology.IsOpenEmbedding.mk _ _ tD tU j ⟨hind, hinj⟩ hopen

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
      Subtype.val := by
  let tU := fieldChartTopology K pX U
  let tX := instTopologicalSpaceFieldAnalytification K pX
  have hcont : @Continuous _ _ tU tX Subtype.val := by
    rw [continuous_iff_coinduced_le]
    exact le_iSup
      (fun W : {V : X.Opens // IsAffineOpen V} ↦
        TopologicalSpace.coinduced Subtype.val (fieldChartTopology K pX W.1))
      ⟨U, hU⟩
  have hopenMap : @IsOpenMap _ _ tU tX Subtype.val := by
    intro O hO
    rw [isOpen_iSup_iff]
    rintro ⟨V, hV⟩
    rw [isOpen_coinduced, @isOpen_iff_forall_mem_open _ (fieldChartTopology K pX V)]
    intro v hv
    rcases hv with ⟨u, huO, huv⟩
    have hptU : v.1.1.base (⊥ : PrimeSpectrum K) ∈ U := by
      rw [← huv]
      exact (top_le_preimage_iff K u.1.1 U).mp u.2
    have hptV : v.1.1.base (⊥ : PrimeSpectrum K) ∈ V := (top_le_preimage_iff K v.1.1 V).mp v.2
    rcases hV.exists_basicOpen_le ⟨v.1.1.base (⊥ : PrimeSpectrum K), hptU⟩ hptV with ⟨g, hgU, hgv⟩
    let jU : {x : FieldAnalytification K pX //
        (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ X.basicOpen g} →
        {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} :=
      fun w ↦ ⟨w.1, w.2.trans (w.1.1.preimage_mono hgU)⟩
    have hjU_cont : @Continuous _ _ (fieldChartTopology K pX (X.basicOpen g)) tU jU := by
      refine continuous_to_induced_pi (fieldChartTopology K pX (X.basicOpen g)) _ jU fun a ↦ ?_
      have heq : (fun w : {x : FieldAnalytification K pX //
            (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ X.basicOpen g} ↦
            evalFieldSection K w.1.1 U (jU w).2 a) =
          fun w ↦ evalFieldSection K w.1.1 (X.basicOpen g) w.2
            ((X.presheaf.map (homOfLE hgU).op).hom a) :=
        funext fun w ↦ (evalFieldSection_res K w.1.1 hgU w.2 a).symm
      rw [heq]
      exact @Continuous.comp _ _ _ (fieldChartTopology K pX (X.basicOpen g))
        Pi.topologicalSpace _ _ _ (continuous_apply _) continuous_induced_dom
    have hEmbV := basicOpen_chart_isOpenEmbedding K pX hV g
    let jV : {x : FieldAnalytification K pX //
        (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ X.basicOpen g} →
        {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ V} :=
      fun w ↦ ⟨w.1, w.2.trans (w.1.1.preimage_mono (X.basicOpen_le g))⟩
    have hOg : @IsOpen _ (fieldChartTopology K pX (X.basicOpen g)) (jU ⁻¹' O) :=
      @IsOpen.preimage _ _ (fieldChartTopology K pX (X.basicOpen g)) tU jU hjU_cont O hO
    have hImgO : @IsOpen _ (fieldChartTopology K pX V) (jV '' (jU ⁻¹' O)) :=
      openEmb_isOpenMap (fieldChartTopology K pX (X.basicOpen g)) (fieldChartTopology K pX V)
        hEmbV (jU ⁻¹' O) hOg
    refine ⟨jV '' (jU ⁻¹' O), ?_, hImgO, ?_⟩
    · rintro _ ⟨w, hwO, rfl⟩
      exact ⟨jU w, hwO, rfl⟩
    · let w₀ : {x : FieldAnalytification K pX //
          (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ X.basicOpen g} :=
        ⟨v.1, (top_le_preimage_iff K v.1.1 (X.basicOpen g)).mpr hgv⟩
      have hju : jU w₀ = u := Subtype.ext huv.symm
      have hw₀O : jU w₀ ∈ O := by rw [hju]; exact huO
      exact ⟨w₀, hw₀O, Subtype.ext rfl⟩
  exact openEmb_of_cont_inj_open tU tX hcont Subtype.val_injective hopenMap

/-- The canonical comparison map `toZariski K pX : FieldAnalytification K pX -> X` is continuous. -/
theorem toZariski_continuous (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) :
    Continuous (toZariski K pX) := by
  rw [continuous_def]
  intro W hW
  have hcov : toZariski K pX ⁻¹' W =
      ⋃ (U : {V : X.Opens // IsAffineOpen V ∧ V ≤ ⟨W, hW⟩}),
        Set.range (Subtype.val :
          {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U.1} →
          FieldAnalytification K pX) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_range]
    constructor
    · intro hxW
      rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show toZariski K pX x ∈ (⟨W, hW⟩ : X.Opens) from hxW) with ⟨U, hUaff, hxU, hUW⟩
      exact ⟨⟨U, hUaff, hUW⟩, ⟨x, (top_le_preimage_iff K x.1 U).mpr hxU⟩, rfl⟩
    · rintro ⟨⟨U, _, hUW⟩, ⟨x', hx'⟩, rfl⟩
      exact hUW ((top_le_preimage_iff K x'.1 U).mp hx')
  rw [hcov]
  exact isOpen_iUnion fun U ↦ @Topology.IsOpenEmbedding.isOpen_range _ _
    (fieldChartTopology K pX U.1) _ _ (affineChart_isOpenEmbedding K pX U.2.1)

/-- Functoriality of `K`-analytification: every morphism `f : X -> Y` of `K`-schemes induces a
continuous map `fieldAnalytificationMap K f hf` (with no finite-type hypothesis). -/
theorem fieldAnalytificationMap_continuous (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X Y : Scheme.{0}} {pX : X ⟶ Spec (.of K)} {pY : Y ⟶ Spec (.of K)}
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    Continuous (fieldAnalytificationMap K f hf) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show (fieldAnalytificationMap K f hf x).1.base (⊥ : PrimeSpectrum K) ∈ (⊤ : Y.Opens)
        from trivial) with
    ⟨V, hV, hxV, _⟩
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x.1.base (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ V from hxV) with
    ⟨U, hU, hxU, hUV⟩
  have hEmbU := affineChart_isOpenEmbedding K pX hU
  have hEmbV := affineChart_isOpenEmbedding K pY hV
  let locMap :
      {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U} →
      {w : FieldAnalytification K pY // (⊤ : (Spec (.of K)).Opens) ≤ w.1 ⁻¹ᵁ V} :=
    fun u ↦ ⟨fieldAnalytificationMap K f hf u.1, u.2.trans (u.1.1.preimage_mono hUV)⟩
  have hloc_cont :
      @Continuous _ _ (fieldChartTopology K pX U) (fieldChartTopology K pY V) locMap := by
    refine continuous_to_induced_pi (fieldChartTopology K pX U) _ locMap fun b ↦ ?_
    have heq : (fun u : {z : FieldAnalytification K pX //
          (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U} ↦
          evalFieldSection K (locMap u).1.1 V (locMap u).2 b) =
        fun u ↦ evalFieldSection K u.1.1 U u.2 ((f.appLE V U hUV).hom b) :=
      funext fun u ↦ (evalFieldSection_comp K u.1.1 f V U hUV u.2 b).symm
    rw [heq]
    exact @Continuous.comp _ _ _ (fieldChartTopology K pX U) Pi.topologicalSpace _ _ _
      (continuous_apply _) continuous_induced_dom
  have hcomp_cont :
      @Continuous _ _ (fieldChartTopology K pX U) (instTopologicalSpaceFieldAnalytification K pY)
        (Subtype.val ∘ locMap) :=
    cont_comp (fieldChartTopology K pX U) (fieldChartTopology K pY V)
      (instTopologicalSpaceFieldAnalytification K pY)
      (openEmb_continuous (fieldChartTopology K pY V) _ hEmbV) hloc_cont
  let u₀ : {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U} :=
    ⟨x, (top_le_preimage_iff K x.1 U).mpr hxU⟩
  have hnhds : map Subtype.val (@nhds _ (fieldChartTopology K pX U) u₀) = 𝓝 x :=
    openEmb_map_nhds (fieldChartTopology K pX U) _ hEmbU u₀
  rw [ContinuousAt, ← hnhds, tendsto_map'_iff]
  let _ := fieldChartTopology K pX U
  exact hcomp_cont.continuousAt

/-- Evaluating the top-section map of `Spec.map psi : Spec K -> Spec A` against
the global-section isomorphism on `Spec A` recovers the underlying ring homomorphism `psi`. -/
theorem specMap_appLE_top_eq (K : Type) [Field K] (A : Type) [CommRing A]
    (ψ : CommRingCat.of A ⟶ CommRingCat.of K) :
    (Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map ψ).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (.of K)).hom = ψ := by
  have happ : (Spec.map ψ).appLE ⊤ ⊤ le_top = (Spec.map ψ).appTop :=
    (Spec.map ψ).app_eq_appLE.symm
  rw [happ, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality ψ,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Any `K`-scheme section `x : Spec K -> Spec A` induces a `K`-algebra homomorphism on global
sections. -/
theorem affineSection_appLE_commutes (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A]
    (x : FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K A)))) (c : K) :
    ((Scheme.ΓSpecIso (.of A)).inv ≫ x.1.appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (.of K)).hom).hom (algebraMap K A c) = c := by
  have happ : x.1.appLE ⊤ ⊤ le_top = x.1.appTop := x.1.app_eq_appLE.symm
  have hmor : CommRingCat.ofHom (algebraMap K A) ≫ (Scheme.ΓSpecIso (.of A)).inv ≫
      x.1.appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (.of K)).hom = 𝟙 (CommRingCat.of K) := by
    rw [happ, ← Category.assoc,
      Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K A)),
      Category.assoc, ← Category.assoc _ x.1.appTop, ← Scheme.Hom.comp_appTop,
      x.2, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom hmor c

/-- Reconstructing a morphism `x : Spec K -> Spec A` from its induced map on global sections
recovers `x`. -/
theorem affineSection_specMap_leftInv (K : Type) [Field K] (A : Type) [CommRing A]
    (f : Spec (.of K) ⟶ Spec (.of A)) :
    Spec.map (CommRingCat.ofHom
      ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appLE ⊤ ⊤ le_top ≫
        (Scheme.ΓSpecIso (.of K)).hom).hom) = f := by
  rcases Spec.map_surjective f with ⟨ψ, rfl⟩
  have heq := specMap_appLE_top_eq K A ψ
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦
    ConcreteCategory.congr_hom heq a))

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

private lemma affineAnalytification_isInducing (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    (A : Type) [CommRing A] [Algebra K A] :
    Topology.IsInducing
      (fun x : FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K A))) ↦
        (affineAnalytificationEquiv K A x : A → K)) := by
  let pX := Spec.map (CommRingCat.ofHom (algebraMap K A))
  have hEmb := affineChart_isOpenEmbedding K pX (isAffineOpen_top (Spec (.of A)))
  let topEquiv :
      FieldAnalytification K pX ≃
      {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ ⊤} :=
    { toFun := fun x ↦ ⟨x, le_top⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ Subtype.ext rfl }
  have htop_eq : instTopologicalSpaceFieldAnalytification K pX =
      TopologicalSpace.induced topEquiv (fieldChartTopology K pX ⊤) := by
    have h1 : fieldChartTopology K pX ⊤ =
        TopologicalSpace.induced Subtype.val (instTopologicalSpaceFieldAnalytification K pX) :=
      openEmb_eq_induced (fieldChartTopology K pX ⊤) _ hEmb
    have h2 : ∀ t : TopologicalSpace (FieldAnalytification K pX),
        t = TopologicalSpace.induced topEquiv (TopologicalSpace.induced Subtype.val t) := by
      intro t
      rw [induced_compose]
      exact induced_id.symm
    rw [h2 (instTopologicalSpaceFieldAnalytification K pX), ← h1]
  refine ⟨?_⟩
  rw [htop_eq, induced_compose]
  let t1 : TopologicalSpace (FieldAnalytification K pX) :=
    TopologicalSpace.induced
      ((fun u (a : Γ(Spec (.of A), ⊤)) ↦ evalFieldSection K u.1.1 ⊤ u.2 a) ∘ topEquiv)
      Pi.topologicalSpace
  let t2 : TopologicalSpace (FieldAnalytification K pX) :=
    TopologicalSpace.induced (fun x ↦ (affineAnalytificationEquiv K A x : A → K))
      Pi.topologicalSpace
  change t1 = t2
  apply le_antisymm
  · refine le_induced_pi t1 _ fun a ↦ ?_
    exact @Continuous.comp _ _ _ t1 Pi.topologicalSpace _ _ _
      (continuous_apply ((Scheme.ΓSpecIso (.of A)).inv.hom a)) continuous_induced_dom
  · refine le_induced_pi t2 _ fun s ↦ ?_
    have hs : (fun x : FieldAnalytification K pX ↦ evalFieldSection K x.1 ⊤ le_rfl s) =
        fun x ↦ affineAnalytificationEquiv K A x ((Scheme.ΓSpecIso (.of A)).hom.hom s) := by
      ext x
      change evalFieldSection K x.1 ⊤ le_rfl s =
        evalFieldSection K x.1 ⊤ le_rfl
          ((Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom s))
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    have hc : @Continuous _ _ t2 _
        (fun x : FieldAnalytification K pX ↦
          affineAnalytificationEquiv K A x ((Scheme.ΓSpecIso (.of A)).hom.hom s)) :=
      @Continuous.comp _ _ _ t2 Pi.topologicalSpace _ _ _
        (continuous_apply _) continuous_induced_dom
    have hs' : (fun x : FieldAnalytification K pX ↦
        affineAnalytificationEquiv K A x ((Scheme.ΓSpecIso (.of A)).hom.hom s)) =
        fun a ↦ ((fun u a ↦ evalFieldSection K u.1.1 ⊤ u.2 a) ∘ topEquiv) a s := hs.symm
    exact hs' ▸ hc

private lemma continuous_mvPolynomial_eval (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ} (P : MvPolynomial (Fin n) K) :
    Continuous (fun v : Fin n → K ↦ MvPolynomial.eval v P) := by
  refine MvPolynomial.induction_on (motive := fun Q ↦ Continuous fun v : Fin n → K ↦
    MvPolynomial.eval v Q) P (fun c ↦ ?_) (fun p q hp hq ↦ ?_) (fun p i hp ↦ ?_)
  · simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ : Fin n → K ↦ c)
  · exact (hp.add hq).congr fun v ↦ (map_add (MvPolynomial.eval v) p q).symm
  · exact (hp.mul (continuous_apply i)).congr fun v ↦
      ((map_mul (MvPolynomial.eval v) p (MvPolynomial.X i)).trans
        (congrArg ((MvPolynomial.eval v) p * ·) (MvPolynomial.eval_X i))).symm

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
        {v : Fin n → K | ∀ P ∈ RingHom.ker π.toRingHom, MvPolynomial.eval v P = 0} := by
  intro coords
  have heval : ∀ (x : FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K A))))
      (P : MvPolynomial (Fin n) K),
      affineAnalytificationEquiv K A x (π P) = MvPolynomial.eval (coords x) P := by
    intro x P
    have hhom : (affineAnalytificationEquiv K A x).comp π =
        MvPolynomial.aeval (R := K) (coords x) :=
      MvPolynomial.algHom_ext fun j ↦ (MvPolynomial.aeval_X (coords x) j).symm
    exact AlgHom.congr_fun hhom P
  have hindA_eq : instTopologicalSpaceFieldAnalytification K
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) =
      TopologicalSpace.induced
        (fun x : FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K A))) ↦
          (affineAnalytificationEquiv K A x : A → K)) Pi.topologicalSpace :=
    (affineAnalytification_isInducing K A).eq_induced
  have hind : Topology.IsInducing coords := by
    let tA := TopologicalSpace.induced
      (fun x : FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K A))) ↦
        (affineAnalytificationEquiv K A x : A → K)) Pi.topologicalSpace
    let tC := TopologicalSpace.induced coords Pi.topologicalSpace
    have hle1 : tA ≤ tC := le_induced_pi tA coords fun j ↦
      cont_comp tA Pi.topologicalSpace _ (continuous_apply (π (MvPolynomial.X j)))
        ((@continuous_def _ _ tA Pi.topologicalSpace _).mpr fun s hs ↦ ⟨s, hs, rfl⟩)
    have hle2 : tC ≤ tA := by
      refine le_induced_pi tC
        (fun x ↦ (affineAnalytificationEquiv K A x : A → K)) fun a ↦ ?_
      rcases hπ a with ⟨P, rfl⟩
      exact (@continuous_def _ _ tC _ _).mpr fun s hs ↦
        ⟨(fun v : Fin n → K ↦ MvPolynomial.eval v P) ⁻¹' s,
          hs.preimage (continuous_mvPolynomial_eval K P),
          Set.ext fun x ↦ by
            change MvPolynomial.eval (coords x) P ∈ s ↔ affineAnalytificationEquiv K A x (π P) ∈ s
            rw [heval x P]⟩
    have hEq : tA = tC := TopologicalSpace.ext_iff.mpr fun s ↦
      ⟨fun hs ↦ hle2 s hs, fun hs ↦ hle1 s hs⟩
    exact @Topology.IsInducing.mk _ _ (instTopologicalSpaceFieldAnalytification K _)
      Pi.topologicalSpace coords (hindA_eq.trans hEq)
  have hinj : Function.Injective coords := by
    intro x y hxy
    apply (affineAnalytificationEquiv K A).injective
    ext a
    rcases hπ a with ⟨P, rfl⟩
    rw [heval x P, heval y P, hxy]
  have hrange : Set.range coords =
      {v : Fin n → K | ∀ P ∈ RingHom.ker π.toRingHom, MvPolynomial.eval v P = 0} := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩ P hP
      rw [← heval x P, show π P = 0 from hP, map_zero]
    · intro hv
      let ψ : MvPolynomial (Fin n) K →ₐ[K] K := MvPolynomial.aeval v
      have hker : ∀ P Q : MvPolynomial (Fin n) K, π P = π Q → ψ P = ψ Q := by
        intro P Q hPQ
        have hsub : P - Q ∈ RingHom.ker π.toRingHom := by
          change π (P - Q) = 0
          rw [map_sub, hPQ, sub_self]
        exact sub_eq_zero.mp ((map_sub ψ P Q).symm.trans (hv (P - Q) hsub))
      choose lift hlift using hπ
      let φ : A →ₐ[K] K :=
        { toFun := fun a ↦ ψ (lift a)
          map_one' := (hker (lift 1) 1 ((hlift 1).trans (map_one π).symm)).trans (map_one ψ)
          map_mul' := fun a b ↦
            (hker (lift (a * b)) (lift a * lift b)
              ((hlift (a * b)).trans ((map_mul π _ _).trans
                (congrArg₂ (· * ·) (hlift a) (hlift b))).symm)).trans (map_mul ψ _ _)
          map_zero' := (hker (lift 0) 0 ((hlift 0).trans (map_zero π).symm)).trans (map_zero ψ)
          map_add' := fun a b ↦
            (hker (lift (a + b)) (lift a + lift b)
              ((hlift (a + b)).trans ((map_add π _ _).trans
                (congrArg₂ (· + ·) (hlift a) (hlift b))).symm)).trans (map_add ψ _ _)
          commutes' := fun c ↦
            (hker (lift (algebraMap K A c)) (algebraMap K _ c)
              ((hlift _).trans (π.commutes c).symm)).trans (ψ.commutes c) }
      refine ⟨(affineAnalytificationEquiv K A).symm φ, ?_⟩
      ext j
      change (affineAnalytificationEquiv K A ((affineAnalytificationEquiv K A).symm φ))
        (π (MvPolynomial.X j)) = v j
      rw [(affineAnalytificationEquiv K A).apply_symm_apply]
      exact (hker _ (MvPolynomial.X j) (hlift _)).trans (MvPolynomial.aeval_X v j)
  have hclosed : IsClosed (Set.range coords) := by
    rw [hrange]
    have hEq : {v : Fin n → K | ∀ P ∈ RingHom.ker π.toRingHom, MvPolynomial.eval v P = 0} =
        ⋂ P : RingHom.ker π.toRingHom, {v : Fin n → K | MvPolynomial.eval v P.1 = 0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    rw [hEq]
    exact isClosed_iInter fun P ↦ isClosed_singleton.preimage (continuous_mvPolynomial_eval K P.1)
  exact ⟨⟨⟨hind, hinj⟩, hclosed⟩, hrange⟩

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

private lemma baseAnalytification_subsingleton (K : Type) [Field K] :
    Subsingleton (FieldAnalytification K (𝟙 (Spec (.of K)))) :=
  ⟨fun x y ↦ Subtype.ext ((Category.comp_id x.1).symm.trans
    (x.2.trans (y.2.symm.trans (Category.comp_id y.1))))⟩

private noncomputable def baseAnalytificationPt (K : Type) [Field K] :
    FieldAnalytification K (𝟙 (Spec (.of K))) :=
  ⟨𝟙 (Spec (.of K)), Category.comp_id _⟩

private lemma chart_closedEmbedding_of_locallyOfFiniteType (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX]
    {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ (n : ℕ) (emb :
      {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} → (Fin n → K)),
      @Topology.IsClosedEmbedding _ _ (fieldChartTopology K pX U) Pi.topologicalSpace emb := by
  let baseHom : K →+* Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appLE ⊤ U le_top).hom
  have hft : baseHom.FiniteType := by
    have hr : RingHom.FiniteType (pX.appLE ⊤ U le_top).hom :=
      pX.finiteType_appLE (isAffineOpen_top (Spec (.of K))) hU le_top
    have hiso : RingHom.FiniteType (Scheme.ΓSpecIso (.of K)).inv.hom :=
      RingHom.FiniteType.of_surjective _
        ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of K)).inv).mp inferInstance).2
    exact hr.comp hiso
  let _ : Algebra K Γ(X, U) := baseHom.toAlgebra
  have halg_ft : Algebra.FiniteType K Γ(X, U) := hft
  rcases (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := K) (S := Γ(X, U))).mp halg_ft with
    ⟨n, π, hπ⟩
  let Chart := {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U}
  let evalAlg : Chart → (Γ(X, U) →ₐ[K] K) := fun u ↦
    { toRingHom := evalFieldRingHom K u.1.1 U u.2
      commutes' := fun c ↦ evalFieldSection_base K u.1 U u.2 c }
  let coords : Chart → (Fin n → K) := fun u j ↦ evalAlg u (π (MvPolynomial.X j))
  have heval : ∀ (u : Chart) (P : MvPolynomial (Fin n) K),
      evalAlg u (π P) = MvPolynomial.eval (coords u) P := fun u P ↦
    AlgHom.congr_fun
      (MvPolynomial.algHom_ext (fun j ↦ (MvPolynomial.aeval_X (coords u) j).symm) :
        (evalAlg u).comp π = MvPolynomial.aeval (R := K) (coords u)) P
  let tU := fieldChartTopology K pX U
  let tC := TopologicalSpace.induced coords Pi.topologicalSpace
  have hind : @Topology.IsInducing _ _ tU Pi.topologicalSpace coords := by
    have hle1 : tU ≤ tC := le_induced_pi tU coords fun j ↦
      cont_comp tU Pi.topologicalSpace _ (continuous_apply (π (MvPolynomial.X j)))
        ((@continuous_def _ _ tU Pi.topologicalSpace _).mpr fun s hs ↦ ⟨s, hs, rfl⟩)
    have hle2 : tC ≤ tU := by
      refine le_induced_pi tC
        (fun u : Chart ↦ fun a : Γ(X, U) ↦ evalFieldSection K u.1.1 U u.2 a) fun a ↦ ?_
      rcases hπ a with ⟨P, rfl⟩
      exact (@continuous_def _ _ tC _ _).mpr fun s hs ↦
        ⟨(fun v : Fin n → K ↦ MvPolynomial.eval v P) ⁻¹' s,
          hs.preimage (continuous_mvPolynomial_eval K P),
          Set.ext fun u ↦ by
            change MvPolynomial.eval (coords u) P ∈ s ↔
              evalFieldSection K u.1.1 U u.2 (π P) ∈ s
            rw [← heval u P]
            rfl⟩
    have hEq : tU = tC := TopologicalSpace.ext_iff.mpr fun s ↦
      ⟨fun hs ↦ hle2 s hs, fun hs ↦ hle1 s hs⟩
    exact @Topology.IsInducing.mk _ _ tU Pi.topologicalSpace coords hEq
  have hinj : Function.Injective coords := by
    intro u v huv
    apply chartPoint_eq_of_eval_eq K hU
    intro a
    rcases hπ a with ⟨P, rfl⟩
    exact (heval u P).trans ((congrArg (MvPolynomial.eval · P) huv).trans (heval v P).symm)
  have hrange : Set.range coords =
      {v : Fin n → K | ∀ P ∈ RingHom.ker π.toRingHom, MvPolynomial.eval v P = 0} := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩ P (hP : π P = 0)
      rw [← heval u P, hP, map_zero]
    · intro hv
      let ψ : MvPolynomial (Fin n) K →ₐ[K] K := MvPolynomial.aeval v
      have hker : ∀ P Q, π P = π Q → ψ P = ψ Q := fun P Q hPQ ↦
        sub_eq_zero.mp ((map_sub ψ P Q).symm.trans
          (hv (P - Q) (show π (P - Q) = 0 by rw [map_sub, hPQ, sub_self])))
      choose lift hlift using hπ
      let φ : Γ(X, U) →+* K :=
        { toFun := fun a ↦ ψ (lift a)
          map_one' := (hker _ 1 ((hlift 1).trans (map_one π).symm)).trans (map_one ψ)
          map_mul' := fun a b ↦ (hker _ (lift a * lift b)
            ((hlift _).trans ((map_mul π _ _).trans
              (congrArg₂ (· * ·) (hlift a) (hlift b))).symm)).trans (map_mul ψ _ _)
          map_zero' := (hker _ 0 ((hlift 0).trans (map_zero π).symm)).trans (map_zero ψ)
          map_add' := fun a b ↦ (hker _ (lift a + lift b)
            ((hlift _).trans ((map_add π _ _).trans
              (congrArg₂ (· + ·) (hlift a) (hlift b))).symm)).trans (map_add ψ _ _) }
      have hφ : ∀ c : K,
          φ ((pX.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) = c := fun c ↦
        (hker _ (algebraMap K _ c) ((hlift _).trans (π.commutes c).symm)).trans (ψ.commutes c)
      let u := affineChartPointOfRingHom K pX hU φ hφ
      refine ⟨u, funext fun j ↦ ?_⟩
      exact (evalFieldSection_fromSpec K hU φ u.2 (π (MvPolynomial.X j))).trans
        ((hker _ (MvPolynomial.X j) (hlift _)).trans (MvPolynomial.aeval_X v j))
  have hcl : IsClosed (Set.range coords) := by
    rw [hrange]
    have hEq : {v : Fin n → K | ∀ P ∈ RingHom.ker π.toRingHom, MvPolynomial.eval v P = 0} =
        ⋂ P : RingHom.ker π.toRingHom, {v : Fin n → K | MvPolynomial.eval v P.1 = 0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    rw [hEq]
    exact isClosed_iInter fun P ↦ isClosed_singleton.preimage (continuous_mvPolynomial_eval K P.1)
  exact ⟨n, coords, @Topology.IsClosedEmbedding.mk _ _ tU Pi.topologicalSpace _
    (@Topology.IsEmbedding.mk _ _ tU Pi.topologicalSpace _ hind hinj) hcl⟩

private lemma chart_t2_firstCountable_secondCountable (K : Type) [NormedField K] [ProperSpace K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX]
    {U : X.Opens} (hU : IsAffineOpen U) :
    let _ := fieldChartTopology K pX U
    T2Space {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} ∧
      FirstCountableTopology
        {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} ∧
      SecondCountableTopology
        {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} := by
  rcases chart_closedEmbedding_of_locallyOfFiniteType K pX hU with ⟨n, emb, hemb⟩
  let _ := fieldChartTopology K pX U
  exact ⟨hemb.isEmbedding.t2Space,
    hemb.isInducing.firstCountableTopology,
    hemb.isInducing.secondCountableTopology⟩

private lemma analytification_t1Space (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) :
    T1Space (FieldAnalytification K pX) := by
  refine ⟨fun x ↦ ?_⟩
  rw [isClosed_iSup_iff]
  rintro ⟨U, hU⟩
  rw [isClosed_coinduced]
  let _ := fieldChartTopology K pX U
  have ht2 : T2Space {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U} := by
    have hinj : Function.Injective
        (fun u : {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U} ↦
          fun a : Γ(X, U) ↦ evalFieldSection K u.1.1 U u.2 a) :=
      fun u v h ↦ chartPoint_eq_of_eval_eq K hU (congrFun h)
    exact Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, hinj⟩
  by_cases hx : (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U
  · have hpre : (Subtype.val :
        {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U} →
        FieldAnalytification K pX) ⁻¹' {x} = {⟨x, hx⟩} := by
      ext u
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [hpre]
    exact isClosed_singleton
  · have hpre : (Subtype.val :
        {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U} →
        FieldAnalytification K pX) ⁻¹' {x} = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hx u.2
    rw [hpre]
    exact isClosed_empty

private lemma analytification_secondCountable_of_compactSpace (K : Type) [NormedField K]
    [ProperSpace K] {X : Scheme.{0}} (pX : X ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [CompactSpace X] :
    SecondCountableTopology (FieldAnalytification K pX) := by
  have hcov : ∀ z : X, ∃ U : {V : X.Opens // IsAffineOpen V}, z ∈ (U.1 : Set X) := by
    intro z
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show z ∈ (⊤ : X.Opens) from trivial)
      with ⟨U, hU, hzU, _⟩
    exact ⟨⟨U, hU⟩, hzU⟩
  rcases isCompact_univ.elim_finite_subcover
    (fun U : {V : X.Opens // IsAffineOpen V} ↦ (U.1 : Set X))
    (fun U ↦ U.1.2) (fun z _ ↦ Set.mem_iUnion.mpr (hcov z)) with ⟨S, hScov⟩
  let W : S → Set (FieldAnalytification K pX) := fun U ↦
    Set.range (Subtype.val :
      {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U.1.1} →
      FieldAnalytification K pX)
  have hWopen : ∀ U : S, IsOpen (W U) :=
    fun U ↦ @Topology.IsOpenEmbedding.isOpen_range _ _ (fieldChartTopology K pX U.1.1) _ _
      (affineChart_isOpenEmbedding K pX U.1.2)
  have hWsc : ∀ U : S, SecondCountableTopology (W U) := by
    intro U
    let _ := fieldChartTopology K pX U.1.1
    have _ : SecondCountableTopology
        {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U.1.1} :=
      (chart_t2_firstCountable_secondCountable K pX U.1.2).2.2
    have hEmb := affineChart_isOpenEmbedding K pX U.1.2
    exact (@Topology.IsEmbedding.toHomeomorph _ _ (fieldChartTopology K pX U.1.1) _ _
      hEmb.isEmbedding).symm.isInducing.secondCountableTopology
  let B : ∀ U : S, Set (Set (W U)) := fun U ↦
    @TopologicalSpace.countableBasis (W U) _ (hWsc U)
  have hBcount : ∀ U : S, (B U).Countable := fun U ↦
    @TopologicalSpace.countable_countableBasis (W U) _ (hWsc U)
  have hBbasis : ∀ U : S, TopologicalSpace.IsTopologicalBasis (B U) := fun U ↦
    @TopologicalSpace.isBasis_countableBasis (W U) _ (hWsc U)
  let Bglob : Set (Set (FieldAnalytification K pX)) :=
    ⋃ U : S, (fun b : Set (W U) ↦ (Subtype.val : W U → FieldAnalytification K pX) '' b) '' B U
  have hCount : Bglob.Countable :=
    Set.countable_iUnion fun U ↦ (hBcount U).image _
  have hBasis : TopologicalSpace.IsTopologicalBasis Bglob := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_, ⟨U, rfl⟩, b, hb, rfl⟩
      exact (hWopen U).isOpenEmbedding_subtypeVal.isOpenMap b ((hBbasis U).isOpen hb)
    · intro x O hxO hOopen
      have hxU_ex := Set.mem_iUnion₂.mp (hScov (Set.mem_univ (toZariski K pX x)))
      rcases hxU_ex with ⟨U, hUS, hxU⟩
      have hxW : x ∈ W ⟨U, hUS⟩ := ⟨⟨x, (top_le_preimage_iff K x.1 U.1).mpr hxU⟩, rfl⟩
      have hOpre : IsOpen ((Subtype.val : W ⟨U, hUS⟩ → FieldAnalytification K pX) ⁻¹' O) :=
        hOopen.preimage continuous_subtype_val
      rcases (hBbasis ⟨U, hUS⟩).exists_subset_of_mem_open (a := ⟨x, hxW⟩) hxO hOpre with
        ⟨b, hbB, hxb, hbO⟩
      refine ⟨Subtype.val '' b, Set.mem_iUnion.mpr ⟨⟨U, hUS⟩, b, hbB, rfl⟩,
        ⟨⟨x, hxW⟩, hxb, rfl⟩, ?_⟩
      rintro _ ⟨y, hyb, rfl⟩
      exact hbO hyb
  exact ⟨⟨Bglob, hCount, hBasis.eq_generateFrom⟩⟩

private lemma isOpenImmersion_affinePullbackMap {X Y S : Scheme.{0}}
    (f : X ⟶ S) (g : Y ⟶ S) {U : X.Opens} {V : Y.Opens} {W : S.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hUW : U ≤ f ⁻¹ᵁ W) (hVW : V ≤ g ⁻¹ᵁ W) :
    let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
    let _ : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
    IsOpenImmersion
      ((pullbackSpecIso Γ(S, W) Γ(X, U) Γ(Y, V)).inv ≫
        pullback.map (Spec.map (f.appLE W U hUW)) (Spec.map (g.appLE W V hVW))
          f g hU.fromSpec hV.fromSpec hW.fromSpec
          (IsAffineOpen.SpecMap_appLE_fromSpec f hW hU hUW)
          (IsAffineOpen.SpecMap_appLE_fromSpec g hW hV hVW)) := by
  let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  let _ : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
  let f' := Spec.map (f.appLE W U hUW)
  let g' := Spec.map (g.appLE W V hVW)
  have hf' : f' ≫ hW.fromSpec = hU.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hW hU hUW
  have hg' : g' ≫ hW.fromSpec = hV.fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g hW hV hVW
  let m1 : pullback f' g' ⟶ pullback (hU.fromSpec ≫ f) (hV.fromSpec ≫ g) :=
    pullback.lift (pullback.fst f' g') (pullback.snd f' g')
      (by rw [← hf', ← hg', ← Category.assoc, ← Category.assoc, pullback.condition])
  let m1inv : pullback (hU.fromSpec ≫ f) (hV.fromSpec ≫ g) ⟶ pullback f' g' :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _)
      ((cancel_mono hW.fromSpec).mp (by
        simp only [Category.assoc, hf', hg']
        simpa only [Category.assoc] using pullback.condition (f := hU.fromSpec ≫ f)
          (g := hV.fromSpec ≫ g)))
  have _ : IsIso m1 := ⟨m1inv,
    pullback.hom_ext (by simp only [m1, m1inv, Category.assoc, pullback.lift_fst, Category.id_comp])
      (by simp only [m1, m1inv, Category.assoc, pullback.lift_snd, Category.id_comp]),
    pullback.hom_ext (by simp only [m1, m1inv, Category.assoc, pullback.lift_fst, Category.id_comp])
      (by simp only [m1, m1inv, Category.assoc, pullback.lift_snd, Category.id_comp])⟩
  let m2 : pullback (hU.fromSpec ≫ f) (hV.fromSpec ≫ g) ⟶ pullback f (hV.fromSpec ≫ g) :=
    pullback.lift (pullback.fst _ _ ≫ hU.fromSpec) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hm2_pb : IsPullback m2 (pullback.fst _ _) (pullback.fst _ _) hU.fromSpec :=
    (IsPullback.of_right
      (by
        have h := (IsPullback.of_hasPullback (hU.fromSpec ≫ f) (hV.fromSpec ≫ g)).flip
        rw [← pullback.lift_snd (pullback.fst (hU.fromSpec ≫ f) (hV.fromSpec ≫ g) ≫ hU.fromSpec)
          (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])] at h
        exact h)
      (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback f (hV.fromSpec ≫ g)).flip)
  have _ : IsOpenImmersion m2 := MorphismProperty.of_isPullback hm2_pb.flip inferInstance
  let m3 : pullback f (hV.fromSpec ≫ g) ⟶ pullback f g :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ hV.fromSpec)
      (by rw [Category.assoc, pullback.condition])
  have hm3_pb : IsPullback m3 (pullback.snd _ _) (pullback.snd _ _) hV.fromSpec :=
    (IsPullback.of_right
      (by
        have h := IsPullback.of_hasPullback f (hV.fromSpec ≫ g)
        rw [← pullback.lift_fst (pullback.fst f (hV.fromSpec ≫ g))
          (pullback.snd _ _ ≫ hV.fromSpec) (by rw [Category.assoc, pullback.condition])] at h
        exact h)
      (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback f g))
  have _ : IsOpenImmersion m3 := MorphismProperty.of_isPullback hm3_pb.flip inferInstance
  have hfac : pullback.map f' g' f g hU.fromSpec hV.fromSpec hW.fromSpec hf' hg' =
      m1 ≫ m2 ≫ m3 :=
    pullback.hom_ext
      (by simp only [m1, m2, m3, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc])
      (by simp only [m1, m2, m3, pullback.map, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc])
  change IsOpenImmersion ((pullbackSpecIso _ _ _).inv ≫
    pullback.map f' g' f g hU.fromSpec hV.fromSpec hW.fromSpec hf' hg')
  rw [hfac]
  exact inferInstance

private lemma isOpen_chartSet (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) {U : X.Opens} (hU : IsAffineOpen U) :
    IsOpen {x : FieldAnalytification K pX | (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} := by
  have hr := openEmb_isOpenMap (fieldChartTopology K pX U)
    (instTopologicalSpaceFieldAnalytification K pX)
    (f := (Subtype.val :
      {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} →
      FieldAnalytification K pX))
    (affineChart_isOpenEmbedding K pX hU) Set.univ (@isOpen_univ _ (fieldChartTopology K pX U))
  have heq : (Subtype.val :
      {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} →
      FieldAnalytification K pX) '' Set.univ =
      {x : FieldAnalytification K pX | (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U} := by
    ext x
    exact ⟨fun ⟨u, _, hu⟩ ↦ by change ⊤ ≤ x.1 ⁻¹ᵁ U; rw [← hu]; exact u.2,
      fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  exact heq ▸ hr

private lemma lift_tensor_point (K : Type) [Field K]
    {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    {U : X.Opens} {V : Y.Opens} {W : S.Opens}
    (hUaff : IsAffineOpen U) (hVaff : IsAffineOpen V) (hWaff : IsAffineOpen W)
    (hUW : U ≤ f ⁻¹ᵁ W) (hVW : V ≤ g ⁻¹ᵁ W)
    (x : Spec (.of K) ⟶ X) (y : Spec (.of K) ⟶ Y) (hxy : x ≫ f = y ≫ g)
    (hxU : (⊤ : (Spec (.of K)).Opens) ≤ x ⁻¹ᵁ U)
    (hyV : (⊤ : (Spec (.of K)).Opens) ≤ y ⁻¹ᵁ V) :
    let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
    let _ : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
    ∃ φ : TensorProduct Γ(S, W) Γ(X, U) Γ(Y, V) →+* K,
      (∀ a b, φ (TensorProduct.tmul Γ(S, W) a b) =
        evalFieldSection K x U hxU a * evalFieldSection K y V hyV b) ∧
      Spec.map (CommRingCat.ofHom φ) ≫
        ((pullbackSpecIso Γ(S, W) Γ(X, U) Γ(Y, V)).inv ≫
          pullback.map (Spec.map (f.appLE W U hUW)) (Spec.map (g.appLE W V hVW))
            f g hUaff.fromSpec hVaff.fromSpec hWaff.fromSpec
            (IsAffineOpen.SpecMap_appLE_fromSpec f hWaff hUaff hUW)
            (IsAffineOpen.SpecMap_appLE_fromSpec g hWaff hVaff hVW)) =
        pullback.lift x y hxy := by
  let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  let _ : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
  let φW : Γ(S, W) →+* K := (evalFieldRingHom K x U hxU).comp (f.appLE W U hUW).hom
  let _ : Algebra Γ(S, W) K := φW.toAlgebra
  let φU' : Γ(X, U) →ₐ[Γ(S, W)] K :=
    { toRingHom := evalFieldRingHom K x U hxU
      commutes' := fun _ ↦ rfl }
  let φV' : Γ(Y, V) →ₐ[Γ(S, W)] K :=
    { toRingHom := evalFieldRingHom K y V hyV
      commutes' := fun c ↦ by
        change evalFieldSection K y V hyV ((g.appLE W V hVW).hom c) =
          evalFieldSection K x U hxU ((f.appLE W U hUW).hom c)
        rw [evalFieldSection_comp, evalFieldSection_comp]
        have hrec : ∀ (z₁ z₂ : Spec (.of K) ⟶ S) (_ : z₁ = z₂)
            (h₁ : (⊤ : (Spec (.of K)).Opens) ≤ z₁ ⁻¹ᵁ W)
            (h₂ : (⊤ : (Spec (.of K)).Opens) ≤ z₂ ⁻¹ᵁ W),
            evalFieldSection K z₁ W h₁ c = evalFieldSection K z₂ W h₂ c := by
          intro z₁ _ h _ _; subst h; rfl
        exact hrec _ _ hxy.symm _ _ }
  let φ : TensorProduct Γ(S, W) Γ(X, U) Γ(Y, V) →+* K :=
    (Algebra.TensorProduct.lift φU' φV' (fun _ _ ↦ mul_comm _ _)).toRingHom
  have htmul : ∀ a b, φ (TensorProduct.tmul Γ(S, W) a b) =
      evalFieldSection K x U hxU a * evalFieldSection K y V hyV b := fun _ _ ↦ rfl
  let pm := pullback.map (Spec.map (f.appLE W U hUW)) (Spec.map (g.appLE W V hVW))
    f g hUaff.fromSpec hVaff.fromSpec hWaff.fromSpec
    (IsAffineOpen.SpecMap_appLE_fromSpec f hWaff hUaff hUW)
    (IsAffineOpen.SpecMap_appLE_fromSpec g hWaff hVaff hVW)
  have hpm_fst : pm ≫ pullback.fst f g =
      pullback.fst (Spec.map (f.appLE W U hUW)) (Spec.map (g.appLE W V hVW)) ≫ hUaff.fromSpec :=
    pullback.lift_fst _ _ _
  have hpm_snd : pm ≫ pullback.snd f g =
      pullback.snd (Spec.map (f.appLE W U hUW)) (Spec.map (g.appLE W V hVW)) ≫ hVaff.fromSpec :=
    pullback.lift_snd _ _ _
  refine ⟨φ, htmul, pullback.hom_ext ?_ ?_⟩
  · have hpbfst : (pullbackSpecIso Γ(S, W) Γ(X, U) Γ(Y, V)).inv ≫
        pullback.fst (Spec.map (f.appLE W U hUW)) (Spec.map (g.appLE W V hVW)) =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) :=
      pullbackSpecIso_inv_fst Γ(S, W) Γ(X, U) Γ(Y, V)
    rw [Category.assoc, Category.assoc, hpm_fst, ← Category.assoc (pullbackSpecIso _ _ _).inv,
      hpbfst, ← Category.assoc, ← Spec.map_comp, pullback.lift_fst,
      factor_through_affineOpen hUaff x hxU]
    refine congrArg (· ≫ hUaff.fromSpec) (congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun a ↦ (htmul a 1).trans ?_)))
    change _ * evalFieldRingHom K y V hyV 1 = _
    rw [map_one, mul_one]
    rfl
  · have hpbsnd : (pullbackSpecIso Γ(S, W) Γ(X, U) Γ(Y, V)).inv ≫
        pullback.snd (Spec.map (f.appLE W U hUW)) (Spec.map (g.appLE W V hVW)) =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) :=
      pullbackSpecIso_inv_snd Γ(S, W) Γ(X, U) Γ(Y, V)
    rw [Category.assoc, Category.assoc, hpm_snd, ← Category.assoc (pullbackSpecIso _ _ _).inv,
      hpbsnd, ← Category.assoc, ← Spec.map_comp, pullback.lift_snd,
      factor_through_affineOpen hVaff y hyV]
    refine congrArg (· ≫ hVaff.fromSpec) (congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun b ↦ (htmul 1 b).trans ?_)))
    change evalFieldRingHom K x U hxU 1 * _ = _
    rw [map_one, one_mul]
    rfl

private lemma eval_on_sub_continuous (K : Type) [Field K]
    [tK : TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {α : Type} [tα : TopologicalSpace α] {X : Scheme.{0}} (pX : X ⟶ Spec (.of K))
    {U : X.Opens} (hU : IsAffineOpen U)
    (proj : α → FieldAnalytification K pX)
    (hproj : @Continuous α (FieldAnalytification K pX) _
      (instTopologicalSpaceFieldAnalytification K pX) proj)
    (hmem : ∀ r : α, (⊤ : (Spec (.of K)).Opens) ≤ (proj r).1 ⁻¹ᵁ U) (a : Γ(X, U)) :
    Continuous (fun r : α ↦ evalFieldSection K (proj r).1 U (hmem r) a) := by
  let pr : α → {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U} :=
    fun r ↦ ⟨proj r, hmem r⟩
  have haux : ∀ (tChart : TopologicalSpace
      {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U})
      (tGlob : TopologicalSpace (FieldAnalytification K pX)),
      tChart = TopologicalSpace.induced Subtype.val tGlob →
      @Continuous α _ _ tGlob proj → @Continuous α _ _ tChart pr := by
    intro _ tGlob hEq hp
    subst hEq
    refine (@continuous_def _ _ _ (TopologicalSpace.induced Subtype.val tGlob) pr).mpr ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (@continuous_def _ _ _ tGlob proj).mp hp t ht
  have hpr := haux (fieldChartTopology K pX U) (instTopologicalSpaceFieldAnalytification K pX)
    (openEmb_eq_induced (fieldChartTopology K pX U)
      (instTopologicalSpaceFieldAnalytification K pX) (affineChart_isOpenEmbedding K pX hU)) hproj
  have hev : @Continuous _ K (fieldChartTopology K pX U) _
      (fun u ↦ evalFieldSection K u.1.1 U u.2 a) :=
    (@continuous_def _ K (fieldChartTopology K pX U) _ _).mpr fun s hs ↦
      ⟨(fun g' : Γ(X, U) → K ↦ g' a) ⁻¹' s, hs.preimage (continuous_apply a), rfl⟩
  exact (@continuous_def _ _ tα tK _).mpr fun s hs ↦
    (@continuous_def _ _ tα (fieldChartTopology K pX U) pr).mp hpr _
      ((@continuous_def _ _ (fieldChartTopology K pX U) tK _).mp hev s hs)

private lemma continuous_to_chart_of_tensor_lift (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {α R A B : Type} [TopologicalSpace α] [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]
    {P : Scheme.{0}} (pP : P ⟶ Spec (.of K))
    (jP : Spec (.of (TensorProduct R A B)) ⟶ P) [IsOpenImmersion jP]
    (invFn : α → FieldAnalytification K pP)
    (evalA : α → A → K) (evalB : α → B → K)
    (hcontA : ∀ a : A, Continuous (fun r : α ↦ evalA r a))
    (hcontB : ∀ b : B, Continuous (fun r : α ↦ evalB r b))
    (hlift : ∀ r : α, ∃ φ : TensorProduct R A B →+* K,
      (∀ a b, φ (TensorProduct.tmul R a b) = evalA r a * evalB r b) ∧
      Spec.map (CommRingCat.ofHom φ) ≫ jP = (invFn r).1) :
    @Continuous α (FieldAnalytification K pP) _
      (instTopologicalSpaceFieldAnalytification K pP) invFn := by
  let O : P.Opens := jP.opensRange
  have hO : IsAffineOpen O := isAffineOpen_opensRange jP
  choose φr hφr_tmul hφr_fac using hlift
  have hmemO : ∀ r : α, (⊤ : (Spec (.of K)).Opens) ≤ (invFn r).1 ⁻¹ᵁ O := fun r ↦ by
    rw [top_le_preimage_iff, ← hφr_fac r]
    exact Set.mem_range_self _
  have hcont_t : ∀ u : TensorProduct R A B, Continuous (fun r : α ↦ φr r u) := fun u ↦
    TensorProduct.induction_on u
      (continuous_const.congr fun r ↦ (map_zero (φr r)).symm)
      (fun a b ↦ ((hcontA a).mul (hcontB b)).congr fun r ↦ (hφr_tmul r a b).symm)
      (fun u₁ u₂ hu₁ hu₂ ↦ (hu₁.add hu₂).congr fun r ↦ (map_add (φr r) u₁ u₂).symm)
  have hle_jP : (⊤ : (Spec (.of (TensorProduct R A B))).Opens) ≤ jP ⁻¹ᵁ O :=
    fun pt _ ↦ Set.mem_range_self pt
  let locInv : α → {z : FieldAnalytification K pP // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ O} :=
    fun r ↦ ⟨invFn r, hmemO r⟩
  let isoT := Scheme.ΓSpecIso (.of (TensorProduct R A B))
  have hloc : @Continuous α _ _ (fieldChartTopology K pP O) locInv :=
    continuous_to_induced_pi _ _ locInv fun s ↦
      (hcont_t (isoT.hom.hom ((jP.appLE O ⊤ hle_jP).hom s))).congr fun r ↦ by
        have ht : (jP.appLE O ⊤ hle_jP).hom s =
            isoT.inv.hom (isoT.hom.hom ((jP.appLE O ⊤ hle_jP).hom s)) :=
          (ConcreteCategory.congr_hom isoT.hom_inv_id ((jP.appLE O ⊤ hle_jP).hom s)).symm
        let t : TensorProduct R A B := isoT.hom.hom ((jP.appLE O ⊤ hle_jP).hom s)
        have h0 : φr r t =
            evalFieldSection K (Spec.map (CommRingCat.ofHom (φr r)) ≫ jP) O
              (le_rfl.trans ((Spec.map (CommRingCat.ofHom (φr r))).preimage_mono hle_jP)) s := by
          rw [← evalFieldSection_comp K _ jP O ⊤ hle_jP le_rfl s]
          change φr r t = evalFieldSection K (Spec.map (CommRingCat.ofHom (φr r))) ⊤ le_top
            ((jP.appLE O ⊤ hle_jP).hom s)
          rw [ht]
          exact (evalFieldSection_specMap K (φr r) t).symm
        have hrec : ∀ (z₁ z₂ : Spec (.of K) ⟶ P) (_ : z₁ = z₂)
            (h₁ : (⊤ : (Spec (.of K)).Opens) ≤ z₁ ⁻¹ᵁ O)
            (h₂ : (⊤ : (Spec (.of K)).Opens) ≤ z₂ ⁻¹ᵁ O),
            evalFieldSection K z₁ O h₁ s = evalFieldSection K z₂ O h₂ s := by
          intro z₁ _ h _ _; subst h; rfl
        exact h0.trans (hrec _ (invFn r).1 (hφr_fac r) _ (hmemO r))
  exact cont_comp _ (fieldChartTopology K pP O) (instTopologicalSpaceFieldAnalytification K pP)
    (openEmb_continuous (fieldChartTopology K pP O)
      (instTopologicalSpaceFieldAnalytification K pP) (affineChart_isOpenEmbedding K pP hO))
    hloc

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
            ((congrArg (· ≫ pX) (pullback.lift_fst _ _ _)).trans q.1.1.2)⟩) := by
  refine continuous_iff_continuousAt.mpr fun q ↦ ?_
  let pP : pullback f g ⟶ Spec (.of K) := pullback.fst f g ≫ pX
  let invMap :
      {r : FieldAnalytification K pX × FieldAnalytification K pY //
        fieldAnalytificationMap K f hf r.1 = fieldAnalytificationMap K g hg r.2} →
      FieldAnalytification K pP :=
    fun r ↦ ⟨pullback.lift r.1.1.1 r.1.2.1 (congrArg Subtype.val r.2),
      (Category.assoc _ (pullback.fst f g) pX).symm.trans
        ((congrArg (· ≫ pX) (pullback.lift_fst _ _ _)).trans r.1.1.2)⟩
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
      (show (fieldAnalytificationMap K f hf q.1.1).1.base (⊥ : PrimeSpectrum K) ∈
        (⊤ : S.Opens) from trivial) with ⟨W, hW, hqW, _⟩
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show q.1.1.1.base (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ W from hqW) with ⟨U, hU, hqU, hUW⟩
  have hqW' : (fieldAnalytificationMap K g hg q.1.2).1.base (⊥ : PrimeSpectrum K) ∈ W := by
    rw [← q.2]
    exact hqW
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show q.1.2.1.base (⊥ : PrimeSpectrum K) ∈ g ⁻¹ᵁ W from hqW') with ⟨V, hV, hqV, hVW⟩
  have hUaff : IsAffineOpen U := hU
  have hVaff : IsAffineOpen V := hV
  have hWaff : IsAffineOpen W := hW
  let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  let _ : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
  let jP : Spec (.of (TensorProduct Γ(S, W) Γ(X, U) Γ(Y, V))) ⟶ pullback f g :=
    (pullbackSpecIso Γ(S, W) Γ(X, U) Γ(Y, V)).inv ≫
      pullback.map (Spec.map (f.appLE W U hUW)) (Spec.map (g.appLE W V hVW))
        f g hUaff.fromSpec hVaff.fromSpec hWaff.fromSpec
        (IsAffineOpen.SpecMap_appLE_fromSpec f hWaff hUaff hUW)
        (IsAffineOpen.SpecMap_appLE_fromSpec g hWaff hVaff hVW)
  have _ : IsOpenImmersion jP :=
    isOpenImmersion_affinePullbackMap f g hUaff hVaff hWaff hUW hVW
  let N : Set {r : FieldAnalytification K pX × FieldAnalytification K pY //
      fieldAnalytificationMap K f hf r.1 = fieldAnalytificationMap K g hg r.2} :=
    {r | (⊤ : (Spec (.of K)).Opens) ≤ r.1.1.1 ⁻¹ᵁ U ∧
         (⊤ : (Spec (.of K)).Opens) ≤ r.1.2.1 ⁻¹ᵁ V}
  have hNopen : IsOpen N :=
    ((isOpen_chartSet K pX hUaff).preimage (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_chartSet K pY hVaff).preimage (continuous_snd.comp continuous_subtype_val))
  have hqN : q ∈ N :=
    ⟨(top_le_preimage_iff K q.1.1.1 U).mpr hqU, (top_le_preimage_iff K q.1.2.1 V).mpr hqV⟩
  have hcontU : ∀ a : Γ(X, U),
      Continuous (fun r : N ↦ evalFieldSection K r.1.1.1.1 U r.2.1 a) :=
    eval_on_sub_continuous K pX hUaff (fun r : N ↦ r.1.1.1)
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) (fun r ↦ r.2.1)
  have hcontV : ∀ b : Γ(Y, V),
      Continuous (fun r : N ↦ evalFieldSection K r.1.1.2.1 V r.2.2 b) :=
    eval_on_sub_continuous K pY hVaff (fun r : N ↦ r.1.1.2)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) (fun r ↦ r.2.2)
  have hNcont := continuous_to_chart_of_tensor_lift K pP jP (fun r : N ↦ invMap r.1)
    (fun r a ↦ evalFieldSection K r.1.1.1.1 U r.2.1 a)
    (fun r b ↦ evalFieldSection K r.1.1.2.1 V r.2.2 b) hcontU hcontV
    (fun r ↦ lift_tensor_point K f g hUaff hVaff hWaff hUW hVW r.1.1.1.1 r.1.1.2.1
      (congrArg Subtype.val r.1.2) r.2.1 r.2.2)
  intro S hS
  have hpre : IsOpen ((fun r : N ↦ invMap r.1) ⁻¹'
      @interior _ (instTopologicalSpaceFieldAnalytification K pP) S) :=
    (@continuous_def _ _ _ (instTopologicalSpaceFieldAnalytification K pP) _).mp hNcont _
      (@isOpen_interior _ (instTopologicalSpaceFieldAnalytification K pP) S)
  have hqmem : (⟨q, hqN⟩ : N) ∈ (fun r : N ↦ invMap r.1) ⁻¹'
      @interior _ (instTopologicalSpaceFieldAnalytification K pP) S :=
    (@mem_interior_iff_mem_nhds _ (instTopologicalSpaceFieldAnalytification K pP) _ _).mpr hS
  have hopen := hNopen.isOpenEmbedding_subtypeVal.isOpenMap _ hpre
  refine Filter.mem_map.mpr (Filter.mem_of_superset (hopen.mem_nhds ⟨⟨q, hqN⟩, hqmem, rfl⟩) ?_)
  rintro _ ⟨_, hr, rfl⟩
  exact (@interior_subset _ (instTopologicalSpaceFieldAnalytification K pP) S) hr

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

/-! ### Bounded ultrapower valuation rings and unconditional Chow-free preservation -/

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
    (ultraZeroIdeal K 𝒰).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J z hIJ hzI hzJ ↦ ?_⟩
  · rcases Filter.nonempty_of_mem h1 with ⟨_, hi⟩
    exact one_ne_zero hi
  · have hnz : {i : I | z i ≠ 0} ∈ (𝒰 : Filter I) :=
      (Ultrafilter.mem_or_compl_mem 𝒰 {i : I | z i = 0}).resolve_left hzI
    let invz : I → K := fun i ↦ (z i)⁻¹
    have hdiff : (1 : I → K) - invz * z ∈ ultraZeroIdeal K 𝒰 := by
      refine Filter.mem_of_superset hnz fun i hi ↦ ?_
      change 1 - (z i)⁻¹ * z i = 0
      rw [inv_mul_cancel₀ hi, sub_self]
    have h1 : (1 : I → K) = (1 - invz * z) + invz * z := (sub_add_cancel 1 _).symm
    rw [h1]
    exact J.add_mem (hIJ hdiff) (J.mul_mem_left invz hzJ)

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

private lemma boundedUltra_rep_bounded (K : Type) [NormedField K] {I : Type}
    (𝒰 : Ultrafilter I) {z : I → K}
    (hz : Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) z ∈ boundedUltraSubalgebra K 𝒰) :
    ∃ M : ℝ, {i : I | ‖z i‖ ≤ M} ∈ (𝒰 : Filter I) := by
  rcases hz with ⟨w, M, hw, hM⟩
  have heq : {i : I | z i - w i = 0} ∈ (𝒰 : Filter I) :=
    show z - w ∈ ultraZeroIdeal K 𝒰 from Ideal.Quotient.eq.mp hw.symm
  refine ⟨M, Filter.mem_of_superset (Filter.inter_mem hM heq) fun i ⟨hi, hzw⟩ ↦ ?_⟩
  change ‖z i‖ ≤ M
  rw [sub_eq_zero.mp hzw]
  exact hi

private lemma boundedUltra_valuationRing (K : Type) [NormedField K] {I : Type}
    (𝒰 : Ultrafilter I) : ValuationRing (BoundedUltraRing K 𝒰) := by
  rw [ValuationRing.iff_dvd_total]
  refine ⟨?_⟩
  rintro ⟨q₁, _⟩ ⟨q₂, _⟩
  rcases Ideal.Quotient.mk_surjective q₁ with ⟨z₁, rfl⟩
  rcases Ideal.Quotient.mk_surjective q₂ with ⟨z₂, rfl⟩
  rcases Ultrafilter.mem_or_compl_mem 𝒰 {i : I | ‖z₁ i‖ ≤ ‖z₂ i‖} with hle | hgt
  · right
    let w : I → K := fun i ↦ z₁ i / z₂ i
    have hw_bd : {i : I | ‖w i‖ ≤ 1} ∈ (𝒰 : Filter I) := by
      refine Filter.mem_of_superset hle fun i (hi : ‖z₁ i‖ ≤ ‖z₂ i‖) ↦ ?_
      change ‖z₁ i / z₂ i‖ ≤ 1
      rw [norm_div]
      exact div_le_one_of_le₀ hi (norm_nonneg _)
    refine ⟨⟨Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) w, w, 1, rfl, hw_bd⟩, Subtype.ext ?_⟩
    change Ideal.Quotient.mk _ z₁ = Ideal.Quotient.mk _ z₂ * Ideal.Quotient.mk _ w
    rw [← map_mul, Ideal.Quotient.eq]
    change {i : I | z₁ i - z₂ i * (z₁ i / z₂ i) = 0} ∈ (𝒰 : Filter I)
    refine Filter.mem_of_superset hle fun i (hi : ‖z₁ i‖ ≤ ‖z₂ i‖) ↦ ?_
    change z₁ i - z₂ i * (z₁ i / z₂ i) = 0
    by_cases hz : z₂ i = 0
    · rw [hz, norm_zero] at hi
      rw [norm_le_zero_iff.mp hi, hz, zero_mul, sub_self]
    · rw [mul_div_cancel₀ _ hz, sub_self]
  · left
    let w : I → K := fun i ↦ z₂ i / z₁ i
    have hw_bd : {i : I | ‖w i‖ ≤ 1} ∈ (𝒰 : Filter I) := by
      refine Filter.mem_of_superset hgt fun i (hi : ¬ ‖z₁ i‖ ≤ ‖z₂ i‖) ↦ ?_
      change ‖z₂ i / z₁ i‖ ≤ 1
      rw [norm_div]
      exact div_le_one_of_le₀ (lt_of_not_ge hi).le (norm_nonneg _)
    refine ⟨⟨Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) w, w, 1, rfl, hw_bd⟩, Subtype.ext ?_⟩
    change Ideal.Quotient.mk _ z₂ = Ideal.Quotient.mk _ z₁ * Ideal.Quotient.mk _ w
    rw [← map_mul, Ideal.Quotient.eq]
    change {i : I | z₂ i - z₁ i * (z₂ i / z₁ i) = 0} ∈ (𝒰 : Filter I)
    refine Filter.mem_of_superset hgt fun i (hi : ¬ ‖z₁ i‖ ≤ ‖z₂ i‖) ↦ ?_
    change z₂ i - z₁ i * (z₂ i / z₁ i) = 0
    have hlt : ‖z₂ i‖ < ‖z₁ i‖ := lt_of_not_ge hi
    have hz : z₁ i ≠ 0 := fun h ↦ not_lt_of_ge (norm_nonneg (z₂ i)) (by rwa [h, norm_zero] at hlt)
    rw [mul_div_cancel₀ _ hz, sub_self]

private lemma boundedUltra_isFractionRing (K : Type) [NormedField K] {I : Type}
    (𝒰 : Ultrafilter I) : IsFractionRing (BoundedUltraRing K 𝒰) (UltraField K 𝒰) := by
  let _ : ValuationRing (BoundedUltraRing K 𝒰) := boundedUltra_valuationRing K 𝒰
  refine ValuationRing.isFractionRing_iff.mpr ⟨fun q ↦ ?_, Subtype.val_injective⟩
  by_cases hq : q ∈ boundedUltraSubalgebra K 𝒰
  · exact ⟨⟨q, hq⟩, Or.inl rfl⟩
  · rcases Ideal.Quotient.mk_surjective q with ⟨z, rfl⟩
    have hgt1 : {i : I | 1 < ‖z i‖} ∈ (𝒰 : Filter I) := by
      rcases Ultrafilter.mem_or_compl_mem 𝒰 {i : I | ‖z i‖ ≤ 1} with hle | hgt
      · exfalso
        exact hq ⟨z, 1, rfl, hle⟩
      · exact Filter.mem_of_superset hgt fun i (hi : ¬ ‖z i‖ ≤ 1) ↦ lt_of_not_ge hi
    let w : I → K := fun i ↦ (z i)⁻¹
    have hw_bd : {i : I | ‖w i‖ ≤ 1} ∈ (𝒰 : Filter I) := by
      refine Filter.mem_of_superset hgt1 fun i hi ↦ ?_
      change ‖(z i)⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hi.le
    have hwinv : Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) w =
        (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) z)⁻¹ := by
      have hmul : Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) z *
          Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) w = 1 := by
        rw [← map_mul, ← map_one (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)), Ideal.Quotient.eq]
        change {i : I | z i * (z i)⁻¹ - 1 = 0} ∈ (𝒰 : Filter I)
        refine Filter.mem_of_superset hgt1 fun i (hi : 1 < ‖z i‖) ↦ ?_
        have hnz : z i ≠ 0 := fun h ↦ by rw [h, norm_zero] at hi; linarith
        change z i * (z i)⁻¹ - 1 = 0
        rw [mul_inv_cancel₀ hnz, sub_self]
      exact eq_inv_of_mul_eq_one_right hmul
    exact ⟨⟨Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) w, w, 1, rfl, hw_bd⟩, Or.inr hwinv.symm⟩

private lemma boundedUltra_exists_tendsto (K : Type) [NormedField K] [ProperSpace K]
    {I : Type} (𝒰 : Ultrafilter I) (r : BoundedUltraRing K 𝒰) :
    ∃ c : K, ∀ z : I → K, Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) z = r.1 →
      Tendsto z (𝒰 : Filter I) (𝓝 c) := by
  rcases r with ⟨q, z₀, M, rfl, hM⟩
  have hball : {i : I | z₀ i ∈ Metric.closedBall (0 : K) M} ∈ (𝒰 : Filter I) := by
    refine Filter.mem_of_superset hM fun i hi ↦ ?_
    change z₀ i ∈ Metric.closedBall (0 : K) M
    rwa [Metric.mem_closedBall, dist_zero_right]
  rcases (isCompact_closedBall (0 : K) M).ultrafilter_le_nhds' (𝒰.map z₀)
    (Ultrafilter.mem_map.mpr hball) with ⟨c, _, hc⟩
  refine ⟨c, fun z hz ↦ ?_⟩
  have hmem : {i : I | z₀ i - z i = 0} ∈ (𝒰 : Filter I) := Ideal.Quotient.eq.mp hz.symm
  have heq : z₀ =ᶠ[(𝒰 : Filter I)] z :=
    Filter.mem_of_superset hmem fun _ h ↦ sub_eq_zero.mp h
  exact Tendsto.congr' heq hc

private noncomputable def standardPart (K : Type) [NormedField K] [ProperSpace K]
    {I : Type} (𝒰 : Ultrafilter I) : BoundedUltraRing K 𝒰 →ₐ[K] K :=
  { toFun := fun r ↦ Classical.choose (boundedUltra_exists_tendsto K 𝒰 r)
    map_one' := tendsto_nhds_unique
      (Classical.choose_spec (boundedUltra_exists_tendsto K 𝒰 1) (fun _ ↦ 1) rfl)
      tendsto_const_nhds
    map_mul' := fun r₁ r₂ ↦ by
      rcases Ideal.Quotient.mk_surjective r₁.1 with ⟨z₁, hz₁⟩
      rcases Ideal.Quotient.mk_surjective r₂.1 with ⟨z₂, hz₂⟩
      exact tendsto_nhds_unique
        (Classical.choose_spec (boundedUltra_exists_tendsto K 𝒰 (r₁ * r₂)) (z₁ * z₂)
          ((map_mul (Ideal.Quotient.mk _) z₁ z₂).trans (congrArg₂ (· * ·) hz₁ hz₂)))
        ((Classical.choose_spec (boundedUltra_exists_tendsto K 𝒰 r₁) z₁ hz₁).mul
          (Classical.choose_spec (boundedUltra_exists_tendsto K 𝒰 r₂) z₂ hz₂))
    map_zero' := tendsto_nhds_unique
      (Classical.choose_spec (boundedUltra_exists_tendsto K 𝒰 0) (fun _ ↦ 0) rfl)
      tendsto_const_nhds
    map_add' := fun r₁ r₂ ↦ by
      rcases Ideal.Quotient.mk_surjective r₁.1 with ⟨z₁, hz₁⟩
      rcases Ideal.Quotient.mk_surjective r₂.1 with ⟨z₂, hz₂⟩
      exact tendsto_nhds_unique
        (Classical.choose_spec (boundedUltra_exists_tendsto K 𝒰 (r₁ + r₂)) (z₁ + z₂)
          ((map_add (Ideal.Quotient.mk _) z₁ z₂).trans (congrArg₂ (· + ·) hz₁ hz₂)))
        ((Classical.choose_spec (boundedUltra_exists_tendsto K 𝒰 r₁) z₁ hz₁).add
          (Classical.choose_spec (boundedUltra_exists_tendsto K 𝒰 r₂) z₂ hz₂))
    commutes' := fun c ↦ tendsto_nhds_unique
      (Classical.choose_spec (boundedUltra_exists_tendsto K 𝒰 (algebraMap K _ c)) (fun _ ↦ c) rfl)
      tendsto_const_nhds }

private lemma standardPart_tendsto (K : Type) [NormedField K] [ProperSpace K]
    {I : Type} (𝒰 : Ultrafilter I) (r : BoundedUltraRing K 𝒰) (z : I → K)
    (hz : Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) z = r.1) :
    Tendsto z (𝒰 : Filter I) (𝓝 (standardPart K 𝒰 r)) :=
  Classical.choose_spec (boundedUltra_exists_tendsto K 𝒰 r) z hz

private lemma standardPart_isUnit_iff (K : Type) [NormedField K] [ProperSpace K]
    {I : Type} (𝒰 : Ultrafilter I) (r : BoundedUltraRing K 𝒰) :
    IsUnit r ↔ standardPart K 𝒰 r ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : standardPart K 𝒰 (u.val * u.inv) = 1 := by
      rw [u.val_inv, map_one]
    rw [map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro hne
    rcases Ideal.Quotient.mk_surjective r.1 with ⟨z, hz⟩
    have ht := (standardPart_tendsto K 𝒰 r z hz).norm
    have hpos : 0 < ‖standardPart K 𝒰 r‖ / 2 := half_pos (norm_pos_iff.mpr hne)
    have hlow : {i : I | ‖standardPart K 𝒰 r‖ / 2 < ‖z i‖} ∈ (𝒰 : Filter I) :=
      ht (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hne)))
    let w : I → K := fun i ↦ (z i)⁻¹
    have hw_bd : {i : I | ‖w i‖ ≤ (‖standardPart K 𝒰 r‖ / 2)⁻¹} ∈ (𝒰 : Filter I) := by
      refine Filter.mem_of_superset hlow fun i hi ↦ ?_
      change ‖(z i)⁻¹‖ ≤ _
      rw [norm_inv]
      exact inv_anti₀ hpos hi.le
    let rinv : BoundedUltraRing K 𝒰 :=
      ⟨Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) w, w, _, rfl, hw_bd⟩
    have hmul : r * rinv = 1 := by
      apply Subtype.ext
      change r.1 * Ideal.Quotient.mk _ w = 1
      rw [← hz, ← map_mul, ← map_one (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)), Ideal.Quotient.eq]
      change {i : I | (z * w - 1) i = 0} ∈ (𝒰 : Filter I)
      refine Filter.mem_of_superset hlow fun i (hi : ‖standardPart K 𝒰 r‖ / 2 < ‖z i‖) ↦ ?_
      have hnz : z i ≠ 0 := fun h ↦ by rw [h, norm_zero] at hi; linarith
      change z i * (z i)⁻¹ - 1 = 0
      rw [mul_inv_cancel₀ hnz, sub_self]
    exact IsUnit.of_mul_eq_one rinv hmul

private lemma standardPart_ker_isClosedPoint (K : Type) [NormedField K] [ProperSpace K]
    {I : Type} (𝒰 : Ultrafilter I)
    (W : (Spec (.of (BoundedUltraRing K 𝒰))).Opens)
    (hW : (Spec.map (CommRingCat.ofHom (standardPart K 𝒰).toRingHom)).base
      (⊥ : PrimeSpectrum K) ∈ W) :
    W = ⊤ := by
  ext q
  change q ∈ W ↔ True
  simp only [iff_true]
  by_contra hqW
  have hcl : IsClosed ((W : Set (Spec (.of (BoundedUltraRing K 𝒰))))ᶜ) := W.2.isClosed_compl
  have hsub : q.asIdeal ≤ RingHom.ker (standardPart K 𝒰).toRingHom := by
    intro r hr
    by_contra hnr
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hr
      ((standardPart_isUnit_iff K 𝒰 r).mpr hnr))
  have hspec : (Spec.map (CommRingCat.ofHom (standardPart K 𝒰).toRingHom)).base
      (⊥ : PrimeSpectrum K) ∈
      closure ({q} : Set (Spec (.of (BoundedUltraRing K 𝒰)))) := by
    rw [mem_closure_iff]
    intro O hO hmemO
    have hqO : q ∈ O := by
      by_contra hqnot
      rcases (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hO.isClosed_compl with ⟨J, hJ⟩
      have hqZ : q ∈ PrimeSpectrum.zeroLocus (J : Set (BoundedUltraRing K 𝒰)) := by
        rw [← hJ]
        exact hqnot
      have hm2 : (Spec.map (CommRingCat.ofHom (standardPart K 𝒰).toRingHom)).base
          (⊥ : PrimeSpectrum K) ∈ PrimeSpectrum.zeroLocus (J : Set (BoundedUltraRing K 𝒰)) :=
        le_trans hqZ hsub
      have hm3 : (Spec.map (CommRingCat.ofHom (standardPart K 𝒰).toRingHom)).base
          (⊥ : PrimeSpectrum K) ∈ Oᶜ := by
        rw [hJ]
        exact hm2
      exact hm3 hmemO
    exact ⟨q, hqO, rfl⟩
  have hmem : (Spec.map (CommRingCat.ofHom (standardPart K 𝒰).toRingHom)).base
      (⊥ : PrimeSpectrum K) ∈
      ((W : Set (Spec (.of (BoundedUltraRing K 𝒰))))ᶜ) :=
    (IsClosed.closure_subset_iff hcl).mpr (Set.singleton_subset_iff.mpr hqW) hspec
  exact hmem hW

private lemma specialize_ultra_lift (K : Type) [NormedField K] [ProperSpace K]
    {I : Type} (𝒰 : Ultrafilter I) {X : Scheme.{0}} {pX : X ⟶ Spec (.of K)}
    {U : X.Opens} (hU : IsAffineOpen U)
    (xpt : I → {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U})
    (l : Spec (.of (BoundedUltraRing K 𝒰)) ⟶ X)
    (hlξ : Spec.map (CommRingCat.ofHom
        (algebraMap (BoundedUltraRing K 𝒰) (UltraField K 𝒰))) ≫ l =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)).comp
        (RingHom.pi fun i ↦ evalFieldRingHom K (xpt i).1.1 U (xpt i).2))) ≫ hU.fromSpec)
    (x : FieldAnalytification K pX)
    (hx_def : x.1 = Spec.map (CommRingCat.ofHom (standardPart K 𝒰).toRingHom) ≫ l) :
    Tendsto (fun i ↦ (xpt i).1) (𝒰 : Filter I) (𝓝 x) := by
  let φ : Γ(X, U) →+* UltraField K 𝒰 :=
    (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)).comp
      (RingHom.pi fun i ↦ evalFieldRingHom K (xpt i).1.1 U (xpt i).2)
  let ξ : Spec (.of (UltraField K 𝒰)) ⟶ X := Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  let incl : Spec (.of (UltraField K 𝒰)) ⟶ Spec (.of (BoundedUltraRing K 𝒰)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (BoundedUltraRing K 𝒰) (UltraField K 𝒰)))
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x.1.base (⊥ : PrimeSpectrum K) ∈ (⊤ : X.Opens) from trivial) with ⟨U', hU', hxU', _⟩
  have hl_top : l ⁻¹ᵁ U' = ⊤ :=
    standardPart_ker_isClosedPoint K 𝒰 (l ⁻¹ᵁ U') (by
      have hm : x.1.base (⊥ : PrimeSpectrum K) ∈ U' := hxU'
      rw [hx_def] at hm
      exact hm)
  have hl_range : Set.range l.base ⊆ U' := by
    rintro _ ⟨q, rfl⟩
    have hq : q ∈ l ⁻¹ᵁ U' := by rw [hl_top]; trivial
    exact hq
  let ψ : Γ(X, U') →+* BoundedUltraRing K 𝒰 :=
    (l.appLE U' ⊤ (by rw [hl_top]) ≫ (Scheme.ΓSpecIso (.of (BoundedUltraRing K 𝒰))).hom).hom
  have hl_eq : l = Spec.map (CommRingCat.ofHom ψ) ≫ hU'.fromSpec :=
    factor_through_affineOpen hU' l (by rw [hl_top])
  have hxU'_le : (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U' :=
    (top_le_preimage_iff K x.1 U').mpr hxU'
  have hx_eval : ∀ a : Γ(X, U'),
      evalFieldSection K x.1 U' hxU'_le a = standardPart K 𝒰 (ψ a) := by
    intro a
    have hx_eq : x.1 =
        Spec.map (CommRingCat.ofHom ((standardPart K 𝒰).toRingHom.comp ψ)) ≫ hU'.fromSpec := by
      rw [hx_def, hl_eq, ← Category.assoc, ← Spec.map_comp]
      rfl
    have hrec : ∀ (z₁ z₂ : Spec (.of K) ⟶ X) (h : z₁ = z₂)
        (h₁ : (⊤ : (Spec (.of K)).Opens) ≤ z₁ ⁻¹ᵁ U')
        (h₂ : (⊤ : (Spec (.of K)).Opens) ≤ z₂ ⁻¹ᵁ U'),
        evalFieldSection K z₁ U' h₁ a = evalFieldSection K z₂ U' h₂ a := by
      intro z₁ _ h _ _; subst h; rfl
    exact (hrec _ _ hx_eq hxU'_le (hx_eq ▸ hxU'_le)).trans
      (evalFieldSection_fromSpec K hU' ((standardPart K 𝒰).toRingHom.comp ψ) _ a)
  have hξU' : ξ.base (⊥ : PrimeSpectrum (UltraField K 𝒰)) ∈ U' := by
    have h1 : (incl ≫ l).base (⊥ : PrimeSpectrum (UltraField K 𝒰)) ∈ U' :=
      hl_range (Set.mem_range_self _)
    rwa [hlξ] at h1
  have hξU : ξ.base (⊥ : PrimeSpectrum (UltraField K 𝒰)) ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact Set.mem_range_self _
  rcases hU.exists_basicOpen_le ⟨ξ.base (⊥ : PrimeSpectrum (UltraField K 𝒰)), hξU'⟩ hξU with
    ⟨g, hgU', hgξ⟩
  have hφg : φ g ≠ 0 := by
    have hm : (Spec.map (CommRingCat.ofHom φ)).base (⊥ : PrimeSpectrum (UltraField K 𝒰)) ∈
        hU.fromSpec ⁻¹ᵁ X.basicOpen g := hgξ
    rw [hU.fromSpec_preimage_basicOpen] at hm
    exact hm
  have hnz_g : {i : I | evalFieldSection K (xpt i).1.1 U (xpt i).2 g ≠ 0} ∈ (𝒰 : Filter I) :=
    (Ultrafilter.mem_or_compl_mem 𝒰
      {i : I | evalFieldSection K (xpt i).1.1 U (xpt i).2 g = 0}).resolve_left
      (fun hz ↦ hφg (Ideal.Quotient.eq_zero_iff_mem.mpr hz))
  have hmem_basic : ∀ i, evalFieldSection K (xpt i).1.1 U (xpt i).2 g ≠ 0 →
      (⊤ : (Spec (.of K)).Opens) ≤ (xpt i).1.1 ⁻¹ᵁ X.basicOpen g := by
    intro i hig
    rw [top_le_preimage_iff]
    have hpt : (xpt i).1.1 =
        Spec.map (CommRingCat.ofHom (evalFieldRingHom K (xpt i).1.1 U (xpt i).2)) ≫
          hU.fromSpec := factor_through_affineOpen hU (xpt i).1.1 (xpt i).2
    have hm : (Spec.map (CommRingCat.ofHom (evalFieldRingHom K (xpt i).1.1 U (xpt i).2))).base
        (⊥ : PrimeSpectrum K) ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g := by
      rw [hU.fromSpec_preimage_basicOpen]
      exact hig
    have hm2 : (Spec.map (CommRingCat.ofHom (evalFieldRingHom K (xpt i).1.1 U (xpt i).2)) ≫
        hU.fromSpec).base (⊥ : PrimeSpectrum K) ∈ X.basicOpen g := hm
    exact hpt.symm ▸ hm2
  have hmemU' : ∀ i, evalFieldSection K (xpt i).1.1 U (xpt i).2 g ≠ 0 →
      (⊤ : (Spec (.of K)).Opens) ≤ (xpt i).1.1 ⁻¹ᵁ U' :=
    fun i hig ↦ (hmem_basic i hig).trans ((xpt i).1.1.preimage_mono hgU')
  have hUg : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have _ : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
  let _ : Algebra Γ(X, U) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  let φ' : Γ(X, X.basicOpen g) →+* UltraField K 𝒰 :=
    IsLocalization.Away.lift (S := Γ(X, X.basicOpen g)) (g := φ) g (isUnit_iff_ne_zero.mpr hφg)
  have hlift_g : ∀ c : Γ(X, U),
      φ' ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom c) = φ c := fun c ↦
    IsLocalization.Away.lift_eq (S := Γ(X, X.basicOpen g)) (g := φ) g
      (isUnit_iff_ne_zero.mpr hφg) c
  have hξ' : ξ = Spec.map (CommRingCat.ofHom φ') ≫ hUg.fromSpec := by
    have hres : hUg.fromSpec =
        Spec.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op) ≫ hU.fromSpec :=
      (hU.map_fromSpec hUg (homOfLE (X.basicOpen_le g)).op).symm
    change Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = _
    rw [hres, ← Category.assoc, ← Spec.map_comp]
    exact congrArg (· ≫ hU.fromSpec) (congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext fun c ↦ (hlift_g c).symm)))
  have hcancel : CommRingCat.ofHom ψ ≫
      CommRingCat.ofHom (algebraMap (BoundedUltraRing K 𝒰) (UltraField K 𝒰)) =
      X.presheaf.map (homOfLE hgU').op ≫ CommRingCat.ofHom φ' := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    have h2 : (incl ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ hU'.fromSpec =
        (Spec.map (CommRingCat.ofHom φ') ≫
          Spec.map (X.presheaf.map (homOfLE hgU').op)) ≫ hU'.fromSpec := by
      have h3 : incl ≫ Spec.map (CommRingCat.ofHom ψ) ≫ hU'.fromSpec =
          Spec.map (CommRingCat.ofHom φ') ≫ hUg.fromSpec :=
        (congrArg (incl ≫ ·) hl_eq.symm).trans (hlξ.trans hξ')
      have h4 : hUg.fromSpec =
          Spec.map (X.presheaf.map (homOfLE hgU').op) ≫ hU'.fromSpec :=
        (hU'.map_fromSpec hUg (homOfLE hgU').op).symm
      rw [h4] at h3
      simpa only [Category.assoc] using h3
    have hU'aff : IsAffineOpen U' := hU'
    exact (cancel_mono hU'aff.fromSpec).mp h2
  let zcoord : Γ(X, U') → I → K := fun a j ↦
    @dite K ((⊤ : (Spec (.of K)).Opens) ≤ (xpt j).1.1 ⁻¹ᵁ U')
      (Classical.propDecidable _)
      (fun hj ↦ evalFieldSection K (xpt j).1.1 U' hj a) (fun _ ↦ 0)
  have hcoord_eq : ∀ a : Γ(X, U'),
      Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) (zcoord a) = (ψ a).1 := by
    intro a
    rcases IsLocalization.Away.surj (S := Γ(X, X.basicOpen g)) g
      ((X.presheaf.map (homOfLE hgU').op).hom a) with ⟨n, c, hcn⟩
    apply mul_right_cancel₀ (pow_ne_zero n hφg)
    have hψa : (ψ a).1 = φ' ((X.presheaf.map (homOfLE hgU').op).hom a) :=
      ConcreteCategory.congr_hom hcancel a
    have hmul : φ' ((X.presheaf.map (homOfLE hgU').op).hom a) * φ g ^ n = φ c := by
      have hm := congrArg φ' hcn
      rw [map_mul, map_pow,
        show algebraMap Γ(X, U) Γ(X, X.basicOpen g) =
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom from rfl,
        hlift_g g, hlift_g c] at hm
      exact hm
    rw [hψa, hmul]
    change Ideal.Quotient.mk _ (zcoord a) *
      Ideal.Quotient.mk _ (fun j ↦ evalFieldSection K (xpt j).1.1 U (xpt j).2 g) ^ n =
      Ideal.Quotient.mk _ (fun j ↦ evalFieldSection K (xpt j).1.1 U (xpt j).2 c)
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq]
    refine Filter.mem_of_superset hnz_g fun j (hjg : evalFieldSection K _ U _ g ≠ 0) ↦ ?_
    have hjU' := hmemU' j hjg
    have hjg_mem := hmem_basic j hjg
    have hev := congrArg (evalFieldRingHom K (xpt j).1.1 (X.basicOpen g) hjg_mem) hcn
    rw [map_mul, map_pow, evalFieldRingHom_apply, evalFieldRingHom_apply, evalFieldRingHom_apply,
      show algebraMap Γ(X, U) Γ(X, X.basicOpen g) =
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom from rfl,
      evalFieldSection_res, evalFieldSection_res, evalFieldSection_res] at hev
    change zcoord a j * evalFieldSection K (xpt j).1.1 U (xpt j).2 g ^ n -
      evalFieldSection K (xpt j).1.1 U (xpt j).2 c = 0
    have hzj : zcoord a j = evalFieldSection K (xpt j).1.1 U' hjU' a := dif_pos hjU'
    rw [hzj]
    exact sub_eq_zero.mpr hev
  have hEmbU' := affineChart_isOpenEmbedding K pX hU'
  let u₀ : {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U'} :=
    ⟨x, hxU'_le⟩
  rw [tendsto_def]
  intro O hO
  have hOpre : Subtype.val ⁻¹' O ∈ @nhds _ (fieldChartTopology K pX U') u₀ := by
    have hc := openEmb_continuous (fieldChartTopology K pX U')
      (instTopologicalSpaceFieldAnalytification K pX) hEmbU'
    let _ := fieldChartTopology K pX U'
    exact hc.tendsto u₀ hO
  rw [@nhds_induced _ _ Pi.topologicalSpace _ u₀, mem_comap] at hOpre
  rcases hOpre with ⟨P, hP, hPO⟩
  rw [nhds_pi, Filter.mem_pi'] at hP
  rcases hP with ⟨F, t, ht, hFt⟩
  have hFin : (⋂ a ∈ F, {i : I | zcoord a i ∈ t a}) ∈ (𝒰 : Filter I) :=
    (Filter.biInter_finset_mem F).mpr fun a _ ↦ by
      have hta : Tendsto (zcoord a) (𝒰 : Filter I) (𝓝 (evalFieldSection K x.1 U' hxU'_le a)) := by
        rw [hx_eval a]
        exact standardPart_tendsto K 𝒰 (ψ a) (zcoord a) (hcoord_eq a)
      exact tendsto_def.mp hta _ (ht a)
  refine Filter.mem_of_superset (Filter.inter_mem hnz_g hFin) fun i ⟨hig, hiF⟩ ↦ ?_
  have hiU' := hmemU' i hig
  have hmemP : (fun a : Γ(X, U') ↦ evalFieldSection K (xpt i).1.1 U' hiU' a) ∈ P := by
    apply hFt
    intro a ha
    have hia : zcoord a i ∈ t a := Set.mem_iInter₂.mp hiF a ha
    have hzi : zcoord a i = evalFieldSection K (xpt i).1.1 U' hiU' a := dif_pos hiU'
    rwa [hzi] at hia
  exact @hPO ⟨(xpt i).1, hiU'⟩ hmemP

private lemma lift_of_ultra_square (K : Type) [NormedField K] [ProperSpace K]
    {I : Type} (𝒰 : Ultrafilter I) {X Y : Scheme.{0}}
    {pX : X ⟶ Spec (.of K)} {pY : Y ⟶ Spec (.of K)}
    (f : X ⟶ Y) (hf : f ≫ pY = pX)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V)
    (xpt : I → {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U})
    (y : FieldAnalytification K pY) (hyV : (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ V)
    (htend : Tendsto (fun i ↦ fieldAnalytificationMap K f hf (xpt i).1) (𝒰 : Filter I) (𝓝 y))
    (hlift_ex : ∀ (ξ : Spec (.of (UltraField K 𝒰)) ⟶ X)
        (η : Spec (.of (BoundedUltraRing K 𝒰)) ⟶ Y),
        Spec.map (CommRingCat.ofHom
          (algebraMap (BoundedUltraRing K 𝒰) (UltraField K 𝒰))) ≫ η = ξ ≫ f →
        ∃ l : Spec (.of (BoundedUltraRing K 𝒰)) ⟶ X,
          Spec.map (CommRingCat.ofHom
            (algebraMap (BoundedUltraRing K 𝒰) (UltraField K 𝒰))) ≫ l = ξ ∧
          l ≫ f = η) :
    ∃ x : FieldAnalytification K pX,
      fieldAnalytificationMap K f hf x = y ∧
      Tendsto (fun i ↦ (xpt i).1) (𝒰 : Filter I) (𝓝 x) := by
  let φ : Γ(X, U) →+* UltraField K 𝒰 :=
    (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)).comp
      (RingHom.pi fun i ↦ evalFieldRingHom K (xpt i).1.1 U (xpt i).2)
  let ξ : Spec (.of (UltraField K 𝒰)) ⟶ X := Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  have hEmbV := affineChart_isOpenEmbedding K pY hV
  let zb : Γ(Y, V) → I → K := fun b i ↦
    evalFieldSection K (xpt i).1.1 U (xpt i).2 ((f.appLE V U hUV).hom b)
  have hb_tend : ∀ b : Γ(Y, V),
      Tendsto (zb b) (𝒰 : Filter I) (𝓝 (evalFieldSection K y.1 V hyV b)) := by
    intro b
    rw [tendsto_def]
    intro O hO
    rcases mem_nhds_iff.mp hO with ⟨O₀, hO₀O, hO₀open, hyO₀⟩
    have hcO₀ : @IsOpen _ (fieldChartTopology K pY V)
        {w | evalFieldSection K w.1.1 V w.2 b ∈ O₀} :=
      @IsOpen.preimage _ _ (fieldChartTopology K pY V) _
        (fun w ↦ evalFieldSection K w.1.1 V w.2 b)
        (@Continuous.comp _ _ _ (fieldChartTopology K pY V) Pi.topologicalSpace _ _ _
          (continuous_apply b) continuous_induced_dom) O₀ hO₀open
    have hglob : IsOpen (Subtype.val ''
        {w : {w : FieldAnalytification K pY // (⊤ : (Spec (.of K)).Opens) ≤ w.1 ⁻¹ᵁ V} |
          evalFieldSection K w.1.1 V w.2 b ∈ O₀}) :=
      openEmb_isOpenMap (fieldChartTopology K pY V) _ hEmbV _ hcO₀
    have hpre := tendsto_def.mp htend _ (hglob.mem_nhds ⟨⟨y, hyV⟩, hyO₀, rfl⟩)
    refine Filter.mem_of_superset hpre fun i ⟨w, hwO₀, hwi⟩ ↦ ?_
    change evalFieldSection K (xpt i).1.1 U (xpt i).2 ((f.appLE V U hUV).hom b) ∈ O
    rw [evalFieldSection_comp K (xpt i).1.1 f V U hUV (xpt i).2 b]
    have hrec : ∀ (z₁ z₂ : Spec (.of K) ⟶ Y) (h : z₁ = z₂)
        (h₁ : (⊤ : (Spec (.of K)).Opens) ≤ z₁ ⁻¹ᵁ V)
        (h₂ : (⊤ : (Spec (.of K)).Opens) ≤ z₂ ⁻¹ᵁ V),
        evalFieldSection K z₁ V h₁ b = evalFieldSection K z₂ V h₂ b := by
      intro z₁ _ h _ _; subst h; rfl
    have hw_ev := hrec w.1.1 ((xpt i).1.1 ≫ f) (congrArg Subtype.val hwi) w.2
      ((xpt i).2.trans ((xpt i).1.1.preimage_mono hUV))
    exact hO₀O (hw_ev ▸ hwO₀)
  have hb_mem : ∀ b : Γ(Y, V),
      Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) (zb b) ∈ boundedUltraSubalgebra K 𝒰 := by
    intro b
    have hbd' : {i : I | ‖zb b i‖ < ‖evalFieldSection K y.1 V hyV b‖ + 1} ∈ (𝒰 : Filter I) :=
      tendsto_def.mp (hb_tend b).norm _ (Iio_mem_nhds (lt_add_one _))
    exact ⟨zb b, ‖evalFieldSection K y.1 V hyV b‖ + 1, rfl,
      Filter.mem_of_superset hbd' fun _ (hi : ‖zb b _‖ < _) ↦ le_of_lt hi⟩
  let θ : Γ(Y, V) →+* BoundedUltraRing K 𝒰 :=
    { toFun := fun b ↦ ⟨Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) (zb b), hb_mem b⟩
      map_one' := Subtype.ext (congrArg (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰))
        (funext fun i ↦ (congrArg (evalFieldRingHom K (xpt i).1.1 U (xpt i).2)
          (map_one (f.appLE V U hUV).hom)).trans (map_one _)))
      map_mul' := fun b₁ b₂ ↦ Subtype.ext
        ((congrArg (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰))
          (funext fun i ↦ (congrArg (evalFieldRingHom K (xpt i).1.1 U (xpt i).2)
            (map_mul (f.appLE V U hUV).hom b₁ b₂)).trans (map_mul _ _ _))).trans
          (map_mul (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)) (zb b₁) (zb b₂)))
      map_zero' := Subtype.ext (congrArg (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰))
        (funext fun i ↦ (congrArg (evalFieldRingHom K (xpt i).1.1 U (xpt i).2)
          (map_zero (f.appLE V U hUV).hom)).trans (map_zero _)))
      map_add' := fun b₁ b₂ ↦ Subtype.ext
        ((congrArg (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰))
          (funext fun i ↦ (congrArg (evalFieldRingHom K (xpt i).1.1 U (xpt i).2)
            (map_add (f.appLE V U hUV).hom b₁ b₂)).trans (map_add _ _ _))).trans
          (map_add (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)) (zb b₁) (zb b₂))) }
  have hst_θ : (standardPart K 𝒰).toRingHom.comp θ = evalFieldRingHom K y.1 V hyV :=
    RingHom.ext fun b ↦ tendsto_nhds_unique (standardPart_tendsto K 𝒰 (θ b) (zb b) rfl) (hb_tend b)
  let η : Spec (.of (BoundedUltraRing K 𝒰)) ⟶ Y := Spec.map (CommRingCat.ofHom θ) ≫ hV.fromSpec
  let incl : Spec (.of (UltraField K 𝒰)) ⟶ Spec (.of (BoundedUltraRing K 𝒰)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (BoundedUltraRing K 𝒰) (UltraField K 𝒰)))
  have hcomm : incl ≫ η = ξ ≫ f := by
    dsimp only [incl, η, ξ]
    rw [Category.assoc (Spec.map (CommRingCat.ofHom φ)),
      ← IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV,
      ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  rcases hlift_ex ξ η hcomm with ⟨l, hlξ, hlf⟩
  let stMap : Spec (.of K) ⟶ Spec (.of (BoundedUltraRing K 𝒰)) :=
    Spec.map (CommRingCat.ofHom (standardPart K 𝒰).toRingHom)
  have hst_η : stMap ≫ η = y.1 := by
    dsimp only [stMap, η]
    rw [← Category.assoc, ← Spec.map_comp]
    have hcomp_eq : CommRingCat.ofHom θ ≫ CommRingCat.ofHom (standardPart K 𝒰).toRingHom =
        CommRingCat.ofHom (evalFieldRingHom K y.1 V hyV) :=
      CommRingCat.hom_ext hst_θ
    rw [hcomp_eq]
    have hfac := chartPoint_eq_of_eval_eq K hV
      (u := affineChartPointOfRingHom K pY hV (evalFieldRingHom K y.1 V hyV)
        (fun c ↦ evalFieldSection_base K y V hyV c))
      (v := ⟨y, hyV⟩)
      (fun b ↦ evalFieldSection_fromSpec K hV _ _ b)
    exact congrArg (fun z ↦ z.1.1) hfac
  let x : FieldAnalytification K pX :=
    ⟨stMap ≫ l, by
      rw [← hf, ← Category.assoc, Category.assoc stMap l f, hlf, hst_η, y.2]⟩
  have hfx : fieldAnalytificationMap K f hf x = y :=
    Subtype.ext (by
      change (stMap ≫ l) ≫ f = y.1
      rw [Category.assoc, hlf, hst_η])
  exact ⟨x, hfx, specialize_ultra_lift K 𝒰 hU xpt l hlξ x rfl⟩

private lemma ultra_lift_of_universallyClosed (K : Type) [NormedField K]
    {I : Type} (𝒰 : Ultrafilter I) {X Y : Scheme.{0}} (f : X ⟶ Y) [UniversallyClosed f]
    (ξ : Spec (.of (UltraField K 𝒰)) ⟶ X) (η : Spec (.of (BoundedUltraRing K 𝒰)) ⟶ Y)
    (hcomm : Spec.map (CommRingCat.ofHom
      (algebraMap (BoundedUltraRing K 𝒰) (UltraField K 𝒰))) ≫ η = ξ ≫ f) :
    ∃ l : Spec (.of (BoundedUltraRing K 𝒰)) ⟶ X,
      Spec.map (CommRingCat.ofHom
        (algebraMap (BoundedUltraRing K 𝒰) (UltraField K 𝒰))) ≫ l = ξ ∧
      l ≫ f = η := by
  have hex : ValuativeCriterion.Existence f := by
    have heq := congrFun (congrFun (congrFun UniversallyClosed.eq_valuativeCriterion X) Y) f
    exact (Eq.mp heq (inferInstance : UniversallyClosed f)).1
  let _ : ValuationRing (BoundedUltraRing K 𝒰) := boundedUltra_valuationRing K 𝒰
  let _ : IsFractionRing (BoundedUltraRing K 𝒰) (UltraField K 𝒰) :=
    boundedUltra_isFractionRing K 𝒰
  let sq : ValuativeCommSq f :=
    { R := BoundedUltraRing K 𝒰
      K := UltraField K 𝒰
      i₁ := ξ
      i₂ := η
      commSq := ⟨hcomm.symm⟩ }
  rcases (hex sq).exists_lift with ⟨l, hl₁, hl₂⟩
  exact ⟨l, hl₁, hl₂⟩

/-- Unconditional Chow-free preservation of universal closedness over any locally compact normed
field `K`: for arbitrary `K`-schemes `X` and `Y` (with no finite-type, separatedness,
quasi-separatedness, or Noetherian assumptions) and any universally closed `K`-morphism
`f : X -> Y`, the induced map `fieldAnalytificationMap K f hf : X(K) -> Y(K)` is topologically
universally closed (Stacks Project Tag 005O). -/
theorem universallyClosed_preserved_of_properSpace (K : Type) [NormedField K] [ProperSpace K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [UniversallyClosed f] :
    IsTopUniversallyClosed (fieldAnalytificationMap K f hf) := by
  rw [isTopUniversallyClosed_iff_isProperMap, isProperMap_iff_ultrafilter]
  refine ⟨fieldAnalytificationMap_continuous K f hf, fun {ℱ} {y} hℱ ↦ ?_⟩
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show y.1.base (⊥ : PrimeSpectrum K) ∈ (⊤ : Y.Opens) from trivial) with ⟨V, hV, hyV, _⟩
  have hyV_le : (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ V := (top_le_preimage_iff K y.1 V).mpr hyV
  have hqc : IsCompact ((f ⁻¹ᵁ V : X.Opens) : Set X) :=
    QuasiCompact.isCompact_preimage (f := f) _ V.2 hV.isCompact
  have hbasis_cov : ∀ z ∈ ((f ⁻¹ᵁ V : X.Opens) : Set X),
      ∃ U : {W : X.Opens // IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ V}, z ∈ (U.1 : Set X) := by
    intro z hz
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show z ∈ f ⁻¹ᵁ V from hz) with
      ⟨U, hU, hzU, hUV⟩
    exact ⟨⟨U, hU, hUV⟩, hzU⟩
  rcases hqc.elim_finite_subcover
    (fun U : {W : X.Opens // IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ V} ↦ (U.1 : Set X))
    (fun U ↦ U.1.2) (fun z hz ↦ Set.mem_iUnion.mpr (hbasis_cov z hz)) with ⟨S, hScov⟩
  have hEmbV := affineChart_isOpenEmbedding K pY hV
  have hfV_mem : {x : FieldAnalytification K pX |
      (⊤ : (Spec (.of K)).Opens) ≤ (fieldAnalytificationMap K f hf x).1 ⁻¹ᵁ V} ∈
      (ℱ : Filter (FieldAnalytification K pX)) :=
    Filter.mem_of_superset (tendsto_def.mp hℱ _
      ((@Topology.IsOpenEmbedding.isOpen_range _ _ (fieldChartTopology K pY V) _ _ hEmbV).mem_nhds
        ⟨⟨y, hyV_le⟩, rfl⟩))
      (fun x ⟨w, hw⟩ ↦ by
        change (⊤ : (Spec (.of K)).Opens) ≤ (fieldAnalytificationMap K f hf x).1 ⁻¹ᵁ V
        rw [← hw]
        exact w.2)
  have hunion_mem : (⋃ U ∈ S, {x : FieldAnalytification K pX |
      (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U.1}) ∈
      (ℱ : Filter (FieldAnalytification K pX)) := by
    refine Filter.mem_of_superset hfV_mem fun x hx ↦ ?_
    have hpt : x.1.base (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ V := (top_le_preimage_iff K _ V).mp hx
    rcases Set.mem_iUnion₂.mp (hScov hpt) with ⟨U, hUS, hxU⟩
    exact Set.mem_biUnion hUS ((top_le_preimage_iff K x.1 U.1).mpr hxU)
  rcases (Ultrafilter.finite_biUnion_mem_iff S.finite_toSet).mp hunion_mem with ⟨U₀, _, hU₀mem⟩
  let ChartU₀ := {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U₀.1}
  have hrange_mem : Set.range (Subtype.val : ChartU₀ → FieldAnalytification K pX) ∈
      (ℱ : Filter (FieldAnalytification K pX)) := by
    refine Filter.mem_of_superset hU₀mem fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
  let 𝒰 : Ultrafilter ChartU₀ := ℱ.comap Subtype.val_injective hrange_mem
  have hmap_𝒰 : map (Subtype.val : ChartU₀ → FieldAnalytification K pX)
      (𝒰 : Filter ChartU₀) = (ℱ : Filter (FieldAnalytification K pX)) := by
    rw [Ultrafilter.coe_comap, map_comap_of_mem hrange_mem]
  have htend_𝒰 : Tendsto (fun u : ChartU₀ ↦ fieldAnalytificationMap K f hf u.1)
      (𝒰 : Filter ChartU₀) (𝓝 y) := by
    have h1 : Tendsto (fieldAnalytificationMap K f hf)
        (map (Subtype.val : ChartU₀ → FieldAnalytification K pX) (𝒰 : Filter ChartU₀)) (𝓝 y) :=
      hmap_𝒰.symm ▸ hℱ
    exact tendsto_map'_iff.mp h1
  rcases lift_of_ultra_square K 𝒰 f hf U₀.2.1 hV U₀.2.2 id y hyV_le htend_𝒰
      (ultra_lift_of_universallyClosed K 𝒰 f) with ⟨x, hfx, hxtend⟩
  refine ⟨x, hfx, ?_⟩
  change Tendsto id (ℱ : Filter (FieldAnalytification K pX)) (𝓝 x)
  rw [← hmap_𝒰, tendsto_map'_iff]
  exact hxtend

/-- Unconditional complex preservation: for arbitrary `C`-schemes `X` and `Y` and any universally
closed `C`-morphism `f : X -> Y`, the complex analytification `f^an : X^an -> Y^an` is topologically
universally closed (with no finite-type or separatedness hypotheses). -/
theorem universallyClosed_implies_analytification_universallyClosed
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [UniversallyClosed f] :
    IsTopUniversallyClosed (complexAnalytificationMap f hf) :=
  universallyClosed_preserved_of_properSpace ℂ pX pY f hf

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
        ∀ r : CountableUltraRing K, IsUnit r ↔ st r ≠ 0 :=
  ⟨boundedUltra_valuationRing K natNonprincipalUltrafilter,
    boundedUltra_isFractionRing K natNonprincipalUltrafilter,
    standardPart K natNonprincipalUltrafilter,
    fun c ↦ ⟨algebraMap K _ c, (standardPart K natNonprincipalUltrafilter).commutes c⟩,
    standardPart_isUnit_iff K natNonprincipalUltrafilter⟩

private lemma secondCountable_preimage_affineOpen (K : Type) [NormedField K] [ProperSpace K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f]
    {V : Y.Opens} (hV : IsAffineOpen V) :
    SecondCountableTopology
      (fieldAnalytificationMap K f hf ⁻¹'
        Set.range (Subtype.val :
          {y : FieldAnalytification K pY // (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ V} →
          FieldAnalytification K pY)) := by
  let E := (fieldAnalytificationMap K f hf ⁻¹'
    Set.range (Subtype.val :
      {y : FieldAnalytification K pY // (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ V} →
      FieldAnalytification K pY))
  have hqc : IsCompact ((f ⁻¹ᵁ V : X.Opens) : Set X) :=
    QuasiCompact.isCompact_preimage (f := f) _ V.2 hV.isCompact
  have hcov : ∀ z ∈ ((f ⁻¹ᵁ V : X.Opens) : Set X),
      ∃ U : {W : X.Opens // IsAffineOpen W}, z ∈ (U.1 : Set X) := by
    intro z _
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show z ∈ (⊤ : X.Opens) from trivial) with ⟨U, hU, hzU, _⟩
    exact ⟨⟨U, hU⟩, hzU⟩
  rcases hqc.elim_finite_subcover
    (fun U : {W : X.Opens // IsAffineOpen W} ↦ (U.1 : Set X))
    (fun U ↦ U.1.2) (fun z hz ↦ Set.mem_iUnion.mpr (hcov z hz)) with ⟨S, hScov⟩
  let Wset : S → Set (FieldAnalytification K pX) := fun U ↦
    Set.range (Subtype.val :
      {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U.1.1} →
      FieldAnalytification K pX)
  let WE : S → Set E := fun U ↦ (Subtype.val : E → FieldAnalytification K pX) ⁻¹' Wset U
  have hWEopen : ∀ U : S, IsOpen (WE U) := fun U ↦
    (@Topology.IsOpenEmbedding.isOpen_range _ _ (fieldChartTopology K pX U.1.1) _ _
      (affineChart_isOpenEmbedding K pX U.1.2)).preimage continuous_subtype_val
  have hWEsc : ∀ U : S, SecondCountableTopology (WE U) := fun U ↦ by
    have _ : SecondCountableTopology (Wset U) := by
      let _ := fieldChartTopology K pX U.1.1
      have _ : SecondCountableTopology
          {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U.1.1} :=
        (chart_t2_firstCountable_secondCountable K pX U.1.2).2.2
      exact (@Topology.IsEmbedding.toHomeomorph _ _ (fieldChartTopology K pX U.1.1) _ _
      (affineChart_isOpenEmbedding K pX U.1.2).isEmbedding).symm.isInducing.secondCountableTopology
    let toW : WE U → Wset U := fun u ↦ ⟨u.1.1, u.2⟩
    have hind : Topology.IsInducing toW := by
      refine ⟨?_⟩
      rw [Topology.IsInducing.subtypeVal.eq_induced, Topology.IsInducing.subtypeVal.eq_induced,
        Topology.IsInducing.subtypeVal.eq_induced, induced_compose, induced_compose]
      rfl
    exact hind.secondCountableTopology
  let B : ∀ U : S, Set (Set (WE U)) := fun U ↦
    @TopologicalSpace.countableBasis (WE U) _ (hWEsc U)
  let Bglob : Set (Set E) :=
    ⋃ U : S, (fun b : Set (WE U) ↦ (Subtype.val : WE U → E) '' b) '' B U
  have hCount : Bglob.Countable := Set.countable_iUnion fun U ↦
    (@TopologicalSpace.countable_countableBasis (WE U) _ (hWEsc U)).image _
  have hBasis : TopologicalSpace.IsTopologicalBasis Bglob := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_, ⟨U, rfl⟩, b, hb, rfl⟩
      exact (hWEopen U).isOpenEmbedding_subtypeVal.isOpenMap b
        ((@TopologicalSpace.isBasis_countableBasis (WE U) _ (hWEsc U)).isOpen hb)
    · intro u O huO hOopen
      rcases u.2 with ⟨w, hw⟩
      have hpt : u.1.1.base (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ V := by
        change (fieldAnalytificationMap K f hf u.1).1.base (⊥ : PrimeSpectrum K) ∈ V
        rw [← hw]
        exact (top_le_preimage_iff K w.1.1 V).mp w.2
      rcases Set.mem_iUnion₂.mp (hScov hpt) with ⟨U, hUS, huU⟩
      have huWE : u ∈ WE ⟨U, hUS⟩ := ⟨⟨u.1, (top_le_preimage_iff K u.1.1 U.1).mpr huU⟩, rfl⟩
      rcases (@TopologicalSpace.isBasis_countableBasis (WE ⟨U, hUS⟩) _
        (hWEsc ⟨U, hUS⟩)).exists_subset_of_mem_open (a := ⟨u, huWE⟩) huO
          (hOopen.preimage continuous_subtype_val) with ⟨b, hbB, hub, hbO⟩
      refine ⟨Subtype.val '' b, Set.mem_iUnion.mpr ⟨⟨U, hUS⟩, b, hbB, rfl⟩,
        ⟨⟨u, huWE⟩, hub, rfl⟩, ?_⟩
      rintro _ ⟨v, hvb, rfl⟩
      exact hbO hvb
  exact ⟨⟨Bglob, hCount, hBasis.eq_generateFrom⟩⟩

private lemma isTopUniversallyClosed_of_countableUltraExistence (K : Type)
    [NormedField K] [ProperSpace K] {X Y : Scheme.{0}}
    (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f]
    (hex : HasCountableUltraExistence K f) :
    IsTopUniversallyClosed (fieldAnalytificationMap K f hf) := by
  let g := fieldAnalytificationMap K f hf
  have hg_cont : Continuous g := fieldAnalytificationMap_continuous K f hf
  rw [isTopUniversallyClosed_iff_isProperMap]
  let idx := {V : Y.Opens // IsAffineOpen V}
  let Vset : idx → Set (FieldAnalytification K pY) := fun V ↦
    Set.range (Subtype.val :
      {y : FieldAnalytification K pY // (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ V.1} →
      FieldAnalytification K pY)
  have hVopen : ∀ V : idx, IsOpen (Vset V) :=
    fun V ↦ @Topology.IsOpenEmbedding.isOpen_range _ _ (fieldChartTopology K pY V.1) _ _
      (affineChart_isOpenEmbedding K pY V.2)
  have hVcov : ∀ y : FieldAnalytification K pY, ∃ V : idx, y ∈ Vset V := by
    intro y
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y.1.base (⊥ : PrimeSpectrum K) ∈ (⊤ : Y.Opens) from trivial) with ⟨V, hV, hyV, _⟩
    exact ⟨⟨V, hV⟩, ⟨y, (top_le_preimage_iff K y.1 V).mpr hyV⟩, rfl⟩
  refine isProperMap_of_openCover hg_cont hVopen hVcov fun V ↦ ?_
  have hseq : ∀ (xseq : ℕ → g ⁻¹' Vset V) (y₀ : Vset V),
      Tendsto (fun n ↦ (Vset V).restrictPreimage g (xseq n)) atTop (𝓝 y₀) →
      ∃ x₀ : g ⁻¹' Vset V, (Vset V).restrictPreimage g x₀ = y₀ ∧
        MapClusterPt x₀ atTop xseq := by
    intro xseq y₀ hy₀
    have hy₀_le : (⊤ : (Spec (.of K)).Opens) ≤ y₀.1.1 ⁻¹ᵁ V.1 := by
      rcases y₀.2 with ⟨w, hw⟩
      rw [← hw]
      exact w.2
    have hqc : IsCompact ((f ⁻¹ᵁ V.1 : X.Opens) : Set X) :=
      QuasiCompact.isCompact_preimage (f := f) _ V.1.2 V.2.isCompact
    have hcovX : ∀ z ∈ ((f ⁻¹ᵁ V.1 : X.Opens) : Set X),
        ∃ U : {W : X.Opens // IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ V.1}, z ∈ (U.1 : Set X) := by
      intro z hz
      rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show z ∈ f ⁻¹ᵁ V.1 from hz) with
        ⟨U, hU, hzU, hUV⟩
      exact ⟨⟨U, hU, hUV⟩, hzU⟩
    rcases hqc.elim_finite_subcover
      (fun U : {W : X.Opens // IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ V.1} ↦ (U.1 : Set X))
      (fun U ↦ U.1.2) (fun z hz ↦ Set.mem_iUnion.mpr (hcovX z hz)) with ⟨S, hScov⟩
    let 𝒰 := natNonprincipalUltrafilter
    have h𝒰le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    have hunion : (⋃ U ∈ S, {n : ℕ | (⊤ : (Spec (.of K)).Opens) ≤ (xseq n).1.1 ⁻¹ᵁ U.1}) =
        Set.univ := by
      ext n
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases (xseq n).2 with ⟨w, hw⟩
      have hpt : (xseq n).1.1.base (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ V.1 := by
        change (g (xseq n).1).1.base (⊥ : PrimeSpectrum K) ∈ V.1
        rw [← hw]
        exact (top_le_preimage_iff K w.1.1 V.1).mp w.2
      rcases Set.mem_iUnion₂.mp (hScov hpt) with ⟨U, hUS, hnU⟩
      exact ⟨U, hUS, (top_le_preimage_iff K _ U.1).mpr hnU⟩
    have hunion_mem : (⋃ U ∈ S, {n : ℕ | (⊤ : (Spec (.of K)).Opens) ≤ (xseq n).1.1 ⁻¹ᵁ U.1}) ∈
        (𝒰 : Filter ℕ) := by
      rw [hunion]
      exact Filter.univ_mem
    rcases (Ultrafilter.finite_biUnion_mem_iff S.finite_toSet).mp hunion_mem with ⟨U₀, _, hU₀mem⟩
    rcases Filter.nonempty_of_mem hU₀mem with ⟨n₀, hn₀⟩
    let defPt : {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U₀.1} :=
      ⟨(xseq n₀).1, hn₀⟩
    let xpt : ℕ → {x : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U₀.1} :=
      fun n ↦ @dite _ ((⊤ : (Spec (.of K)).Opens) ≤ (xseq n).1.1 ⁻¹ᵁ U₀.1)
        (Classical.propDecidable _) (fun hn ↦ ⟨(xseq n).1, hn⟩) (fun _ ↦ defPt)
    have hgy_tend : Tendsto (fun n ↦ g (xpt n).1) (𝒰 : Filter ℕ) (𝓝 y₀.1) := by
      have h1 : Tendsto (fun n ↦ g (xseq n).1) (𝒰 : Filter ℕ) (𝓝 y₀.1) :=
        ((continuous_subtype_val.tendsto y₀).comp hy₀).mono_left h𝒰le
      refine h1.congr' ?_
      refine Filter.mem_of_superset hU₀mem fun n (hn : ⊤ ≤ (xseq n).1.1 ⁻¹ᵁ U₀.1) ↦ ?_
      have hxpt : xpt n = ⟨(xseq n).1, hn⟩ := dif_pos hn
      exact congrArg (fun u ↦ g u.1) hxpt.symm
    rcases lift_of_ultra_square K 𝒰 f hf U₀.2.1 V.2 U₀.2.2 xpt y₀.1 hy₀_le hgy_tend hex with
      ⟨x, hfx, hxtend⟩
    have hxV : x ∈ g ⁻¹' Vset V := by
      change fieldAnalytificationMap K f hf x ∈ Vset V
      rw [hfx]
      exact y₀.2
    have hsub_tend : Tendsto xseq (𝒰 : Filter ℕ) (𝓝 ⟨x, hxV⟩) := by
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      refine hxtend.congr' ?_
      refine Filter.mem_of_superset hU₀mem fun n (hn : ⊤ ≤ (xseq n).1.1 ⁻¹ᵁ U₀.1) ↦ ?_
      have hxpt : xpt n = ⟨(xseq n).1, hn⟩ := dif_pos hn
      exact congrArg Subtype.val hxpt
    have hcl : MapClusterPt (⟨x, hxV⟩ : g ⁻¹' Vset V) atTop xseq := by
      rw [MapClusterPt, ClusterPt]
      have hle : (map xseq (𝒰 : Filter ℕ)) ≤ 𝓝 ⟨x, hxV⟩ ⊓ map xseq atTop :=
        le_inf hsub_tend (map_mono h𝒰le)
      exact NeBot.mono (Ultrafilter.map xseq 𝒰).neBot hle
    exact ⟨⟨x, hxV⟩, Subtype.ext hfx, hcl⟩
  have hVfc : FirstCountableTopology (Vset V) := by
    let _ := fieldChartTopology K pY V.1
    have _ : FirstCountableTopology
        {y : FieldAnalytification K pY // (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ V.1} :=
      (chart_t2_firstCountable_secondCountable K pY V.2).2.1
    exact (@Topology.IsEmbedding.toHomeomorph _ _ (fieldChartTopology K pY V.1) _ _
      (affineChart_isOpenEmbedding K pY V.2).isEmbedding).symm.isInducing.firstCountableTopology
  have _ : SecondCountableTopology (g ⁻¹' Vset V) :=
    secondCountable_preimage_affineOpen K pX pY f hf V.2
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hg_cont.restrictPreimage, ?_, ?_⟩
  · intro A hA
    rw [← closure_subset_iff_isClosed]
    intro y₀ hy₀
    rcases mem_closure_iff_seq_limit.mp hy₀ with ⟨u, huA, huy⟩
    choose xseq hxA hgx using huA
    have hgtend : Tendsto (fun n ↦ (Vset V).restrictPreimage g (xseq n)) atTop (𝓝 y₀) := by
      have hfun : (fun n ↦ (Vset V).restrictPreimage g (xseq n)) = u := funext hgx
      rwa [hfun]
    rcases hseq xseq y₀ hgtend with ⟨x₀, hgx₀, hcl⟩
    exact ⟨x₀, hA.mem_of_mapClusterPt hcl (Eventually.of_forall hxA), hgx₀⟩
  · intro y₀
    refine isCompact_of_seq_clusterPt fun xseq hx ↦ ?_
    have hgtend : Tendsto (fun n ↦ (Vset V).restrictPreimage g (xseq n)) atTop (𝓝 y₀) := by
      have hfun : (fun n ↦ (Vset V).restrictPreimage g (xseq n)) = fun _ ↦ y₀ := funext hx
      rw [hfun]
      exact tendsto_const_nhds
    rcases hseq xseq y₀ hgtend with ⟨x₀, hgx₀, hcl⟩
    exact ⟨x₀, hgx₀, hcl⟩

/-! ### Constructible reflection, the main equivalence, and sharpness of quasi-compactness -/

private lemma zariski_bijective_of_algClosed (K : Type) [Field K] [IsAlgClosed K]
    (L : Type) [Field L] [Algebra K L] [Algebra.FiniteType K L] :
    Function.Bijective (algebraMap K L) := by
  have hfg : (⊤ : Subalgebra K L).FG := Algebra.FiniteType.out
  rcases exists_integral_inj_algHom_of_fg K L with ⟨r, ι, hinj, hint⟩
  have hr : r = 0 := by
    by_contra hne
    have hpos : 0 < r := Nat.pos_of_ne_zero hne
    let X₀ : MvPolynomial (Fin r) K := MvPolynomial.X ⟨0, hpos⟩
    have hX₀_ne : X₀ ≠ 0 := fun h ↦ (one_ne_zero (α := K)) (by
      have he := congrArg (MvPolynomial.eval (fun _ : Fin r ↦ (1 : K))) h
      rwa [MvPolynomial.eval_X, map_zero] at he)
    have hι_ne : ι X₀ ≠ 0 := fun h ↦ hX₀_ne (hinj (h.trans (map_zero ι).symm))
    let _ : Algebra (MvPolynomial (Fin r) K) L := ι.toRingHom.toAlgebra
    have _ : Algebra.IsIntegral (MvPolynomial (Fin r) K) L := ⟨hint⟩
    have hfield : IsField (MvPolynomial (Fin r) K) :=
      (Algebra.IsIntegral.isField_iff_isField hinj).mpr (Field.toIsField L)
    rcases hfield.mul_inv_cancel hX₀_ne with ⟨R, hR⟩
    have hev := congrArg (MvPolynomial.eval (0 : Fin r → K)) hR
    rw [map_mul, MvPolynomial.eval_X, Pi.zero_apply, zero_mul, map_one] at hev
    exact zero_ne_one hev
  subst hr
  have hintK : Algebra.IsIntegral K L := ⟨fun a ↦ by
    rcases hint a with ⟨Q, hQmon, hQeval⟩
    let cHom : MvPolynomial (Fin 0) K →+* K := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingHom
    refine ⟨Q.map cHom, hQmon.map cHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap K L).comp cHom = ι.toRingHom := RingHom.ext fun p ↦ by
      have hp : p = algebraMap K (MvPolynomial (Fin 0) K) (cHom p) :=
        ((MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm_apply_apply p).symm
      conv_rhs => rw [hp]
      exact (ι.commutes (cHom p)).symm
    rwa [hcomp]⟩
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

private lemma algHom_of_isMaximal (K : Type) [Field K] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (𝔪 : Ideal A) [h𝔪 : 𝔪.IsMaximal] :
    ∃ φ : A →ₐ[K] K, RingHom.ker φ.toRingHom = 𝔪 := by
  let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : Algebra.FiniteType K (A ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K 𝔪) Ideal.Quotient.mk_surjective
  have hbij := zariski_bijective_of_algClosed K (A ⧸ 𝔪)
  let e : K ≃ₐ[K] (A ⧸ 𝔪) := AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ 𝔪)) hbij
  let φ : A →ₐ[K] K := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K 𝔪)
  refine ⟨φ, ?_⟩
  ext a
  change e.symm (Ideal.Quotient.mk 𝔪 a) = 0 ↔ a ∈ 𝔪
  rw [map_eq_zero_iff e.symm e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

private lemma chartPoint_specMap_factor (K : Type) [Field K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) {U : X.Opens} (hU : IsAffineOpen U)
    (x : FieldAnalytification K pX) (hx : (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U) :
    x.1 = Spec.map (CommRingCat.ofHom (evalFieldRingHom K x.1 U hx)) ≫ hU.fromSpec := by
  have hφ : ∀ c : K,
      evalFieldRingHom K x.1 U hx
        ((pX.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) = c :=
    evalFieldSection_base K x U hx
  let u := affineChartPointOfRingHom K pX hU (evalFieldRingHom K x.1 U hx) hφ
  have heq : (⟨x, hx⟩ :
      {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U}) = u :=
    chartPoint_eq_of_eval_eq K hU fun s ↦
      (evalFieldSection_fromSpec K hU (evalFieldRingHom K x.1 U hx) u.2 s).symm
  exact congrArg (fun w ↦ w.1.1) heq

private lemma toZariski_injective (K : Type) [Field K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) :
    Function.Injective (toZariski K pX) := by
  intro x y hxy
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show toZariski K pX x ∈ (⊤ : X.Opens) from trivial) with ⟨U, hU, hxU, _⟩
  have hUaff : IsAffineOpen U := hU
  have hx : (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U := (top_le_preimage_iff K x.1 U).mpr hxU
  have hy : (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ U :=
    (top_le_preimage_iff K y.1 U).mpr (show toZariski K pX y ∈ U by rw [← hxy]; exact hxU)
  let φx := evalFieldRingHom K x.1 U hx
  let φy := evalFieldRingHom K y.1 U hy
  have hfx := chartPoint_specMap_factor K pX hUaff x hx
  have hfy := chartPoint_specMap_factor K pX hUaff y hy
  have hpt : (Spec.map (CommRingCat.ofHom φx)).base (⊥ : PrimeSpectrum K) =
      (Spec.map (CommRingCat.ofHom φy)).base (⊥ : PrimeSpectrum K) :=
    hUaff.fromSpec.isOpenEmbedding.injective (by
      change (Spec.map (CommRingCat.ofHom φx) ≫ hUaff.fromSpec).base (⊥ : PrimeSpectrum K) =
        (Spec.map (CommRingCat.ofHom φy) ≫ hUaff.fromSpec).base (⊥ : PrimeSpectrum K)
      rw [← hfx, ← hfy]
      exact hxy)
  have hker : RingHom.ker φx = RingHom.ker φy := by
    ext a
    exact SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hpt) a
  have heq : (⟨x, hx⟩ :
      {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U}) = ⟨y, hy⟩ := by
    refine chartPoint_eq_of_eval_eq K hUaff fun a ↦ ?_
    let c : K := φx a
    let b : Γ(X, U) := (pX.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)
    have hmem : a - b ∈ RingHom.ker φx := by
      change evalFieldRingHom K x.1 U hx (a - b) = 0
      rw [map_sub]
      change evalFieldSection K x.1 U hx a - evalFieldSection K x.1 U hx b = 0
      rw [evalFieldSection_base K x U hx c]
      exact sub_self c
    have hmem' : a - b ∈ RingHom.ker φy := hker ▸ hmem
    change evalFieldRingHom K y.1 U hy (a - b) = 0 at hmem'
    rw [map_sub] at hmem'
    change evalFieldSection K y.1 U hy a - evalFieldSection K y.1 U hy b = 0 at hmem'
    rw [evalFieldSection_base K y U hy c, sub_eq_zero] at hmem'
    exact hmem'.symm
  exact congrArg Subtype.val heq

private lemma toZariski_isClosed_singleton (K : Type) [Field K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (x : FieldAnalytification K pX) :
    IsClosed ({toZariski K pX x} : Set X) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro w (hw : w ≠ toZariski K pX x)
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show w ∈ (⊤ : X.Opens) from trivial) with ⟨U, hU, hwU, _⟩
  have hUaff : IsAffineOpen U := hU
  by_cases hxU : toZariski K pX x ∈ U
  · have hx : (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U := (top_le_preimage_iff K x.1 U).mpr hxU
    let φ := evalFieldRingHom K x.1 U hx
    have hsurj : Function.Surjective φ := fun c ↦
      ⟨(pX.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom c),
        evalFieldSection_base K x U hx c⟩
    have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
    let q : PrimeSpectrum Γ(X, U) := ⟨RingHom.ker φ, hmax.isPrime⟩
    have hqeq : (Spec.map (CommRingCat.ofHom φ)).base (⊥ : PrimeSpectrum K) = q :=
      PrimeSpectrum.ext (Ideal.ext fun _ ↦ Ideal.mem_bot)
    have hqcl : IsClosed ({q} : Set (PrimeSpectrum Γ(X, U))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr hmax
    have hfx := chartPoint_specMap_factor K pX hUaff x hx
    have hqz : hUaff.fromSpec.base q = toZariski K pX x := by
      rw [← hqeq]
      change (Spec.map (CommRingCat.ofHom φ) ≫ hUaff.fromSpec).base (⊥ : PrimeSpectrum K) =
        x.1.base (⊥ : PrimeSpectrum K)
      rw [hfx]
    have hqcl' : IsClosed ({(q : Spec (.of Γ(X, U)))} : Set (Spec (.of Γ(X, U)))) := hqcl
    have hopen : IsOpen (hUaff.fromSpec.base '' ({(q : Spec (.of Γ(X, U)))} : Set _)ᶜ) :=
      hUaff.fromSpec.isOpenEmbedding.isOpenMap _ hqcl'.isOpen_compl
    have hwR : w ∈ Set.range hUaff.fromSpec.base := by
      change w ∈ hUaff.fromSpec.opensRange
      rwa [hUaff.opensRange_fromSpec]
    rcases hwR with ⟨qw, hqw⟩
    refine ⟨hUaff.fromSpec.base '' ({(q : Spec (.of Γ(X, U)))} : Set _)ᶜ, ?_, hopen,
      ⟨qw, fun h ↦ hw (hqw.symm.trans ((congrArg hUaff.fromSpec.base h).trans hqz)), hqw⟩⟩
    rintro _ ⟨q', hq', rfl⟩ (heq : hUaff.fromSpec.base q' = toZariski K pX x)
    exact hq' (hUaff.fromSpec.isOpenEmbedding.injective (heq.trans hqz.symm))
  · exact ⟨(U : Set X), fun z hz (heq : z = toZariski K pX x) ↦ hxU (heq ▸ hz), U.2, hwU⟩

private lemma affineOpen_algebra_finiteType (K : Type) [Field K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX]
    {U : X.Opens} (hU : IsAffineOpen U) :
    RingHom.FiniteType ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appLE ⊤ U le_top).hom := by
  have hr : RingHom.FiniteType (pX.appLE ⊤ U le_top).hom :=
    pX.finiteType_appLE (isAffineOpen_top (Spec (.of K))) hU le_top
  have hiso : RingHom.FiniteType (Scheme.ΓSpecIso (.of K)).inv.hom :=
    RingHom.FiniteType.of_surjective _
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of K)).inv).mp inferInstance).2
  exact hr.comp hiso

private lemma point_of_affine_maximal (K : Type) [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX]
    {U : X.Opens} (hU : IsAffineOpen U) (𝔪 : Ideal Γ(X, U)) [h𝔪 : 𝔪.IsMaximal] :
    ∃ x : FieldAnalytification K pX,
      toZariski K pX x = hU.fromSpec.base (⟨𝔪, h𝔪.isPrime⟩ : PrimeSpectrum Γ(X, U)) := by
  let _ : Algebra K Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appLE ⊤ U le_top).hom.toAlgebra
  have _ : Algebra.FiniteType K Γ(X, U) := affineOpen_algebra_finiteType K pX hU
  rcases algHom_of_isMaximal K (A := Γ(X, U)) 𝔪 with ⟨φ, hker⟩
  have hφ : ∀ c : K,
      φ.toRingHom ((pX.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) = c :=
    φ.commutes
  let u := affineChartPointOfRingHom K pX hU φ.toRingHom hφ
  refine ⟨u.1, ?_⟩
  change hU.fromSpec.base ((Spec.map (CommRingCat.ofHom φ.toRingHom)).base
    (⊥ : PrimeSpectrum K)) =
    hU.fromSpec.base (⟨𝔪, h𝔪.isPrime⟩ : PrimeSpectrum Γ(X, U))
  congr 1
  exact PrimeSpectrum.ext (Ideal.ext fun a ↦
    Ideal.mem_bot.trans (SetLike.ext_iff.mp hker a))

/-- Hilbert Nullstellensatz bijection: for every scheme `X` locally of finite type over an
algebraically closed field `K`, `toZariski` maps `X(K)` injectively onto the set of Zariski-closed
points of `X`. -/
theorem toZariski_injective_and_range_closedPoints (K : Type) [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX] :
    Function.Injective (toZariski K pX) ∧
      Set.range (toZariski K pX) = {z : X | IsClosed ({z} : Set X)} := by
  refine ⟨toZariski_injective K pX, Set.ext fun z ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact toZariski_isClosed_singleton K pX x
  · intro hz
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show z ∈ (⊤ : X.Opens) from trivial) with ⟨U, hU, hzU, _⟩
    have hUaff : IsAffineOpen U := hU
    have hzR : z ∈ Set.range hUaff.fromSpec.base := by
      change z ∈ hUaff.fromSpec.opensRange
      rwa [hUaff.opensRange_fromSpec]
    rcases hzR with ⟨q, rfl⟩
    have hqpre : hUaff.fromSpec.base ⁻¹' {hUaff.fromSpec.base q} = {q} :=
      Set.ext fun q' ↦ ⟨fun h ↦ hUaff.fromSpec.isOpenEmbedding.injective h,
        fun h ↦ congrArg hUaff.fromSpec.base h⟩
    have hqcl : IsClosed ({(q : PrimeSpectrum Γ(X, U))} : Set (PrimeSpectrum Γ(X, U))) :=
      hqpre ▸ hz.preimage hUaff.fromSpec.continuous
    have _ : (q : PrimeSpectrum Γ(X, U)).asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal (q : PrimeSpectrum Γ(X, U))).mp hqcl
    rcases point_of_affine_maximal K pX hUaff (q : PrimeSpectrum Γ(X, U)).asIdeal with ⟨x, hx⟩
    exact ⟨x, hx⟩

private lemma exists_closedPoint_mem_of_isClosed (K : Type) [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX]
    {W : Set X} (hW : IsClosed W) (hWne : W.Nonempty) :
    ∃ x : FieldAnalytification K pX, toZariski K pX x ∈ W := by
  rcases hWne with ⟨z, hzW⟩
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show z ∈ (⊤ : X.Opens) from trivial) with ⟨U, hU, hzU, _⟩
  have hUaff : IsAffineOpen U := hU
  have hzR : z ∈ Set.range hUaff.fromSpec.base := by
    change z ∈ hUaff.fromSpec.opensRange
    rwa [hUaff.opensRange_fromSpec]
  rcases hzR with ⟨q, hqz⟩
  let qp : PrimeSpectrum Γ(X, U) := q
  have _ : qp.asIdeal.IsPrime := qp.isPrime
  rcases Ideal.exists_le_maximal qp.asIdeal qp.isPrime.ne_top with ⟨𝔪, h𝔪, hq𝔪⟩
  rcases point_of_affine_maximal K pX hUaff 𝔪 with ⟨x, hx⟩
  have hspec : qp ⤳ (⟨𝔪, h𝔪.isPrime⟩ : PrimeSpectrum Γ(X, U)) :=
    (PrimeSpectrum.le_iff_specializes qp ⟨𝔪, h𝔪.isPrime⟩).mp hq𝔪
  have hspecX : z ⤳ toZariski K pX x := by
    rw [← hqz, hx]
    exact hspec.map hUaff.fromSpec.continuous
  exact ⟨x, hspecX.mem_closed hW hzW⟩

private lemma mvPolynomial_exists_eval_ne_zero_near (K : Type) [NontriviallyNormedField K] :
    ∀ {d : ℕ} {q : MvPolynomial (Fin d) K} (_ : q ≠ 0) (v₀ : Fin d → K) {ε : ℝ} (_ : 0 < ε),
      ∃ v : Fin d → K, (∀ j, ‖v j - v₀ j‖ < ε) ∧ MvPolynomial.eval v q ≠ 0
  | 0, q, hq, v₀, _, _ => by
    refine ⟨v₀, fun j ↦ Fin.elim0 j, ?_⟩
    intro hev
    apply hq
    have hqC : q = MvPolynomial.C (MvPolynomial.eval v₀ q) := by
      have h1 := ((MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm_apply_apply q).symm
      have h2 : (MvPolynomial.isEmptyAlgEquiv K (Fin 0)) q = MvPolynomial.eval v₀ q :=
        @MvPolynomial.induction_on K (Fin 0) _
          (fun p ↦ (MvPolynomial.isEmptyAlgEquiv K (Fin 0)) p = MvPolynomial.eval v₀ p) q
          (fun c ↦ by
            change (MvPolynomial.isEmptyAlgEquiv K (Fin 0)) (algebraMap K _ c) = _
            rw [AlgEquiv.commutes, MvPolynomial.eval_C]
            rfl)
          (fun p₁ p₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
          (fun _ j _ ↦ Fin.elim0 j)
      exact h2 ▸ h1
    rw [hqC, hev, map_zero]
  | d + 1, q, hq, v₀, ε, hε => by
    let p : Polynomial (MvPolynomial (Fin d) K) := (MvPolynomial.finSuccEquiv K d) q
    have hp : p ≠ 0 := fun h ↦
      hq ((MvPolynomial.finSuccEquiv K d).injective (h.trans (map_zero _).symm))
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    rcases mvPolynomial_exists_eval_ne_zero_near K hlc (Fin.tail v₀) hε with ⟨w, hw, hwev⟩
    let pw : Polynomial K := p.map (MvPolynomial.eval w)
    have hpw : pw ≠ 0 := by
      intro h
      apply hwev
      have hc := congrArg (fun r : Polynomial K ↦ r.coeff p.natDegree) h
      simpa [pw, Polynomial.coeff_map, Polynomial.coeff_natDegree] using hc
    rcases NormedField.exists_one_lt_norm K with ⟨π, hπ⟩
    have hπpos : 0 < ‖π‖ := zero_lt_one.trans hπ
    have hπne : π ≠ 0 := norm_pos_iff.mp hπpos
    have hinv_lt : ‖π⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hπ
    rcases exists_pow_lt_of_lt_one hε hinv_lt with ⟨N, hN⟩
    let cseq : ℕ → K := fun k ↦ v₀ 0 + (π⁻¹) ^ (N + k + 1)
    have hcinj : Function.Injective cseq := by
      intro k₁ k₂ hk
      have hpow : (π⁻¹) ^ (N + k₁ + 1) = (π⁻¹) ^ (N + k₂ + 1) := add_left_cancel hk
      by_contra hne
      have hnorm := congrArg norm hpow
      simp only [norm_pow] at hnorm
      have hpos' : 0 < ‖π⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hπne)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (ne_of_lt (pow_lt_pow_right_of_lt_one₀ hpos' hinv_lt
          (by omega : N + k₁ + 1 < N + k₂ + 1))) hnorm.symm
      · exact (ne_of_lt (pow_lt_pow_right_of_lt_one₀ hpos' hinv_lt
          (by omega : N + k₂ + 1 < N + k₁ + 1))) hnorm
    let _ : DecidableEq K := fun _ _ ↦ Classical.propDecidable _
    have hex : ∃ k : ℕ, Polynomial.eval (cseq k) pw ≠ 0 := by
      by_contra hall
      have hsub : Set.range cseq ⊆ (pw.roots.toFinset : Set K) := by
        rintro _ ⟨k, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpw, Polynomial.IsRoot]
        exact Classical.not_not.mp fun h ↦ hall ⟨k, h⟩
      exact Set.infinite_range_of_injective hcinj (pw.roots.toFinset.finite_toSet.subset hsub)
    rcases hex with ⟨k, hk⟩
    let v : Fin (d + 1) → K := Fin.cons (cseq k) w
    refine ⟨v, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · change ‖cseq k - v₀ 0‖ < ε
        simp only [cseq, add_sub_cancel_left, norm_pow]
        have hle : ‖π⁻¹‖ ^ (N + k + 1) ≤ ‖π⁻¹‖ ^ N :=
          pow_le_pow_of_le_one (norm_nonneg _) hinv_lt.le (by omega)
        exact lt_of_le_of_lt hle hN
      · intro i
        simpa [v, Fin.tail] using hw i
    · have heval : MvPolynomial.eval v q = Polynomial.eval (cseq k) pw := by
        simpa [v, p, pw] using MvPolynomial.eval_eq_eval_mv_eval' w (cseq k) q
      rwa [heval]

private lemma prod_linear_coeff_norm_le {K : Type} [NormedField K] {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ (s : Multiset K), (∀ α ∈ s, ‖α‖ ≤ δ) →
      ∀ j < s.card,
        ‖((s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod).coeff j‖ ≤
          (2 : ℝ) ^ s.card * δ := by
  intro s
  refine Multiset.induction_on s ?_ ?_
  · intro _ j hj
    exact absurd hj (Nat.not_lt_zero j)
  · intro α t ih hnorm j hj
    have hα : ‖α‖ ≤ δ := hnorm α (Multiset.mem_cons_self α t)
    have ht : ∀ β ∈ t, ‖β‖ ≤ δ := fun β hβ ↦ hnorm β (Multiset.mem_cons_of_mem hβ)
    let Q : Polynomial K := (t.map fun β : K ↦ Polynomial.X - Polynomial.C β).prod
    have hQmon : Q.Monic := Polynomial.monic_multiset_prod_of_monic t
      (fun β : K ↦ Polynomial.X - Polynomial.C β) fun β _ ↦ Polynomial.monic_X_sub_C β
    have hQdeg : Q.natDegree = t.card := by
      dsimp only [Q]
      clear ih ht hQmon hnorm hj
      induction t using Multiset.induction_on with
      | empty =>
        rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Polynomial.natDegree_one]
      | cons β u ihu =>
        have humon : ((u.map fun γ : K ↦ Polynomial.X - Polynomial.C γ).prod).Monic :=
          Polynomial.monic_multiset_prod_of_monic u _ fun γ _ ↦ Polynomial.monic_X_sub_C γ
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
          Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero β) humon.ne_zero,
          Polynomial.natDegree_X_sub_C, ihu, add_comm]
    have hQbound : ∀ i : ℕ, ‖Q.coeff i‖ ≤ (2 : ℝ) ^ t.card := by
      intro i
      rcases lt_trichotomy i t.card with hlt | rfl | hgt
      · calc ‖Q.coeff i‖ ≤ (2 : ℝ) ^ t.card * δ := ih ht i hlt
          _ ≤ (2 : ℝ) ^ t.card * 1 :=
              mul_le_mul_of_nonneg_left hδ1 (pow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ t.card := mul_one _
      · rw [← hQdeg, Polynomial.coeff_natDegree, hQmon.leadingCoeff, norm_one]
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg ▸ hgt), norm_zero]
        exact pow_nonneg (by norm_num) _
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    change ‖((Polynomial.X - Polynomial.C α) * Q).coeff j‖ ≤ (2 : ℝ) ^ (t.card + 1) * δ
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      calc ‖α‖ * ‖Q.coeff 0‖ ≤ δ * (2 : ℝ) ^ t.card :=
            mul_le_mul hα (hQbound 0) (norm_nonneg _) hδ0
        _ ≤ (2 : ℝ) ^ (t.card + 1) * δ := by
            rw [pow_succ]
            have hnn : 0 ≤ (2 : ℝ) ^ t.card * δ := mul_nonneg (pow_nonneg (by norm_num) _) hδ0
            linarith
    | succ i =>
      rw [Polynomial.coeff_X_mul]
      have hi : i < t.card := by
        rw [Multiset.card_cons] at hj
        exact Nat.lt_of_succ_lt_succ hj
      calc ‖Q.coeff i - α * Q.coeff (i + 1)‖
          ≤ ‖Q.coeff i‖ + ‖α * Q.coeff (i + 1)‖ := norm_sub_le _ _
        _ = ‖Q.coeff i‖ + ‖α‖ * ‖Q.coeff (i + 1)‖ := by rw [norm_mul]
        _ ≤ (2 : ℝ) ^ t.card * δ + δ * (2 : ℝ) ^ t.card :=
            add_le_add (ih ht i hi) (mul_le_mul hα (hQbound (i + 1)) (norm_nonneg _) hδ0)
        _ = (2 : ℝ) ^ (t.card + 1) * δ := by rw [pow_succ]; ring

private lemma finite_algHoms_over_point (K : Type) [Field K]
    {P A : Type} [CommRing P] [CommRing A] [Algebra K P] [Algebra K A]
    (ι : P →ₐ[K] A) (hfin : @Module.Finite P A _ _ ι.toRingHom.toAlgebra.toModule)
    (ψ₀ : P →ₐ[K] K) :
    Set.Finite {φ : A →ₐ[K] K | φ.comp ι = ψ₀} := by
  let _ : Algebra P A := ι.toRingHom.toAlgebra
  have _ : Module.Finite P A := hfin
  let I : Ideal A := Ideal.map ι.toRingHom (RingHom.ker ψ₀.toRingHom)
  let B := A ⧸ I
  let _ : DecidableEq B := fun _ _ ↦ Classical.propDecidable _
  have hBfin : Module.Finite K B := by
    rcases (Module.Finite.fg_top (R := P) (M := A)) with ⟨S, hS⟩
    refine ⟨⟨S.image (Ideal.Quotient.mk I), ?_⟩⟩
    rw [eq_top_iff]
    rintro b _
    rcases Ideal.Quotient.mk_surjective b with ⟨a, rfl⟩
    have ha : a ∈ Submodule.span P (S : Set A) := hS.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)))
      (by simp only [map_zero]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun p x _ hx ↦ ?_) ha
    change Ideal.Quotient.mk I (ι p * x) ∈ _
    have hp : ι p - algebraMap K A (ψ₀ p) ∈ I := by
      have hm : p - algebraMap K P (ψ₀ p) ∈ RingHom.ker ψ₀.toRingHom := by
        change ψ₀ (p - algebraMap K P (ψ₀ p)) = 0
        rw [map_sub, ψ₀.commutes]
        exact sub_self (ψ₀ p)
      have hmap : ι (p - algebraMap K P (ψ₀ p)) ∈ I := Ideal.mem_map_of_mem ι.toRingHom hm
      rwa [map_sub, ι.commutes] at hmap
    have hq : Ideal.Quotient.mk I (ι p) = algebraMap K B (ψ₀ p) :=
      Ideal.Quotient.eq.mpr hp
    rw [map_mul, hq, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (ψ₀ p) hx
  let toMax : {φ : A →ₐ[K] K // φ.comp ι = ψ₀} → (B →ₐ[K] K) := fun φ ↦
    Ideal.Quotient.liftₐ I φ.1 fun a ha ↦ by
      refine Submodule.span_induction ?_ (map_zero φ.1)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
      rintro _ ⟨p, hp, rfl⟩
      exact (AlgHom.congr_fun φ.2 p).trans hp
  have htoMax_inj : Function.Injective toMax := by
    intro φ₁ φ₂ h
    apply Subtype.ext
    ext a
    exact AlgHom.congr_fun h (Ideal.Quotient.mk I a)
  have hBhom_fin : Finite (B →ₐ[K] K) := by
    by_contra hinf
    have _ : Infinite (B →ₐ[K] K) := not_finite_iff_infinite.mp hinf
    let n := Module.finrank K B
    let emb : Fin (n + 1) ↪ (B →ₐ[K] K) :=
      Function.Embedding.trans ⟨Fin.val, Fin.val_injective⟩ (Infinite.natEmbedding (B →ₐ[K] K))
    let ev : B →ₗ[K] (Fin (n + 1) → K) :=
      { toFun := fun b i ↦ emb i b
        map_add' := fun b₁ b₂ ↦ funext fun i ↦ map_add (emb i) b₁ b₂
        map_smul' := fun c b ↦ funext fun i ↦ by
          change emb i (c • b) = c * emb i b
          rw [Algebra.smul_def, map_mul, (emb i).commutes]
          rfl }
    have hsurj : Function.Surjective ev := by
      have hker_ne : ∀ i j : Fin (n + 1), i ≠ j →
          RingHom.ker (emb i).toRingHom ≠ RingHom.ker (emb j).toRingHom := by
        intro i j hij hker
        apply hij
        apply emb.injective
        ext b
        have hm : b - algebraMap K B (emb i b) ∈ RingHom.ker (emb i).toRingHom := by
          change emb i (b - algebraMap K B (emb i b)) = 0
          rw [map_sub, (emb i).commutes]
          exact sub_self (emb i b)
        have hm' : b - algebraMap K B (emb i b) ∈ RingHom.ker (emb j).toRingHom := hker ▸ hm
        have hm0 : emb j b - emb i b = 0 := by
          have h0 : emb j (b - algebraMap K B (emb i b)) = 0 := hm'
          rw [map_sub, (emb j).commutes] at h0
          exact h0
        exact (sub_eq_zero.mp hm0).symm
      have hmax : ∀ i : Fin (n + 1), (RingHom.ker (emb i).toRingHom).IsMaximal := fun i ↦
        RingHom.ker_isMaximal_of_surjective (emb i).toRingHom fun c ↦
          ⟨algebraMap K B c, (emb i).commutes c⟩
      have hcop : Pairwise fun i j : Fin (n + 1) ↦
          IsCoprime (RingHom.ker (emb i).toRingHom) (RingHom.ker (emb j).toRingHom) :=
        fun i j hij ↦ by
          have _ := hmax i
          have _ := hmax j
          exact Ideal.isCoprime_of_isMaximal (hker_ne i j hij)
      let crt := Ideal.quotientInfRingEquivPiQuotient
        (fun i : Fin (n + 1) ↦ RingHom.ker (emb i).toRingHom) hcop
      intro w
      let target : ∀ i : Fin (n + 1), B ⧸ RingHom.ker (emb i).toRingHom :=
        fun i ↦ Ideal.Quotient.mk _ (algebraMap K B (w i))
      rcases Ideal.Quotient.mk_surjective (crt.symm target) with ⟨b, hb⟩
      refine ⟨b, funext fun i ↦ ?_⟩
      have hi : Ideal.Quotient.mk (RingHom.ker (emb i).toRingHom) b =
          Ideal.Quotient.mk (RingHom.ker (emb i).toRingHom) (algebraMap K B (w i)) := by
        exact (congrFun (congrArg crt hb) i).trans (congrFun (crt.apply_symm_apply target) i)
      have hsub : b - algebraMap K B (w i) ∈ RingHom.ker (emb i).toRingHom :=
        Ideal.Quotient.eq.mp hi
      change emb i (b - algebraMap K B (w i)) = 0 at hsub
      rw [map_sub, (emb i).commutes] at hsub
      exact sub_eq_zero.mp hsub
    have _ : Module.Finite K B := hBfin
    choose sec hsec using hsurj
    let basisFn : Fin (n + 1) → B := fun i ↦ sec (Pi.single i 1)
    have hli : LinearIndependent K basisFn := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : ev (∑ j : Fin (n + 1), c j • basisFn j) i = 0 := by rw [hc, map_zero]; rfl
      simp only [map_sum, map_smul, basisFn, hsec, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at h0
      exact h0
    have hle : Fintype.card (Fin (n + 1)) ≤ Module.finrank K B :=
      hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact Nat.not_succ_le_self n hle
  have _ : Finite (B →ₐ[K] K) := hBhom_fin
  have hfin_sub : Finite {φ : A →ₐ[K] K | φ.comp ι = ψ₀} := Finite.of_injective toMax htoMax_inj
  exact @Set.toFinite _ _ hfin_sub

private lemma exists_nonzero_const_poly_of_isIntegral {P A : Type} [CommRing P] [CommRing A]
    [IsDomain A] [Algebra P A] {g : A} (hg : g ≠ 0) (hint : IsIntegral P g) :
    ∃ Q : Polynomial P, Q.Monic ∧ Polynomial.aeval g Q = 0 ∧ Q.coeff 0 ≠ 0 := by
  have hex : ∃ n : ℕ, ∃ Q : Polynomial P, Q.natDegree = n ∧ Q.Monic ∧ Polynomial.aeval g Q = 0 := by
    rcases hint with ⟨Q, hQm, hQe⟩
    exact ⟨Q.natDegree, Q, rfl, hQm, hQe⟩
  let decHex : DecidablePred (fun n : ℕ ↦
      ∃ Q : Polynomial P, Q.natDegree = n ∧ Q.Monic ∧ Polynomial.aeval g Q = 0) :=
    fun _ ↦ Classical.propDecidable _
  let n := @Nat.find _ decHex hex
  rcases @Nat.find_spec _ decHex hex with ⟨Q, hQdeg, hQm, hQe⟩
  refine ⟨Q, hQm, hQe, fun hc0 ↦ ?_⟩
  have hn_pos : 0 < n := by
    by_contra h0
    have hQ1 : Q = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hQm (hQdeg.trans (Nat.eq_zero_of_not_pos h0))
    rw [hQ1, map_one] at hQe
    exact one_ne_zero hQe
  have _ : Nontrivial P := ⟨⟨1, 0, fun h10 ↦ one_ne_zero (by
    have h := congrArg (algebraMap P A) h10
    rwa [map_one, map_zero] at h)⟩⟩
  have hdvd : Polynomial.X ∣ Q := Polynomial.X_dvd_iff.mpr hc0
  rcases hdvd with ⟨R, hQR⟩
  have hRne : R ≠ 0 := fun h ↦ hQm.ne_zero (by rw [hQR, h, mul_zero])
  have hdeg : Q.natDegree = R.natDegree + 1 := by
    rw [hQR, mul_comm, Polynomial.natDegree_mul_X hRne]
  have hRm : R.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have h1 : Q.coeff (R.natDegree + 1) = R.coeff R.natDegree := by
      rw [hQR, Polynomial.coeff_X_mul]
    rw [← h1, ← hdeg]
    exact hQm.leadingCoeff
  have hRe : Polynomial.aeval g R = 0 := by
    rw [hQR, map_mul, Polynomial.aeval_X] at hQe
    exact (mul_eq_zero.mp hQe).resolve_left hg
  exact @Nat.find_min _ decHex hex R.natDegree (by omega : R.natDegree < n) ⟨R, rfl, hRm, hRe⟩

private lemma exists_monic_generator_of_ufd {P A : Type} [CommRing P] [IsDomain P]
    [UniqueFactorizationMonoid P] [CommRing A] [IsDomain A] [Algebra P A] [NoZeroSMulDivisors P A]
    {h : A} (hh : IsIntegral P h) :
    ∃ μ : Polynomial P, μ.Monic ∧ Polynomial.aeval h μ = 0 ∧
      ∀ Q : Polynomial P, Polynomial.aeval h Q = 0 → μ ∣ Q := by
  let _ : DecidableEq P := fun _ _ ↦ Classical.propDecidable _
  let _ : NormalizedGCDMonoid P := Classical.choice inferInstance
  let F := FractionRing P
  let L := FractionRing A
  have _ : Module.IsTorsionFree P A := inferInstance
  let _ : Algebra F L := FractionRing.liftAlgebra P L
  let hL : L := algebraMap A L h
  have hPF_inj : Function.Injective (algebraMap P F) := IsFractionRing.injective P F
  have hAL_inj : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  rcases hh with ⟨M, hMmon, hMeval⟩
  have hcomp_FL : (algebraMap F L).comp (algebraMap P F) =
      (algebraMap A L).comp (algebraMap P A) :=
    RingHom.ext fun p ↦ by
      change algebraMap F L (algebraMap P F p) = algebraMap A L (algebraMap P A p)
      rw [← IsScalarTower.algebraMap_apply P F L, IsScalarTower.algebraMap_apply P A L]
  have hMevalF : Polynomial.aeval hL (M.map (algebraMap P F)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_FL, ← Polynomial.hom_eval₂]
    exact (congrArg (algebraMap A L) hMeval).trans (map_zero _)
  have hhL : IsIntegral F hL := ⟨M.map (algebraMap P F), hMmon.map _, hMevalF⟩
  let μF : Polynomial F := minpoly F hL
  have hμF_mon : μF.Monic := minpoly.monic hhL
  rcases minpoly.dvd F hL hMevalF with ⟨RF, hMRF⟩
  have hclear : ∀ S : Polynomial F, ∃ (d : P) (S₀ : Polynomial P),
      d ≠ 0 ∧ Polynomial.C (algebraMap P F d) * S = S₀.map (algebraMap P F) := fun S ↦ by
    refine Polynomial.induction_on' S ?_ ?_
    · rintro S₁ S₂ ⟨d₁, P₁, hd₁, h₁⟩ ⟨d₂, P₂, hd₂, h₂⟩
      refine ⟨d₁ * d₂, Polynomial.C d₂ * P₁ + Polynomial.C d₁ * P₂, mul_ne_zero hd₁ hd₂, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← h₁, ← h₂, map_mul]
      ring
    · intro k c
      rcases IsLocalization.surj (nonZeroDivisors P) c with ⟨⟨a, s⟩, has⟩
      have hs : (s : P) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
      refine ⟨s, Polynomial.monomial k a, hs, ?_⟩
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul,
        mul_comm (algebraMap P F s) c, has]
  rcases hclear μF with ⟨d₁, A₀, hd₁, hA₀⟩
  rcases hclear RF with ⟨d₂, B₀, hd₂, hB₀⟩
  have hd₁F : algebraMap P F d₁ ≠ 0 := fun h0 ↦ hd₁ (hPF_inj (h0.trans (map_zero _).symm))
  have hprod_P : Polynomial.C (d₁ * d₂) * M = A₀ * B₀ := by
    apply Polynomial.map_injective (algebraMap P F) hPF_inj
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.C_mul,
      ← hA₀, ← hB₀, hMRF]
    ring
  rcases Polynomial.C_content_dvd A₀ with ⟨A₁, hA₁⟩
  rcases Polynomial.C_content_dvd B₀ with ⟨B₁, hB₁⟩
  have hassoc_cont : Associated (d₁ * d₂) (A₀.content * B₀.content) := by
    have h1 : Associated (Polynomial.C (d₁ * d₂) * M).content
        ((Polynomial.C (d₁ * d₂)).content * M.content) := Polynomial.associated_content_mul _ _
    rw [Polynomial.content_C, hMmon.isPrimitive.content_eq_one, mul_one] at h1
    have h2 : Associated (A₀ * B₀).content (A₀.content * B₀.content) :=
      Polynomial.associated_content_mul A₀ B₀
    rw [hprod_P] at h1
    exact (associated_normalize (d₁ * d₂)).trans (h1.symm.trans h2)
  have hlc_A₀ : A₀.leadingCoeff = d₁ := by
    have hdeg : A₀.natDegree = μF.natDegree := by
      have h1 := congrArg Polynomial.natDegree hA₀
      rw [Polynomial.natDegree_C_mul hd₁F, Polynomial.natDegree_map_eq_of_injective hPF_inj] at h1
      exact h1.symm
    apply hPF_inj
    have hc := congrArg (fun T : Polynomial F ↦ T.coeff μF.natDegree) hA₀
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_natDegree, hμF_mon.leadingCoeff, mul_one,
      Polynomial.coeff_map, ← hdeg, Polynomial.coeff_natDegree] at hc
    exact hc.symm
  have hlc_A₁ : A₀.content * A₁.leadingCoeff = d₁ := by
    rw [← hlc_A₀]
    exact (Polynomial.leadingCoeff_C (A₀.content) ▸
      (Polynomial.leadingCoeff_mul (Polynomial.C A₀.content) A₁).symm).trans
      (congrArg Polynomial.leadingCoeff hA₁.symm)
  have hdvd_one : IsUnit A₁.leadingCoeff := by
    have hB_eq : Polynomial.C (d₁ * d₂) * M =
        Polynomial.C (A₀.content * B₀.content) * (A₁ * B₁) := by
      rw [hprod_P, Polynomial.C_mul]
      calc A₀ * B₀ = (Polynomial.C A₀.content * A₁) * (Polynomial.C B₀.content * B₁) :=
            congrArg₂ (· * ·) hA₁ hB₁
        _ = Polynomial.C A₀.content * Polynomial.C B₀.content * (A₁ * B₁) := by ring
    have hassoc : Associated (d₁ * d₂) (A₀.content * B₀.content) := hassoc_cont
    rcases hassoc with ⟨u, hu⟩
    have hM_eq : Polynomial.C (u : P) * (A₁ * B₁) = M := by
      have h1 : Polynomial.C (d₁ * d₂) * M =
          Polynomial.C (d₁ * d₂) * (Polynomial.C (u : P) * (A₁ * B₁)) := by
        rw [hB_eq, ← hu, Polynomial.C_mul]
        ring
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (mul_ne_zero hd₁ hd₂)) h1.symm
    have hlc_M := congrArg Polynomial.leadingCoeff hM_eq
    rw [hMmon.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C] at hlc_M
    exact isUnit_of_dvd_one ⟨(u : P) * B₁.leadingCoeff, by rw [← hlc_M]; ring⟩
  rcases hdvd_one with ⟨v, hv⟩
  let μ : Polynomial P := Polynomial.C (↑v⁻¹ : P) * A₁
  have hμ_mon : μ.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hv]
    exact Units.inv_mul v
  have hμ_map : μ.map (algebraMap P F) = μF := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd₁F)
    have hcoef : algebraMap P F d₁ * algebraMap P F (↑v⁻¹ : P) =
        algebraMap P F A₀.content := by
      rw [← map_mul, ← hlc_A₁, ← hv, mul_assoc, Units.mul_inv, mul_one]
    calc Polynomial.C (algebraMap P F d₁) * μ.map (algebraMap P F)
        = Polynomial.C (algebraMap P F d₁ * algebraMap P F (↑v⁻¹ : P)) *
            A₁.map (algebraMap P F) := by
          simp only [μ, Polynomial.map_mul, Polynomial.map_C]
          rw [← mul_assoc, Polynomial.C_mul]
      _ = (Polynomial.C A₀.content * A₁).map (algebraMap P F) := by
          rw [hcoef, Polynomial.map_mul, Polynomial.map_C]
      _ = A₀.map (algebraMap P F) := by rw [← hA₁]
      _ = Polynomial.C (algebraMap P F d₁) * μF := hA₀.symm
  have hμ_eval : Polynomial.aeval h μ = 0 := hAL_inj (by
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, ← hcomp_FL,
      ← Polynomial.eval₂_map, hμ_map]
    exact minpoly.aeval F hL)
  refine ⟨μ, hμ_mon, hμ_eval, fun Q hQ ↦ ?_⟩
  have hdvdF : μF ∣ Polynomial.map (algebraMap P F) (Q %ₘ μ) := by
    rw [Polynomial.map_modByMonic _ hμ_mon, Polynomial.modByMonic_eq_sub_mul_div]
    refine dvd_sub (minpoly.dvd F hL ?_) (dvd_mul_of_dvd_left (by rw [hμ_map]) _)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_FL, ← Polynomial.hom_eval₂]
    exact (congrArg (algebraMap A L) hQ).trans (map_zero _)
  rw [← hμ_map, Polynomial.map_dvd_map (algebraMap P F) hPF_inj hμ_mon] at hdvdF
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hμ_mon]
  exact Polynomial.eq_zero_of_dvd_of_degree_lt hdvdF (Polynomial.degree_modByMonic_lt Q hμ_mon)

private lemma affineDomain_basicOpen_dense (K : Type) [NontriviallyNormedField K]
    [ProperSpace K] [IsAlgClosed K]
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    {g : A} (hg : g ≠ 0) :
    Dense {x : FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K A))) |
      affineAnalytificationEquiv K A x g ≠ 0} := by
  intro x₀
  rw [mem_closure_iff]
  intro O hO hx₀O
  rcases exists_finite_inj_algHom_of_fg K A with ⟨d, ι, hinj, hfin⟩
  let P := MvPolynomial (Fin d) K
  let _ : Algebra P A := ι.toRingHom.toAlgebra
  have _ : Module.Finite P A := hfin
  have _ : Algebra.IsIntegral P A := inferInstance
  have _ : IsDomain P := inferInstance
  have _ : NoZeroSMulDivisors P A := ⟨fun {p a} h ↦
    (mul_eq_zero.mp h).imp_left fun hp ↦ hinj (hp.trans (map_zero ι).symm)⟩
  rcases exists_nonzero_const_poly_of_isIntegral (P := P) hg (Algebra.IsIntegral.isIntegral g) with
    ⟨Qg, _, hQge, hQg0⟩
  let q₀ : P := Qg.coeff 0
  have hq₀ : q₀ ≠ 0 := hQg0
  have hg_ne_of_q₀ : ∀ φ : A →ₐ[K] K, φ (ι q₀) ≠ 0 → φ g ≠ 0 := by
    intro φ hne hφg
    apply hne
    have h0 : φ (Polynomial.aeval g Qg) = 0 := by rw [hQge, map_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum] at h0
    have hsum : ∑ i ∈ Finset.range (Qg.natDegree + 1), φ (ι (Qg.coeff i) * g ^ i) =
        φ (ι q₀) := by
      rw [Finset.sum_eq_single 0]
      · simp [q₀]
      · intro i _ hi
        rw [map_mul, map_pow, hφg, zero_pow hi, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
    exact hsum.symm.trans h0
  let φ₀ : A →ₐ[K] K := affineAnalytificationEquiv K A x₀
  let v₀ : Fin d → K := fun j ↦ φ₀ (ι (MvPolynomial.X j))
  let ψ₀ : P →ₐ[K] K := MvPolynomial.aeval v₀
  have hφ₀_comp : φ₀.comp ι = ψ₀ :=
    MvPolynomial.algHom_ext fun j ↦ (MvPolynomial.aeval_X v₀ j).symm
  let others : Set (A →ₐ[K] K) := {φ : A →ₐ[K] K | φ.comp ι = ψ₀ ∧ φ ≠ φ₀}
  have hothers_fin : others.Finite :=
    (finite_algHoms_over_point K ι hfin ψ₀).subset fun _ h ↦ h.1
  have hex_sep : ∃ h : A, φ₀ h ≠ 0 ∧ ∀ φ ∈ others, φ h = 0 := by
    by_cases hemp : others = ∅
    · exact ⟨1, by rw [map_one]; exact one_ne_zero, fun _ h ↦ absurd h (hemp ▸ Set.notMem_empty _)⟩
    · let hfin_list := hothers_fin.toFinset
      have hnot_sub : ∀ φ ∈ hfin_list, ¬ (RingHom.ker φ.toRingHom ≤ RingHom.ker φ₀.toRingHom) := by
        intro φ hφ hle
        have hmem : φ ∈ others := hothers_fin.mem_toFinset.mp hφ
        apply hmem.2
        ext a
        have hm : a - algebraMap K A (φ a) ∈ RingHom.ker φ.toRingHom := by
          change φ (a - algebraMap K A (φ a)) = 0
          rw [map_sub, φ.commutes]
          exact sub_self (φ a)
        have hm' : a - algebraMap K A (φ a) ∈ RingHom.ker φ₀.toRingHom := hle hm
        change φ₀ (a - algebraMap K A (φ a)) = 0 at hm'
        rw [map_sub, φ₀.commutes] at hm'
        exact (sub_eq_zero.mp hm').symm
      choose s hs_ker hs_not using fun φ (hφ : φ ∈ hfin_list) ↦ Set.not_subset.mp (hnot_sub φ hφ)
      refine ⟨∏ φ ∈ hfin_list.attach, s φ.1 φ.2, ?_, ?_⟩
      · rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun φ _ ↦ hs_not φ.1 φ.2
      · intro φ hφ
        have hφm : φ ∈ hfin_list := hothers_fin.mem_toFinset.mpr hφ
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_attach hfin_list ⟨φ, hφm⟩) (hs_ker φ hφm)
  rcases hex_sep with ⟨h, hφ₀h, hothers_h⟩
  have hhint : IsIntegral P h := Algebra.IsIntegral.isIntegral h
  rcases exists_monic_generator_of_ufd (P := P) hhint with ⟨μ, hμmon, hμeval, hμdvd⟩
  let m : ℕ := μ.natDegree
  let evP : (Fin d → K) → (P →+* K) := fun v ↦ MvPolynomial.eval v
  have hμv₀_root : Polynomial.eval (φ₀ h) (μ.map (evP v₀)) = 0 := by
    rw [Polynomial.eval_map]
    have heq : evP v₀ = φ₀.toRingHom.comp ι.toRingHom :=
      RingHom.ext fun p ↦ (AlgHom.congr_fun hφ₀_comp p).symm
    rw [heq]
    change Polynomial.eval₂ (φ₀.toRingHom.comp ι.toRingHom) (φ₀.toRingHom h) μ = 0
    rw [← Polynomial.hom_eval₂]
    exact (congrArg φ₀ hμeval).trans (map_zero φ₀)
  have hex_coeff : ∃ k < m, (μ.map (evP v₀)).coeff k ≠ 0 := by
    by_contra hall
    have heqXm : μ.map (evP v₀) = Polynomial.X ^ m := by
      ext k
      rw [Polynomial.coeff_X_pow]
      rcases lt_trichotomy k m with hlt | rfl | hgt
      · rw [if_neg (ne_of_lt hlt)]
        exact Classical.not_not.mp fun hne ↦ hall ⟨k, hlt, hne⟩
      · rw [if_pos rfl, Polynomial.coeff_map]
        change evP v₀ μ.leadingCoeff = 1
        rw [hμmon.leadingCoeff, map_one]
      · rw [if_neg (ne_of_gt hgt), Polynomial.coeff_map,
          Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    rw [heqXm, Polynomial.eval_X_pow] at hμv₀_root
    exact pow_ne_zero m hφ₀h hμv₀_root
  rcases hex_coeff with ⟨k, hkm, hck_ne⟩
  let c₀ : ℝ := ‖(μ.map (evP v₀)).coeff k‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr hck_ne
  let δ : ℝ := min 1 (c₀ / (4 * (2 : ℝ) ^ m))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc₀_pos (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_bound : (2 : ℝ) ^ m * δ < c₀ / 2 := by
    have hle : δ ≤ c₀ / (4 * (2 : ℝ) ^ m) := min_le_right _ _
    have hpow : 0 < (2 : ℝ) ^ m := by positivity
    calc (2 : ℝ) ^ m * δ ≤ (2 : ℝ) ^ m * (c₀ / (4 * (2 : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_left hle hpow.le
      _ = c₀ / 4 := by field_simp
      _ < c₀ / 2 := by linarith
  choose vseq hvseq_norm hvseq_q₀ using fun n : ℕ ↦
    mvPolynomial_exists_eval_ne_zero_near K hq₀ v₀
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have hvtend : Tendsto vseq atTop (𝓝 v₀) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact lt_trans (hvseq_norm n j)
      (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left ((Nat.cast_le (α := ℝ)).mpr hn) (1 : ℝ))) hN)
  have hck_tend : Tendsto (fun n ↦ ‖(μ.map (evP (vseq n))).coeff k‖) atTop (𝓝 c₀) := by
    have h0 : c₀ = ‖MvPolynomial.eval v₀ (μ.coeff k)‖ :=
      congrArg norm (Polynomial.coeff_map (evP v₀) k)
    rw [h0]
    exact (((continuous_mvPolynomial_eval K (μ.coeff k)).norm.tendsto v₀).comp hvtend).congr
      fun n ↦ (congrArg norm (Polynomial.coeff_map (evP (vseq n)) k)).symm
  have hck_ev : ∀ᶠ n in atTop, c₀ / 2 < ‖(μ.map (evP (vseq n))).coeff k‖ :=
    hck_tend.eventually (Ioi_mem_nhds (half_lt_self hc₀_pos))
  rcases hck_ev.exists_forall_of_atTop with ⟨N₀, hN₀⟩
  let wseq : ℕ → Fin d → K := fun n ↦ vseq (n + N₀)
  have hwtend : Tendsto wseq atTop (𝓝 v₀) := hvtend.comp (tendsto_add_atTop_nat N₀)
  have hex_lift : ∀ n : ℕ, ∃ φ : A →ₐ[K] K,
      (∀ j, φ (ι (MvPolynomial.X j)) = wseq n j) ∧ δ < ‖φ h‖ ∧ φ g ≠ 0 := by
    intro n
    let μn : Polynomial K := μ.map (evP (wseq n))
    have hμn_mon : μn.Monic := hμmon.map (evP (wseq n))
    have hμn_deg : μn.natDegree = m := hμmon.natDegree_map (evP (wseq n))
    have hsplits : μn.Splits := IsAlgClosed.splits μn
    have hprod : (μn.roots.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod = μn :=
      (hsplits.eq_prod_roots_of_monic hμn_mon).symm
    have hcard : μn.roots.card = m := hsplits.natDegree_eq_card_roots.symm.trans hμn_deg
    have hex_root : ∃ β ∈ μn.roots, δ < ‖β‖ := by
      by_contra hall
      have hle : ∀ β ∈ μn.roots, ‖β‖ ≤ δ :=
        fun β hβ ↦ le_of_not_gt fun hgt ↦ hall ⟨β, hβ, hgt⟩
      have hb := prod_linear_coeff_norm_le hδ_pos.le hδ1 μn.roots hle k (hcard.symm ▸ hkm)
      rw [hprod, hcard] at hb
      exact not_lt_of_ge hb (lt_trans hδ_bound (hN₀ (n + N₀) (Nat.le_add_left N₀ n)))
    rcases hex_root with ⟨β, hβmem, hβnorm⟩
    have hβroot : Polynomial.eval β μn = 0 :=
      (Polynomial.mem_roots hμn_mon.ne_zero).mp hβmem
    let aev : Polynomial P →ₐ[P] A := Polynomial.aeval h
    let B : Subalgebra P A := aev.range
    have haev_surj : ∀ b : B, ∃ Q : Polynomial P, aev Q = b.1 := fun b ↦ b.2
    choose liftQ hliftQ using haev_surj
    let evn : Polynomial P →+* K := Polynomial.eval₂RingHom (evP (wseq n)) β
    have hevn_μ : evn μ = 0 := by
      change Polynomial.eval₂ (evP (wseq n)) β μ = 0
      rwa [← Polynomial.eval_map]
    have hwd : ∀ Q₁ Q₂ : Polynomial P, aev Q₁ = aev Q₂ → evn Q₁ = evn Q₂ := by
      intro Q₁ Q₂ hQ
      have h0 : Polynomial.aeval h (Q₁ - Q₂) = 0 := by
        change aev (Q₁ - Q₂) = 0
        rw [map_sub, hQ, sub_self]
      rcases hμdvd (Q₁ - Q₂) h0 with ⟨R, hR⟩
      have hev0 : evn (Q₁ - Q₂) = 0 := by
        rw [hR, map_mul, hevn_μ, zero_mul]
      exact sub_eq_zero.mp ((map_sub evn Q₁ Q₂).symm.trans hev0)
    let ψB : B →+* K :=
      { toFun := fun b ↦ evn (liftQ b)
        map_one' := (hwd _ 1 ((hliftQ 1).trans (map_one aev).symm)).trans (map_one evn)
        map_mul' := fun b₁ b₂ ↦ (hwd _ (liftQ b₁ * liftQ b₂)
          ((hliftQ _).trans ((map_mul aev _ _).trans
            (congrArg₂ (· * ·) (hliftQ b₁) (hliftQ b₂))).symm)).trans (map_mul evn _ _)
        map_zero' := (hwd _ 0 ((hliftQ 0).trans (map_zero aev).symm)).trans (map_zero evn)
        map_add' := fun b₁ b₂ ↦ (hwd _ (liftQ b₁ + liftQ b₂)
          ((hliftQ _).trans ((map_add aev _ _).trans
            (congrArg₂ (· + ·) (hliftQ b₁) (hliftQ b₂))).symm)).trans (map_add evn _ _) }
    have hψB_P : ∀ p : P, ψB ⟨ι p, B.algebraMap_mem p⟩ = MvPolynomial.eval (wseq n) p := fun p ↦
      (hwd _ (Polynomial.C p) ((hliftQ _).trans (Polynomial.aeval_C h p).symm)).trans
        (Polynomial.eval₂_C _ _)
    have hmem_h : h ∈ B := ⟨Polynomial.X, Polynomial.aeval_X h⟩
    have hψB_h : ψB ⟨h, hmem_h⟩ = β :=
      (hwd _ Polynomial.X ((hliftQ _).trans (Polynomial.aeval_X h).symm)).trans
        (Polynomial.eval₂_X _ _)
    have hψB_surj : Function.Surjective ψB := fun c ↦
      ⟨⟨ι (MvPolynomial.C c), B.algebraMap_mem _⟩,
        (hψB_P (MvPolynomial.C c)).trans (MvPolynomial.eval_C c)⟩
    have _ : (RingHom.ker ψB).IsMaximal := RingHom.ker_isMaximal_of_surjective ψB hψB_surj
    have _ : Algebra.IsIntegral B A := ⟨fun a ↦ by
      rcases (Algebra.IsIntegral.isIntegral (R := P) a) with ⟨Qa, hQam, hQae⟩
      refine ⟨Qa.map (algebraMap P B), hQam.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hQae⟩
    rcases Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker ψB)
        (show RingHom.ker (algebraMap B A) ≤ RingHom.ker ψB from fun b hb ↦ by
          rw [show b = 0 from Subtype.ext hb]
          exact map_zero ψB) with ⟨𝔪, h𝔪, hunder⟩
    rcases algHom_of_isMaximal K (A := A) 𝔪 with ⟨φ, hφker⟩
    have hext : ∀ b : B, φ b.1 = ψB b := by
      intro b
      let c := ψB b
      let b' : B := ⟨ι (MvPolynomial.C c), B.algebraMap_mem _⟩
      have hmem : b - b' ∈ RingHom.ker ψB := by
        change ψB (b - b') = 0
        rw [map_sub, hψB_P (MvPolynomial.C c), MvPolynomial.eval_C, sub_self]
      have hmemA : b.1 - ι (MvPolynomial.C c) ∈ 𝔪 := by
        have h1 : b - b' ∈ Ideal.comap (algebraMap B A) 𝔪 := hunder.symm ▸ hmem
        exact Ideal.mem_comap.mp h1
      have hφ0 : b.1 - ι (MvPolynomial.C c) ∈ RingHom.ker φ.toRingHom := by rwa [hφker]
      change φ (b.1 - ι (MvPolynomial.C c)) = 0 at hφ0
      have hιc : ι (MvPolynomial.C c) = algebraMap K A c := ι.commutes c
      rw [map_sub, hιc, φ.commutes] at hφ0
      exact sub_eq_zero.mp hφ0
    refine ⟨φ, fun j ↦ (hext ⟨ι (MvPolynomial.X j), B.algebraMap_mem (MvPolynomial.X j)⟩).trans
      ((hψB_P (MvPolynomial.X j)).trans (MvPolynomial.eval_X j)), ?_, ?_⟩
    · rwa [hext ⟨h, hmem_h⟩, hψB_h]
    · refine hg_ne_of_q₀ φ ?_
      rw [hext ⟨ι q₀, B.algebraMap_mem q₀⟩, hψB_P q₀]
      exact hvseq_q₀ (n + N₀)
  choose φseq hφ_coord hφ_h hφ_g using hex_lift
  let pA : Spec (.of A) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K A))
  let pP : Spec (.of P) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K P))
  let f : Spec (.of A) ⟶ Spec (.of P) := Spec.map (CommRingCat.ofHom ι.toRingHom)
  have hf : f ≫ pP = pA := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ι.comp_algebraMap
  have _ : IsIntegralHom f :=
    IsIntegralHom.SpecMap_iff.mpr (Algebra.isIntegral_def.mp
      (inferInstance : Algebra.IsIntegral P A))
  have _ : UniversallyClosed f := inferInstance
  have hprop : IsProperMap (fieldAnalytificationMap K f hf) :=
    (isTopUniversallyClosed_iff_isProperMap _).mp
      (universallyClosed_preserved_of_properSpace K pA pP f hf)
  let xseq : ℕ → FieldAnalytification K pA :=
    fun n ↦ (affineAnalytificationEquiv K A).symm (φseq n)
  let eP := affineSpaceAnalytificationHomeomorph K d
  have heP_apply : ∀ (x : FieldAnalytification K pA) (j : Fin d),
      eP (fieldAnalytificationMap K f hf x) j =
        affineAnalytificationEquiv K A x (ι (MvPolynomial.X j)) := fun x j ↦ by
    have happ : (f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of P)).inv.hom (MvPolynomial.X j)) =
        (Scheme.ΓSpecIso (.of A)).inv.hom (ι (MvPolynomial.X j)) :=
      (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ι.toRingHom))
        (MvPolynomial.X j)).symm
    exact (evalFieldSection_comp K x.1 f ⊤ ⊤ le_top le_top _).trans
      (congrArg (evalFieldSection K x.1 ⊤ le_top) happ)
  have hfx_eq : ∀ n, eP (fieldAnalytificationMap K f hf (xseq n)) = wseq n := fun n ↦
    funext fun j ↦ (heP_apply (xseq n) j).trans
      ((AlgHom.congr_fun ((affineAnalytificationEquiv K A).apply_symm_apply (φseq n)) _).trans
        (hφ_coord n j))
  have hfx₀_eq : eP (fieldAnalytificationMap K f hf x₀) = v₀ :=
    funext fun j ↦ heP_apply x₀ j
  let y₀ := fieldAnalytificationMap K f hf x₀
  have hfxtend : Tendsto (fun n ↦ fieldAnalytificationMap K f hf (xseq n)) atTop (𝓝 y₀) := by
    have h1 : Tendsto (fun n ↦ eP.symm (wseq n)) atTop (𝓝 (eP.symm v₀)) :=
      (eP.symm.continuous.tendsto v₀).comp hwtend
    rw [← hfx₀_eq, eP.symm_apply_apply] at h1
    exact h1.congr fun n ↦ by rw [← hfx_eq n, eP.symm_apply_apply]
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hftend_u : Tendsto (fieldAnalytificationMap K f hf) (Ultrafilter.map xseq 𝒰) (𝓝 y₀) := by
    change Tendsto (fieldAnalytificationMap K f hf ∘ xseq) (𝒰 : Filter ℕ) (𝓝 y₀)
    exact hfxtend.mono_left h𝒰le
  rcases (isProperMap_iff_ultrafilter.mp hprop).2 hftend_u with ⟨xstar, hfxstar, hxle⟩
  have hxtend : Tendsto xseq (𝒰 : Filter ℕ) (𝓝 xstar) := hxle
  let φstar : A →ₐ[K] K := affineAnalytificationEquiv K A xstar
  have hφstar_comp : φstar.comp ι = ψ₀ := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    have heq := congrFun (congrArg eP hfxstar) j
    rw [hfx₀_eq] at heq
    exact (heP_apply xstar j).symm.trans (heq.trans (MvPolynomial.aeval_X v₀ j).symm)
  have hnorm_cont : Continuous (fun x : FieldAnalytification K pA ↦
      ‖affineAnalytificationEquiv K A x h‖) := by
    have hind := affineAnalytification_isInducing K A
    have hev : Continuous (fun x : FieldAnalytification K pA ↦
        affineAnalytificationEquiv K A x h) :=
      (continuous_apply h).comp hind.continuous
    exact hev.norm
  have hnorm_tend : Tendsto (fun n ↦ ‖φseq n h‖) (𝒰 : Filter ℕ) (𝓝 ‖φstar h‖) := by
    refine ((hnorm_cont.tendsto xstar).comp hxtend).congr fun n ↦ ?_
    change ‖affineAnalytificationEquiv K A (xseq n) h‖ = ‖φseq n h‖
    rw [(affineAnalytificationEquiv K A).apply_symm_apply]
  have hstar_ge : δ ≤ ‖φstar h‖ :=
    ge_of_tendsto hnorm_tend (Eventually.of_forall fun n ↦ (hφ_h n).le)
  have hφstar_eq : φstar = φ₀ := by
    by_contra hne
    have h0 : φstar h = 0 := hothers_h φstar ⟨hφstar_comp, hne⟩
    rw [h0, norm_zero] at hstar_ge
    exact not_lt_of_ge hstar_ge hδ_pos
  have hxstar_eq : xstar = x₀ := (affineAnalytificationEquiv K A).injective hφstar_eq
  rw [hxstar_eq] at hxtend
  rcases Filter.nonempty_of_mem (Filter.mem_map.mp (hxtend (hO.mem_nhds hx₀O))) with ⟨n, hn⟩
  refine ⟨xseq n, hn, ?_⟩
  change affineAnalytificationEquiv K A (xseq n) g ≠ 0
  rw [(affineAnalytificationEquiv K A).apply_symm_apply]
  exact hφ_g n

private lemma isClosed_eq_finite_iUnion_irreducible {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (C : Set α) (hC : IsClosed C) :
    ∃ L : List (Set α), (∀ Z ∈ L, IsClosed Z ∧ IsIrreducible Z) ∧
      C = ⋃ Z ∈ L, Z := by
  rcases TopologicalSpace.NoetherianSpace.exists_finset_irreducible ⟨C, hC⟩ with ⟨S, hSirr, hSeq⟩
  refine ⟨S.toList.map fun k : TopologicalSpace.Closeds α ↦ (k : Set α), ?_, ?_⟩
  · intro Z hZ
    rcases List.mem_map.mp hZ with ⟨k, hk, rfl⟩
    exact ⟨k.2, hSirr ⟨k, Finset.mem_toList.mp hk⟩⟩
  · ext x
    have hx : x ∈ C ↔ x ∈ (S.sup id : TopologicalSpace.Closeds α) := by
      rw [← hSeq]
      rfl
    rw [hx]
    change x ∈ ((S.sup id : TopologicalSpace.Closeds α) : Set α) ↔ _
    rw [TopologicalSpace.Closeds.coe_finset_sup, Finset.sup_eq_iSup]
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, List.mem_map, Finset.mem_toList,
      exists_prop]
    exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨(k : Set α), ⟨k, hk, rfl⟩, hxk⟩,
      fun ⟨_, ⟨k, hk, rfl⟩, hxk⟩ ↦ ⟨k, hk, hxk⟩⟩

private lemma isConstructible_decomp {α : Type*} [TopologicalSpace α]
    {F : Set α} (hF : IsConstructible F) :
    ∃ L : List (Set α × Set α),
      (∀ p ∈ L, IsOpen p.1 ∧ IsClosed p.2) ∧
      F = ⋃ p ∈ L, p.1 ∩ p.2 := by
  let good : Set (Set α) := {s | ∃ L : List (Set α × Set α),
    (∀ p ∈ L, IsOpen p.1 ∧ IsClosed p.2) ∧ s = ⋃ p ∈ L, p.1 ∩ p.2}
  have hbot : (∅ : Set α) ∈ good :=
    ⟨[], fun _ h ↦ absurd h List.not_mem_nil, by simp⟩
  have hsup : ∀ s₁ ∈ good, ∀ s₂ ∈ good, s₁ ∪ s₂ ∈ good := by
    rintro s₁ ⟨L₁, hL₁, rfl⟩ s₂ ⟨L₂, hL₂, rfl⟩
    refine ⟨L₁ ++ L₂, fun p hp ↦ (List.mem_append.mp hp).elim (hL₁ p) (hL₂ p), ?_⟩
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, exists_prop]
    exact ⟨fun h ↦ h.elim (fun ⟨p, hp, hx⟩ ↦ ⟨p, Or.inl hp, hx⟩)
        (fun ⟨p, hp, hx⟩ ↦ ⟨p, Or.inr hp, hx⟩),
      fun ⟨p, hp, hx⟩ ↦ hp.elim (fun h1 ↦ Or.inl ⟨p, h1, hx⟩)
        (fun h2 ↦ Or.inr ⟨p, h2, hx⟩)⟩
  have hinf : ∀ s₁ ∈ good, ∀ s₂ ∈ good, s₁ ∩ s₂ ∈ good := by
    rintro s₁ ⟨L₁, hL₁, rfl⟩ s₂ ⟨L₂, hL₂, rfl⟩
    let L := L₁.flatMap fun p₁ ↦ L₂.map fun p₂ ↦ (p₁.1 ∩ p₂.1, p₁.2 ∩ p₂.2)
    refine ⟨L, ?_, ?_⟩
    · intro p hp
      simp only [L, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      exact ⟨(hL₁ p₁ hp₁).1.inter (hL₂ p₂ hp₂).1, (hL₁ p₁ hp₁).2.inter (hL₂ p₂ hp₂).2⟩
    · ext x
      simp only [L, Set.mem_inter_iff, Set.mem_iUnion, List.mem_flatMap, List.mem_map, exists_prop]
      constructor
      · rintro ⟨⟨p₁, hp₁, hx1, hx2⟩, ⟨p₂, hp₂, hy1, hy2⟩⟩
        exact ⟨(p₁.1 ∩ p₂.1, p₁.2 ∩ p₂.2), ⟨p₁, hp₁, p₂, hp₂, rfl⟩, ⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩
      · rintro ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, ⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩
        exact ⟨⟨p₁, hp₁, hx1, hx2⟩, ⟨p₂, hp₂, hy1, hy2⟩⟩
  have hcompl : ∀ s ∈ good, sᶜ ∈ good := by
    rintro s ⟨L, hL, rfl⟩
    induction L with
    | nil =>
      refine ⟨[(Set.univ, Set.univ)], fun p hp ↦ ?_, by simp⟩
      rw [List.mem_singleton.mp hp]
      exact ⟨isOpen_univ, isClosed_univ⟩
    | cons p ps ih =>
      have hp : IsOpen p.1 ∧ IsClosed p.2 := hL p List.mem_cons_self
      have hps : ∀ q ∈ ps, IsOpen q.1 ∧ IsClosed q.2 :=
        fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
      have hp_compl : (p.1 ∩ p.2)ᶜ ∈ good := by
        refine ⟨[(Set.univ, p.1ᶜ), (p.2ᶜ, Set.univ)], ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨isOpen_univ, hp.1.isClosed_compl⟩
          · rw [List.mem_singleton.mp hq']
            exact ⟨hp.2.isOpen_compl, isClosed_univ⟩
        · ext x
          constructor
          · intro hx
            by_cases h1 : x ∈ p.1
            · exact Set.mem_iUnion₂.mpr ⟨(p.2ᶜ, Set.univ),
                List.mem_cons_of_mem _ (List.mem_singleton_self _),
                fun h2 ↦ hx ⟨h1, h2⟩, trivial⟩
            · exact Set.mem_iUnion₂.mpr ⟨(Set.univ, p.1ᶜ), List.mem_cons_self, trivial, h1⟩
          · rintro hx ⟨h1, h2⟩
            rcases Set.mem_iUnion₂.mp hx with ⟨q, hq, hq1, hq2⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hq2 h1
            · rw [List.mem_singleton.mp hq'] at hq1
              exact hq1 h2
      have hEq : (⋃ q ∈ p :: ps, q.1 ∩ q.2)ᶜ = (p.1 ∩ p.2)ᶜ ∩ (⋃ q ∈ ps, q.1 ∩ q.2)ᶜ := by
        ext x
        simp
      rw [hEq]
      exact hinf _ hp_compl _ (ih hps)
  let Bsub : BooleanSubalgebra (Set α) :=
    { toSublattice :=
        { carrier := good
          supClosed' := fun _ ha _ hb ↦ hsup _ ha _ hb
          infClosed' := fun _ ha _ hb ↦ hinf _ ha _ hb }
      compl_mem' := fun ha ↦ hcompl _ ha
      bot_mem' := hbot }
  have hle : BooleanSubalgebra.closure {s : Set α | IsOpen s ∧ IsRetrocompact s} ≤ Bsub :=
    BooleanSubalgebra.closure_le.mpr fun s hs ↦
      ⟨[(s, Set.univ)], fun p hp ↦ by
        rw [List.mem_singleton.mp hp]; exact ⟨hs.1, isClosed_univ⟩, by simp⟩
  exact hle hF

private lemma isConstructible_decomp_irred {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] {F : Set α} (hF : IsConstructible F) :
    ∃ L : List (Set α × Set α),
      (∀ p ∈ L, IsOpen p.1 ∧ IsClosed p.2 ∧ IsIrreducible p.2 ∧ (p.1 ∩ p.2).Nonempty) ∧
      F = ⋃ p ∈ L, p.1 ∩ p.2 := by
  rcases isConstructible_decomp hF with ⟨L₀, hL₀, rfl⟩
  have hex_irr : ∀ p : Set α × Set α, ∃ irs : List (Set α),
      IsClosed p.2 → (∀ Z ∈ irs, IsClosed Z ∧ IsIrreducible Z) ∧ p.2 = ⋃ Z ∈ irs, Z := fun p ↦ by
    by_cases hp : IsClosed p.2
    · rcases isClosed_eq_finite_iUnion_irreducible p.2 hp with ⟨irs, h1, h2⟩
      exact ⟨irs, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨[], fun h ↦ absurd h hp⟩
  choose irreds hirreds using hex_irr
  let L₁ : List (Set α × Set α) :=
    L₀.flatMap fun p ↦ (irreds p).map fun Z ↦ (p.1, Z)
  let decNe : ∀ q : Set α × Set α, Decidable (q.1 ∩ q.2).Nonempty :=
    fun _ ↦ Classical.propDecidable _
  let L₂ : List (Set α × Set α) :=
    L₁.flatMap fun q ↦ @dite _ (q.1 ∩ q.2).Nonempty (decNe q) (fun _ ↦ [q]) (fun _ ↦ [])
  have hmem_L₂ : ∀ q, q ∈ L₂ ↔ q ∈ L₁ ∧ (q.1 ∩ q.2).Nonempty := by
    intro q
    simp only [L₂, List.mem_flatMap]
    constructor
    · rintro ⟨q', hq', hm⟩
      by_cases hne : (q'.1 ∩ q'.2).Nonempty
      · rw [dif_pos hne, List.mem_singleton] at hm
        exact hm ▸ ⟨hq', hne⟩
      · rw [dif_neg hne] at hm
        exact absurd hm List.not_mem_nil
    · rintro ⟨hq, hne⟩
      exact ⟨q, hq, by rw [dif_pos hne]; exact List.mem_singleton_self q⟩
  refine ⟨L₂, ?_, ?_⟩
  · intro q hq
    rcases (hmem_L₂ q).mp hq with ⟨hq1, hne⟩
    simp only [L₁, List.mem_flatMap, List.mem_map] at hq1
    rcases hq1 with ⟨p, hp, Z, hZ, rfl⟩
    have hZprop : IsClosed Z ∧ IsIrreducible Z := (hirreds p (hL₀ p hp).2).1 Z hZ
    exact ⟨(hL₀ p hp).1, hZprop.1, hZprop.2, hne⟩
  · ext x
    simp only [Set.mem_iUnion, hmem_L₂, L₁, List.mem_flatMap, List.mem_map, exists_prop]
    constructor
    · rintro ⟨p, hp, hx1, hx2⟩
      have heq := (hirreds p (hL₀ p hp).2).2
      rw [heq, Set.mem_iUnion₂] at hx2
      rcases hx2 with ⟨Z, hZ, hxZ⟩
      exact ⟨(p.1, Z), ⟨⟨p, hp, Z, hZ, rfl⟩, ⟨x, hx1, hxZ⟩⟩, hx1, hxZ⟩
    · rintro ⟨_, ⟨⟨p, hp, Z, hZ, rfl⟩, _⟩, hx1, hxZ⟩
      have heq := (hirreds p (hL₀ p hp).2).2
      exact ⟨p, hp, hx1, heq ▸ Set.mem_iUnion₂.mpr ⟨Z, hZ, hxZ⟩⟩

private lemma affine_closedPoints_mem_of_dense_open (K : Type) [NontriviallyNormedField K]
    [ProperSpace K] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {F O Z : Set (Spec (.of A))} (hO : IsOpen O) (hZ : IsClosed Z) (hZirr : IsIrreducible Z)
    (hOZ : (O ∩ Z).Nonempty) (hsub : O ∩ Z ⊆ F)
    (hFan : IsClosed (toZariski K (Spec.map (CommRingCat.ofHom (algebraMap K A))) ⁻¹' F)) :
    ∀ x : FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K A))),
      toZariski K (Spec.map (CommRingCat.ofHom (algebraMap K A))) x ∈ Z →
      toZariski K (Spec.map (CommRingCat.ofHom (algebraMap K A))) x ∈ F := by
  let pA : Spec (.of A) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K A))
  rcases (PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal Z).mp hZ with ⟨I, hIrad, rfl⟩
  have hIprime : I.IsPrime := by
    rwa [← PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical I hIrad]
  let _ : I.IsPrime := hIprime
  let B := A ⧸ I
  have _ : Algebra.FiniteType K B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  let pB : Spec (.of B) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K B))
  let ι : Spec (.of B) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hι : ι ≫ pA = pB := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let OB : Set (Spec (.of B)) := ι.base ⁻¹' O
  have hOB_open : IsOpen OB := hO.preimage ι.continuous
  have hOB_ne : OB.Nonempty := by
    rcases hOZ with ⟨q, hqO, hqZ⟩
    have hqI : I ≤ (q : PrimeSpectrum A).asIdeal := hqZ
    have _ : (q : PrimeSpectrum A).asIdeal.IsPrime := (q : PrimeSpectrum A).isPrime
    let qB : PrimeSpectrum B :=
      ⟨Ideal.map (Ideal.Quotient.mk I) (q : PrimeSpectrum A).asIdeal,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rwa [Ideal.mk_ker])⟩
    have hιqB : ι.base qB = q := PrimeSpectrum.ext (Ideal.ext fun a ↦ by
      change Ideal.Quotient.mk I a ∈ Ideal.map (Ideal.Quotient.mk I) (q : PrimeSpectrum A).asIdeal
        ↔ a ∈ (q : PrimeSpectrum A).asIdeal
      constructor
      · intro hm
        rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hm with
          ⟨a', ha', heq⟩
        have hsub' : a - a' ∈ I := Ideal.Quotient.eq.mp heq.symm
        exact (show a = a' + (a - a') by ring) ▸
          (q : PrimeSpectrum A).asIdeal.add_mem ha' (hqI hsub')
      · exact fun ha ↦ Ideal.mem_map_of_mem _ ha)
    exact ⟨qB, by change ι.base qB ∈ O; rwa [hιqB]⟩
  have hbot_mem : (⊥ : PrimeSpectrum B) ∈ OB := by
    rcases hOB_ne with ⟨qB, hqB⟩
    have hspec : (⊥ : PrimeSpectrum B) ⤳ (qB : PrimeSpectrum B) :=
      (PrimeSpectrum.le_iff_specializes ⊥ (qB : PrimeSpectrum B)).mp bot_le
    exact hspec.mem_open hOB_open hqB
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := B))
      (U := ⟨OB, hOB_open⟩) hbot_mem with ⟨_, ⟨g, rfl⟩, hbot_g, hg_sub⟩
  have hg_ne : g ≠ 0 := by
    intro h0
    have : g ∉ (⊥ : PrimeSpectrum B).asIdeal := hbot_g
    exact this (h0 ▸ Ideal.zero_mem _)
  have hdense := affineDomain_basicOpen_dense K (A := B) hg_ne
  let FB_an : Set (FieldAnalytification K pB) :=
    fieldAnalytificationMap K ι hι ⁻¹' (toZariski K pA ⁻¹' F)
  have hFB_cl : IsClosed FB_an := hFan.preimage (fieldAnalytificationMap_continuous K ι hι)
  have hsub_an : {y : FieldAnalytification K pB |
      affineAnalytificationEquiv K B y g ≠ 0} ⊆ FB_an := by
    intro y hy
    change ι.base (toZariski K pB y) ∈ F
    refine hsub ⟨hg_sub ?_, ?_⟩
    · change g ∉ (toZariski K pB y).asIdeal
      let φ := affineAnalytificationEquiv K B y
      have hy_eq : y = (affineAnalytificationEquiv K B).symm φ :=
        ((affineAnalytificationEquiv K B).symm_apply_apply y).symm
      rw [hy_eq]
      change φ g ≠ 0
      exact hy
    · intro a ha
      change Ideal.Quotient.mk I a ∈ (toZariski K pB y).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact Ideal.zero_mem _
  have huniv : FB_an = Set.univ :=
    Set.eq_univ_of_subset (hFB_cl.closure_subset_iff.mpr hsub_an) hdense.closure_eq
  intro x hxZ
  have hI_le : I ≤ (toZariski K pA x).asIdeal := hxZ
  let φA : A →ₐ[K] K := affineAnalytificationEquiv K A x
  have hφA_I : ∀ a ∈ I, φA a = 0 := by
    intro a ha
    have hx_eq : x = (affineAnalytificationEquiv K A).symm φA :=
      ((affineAnalytificationEquiv K A).symm_apply_apply x).symm
    have hmem : a ∈ (toZariski K pA ((affineAnalytificationEquiv K A).symm φA)).asIdeal :=
      hx_eq ▸ hI_le ha
    exact hmem
  let φB : B →ₐ[K] K := Ideal.Quotient.liftₐ I φA hφA_I
  let y : FieldAnalytification K pB := (affineAnalytificationEquiv K B).symm φB
  have hιy : fieldAnalytificationMap K ι hι y = x := by
    apply toZariski_injective K pA
    change ι.base (toZariski K pB y) = toZariski K pA x
    have hx_eq : x = (affineAnalytificationEquiv K A).symm φA :=
      ((affineAnalytificationEquiv K A).symm_apply_apply x).symm
    rw [hx_eq]
    exact PrimeSpectrum.ext (Ideal.ext fun _ ↦ Iff.rfl)
  have hyFB : y ∈ FB_an := huniv.symm ▸ Set.mem_univ y
  change x ∈ toZariski K pA ⁻¹' F
  rw [← hιy]
  exact hyFB

/-- SGA 1, Expose XII, Corollary 2.3: for any scheme `X` locally of finite type over a locally
compact algebraically closed nontrivially normed field `K`, a locally constructible subset `E` of
`X` is Zariski-closed if and only if its preimage in `X(K)` is closed for the `K`-analytic
topology. -/
theorem isClosed_iff_analytification_isClosed_of_isLocallyConstructible (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX]
    {E : Set X} (hE : IsLocallyConstructible E) :
    IsClosed E ↔ IsClosed (toZariski K pX ⁻¹' E) := by
  refine ⟨fun hcl ↦ hcl.preimage (toZariski_continuous K pX), fun hEan ↦ ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hzE
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show z ∈ (⊤ : X.Opens) from trivial) with ⟨U, hU, hzU, _⟩
  have hUaff : IsAffineOpen U := hU
  let A := Γ(X, U)
  let _ : Algebra K A :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appLE ⊤ U le_top).hom.toAlgebra
  have _ : Algebra.FiniteType K A := affineOpen_algebra_finiteType K pX hUaff
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let pA : Spec (.of A) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K A))
  have hjU : hUaff.fromSpec ≫ pX = pA := by
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec pX
      (isAffineOpen_top (Spec (.of K))) hUaff le_top
    have htop : (isAffineOpen_top (Spec (.of K))).fromSpec =
        Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    have h2 : pA = Spec.map (pX.appLE ⊤ U le_top) ≫
        (isAffineOpen_top (Spec (.of K))).fromSpec := by
      change Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appLE ⊤ U le_top) = _
      rw [Spec.map_comp, htop]
    rw [h2, h1]
  let F : Set (Spec (.of A)) := hUaff.fromSpec.base ⁻¹' E
  have hF_lc : IsLocallyConstructible F :=
    hE.preimage_of_isOpenEmbedding hUaff.fromSpec.isOpenEmbedding
  have hF_c : IsConstructible F := hF_lc.isConstructible
  have hFan : IsClosed (toZariski K pA ⁻¹' F) :=
    hEan.preimage (fieldAnalytificationMap_continuous K hUaff.fromSpec hjU)
  have _ : TopologicalSpace.NoetherianSpace (Spec (.of A)) :=
    (inferInstance : TopologicalSpace.NoetherianSpace (PrimeSpectrum A))
  have hF_cl : IsClosed F := by
    rw [← closure_subset_iff_isClosed]
    rcases isConstructible_decomp_irred hF_c with ⟨L, hL, hFeq⟩
    intro q hqcl
    have hq_in : ∃ p ∈ L, q ∈ p.2 := by
      have hsub_cl : F ⊆ ⋃ p ∈ L, p.2 := by
        rw [hFeq]
        exact Set.iUnion₂_mono fun p _ ↦ Set.inter_subset_right
      have hcl_union : IsClosed (⋃ p ∈ L, p.2) := by
        let _ : DecidableEq (Set (Spec (.of A)) × Set (Spec (.of A))) :=
          fun _ _ ↦ Classical.propDecidable _
        have hfin : (⋃ p ∈ L, p.2) = ⋃ p ∈ L.toFinset, p.2 := by
          ext w
          simp
        rw [hfin]
        exact isClosed_biUnion_finset fun p hp ↦ (hL p (List.mem_toFinset.mp hp)).2.1
      have hmem := (closure_minimal hsub_cl hcl_union) hqcl
      simpa only [Set.mem_iUnion, exists_prop] using hmem
    rcases hq_in with ⟨p, hpL, hqp2⟩
    have hp := hL p hpL
    have hall_closed : ∀ x : FieldAnalytification K pA,
        toZariski K pA x ∈ p.2 → toZariski K pA x ∈ F :=
      affine_closedPoints_mem_of_dense_open K hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
        (fun w hw ↦ hFeq ▸ Set.mem_iUnion₂.mpr ⟨p, hpL, hw⟩) hFan
    by_contra hqnot
    let Zq : Set (Spec (.of A)) := closure ({q} : Set (Spec (.of A)))
    have hZq_sub : Zq ⊆ p.2 := closure_minimal (Set.singleton_subset_iff.mpr hqp2) hp.2.1
    have hZq_c : IsConstructible Zq := by
      have hZc_open : IsOpen Zqᶜ := isClosed_closure.isOpen_compl
      have hc := (IsRetrocompact.isConstructible hZc_open
        fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _).compl
      rwa [compl_compl] at hc
    have hdiff_c : IsConstructible (Zq ∩ Fᶜ) := BooleanSubalgebra.inf_mem hZq_c hF_c.compl
    rcases isConstructible_decomp_irred hdiff_c with ⟨M, hM, hMeq⟩
    have hqM : q ∈ ⋃ r ∈ M, r.1 ∩ r.2 := hMeq ▸ ⟨subset_closure rfl, hqnot⟩
    have hqM' : ∃ r ∈ M, q ∈ r.1 ∩ r.2 := by simpa only [Set.mem_iUnion, exists_prop] using hqM
    rcases hqM' with ⟨r, hrM, _⟩
    have hr := hM r hrM
    rcases (PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal r.2).mp hr.2.1 with
      ⟨J, hJrad, hr2_eq⟩
    have hJprime : J.IsPrime := by
      rw [← PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical J hJrad, ← hr2_eq]
      exact hr.2.2.1
    let _ : J.IsPrime := hJprime
    let C := A ⧸ J
    have _ : Algebra.FiniteType K C :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K J) Ideal.Quotient.mk_surjective
    let pC : Spec (.of C) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K C))
    let ιC : Spec (.of C) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    have hιC : ιC ≫ pA = pC := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hOC_ne : (ιC.base ⁻¹' r.1).Nonempty := by
      rcases hr.2.2.2 with ⟨w, hw1, hw2⟩
      have hwJ : J ≤ (w : PrimeSpectrum A).asIdeal := by rw [hr2_eq] at hw2; exact hw2
      have _ : (w : PrimeSpectrum A).asIdeal.IsPrime := (w : PrimeSpectrum A).isPrime
      let wC : PrimeSpectrum C :=
        ⟨Ideal.map (Ideal.Quotient.mk J) (w : PrimeSpectrum A).asIdeal,
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩
      have hιw : ιC.base wC = w := PrimeSpectrum.ext (Ideal.ext fun a ↦ by
        change Ideal.Quotient.mk J a ∈ Ideal.map (Ideal.Quotient.mk J) (w : PrimeSpectrum A).asIdeal
          ↔ a ∈ (w : PrimeSpectrum A).asIdeal
        refine ⟨fun hm ↦ ?_, fun ha ↦ Ideal.mem_map_of_mem _ ha⟩
        rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hm with
          ⟨a', ha', heq⟩
        exact (show a = a' + (a - a') by ring) ▸
          (w : PrimeSpectrum A).asIdeal.add_mem ha' (hwJ (Ideal.Quotient.eq.mp heq.symm)))
      exact ⟨wC, by change ιC.base wC ∈ r.1; rwa [hιw]⟩
    have hOC_open : IsOpen (ιC.base ⁻¹' r.1) := hr.1.preimage ιC.continuous
    have hbotC : (⊥ : PrimeSpectrum C) ∈ ιC.base ⁻¹' r.1 := by
      rcases hOC_ne with ⟨wC, hwC⟩
      exact ((PrimeSpectrum.le_iff_specializes ⊥ (wC : PrimeSpectrum C)).mp bot_le).mem_open
        hOC_open hwC
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := C))
        (U := ⟨ιC.base ⁻¹' r.1, hOC_open⟩) hbotC with ⟨_, ⟨gC, rfl⟩, hbot_gC, hgC_sub⟩
    have hgC_ne : gC ≠ 0 := fun h0 ↦ hbot_gC (h0 ▸ Ideal.zero_mem _)
    have _ : Nontrivial C := ⟨⟨0, 1, fun h01 ↦ hJprime.ne_top
      (Ideal.eq_top_of_isUnit_mem J (by
        have h := Ideal.Quotient.eq.mp h01.symm
        rwa [sub_zero] at h) isUnit_one)⟩⟩
    rcases Ideal.exists_maximal C with ⟨𝔪C, h𝔪C⟩
    rcases algHom_of_isMaximal K (A := C) 𝔪C with ⟨φC₀, _⟩
    let y₀ : FieldAnalytification K pC := (affineAnalytificationEquiv K C).symm φC₀
    have hdenseC := affineDomain_basicOpen_dense K (A := C) hgC_ne
    rcases mem_closure_iff.mp (hdenseC y₀) Set.univ isOpen_univ trivial with ⟨y, _, hyg⟩
    have hyr1 : toZariski K pC y ∈ ιC.base ⁻¹' r.1 := by
      refine hgC_sub ?_
      change gC ∉ (toZariski K pC y).asIdeal
      let φy := affineAnalytificationEquiv K C y
      have hy_eq : y = (affineAnalytificationEquiv K C).symm φy :=
        ((affineAnalytificationEquiv K C).symm_apply_apply y).symm
      rw [hy_eq]
      exact hyg
    let x := fieldAnalytificationMap K ιC hιC y
    have hxr2 : toZariski K pA x ∈ r.2 := by
      rw [hr2_eq]
      intro a ha
      change Ideal.Quotient.mk J a ∈ (toZariski K pC y).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact Ideal.zero_mem _
    have hx_diff : toZariski K pA x ∈ Zq ∩ Fᶜ :=
      hMeq ▸ Set.mem_iUnion₂.mpr ⟨r, hrM, hyr1, hxr2⟩
    exact hx_diff.2 (hall_closed x (hZq_sub hx_diff.1))
  have hzR : z ∈ Set.range hUaff.fromSpec.base := by
    change z ∈ hUaff.fromSpec.opensRange
    rwa [hUaff.opensRange_fromSpec]
  rcases hzR with ⟨qz, rfl⟩
  refine ⟨hUaff.fromSpec.base '' Fᶜ, ?_,
    hUaff.fromSpec.isOpenEmbedding.isOpenMap _ hF_cl.isOpen_compl,
    ⟨qz, hzE, rfl⟩⟩
  rintro _ ⟨q', hq', rfl⟩ hmem
  exact hq' hmem

private lemma isLocallyConstructible_of_isClosed_lft (K : Type) [Field K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX]
    {Z : Set X} (hZ : IsClosed Z) :
    IsLocallyConstructible Z := by
  intro z
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show z ∈ (⊤ : X.Opens) from trivial) with ⟨U, hU, hzU, _⟩
  have hUaff : IsAffineOpen U := hU
  let _ : Algebra K Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appLE ⊤ U le_top).hom.toAlgebra
  have _ : Algebra.FiniteType K Γ(X, U) := affineOpen_algebra_finiteType K pX hUaff
  have _ : IsNoetherianRing Γ(X, U) := Algebra.FiniteType.isNoetherianRing K Γ(X, U)
  have hnoeth : TopologicalSpace.NoetherianSpace U := by
    let e := (@Topology.IsEmbedding.toHomeomorph _ _ _ _ _
      hUaff.fromSpec.isOpenEmbedding.isEmbedding)
    have hrng : Set.range hUaff.fromSpec.base = (U : Set X) := by
      change (hUaff.fromSpec.opensRange : Set X) = (U : Set X)
      rw [hUaff.opensRange_fromSpec]
    have _ : TopologicalSpace.NoetherianSpace (Spec Γ(X, U)) :=
      (inferInstance : TopologicalSpace.NoetherianSpace (PrimeSpectrum Γ(X, U)))
    exact (e.trans (Homeomorph.setCongr hrng)).symm.isInducing.noetherianSpace
  refine ⟨(U : Set X), U.2.mem_nhds hzU, U.2, ?_⟩
  let W : Set U := (Subtype.val : U → X) ⁻¹' Zᶜ
  have hWopen : IsOpen W := hZ.isOpen_compl.preimage continuous_subtype_val
  have hWretro : IsRetrocompact W := fun _ _ _ ↦
    @TopologicalSpace.NoetherianSpace.isCompact U _ hnoeth _
  have hWc : IsConstructible W := hWretro.isConstructible hWopen
  have hcompl : Wᶜ = (Subtype.val : U → X) ⁻¹' Z := by
    ext u; exact Classical.not_not
  exact hcompl ▸ hWc.compl

private lemma locallyOfFinitePresentation_of_lft (K : Type) [Field K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    LocallyOfFiniteType f ∧ LocallyOfFinitePresentation f := by
  have hlft : LocallyOfFiniteType f := by
    refine (HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)).mpr fun U V hle ↦ ?_
    have hcomp_ft : RingHom.FiniteType
        ((f.appLE U.1 V.1 hle).hom.comp (pY.appLE ⊤ U.1 le_top).hom) := by
      have h1 : pY.appLE ⊤ U.1 le_top ≫ f.appLE U.1 V.1 hle = pX.appLE ⊤ V.1 le_top := by
        have hc := Scheme.Hom.appLE_comp_appLE f pY ⊤ U.1 V.1 le_top hle
        rwa [hf] at hc
      change RingHom.FiniteType (pY.appLE ⊤ U.1 le_top ≫ f.appLE U.1 V.1 hle).hom
      rw [h1]
      exact (HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)).mp inferInstance
        ⟨⊤, isAffineOpen_top _⟩ V le_top
    exact RingHom.FiniteType.of_comp_finiteType hcomp_ft
  have _ : LocallyOfFiniteType f := hlft
  have hlfp : LocallyOfFinitePresentation f := by
    refine (HasRingHomProperty.iff_appLE (P := @LocallyOfFinitePresentation)).mpr
      fun U V hle ↦ ?_
    have hft : RingHom.FiniteType (f.appLE U.1 V.1 hle).hom :=
      (HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)).mp hlft U V hle
    let _ : Algebra K Γ(Y, U.1) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ pY.appLE ⊤ U.1 le_top).hom.toAlgebra
    have _ : Algebra.FiniteType K Γ(Y, U.1) := affineOpen_algebra_finiteType K pY U.2
    have _ : IsNoetherianRing Γ(Y, U.1) := Algebra.FiniteType.isNoetherianRing K Γ(Y, U.1)
    let _ : Algebra Γ(Y, U.1) Γ(X, V.1) := (f.appLE U.1 V.1 hle).hom.toAlgebra
    have _ : Algebra.FiniteType Γ(Y, U.1) Γ(X, V.1) := hft
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨hlft, hlfp⟩

private lemma isClosedMap_of_fieldAnalytification_isClosedMap (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f]
    (hcl : IsClosedMap (fieldAnalytificationMap K f hf)) :
    IsClosedMap f.base := by
  rcases locallyOfFinitePresentation_of_lft K pX pY f hf with ⟨_, hlfp⟩
  intro Z hZ
  have hZ_lc : IsLocallyConstructible Z := isLocallyConstructible_of_isClosed_lft K pX hZ
  have himg_lc : IsLocallyConstructible (f.base '' Z) :=
    f.isLocallyConstructible_image hZ_lc
  refine (isClosed_iff_analytification_isClosed_of_isLocallyConstructible K pY himg_lc).mpr ?_
  have hpre_eq : toZariski K pY ⁻¹' (f.base '' Z) =
      fieldAnalytificationMap K f hf '' (toZariski K pX ⁻¹' Z) := by
    ext y
    constructor
    · rintro ⟨z, hzZ, hfzy⟩
      let W : Set X := Z ∩ f.base ⁻¹' {toZariski K pY y}
      have hW_cl : IsClosed W :=
        hZ.inter ((toZariski_isClosed_singleton K pY y).preimage f.continuous)
      rcases exists_closedPoint_mem_of_isClosed K pX hW_cl ⟨z, hzZ, hfzy⟩ with ⟨x, hxZ, hfx⟩
      exact ⟨x, hxZ, toZariski_injective K pY hfx⟩
    · rintro ⟨x, hxZ, rfl⟩
      exact ⟨toZariski K pX x, hxZ, rfl⟩
  rw [hpre_eq]
  exact hcl _ (hZ.preimage (toZariski_continuous K pX))

private lemma mvPoly_coeffs_finset {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {k : ℕ} (P : MvPolynomial (Fin k) S) :
    ∀ S₀ : Subalgebra R S, (∀ e ∈ P.support, P.coeff e ∈ S₀) →
      ∃ P₀ : MvPolynomial (Fin k) S₀, MvPolynomial.map S₀.val.toRingHom P₀ = P := by
  intro S₀ hmem
  let _ : DecidableEq (Fin k →₀ ℕ) := fun _ _ ↦ Classical.propDecidable _
  let P₀ : MvPolynomial (Fin k) S₀ :=
    ∑ e ∈ P.support.attach, MvPolynomial.monomial e.1 ⟨P.coeff e.1, hmem e.1 e.2⟩
  refine ⟨P₀, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Subalgebra.coe_val]
  rw [Finset.sum_attach P.support (fun e ↦ MvPolynomial.monomial e (P.coeff e))]
  exact P.support_sum_monomial_coeff

private lemma tensor_mvPoly_quot_surj {R A S : Type} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] {k : ℕ}
    (π : MvPolynomial (Fin k) R →ₐ[R] A) (hπ : Function.Surjective π)
    (G : Finset (MvPolynomial (Fin k) R))
    (hG : Ideal.span (G : Set (MvPolynomial (Fin k) R)) = RingHom.ker π.toRingHom) :
    let ψS : MvPolynomial (Fin k) S →+* TensorProduct R A S :=
      MvPolynomial.eval₂Hom
        (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := S)).toRingHom
        (fun j ↦ TensorProduct.tmul R (π (MvPolynomial.X j)) 1)
    Function.Surjective ψS ∧
      RingHom.ker ψS =
        Ideal.span ((@Finset.image _ _ (fun _ _ ↦ Classical.propDecidable _)
          (MvPolynomial.map (algebraMap R S)) G) : Set (MvPolynomial (Fin k) S)) := by
  let _ : DecidableEq (MvPolynomial (Fin k) S) := fun _ _ ↦ Classical.propDecidable _
  let ψS : MvPolynomial (Fin k) S →+* TensorProduct R A S :=
    MvPolynomial.eval₂Hom
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := S)).toRingHom
      (fun j ↦ TensorProduct.tmul R (π (MvPolynomial.X j)) 1)
  let IG : Ideal (MvPolynomial (Fin k) S) :=
    Ideal.span ((G.image (MvPolynomial.map (algebraMap R S))) : Set (MvPolynomial (Fin k) S))
  have hψS_map : ∀ Q : MvPolynomial (Fin k) R,
      ψS (MvPolynomial.map (algebraMap R S) Q) = TensorProduct.tmul R (π Q) 1 := by
    intro Q
    change MvPolynomial.eval₂ _ _ (MvPolynomial.map (algebraMap R S) Q) = _
    rw [MvPolynomial.eval₂_map]
    have hhom : MvPolynomial.eval₂Hom
        ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := S)).toRingHom.comp
          (algebraMap R S))
        (fun j ↦ TensorProduct.tmul R (π (MvPolynomial.X j)) 1) =
        (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := S)).comp π.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [MvPolynomial.eval₂Hom_C]
        change TensorProduct.tmul R (1 : A) (algebraMap R S r) =
          TensorProduct.tmul R (π (algebraMap R _ r)) (1 : S)
        rw [π.commutes]
        exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := R) (A := A) (B := S) r).symm
      · intro j
        simp
    exact RingHom.congr_fun hhom Q
  have hIG_le : IG ≤ RingHom.ker ψS := by
    rw [Ideal.span_le]
    intro P hP
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hP) with ⟨g, hgG, rfl⟩
    change ψS (MvPolynomial.map (algebraMap R S) g) = 0
    rw [hψS_map]
    have hg0 : g ∈ RingHom.ker π.toRingHom := hG ▸ Ideal.subset_span (Finset.mem_coe.mpr hgG)
    change π g = 0 at hg0
    rw [hg0, TensorProduct.zero_tmul]
  have hsurj : Function.Surjective ψS := by
    intro u
    refine TensorProduct.induction_on u ⟨0, map_zero ψS⟩ ?_ ?_
    · intro a s
      rcases hπ a with ⟨Q, rfl⟩
      refine ⟨MvPolynomial.C s * MvPolynomial.map (algebraMap R S) Q, ?_⟩
      rw [map_mul, show ψS (MvPolynomial.C s) = TensorProduct.tmul R 1 s from
        MvPolynomial.eval₂_C _ _ s, hψS_map]
      simp
    · rintro x y ⟨Px, rfl⟩ ⟨Py, rfl⟩
      exact ⟨Px + Py, map_add ψS Px Py⟩
  let Qring := MvPolynomial (Fin k) S ⧸ IG
  choose liftA hliftA using hπ
  have hwdA : ∀ Q₁ Q₂ : MvPolynomial (Fin k) R, π Q₁ = π Q₂ →
      Ideal.Quotient.mk IG (MvPolynomial.map (algebraMap R S) Q₁) =
      Ideal.Quotient.mk IG (MvPolynomial.map (algebraMap R S) Q₂) := by
    intro Q₁ Q₂ hQ
    rw [Ideal.Quotient.eq, ← map_sub]
    have hmem : Q₁ - Q₂ ∈ Ideal.span (G : Set (MvPolynomial (Fin k) R)) := by
      rw [hG]
      change π (Q₁ - Q₂) = 0
      rw [map_sub, hQ, sub_self]
    refine Submodule.span_induction
      (fun g hg ↦ Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg)))
      (by rw [map_zero]; exact Ideal.zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Ideal.add_mem _ hx hy)
      (fun r x _ hx ↦ by
        rw [smul_eq_mul, map_mul]
        exact Ideal.mul_mem_left _ _ hx) hmem
  let toQA : A →ₐ[R] Qring :=
    { toFun := fun a ↦ Ideal.Quotient.mk IG (MvPolynomial.map (algebraMap R S) (liftA a))
      map_one' := (hwdA _ 1 ((hliftA 1).trans (map_one π).symm)).trans (by simp)
      map_mul' := fun a b ↦ (hwdA _ (liftA a * liftA b)
        ((hliftA _).trans ((map_mul π _ _).trans
          (congrArg₂ (· * ·) (hliftA a) (hliftA b))).symm)).trans (by simp)
      map_zero' := (hwdA _ 0 ((hliftA 0).trans (map_zero π).symm)).trans (by simp)
      map_add' := fun a b ↦ (hwdA _ (liftA a + liftA b)
        ((hliftA _).trans ((map_add π _ _).trans
          (congrArg₂ (· + ·) (hliftA a) (hliftA b))).symm)).trans (by simp)
      commutes' := fun r ↦ (hwdA _ (MvPolynomial.C r)
        ((hliftA _).trans (π.commutes r).symm)).trans (by
          simp only [MvPolynomial.map_C]
          rfl) }
  let toQS : S →ₐ[R] Qring :=
    { toRingHom := (Ideal.Quotient.mk IG).comp MvPolynomial.C
      commutes' := fun _ ↦ rfl }
  let inv : TensorProduct R A S →ₐ[R] Qring :=
    Algebra.TensorProduct.lift toQA toQS (fun _ _ ↦ Commute.all _ _)
  have hinv_comp : ∀ P : MvPolynomial (Fin k) S, inv (ψS P) = Ideal.Quotient.mk IG P := by
    intro P
    refine @MvPolynomial.induction_on S (Fin k) _
      (fun P ↦ inv (ψS P) = Ideal.Quotient.mk IG P) P ?_ ?_ ?_
    · intro s
      rw [show ψS (MvPolynomial.C s) = TensorProduct.tmul R 1 s from MvPolynomial.eval₂_C _ _ s]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    · intro P₁ P₂ h₁ h₂
      rw [map_add, map_add, map_add, h₁, h₂]
    · intro P₁ j h₁
      rw [map_mul, map_mul, h₁]
      have hX : inv (ψS (MvPolynomial.X j)) = Ideal.Quotient.mk IG (MvPolynomial.X j) := by
        rw [show ψS (MvPolynomial.X j) = TensorProduct.tmul R (π (MvPolynomial.X j)) 1 from
          MvPolynomial.eval₂_X _ _ j]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        exact (hwdA _ (MvPolynomial.X j) (hliftA _)).trans (by simp)
      rw [hX, map_mul]
  have hkerS : RingHom.ker ψS = IG := le_antisymm (fun P hP ↦ by
    have h0 : Ideal.Quotient.mk IG P = 0 := by rw [← hinv_comp P, hP, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0) hIG_le
  exact ⟨hsurj, hkerS⟩

private noncomputable def tensorBaseRingEquiv {R R₀ A T T₀ : Type}
    [CommRing R] [CommRing R₀] [CommRing A] [CommRing T] [CommRing T₀]
    (eR : R ≃+* R₀) (eT : T ≃+* T₀) (φA : R₀ →+* A) (φT : R₀ →+* T₀)
    [Algebra R A] [Algebra R T]
    (hA : ∀ r : R, φA (eR r) = algebraMap R A r)
    (hT : ∀ r : R, φT (eR r) = eT (algebraMap R T r)) :
    let _ : Algebra R₀ A := φA.toAlgebra
    let _ : Algebra R₀ T₀ := φT.toAlgebra
    TensorProduct R A T ≃+* TensorProduct R₀ A T₀ := by
  let _ : Algebra R₀ A := φA.toAlgebra
  let _ : Algebra R₀ T₀ := φT.toAlgebra
  let toBil : A →ₗ[R] T →ₗ[R] TensorProduct R₀ A T₀ :=
    { toFun := fun a ↦
        { toFun := fun t ↦ TensorProduct.tmul R₀ a (eT t)
          map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun r t ↦ by
            dsimp only [RingHom.id_apply]
            rw [Algebra.smul_def r t, map_mul, ← hT r]
            have h1 : TensorProduct.tmul R₀ a (φT (eR r) * eT t) =
                TensorProduct.tmul R₀ (φA (eR r) * a) (eT t) :=
              (TensorProduct.smul_tmul (R := R₀) (eR r) a (eT t)).symm
            rw [h1, hA r, ← Algebra.smul_def]
            rfl }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul a₁ a₂ (eT t)
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  let toLin := TensorProduct.lift toBil
  let invBil : A →ₗ[R₀] T₀ →ₗ[R₀] TensorProduct R A T :=
    { toFun := fun a ↦
        { toFun := fun t ↦ TensorProduct.tmul R a (eT.symm t)
          map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun r₀ t ↦ by
            dsimp only [RingHom.id_apply]
            have hrT : φT r₀ = eT (algebraMap R T (eR.symm r₀)) := by
              simpa only [eR.apply_symm_apply] using hT (eR.symm r₀)
            have hrA : φA r₀ = algebraMap R A (eR.symm r₀) := by
              simpa only [eR.apply_symm_apply] using hA (eR.symm r₀)
            have h1 : TensorProduct.tmul R a (eT.symm (φT r₀ * t)) =
                TensorProduct.tmul R (algebraMap R A (eR.symm r₀) * a) (eT.symm t) := by
              rw [map_mul, hrT, eT.symm_apply_apply, ← Algebra.smul_def, ← Algebra.smul_def]
              exact (TensorProduct.smul_tmul (R := R) (eR.symm r₀) a (eT.symm t)).symm
            change TensorProduct.tmul R a (eT.symm (φT r₀ * t)) =
              TensorProduct.tmul R (φA r₀ * a) (eT.symm t)
            rw [h1, hrA] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul a₁ a₂ (eT.symm t)
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  let invLin := TensorProduct.lift invBil
  exact
    { toFun := toLin
      invFun := invLin
      left_inv := fun u ↦ TensorProduct.induction_on u (by rw [map_zero, map_zero])
        (fun a t ↦ congrArg (TensorProduct.tmul R a) (eT.symm_apply_apply t))
        (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
      right_inv := fun u ↦ TensorProduct.induction_on u (by rw [map_zero, map_zero])
        (fun a t ↦ congrArg (TensorProduct.tmul R₀ a) (eT.apply_symm_apply t))
        (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
      map_mul' := fun x y ↦ TensorProduct.induction_on x
        (by rw [zero_mul, map_zero, zero_mul])
        (fun a₁ t₁ ↦ TensorProduct.induction_on y
          (by rw [mul_zero, map_zero, mul_zero])
          (fun a₂ t₂ ↦ by
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            change TensorProduct.tmul R₀ (a₁ * a₂) (eT (t₁ * t₂)) =
              TensorProduct.tmul R₀ a₁ (eT t₁) * TensorProduct.tmul R₀ a₂ (eT t₂)
            rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul])
          (fun _ _ h₁ h₂ ↦ by rw [mul_add, map_add, h₁, h₂, map_add, mul_add]))
        (fun _ _ h₁ h₂ ↦ by rw [add_mul, map_add, h₁, h₂, map_add, add_mul])
      map_add' := map_add toLin }

private lemma isOpenImmersion_affineBaseChangeChart {R T : Type}
    [CommRing R] [CommRing T] [Algebra R T]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) {U : X.Opens} (hU : IsAffineOpen U)
    [Algebra R Γ(X, U)]
    (eIso : let gT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
      let _ : Algebra Γ(Spec (.of R), ⊤) Γ(X, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
      let _ : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of T), ⊤) := (gT.appLE ⊤ ⊤ le_top).hom.toAlgebra
      TensorProduct R Γ(X, U) T ≃+*
        TensorProduct Γ(Spec (.of R), ⊤) Γ(X, U) Γ(Spec (.of T), ⊤)) :
    let gT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
    let _ : Algebra Γ(Spec (.of R), ⊤) Γ(X, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
    let _ : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of T), ⊤) := (gT.appLE ⊤ ⊤ le_top).hom.toAlgebra
    IsOpenImmersion (Spec.map (CommRingCat.ofHom eIso.symm.toRingHom) ≫
      ((pullbackSpecIso Γ(Spec (.of R), ⊤) Γ(X, U) Γ(Spec (.of T), ⊤)).inv ≫
        pullback.map (Spec.map (f.appLE ⊤ U le_top)) (Spec.map (gT.appLE ⊤ ⊤ le_top))
          f gT hU.fromSpec (isAffineOpen_top (Spec (.of T))).fromSpec
          (isAffineOpen_top (Spec (.of R))).fromSpec
          (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top)
          (IsAffineOpen.SpecMap_appLE_fromSpec gT (isAffineOpen_top _)
            (isAffineOpen_top _) le_top))) := by
  let gT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let _ : Algebra Γ(Spec (.of R), ⊤) Γ(X, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
  let _ : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of T), ⊤) := (gT.appLE ⊤ ⊤ le_top).hom.toAlgebra
  have _ := isOpenImmersion_affinePullbackMap f gT hU (isAffineOpen_top _)
    (isAffineOpen_top _) le_top le_top
  have h1 : eIso.toRingHom.comp eIso.symm.toRingHom = RingHom.id _ :=
    RingHom.ext eIso.apply_symm_apply
  have h2 : eIso.symm.toRingHom.comp eIso.toRingHom = RingHom.id _ :=
    RingHom.ext eIso.symm_apply_apply
  have _ : IsIso (Spec.map (CommRingCat.ofHom eIso.symm.toRingHom)) :=
    ⟨Spec.map (CommRingCat.ofHom eIso.toRingHom),
      by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h2, CommRingCat.ofHom_id, Spec.map_id],
      by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h1, CommRingCat.ofHom_id, Spec.map_id]⟩
  exact inferInstance

private lemma mem_range_affineBaseChangeChart {R T : Type}
    [CommRing R] [CommRing T] [Algebra R T]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) {U : X.Opens} (hU : IsAffineOpen U)
    [Algebra R Γ(X, U)]
    (eIso : let gT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
      let _ : Algebra Γ(Spec (.of R), ⊤) Γ(X, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
      let _ : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of T), ⊤) := (gT.appLE ⊤ ⊤ le_top).hom.toAlgebra
      TensorProduct R Γ(X, U) T ≃+*
        TensorProduct Γ(Spec (.of R), ⊤) Γ(X, U) Γ(Spec (.of T), ⊤))
    (z : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R T))) : Scheme.{0}))
    (hxz : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R T)))).base z ∈ U) :
    let gT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
    let _ : Algebra Γ(Spec (.of R), ⊤) Γ(X, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
    let _ : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of T), ⊤) := (gT.appLE ⊤ ⊤ le_top).hom.toAlgebra
    z ∈ Set.range ((Spec.map (CommRingCat.ofHom eIso.symm.toRingHom) ≫
      ((pullbackSpecIso Γ(Spec (.of R), ⊤) Γ(X, U) Γ(Spec (.of T), ⊤)).inv ≫
        pullback.map (Spec.map (f.appLE ⊤ U le_top)) (Spec.map (gT.appLE ⊤ ⊤ le_top))
          f gT hU.fromSpec (isAffineOpen_top (Spec (.of T))).fromSpec
          (isAffineOpen_top (Spec (.of R))).fromSpec
          (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top)
          (IsAffineOpen.SpecMap_appLE_fromSpec gT (isAffineOpen_top _)
            (isAffineOpen_top _) le_top))).base) := by
  let gT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let _ : Algebra Γ(Spec (.of R), ⊤) Γ(X, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
  let _ : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of T), ⊤) := (gT.appLE ⊤ ⊤ le_top).hom.toAlgebra
  have hmemU : (pullback.fst f gT).base z ∈ Set.range hU.fromSpec.base :=
    (SetLike.ext_iff.mp hU.opensRange_fromSpec _).mpr hxz
  have hmemT : (pullback.snd f gT).base z ∈
      Set.range (isAffineOpen_top (Spec (.of T))).fromSpec.base :=
    (SetLike.ext_iff.mp (isAffineOpen_top (Spec (.of T))).opensRange_fromSpec _).mpr trivial
  have hz_pm : z ∈ Set.range (pullback.map (Spec.map (f.appLE ⊤ U le_top))
      (Spec.map (gT.appLE ⊤ ⊤ le_top)) f gT hU.fromSpec
      (isAffineOpen_top _).fromSpec (isAffineOpen_top _).fromSpec
      (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top)
      (IsAffineOpen.SpecMap_appLE_fromSpec gT (isAffineOpen_top _)
        (isAffineOpen_top _) le_top)).base := by
    rw [Scheme.Pullback.range_map]
    exact ⟨hmemU, hmemT⟩
  rcases hz_pm with ⟨u₁, rfl⟩
  let u₂ := (pullbackSpecIso Γ(Spec (.of R), ⊤) Γ(X, U) Γ(Spec (.of T), ⊤)).hom.base u₁
  let u₃ := (Spec.map (CommRingCat.ofHom eIso.toRingHom)).base u₂
  refine ⟨u₃, ?_⟩
  have hcomp : Spec.map (CommRingCat.ofHom eIso.toRingHom) ≫
      Spec.map (CommRingCat.ofHom eIso.symm.toRingHom) = 𝟙 _ := by
    have he : eIso.toRingHom.comp eIso.symm.toRingHom = RingHom.id _ :=
      RingHom.ext eIso.apply_symm_apply
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, he, CommRingCat.ofHom_id, Spec.map_id]
  let pm := pullback.map (Spec.map (f.appLE ⊤ U le_top)) (Spec.map (gT.appLE ⊤ ⊤ le_top))
    f gT hU.fromSpec (isAffineOpen_top _).fromSpec (isAffineOpen_top _).fromSpec
    (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top)
    (IsAffineOpen.SpecMap_appLE_fromSpec gT (isAffineOpen_top _) (isAffineOpen_top _) le_top)
  let pbI := pullbackSpecIso Γ(Spec (.of R), ⊤) Γ(X, U) Γ(Spec (.of T), ⊤)
  have h1 : (Spec.map (CommRingCat.ofHom eIso.symm.toRingHom) ≫ pbI.inv ≫ pm).base u₃ =
      (pbI.inv ≫ pm).base u₂ :=
    congrArg (fun h ↦ h.base u₂)
      ((Category.assoc (Spec.map (CommRingCat.ofHom eIso.toRingHom))
          (Spec.map (CommRingCat.ofHom eIso.symm.toRingHom)) (pbI.inv ≫ pm)).symm.trans
        ((congrArg (· ≫ (pbI.inv ≫ pm)) hcomp).trans (Category.id_comp _)))
  have h2 : (pbI.inv ≫ pm).base u₂ = pm.base u₁ :=
    congrArg (fun h ↦ h.base u₁) (pbI.hom_inv_id_assoc pm)
  exact h1.trans h2

private lemma affine_ft_colimit_descent {R : Type} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{0}} [CompactSpace X] (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f]
    (hclosed : ∀ (S : Type) [CommRing S] [Algebra R S] [Algebra.FiniteType R S],
      IsClosedMap (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R S)))).base)
    (S : Type) [CommRing S] [Algebra R S] :
    IsClosedMap (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R S)))).base := by
  classical
  let gS : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  intro Z hZ
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro q hqnot
  have hcov : ∀ x : X, ∃ U : {V : X.Opens // IsAffineOpen V}, x ∈ (U.1 : Set X) := fun x ↦ by
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show x ∈ (⊤ : X.Opens) from trivial) with ⟨U, hU, hxU, _⟩
    exact ⟨⟨U, hU⟩, hxU⟩
  rcases isCompact_univ.elim_finite_subcover
      (fun U : {V : X.Opens // IsAffineOpen V} ↦ (U.1 : Set X))
      (fun U ↦ U.1.2) (fun x _ ↦ Set.mem_iUnion.mpr (hcov x)) with ⟨ℱ, hℱcov⟩
  let A : ℱ → Type := fun U ↦ Γ(X, U.1.1)
  let algRA : ∀ U : ℱ, Algebra R (A U) := fun U ↦
    ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U.1.1 le_top).hom.toAlgebra
  have hftA : ∀ U : ℱ, @Algebra.FiniteType R (A U) _ _ (algRA U) := fun U ↦ by
    let _ := algRA U
    have hr : RingHom.FiniteType (f.appLE ⊤ U.1.1 le_top).hom :=
      f.finiteType_appLE (isAffineOpen_top (Spec (.of R))) U.1.2 le_top
    have hi : RingHom.FiniteType (Scheme.ΓSpecIso (.of R)).inv.hom :=
      RingHom.FiniteType.of_surjective _
        ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of R)).inv).mp inferInstance).2
    exact hr.comp hi
  have hpres : ∀ U : ℱ, ∃ (k : ℕ) (π : @AlgHom R (MvPolynomial (Fin k) R) (A U) _ _ _ _ (algRA U))
      (G : Finset (MvPolynomial (Fin k) R)),
      Function.Surjective π ∧
      Ideal.span (G : Set (MvPolynomial (Fin k) R)) = RingHom.ker π.toRingHom := by
    intro U
    let _ := algRA U
    have _ := hftA U
    rcases (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A U)).mp inferInstance
      with ⟨k, π, hπ⟩
    have _ : IsNoetherianRing (MvPolynomial (Fin k) R) := inferInstance
    rcases (isNoetherian_def.mp inferInstance : ∀ I : Ideal (MvPolynomial (Fin k) R), I.FG)
        (RingHom.ker π.toRingHom) with ⟨G, hG⟩
    exact ⟨k, π, G, hπ, hG⟩
  choose kU πU GU hπU hGU using hpres
  let chartMap : ∀ (U : ℱ) (T : Type) [CommRing T] [Algebra R T],
      let gT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
      let _ : Algebra Γ(Spec (.of R), ⊤) (A U) := (f.appLE ⊤ U.1.1 le_top).hom.toAlgebra
      let _ : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of T), ⊤) := (gT.appLE ⊤ ⊤ le_top).hom.toAlgebra
      Spec (.of (TensorProduct Γ(Spec (.of R), ⊤) (A U) Γ(Spec (.of T), ⊤))) ⟶
        pullback f gT :=
    fun U T _ _ ↦
      let gT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
      let _ : Algebra Γ(Spec (.of R), ⊤) (A U) := (f.appLE ⊤ U.1.1 le_top).hom.toAlgebra
      let _ : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of T), ⊤) := (gT.appLE ⊤ ⊤ le_top).hom.toAlgebra
      (pullbackSpecIso Γ(Spec (.of R), ⊤) (A U) Γ(Spec (.of T), ⊤)).inv ≫
        pullback.map (Spec.map (f.appLE ⊤ U.1.1 le_top)) (Spec.map (gT.appLE ⊤ ⊤ le_top))
          f gT U.1.2.fromSpec (isAffineOpen_top (Spec (.of T))).fromSpec
          (isAffineOpen_top (Spec (.of R))).fromSpec
          (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) U.1.2 le_top)
          (IsAffineOpen.SpecMap_appLE_fromSpec gT (isAffineOpen_top _) (isAffineOpen_top _) le_top)
  let tensorIso : ∀ (U : ℱ) (T : Type) [CommRing T] [Algebra R T],
      let gT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
      let _ := algRA U
      let _ : Algebra Γ(Spec (.of R), ⊤) (A U) := (f.appLE ⊤ U.1.1 le_top).hom.toAlgebra
      let _ : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of T), ⊤) := (gT.appLE ⊤ ⊤ le_top).hom.toAlgebra
      TensorProduct R (A U) T ≃+* TensorProduct Γ(Spec (.of R), ⊤) (A U) Γ(Spec (.of T), ⊤) :=
    fun U T _ _ ↦
      let _ := algRA U
      tensorBaseRingEquiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
        (Scheme.ΓSpecIso (.of T)).symm.commRingCatIsoToRingEquiv
        (f.appLE ⊤ U.1.1 le_top).hom
        ((Spec.map (CommRingCat.ofHom (algebraMap R T))).appLE ⊤ ⊤ le_top).hom
        (fun _ ↦ rfl)
        (fun r ↦ (ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R T))) r).symm)
  let jChart : ∀ (U : ℱ) (T : Type) [CommRing T] [Algebra R T],
      let _ := algRA U
      Spec (.of (TensorProduct R (A U) T)) ⟶
        pullback f (Spec.map (CommRingCat.ofHom (algebraMap R T))) :=
    fun U T _ _ ↦
      let _ := algRA U
      Spec.map (CommRingCat.ofHom (tensorIso U T).symm.toRingHom) ≫ chartMap U T
  have hjChart_fst : ∀ (U : ℱ) (T : Type) [CommRing T] [Algebra R T],
      let _ := algRA U
      jChart U T ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R T))) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A U) (B := T))) ≫
          U.1.2.fromSpec := by
    intro U T _ _
    let _ := algRA U
    let _ : Algebra Γ(Spec (.of R), ⊤) (A U) := (f.appLE ⊤ U.1.1 le_top).hom.toAlgebra
    let _ : Algebra Γ(Spec (.of R), ⊤) Γ(Spec (.of T), ⊤) :=
      ((Spec.map (CommRingCat.ofHom (algebraMap R T))).appLE ⊤ ⊤ le_top).hom.toAlgebra
    dsimp only [jChart, chartMap, pullback.map]
    have hpbf : (pullbackSpecIso Γ(Spec (.of R), ⊤) (A U) Γ(Spec (.of T), ⊤)).inv ≫
        pullback.fst (Spec.map (f.appLE ⊤ U.1.1 le_top))
          (Spec.map ((Spec.map (CommRingCat.ofHom (algebraMap R T))).appLE ⊤ ⊤ le_top)) =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) :=
      pullbackSpecIso_inv_fst _ _ _
    rw [Category.assoc, Category.assoc, pullback.lift_fst,
      ← Category.assoc (pullbackSpecIso _ _ _).inv, hpbf,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg (· ≫ U.1.2.fromSpec) (congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun a ↦ ?_)))
    change TensorProduct.tmul R a
      ((Scheme.ΓSpecIso (.of T)).symm.commRingCatIsoToRingEquiv.symm 1) =
      TensorProduct.tmul R a 1
    rw [map_one]
  have hjChart_snd : ∀ (U : ℱ) (T : Type) [CommRing T] [Algebra R T],
      let _ := algRA U
      jChart U T ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R T))) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := T)).toRingHom) := by
    intro U T _ _
    let _ := algRA U
    let gT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
    let RT : Type := Γ(Spec (.of T), ⊤)
    let _ : CommRing RT := inferInstance
    let _ : Algebra Γ(Spec (.of R), ⊤) (A U) := (f.appLE ⊤ U.1.1 le_top).hom.toAlgebra
    let _ : Algebra Γ(Spec (.of R), ⊤) RT := (gT.appLE ⊤ ⊤ le_top).hom.toAlgebra
    have hpbs : (pullbackSpecIso Γ(Spec (.of R), ⊤) (A U) RT).inv ≫
        pullback.snd (Spec.map (f.appLE ⊤ U.1.1 le_top)) (Spec.map (gT.appLE ⊤ ⊤ le_top)) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight
            (R := Γ(Spec (.of R), ⊤)) (A := A U) (B := RT)).toRingHom) :=
      pullbackSpecIso_inv_snd Γ(Spec (.of R), ⊤) (A U) RT
    have hpm : pullback.map (Spec.map (f.appLE ⊤ U.1.1 le_top)) (Spec.map (gT.appLE ⊤ ⊤ le_top))
        f gT U.1.2.fromSpec (isAffineOpen_top (Spec (.of T))).fromSpec
        (isAffineOpen_top (Spec (.of R))).fromSpec
        (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) U.1.2 le_top)
        (IsAffineOpen.SpecMap_appLE_fromSpec gT (isAffineOpen_top _) (isAffineOpen_top _) le_top) ≫
        pullback.snd f gT =
        pullback.snd (Spec.map (f.appLE ⊤ U.1.1 le_top)) (Spec.map (gT.appLE ⊤ ⊤ le_top)) ≫
          (isAffineOpen_top (Spec (.of T))).fromSpec := pullback.lift_snd _ _ _
    dsimp only [jChart, chartMap]
    rw [Category.assoc, Category.assoc, hpm,
      ← Category.assoc (pullbackSpecIso _ _ _).inv, hpbs,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have htopT : (isAffineOpen_top (Spec (.of T))).fromSpec =
        Spec.map (Scheme.ΓSpecIso (.of T)).inv := by
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    rw [htopT, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun t ↦ ?_))
    exact congrArg (TensorProduct.tmul R (1 : A U))
      ((Scheme.ΓSpecIso (.of T)).symm.commRingCatIsoToRingEquiv.symm_apply_apply t)
  have hS₀_fac : ∀ S₀ : Subalgebra R S,
      gS = Spec.map (CommRingCat.ofHom S₀.val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S₀)) := fun S₀ ↦ by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hjChart_nat : ∀ (U : ℱ) (S₀ : Subalgebra R S),
      let _ := algRA U
      let mapT : TensorProduct R (A U) S₀ →+* TensorProduct R (A U) S :=
        (Algebra.TensorProduct.map (AlgHom.id R (A U)) S₀.val).toRingHom
      let mapPB : pullback f gS ⟶
          pullback f (Spec.map (CommRingCat.ofHom (algebraMap R S₀))) :=
        pullback.map f gS f (Spec.map (CommRingCat.ofHom (algebraMap R S₀)))
          (𝟙 X) (Spec.map (CommRingCat.ofHom S₀.val.toRingHom)) (𝟙 (Spec (.of R)))
          (by simp) ((Category.comp_id gS).trans (hS₀_fac S₀))
      jChart U S ≫ mapPB = Spec.map (CommRingCat.ofHom mapT) ≫ jChart U S₀ := by
    intro U S₀
    let _ := algRA U
    apply pullback.hom_ext
    · rw [Category.assoc, (pullback.lift_fst _ _ _ : _ ≫ pullback.fst _ _ = _),
        Category.comp_id, hjChart_fst U S, Category.assoc, hjChart_fst U S₀,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    · rw [Category.assoc, (pullback.lift_snd _ _ _ : _ ≫ pullback.snd _ _ = _),
        ← Category.assoc, hjChart_snd U S, Category.assoc, hjChart_snd U S₀,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      rfl
  have hwitness : ∀ U : ℱ,
      let _ := algRA U
      let ψS : MvPolynomial (Fin (kU U)) S →+* TensorProduct R (A U) S :=
        MvPolynomial.eval₂Hom
          (Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S)).toRingHom
          (fun j ↦ TensorProduct.tmul R (πU U (MvPolynomial.X j)) 1)
      ∃ (s : S) (P : MvPolynomial (Fin (kU U)) S)
        (B : Finset (S × MvPolynomial (Fin (kU U)) S))
        (Q : MvPolynomial (Fin (kU U)) R → MvPolynomial (Fin (kU U)) S),
        s ∉ (q : PrimeSpectrum S).asIdeal ∧
        (∀ w : PrimeSpectrum (TensorProduct R (A U) S), (jChart U S).base w ∈ Z →
          ψS P ∈ w.asIdeal) ∧
        (∀ bp ∈ B, bp.1 ∈ (q : PrimeSpectrum S).asIdeal) ∧
        MvPolynomial.C s - P - ∑ bp ∈ B, MvPolynomial.C bp.1 * bp.2 =
          ∑ g ∈ GU U, Q g * MvPolynomial.map (algebraMap R S) g := by
    intro U
    let _ := algRA U
    let ψS : MvPolynomial (Fin (kU U)) S →+* TensorProduct R (A U) S :=
      MvPolynomial.eval₂Hom
        (Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S)).toRingHom
        (fun j ↦ TensorProduct.tmul R (πU U (MvPolynomial.X j)) 1)
    rcases tensor_mvPoly_quot_surj (S := S) (πU U) (hπU U) (GU U) (hGU U) with ⟨hψsurj, hψker⟩
    let ZU : Set (Spec (.of (TensorProduct R (A U) S))) := (jChart U S).base ⁻¹' Z
    have hZU_cl : IsClosed ZU := hZ.preimage (jChart U S).continuous
    rcases (PrimeSpectrum.isClosed_iff_zeroLocus_ideal ZU).mp hZU_cl with ⟨IU, hIU⟩
    let JU : Ideal (MvPolynomial (Fin (kU U)) S) := Ideal.comap ψS IU
    let qp : PrimeSpectrum S := q
    have _ : qp.asIdeal.IsPrime := qp.isPrime
    let Qid : Ideal (MvPolynomial (Fin (kU U)) S) :=
      Ideal.map (MvPolynomial.C : S →+* MvPolynomial (Fin (kU U)) S) qp.asIdeal
    let M : Submonoid (MvPolynomial (Fin (kU U)) S) :=
      qp.asIdeal.primeCompl.map (MvPolynomial.C : S →+* MvPolynomial (Fin (kU U)) S)
    have hnot_disj : ¬ Disjoint (M : Set (MvPolynomial (Fin (kU U)) S))
        ((JU ⊔ Qid : Ideal (MvPolynomial (Fin (kU U)) S)) : Set _) := by
      intro hdisj
      rcases Ideal.exists_le_prime_disjoint (JU ⊔ Qid) M hdisj.symm with ⟨𝔓, h𝔓prime, hle, hdisj𝔓⟩
      have hker_le : RingHom.ker ψS ≤ 𝔓 :=
        (show RingHom.ker ψS ≤ JU from fun x (hx : ψS x = 0) ↦
          show ψS x ∈ IU from hx ▸ IU.zero_mem).trans (le_sup_left.trans hle)
      let 𝔓' : Ideal (TensorProduct R (A U) S) := Ideal.map ψS 𝔓
      have hcomap_𝔓' : Ideal.comap ψS 𝔓' = 𝔓 := by
        ext x
        refine ⟨fun hm ↦ ?_, fun hx ↦ Ideal.mem_map_of_mem ψS hx⟩
        rcases (Ideal.mem_map_iff_of_surjective ψS hψsurj).mp hm with ⟨y, hy, hyx⟩
        have hsub : x - y ∈ RingHom.ker ψS := by
          change ψS (x - y) = 0
          rw [map_sub, hyx, sub_self]
        exact (show x = y + (x - y) by ring) ▸ 𝔓.add_mem hy (hker_le hsub)
      have h𝔓'prime : 𝔓'.IsPrime := by
        let _ := h𝔓prime
        exact Ideal.map_isPrime_of_surjective hψsurj hker_le
      let w : PrimeSpectrum (TensorProduct R (A U) S) := ⟨𝔓', h𝔓'prime⟩
      have hwZ : (jChart U S).base w ∈ Z := by
        change w ∈ ZU
        rw [hIU]
        intro t ht
        rcases hψsurj t with ⟨x, rfl⟩
        have hxJU : x ∈ JU := ht
        exact Ideal.mem_map_of_mem ψS (hle (Ideal.mem_sup_left hxJU))
      have hwsnd : (pullback.snd f gS).base ((jChart U S).base w) = q := by
        change (jChart U S ≫ pullback.snd f gS).base w = q
        rw [hjChart_snd U S]
        refine PrimeSpectrum.ext (Ideal.ext fun s ↦ ?_)
        have hC : Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S) s =
            ψS (MvPolynomial.C s) := (MvPolynomial.eval₂_C _ _ s).symm
        change Algebra.TensorProduct.includeRight s ∈ 𝔓' ↔ s ∈ (q : PrimeSpectrum S).asIdeal
        rw [hC, show (ψS (MvPolynomial.C s) ∈ 𝔓') = (MvPolynomial.C s ∈ Ideal.comap ψS 𝔓') from rfl]
        rw [hcomap_𝔓']
        refine ⟨fun hs ↦ ?_, fun hs ↦ hle (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hs))⟩
        by_contra hsnot
        exact Set.disjoint_right.mp hdisj𝔓 ⟨s, hsnot, rfl⟩ hs
      exact hqnot ⟨(jChart U S).base w, hwZ, hwsnd⟩
    rw [Set.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨_, ⟨s, hsnot, rfl⟩, hmemJQ⟩
    rcases Submodule.mem_sup.mp hmemJQ with ⟨P, hPJU, qterm, hqterm, hPQ⟩
    have hqspan : qterm ∈ Submodule.span (MvPolynomial (Fin (kU U)) S)
        ((MvPolynomial.C : S →+* MvPolynomial (Fin (kU U)) S) '' (q.asIdeal : Set S)) := hqterm
    have hexB₀ : ∃ (B₀ : Finset S) (_ : (B₀ : Set S) ⊆ (q : PrimeSpectrum S).asIdeal)
        (coefB : S → MvPolynomial (Fin (kU U)) S),
        ∑ b ∈ B₀, coefB b * MvPolynomial.C b = qterm := by
      rcases Submodule.mem_span_set.mp hqspan with ⟨c, hc_sub, hc_sum⟩
      let B₀ : Finset S := c.support.image fun x ↦
        if hx : x ∈ (MvPolynomial.C : S →+* MvPolynomial (Fin (kU U)) S) ''
            ((q : PrimeSpectrum S).asIdeal : Set S)
        then Classical.choose hx else 0
      refine ⟨B₀, ?_, fun b ↦ ∑ x ∈ c.support.filter (fun x ↦ x = MvPolynomial.C b), c x, ?_⟩
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
        have hxm : x ∈ MvPolynomial.C '' (q.asIdeal : Set S) := hc_sub hx
        rw [dif_pos hxm]
        exact (Classical.choose_spec hxm).1
      · rw [← hc_sum, Finsupp.sum]
        symm
        have hdisjB : (B₀ : Set S).PairwiseDisjoint
            (fun b ↦ c.support.filter fun x ↦ x = MvPolynomial.C b) := by
          intro b₁ _ b₂ _ hne t ht₁ ht₂ x hx
          have h1 : x = MvPolynomial.C b₁ := (Finset.mem_filter.mp (ht₁ hx)).2
          have h2 : x = MvPolynomial.C b₂ := (Finset.mem_filter.mp (ht₂ hx)).2
          exact False.elim (hne (MvPolynomial.C_injective (Fin (kU U)) S (h1.symm.trans h2)))
        have hbiU : B₀.biUnion (fun b ↦ c.support.filter fun x ↦ x = MvPolynomial.C b) =
            c.support := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          refine ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
          have hxm := hc_sub hx
          exact ⟨Classical.choose hxm, Finset.mem_image.mpr ⟨x, hx, dif_pos hxm⟩,
            hx, (Classical.choose_spec hxm).2.symm⟩
        calc ∑ x ∈ c.support, c x • x
            = ∑ x ∈ B₀.biUnion (fun b ↦ c.support.filter fun x ↦ x = MvPolynomial.C b),
                c x * x := by rw [hbiU]; rfl
          _ = ∑ b ∈ B₀, ∑ x ∈ c.support.filter (fun x ↦ x = MvPolynomial.C b),
                c x * x := Finset.sum_biUnion hdisjB
          _ = ∑ b ∈ B₀, ∑ x ∈ c.support.filter (fun x ↦ x = MvPolynomial.C b),
                c x * MvPolynomial.C b :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x hx ↦ by
                rw [(Finset.mem_filter.mp hx).2]
          _ = ∑ b ∈ B₀, (∑ x ∈ c.support.filter (fun x ↦ x = MvPolynomial.C b), c x) *
                MvPolynomial.C b :=
              Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
    rcases hexB₀ with ⟨B₀, hB₀sub, coefB, hcoefB⟩
    let B : Finset (S × MvPolynomial (Fin (kU U)) S) := B₀.image fun b ↦ (b, coefB b)
    have hqterm_eq : qterm = ∑ bp ∈ B, MvPolynomial.C bp.1 * bp.2 := by
      rw [← hcoefB]
      rw [Finset.sum_image fun b₁ _ b₂ _ h ↦ congrArg Prod.fst h]
      refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    have hzero_rem : MvPolynomial.C s - P - ∑ bp ∈ B, MvPolynomial.C bp.1 * bp.2 ∈
        RingHom.ker ψS := by
      rw [← hqterm_eq, sub_sub, hPQ, sub_self]
      exact map_zero ψS
    rw [hψker] at hzero_rem
    have hspanG : MvPolynomial.C s - P - ∑ bp ∈ B, MvPolynomial.C bp.1 * bp.2 ∈
        Submodule.span (MvPolynomial (Fin (kU U)) S)
          ((MvPolynomial.map (algebraMap R S)) '' (GU U : Set (MvPolynomial (Fin (kU U)) R))) := by
      convert hzero_rem using 2
      exact (@Finset.coe_image _ _ (fun _ _ ↦ Classical.propDecidable _) _ (GU U)).symm
    rcases (Finsupp.mem_span_image_iff_linearCombination _).mp hspanG with ⟨ℓ, hℓsupp, hℓeq⟩
    refine ⟨s, P, B, fun g ↦ ℓ g, hsnot, ?_, ?_, ?_⟩
    · intro w hwZ
      have hwZU : w ∈ ZU := hwZ
      rw [hIU] at hwZU
      exact hwZU hPJU
    · intro bp hbp
      rcases Finset.mem_image.mp hbp with ⟨b, hb, rfl⟩
      exact hB₀sub hb
    · rw [← hℓeq, Finsupp.linearCombination_apply, Finsupp.sum]
      change (∑ x ∈ ℓ.support, ℓ x * MvPolynomial.map (algebraMap R S) x) =
        ∑ x ∈ GU U, ℓ x * MvPolynomial.map (algebraMap R S) x
      exact Finset.sum_subset (fun x hx ↦ Finset.mem_coe.mp (hℓsupp hx))
        (fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, zero_mul])
  choose sU PU BU QU hsU hPU hBU hIdU using hwitness
  let polyCoeffs : ∀ {k : ℕ}, MvPolynomial (Fin k) S → Finset S :=
    fun P ↦ P.support.image P.coeff
  let genU : ℱ → Finset S := fun U ↦
    {sU U} ∪ polyCoeffs (PU U) ∪
      (BU U).biUnion (fun bp ↦ {bp.1} ∪ polyCoeffs bp.2) ∪
      (GU U).biUnion (fun g ↦ polyCoeffs (QU U g))
  let gens : Finset S := ℱ.attach.biUnion genU
  let S₀ : Subalgebra R S := Algebra.adjoin R (gens : Set S)
  have _ : Algebra.FiniteType R S₀ := ⟨⟨gens.attach.image fun x ↦
    ⟨x.1, Algebra.subset_adjoin (Finset.mem_coe.mpr x.2)⟩, by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    refine Algebra.adjoin_induction
      (fun x hx ↦ Algebra.subset_adjoin (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨x, Finset.mem_coe.mp hx⟩, Finset.mem_attach _ _, rfl⟩)))
      (fun r ↦ Subalgebra.algebraMap_mem _ r)
      (fun _ _ _ _ h1 h2 ↦ Subalgebra.add_mem _ h1 h2)
      (fun _ _ _ _ h1 h2 ↦ Subalgebra.mul_mem _ h1 h2) hy⟩⟩
  let gS₀ : Spec (.of S₀) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S₀))
  let ιS : Spec (.of S) ⟶ Spec (.of S₀) := Spec.map (CommRingCat.ofHom S₀.val.toRingHom)
  let mapPB : pullback f gS ⟶ pullback f gS₀ :=
    pullback.map f gS f gS₀ (𝟙 X) ιS (𝟙 (Spec (.of R))) (by simp)
      ((Category.comp_id gS).trans (hS₀_fac S₀))
  let PB₀ : Scheme.{0} := pullback f gS₀
  let imgZ : Set PB₀ := {w : PB₀ | ∃ z ∈ Z, mapPB.base z = w}
  let Z₀ : Set PB₀ := closure imgZ
  let W₀ : Set (Spec (.of S₀)) := (pullback.snd f gS₀).base '' Z₀
  have hW₀_cl : IsClosed W₀ := hclosed S₀ Z₀ (@isClosed_closure PB₀ _ imgZ)
  have hsub_compl : ιS.base ⁻¹' W₀ᶜ ⊆ ((pullback.snd f gS).base '' Z)ᶜ := by
    rintro q' hq' ⟨z, hzZ, rfl⟩
    apply hq'
    change (pullback.snd f gS ≫ ιS).base z ∈ W₀
    have hsnd_pb : mapPB ≫ pullback.snd f gS₀ = pullback.snd f gS ≫ ιS :=
      pullback.lift_snd _ _ _
    rw [← hsnd_pb]
    exact ⟨mapPB.base z, subset_closure ⟨z, hzZ, rfl⟩, rfl⟩
  have hW₀_open : IsOpen ((ιS.base : Spec (.of S) → Spec (.of S₀)) ⁻¹' W₀ᶜ) :=
    hW₀_cl.isOpen_compl.preimage ιS.continuous
  refine ⟨(ιS.base : Spec (.of S) → Spec (.of S₀)) ⁻¹' W₀ᶜ, hsub_compl, hW₀_open, ?_⟩
  rintro ⟨z₀, hz₀, hfz₀⟩
  let x₀ : X := (pullback.fst f gS₀).base z₀
  rcases Set.mem_iUnion₂.mp (hℱcov (Set.mem_univ x₀)) with ⟨Uraw, hUmem, hx₀U⟩
  let U : ℱ := ⟨Uraw, hUmem⟩
  let _ := algRA U
  have hrange_jChart : ∀ (T : Type) [CommRing T] [Algebra R T]
      (z : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R T))) : Scheme.{0})),
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R T)))).base z ∈ U.1.1 →
      z ∈ Set.range (jChart U T).base :=
    fun T _ _ z hxz ↦ mem_range_affineBaseChangeChart f U.1.2 (tensorIso U T) z hxz
  rcases hrange_jChart S₀ z₀ hx₀U with ⟨w₀, rfl⟩
  have hgen_mem : ∀ x ∈ genU U, x ∈ S₀ := fun x hx ↦
    Algebra.subset_adjoin
      (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨U, Finset.mem_attach _ _, hx⟩))
  have hs_mem : sU U ∈ S₀ := hgen_mem _ (by simp [genU])
  rcases mvPoly_coeffs_finset (R := R) (PU U) S₀ (fun e he ↦
    hgen_mem _ (by
      simp only [genU, polyCoeffs, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩)))) with ⟨P₀, hP₀⟩
  have hB_mem : ∀ bp : BU U, bp.1.1 ∈ S₀ ∧
      ∃ R₀ : MvPolynomial (Fin (kU U)) S₀, MvPolynomial.map S₀.val.toRingHom R₀ = bp.1.2 := by
    intro bp
    refine ⟨hgen_mem _ (by
      simp only [genU, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
      exact Or.inl (Or.inr ⟨bp.1, bp.2, Or.inl rfl⟩)),
      mvPoly_coeffs_finset (R := R) bp.1.2 S₀ fun e he ↦ hgen_mem _ (by
        simp only [genU, polyCoeffs, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
        exact Or.inl (Or.inr ⟨bp.1, bp.2, Or.inr ⟨e, he, rfl⟩⟩))⟩
  choose R₀ hR₀ using fun bp : BU U ↦ (hB_mem bp).2
  have hQ_mem : ∀ g : GU U,
      ∃ Q₀ : MvPolynomial (Fin (kU U)) S₀, MvPolynomial.map S₀.val.toRingHom Q₀ = QU U g.1 :=
    fun g ↦ mvPoly_coeffs_finset (R := R) (QU U g.1) S₀ fun e he ↦ hgen_mem _ (by
      simp only [genU, polyCoeffs, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
      exact Or.inr ⟨g.1, g.2, e, he, rfl⟩)
  choose Q₀ hQ₀ using hQ_mem
  have hId₀ : MvPolynomial.C (⟨sU U, hs_mem⟩ : S₀) - P₀ -
      ∑ bp ∈ (BU U).attach, MvPolynomial.C (⟨bp.1.1, (hB_mem bp).1⟩ : S₀) * R₀ bp =
      ∑ g ∈ (GU U).attach, Q₀ g * MvPolynomial.map (algebraMap R S₀) g.1 := by
    apply MvPolynomial.map_injective S₀.val.toRingHom Subtype.val_injective
    simp only [map_sub, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
    rw [hP₀]
    have hcomp : S₀.val.toRingHom.comp (algebraMap R S₀) = algebraMap R S := rfl
    have hsumB : ∑ x ∈ (BU U).attach,
        MvPolynomial.C (S₀.val.toRingHom ⟨x.1.1, (hB_mem x).1⟩) *
          MvPolynomial.map S₀.val.toRingHom (R₀ x) =
        ∑ x ∈ (BU U).attach, MvPolynomial.C x.1.1 * x.1.2 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hR₀ x]; rfl
    have hsumG : ∑ x ∈ (GU U).attach,
        MvPolynomial.map S₀.val.toRingHom (Q₀ x) *
          MvPolynomial.map (S₀.val.toRingHom.comp (algebraMap R S₀)) x.1 =
        ∑ x ∈ (GU U).attach, QU U x.1 * MvPolynomial.map (algebraMap R S) x.1 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hQ₀ x, hcomp]
    rw [hsumB, hsumG]
    rw [Finset.sum_attach (BU U) (fun bp ↦ MvPolynomial.C bp.1 * bp.2),
      Finset.sum_attach (GU U) (fun g ↦ QU U g * MvPolynomial.map (algebraMap R S) g)]
    exact hIdU U
  let ψ₀ : MvPolynomial (Fin (kU U)) S₀ →+* TensorProduct R (A U) S₀ :=
    MvPolynomial.eval₂Hom
      (Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S₀)).toRingHom
      (fun j ↦ TensorProduct.tmul R (πU U (MvPolynomial.X j)) 1)
  have hψ₀_zero : ψ₀ (∑ g ∈ (GU U).attach, Q₀ g * MvPolynomial.map (algebraMap R S₀) g.1) = 0 := by
    rcases tensor_mvPoly_quot_surj (S := S₀) (πU U) (hπU U) (GU U) (hGU U) with ⟨_, hker₀⟩
    change _ ∈ RingHom.ker ψ₀
    rw [hker₀]
    refine Ideal.sum_mem _ fun g _ ↦
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr
        (@Finset.mem_image_of_mem _ _ (fun _ _ ↦ Classical.propDecidable _) _ _ _ g.2)))
  have hrel₀ : Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S₀) ⟨sU U, hs_mem⟩ =
      ψ₀ P₀ + ∑ bp ∈ (BU U).attach,
        Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S₀)
          ⟨bp.1.1, (hB_mem bp).1⟩ * ψ₀ (R₀ bp) := by
    have h0 := (congrArg ψ₀ hId₀).trans hψ₀_zero
    simp only [map_sub, map_sum, map_mul] at h0
    have hC : ∀ c : S₀, ψ₀ (MvPolynomial.C c) =
        Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S₀) c :=
      fun c ↦ MvPolynomial.eval₂_C _ _ c
    simp only [hC] at h0
    exact sub_eq_zero.mp (by
      calc Algebra.TensorProduct.includeRight ⟨sU U, hs_mem⟩ -
            (ψ₀ P₀ + ∑ bp ∈ (BU U).attach,
              Algebra.TensorProduct.includeRight ⟨bp.1.1, (hB_mem bp).1⟩ * ψ₀ (R₀ bp))
          = Algebra.TensorProduct.includeRight ⟨sU U, hs_mem⟩ - ψ₀ P₀ -
            ∑ bp ∈ (BU U).attach,
              Algebra.TensorProduct.includeRight ⟨bp.1.1, (hB_mem bp).1⟩ * ψ₀ (R₀ bp) :=
              sub_add_eq_sub_sub _ _ _
        _ = 0 := h0)
  have hw₀_P₀ : ψ₀ P₀ ∈ (w₀ : PrimeSpectrum (TensorProduct R (A U) S₀)).asIdeal := by
    have _ : IsOpenImmersion (jChart U S₀) :=
      isOpenImmersion_affineBaseChangeChart f U.1.2 (tensorIso U S₀)
    have hpre_cl : w₀ ∈ closure ((jChart U S₀).base ⁻¹' imgZ) := by
      rw [mem_closure_iff]
      intro V hV hw₀V
      have hopen := (jChart U S₀).isOpenEmbedding.isOpenMap V hV
      rcases mem_closure_iff.mp hz₀ ((jChart U S₀).base '' V) hopen ⟨w₀, hw₀V, rfl⟩ with
        ⟨_, ⟨w', hw'V, rfl⟩, hm⟩
      exact ⟨w', hw'V, hm⟩
    have hsub_zero : (jChart U S₀).base ⁻¹' imgZ ⊆
        (PrimeSpectrum.zeroLocus ({ψ₀ P₀} : Set (TensorProduct R (A U) S₀))) := by
      rintro w' ⟨z, hzZ, hzw'⟩
      have hxz : (pullback.fst f gS).base z ∈ U.1.1 := by
        have hfst_pb : mapPB ≫ pullback.fst f gS₀ = pullback.fst f gS := by
          change pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst f gS₀ = _
          rw [pullback.lift_fst, Category.comp_id]
        have h1 : (pullback.fst f gS).base z = (pullback.fst f gS₀).base (mapPB.base z) := by
          rw [← hfst_pb]
          rfl
        rw [h1, hzw']
        change (jChart U S₀ ≫ pullback.fst f gS₀).base w' ∈ U.1.1
        rw [hjChart_fst U S₀]
        have hmem_r : (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
            U.1.2.fromSpec).base w' ∈ U.1.2.fromSpec.opensRange := Set.mem_range_self _
        exact (SetLike.ext_iff.mp U.1.2.opensRange_fromSpec _).mp hmem_r
      rcases hrange_jChart S z hxz with ⟨wS, rfl⟩
      have hnat_w := congrArg (fun h ↦ h.base wS) (hjChart_nat U S₀)
      have hw'_eq : (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.map (AlgHom.id R (A U)) S₀.val).toRingHom)).base wS = w' :=
        (jChart U S₀).isOpenEmbedding.injective (hnat_w.symm.trans hzw')
      have hhom : (Algebra.TensorProduct.map (AlgHom.id R (A U)) S₀.val).toRingHom.comp ψ₀ =
          (MvPolynomial.eval₂Hom
            (Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S)).toRingHom
            (fun j ↦ TensorProduct.tmul R (πU U (MvPolynomial.X j)) 1)).comp
            (MvPolynomial.map S₀.val.toRingHom) :=
        MvPolynomial.ringHom_ext
          (fun c ↦ by
            simp only [RingHom.comp_apply, ψ₀, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
            exact Algebra.TensorProduct.map_tmul (AlgHom.id R (A U)) S₀.val 1 c)
          (fun j ↦ by
            simp only [RingHom.comp_apply, ψ₀, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X]
            exact (Algebra.TensorProduct.map_tmul (AlgHom.id R (A U)) S₀.val _ 1).trans
              (congrArg (TensorProduct.tmul R _) (map_one S₀.val)))
      have hmap_P₀ : (Algebra.TensorProduct.map (AlgHom.id R (A U)) S₀.val) (ψ₀ P₀) =
          MvPolynomial.eval₂Hom
            (Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S)).toRingHom
            (fun j ↦ TensorProduct.tmul R (πU U (MvPolynomial.X j)) 1) (PU U) := by
        rw [← hP₀]
        exact RingHom.congr_fun hhom P₀
      intro t ht
      rw [Set.mem_singleton_iff.mp ht, ← hw'_eq]
      change (Algebra.TensorProduct.map (AlgHom.id R (A U)) S₀.val) (ψ₀ P₀) ∈
        (wS : PrimeSpectrum (TensorProduct R (A U) S)).asIdeal
      rw [hmap_P₀]
      exact hPU U wS hzZ
    exact (closure_minimal hsub_zero (PrimeSpectrum.isClosed_zeroLocus _) hpre_cl) rfl
  have hq₀_eq : (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S₀)).toRingHom)).base w₀ =
      ιS.base q := by
    rw [← hjChart_snd U S₀]
    exact hfz₀
  have hmem_s₀ : Algebra.TensorProduct.includeRight (R := R) (A := A U) (B := S₀)
      ⟨sU U, hs_mem⟩ ∈ w₀.asIdeal := by
    rw [hrel₀]
    refine w₀.asIdeal.add_mem hw₀_P₀ (w₀.asIdeal.sum_mem fun bp _ ↦
      w₀.asIdeal.mul_mem_right _ ?_)
    have hbpq : bp.1.1 ∈ q.asIdeal := hBU U bp.1 bp.2
    have h1 := SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hq₀_eq) ⟨bp.1.1, (hB_mem bp).1⟩
    exact h1.mpr hbpq
  have h2 := SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hq₀_eq) ⟨sU U, hs_mem⟩
  exact hsU U (h2.mp hmem_s₀)

private lemma universallyClosed_of_closedAfterFT (K : Type) [Field K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f]
    (hclosed : ∀ (T : Scheme.{0}) (pT : T ⟶ Spec (.of K)) [LocallyOfFiniteType pT]
      (g : T ⟶ Y), g ≫ pY = pT → IsClosedMap (pullback.snd f g).base) :
    UniversallyClosed f := by
  have _ : LocallyOfFiniteType f :=
    (locallyOfFinitePresentation_of_lft K pX pY f hf).1
  have hcovY : ⨆ V : Y.affineOpens, V.1 = ⊤ := top_le_iff.mp fun y _ ↦ by
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ (⊤ : Y.Opens) from trivial) with ⟨V, hV, hyV, _⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hyV⟩
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @UniversallyClosed) _ hcovY]
  intro V
  let R := Γ(Y, V.1)
  let _ : Algebra K R :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ pY.appLE ⊤ V.1 le_top).hom.toAlgebra
  have _ : Algebra.FiniteType K R := affineOpen_algebra_finiteType K pY V.2
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  let pR : Spec (.of R) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K R))
  have htopK : (isAffineOpen_top (Spec (.of K))).fromSpec =
      Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have hjV : V.2.fromSpec ≫ pY = pR := by
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec pY
      (isAffineOpen_top (Spec (.of K))) V.2 le_top
    have h2 : pR = Spec.map (pY.appLE ⊤ V.1 le_top) ≫
        (isAffineOpen_top (Spec (.of K))).fromSpec := by
      change Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ pY.appLE ⊤ V.1 le_top) = _
      rw [Spec.map_comp, htopK]
    rw [h2, h1]
  let fV : pullback f V.2.fromSpec ⟶ Spec (.of R) := pullback.snd f V.2.fromSpec
  have _ : QuasiCompact fV := inferInstance
  have _ : LocallyOfFiniteType fV := inferInstance
  let Xpb : Scheme.{0} := pullback f V.2.fromSpec
  have _ : CompactSpace Xpb := by
    have hqc : QuasiCompact fV := inferInstance
    refine ⟨?_⟩
    have hc := hqc.1 (Set.univ : Set (Spec (.of R))) isOpen_univ isCompact_univ
    simpa using hc
  have hfV_uc : UniversallyClosed fV := by
    have hcl_snd : ∀ {T : Scheme.{0}} (g : T ⟶ Spec (.of R)),
        IsClosedMap (pullback.snd fV g).base := fun {T} g ↦ by
      have haff : ∀ (S : Type) [CommRing S] [Algebra R S],
          IsClosedMap (pullback.snd fV (Spec.map (CommRingCat.ofHom (algebraMap R S)))).base := by
        intro S _ _
        refine affine_ft_colimit_descent (X := Xpb) fV (fun S₀ _ _ _ ↦ ?_) S
        let _ : Algebra K S₀ := (RingHom.comp (algebraMap R S₀) (algebraMap K R)).toAlgebra
        have _ : IsScalarTower K R S₀ := IsScalarTower.of_algebraMap_eq' rfl
        have _ : Algebra.FiniteType K S₀ :=
          @Algebra.FiniteType.trans K R S₀ _ _ _ _ _ _ _ inferInstance inferInstance
        let g₀ : Spec (.of S₀) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S₀))
        let pS₀ : Spec (.of S₀) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K S₀))
        have _ : LocallyOfFiniteType pS₀ :=
          (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
            (RingHom.finiteType_algebraMap.mpr inferInstance)
        have hg₀_p : (g₀ ≫ V.2.fromSpec) ≫ pY = pS₀ := by
          rw [Category.assoc, hjV, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have hcl_big : IsClosedMap (pullback.snd f (g₀ ≫ V.2.fromSpec)).base :=
          hclosed (Spec (.of S₀)) pS₀ (g₀ ≫ V.2.fromSpec) hg₀_p
        let pb1 : IsPullback (pullback.fst fV g₀) (pullback.snd fV g₀) fV g₀ :=
          IsPullback.of_hasPullback fV g₀
        let pb2 : IsPullback (pullback.fst f V.2.fromSpec) fV f V.2.fromSpec :=
          IsPullback.of_hasPullback f V.2.fromSpec
        let pbPaste : IsPullback (pullback.fst fV g₀ ≫ pullback.fst f V.2.fromSpec)
            (pullback.snd fV g₀) f (g₀ ≫ V.2.fromSpec) := pb1.paste_horiz pb2
        let iso := pbPaste.isoPullback
        have hiso_snd : iso.hom ≫ pullback.snd f (g₀ ≫ V.2.fromSpec) = pullback.snd fV g₀ :=
          pbPaste.isoPullback_hom_snd
        intro Z hZ
        have himg : (pullback.snd fV g₀).base '' Z =
            (pullback.snd f (g₀ ≫ V.2.fromSpec)).base '' (iso.hom.base '' Z) := by
          rw [← hiso_snd, ← Set.image_comp]
          rfl
        rw [himg]
        exact hcl_big _ ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso iso)).isClosedMap Z hZ)
      intro Z hZ
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro t ht
      rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
          (show t ∈ (⊤ : T.Opens) from trivial) with ⟨W, hW, htW, _⟩
      have hWaff : IsAffineOpen W := hW
      let S := Γ(T, W)
      let _ : Algebra R S :=
        ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ W le_top).hom.toAlgebra
      let gS : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
      have hgS : hWaff.fromSpec ≫ g = gS := by
        have h1 := IsAffineOpen.SpecMap_appLE_fromSpec g
          (isAffineOpen_top (Spec (.of R))) hWaff le_top
        have h2 : gS = Spec.map (g.appLE ⊤ W le_top) ≫
            (isAffineOpen_top (Spec (.of R))).fromSpec := by
          have htopR : (isAffineOpen_top (Spec (.of R))).fromSpec =
              Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
            rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
          change Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ W le_top) = _
          rw [Spec.map_comp, htopR]
        rw [h2, h1]
      let mapW : pullback fV gS ⟶ pullback fV g :=
        pullback.lift (pullback.fst fV gS) (pullback.snd fV gS ≫ hWaff.fromSpec)
          (by rw [Category.assoc, hgS, pullback.condition])
      have hpbW : IsPullback mapW (pullback.snd fV gS) (pullback.snd fV g) hWaff.fromSpec :=
        (IsPullback.of_right
          (by
            have h0 : IsPullback (pullback.fst fV gS) (pullback.snd fV gS) fV
                (hWaff.fromSpec ≫ g) := by
              rw [hgS]
              exact IsPullback.of_hasPullback fV gS
            rw [← pullback.lift_fst (pullback.fst fV gS)
              (pullback.snd fV gS ≫ hWaff.fromSpec)
              (by rw [Category.assoc, hgS, pullback.condition])] at h0
            exact h0)
          (pullback.lift_snd _ _ _)
          (IsPullback.of_hasPullback fV g))
      have hclS : IsClosed ((pullback.snd fV gS).base '' (mapW.base ⁻¹' Z)) :=
        haff S _ (hZ.preimage mapW.continuous)
      have htR : t ∈ Set.range hWaff.fromSpec.base := by
        change t ∈ hWaff.fromSpec.opensRange
        rwa [hWaff.opensRange_fromSpec]
      rcases htR with ⟨qt, rfl⟩
      refine ⟨hWaff.fromSpec.base '' ((pullback.snd fV gS).base '' (mapW.base ⁻¹' Z))ᶜ,
        ?_, hWaff.fromSpec.isOpenEmbedding.isOpenMap _ hclS.isOpen_compl,
        ⟨qt, fun ⟨u, huZ, huqt⟩ ↦ ht ⟨mapW.base u, huZ, by
          change (mapW ≫ pullback.snd fV g).base u = hWaff.fromSpec.base qt
          rw [hpbW.w]
          exact congrArg hWaff.fromSpec.base huqt⟩, rfl⟩⟩
      rintro _ ⟨q', hq', rfl⟩ ⟨z, hzZ, hzq'⟩
      rcases Scheme.Pullback.exists_preimage_pullback (f := pullback.snd fV g)
          (g := hWaff.fromSpec) z q' hzq' with ⟨w, hw1, hw2⟩
      let iso' := hpbW.isoPullback
      let u := iso'.inv.base w
      have hu_map : mapW.base u = z := by
        rw [← hw1]
        exact congrFun (congrArg (fun k ↦ (k.base : _ → _)) hpbW.isoPullback_inv_fst) w
      have hu_snd : (pullback.snd fV gS).base u = q' := by
        rw [← hw2]
        exact congrFun (congrArg (fun k ↦ (k.base : _ → _)) hpbW.isoPullback_inv_snd) w
      exact hq' ⟨u, by change mapW.base u ∈ Z; rwa [hu_map], hu_snd⟩
    refine ⟨MorphismProperty.universally_mk' (topologically @IsClosedMap) fV fun {T} g _ ↦ ?_⟩
    intro Z hZ
    have heq_img : (pullback.fst g fV).base '' Z =
        (pullback.snd fV g).base '' ((pullbackSymmetry g fV).hom.base '' Z) := by
      rw [← Set.image_comp]
      have hf : (pullbackSymmetry g fV).hom ≫ pullback.snd fV g = pullback.fst g fV :=
        pullbackSymmetry_hom_comp_snd g fV
      rw [← hf]
      rfl
    rw [heq_img]
    exact hcl_snd g _
      ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (pullbackSymmetry g fV))).isClosedMap Z hZ)
  have hVaff : IsAffineOpen V.1 := V.2
  let eV : Spec Γ(Y, V.1) ≅ (V.1 : Scheme) :=
    IsOpenImmersion.isoOfRangeEq hVaff.fromSpec V.1.ι (by
      change (hVaff.fromSpec.opensRange : Set Y) = (V.1.ι.opensRange : Set Y)
      rw [hVaff.opensRange_fromSpec, V.1.opensRange_ι])
  have heV : eV.hom ≫ V.1.ι = hVaff.fromSpec :=
    IsOpenImmersion.isoOfRangeEq_hom_fac hVaff.fromSpec V.1.ι _
  let mV : pullback f hVaff.fromSpec ⟶ pullback f V.1.ι :=
    pullback.map f hVaff.fromSpec f V.1.ι (𝟙 X) eV.hom (𝟙 Y) (by simp)
      (by rw [Category.comp_id, heV])
  let mVinv : pullback f V.1.ι ⟶ pullback f hVaff.fromSpec :=
    pullback.map f V.1.ι f hVaff.fromSpec (𝟙 X) eV.inv (𝟙 Y) (by simp)
      (by rw [Category.comp_id, ← heV, Iso.inv_hom_id_assoc])
  have hmV_id : mVinv ≫ mV = 𝟙 _ := pullback.hom_ext
    (by simp only [mV, mVinv, pullback.map, Category.assoc, pullback.lift_fst,
      Category.comp_id, Category.id_comp])
    (by simp only [mV, mVinv, pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp])
  have hmVinv_id : mV ≫ mVinv = 𝟙 _ := pullback.hom_ext
    (by simp only [mV, mVinv, pullback.map, Category.assoc, pullback.lift_fst,
      Category.comp_id, Category.id_comp])
    (by simp only [mV, mVinv, pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
  have _ : IsIso mVinv := ⟨mV, hmV_id, hmVinv_id⟩
  let isoRestr : (f ⁻¹ᵁ V.1 : Scheme) ≅ pullback f V.1.ι :=
    (isPullback_morphismRestrict f V.1).flip.isoPullback
  have hfac : f ∣_ V.1 = isoRestr.hom ≫ mVinv ≫ fV ≫ eV.hom := by
    have h1 : mV ≫ pullback.snd f V.1.ι = fV ≫ eV.hom := pullback.lift_snd _ _ _
    have h2 : mVinv ≫ fV ≫ eV.hom = pullback.snd f V.1.ι := by
      rw [← h1, ← Category.assoc, hmV_id, Category.id_comp]
    rw [h2]
    exact ((isPullback_morphismRestrict f V.1).flip.isoPullback_hom_snd).symm
  have _ : UniversallyClosed (fV ≫ eV.hom) :=
    MorphismProperty.comp_mem _ fV eV.hom hfV_uc inferInstance
  have _ : UniversallyClosed (mVinv ≫ fV ≫ eV.hom) :=
    MorphismProperty.comp_mem _ mVinv _ inferInstance inferInstance
  rw [hfac]
  exact MorphismProperty.comp_mem _ isoRestr.hom _ inferInstance inferInstance

/-- Complete characterization over any locally compact algebraically closed nontrivially normed
field `K`: a quasi-compact morphism `f : X -> Y` between schemes locally of finite type over `K`
is universally closed if and only if its `K`-analytification is topologically universally closed. -/
theorem universallyClosed_iff_fieldAnalytification_of_isAlgClosed (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f] :
    UniversallyClosed f ↔ IsTopUniversallyClosed (fieldAnalytificationMap K f hf) := by
  refine ⟨fun _ ↦ universallyClosed_preserved_of_properSpace K pX pY f hf, fun han ↦ ?_⟩
  refine universallyClosed_of_closedAfterFT K pX pY f hf fun T pT _ g hg ↦ ?_
  have _ : LocallyOfFiniteType f :=
    (locallyOfFinitePresentation_of_lft K pX pY f hf).1
  have _ : LocallyOfFiniteType (pullback.snd f g) := inferInstance
  have _ : QuasiCompact (pullback.snd f g) := inferInstance
  have hpP_eq : pullback.snd f g ≫ pT = pullback.fst f g ≫ pX := by
    rw [← hg, ← Category.assoc, ← pullback.condition, Category.assoc, hf]
  have _ : LocallyOfFiniteType (pullback.fst f g ≫ pX) := by
    rw [← hpP_eq]
    exact inferInstance
  refine isClosedMap_of_fieldAnalytification_isClosedMap K
    (pullback.fst f g ≫ pX) pT (pullback.snd f g) hpP_eq ?_
  let e := pullbackAnalytificationHomeomorph K f g hf hg
  have hpb_cl : IsClosedMap
      (fun q : {r : FieldAnalytification K pX × FieldAnalytification K pT //
          fieldAnalytificationMap K f hf r.1 = fieldAnalytificationMap K g hg r.2} ↦ q.1.2) :=
    han.pullback_isClosedMap (fieldAnalytificationMap_continuous K g hg)
  have himg_eq : ∀ S : Set (FieldAnalytification K (pullback.fst f g ≫ pX)),
      fieldAnalytificationMap K (pullback.snd f g) hpP_eq '' S =
        (fun q ↦ q.1.2) '' (e '' S) := fun S ↦ by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, ⟨z, hz, rfl⟩, Subtype.ext rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, Subtype.ext rfl⟩
  intro S hS
  rw [himg_eq S]
  exact hpb_cl _ (e.isClosedMap S hS)

/-- Main theorem answering MathOverflow 503523 (Elias Guisado Villalgordo): a quasi-compact
morphism `f : X -> Y` locally of finite type between schemes locally of finite type over `C` is
universally closed in the category of schemes if and only if its complex analytification `f^an`
is topologically universally closed. -/
theorem mo_503523 {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [LocallyOfFiniteType f] [QuasiCompact f] :
    UniversallyClosed f ↔ IsTopUniversallyClosed (complexAnalytificationMap f hf) :=
  universallyClosed_iff_fieldAnalytification_of_isAlgClosed ℂ pX pY f hf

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
        IsCompact C → IsCompact (fieldAnalytificationMap K f hf ⁻¹' C) := by
  rw [isTopUniversallyClosed_iff_isProperMap]
  refine ⟨fun h C hC ↦ h.isCompact_preimage hC, fun hcomp ↦ ?_⟩
  let g := fieldAnalytificationMap K f hf
  have hg_cont : Continuous g := fieldAnalytificationMap_continuous K f hf
  let Vset : Y.affineOpens → Set (FieldAnalytification K pY) :=
    fun V ↦ {y | (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ V.1}
  have hVopen : ∀ V : Y.affineOpens, IsOpen (Vset V) := fun V ↦ isOpen_chartSet K pY V.2
  have hVcov : ∀ y : FieldAnalytification K pY, ∃ V : Y.affineOpens, y ∈ Vset V := fun y ↦ by
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show toZariski K pY y ∈ (⊤ : Y.Opens) from trivial) with ⟨V, hV, hyV, _⟩
    exact ⟨⟨V, hV⟩, (top_le_preimage_iff K y.1 V).mpr hyV⟩
  refine isProperMap_of_openCover hg_cont hVopen hVcov fun V ↦ ?_
  rcases chart_t2_firstCountable_secondCountable K pY V.2 with ⟨ht2, hfc, _⟩
  have hrngV : Set.range (Subtype.val :
      {y : FieldAnalytification K pY // (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ V.1} →
      FieldAnalytification K pY) = Vset V :=
    Set.ext fun y ↦ ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  have _ : T2Space (Vset V) := by
    let _ := fieldChartTopology K pY V.1
    let eV := (@Topology.IsEmbedding.toHomeomorph _ _ (fieldChartTopology K pY V.1) _ _
      (affineChart_isOpenEmbedding K pY V.2).isEmbedding).trans (Homeomorph.setCongr hrngV)
    exact eV.symm.isEmbedding.t2Space
  have _ : FirstCountableTopology (Vset V) := by
    let _ := fieldChartTopology K pY V.1
    let eV := (@Topology.IsEmbedding.toHomeomorph _ _ (fieldChartTopology K pY V.1) _ _
      (affineChart_isOpenEmbedding K pY V.2).isEmbedding).trans (Homeomorph.setCongr hrngV)
    exact eV.symm.isInducing.firstCountableTopology
  refine isProperMap_of_compact_preimage_t2_firstCountable hg_cont.restrictPreimage fun C hC ↦ ?_
  have hCglob : IsCompact ((Subtype.val : Vset V → _) '' C) :=
    hC.image continuous_subtype_val
  have hpre_glob : IsCompact (g ⁻¹' ((Subtype.val : Vset V → _) '' C)) := hcomp _ hCglob
  have himg_eq : (Subtype.val : g ⁻¹' Vset V → _) '' ((Vset V).restrictPreimage g ⁻¹' C) =
      g ⁻¹' ((Subtype.val : Vset V → _) '' C) := by
    ext x
    constructor
    · rintro ⟨⟨x, hxV⟩, hxC, rfl⟩
      exact ⟨⟨g x, hxV⟩, hxC, rfl⟩
    · rintro ⟨⟨_, hyV⟩, hyC, hgx⟩
      have hxV : x ∈ g ⁻¹' Vset V := by change g x ∈ Vset V; rwa [← hgx]
      have heq : (Vset V).restrictPreimage g ⟨x, hxV⟩ = ⟨_, hyV⟩ := Subtype.ext hgx.symm
      exact ⟨⟨x, hxV⟩, by change (Vset V).restrictPreimage g ⟨x, hxV⟩ ∈ C; rwa [heq], rfl⟩
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg_eq.symm ▸ hpre_glob)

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
       HasCountableUltraExistence ℂ f] := by
  have h12 := universallyClosed_iff_fieldAnalytification_of_isAlgClosed ℂ pX pY f hf
  have h23 := isTopUniversallyClosed_iff_isProperMap (complexAnalytificationMap f hf)
  have h34 := isProperMap_iff_isClosedMap_and_compact_fibers (f := complexAnalytificationMap f hf)
  have hcont : Continuous (complexAnalytificationMap f hf) :=
    fieldAnalytificationMap_continuous ℂ f hf
  have h26 := isTopUniversallyClosed_iff_isCompact_preimage ℂ pX pY f hf
  tfae_have 1 → 7 := fun _ a b hcomm ↦
    ultra_lift_of_universallyClosed ℂ natNonprincipalUltrafilter f a b hcomm
  tfae_have 7 → 2 := fun h7 ↦
    isTopUniversallyClosed_of_countableUltraExistence ℂ pX pY f hf h7
  tfae_have 2 → 1 := h12.mpr
  tfae_have 2 → 3 := h23.mp
  tfae_have 3 → 4 := fun h3 ↦ ⟨(h34.mp h3).2.1, (h34.mp h3).2.2⟩
  tfae_have 4 → 3 := fun h4 ↦ h34.mpr ⟨hcont, h4.1, h4.2⟩
  tfae_have 3 → 5 := fun h3 ↦ (isProperMap_iff_universally_closed.mp h3).2 ℂ
  tfae_have 5 → 2 := fun h5 ↦ by
    refine h23.mpr ?_
    let g := complexAnalytificationMap f hf
    let Vset : Y.affineOpens → Set (ComplexAnalytification pY) :=
      fun V ↦ {y | (⊤ : (Spec (.of ℂ)).Opens) ≤ y.1 ⁻¹ᵁ V.1}
    have hVopen : ∀ V : Y.affineOpens, IsOpen (Vset V) := fun V ↦ isOpen_chartSet ℂ pY V.2
    have hVcov : ∀ y : ComplexAnalytification pY, ∃ V : Y.affineOpens, y ∈ Vset V := fun y ↦ by
      rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
          (show toZariski ℂ pY y ∈ (⊤ : Y.Opens) from trivial) with ⟨V, hV, hyV, _⟩
      exact ⟨⟨V, hV⟩, (top_le_preimage_iff ℂ y.1 V).mpr hyV⟩
    refine isProperMap_of_openCover hcont hVopen hVcov fun V ↦ ?_
    have _ : T1Space (ComplexAnalytification pX) := analytification_t1Space ℂ pX
    have _ : T1Space (ComplexAnalytification pY) := analytification_t1Space ℂ pY
    have _ : SecondCountableTopology (g ⁻¹' Vset V) := by
      have hsc := secondCountable_preimage_affineOpen ℂ pX pY f hf V.2
      have hset : g ⁻¹' Set.range (Subtype.val :
          {y : ComplexAnalytification pY // (⊤ : (Spec (.of ℂ)).Opens) ≤ y.1 ⁻¹ᵁ V.1} → _) =
          g ⁻¹' Vset V := by
        ext x
        exact ⟨fun ⟨u, hu⟩ ↦ by change ⊤ ≤ (g x).1 ⁻¹ᵁ V.1; rw [← hu]; exact u.2,
          fun hx ↦ ⟨⟨g x, hx⟩, rfl⟩⟩
      exact (Homeomorph.setCongr hset).symm.isInducing.secondCountableTopology
    refine isProperMap_of_prod_complex_isClosedMap hcont.restrictPreimage fun S hS ↦ ?_
    let jX : (g ⁻¹' Vset V) × ℂ → ComplexAnalytification pX × ℂ := Prod.map Subtype.val id
    let jY : Vset V × ℂ → ComplexAnalytification pY × ℂ := Prod.map Subtype.val id
    have hjX : Topology.IsInducing jX :=
      Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id
    rcases hjX.isClosed_iff.mp hS with ⟨T, hTcl, rfl⟩
    have hTimg : IsClosed (Prod.map g (id : ℂ → ℂ) '' T) := h5 T hTcl
    have hpre_eq : Prod.map ((Vset V).restrictPreimage g) (id : ℂ → ℂ) '' (jX ⁻¹' T) =
        jY ⁻¹' (Prod.map g (id : ℂ → ℂ) '' T) := by
      ext ⟨⟨y, hyV⟩, c⟩
      constructor
      · rintro ⟨⟨⟨x, hxV⟩, c'⟩, hxT, hEq⟩
        have hyx : g x = y := congrArg (fun p ↦ p.1.1) hEq
        have hcc : c' = c := congrArg Prod.snd hEq
        rw [hcc] at hxT
        exact ⟨(x, c), hxT, Prod.ext hyx rfl⟩
      · rintro ⟨⟨x, c'⟩, hxT, hEq⟩
        have hyx : g x = y := congrArg Prod.fst hEq
        have hcc : c' = c := congrArg Prod.snd hEq
        rw [hcc] at hxT
        have hxV : x ∈ g ⁻¹' Vset V := by change g x ∈ Vset V; rwa [hyx]
        exact ⟨(⟨x, hxV⟩, c), hxT, Prod.ext (Subtype.ext hyx) rfl⟩
    rw [hpre_eq]
    exact hTimg.preimage (continuous_subtype_val.prodMap continuous_id)
  tfae_have 2 → 6 := h26.mp
  tfae_have 6 → 2 := h26.mpr
  tfae_finish

/-- Absolute specialization over `Spec C` (without separatedness): a finite-type `C`-scheme `X`
has universally closed structure morphism `pX : X -> Spec C` if and only if `X^an` is quasi-compact
(`CompactSpace`). -/
theorem universallyClosed_base_iff_compactSpace
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType pX] [QuasiCompact pX] :
    UniversallyClosed pX ↔ CompactSpace (ComplexAnalytification pX) := by
  have heq : pX ≫ 𝟙 (Spec (.of ℂ)) = pX := Category.comp_id pX
  rw [universallyClosed_iff_fieldAnalytification_of_isAlgClosed ℂ pX (𝟙 (Spec (.of ℂ))) pX heq,
    isTopUniversallyClosed_iff_isCompact_preimage ℂ pX (𝟙 (Spec (.of ℂ))) pX heq]
  have _ : Subsingleton (ComplexAnalytification (𝟙 (Spec (.of ℂ)))) :=
    baseAnalytification_subsingleton ℂ
  refine ⟨fun h ↦
    ⟨by simpa using h Set.univ (Set.Subsingleton.isCompact fun a _ b _ ↦ Subsingleton.elim a b)⟩,
    fun _ C _ ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty C with rfl | ⟨y, hy⟩
  · simp
  · have hCuniv : C = Set.univ := Set.eq_univ_of_forall fun y' ↦ Subsingleton.elim y y' ▸ hy
    simpa [hCuniv] using isCompact_univ

/-- Complete characterization for arbitrary morphisms between schemes locally of finite type over
`C` (dropping the a priori quasi-compactness assumption): `f` is universally closed if and only if
`f` is quasi-compact and `f^an` is topologically universally closed. -/
theorem universallyClosed_iff_quasiCompact_and_analytification
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    UniversallyClosed f ↔
      QuasiCompact f ∧ IsTopUniversallyClosed (complexAnalytificationMap f hf) :=
  ⟨fun _ ↦ ⟨inferInstance, universallyClosed_implies_analytification_universallyClosed pX pY f hf⟩,
   fun ⟨_, han⟩ ↦
     (universallyClosed_iff_fieldAnalytification_of_isAlgClosed ℂ pX pY f hf).mpr han⟩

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
      ¬ QuasiCompact f ∧ ¬ IsClosedMap f.base ∧ ¬ UniversallyClosed f := by
  let pt : ℕ → Scheme.{0} := fun _ ↦ Spec (.of ℂ)
  let X : Scheme.{0} := ∐ pt
  let Y : Scheme.{0} := Spec (.of (Polynomial ℂ))
  let pX : X ⟶ Spec (.of ℂ) := Sigma.desc fun _ : ℕ ↦ 𝟙 (Spec (.of ℂ))
  let pY : Y ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
  let fn : ∀ n : ℕ, pt n ⟶ Y :=
    fun n ↦ Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (n : ℂ)))
  let f : X ⟶ Y := Sigma.desc fn
  have hf : f ≫ pY = pX := Sigma.hom_ext _ _ fun n ↦ by
    simp only [f, pX, pY, fn, Sigma.ι_desc_assoc, Sigma.ι_desc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    have hid : (Polynomial.evalRingHom (n : ℂ)).comp (algebraMap ℂ (Polynomial ℂ)) =
        RingHom.id ℂ := RingHom.ext fun c ↦ Polynomial.eval_C
    rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  let ιn : ∀ n : ℕ, Spec (.of ℂ) ⟶ X := fun n ↦ Sigma.ι pt n
  have _ : ∀ n : ℕ, IsOpenImmersion (ιn n) := fun n ↦ inferInstance
  have hcovX : ⨆ n : ℕ, (ιn n).opensRange = ⊤ := top_le_iff.mp fun z _ ↦ by
    rcases (AlgebraicGeometry.sigmaOpenCover pt).exists_eq z with ⟨n, q, hq⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨n, q, hq⟩
  have _ : ∀ i : (AlgebraicGeometry.sigmaOpenCover pt).I₀,
      IsAffine ((AlgebraicGeometry.sigmaOpenCover pt).X i) := fun _ ↦
    (inferInstance : IsAffine (Spec (.of ℂ)))
  have hlftX : LocallyOfFiniteType pX :=
    (HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType)
      (AlgebraicGeometry.sigmaOpenCover pt)).mpr fun n ↦ by
        have hcomp : (AlgebraicGeometry.sigmaOpenCover pt).f n ≫ pX = 𝟙 (Spec (.of ℂ)) :=
          Sigma.ι_desc _ n
        rw [hcomp]
        exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)
          (f := 𝟙 (Spec (.of ℂ)))).mp inferInstance
  have hlftY : LocallyOfFiniteType pY := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ (Polynomial ℂ))
  have _ := hlftX
  have _ := hlftY
  have hlft_f : LocallyOfFiniteType f :=
    (locallyOfFinitePresentation_of_lft ℂ pX pY f hf).1
  have hι_disj : ∀ m n : ℕ, m ≠ n →
      Disjoint ((ιn m).opensRange : Set X) ((ιn n).opensRange : Set X) := by
    intro m n hmn
    rw [Set.disjoint_left]
    rintro _ ⟨qm, rfl⟩ ⟨qn, hq⟩
    let ind : X ⟶ Spec (.of (ℂ × ℂ)) := Sigma.desc fun k : ℕ ↦
      Spec.map (CommRingCat.ofHom (if k = m then RingHom.fst ℂ ℂ else RingHom.snd ℂ ℂ))
    have hm_eq : (ιn m ≫ ind).base qm = (ιn n ≫ ind).base qn := congrArg ind.base hq.symm
    have hqm : qm = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
    have hqn : qn = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
    subst hqm hqn
    simp only [ιn, ind, Sigma.ι_desc, ↓reduceIte, if_neg hmn.symm] at hm_eq
    have h10 := (SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hm_eq) ((1, 0) : ℂ × ℂ)).mpr
      (show (0 : ℂ) = 0 from rfl)
    exact one_ne_zero h10
  have hx_eq_ι : ∀ x : ComplexAnalytification pX,
      ∃! n : ℕ, x = ⟨ιn n, Sigma.ι_desc _ n⟩ := by
    intro x
    rcases TopologicalSpace.Opens.mem_iSup.mp
        (show toZariski ℂ pX x ∈ ⨆ n : ℕ, (ιn n).opensRange by rw [hcovX]; trivial) with ⟨n, q, hq⟩
    have hq_bot : q = ((⊥ : PrimeSpectrum ℂ) : Spec (.of ℂ)) := Subsingleton.elim _ _
    rw [hq_bot] at hq
    refine ⟨n, toZariski_injective ℂ pX hq.symm, fun m hm ↦ ?_⟩
    by_contra hmn
    have hmx : toZariski ℂ pX x = (ιn m).base (⊥ : PrimeSpectrum ℂ) :=
      congrArg (toZariski ℂ pX) hm
    exact Set.disjoint_left.mp (hι_disj m n hmn) ⟨(⊥ : PrimeSpectrum ℂ), hmx.symm⟩
      ⟨(⊥ : PrimeSpectrum ℂ), hq⟩
  have hXan_disc : DiscreteTopology (ComplexAnalytification pX) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    rcases hx_eq_ι x with ⟨n, rfl, _⟩
    have haff : IsAffineOpen (ιn n).opensRange := isAffineOpen_opensRange (ιn n)
    have hopen_chart : IsOpen {z : ComplexAnalytification pX |
        (⊤ : (Spec (.of ℂ)).Opens) ≤ z.1 ⁻¹ᵁ (ιn n).opensRange} := isOpen_chartSet ℂ pX haff
    convert hopen_chart using 1
    ext z
    change z = ⟨ιn n, Sigma.ι_desc _ n⟩ ↔ (⊤ : (Spec (.of ℂ)).Opens) ≤ z.1 ⁻¹ᵁ (ιn n).opensRange
    rw [top_le_preimage_iff]
    refine ⟨fun h ↦ by rw [h]; exact ⟨(⊥ : PrimeSpectrum ℂ), rfl⟩, fun ⟨q, hq⟩ ↦ ?_⟩
    have hqb : q = ((⊥ : PrimeSpectrum ℂ) : Spec (.of ℂ)) := Subsingleton.elim _ _
    rw [hqb] at hq
    exact toZariski_injective ℂ pX hq.symm
  let eY : ComplexAnalytification pY ≃ (Polynomial ℂ →ₐ[ℂ] ℂ) := affineAnalytificationEquiv ℂ _
  let cY : ComplexAnalytification pY → ℂ := fun y ↦ eY y Polynomial.X
  have hcY_emb : Topology.IsClosedEmbedding cY := by
    let π1 : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval (fun _ ↦ Polynomial.X)
    have hπ1 : Function.Surjective π1 := fun P ↦
      ⟨Polynomial.aeval (MvPolynomial.X 0) P, by
        induction P using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add, hp, hq]
        | monomial k c =>
          simp only [π1, Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow,
            MvPolynomial.aeval_X]
          exact Polynomial.C_mul_X_pow_eq_monomial⟩
    have hemb := (affinePresentation_isClosedEmbedding ℂ π1 hπ1).1
    let e1 : (Fin 1 → ℂ) ≃ₜ ℂ := Homeomorph.funUnique (Fin 1) ℂ
    have hceq : cY = e1 ∘ fun y j ↦ affineAnalytificationEquiv ℂ (Polynomial ℂ) y
        (π1 (MvPolynomial.X j)) := funext fun y ↦ by
      change eY y Polynomial.X = eY y (π1 (MvPolynomial.X 0))
      simp [π1]
    rw [hceq]
    exact e1.isClosedEmbedding.comp hemb
  have hcY_f : ∀ n : ℕ,
      cY (complexAnalytificationMap f hf ⟨ιn n, Sigma.ι_desc _ n⟩) = (n : ℂ) := by
    intro n
    have hfn : ιn n ≫ f = fn n := Sigma.ι_desc fn n
    change evalFieldSection ℂ (ιn n ≫ f) ⊤ le_top
      ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom Polynomial.X) = (n : ℂ)
    have hrec : ∀ (z₁ z₂ : Spec (.of ℂ) ⟶ Y), z₁ = z₂ →
        evalFieldSection ℂ z₁ ⊤ le_top
          ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom Polynomial.X) =
        evalFieldSection ℂ z₂ ⊤ le_top
          ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom Polynomial.X) := by
      intro z₁ _ h; subst h; rfl
    rw [hrec _ _ hfn, evalFieldSection_specMap]
    exact Polynomial.eval_X
  have hfan_inj : Function.Injective (complexAnalytificationMap f hf) := by
    intro x₁ x₂ h
    rcases hx_eq_ι x₁ with ⟨n₁, rfl, _⟩
    rcases hx_eq_ι x₂ with ⟨n₂, rfl, _⟩
    have hn : (n₁ : ℂ) = (n₂ : ℂ) := by rw [← hcY_f n₁, ← hcY_f n₂, h]
    rw [Nat.cast_inj.mp hn]
  have hfan_cl' : IsClosedMap (complexAnalytificationMap f hf) := by
    intro S _
    have hcrange : IsClosed (cY '' (complexAnalytificationMap f hf '' S)) := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro z hz
      let A := cY '' (complexAnalytificationMap f hf '' S)
      have hfin : (A ∩ Metric.closedBall z 1).Finite := by
        refine ((Set.finite_Iic (Nat.ceil (‖z‖ + 1))).image (Nat.cast : ℕ → ℂ)).subset ?_
        rintro _ ⟨⟨_, ⟨x, _, rfl⟩, rfl⟩, hball⟩
        rcases hx_eq_ι x with ⟨n, rfl, _⟩
        rw [hcY_f n] at hball ⊢
        refine ⟨n, Set.mem_Iic.mpr ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hball
        have hn : (n : ℝ) = ‖(n : ℂ)‖ := (Complex.norm_natCast n).symm
        have hleR : (n : ℝ) ≤ ‖z‖ + 1 :=
          calc (n : ℝ) = ‖((n : ℂ) - z) + z‖ := by rw [hn, sub_add_cancel]
            _ ≤ ‖(n : ℂ) - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ ‖z‖ + 1 := by linarith
        exact (Nat.cast_le (α := ℝ)).mp (hleR.trans (Nat.le_ceil (‖z‖ + 1)))
      have hcl_fin : IsClosed (A ∩ Metric.closedBall z 1) := hfin.isClosed
      have hz_not : z ∉ A ∩ Metric.closedBall z 1 := fun h ↦ hz h.1
      rcases Metric.isOpen_iff.mp hcl_fin.isOpen_compl z hz_not with ⟨ε, hε, hball⟩
      refine ⟨min ε 1, lt_min hε zero_lt_one, fun w hw hwA ↦ ?_⟩
      have hw1 : w ∈ Metric.closedBall z 1 :=
        Metric.mem_closedBall.mpr
          (le_of_lt (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)))
      have hwε : w ∈ Metric.ball z ε :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
      exact hball hwε ⟨hwA, hw1⟩
    exact hcY_emb.isInducing.isClosed_iff.mpr
      ⟨cY '' (complexAnalytificationMap f hf '' S), hcrange,
        Set.preimage_image_eq _ hcY_emb.injective⟩
  have hfan_uc : IsTopUniversallyClosed (complexAnalytificationMap f hf) := by
    rw [isTopUniversallyClosed_iff_closed_and_compact_fibers (complexAnalytificationMap f hf)]
    exact ⟨fieldAnalytificationMap_continuous ℂ f hf, hfan_cl',
      fun y ↦ (Set.Subsingleton.finite fun a ha b hb ↦
        hfan_inj (ha.trans hb.symm)).isCompact⟩
  have hfan_sep : IsTopSeparated (complexAnalytificationMap f hf) :=
    ⟨fieldAnalytificationMap_continuous ℂ f hf, by
      convert isClosed_univ
      exact Set.ext fun p ↦ iff_true_intro (hfan_inj p.2)⟩
  have hf_mono : Mono f := by
    have hf_inj : Function.Injective f.base := by
      intro z₁ z₂ hfz
      rcases TopologicalSpace.Opens.mem_iSup.mp
          (show z₁ ∈ ⨆ n : ℕ, (ιn n).opensRange by rw [hcovX]; trivial) with ⟨n₁, q₁, rfl⟩
      rcases TopologicalSpace.Opens.mem_iSup.mp
          (show z₂ ∈ ⨆ n : ℕ, (ιn n).opensRange by rw [hcovX]; trivial) with ⟨n₂, q₂, rfl⟩
      have hq₁ : q₁ = ((⊥ : PrimeSpectrum ℂ) : Spec (.of ℂ)) := Subsingleton.elim _ _
      have hq₂ : q₂ = ((⊥ : PrimeSpectrum ℂ) : Spec (.of ℂ)) := Subsingleton.elim _ _
      subst hq₁ hq₂
      have heq_an : complexAnalytificationMap f hf ⟨ιn n₁, Sigma.ι_desc _ n₁⟩ =
          complexAnalytificationMap f hf ⟨ιn n₂, Sigma.ι_desc _ n₂⟩ :=
        toZariski_injective ℂ pY hfz
      have heq_x := hfan_inj heq_an
      exact congrArg (toZariski ℂ pX) heq_x
    refine ⟨fun {Z} g₁ g₂ hgg ↦ ?_⟩
    have hbase : ∀ z : Z, g₁.base z = g₂.base z := fun z ↦
      hf_inj (show (g₁ ≫ f).base z = (g₂ ≫ f).base z by rw [hgg])
    have hcovZ : ⨆ n : ℕ, g₁ ⁻¹ᵁ (ιn n).opensRange = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hcovX]
      rfl
    have hUopen : ∀ n : ℕ, (g₁ ⁻¹ᵁ (ιn n).opensRange).ι ≫ g₁ =
        (g₁ ⁻¹ᵁ (ιn n).opensRange).ι ≫ g₂ := fun n ↦ by
      let Un := (ιn n).opensRange
      let l₁ : (g₁ ⁻¹ᵁ Un : Scheme) ⟶ Spec (.of ℂ) :=
        IsOpenImmersion.lift (ιn n) ((g₁ ⁻¹ᵁ Un).ι ≫ g₁) (by
          rintro _ ⟨u, rfl⟩; exact u.2)
      let l₂ : (g₁ ⁻¹ᵁ Un : Scheme) ⟶ Spec (.of ℂ) :=
        IsOpenImmersion.lift (ιn n) ((g₁ ⁻¹ᵁ Un).ι ≫ g₂) (by
          rintro _ ⟨u, rfl⟩
          change g₂.base u.1 ∈ Un
          rw [← hbase u.1]
          exact u.2)
      have hl₁ : l₁ ≫ ιn n = (g₁ ⁻¹ᵁ Un).ι ≫ g₁ := IsOpenImmersion.lift_fac _ _ _
      have hl₂ : l₂ ≫ ιn n = (g₁ ⁻¹ᵁ Un).ι ≫ g₂ := IsOpenImmersion.lift_fac _ _ _
      have hl_eq : l₁ = l₂ := by
        have h1 : l₁ = (g₁ ⁻¹ᵁ Un).ι ≫ g₁ ≫ pX := by
          rw [← Category.comp_id l₁, ← Sigma.ι_desc (fun _ : ℕ ↦ 𝟙 (Spec (.of ℂ))) n,
            ← Category.assoc, hl₁, Category.assoc]
        have h2 : l₂ = (g₁ ⁻¹ᵁ Un).ι ≫ g₂ ≫ pX := by
          rw [← Category.comp_id l₂, ← Sigma.ι_desc (fun _ : ℕ ↦ 𝟙 (Spec (.of ℂ))) n,
            ← Category.assoc, hl₂, Category.assoc]
        rw [h1, h2, ← hf, ← Category.assoc g₁, ← Category.assoc g₂, hgg]
      rw [← hl₁, ← hl₂, hl_eq]
    exact Scheme.Cover.hom_ext (Z.openCoverOfIsOpenCover _ hcovZ) g₁ g₂ hUopen
  have hf_sep : IsSeparated f := inferInstance
  have hnot_qc : ¬ QuasiCompact f := by
    intro hqc
    have hcomp : IsCompact (Set.univ : Set X) := by
      simpa using hqc.isCompact_preimage (Set.univ : Set Y) isOpen_univ isCompact_univ
    rcases hcomp.elim_finite_subcover (fun n : ℕ ↦ ((ιn n).opensRange : Set X))
        (fun n ↦ (ιn n).opensRange.2)
        (fun z _ ↦ Set.mem_iUnion.mpr (TopologicalSpace.Opens.mem_iSup.mp
          (show z ∈ ⨆ n : ℕ, (ιn n).opensRange by rw [hcovX]; trivial))) with ⟨S, hScov⟩
    let N := S.sup id + 1
    have hmem := Set.mem_iUnion₂.mp (hScov (Set.mem_univ ((ιn N).base (⊥ : PrimeSpectrum ℂ))))
    rcases hmem with ⟨m, hmS, hNm⟩
    have hmN : m ≠ N := ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hmS))
    exact Set.disjoint_left.mp (hι_disj m N hmN) hNm ⟨(⊥ : PrimeSpectrum ℂ), rfl⟩
  have hnot_cl : ¬ IsClosedMap f.base := by
    intro hcl
    have himg_cl : IsClosed (f.base '' (Set.univ : Set X)) := hcl Set.univ isClosed_univ
    rcases (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp himg_cl with ⟨I, hI⟩
    have hbot_not : (⊥ : PrimeSpectrum (Polynomial ℂ)) ∉ f.base '' Set.univ := by
      rintro ⟨z, _, hfz⟩
      rcases TopologicalSpace.Opens.mem_iSup.mp
          (show z ∈ ⨆ n : ℕ, (ιn n).opensRange by rw [hcovX]; trivial) with ⟨n, q, rfl⟩
      have hq : q = ((⊥ : PrimeSpectrum ℂ) : Spec (.of ℂ)) := Subsingleton.elim _ _
      subst hq
      have hfn : (ιn n ≫ f).base (⊥ : PrimeSpectrum ℂ) = (⊥ : PrimeSpectrum (Polynomial ℂ)) := hfz
      rw [Sigma.ι_desc fn n] at hfn
      have hmem : Polynomial.X - Polynomial.C (n : ℂ) ∈
          (((fn n).base (⊥ : PrimeSpectrum ℂ)) : PrimeSpectrum (Polynomial ℂ)).asIdeal := by
        change Polynomial.eval (n : ℂ) (Polynomial.X - Polynomial.C (n : ℂ)) = 0
        simp
      rw [hfn] at hmem
      have h0 : (Polynomial.X - Polynomial.C (n : ℂ) : Polynomial ℂ) = 0 :=
        Ideal.mem_bot.mp hmem
      exact Polynomial.X_sub_C_ne_zero (n : ℂ) h0
    have hI_ne : ∃ P ∈ I, P ≠ (0 : Polynomial ℂ) := by
      by_contra hall
      apply hbot_not
      rw [hI]
      intro P hP
      have h0 : P = 0 := Classical.not_not.mp fun hne ↦ hall ⟨P, hP, hne⟩
      rw [h0]
      exact Ideal.zero_mem _
    rcases hI_ne with ⟨P, hPI, hPne⟩
    have hroots : ∀ n : ℕ, (n : ℂ) ∈ (P.roots.toFinset : Set ℂ) := fun n ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      have hmem : (fn n).base (⊥ : PrimeSpectrum ℂ) ∈ f.base '' Set.univ :=
        ⟨(ιn n).base (⊥ : PrimeSpectrum ℂ), trivial, by
          change (ιn n ≫ f).base (⊥ : PrimeSpectrum ℂ) = (fn n).base (⊥ : PrimeSpectrum ℂ)
          rw [Sigma.ι_desc]⟩
      rw [hI] at hmem
      exact hmem hPI
    have hinf : (Set.range (Nat.cast : ℕ → ℂ)).Infinite :=
      Set.infinite_range_of_injective Nat.cast_injective
    exact hinf (P.roots.toFinset.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact hroots n))
  have hnot_uc : ¬ UniversallyClosed f := fun huc ↦
    hnot_qc (by have _ := huc; exact inferInstance)
  exact ⟨X, Y, pX, pY, f, hf, hlftX, hlftY, hlft_f, hf_sep, hfan_uc, hfan_sep,
    hnot_qc, hnot_cl, hnot_uc⟩

/-! ### Comparison trinity, single-valuation-ring properness, and non-separated witnesses -/

/-- Unconditional preservation of separatedness: for every topological `T1` field `K` (with
continuous inversion) and every separated morphism `f : X -> Y` of arbitrary `K`-schemes, the
induced map `f(K) : X(K) -> Y(K)` is topologically separated. -/
theorem isSeparated_preserved (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [IsSeparated f] :
    IsTopSeparated (fieldAnalytificationMap K f hf) := by
  refine ⟨fieldAnalytificationMap_continuous K f hf, ?_⟩
  let e := pullbackAnalytificationHomeomorph K f f hf hf
  have hdiag_cl : IsClosed (Set.range (pullback.diagonal f).base) :=
    (pullback.diagonal f).isClosedEmbedding.isClosed_range
  have hpre_cl : IsClosed
      (toZariski K (pullback.fst f f ≫ pX) ⁻¹' Set.range (pullback.diagonal f).base) :=
    hdiag_cl.preimage (toZariski_continuous K (pullback.fst f f ≫ pX))
  suffices hset : e ⁻¹'
      {q : {r : FieldAnalytification K pX × FieldAnalytification K pX //
          fieldAnalytificationMap K f hf r.1 = fieldAnalytificationMap K f hf r.2} |
        q.1.1 = q.1.2} =
      toZariski K (pullback.fst f f ≫ pX) ⁻¹' Set.range (pullback.diagonal f).base by
    exact e.isClosed_preimage.mp (hset ▸ hpre_cl)
  ext z
  constructor
  · intro (heq : (e z).1.1 = (e z).1.2)
    have hfst : z.1 ≫ pullback.fst f f = z.1 ≫ pullback.snd f f := congrArg Subtype.val heq
    have hfac : z.1 = (z.1 ≫ pullback.fst f f) ≫ pullback.diagonal f :=
      pullback.hom_ext
        (by simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id])
        (by simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, hfst])
    refine ⟨(z.1 ≫ pullback.fst f f).base (⊥ : PrimeSpectrum K), ?_⟩
    change ((z.1 ≫ pullback.fst f f) ≫ pullback.diagonal f).base (⊥ : PrimeSpectrum K) =
      z.1.base (⊥ : PrimeSpectrum K)
    rw [← hfac]
  · rintro ⟨w, hw⟩
    have hw' : (pullback.diagonal f).base w = z.1.base (⊥ : PrimeSpectrum K) := hw
    have hfst : (pullback.fst f f).base (z.1.base (⊥ : PrimeSpectrum K)) = w :=
      hw' ▸ congrArg (fun h ↦ h.base w) (pullback.diagonal_fst f)
    have hsnd : (pullback.snd f f).base (z.1.base (⊥ : PrimeSpectrum K)) = w :=
      hw' ▸ congrArg (fun h ↦ h.base w) (pullback.diagonal_snd f)
    exact toZariski_injective K pX (hfst.trans hsnd.symm)

private lemma quasiCompact_diagonal_of_lft (K : Type) [Field K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX] (f : X ⟶ Y) :
    QuasiCompact (pullback.diagonal f) := by
  refine ⟨fun W _ hWqc ↦ ?_⟩
  have hcov : ∀ z ∈ W, ∃ U : {V : X.Opens // IsAffineOpen V},
      (pullback.fst f f).base z ∈ (U.1 : Set X) := by
    intro z _
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show (pullback.fst f f).base z ∈ (⊤ : X.Opens) from trivial) with ⟨U, hU, hzU, _⟩
    exact ⟨⟨U, hU⟩, hzU⟩
  rcases hWqc.elim_finite_subcover
    (fun U : {V : X.Opens // IsAffineOpen V} ↦ (pullback.fst f f).base ⁻¹' (U.1 : Set X))
    (fun U ↦ U.1.2.preimage (pullback.fst f f).continuous)
    (fun z hz ↦ Set.mem_iUnion.mpr (hcov z hz)) with ⟨s, hs⟩
  have hdecomp : (pullback.diagonal f).base ⁻¹' W =
      ⋃ U ∈ s, ((pullback.diagonal f).base ⁻¹' W ∩ (U.1 : Set X)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    rcases Set.mem_iUnion₂.mp (hs hx) with ⟨U, hUs, hxU⟩
    refine ⟨U, hUs, hx, ?_⟩
    have heq : (pullback.fst f f).base ((pullback.diagonal f).base x) = x :=
      congrArg (fun h ↦ h.base x) (pullback.diagonal_fst f)
    exact heq ▸ hxU
  rw [hdecomp]
  refine s.isCompact_biUnion fun U _ ↦ ?_
  have hUaff : IsAffineOpen U.1 := U.2
  let _ : Algebra K Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appLE ⊤ U.1 le_top).hom.toAlgebra
  have _ : Algebra.FiniteType K Γ(X, U.1) := affineOpen_algebra_finiteType K pX hUaff
  have _ : IsNoetherianRing Γ(X, U.1) := Algebra.FiniteType.isNoetherianRing K Γ(X, U.1)
  have _ : TopologicalSpace.NoetherianSpace (Spec (.of Γ(X, U.1))) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum Γ(X, U.1)))
  let S : Set (Spec (.of Γ(X, U.1))) :=
    hUaff.fromSpec.base ⁻¹' ((pullback.diagonal f).base ⁻¹' W)
  have hSqc : IsCompact S := TopologicalSpace.NoetherianSpace.isCompact S
  have himg : hUaff.fromSpec.base '' S = (pullback.diagonal f).base ⁻¹' W ∩ (U.1 : Set X) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hmem : hUaff.fromSpec.base q ∈ hUaff.fromSpec.opensRange := ⟨q, rfl⟩
      rw [hUaff.opensRange_fromSpec] at hmem
      exact ⟨hq, hmem⟩
    · rintro ⟨hxW, hxU⟩
      have hmem : x ∈ hUaff.fromSpec.opensRange := by rwa [hUaff.opensRange_fromSpec]
      rcases hmem with ⟨q, rfl⟩
      exact ⟨q, hxW, rfl⟩
  rw [← himg]
  exact hSqc.image hUaff.fromSpec.continuous

/-- Separatedness comparison over any locally compact algebraically closed nontrivially normed
field `K` (SGA 1, Expose XII, Proposition 3.1): a `K`-morphism `f : X -> Y` between `K`-schemes
locally of finite type (with no quasi-compactness hypothesis on `f`) is separated if and only if
`f(K) : X(K) -> Y(K)` is topologically separated. -/
theorem isSeparated_iff_fieldAnalytification_of_isAlgClosed (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    IsSeparated f ↔ IsTopSeparated (fieldAnalytificationMap K f hf) := by
  refine ⟨fun _ ↦ isSeparated_preserved K pX pY f hf, fun hsep ↦ ?_⟩
  have _ : LocallyOfFiniteType f := (locallyOfFinitePresentation_of_lft K pX pY f hf).1
  have _ : LocallyOfFiniteType (pullback.fst f f ≫ pX) := inferInstance
  have hdiag_comp : pullback.diagonal f ≫ (pullback.fst f f ≫ pX) = pX := by
    rw [← Category.assoc, pullback.diagonal_fst, Category.id_comp]
  have _ : LocallyOfFinitePresentation (pullback.diagonal f) :=
    (locallyOfFinitePresentation_of_lft K pX (pullback.fst f f ≫ pX) (pullback.diagonal f)
      hdiag_comp).2
  have _ : QuasiCompact (pullback.diagonal f) := quasiCompact_diagonal_of_lft K pX f
  have hlc : IsLocallyConstructible (Set.range (pullback.diagonal f).base) := by
    rw [← Set.image_univ]
    exact (pullback.diagonal f).isLocallyConstructible_image .univ
  let e := pullbackAnalytificationHomeomorph K f f hf hf
  have hset : toZariski K (pullback.fst f f ≫ pX) ⁻¹' Set.range (pullback.diagonal f).base =
      e ⁻¹' {q : {r : FieldAnalytification K pX × FieldAnalytification K pX //
          fieldAnalytificationMap K f hf r.1 = fieldAnalytificationMap K f hf r.2} |
        q.1.1 = q.1.2} := by
    ext z
    constructor
    · rintro ⟨w, hw⟩
      have hw' : (pullback.diagonal f).base w = z.1.base (⊥ : PrimeSpectrum K) := hw
      have hfst : (pullback.fst f f).base (z.1.base (⊥ : PrimeSpectrum K)) = w :=
        hw' ▸ congrArg (fun h ↦ h.base w) (pullback.diagonal_fst f)
      have hsnd : (pullback.snd f f).base (z.1.base (⊥ : PrimeSpectrum K)) = w :=
        hw' ▸ congrArg (fun h ↦ h.base w) (pullback.diagonal_snd f)
      exact toZariski_injective K pX (hfst.trans hsnd.symm)
    · intro (heq : (e z).1.1 = (e z).1.2)
      have hfst : z.1 ≫ pullback.fst f f = z.1 ≫ pullback.snd f f := congrArg Subtype.val heq
      have hfac : z.1 = (z.1 ≫ pullback.fst f f) ≫ pullback.diagonal f :=
        pullback.hom_ext
          (by simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id])
          (by simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, hfst])
      refine ⟨(z.1 ≫ pullback.fst f f).base (⊥ : PrimeSpectrum K), ?_⟩
      change ((z.1 ≫ pullback.fst f f) ≫ pullback.diagonal f).base (⊥ : PrimeSpectrum K) =
        z.1.base (⊥ : PrimeSpectrum K)
      rw [← hfac]
  have hpre_cl : IsClosed
      (toZariski K (pullback.fst f f ≫ pX) ⁻¹' Set.range (pullback.diagonal f).base) := by
    rw [hset]
    exact hsep.2.preimage e.continuous
  have hcl : IsClosed (Set.range (pullback.diagonal f).base) :=
    (isClosed_iff_analytification_isClosed_of_isLocallyConstructible K
      (pullback.fst f f ≫ pX) hlc).mpr hpre_cl
  exact ⟨IsClosedImmersion.of_isPreimmersion (pullback.diagonal f) hcl⟩

private lemma hasCountableUltraUniqueness_of_isSeparated (K : Type) [NormedField K]
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated f] :
    HasCountableUltraUniqueness K f := by
  intro l₁ l₂ hgen hcomp
  let R := CountableUltraRing K
  let F := CountableUltraField K
  let incl : Spec (.of F) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R F))
  have _ : IsDomain R := Function.Injective.isDomain
    (Subalgebra.val (boundedUltraSubalgebra K natNonprincipalUltrafilter)).toRingHom
    Subtype.val_injective
  have hinj : Function.Injective (algebraMap R F) := Subtype.val_injective
  have hbot : incl.base (⊥ : PrimeSpectrum F) = (⊥ : PrimeSpectrum R) :=
    PrimeSpectrum.ext (Ideal.ext fun _ ↦
      (Ideal.mem_bot.trans ⟨fun h ↦ hinj (h.trans (map_zero _).symm),
        fun h ↦ h.symm ▸ map_zero _⟩).trans Ideal.mem_bot.symm)
  have _ : IsDominant incl := ⟨by
    intro q
    rw [mem_closure_iff]
    intro O hO hqO
    have hspec : ((⊥ : PrimeSpectrum R) : Spec (.of R)) ⤳ q :=
      (PrimeSpectrum.le_iff_specializes ⊥ q).mp bot_le
    exact ⟨(⊥ : PrimeSpectrum R), hspec.mem_open hO hqO, ⟨(⊥ : PrimeSpectrum F), hbot⟩⟩⟩
  exact ext_of_isDominant_of_isSeparated f hcomp incl hgen

private lemma seq_eval_tendsto (K : Type) [Field K] [TopologicalSpace K]
    {X : Scheme.{0}} {pX : X ⟶ Spec (.of K)} {U : X.Opens}
    (zpt : ℕ → {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U})
    (x : FieldAnalytification K pX) (hxU : (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U)
    (htend : Tendsto (fun n ↦ (zpt n).1) (natNonprincipalUltrafilter : Filter ℕ) (𝓝 x))
    (hEmb : @Topology.IsOpenEmbedding _ _ (fieldChartTopology K pX U)
      (instTopologicalSpaceFieldAnalytification K pX) Subtype.val)
    (a : Γ(X, U)) :
    Tendsto (fun n ↦ evalFieldSection K (zpt n).1.1 U (zpt n).2 a)
      (natNonprincipalUltrafilter : Filter ℕ) (𝓝 (evalFieldSection K x.1 U hxU a)) := by
  rw [tendsto_def]
  intro O hO
  rcases mem_nhds_iff.mp hO with ⟨O₀, hO₀O, hO₀open, hxO₀⟩
  have hcO₀ : @IsOpen _ (fieldChartTopology K pX U)
      {w | evalFieldSection K w.1.1 U w.2 a ∈ O₀} :=
    @IsOpen.preimage _ _ (fieldChartTopology K pX U) _
      (fun w ↦ evalFieldSection K w.1.1 U w.2 a)
      (@Continuous.comp _ _ _ (fieldChartTopology K pX U) Pi.topologicalSpace _ _ _
        (continuous_apply a) continuous_induced_dom) O₀ hO₀open
  have hglob : IsOpen (Subtype.val ''
      {w : {w : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ w.1 ⁻¹ᵁ U} |
        evalFieldSection K w.1.1 U w.2 a ∈ O₀}) :=
    openEmb_isOpenMap (fieldChartTopology K pX U) _ hEmb _ hcO₀
  have hpre := tendsto_def.mp htend _ (hglob.mem_nhds ⟨⟨x, hxU⟩, hxO₀, rfl⟩)
  refine Filter.mem_of_superset hpre fun n ⟨w, hwO₀, hwn⟩ ↦ ?_
  have hrec : ∀ (s₁ s₂ : Spec (.of K) ⟶ X) (h : s₁ = s₂)
      (h₁ : (⊤ : (Spec (.of K)).Opens) ≤ s₁ ⁻¹ᵁ U)
      (h₂ : (⊤ : (Spec (.of K)).Opens) ≤ s₂ ⁻¹ᵁ U),
      evalFieldSection K s₁ U h₁ a = evalFieldSection K s₂ U h₂ a := by
    intro s₁ _ h _ _; subst h; rfl
  have hev := hrec w.1.1 (zpt n).1.1 (congrArg Subtype.val hwn) w.2 (zpt n).2
  change evalFieldSection K (zpt n).1.1 U (zpt n).2 a ∈ O
  exact hO₀O (hev ▸ hwO₀)

private noncomputable def seqUltraRingHom (K : Type) [NormedField K] [ProperSpace K]
    {X : Scheme.{0}} {pX : X ⟶ Spec (.of K)} {U : X.Opens}
    (zpt : ℕ → {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U})
    (x : FieldAnalytification K pX) (hxU : (⊤ : (Spec (.of K)).Opens) ≤ x.1 ⁻¹ᵁ U)
    (htend : Tendsto (fun n ↦ (zpt n).1) (natNonprincipalUltrafilter : Filter ℕ) (𝓝 x))
    (hEmb : @Topology.IsOpenEmbedding _ _ (fieldChartTopology K pX U)
      (instTopologicalSpaceFieldAnalytification K pX) Subtype.val) :
    Γ(X, U) →+* CountableUltraRing K :=
  let 𝒰 := natNonprincipalUltrafilter
  let za : Γ(X, U) → ℕ → K := fun a n ↦ evalFieldSection K (zpt n).1.1 U (zpt n).2 a
  have ha_mem : ∀ a : Γ(X, U),
      Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) (za a) ∈ boundedUltraSubalgebra K 𝒰 := fun a ↦ by
    have hbd : {n : ℕ | ‖za a n‖ < ‖evalFieldSection K x.1 U hxU a‖ + 1} ∈ (𝒰 : Filter ℕ) :=
      tendsto_def.mp (seq_eval_tendsto K zpt x hxU htend hEmb a).norm _
        (Iio_mem_nhds (lt_add_one _))
    exact ⟨za a, ‖evalFieldSection K x.1 U hxU a‖ + 1, rfl,
      Filter.mem_of_superset hbd fun _ (hn : ‖za a _‖ < _) ↦ le_of_lt hn⟩
  { toFun := fun a ↦ ⟨Ideal.Quotient.mk (ultraZeroIdeal K 𝒰) (za a), ha_mem a⟩
    map_one' := Subtype.ext (by
      change Ideal.Quotient.mk _ (fun n ↦ evalFieldRingHom K (zpt n).1.1 U (zpt n).2 1) = 1
      simp only [map_one]; rfl)
    map_zero' := Subtype.ext (by
      change Ideal.Quotient.mk _ (fun n ↦ evalFieldRingHom K (zpt n).1.1 U (zpt n).2 0) = 0
      simp only [map_zero]; rfl)
    map_add' := fun a₁ a₂ ↦ Subtype.ext (by
      change Ideal.Quotient.mk _
        (fun n ↦ evalFieldRingHom K (zpt n).1.1 U (zpt n).2 (a₁ + a₂)) = _
      simp only [map_add]; rfl)
    map_mul' := fun a₁ a₂ ↦ Subtype.ext (by
      change Ideal.Quotient.mk _
        (fun n ↦ evalFieldRingHom K (zpt n).1.1 U (zpt n).2 (a₁ * a₂)) = _
      simp only [map_mul]; rfl) }

private lemma seqUltraRingHom_generic_eq (K : Type) [NormedField K] [ProperSpace K]
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of K)) [LocallyOfFiniteType pX]
    {U₁ U₂ : X.Opens} (hU₁aff : IsAffineOpen U₁) (hU₂aff : IsAffineOpen U₂)
    (z : ℕ → FieldAnalytification K pX)
    (hz1 : ∀ n, (⊤ : (Spec (.of K)).Opens) ≤ (z n).1 ⁻¹ᵁ U₁)
    (hz2 : ∀ n, (⊤ : (Spec (.of K)).Opens) ≤ (z n).1 ⁻¹ᵁ U₂)
    (θ₁ : Γ(X, U₁) →+* CountableUltraRing K) (θ₂ : Γ(X, U₂) →+* CountableUltraRing K)
    (hθ₁ : ∀ a, (θ₁ a).1 = Ideal.Quotient.mk (ultraZeroIdeal K natNonprincipalUltrafilter)
      (fun n ↦ evalFieldSection K (z n).1 U₁ (hz1 n) a))
    (hθ₂ : ∀ a, (θ₂ a).1 = Ideal.Quotient.mk (ultraZeroIdeal K natNonprincipalUltrafilter)
      (fun n ↦ evalFieldSection K (z n).1 U₂ (hz2 n) a)) :
    let incl : Spec (.of (CountableUltraField K)) ⟶ Spec (.of (CountableUltraRing K)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (CountableUltraRing K) (CountableUltraField K)))
    incl ≫ Spec.map (CommRingCat.ofHom θ₁) ≫ hU₁aff.fromSpec =
      incl ≫ Spec.map (CommRingCat.ofHom θ₂) ≫ hU₂aff.fromSpec := by
  intro incl
  let 𝒰 := natNonprincipalUltrafilter
  let φ₁ : Γ(X, U₁) →+* CountableUltraField K :=
    (algebraMap (CountableUltraRing K) (CountableUltraField K)).comp θ₁
  let q₁ : PrimeSpectrum Γ(X, U₁) :=
    (Spec.map (CommRingCat.ofHom φ₁)).base (⊥ : PrimeSpectrum (CountableUltraField K))
  have hp₁U₁ : hU₁aff.fromSpec.base q₁ ∈ U₁ := by
    have hm : hU₁aff.fromSpec.base q₁ ∈ hU₁aff.fromSpec.opensRange := ⟨q₁, rfl⟩
    rwa [hU₁aff.opensRange_fromSpec] at hm
  have hp₁U₂ : hU₁aff.fromSpec.base q₁ ∈ U₂ := by
    by_contra hnot
    have hpre_cl : IsClosed ((hU₁aff.fromSpec.base ⁻¹' (U₂ : Set X))ᶜ) :=
      (U₂.2.preimage hU₁aff.fromSpec.continuous).isClosed_compl
    rcases (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hpre_cl with ⟨J, hJ⟩
    have hqmem : q₁ ∈ PrimeSpectrum.zeroLocus (J : Set Γ(X, U₁)) := by
      rw [← hJ]; exact hnot
    have hall : ∀ n : ℕ, ∃ a ∈ J, evalFieldSection K (z n).1 U₁ (hz1 n) a ≠ 0 := fun n ↦ by
      by_contra hnone
      have hzn : ((Spec.map (CommRingCat.ofHom
          (evalFieldRingHom K (z n).1 U₁ (hz1 n)))).base (⊥ : PrimeSpectrum K) :
          PrimeSpectrum Γ(X, U₁)) ∈ PrimeSpectrum.zeroLocus (J : Set Γ(X, U₁)) :=
        fun a ha ↦ Classical.not_not.mp fun hne ↦ hnone ⟨a, ha, hne⟩
      have hnotU₂ : (Spec.map (CommRingCat.ofHom
          (evalFieldRingHom K (z n).1 U₁ (hz1 n)))).base (⊥ : PrimeSpectrum K) ∈
          (hU₁aff.fromSpec.base ⁻¹' (U₂ : Set X))ᶜ := by
        rw [hJ]; exact hzn
      apply hnotU₂
      have hfac := factor_through_affineOpen hU₁aff (z n).1 (hz1 n)
      change (Spec.map ((z n).1.appLE U₁ ⊤ (hz1 n) ≫ (Scheme.ΓSpecIso (.of K)).hom) ≫
        hU₁aff.fromSpec).base (⊥ : PrimeSpectrum K) ∈ (U₂ : Set X)
      rw [← hfac]
      exact (top_le_preimage_iff K (z n).1 U₂).mp (hz2 n)
    let _ : Algebra K Γ(X, U₁) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appLE ⊤ U₁ le_top).hom.toAlgebra
    have _ : Algebra.FiniteType K Γ(X, U₁) := affineOpen_algebra_finiteType K pX hU₁aff
    have _ : IsNoetherianRing Γ(X, U₁) := Algebra.FiniteType.isNoetherianRing K Γ(X, U₁)
    rcases (isNoetherian_def.mp inferInstance : ∀ I : Ideal Γ(X, U₁), I.FG) J with ⟨s, hs⟩
    have huniv :
        (⋃ a ∈ (s : Set Γ(X, U₁)),
          {n : ℕ | evalFieldSection K (z n).1 U₁ (hz1 n) a ≠ 0}) ∈ (𝒰 : Filter ℕ) := by
      refine Filter.mem_of_superset Filter.univ_mem fun n _ ↦ ?_
      simp only [Set.mem_iUnion, Finset.mem_coe]
      by_contra hnone
      rcases hall n with ⟨b, hbJ, hbnz⟩
      rw [← hs] at hbJ
      have hsub : Ideal.span (s : Set Γ(X, U₁)) ≤
          RingHom.ker (evalFieldRingHom K (z n).1 U₁ (hz1 n)) :=
        Ideal.span_le.mpr fun a ha ↦ Classical.not_not.mp fun hne ↦ hnone ⟨a, ha, hne⟩
      exact hbnz (hsub hbJ)
    rcases (Ultrafilter.finite_biUnion_mem_iff s.finite_toSet).mp huniv with ⟨a, has, hamem⟩
    have haJ : a ∈ J := by rw [← hs]; exact Ideal.subset_span has
    have hφa : (θ₁ a).1 = 0 := hqmem haJ
    rw [hθ₁ a] at hφa
    have hzmem : {n : ℕ | evalFieldSection K (z n).1 U₁ (hz1 n) a = 0} ∈ (𝒰 : Filter ℕ) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hφa
    rcases Filter.nonempty_of_mem (Filter.inter_mem hamem hzmem) with ⟨_, hne, heq⟩
    exact hne heq
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (U := U₁ ⊓ U₂) ⟨hp₁U₁, hp₁U₂⟩ with ⟨U₀, hU₀, hp₁U₀, hU₀le⟩
  have hU₀aff : IsAffineOpen U₀ := hU₀
  have hU₀₁ : U₀ ≤ U₁ := hU₀le.trans inf_le_left
  have hU₀₂ : U₀ ≤ U₂ := hU₀le.trans inf_le_right
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      (PrimeSpectrum.isBasis_basic_opens (R := Γ(X, U₁)))
      (U := hU₁aff.fromSpec ⁻¹ᵁ U₀) hp₁U₀ with ⟨_, ⟨a₀, rfl⟩, hp₁a₀, ha₀_pre⟩
  have hφ₁a₀ : (θ₁ a₀).1 ≠ 0 := hp₁a₀
  rw [hθ₁ a₀] at hφ₁a₀
  have ha₀_nz : {n : ℕ | evalFieldSection K (z n).1 U₁ (hz1 n) a₀ ≠ 0} ∈ (𝒰 : Filter ℕ) :=
    (Ultrafilter.mem_or_compl_mem 𝒰
      {n : ℕ | evalFieldSection K (z n).1 U₁ (hz1 n) a₀ = 0}).resolve_left
      fun hz ↦ hφ₁a₀ (Ideal.Quotient.eq_zero_iff_mem.mpr hz)
  have hzU₀ : ∀ n, evalFieldSection K (z n).1 U₁ (hz1 n) a₀ ≠ 0 →
      (⊤ : (Spec (.of K)).Opens) ≤ (z n).1 ⁻¹ᵁ U₀ := fun n hnz ↦ by
    rw [top_le_preimage_iff]
    have hfac := factor_through_affineOpen hU₁aff (z n).1 (hz1 n)
    have hmem : hU₁aff.fromSpec.base
        ((Spec.map ((z n).1.appLE U₁ ⊤ (hz1 n) ≫ (Scheme.ΓSpecIso (.of K)).hom)).base
          (⊥ : PrimeSpectrum K)) ∈ U₀ := ha₀_pre hnz
    exact hfac.symm ▸ hmem
  rcases Filter.nonempty_of_mem ha₀_nz with ⟨n₀, hn₀⟩
  let ev₀ : ℕ → Γ(X, U₀) →+* K := fun n ↦
    @dite (Γ(X, U₀) →+* K) ((⊤ : (Spec (.of K)).Opens) ≤ (z n).1 ⁻¹ᵁ U₀)
      (Classical.propDecidable _)
      (fun hn ↦ evalFieldRingHom K (z n).1 U₀ hn)
      (fun _ ↦ evalFieldRingHom K (z n₀).1 U₀ (hzU₀ n₀ hn₀))
  let φ₀ : Γ(X, U₀) →+* CountableUltraField K :=
    (Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)).comp (RingHom.pi ev₀)
  have hfac₁ : incl ≫ Spec.map (CommRingCat.ofHom θ₁) ≫ hU₁aff.fromSpec =
      Spec.map (CommRingCat.ofHom φ₀) ≫ hU₀aff.fromSpec := by
    rw [(hU₁aff.map_fromSpec hU₀aff (homOfLE hU₀₁).op).symm, ← Category.assoc, ← Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ hU₁aff.fromSpec) (congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun a ↦ ?_)))
    change (θ₁ a).1 = φ₀ ((X.presheaf.map (homOfLE hU₀₁).op).hom a)
    rw [hθ₁ a]
    refine Ideal.Quotient.eq.mpr (Filter.mem_of_superset ha₀_nz fun n hnz ↦ ?_)
    have hn := hzU₀ n hnz
    change evalFieldSection K (z n).1 U₁ (hz1 n) a -
      ev₀ n ((X.presheaf.map (homOfLE hU₀₁).op).hom a) = 0
    have hev : ev₀ n = evalFieldRingHom K (z n).1 U₀ hn := dif_pos hn
    rw [hev, evalFieldRingHom_apply, evalFieldSection_res, sub_self]
  have hfac₂ : incl ≫ Spec.map (CommRingCat.ofHom θ₂) ≫ hU₂aff.fromSpec =
      Spec.map (CommRingCat.ofHom φ₀) ≫ hU₀aff.fromSpec := by
    rw [(hU₂aff.map_fromSpec hU₀aff (homOfLE hU₀₂).op).symm, ← Category.assoc, ← Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ hU₂aff.fromSpec) (congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun a ↦ ?_)))
    change (θ₂ a).1 = φ₀ ((X.presheaf.map (homOfLE hU₀₂).op).hom a)
    rw [hθ₂ a]
    refine Ideal.Quotient.eq.mpr (Filter.mem_of_superset ha₀_nz fun n hnz ↦ ?_)
    have hn := hzU₀ n hnz
    change evalFieldSection K (z n).1 U₂ (hz2 n) a -
      ev₀ n ((X.presheaf.map (homOfLE hU₀₂).op).hom a) = 0
    have hev : ev₀ n = evalFieldRingHom K (z n).1 U₀ hn := dif_pos hn
    rw [hev, evalFieldRingHom_apply, evalFieldSection_res, sub_self]
  exact hfac₁.trans hfac₂.symm

private lemma isTopSeparated_of_hasCountableUltraUniqueness (K : Type)
    [NormedField K] [ProperSpace K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] (f : X ⟶ Y) (hf : f ≫ pY = pX)
    (huniq : HasCountableUltraUniqueness K f) :
    IsTopSeparated (fieldAnalytificationMap K f hf) := by
  let g := fieldAnalytificationMap K f hf
  refine ⟨fieldAnalytificationMap_continuous K f hf, ?_⟩
  let E := {q : FieldAnalytification K pX × FieldAnalytification K pX // g q.1 = g q.2}
  let Δ : Set E := {q : E | q.1.1 = q.1.2}
  rw [← closure_subset_iff_isClosed]
  intro q₀ hq₀
  let x₁ := q₀.1.1
  let x₂ := q₀.1.2
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show (g x₁).1.base (⊥ : PrimeSpectrum K) ∈ (⊤ : Y.Opens) from trivial) with
    ⟨V, hV, hy₁V, _⟩
  have hVaff : IsAffineOpen V := hV
  have hy₂V : (g x₂).1.base (⊥ : PrimeSpectrum K) ∈ V := by
    have hqeq : g x₁ = g x₂ := q₀.2
    rwa [← hqeq]
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (U := f ⁻¹ᵁ V) hy₁V with ⟨U₁, hU₁, hx₁U₁, hU₁V⟩
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (U := f ⁻¹ᵁ V) hy₂V with ⟨U₂, hU₂, hx₂U₂, hU₂V⟩
  have hU₁aff : IsAffineOpen U₁ := hU₁
  have hU₂aff : IsAffineOpen U₂ := hU₂
  have hEmb₁ := affineChart_isOpenEmbedding K pX hU₁aff
  have hEmb₂ := affineChart_isOpenEmbedding K pX hU₂aff
  let O₁ : Set (FieldAnalytification K pX) :=
    Set.range (Subtype.val :
      {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U₁} → _)
  let O₂ : Set (FieldAnalytification K pX) :=
    Set.range (Subtype.val :
      {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U₂} → _)
  have hO₁open : IsOpen O₁ :=
    @Topology.IsOpenEmbedding.isOpen_range _ _ (fieldChartTopology K pX U₁) _ _ hEmb₁
  have hO₂open : IsOpen O₂ :=
    @Topology.IsOpenEmbedding.isOpen_range _ _ (fieldChartTopology K pX U₂) _ _ hEmb₂
  have hO₁fc : FirstCountableTopology O₁ := by
    let _ := fieldChartTopology K pX U₁
    have _ : FirstCountableTopology
        {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U₁} :=
      (chart_t2_firstCountable_secondCountable K pX hU₁aff).2.1
    exact (@Topology.IsEmbedding.toHomeomorph _ _ (fieldChartTopology K pX U₁) _ _
      hEmb₁.isEmbedding).symm.isInducing.firstCountableTopology
  have hO₂fc : FirstCountableTopology O₂ := by
    let _ := fieldChartTopology K pX U₂
    have _ : FirstCountableTopology
        {z : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ z.1 ⁻¹ᵁ U₂} :=
      (chart_t2_firstCountable_secondCountable K pX hU₂aff).2.1
    exact (@Topology.IsEmbedding.toHomeomorph _ _ (fieldChartTopology K pX U₂) _ _
      hEmb₂.isEmbedding).symm.isInducing.firstCountableTopology
  let W : Set E := {q : E | q.1.1 ∈ O₁ ∧ q.1.2 ∈ O₂}
  have hWopen : IsOpen W :=
    (hO₁open.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hO₂open.preimage (continuous_snd.comp continuous_subtype_val))
  have hx₁_le : (⊤ : (Spec (.of K)).Opens) ≤ x₁.1 ⁻¹ᵁ U₁ :=
    (top_le_preimage_iff K x₁.1 U₁).mpr hx₁U₁
  have hx₂_le : (⊤ : (Spec (.of K)).Opens) ≤ x₂.1 ⁻¹ᵁ U₂ :=
    (top_le_preimage_iff K x₂.1 U₂).mpr hx₂U₂
  have hq₀W : q₀ ∈ W := ⟨⟨⟨x₁, hx₁_le⟩, rfl⟩, ⟨⟨x₂, hx₂_le⟩, rfl⟩⟩
  let embW : W → O₁ × O₂ := fun w ↦ (⟨w.1.1.1, w.2.1⟩, ⟨w.1.1.2, w.2.2⟩)
  have hembW : Topology.IsInducing embW := by
    have hcomp : Prod.map (Subtype.val : O₁ → _) (Subtype.val : O₂ → _) ∘ embW =
        (Subtype.val : E → _) ∘ (Subtype.val : W → E) := rfl
    have hind_prod : Topology.IsInducing
        (Prod.map (Subtype.val : O₁ → _) (Subtype.val : O₂ → _)) :=
      Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal
    have hind_rhs : Topology.IsInducing ((Subtype.val : E → _) ∘ (Subtype.val : W → E)) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    refine ⟨?_⟩
    have h1 := hind_rhs.eq_induced
    rw [← hcomp, ← induced_compose, ← hind_prod.eq_induced] at h1
    exact h1
  have _ : FirstCountableTopology W := hembW.firstCountableTopology
  have hmem_clW : (⟨q₀, hq₀W⟩ : W) ∈ closure ((Subtype.val : W → E) ⁻¹' Δ) := by
    rw [mem_closure_iff]
    intro S hS hqS
    have hSo : IsOpen ((Subtype.val : W → E) '' S) := hWopen.isOpenMap_subtype_val S hS
    rcases mem_closure_iff.mp hq₀ _ hSo ⟨⟨q₀, hq₀W⟩, hqS, rfl⟩ with ⟨_, ⟨w, hwS, rfl⟩, hwΔ⟩
    exact ⟨w, hwS, hwΔ⟩
  rcases mem_closure_iff_seq_limit.mp hmem_clW with ⟨wseq, hwΔ, hwtend⟩
  let z : ℕ → FieldAnalytification K pX := fun n ↦ (wseq n).1.1.1
  have hz1 : ∀ n, (⊤ : (Spec (.of K)).Opens) ≤ (z n).1 ⁻¹ᵁ U₁ := fun n ↦ by
    rcases (wseq n).2.1 with ⟨u, hu⟩
    have heq : z n = u.1 := hu.symm
    rw [heq]; exact u.2
  have hz2 : ∀ n, (⊤ : (Spec (.of K)).Opens) ≤ (z n).1 ⁻¹ᵁ U₂ := fun n ↦ by
    have heq : z n = (wseq n).1.1.2 := hwΔ n
    rcases (wseq n).2.2 with ⟨u, hu⟩
    have heq' : z n = u.1 := heq.trans hu.symm
    rw [heq']; exact u.2
  let 𝒰 := natNonprincipalUltrafilter
  have h𝒰le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hqtend : Tendsto (fun n ↦ (wseq n).1) atTop (𝓝 q₀) :=
    continuous_subtype_val.continuousAt.tendsto.comp hwtend
  have hztend₁ : Tendsto z (𝒰 : Filter ℕ) (𝓝 x₁) :=
    ((continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hqtend).mono_left h𝒰le
  have hztend₂ : Tendsto z (𝒰 : Filter ℕ) (𝓝 x₂) :=
    (((continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hqtend).mono_left
      h𝒰le).congr fun n ↦ (hwΔ n).symm
  let zpt₁ : ℕ → {u : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ u.1 ⁻¹ᵁ U₁} :=
    fun n ↦ ⟨z n, hz1 n⟩
  let zpt₂ : ℕ → {u : FieldAnalytification K pX // (⊤ : (Spec (.of K)).Opens) ≤ u.1 ⁻¹ᵁ U₂} :=
    fun n ↦ ⟨z n, hz2 n⟩
  let θ₁ := seqUltraRingHom K zpt₁ x₁ hx₁_le hztend₁ hEmb₁
  let θ₂ := seqUltraRingHom K zpt₂ x₂ hx₂_le hztend₂ hEmb₂
  let l₁ : Spec (.of (CountableUltraRing K)) ⟶ X :=
    Spec.map (CommRingCat.ofHom θ₁) ≫ hU₁aff.fromSpec
  let l₂ : Spec (.of (CountableUltraRing K)) ⟶ X :=
    Spec.map (CommRingCat.ofHom θ₂) ≫ hU₂aff.fromSpec
  let incl : Spec (.of (CountableUltraField K)) ⟶ Spec (.of (CountableUltraRing K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (CountableUltraRing K) (CountableUltraField K)))
  have hgen : incl ≫ l₁ = incl ≫ l₂ :=
    seqUltraRingHom_generic_eq K pX hU₁aff hU₂aff z hz1 hz2 θ₁ θ₂ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hcomp : l₁ ≫ f = l₂ ≫ f := by
    have hf₁ : hU₁aff.fromSpec ≫ f = Spec.map (f.appLE V U₁ hU₁V) ≫ hVaff.fromSpec :=
      (IsAffineOpen.SpecMap_appLE_fromSpec f hVaff hU₁aff hU₁V).symm
    have hf₂ : hU₂aff.fromSpec ≫ f = Spec.map (f.appLE V U₂ hU₂V) ≫ hVaff.fromSpec :=
      (IsAffineOpen.SpecMap_appLE_fromSpec f hVaff hU₂aff hU₂V).symm
    change Spec.map (CommRingCat.ofHom θ₁) ≫ hU₁aff.fromSpec ≫ f =
      Spec.map (CommRingCat.ofHom θ₂) ≫ hU₂aff.fromSpec ≫ f
    rw [hf₁, hf₂, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ hVaff.fromSpec) (congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun b ↦ Subtype.ext ?_)))
    change Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)
        (fun n ↦ evalFieldSection K (z n).1 U₁ (hz1 n) ((f.appLE V U₁ hU₁V).hom b)) =
      Ideal.Quotient.mk (ultraZeroIdeal K 𝒰)
        (fun n ↦ evalFieldSection K (z n).1 U₂ (hz2 n) ((f.appLE V U₂ hU₂V).hom b))
    congr 1
    funext n
    rw [evalFieldSection_comp K (z n).1 f V U₁ hU₁V (hz1 n) b,
      evalFieldSection_comp K (z n).1 f V U₂ hU₂V (hz2 n) b]
  have hleq : l₁ = l₂ := huniq l₁ l₂ hgen hcomp
  let sp : Spec (.of K) ⟶ Spec (.of (CountableUltraRing K)) :=
    Spec.map (CommRingCat.ofHom (standardPart K 𝒰).toRingHom)
  have hsp₁ : sp ≫ l₁ = x₁.1 := by
    change (sp ≫ Spec.map (CommRingCat.ofHom θ₁)) ≫ hU₁aff.fromSpec = x₁.1
    rw [← Spec.map_comp]
    have hhom : (standardPart K 𝒰).toRingHom.comp θ₁ = evalFieldRingHom K x₁.1 U₁ hx₁_le :=
      RingHom.ext fun a ↦ tendsto_nhds_unique (standardPart_tendsto K 𝒰 _ _ rfl)
        (seq_eval_tendsto K zpt₁ x₁ hx₁_le hztend₁ hEmb₁ a)
    exact (congrArg (· ≫ hU₁aff.fromSpec) (congrArg Spec.map (CommRingCat.hom_ext hhom))).trans
      (factor_through_affineOpen hU₁aff x₁.1 hx₁_le).symm
  have hsp₂ : sp ≫ l₂ = x₂.1 := by
    change (sp ≫ Spec.map (CommRingCat.ofHom θ₂)) ≫ hU₂aff.fromSpec = x₂.1
    rw [← Spec.map_comp]
    have hhom : (standardPart K 𝒰).toRingHom.comp θ₂ = evalFieldRingHom K x₂.1 U₂ hx₂_le :=
      RingHom.ext fun a ↦ tendsto_nhds_unique (standardPart_tendsto K 𝒰 _ _ rfl)
        (seq_eval_tendsto K zpt₂ x₂ hx₂_le hztend₂ hEmb₂ a)
    exact (congrArg (· ≫ hU₂aff.fromSpec) (congrArg Spec.map (CommRingCat.hom_ext hhom))).trans
      (factor_through_affineOpen hU₂aff x₂.1 hx₂_le).symm
  exact Subtype.ext (hsp₁.symm.trans ((congrArg (sp ≫ ·) hleq).trans hsp₂))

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
       HasCountableUltraUniqueness ℂ f] := by
  tfae_have 1 → 3 := fun _ ↦ hasCountableUltraUniqueness_of_isSeparated ℂ f
  tfae_have 3 → 2 := fun h ↦ isTopSeparated_of_hasCountableUltraUniqueness ℂ pX pY f hf h
  tfae_have 2 → 1 := fun h ↦
    (isSeparated_iff_fieldAnalytification_of_isAlgClosed ℂ pX pY f hf).mpr h
  tfae_finish

/-- A `C`-scheme `X` locally of finite type is separated over `Spec C` if and only if its complex
analytification `X^an` is Hausdorff (`T2Space`). -/
theorem isSeparated_base_iff_t2Space
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType pX] :
    IsSeparated pX ↔ T2Space (ComplexAnalytification pX) := by
  have _ : Subsingleton (ComplexAnalytification (𝟙 (Spec (.of ℂ)))) :=
    baseAnalytification_subsingleton ℂ
  exact (isSeparated_iff_fieldAnalytification_of_isAlgClosed ℂ pX (𝟙 (Spec (.of ℂ))) pX
    (Category.comp_id pX)).trans
    (isTopSeparated_iff_t2Space_of_subsingleton
      (fieldAnalytificationMap_continuous ℂ pX (Category.comp_id pX)))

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
       QuasiCompact f ∧ HasCountableUltraCriterion ℂ f] := by
  have _ : LocallyOfFiniteType f := (locallyOfFinitePresentation_of_lft ℂ pX pY f hf).1
  have hlftX : LocallyOfFiniteType pX := inferInstance
  have hlftY : LocallyOfFiniteType pY := inferInstance
  tfae_have 1 → 4 := fun h ↦ by
    have _ := h
    have hqc : QuasiCompact f := inferInstance
    have huc : UniversallyClosed f := inferInstance
    exact ⟨hqc,
      ((@universallyClosed_analytification_tfae _ _ pX pY hlftX hlftY f hf hqc).out 0 6).mp huc,
      hasCountableUltraUniqueness_of_isSeparated ℂ f⟩
  tfae_have 4 → 2 := fun ⟨hqc, hex, huniq⟩ ↦
    ⟨hqc,
      ((@universallyClosed_analytification_tfae _ _ pX pY hlftX hlftY f hf hqc).out 6 1).mp hex,
      isTopSeparated_of_hasCountableUltraUniqueness ℂ pX pY f hf huniq⟩
  tfae_have 2 ↔ 3 := and_congr_right fun _ ↦
    and_congr_left fun _ ↦ isTopUniversallyClosed_iff_isProperMap _
  tfae_have 2 → 1 := fun ⟨hqc, huc, hsep⟩ ↦ by
    have _ := hqc
    have _ : UniversallyClosed f := (mo_503523 pX pY f hf).mpr huc
    have _ : IsSeparated f :=
      (isSeparated_iff_fieldAnalytification_of_isAlgClosed ℂ pX pY f hf).mpr hsep
    exact ⟨⟩
  tfae_finish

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
        IsTopSeparated (complexAnalytificationMap f hf) :=
  ((isProper_analytification_tfae pX pY f hf).out 0 1).trans (and_iff_right hqc)

/-- A finite-type `C`-scheme `X` is proper over `Spec C` if and only if its complex analytification
`X^an` is compact and Hausdorff. -/
theorem isProper_base_iff_compactSpace_and_t2Space
    {X : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType pX] [QuasiCompact pX] :
    IsProper pX ↔
      CompactSpace (ComplexAnalytification pX) ∧ T2Space (ComplexAnalytification pX) := by
  refine ⟨fun h ↦ ?_, fun ⟨hcomp, ht2⟩ ↦ ?_⟩
  · have _ := h
    exact ⟨(universallyClosed_base_iff_compactSpace pX).mp inferInstance,
      (isSeparated_base_iff_t2Space pX).mp inferInstance⟩
  · have _ : UniversallyClosed pX := (universallyClosed_base_iff_compactSpace pX).mpr hcomp
    have _ : IsSeparated pX := (isSeparated_base_iff_t2Space pX).mpr ht2
    exact ⟨⟩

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

private lemma degreeZero_ofId_isIso (n : ℕ) :
    IsIso (CommRingCat.ofHom
      (Algebra.ofId ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)).toRingHom) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  let φ : ℂ →+* 𝒜 0 := (Algebra.ofId ℂ (𝒜 0)).toRingHom
  have hbij : Function.Bijective φ := by
    refine ⟨fun _ _ h ↦ MvPolynomial.C_injective (Fin (n + 1)) ℂ (congrArg Subtype.val h),
      fun y ↦ ⟨y.1.coeff 0, Subtype.ext ?_⟩⟩
    ext d
    change (MvPolynomial.C (y.1.coeff 0)).coeff d =
      y.1.coeff d
    by_cases hd : d = 0
    · subst hd; simp [MvPolynomial.coeff_C]
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
      by_contra hne
      have hdeg : (∑ i, d i) = 0 := by
        simpa [Finsupp.weight_apply, Pi.one_apply, Finsupp.sum_fintype] using y.2 (Ne.symm hne)
      exact hd (Finsupp.ext fun i ↦ (Finset.sum_eq_zero_iff.mp hdeg) i (Finset.mem_univ i))
  let e : ℂ ≃+* 𝒜 0 := RingEquiv.ofBijective φ hbij
  exact ⟨CommRingCat.ofHom e.symm.toRingHom,
    CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply),
    CommRingCat.hom_ext (RingHom.ext e.apply_symm_apply)⟩

private lemma projectiveSpaceToSpec_isProper (n : ℕ) :
    IsProper (projectiveSpaceToSpec n) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  let _ : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  have _ : IsScalarTower ℂ (𝒜 0) (MvPolynomial (Fin (n + 1)) ℂ) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := 𝒜 0) fun _ ↦ rfl
  have _ : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (n + 1)) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (𝒜 0) (MvPolynomial (Fin (n + 1)) ℂ)
  have _ : IsIso (CommRingCat.ofHom (Algebra.ofId ℂ (𝒜 0)).toRingHom) :=
    degreeZero_ofId_isIso n
  let g0 := Spec.map (CommRingCat.ofHom (Algebra.ofId ℂ (𝒜 0)).toRingHom)
  have _ : IsIso g0 := inferInstance
  have _ : IsProper g0 := ⟨⟩
  exact MorphismProperty.comp_mem @IsProper (AlgebraicGeometry.Proj.toSpecZero 𝒜) g0
    inferInstance inferInstance

/-- For every `n : Nat`, complex projective `n`-space is proper over `Spec C` and its complex
analytification is compact and Hausdorff. -/
theorem projectiveSpace_analytification_compact_t2 (n : ℕ) :
    IsProper (projectiveSpaceToSpec n) ∧
      CompactSpace (ComplexAnalytification (projectiveSpaceToSpec n)) ∧
      T2Space (ComplexAnalytification (projectiveSpaceToSpec n)) := by
  have hp : IsProper (projectiveSpaceToSpec n) := projectiveSpaceToSpec_isProper n
  have _ := hp
  exact ⟨hp, (isProper_base_iff_compactSpace_and_t2Space (projectiveSpaceToSpec n)).mp hp⟩

private lemma range_fieldAnalytificationMap_eq_preimage (K : Type) [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType pX] (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    Set.range (fieldAnalytificationMap K f hf) = toZariski K pY ⁻¹' Set.range f.base := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨toZariski K pX x, rfl⟩
  · rintro ⟨z, hz⟩
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show toZariski K pY y ∈ (⊤ : Y.Opens) from trivial) with ⟨V, hV, hyV, _⟩
    have hVaff : IsAffineOpen V := hV
    have hzV : z ∈ f ⁻¹ᵁ V := by change f.base z ∈ V; rwa [hz]
    rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (U := f ⁻¹ᵁ V) hzV with ⟨U, hU, hzU, hUV⟩
    have hUaff : IsAffineOpen U := hU
    let A := Γ(X, U)
    let B := Γ(Y, V)
    let _ : Algebra K A :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appLE ⊤ U le_top).hom.toAlgebra
    have _ : Algebra.FiniteType K A := affineOpen_algebra_finiteType K pX hUaff
    have hy_le : (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ V :=
      (top_le_preimage_iff K y.1 V).mpr hyV
    let evy : B →+* K := evalFieldRingHom K y.1 V hy_le
    let φ : B →+* A := (f.appLE V U hUV).hom
    have hzR : z ∈ hUaff.fromSpec.opensRange := by rwa [hUaff.opensRange_fromSpec]
    rcases hzR with ⟨qz, rfl⟩
    have hker_le : RingHom.ker evy ≤ Ideal.comap φ (qz : PrimeSpectrum A).asIdeal := by
      have hfspec : hUaff.fromSpec ≫ f = Spec.map (f.appLE V U hUV) ≫ hVaff.fromSpec :=
        (IsAffineOpen.SpecMap_appLE_fromSpec f hVaff hUaff hUV).symm
      have h1 : hVaff.fromSpec.base ((Spec.map (f.appLE V U hUV)).base qz) =
          toZariski K pY y := by
        change (Spec.map (f.appLE V U hUV) ≫ hVaff.fromSpec).base qz = _
        rw [← hfspec]; exact hz
      have h2 : hVaff.fromSpec.base
          ((Spec.map (CommRingCat.ofHom evy)).base (⊥ : PrimeSpectrum K)) =
          toZariski K pY y := by
        have hfac := factor_through_affineOpen hVaff y.1 hy_le
        change (Spec.map (y.1.appLE V ⊤ hy_le ≫ (Scheme.ΓSpecIso (.of K)).hom) ≫
          hVaff.fromSpec).base (⊥ : PrimeSpectrum K) = _
        rw [← hfac]; rfl
      have hqeq := hVaff.fromSpec.isOpenEmbedding.injective (h2.trans h1.symm)
      intro b hb
      have hm : b ∈ ((Spec.map (CommRingCat.ofHom evy)).base (⊥ : PrimeSpectrum K)).asIdeal := hb
      rw [hqeq] at hm
      exact hm
    let J : Ideal A := Ideal.map φ (RingHom.ker evy)
    have hJ_le : J ≤ (qz : PrimeSpectrum A).asIdeal := Ideal.map_le_iff_le_comap.mpr hker_le
    have hJ_ne : J ≠ ⊤ := fun htop ↦
      (qz : PrimeSpectrum A).isPrime.ne_top (top_le_iff.mp (htop ▸ hJ_le))
    rcases J.exists_le_maximal hJ_ne with ⟨𝔪, h𝔪, hJ𝔪⟩
    rcases algHom_of_isMaximal K 𝔪 with ⟨ψ, hψker⟩
    have hψφ : ψ.toRingHom.comp φ = evy := by
      ext b
      let c : K := evy b
      let b₀ : B := (pY.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)
      have hsub : b - b₀ ∈ RingHom.ker evy := by
        change evy (b - b₀) = 0
        rw [map_sub]
        change evy b - evalFieldSection K y.1 V hy_le b₀ = 0
        rw [evalFieldSection_base K y V hy_le c, sub_self]
      have hmem : φ (b - b₀) ∈ RingHom.ker ψ.toRingHom :=
        hψker.symm ▸ hJ𝔪 (Ideal.mem_map_of_mem φ hsub)
      change ψ.toRingHom (φ b) = c
      have hzero : ψ.toRingHom (φ b) - ψ.toRingHom (φ b₀) = 0 := by
        rw [← map_sub, ← map_sub]; exact hmem
      have hφb₀ : φ b₀ = (pX.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom c) := by
        have hcomp_app : pY.appLE ⊤ V le_top ≫ f.appLE V U hUV = pX.appLE ⊤ U le_top :=
          (Scheme.Hom.appLE_comp_appLE f pY ⊤ V U le_top hUV).trans (by subst hf; rfl)
        exact ConcreteCategory.congr_hom hcomp_app ((Scheme.ΓSpecIso (.of K)).inv.hom c)
      rw [sub_eq_zero.mp hzero, hφb₀]
      exact ψ.commutes c
    let u := affineChartPointOfRingHom K pX hUaff ψ.toRingHom ψ.commutes
    refine ⟨u.1, Subtype.ext ?_⟩
    change (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hUaff.fromSpec) ≫ f = y.1
    rw [Category.assoc, (IsAffineOpen.SpecMap_appLE_fromSpec f hVaff hUaff hUV).symm,
      ← Category.assoc, ← Spec.map_comp]
    have hcomm : f.appLE V U hUV ≫ CommRingCat.ofHom ψ.toRingHom =
        y.1.appLE V ⊤ hy_le ≫ (Scheme.ΓSpecIso (.of K)).hom := CommRingCat.hom_ext hψφ
    rw [hcomm]
    exact (factor_through_affineOpen hVaff y.1 hy_le).symm

private lemma open_exists_analytification_mem (K : Type) [Field K] [IsAlgClosed K]
    {Y : Scheme.{0}} (pY : Y ⟶ Spec (.of K)) [LocallyOfFiniteType pY]
    {O : Set Y} (hO : IsOpen O) (hne : O.Nonempty) :
    (toZariski K pY ⁻¹' O).Nonempty := by
  rcases hne with ⟨z, hzO⟩
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (U := ⟨O, hO⟩) hzO with ⟨V, hV, hzV, hVO⟩
  have hVaff : IsAffineOpen V := hV
  let B := Γ(Y, V)
  let _ : Algebra K B :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ pY.appLE ⊤ V le_top).hom.toAlgebra
  have _ : Algebra.FiniteType K B := affineOpen_algebra_finiteType K pY hVaff
  have hzR : z ∈ hVaff.fromSpec.opensRange := by rwa [hVaff.opensRange_fromSpec]
  rcases hzR with ⟨qz, rfl⟩
  have _ : Nontrivial B := ⟨⟨0, 1, fun h01 ↦
    (qz : PrimeSpectrum B).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ (h01 ▸ Ideal.zero_mem _) isUnit_one)⟩⟩
  rcases Ideal.exists_maximal B with ⟨𝔪, h𝔪⟩
  rcases algHom_of_isMaximal K 𝔪 with ⟨ψ, _⟩
  let u := affineChartPointOfRingHom K pY hVaff ψ.toRingHom ψ.commutes
  exact ⟨u.1, hVO ((top_le_preimage_iff K u.1.1 V).mp u.2)⟩

/-- Surjectivity comparison for quasi-compact morphisms between `C`-schemes locally of finite type:
`f` is surjective on scheme-theoretic points if and only if `f^an` is surjective. -/
theorem surjective_iff_analytification_surjective
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f] :
    Function.Surjective f.base ↔ Function.Surjective (complexAnalytificationMap f hf) := by
  have _ : LocallyOfFinitePresentation f := (locallyOfFinitePresentation_of_lft ℂ pX pY f hf).2
  rw [← Set.range_eq_univ, ← Set.range_eq_univ,
    range_fieldAnalytificationMap_eq_preimage ℂ pX pY f hf]
  refine ⟨fun h ↦ by rw [h, Set.preimage_univ], fun h ↦ ?_⟩
  have hlc : IsLocallyConstructible (Set.range f.base) := by
    rw [← Set.image_univ]
    exact f.isLocallyConstructible_image .univ
  have hcl : IsClosed (Set.range f.base) :=
    (isClosed_iff_analytification_isClosed_of_isLocallyConstructible ℂ pY hlc).mpr
      (h.symm ▸ isClosed_univ)
  by_contra hne
  rcases open_exists_analytification_mem ℂ pY hcl.isOpen_compl
    (Set.nonempty_compl.mpr hne) with ⟨y, hy⟩
  exact hy (Set.eq_univ_iff_forall.mp h y)

private lemma affine_irred_dense_mem_closure (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {Y : Scheme.{0}} (pY : Y ⟶ Spec (.of K))
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {j : Spec (.of B) ⟶ Y}
    (hjV : j ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap K B)))
    {E : Set Y} {O Z : Set (Spec (.of B))}
    (hsubF : O ∩ Z ⊆ j.base ⁻¹' E)
    (hO : IsOpen O) (hZ : IsClosed Z) (hZirr : IsIrreducible Z) (hOZ : (O ∩ Z).Nonempty)
    (φB : B →ₐ[K] K)
    (yB : FieldAnalytification K (Spec.map (CommRingCat.ofHom (algebraMap K B))))
    (y : FieldAnalytification K pY)
    (hjVyB : fieldAnalytificationMap K j hjV yB = y)
    (hyBZ : toZariski K (Spec.map (CommRingCat.ofHom (algebraMap K B))) yB ∈ Z)
    (hyB_def : yB = (affineAnalytificationEquiv K B).symm φB) :
    y ∈ closure (toZariski K pY ⁻¹' E) := by
  let pB : Spec (.of B) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K B))
  rcases (PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal Z).mp hZ with ⟨I, hIrad, rfl⟩
  have hIprime : I.IsPrime :=
    (PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical I hIrad).mp hZirr
  let _ : I.IsPrime := hIprime
  let D := B ⧸ I
  have _ : Algebra.FiniteType K D :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  let pD : Spec (.of D) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K D))
  let ι : Spec (.of D) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hι : ι ≫ pB = pD := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hbot_mem : (⊥ : PrimeSpectrum D) ∈ ι.base ⁻¹' O := by
    rcases hOZ with ⟨q₀, hq₀O, hq₀Z⟩
    have hq₀I : I ≤ (q₀ : PrimeSpectrum B).asIdeal := hq₀Z
    have _ : (q₀ : PrimeSpectrum B).asIdeal.IsPrime := (q₀ : PrimeSpectrum B).isPrime
    let qD : PrimeSpectrum D :=
      ⟨Ideal.map (Ideal.Quotient.mk I) (q₀ : PrimeSpectrum B).asIdeal,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hq₀I)⟩
    have hιq : ι.base qD = q₀ := PrimeSpectrum.ext (Ideal.ext fun b ↦
      ⟨fun hm ↦ by
        rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hm with
          ⟨b', hb', heq⟩
        exact (show b = b' + (b - b') by ring) ▸
          (q₀ : PrimeSpectrum B).asIdeal.add_mem hb' (hq₀I (Ideal.Quotient.eq.mp heq.symm)),
       fun hb ↦ Ideal.mem_map_of_mem _ hb⟩)
    exact ((PrimeSpectrum.le_iff_specializes ⊥ qD).mp bot_le).mem_open
      (hO.preimage ι.continuous) (by change ι.base qD ∈ O; rwa [hιq])
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := D))
      (U := ⟨ι.base ⁻¹' O, hO.preimage ι.continuous⟩) hbot_mem with
    ⟨_, ⟨d, rfl⟩, hbot_d, hd_sub⟩
  have hd_ne : d ≠ 0 := fun h0 ↦ hbot_d (h0 ▸ Ideal.zero_mem _)
  have hdense := affineDomain_basicOpen_dense K (A := D) hd_ne
  have hιV : (ι ≫ j) ≫ pY = pD :=
    (Category.assoc ι j pY).trans ((congrArg (ι ≫ ·) hjV).trans hι)
  let C_an : Set (FieldAnalytification K pD) :=
    fieldAnalytificationMap K (ι ≫ j) hιV ⁻¹' closure (toZariski K pY ⁻¹' E)
  have hC_cl : IsClosed C_an :=
    isClosed_closure.preimage (fieldAnalytificationMap_continuous K _ _)
  have hsub_C : {w : FieldAnalytification K pD |
      affineAnalytificationEquiv K D w d ≠ 0} ⊆ C_an := fun w hw ↦ by
    apply subset_closure
    refine hsubF ⟨hd_sub ?_, ?_⟩
    · let ψ := affineAnalytificationEquiv K D w
      have hweq : w = (affineAnalytificationEquiv K D).symm ψ :=
        ((affineAnalytificationEquiv K D).symm_apply_apply w).symm
      rw [hweq]
      exact hw
    · intro b hb
      change Ideal.Quotient.mk I b ∈ (toZariski K pD w).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
      exact Ideal.zero_mem _
  have hC_univ : C_an = Set.univ :=
    Set.eq_univ_of_subset (hC_cl.closure_subset_iff.mpr hsub_C) hdense.closure_eq
  have hφB_I : ∀ b ∈ I, φB b = 0 := by
    have hm : (toZariski K pB ((affineAnalytificationEquiv K B).symm φB) : PrimeSpectrum B) ∈
        PrimeSpectrum.zeroLocus (I : Set B) := hyB_def ▸ hyBZ
    exact hm
  let w₀ : FieldAnalytification K pD :=
    (affineAnalytificationEquiv K D).symm (Ideal.Quotient.liftₐ I φB hφB_I)
  have hιw₀ : w₀.1 ≫ ι = yB.1 := by
    rw [hyB_def]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
  have hw₀_map : fieldAnalytificationMap K (ι ≫ j) hιV w₀ = y := by
    apply Subtype.ext
    change w₀.1 ≫ ι ≫ j = y.1
    rw [← Category.assoc, hιw₀]
    exact congrArg Subtype.val hjVyB
  have hw₀_mem : w₀ ∈ C_an := hC_univ.symm ▸ Set.mem_univ w₀
  rw [← hw₀_map]
  exact hw₀_mem

/-- Closure comparison for locally constructible sets (SGA 1, Expose XII, Corollary 2.2): on any
scheme `Y` locally of finite type over a locally compact algebraically closed nontrivially normed
field `K`, the `K`-analytic closure of the preimage of a locally constructible set `E` equals the
preimage of its Zariski closure. -/
theorem closure_analytification_eq_preimage_closure (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {Y : Scheme.{0}} (pY : Y ⟶ Spec (.of K)) [LocallyOfFiniteType pY]
    {E : Set Y} (hE : IsLocallyConstructible E) :
    closure (toZariski K pY ⁻¹' E) = toZariski K pY ⁻¹' closure E := by
  refine Set.Subset.antisymm
    ((isClosed_closure.preimage (toZariski_continuous K pY)).closure_subset_iff.mpr
      (Set.preimage_mono subset_closure)) ?_
  intro y hy
  rcases TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show toZariski K pY y ∈ (⊤ : Y.Opens) from trivial) with ⟨V, hV, hyV, _⟩
  have hVaff : IsAffineOpen V := hV
  let B := Γ(Y, V)
  let _ : Algebra K B :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ pY.appLE ⊤ V le_top).hom.toAlgebra
  have _ : Algebra.FiniteType K B := affineOpen_algebra_finiteType K pY hVaff
  have _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have _ : TopologicalSpace.NoetherianSpace (Spec (.of B)) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum B))
  let pB : Spec (.of B) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K B))
  have hjV : hVaff.fromSpec ≫ pY = pB := by
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec pY
      (isAffineOpen_top (Spec (.of K))) hVaff le_top
    have htop : (isAffineOpen_top (Spec (.of K))).fromSpec =
        Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    change hVaff.fromSpec ≫ pY = Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ pY.appLE ⊤ V le_top)
    rw [Spec.map_comp, ← htop, h1]
  let F : Set (Spec (.of B)) := hVaff.fromSpec.base ⁻¹' E
  have hFcon : IsConstructible F :=
    (hE.preimage_of_isOpenEmbedding hVaff.fromSpec.isOpenEmbedding).isConstructible
  rcases isConstructible_decomp_irred hFcon with ⟨L, hL, hFeq⟩
  have hy_le : (⊤ : (Spec (.of K)).Opens) ≤ y.1 ⁻¹ᵁ V :=
    (top_le_preimage_iff K y.1 V).mpr hyV
  let φB : B →ₐ[K] K :=
    { toRingHom := evalFieldRingHom K y.1 V hy_le
      commutes' := evalFieldSection_base K y V hy_le }
  let yB : FieldAnalytification K pB := (affineAnalytificationEquiv K B).symm φB
  have hjVyB : fieldAnalytificationMap K hVaff.fromSpec hjV yB = y := by
    apply Subtype.ext
    change Spec.map (y.1.appLE V ⊤ hy_le ≫ (Scheme.ΓSpecIso (.of K)).hom) ≫ hVaff.fromSpec = y.1
    exact (factor_through_affineOpen hVaff y.1 hy_le).symm
  have hyB_cl : toZariski K pB yB ∈ closure F := by
    rw [mem_closure_iff]
    intro O hO hyO
    have hOo : IsOpen (hVaff.fromSpec.base '' O) := hVaff.fromSpec.isOpenEmbedding.isOpenMap O hO
    have hyimg : toZariski K pY y ∈ hVaff.fromSpec.base '' O :=
      ⟨toZariski K pB yB, hyO, congrArg (toZariski K pY) hjVyB⟩
    rcases mem_closure_iff.mp hy _ hOo hyimg with ⟨_, ⟨q, hqO, rfl⟩, hqE⟩
    exact ⟨q, hqO, hqE⟩
  have hcl_sub : closure F ⊆ ⋃ p ∈ L, p.2 := by
    have hcl_union : IsClosed (⋃ p ∈ L, p.2) := by
      have heq : (⋃ p ∈ L, p.2) = ⋃ p ∈ L.toFinset, p.2 := by
        ext q; simp only [Set.mem_iUnion, List.mem_toFinset]
      rw [heq]
      exact L.toFinset.finite_toSet.isClosed_biUnion fun p hp ↦
        (hL p (List.mem_toFinset.mp hp)).2.1
    refine hcl_union.closure_subset_iff.mpr ?_
    rw [hFeq]
    exact Set.iUnion₂_mono fun _ _ ↦ Set.inter_subset_right
  rcases Set.mem_iUnion₂.mp (hcl_sub hyB_cl) with ⟨p, hpL, hyBp⟩
  rcases hL p hpL with ⟨hO, hZ, hZirr, hOZ⟩
  have hsubF : p.1 ∩ p.2 ⊆ F := by
    rw [hFeq]
    exact fun _ hq ↦ Set.mem_iUnion₂.mpr ⟨p, hpL, hq⟩
  exact affine_irred_dense_mem_closure K pY hjV hsubF hO hZ hZirr hOZ φB yB y hjVyB hyBp rfl

/-- Dominant-morphism comparison for quasi-compact morphisms between `C`-schemes locally of finite
type: `f` has Zariski-dense image if and only if `f^an` has analytically dense image. -/
theorem denseRange_iff_analytification_denseRange
    {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [QuasiCompact f] :
    DenseRange f.base ↔ DenseRange (complexAnalytificationMap f hf) := by
  have _ : LocallyOfFinitePresentation f := (locallyOfFinitePresentation_of_lft ℂ pX pY f hf).2
  have hlc : IsLocallyConstructible (Set.range f.base) := by
    rw [← Set.image_univ]
    exact f.isLocallyConstructible_image .univ
  rw [DenseRange, DenseRange, dense_iff_closure_eq, dense_iff_closure_eq,
    range_fieldAnalytificationMap_eq_preimage ℂ pX pY f hf,
    closure_analytification_eq_preimage_closure ℂ pY hlc]
  refine ⟨fun h ↦ by rw [h, Set.preimage_univ], fun h ↦ ?_⟩
  by_contra hne
  rcases open_exists_analytification_mem ℂ pY isClosed_closure.isOpen_compl
    (Set.nonempty_compl.mpr hne) with ⟨y, hy⟩
  exact hy (Set.eq_univ_iff_forall.mp h y)

private lemma affineLine_not_compactSpace :
    ¬ CompactSpace (ComplexAnalytification
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))) := by
  intro hcomp
  let pA : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
  let pMv : Spec (.of (MvPolynomial (Fin 1) ℂ)) ⟶ Spec (.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)))
  let toMv : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
  let fromMv : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
  let eAlg : Polynomial ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
    AlgEquiv.ofAlgHom toMv fromMv
      (MvPolynomial.algHom_ext fun i ↦ by
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        change Polynomial.aeval _ (MvPolynomial.aeval _ (MvPolynomial.X 0)) = MvPolynomial.X 0
        simp)
      (Polynomial.algHom_ext (by
        change MvPolynomial.aeval _ (Polynomial.aeval _ Polynomial.X) = Polynomial.X
        simp))
  let g : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of (MvPolynomial (Fin 1) ℂ)) :=
    Spec.map (CommRingCat.ofHom eAlg.symm.toRingHom)
  have hg : g ≫ pMv = pA := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext eAlg.symm.commutes))
  let gInv : Spec (.of (MvPolynomial (Fin 1) ℂ)) ⟶ Spec (.of (Polynomial ℂ)) :=
    Spec.map (CommRingCat.ofHom eAlg.toRingHom)
  have hgInv : gInv ≫ pA = pMv := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext eAlg.commutes))
  let ev : ComplexAnalytification pA → ℂ := fun x ↦
    affineSpaceAnalytificationHomeomorph ℂ 1 (complexAnalytificationMap g hg x) 0
  have hev_cont : Continuous ev :=
    (continuous_apply 0).comp ((affineSpaceAnalytificationHomeomorph ℂ 1).continuous.comp
      (fieldAnalytificationMap_continuous ℂ g hg))
  have hev_surj : Function.Surjective ev := fun c ↦ by
    let y := (affineSpaceAnalytificationHomeomorph ℂ 1).symm (fun _ ↦ c)
    refine ⟨complexAnalytificationMap gInv hgInv y, ?_⟩
    have hgg : complexAnalytificationMap g hg (complexAnalytificationMap gInv hgInv y) = y := by
      apply Subtype.ext
      change (y.1 ≫ gInv) ≫ g = y.1
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show eAlg.toRingHom.comp eAlg.symm.toRingHom = RingHom.id _ from
          RingHom.ext eAlg.apply_symm_apply,
        CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    change affineSpaceAnalytificationHomeomorph ℂ 1 _ 0 = c
    rw [hgg, (affineSpaceAnalytificationHomeomorph ℂ 1).apply_symm_apply]
  have hC_comp : IsCompact (Set.univ : Set ℂ) := by
    rw [← Set.range_eq_univ.mpr hev_surj, ← Set.image_univ]
    exact isCompact_univ.image hev_cont
  rcases hC_comp.isBounded.exists_pos_norm_le with ⟨R, _, hR⟩
  exact not_lt_of_ge (hR ((R + 1 : ℝ) : ℂ) trivial) (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_lt_of_le (lt_add_one R) (le_abs_self (R + 1)))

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
      ¬ CompactSpace (ComplexAnalytification pA) := by
  intro pA
  have hlft : LocallyOfFiniteType pA :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have _ : Subsingleton (PrimeSpectrum ℂ) := inferInstance
  have hcl_sub : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β] [Subsingleton β]
      (h : α → β), IsClosedMap h := fun h S _ ↦ by
    by_cases hS : (h '' S).Nonempty
    · rcases hS with ⟨b₀, hb₀⟩
      have huniv : h '' S = Set.univ :=
        Set.eq_univ_of_forall fun b ↦ Subsingleton.elim b₀ b ▸ hb₀
      exact huniv ▸ isClosed_univ
    · rw [Set.not_nonempty_iff_eq_empty.mp hS]
      exact isClosed_empty
  have _ : Subsingleton (ComplexAnalytification (𝟙 (Spec (.of ℂ)))) :=
    baseAnalytification_subsingleton ℂ
  have hnot_comp : ¬ CompactSpace (ComplexAnalytification pA) := affineLine_not_compactSpace
  have hnot_uc : ¬ UniversallyClosed pA :=
    fun h ↦ hnot_comp ((universallyClosed_base_iff_compactSpace pA).mp h)
  have hnot_uc_an :
      ¬ IsTopUniversallyClosed (complexAnalytificationMap pA (Category.comp_id pA)) :=
    fun h ↦ hnot_uc ((mo_503523 pA (𝟙 (Spec (.of ℂ))) pA (Category.comp_id pA)).mpr h)
  exact ⟨hlft, inferInstance, inferInstance, hcl_sub pA.base,
    hcl_sub (complexAnalytificationMap pA (Category.comp_id pA)),
    isSeparated_preserved ℂ pA (𝟙 (Spec (.of ℂ))) pA (Category.comp_id pA),
    hnot_uc, hnot_uc_an, hnot_comp⟩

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

private lemma doubleScheme_jointly_surjective (X : Scheme.{0}) (U : X.Opens)
    (z : doubleScheme X U) :
    z ∈ Set.range (doubleInl X U).base ∨ z ∈ Set.range (doubleInr X U).base := by
  rcases Scheme.IsLocallyDirected.ι_jointly_surjective (Limits.span U.ι U.ι) z with ⟨i, xi, rfl⟩
  cases i with
  | none =>
    refine Or.inl ⟨U.ι.base xi, ?_⟩
    have hw : Limits.colimit.ι (Limits.span U.ι U.ι) Limits.WalkingSpan.zero =
        U.ι ≫ Limits.pushout.inl U.ι U.ι :=
      (Limits.colimit.w (Limits.span U.ι U.ι) Limits.WalkingSpan.Hom.fst).symm
    change (U.ι ≫ doubleInl X U).base xi = _
    rw [hw]; rfl
  | some p =>
    cases p with
    | left => exact Or.inl ⟨xi, rfl⟩
    | right => exact Or.inr ⟨xi, rfl⟩

private lemma doubleInl_eq_doubleInr_iff (X : Scheme.{0}) (U : X.Opens) (x₁ x₂ : X) :
    (doubleInl X U).base x₁ = (doubleInr X U).base x₂ ↔ x₁ = x₂ ∧ x₁ ∈ U := by
  refine (Scheme.IsLocallyDirected.ι_eq_ι_iff (F := Limits.span U.ι U.ι)
    (i := Limits.WalkingSpan.left) (j := Limits.WalkingSpan.right)
    (xi := x₁) (xj := x₂)).trans ?_
  constructor
  · rintro ⟨k, fk, gk, u, hfk, hgk⟩
    cases k with
    | none =>
      have hfk' : fk = Limits.WalkingSpan.Hom.fst := Subsingleton.elim _ _
      have hgk' : gk = Limits.WalkingSpan.Hom.snd := Subsingleton.elim _ _
      subst hfk'; subst hgk'
      have h1 : u.1 = x₁ := hfk
      have h2 : u.1 = x₂ := hgk
      exact ⟨h1.symm.trans h2, h1 ▸ u.2⟩
    | some p =>
      cases p with
      | left => exact nomatch gk
      | right => exact nomatch fk
  · rintro ⟨rfl, hxU⟩
    exact ⟨Limits.WalkingSpan.zero, Limits.WalkingSpan.Hom.fst, Limits.WalkingSpan.Hom.snd,
      ⟨x₁, hxU⟩, rfl, rfl⟩

private lemma doubleScheme_openCover_lft (X : Scheme.{0}) (U : X.Opens) :
    LocallyOfFiniteType (doubleFold X U) := by
  have _ : IsOpenImmersion (doubleInl X U) :=
    inferInstanceAs (IsOpenImmersion (Limits.colimit.ι (Limits.span U.ι U.ι) .left))
  have _ : IsOpenImmersion (doubleInr X U) :=
    inferInstanceAs (IsOpenImmersion (Limits.colimit.ι (Limits.span U.ι U.ι) .right))
  let ι : Bool → (X ⟶ doubleScheme X U) :=
    fun b ↦ cond b (doubleInl X U) (doubleInr X U)
  have hι_open : ∀ b : Bool, IsOpenImmersion (ι b) := fun b ↦ by
    cases b <;> dsimp [ι] <;> infer_instance
  have hι_fac : ∀ b : Bool, ι b ≫ doubleFold X U = 𝟙 X := fun b ↦ by
    cases b
    · exact Limits.pushout.inr_desc (𝟙 X) (𝟙 X) rfl
    · exact Limits.pushout.inl_desc (𝟙 X) (𝟙 X) rfl
  have _ : HasAffineProperty (@LocallyOfFiniteType) (sourceAffineLocally (@RingHom.FiniteType)) :=
    HasRingHomProperty.HasAffineProperty (@LocallyOfFiniteType)
  change (@LocallyOfFiniteType : MorphismProperty Scheme.{0}) (doubleFold X U)
  rw [HasRingHomProperty.eq_affineLocally (@LocallyOfFiniteType)]
  intro W
  have _ : IsAffine W.1 := W.2
  refine (HasAffineProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp ?_
  let V : (doubleScheme X U).Opens := doubleFold X U ⁻¹ᵁ W.1
  have hsub : ∀ b : Bool, Set.range (W.1.ι ≫ ι b) ⊆ Set.range V.ι := fun b ↦ by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (doubleFold X U) ((ι b) (W.1.ι w)) ∈ (W.1 : Set X)
    have hw : (doubleFold X U) ((ι b) (W.1.ι w)) = W.1.ι w := by
      rw [← Scheme.Hom.comp_apply, hι_fac b]; rfl
    rw [hw]
    exact w.2
  let g : Bool → ((W.1 : Scheme.{0}) ⟶ (V : Scheme.{0})) :=
    fun b ↦ IsOpenImmersion.lift V.ι (W.1.ι ≫ ι b) (hsub b)
  have hg_open : ∀ b : Bool, IsOpenImmersion (g b) := fun b ↦ by
    have _ : IsOpenImmersion (ι b) := hι_open b
    have hcomp : IsOpenImmersion (g b ≫ V.ι) := by
      rw [IsOpenImmersion.lift_fac]
      infer_instance
    exact @IsOpenImmersion.of_comp _ _ _ (g b) V.ι inferInstance hcomp
  have hcov : ∀ v : V, ∃ b : Bool, v ∈ Set.range (g b) := fun v ↦ by
    have hmem : ∃ b : Bool, v.1 ∈ Set.range (ι b) := by
      rcases doubleScheme_jointly_surjective X U v.1 with hL | hR
      · exact ⟨true, hL⟩
      · exact ⟨false, hR⟩
    rcases hmem with ⟨b, x, hx⟩
    have hxW : x ∈ (W.1 : Set X) := by
      have hvW : (doubleFold X U) v.1 ∈ (W.1 : Set X) := v.2
      rw [← hx, ← Scheme.Hom.comp_apply, hι_fac b] at hvW
      exact hvW
    let w₀ : (W.1 : Scheme.{0}) := ⟨x, hxW⟩
    refine ⟨b, w₀, V.ι.isOpenEmbedding.injective ?_⟩
    change (g b ≫ V.ι) w₀ = v.1
    rw [IsOpenImmersion.lift_fac, Scheme.Hom.comp_apply]
    exact hx
  let 𝒰 : Scheme.OpenCover.{0} (V : Scheme.{0}) :=
    { I₀ := Bool
      X := fun _ ↦ (W.1 : Scheme.{0})
      f := g
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨hcov, hg_open⟩ }
  have _ : ∀ b : 𝒰.I₀, IsAffine (𝒰.X b) := fun _ ↦ W.2
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) 𝒰 fun b ↦ ?_
  have hgid : 𝒰.f b ≫ (doubleFold X U ∣_ W.1) = 𝟙 (W.1 : Scheme.{0}) := by
    rw [← cancel_mono W.1.ι, Category.assoc, morphismRestrict_ι, Category.id_comp]
    change g b ≫ V.ι ≫ doubleFold X U = W.1.ι
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hι_fac b, Category.comp_id]
  rw [hgid, Scheme.Hom.id_appTop]
  exact RingHom.FiniteType.of_surjective _ Function.surjective_id

/-- For every scheme `X` and every open subscheme `U` of `X`, the fold morphism
`doubleFold X U : doubleScheme X U -> X` is universally closed, quasi-compact, and locally of finite
type. -/
theorem doubleFold_universallyClosed (X : Scheme.{0}) (U : X.Opens) :
    UniversallyClosed (doubleFold X U) ∧
      QuasiCompact (doubleFold X U) ∧
      LocallyOfFiniteType (doubleFold X U) := by
  have hinl : doubleInl X U ≫ doubleFold X U = 𝟙 X :=
    Limits.pushout.inl_desc (𝟙 X) (𝟙 X) rfl
  have hinr : doubleInr X U ≫ doubleFold X U = 𝟙 X :=
    Limits.pushout.inr_desc (𝟙 X) (𝟙 X) rfl
  have huc : UniversallyClosed (doubleFold X U) :=
    ⟨MorphismProperty.universally_mk' _ (doubleFold X U) fun {T} g _ ↦ by
      let s₁ : T ⟶ pullback g (doubleFold X U) :=
        pullback.lift (𝟙 T) (g ≫ doubleInl X U)
          (by rw [Category.id_comp, Category.assoc, hinl, Category.comp_id])
      let s₂ : T ⟶ pullback g (doubleFold X U) :=
        pullback.lift (𝟙 T) (g ≫ doubleInr X U)
          (by rw [Category.id_comp, Category.assoc, hinr, Category.comp_id])
      let m₁ : pullback g (𝟙 X) ⟶ pullback g (doubleFold X U) :=
        pullback.map g (𝟙 X) g (doubleFold X U) (𝟙 T) (doubleInl X U) (𝟙 X)
          (by rw [Category.comp_id, Category.id_comp])
          (by rw [Category.comp_id, hinl])
      let m₂ : pullback g (𝟙 X) ⟶ pullback g (doubleFold X U) :=
        pullback.map g (𝟙 X) g (doubleFold X U) (𝟙 T) (doubleInr X U) (𝟙 X)
          (by rw [Category.comp_id, Category.id_comp])
          (by rw [Category.comp_id, hinr])
      have hm₁ : m₁ = pullback.fst g (𝟙 X) ≫ s₁ := pullback.hom_ext
        (by simp only [m₁, s₁, Category.assoc, pullback.lift_fst, Category.comp_id])
        (by simp only [m₁, s₁, Category.assoc, pullback.lift_snd, pullback.condition_assoc,
          Category.id_comp])
      have hm₂ : m₂ = pullback.fst g (𝟙 X) ≫ s₂ := pullback.hom_ext
        (by simp only [m₂, s₂, Category.assoc, pullback.lift_fst, Category.comp_id])
        (by simp only [m₂, s₂, Category.assoc, pullback.lift_snd, pullback.condition_assoc,
          Category.id_comp])
      intro Z hZ
      suffices heq : (pullback.fst g (doubleFold X U)).base '' Z =
          (s₁.base ⁻¹' Z) ∪ (s₂.base ⁻¹' Z) by
        rw [heq]
        exact (hZ.preimage s₁.continuous).union (hZ.preimage s₂.continuous)
      ext t
      constructor
      · rintro ⟨w, hwZ, rfl⟩
        rcases doubleScheme_jointly_surjective X U
          ((pullback.snd g (doubleFold X U)).base w) with hL | hR
        · have hwR : w ∈ Set.range m₁.base := by
            rw [Scheme.Pullback.range_map]
            exact ⟨⟨(pullback.fst g (doubleFold X U)).base w, rfl⟩, hL⟩
          rcases hwR with ⟨v, rfl⟩
          have hft : (pullback.fst g (doubleFold X U)).base (m₁.base v) =
              (pullback.fst g (𝟙 X)).base v := by
            change (m₁ ≫ pullback.fst g (doubleFold X U)).base v = _
            rw [pullback.lift_fst, Category.comp_id]
          refine Or.inl ?_
          change s₁.base ((pullback.fst g (doubleFold X U)).base (m₁.base v)) ∈ Z
          rw [hft]
          change (pullback.fst g (𝟙 X) ≫ s₁).base v ∈ Z
          rwa [← hm₁]
        · have hwR : w ∈ Set.range m₂.base := by
            rw [Scheme.Pullback.range_map]
            exact ⟨⟨(pullback.fst g (doubleFold X U)).base w, rfl⟩, hR⟩
          rcases hwR with ⟨v, rfl⟩
          have hft : (pullback.fst g (doubleFold X U)).base (m₂.base v) =
              (pullback.fst g (𝟙 X)).base v := by
            change (m₂ ≫ pullback.fst g (doubleFold X U)).base v = _
            rw [pullback.lift_fst, Category.comp_id]
          refine Or.inr ?_
          change s₂.base ((pullback.fst g (doubleFold X U)).base (m₂.base v)) ∈ Z
          rw [hft]
          change (pullback.fst g (𝟙 X) ≫ s₂).base v ∈ Z
          rwa [← hm₂]
      · rintro (ht | ht)
        · refine ⟨s₁.base t, ht, ?_⟩
          change (s₁ ≫ pullback.fst g (doubleFold X U)).base t = t
          rw [pullback.lift_fst]; rfl
        · refine ⟨s₂.base t, ht, ?_⟩
          change (s₂ ≫ pullback.fst g (doubleFold X U)).base t = t
          rw [pullback.lift_fst]; rfl⟩
  exact ⟨huc, inferInstance, doubleScheme_openCover_lft X U⟩

/-- Whenever `X` is reduced and `U` is a dense proper open subscheme of `X`, the fold morphism
`doubleFold X U : doubleScheme X U -> X` is non-separated (and therefore non-proper). -/
theorem doubleFold_not_isSeparated (X : Scheme.{0}) [IsReduced X] (U : X.Opens)
    (hdense : Dense (U : Set X)) (hne : U ≠ ⊤) :
    ¬ IsSeparated (doubleFold X U) := by
  intro hsep
  have _ : IsDominant U.ι := ⟨by
    rw [DenseRange]
    have hr : Set.range U.ι.base = (U : Set X) := Subtype.range_coe
    rwa [hr]⟩
  have hcomp : doubleInl X U ≫ doubleFold X U = doubleInr X U ≫ doubleFold X U :=
    (Limits.pushout.inl_desc (𝟙 X) (𝟙 X) rfl).trans
      (Limits.pushout.inr_desc (𝟙 X) (𝟙 X) rfl).symm
  have heq : doubleInl X U = doubleInr X U :=
    ext_of_isDominant_of_isSeparated (doubleFold X U) hcomp U.ι Limits.pushout.condition
  have hex : ∃ x : X, x ∉ U := by
    by_contra hall
    exact hne (top_unique fun x _ ↦ Classical.not_not.mp fun hx ↦ hall ⟨x, hx⟩)
  rcases hex with ⟨x, hx⟩
  exact hx ((doubleInl_eq_doubleInr_iff X U x x).mp (congrArg (fun h ↦ h.base x) heq)).2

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
      ¬ CompactSpace (ComplexAnalytification pX) := by
  let Y : Scheme.{0} := Spec (.of (Polynomial ℂ))
  let pY : Y ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
  have hlftY : LocallyOfFiniteType pY :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  let U : Y.Opens := PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℂ)
  let X : Scheme.{0} := doubleScheme Y U
  let f : X ⟶ Y := doubleFold Y U
  let pX : X ⟶ Spec (.of ℂ) := f ≫ pY
  rcases doubleFold_universallyClosed Y U with ⟨huc, hqc, hlft_f⟩
  have hlftX : LocallyOfFiniteType pX := inferInstance
  have hfan_uc : IsTopUniversallyClosed (complexAnalytificationMap f rfl) :=
    (mo_503523 pX pY f rfl).mp huc
  have hdense : Dense (U : Set Y) := by
    intro q
    rw [mem_closure_iff]
    intro O hO hqO
    have hbotU : ((⊥ : PrimeSpectrum (Polynomial ℂ)) : Y) ∈ U := Polynomial.X_ne_zero
    have hspec : ((⊥ : PrimeSpectrum (Polynomial ℂ)) : Y) ⤳ q :=
      (PrimeSpectrum.le_iff_specializes ⊥ q).mp bot_le
    exact ⟨(⊥ : PrimeSpectrum (Polynomial ℂ)), hspec.mem_open hO hqO, hbotU⟩
  have hUne : U ≠ ⊤ := by
    intro htop
    let q₀ : PrimeSpectrum (Polynomial ℂ) :=
      ⟨RingHom.ker (Polynomial.evalRingHom (0 : ℂ)),
        (RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom (0 : ℂ))
          fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩).isPrime⟩
    have hq₀ : (q₀ : Y) ∈ U := htop.symm ▸ trivial
    have hnz : Polynomial.eval (0 : ℂ) Polynomial.X ≠ 0 := hq₀
    exact hnz Polynomial.eval_X
  have hnot_sep : ¬ IsSeparated f := doubleFold_not_isSeparated Y U hdense hUne
  have hnot_sep_an : ¬ IsTopSeparated (complexAnalytificationMap f rfl) :=
    fun h ↦ hnot_sep ((isSeparated_iff_fieldAnalytification_of_isAlgClosed ℂ pX pY f rfl).mpr h)
  have hnot_prop : ¬ IsProper f := fun hp ↦ hnot_sep (by have _ := hp; exact inferInstance)
  have hnot_t2 : ¬ T2Space (ComplexAnalytification pX) := fun ht2 ↦ by
    have _ : IsSeparated pX := (isSeparated_base_iff_t2Space pX).mpr ht2
    exact hnot_sep (IsSeparated.of_comp f pY)
  have hnot_comp : ¬ CompactSpace (ComplexAnalytification pX) := fun hcomp ↦ by
    have hsurj : Function.Surjective (complexAnalytificationMap f rfl) := fun y ↦ by
      refine ⟨complexAnalytificationMap (doubleInl Y U) ?_ y, ?_⟩
      · change doubleInl Y U ≫ f ≫ pY = pY
        rw [← Category.assoc,
          show doubleInl Y U ≫ f = 𝟙 Y from Limits.pushout.inl_desc (𝟙 Y) (𝟙 Y) rfl,
          Category.id_comp]
      · apply Subtype.ext
        change (y.1 ≫ doubleInl Y U) ≫ f = y.1
        rw [Category.assoc,
          show doubleInl Y U ≫ f = 𝟙 Y from Limits.pushout.inl_desc (𝟙 Y) (𝟙 Y) rfl,
          Category.comp_id]
    have hYcomp : IsCompact (Set.univ : Set (ComplexAnalytification pY)) := by
      rw [← Set.range_eq_univ.mpr hsurj, ← Set.image_univ]
      exact isCompact_univ.image (fieldAnalytificationMap_continuous ℂ f rfl)
    exact affineLine_not_compactSpace ⟨hYcomp⟩
  exact ⟨X, Y, pX, pY, f, rfl, hlftX, hlftY, hlft_f, hqc, huc, hfan_uc,
    hnot_sep, hnot_sep_an, hnot_prop, hnot_t2, hnot_comp⟩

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
      ∃ C : Set (ComplexAnalytification pX), IsCompact C ∧ ¬ IsClosed C := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ
  let _ : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let P1 : Scheme.{0} := projectiveSpace 1
  let pP1 : P1 ⟶ Spec (.of ℂ) := projectiveSpaceToSpec 1
  have hpP1 : IsProper pP1 := projectiveSpaceToSpec_isProper 1
  let U : P1.Opens := AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0)
  let X : Scheme.{0} := doubleScheme P1 U
  let fold : X ⟶ P1 := doubleFold P1 U
  let pX : X ⟶ Spec (.of ℂ) := fold ≫ pP1
  have _ := hpP1
  rcases doubleFold_universallyClosed P1 U with ⟨huc_fold, hqc_fold, hlft_fold⟩
  have hlftX : LocallyOfFiniteType pX := inferInstance
  have hqcX : QuasiCompact pX := inferInstance
  have hucX : UniversallyClosed pX := inferInstance
  have hucX_an : IsTopUniversallyClosed (complexAnalytificationMap pX (Category.comp_id pX)) :=
    (mo_503523 pX (𝟙 (Spec (.of ℂ))) pX (Category.comp_id pX)).mp hucX
  have hcompX : CompactSpace (ComplexAnalytification pX) :=
    (universallyClosed_base_iff_compactSpace pX).mp hucX
  have hcompP1 : CompactSpace (ComplexAnalytification pP1) :=
    (projectiveSpace_analytification_compact_t2 1).2.1
  have hinl_p : doubleInl P1 U ≫ pX = pP1 := by
    change doubleInl P1 U ≫ fold ≫ pP1 = pP1
    rw [← Category.assoc,
      show doubleInl P1 U ≫ fold = 𝟙 P1 from Limits.pushout.inl_desc (𝟙 P1) (𝟙 P1) rfl,
      Category.id_comp]
  have hinr_p : doubleInr P1 U ≫ pX = pP1 := by
    change doubleInr P1 U ≫ fold ≫ pP1 = pP1
    rw [← Category.assoc,
      show doubleInr P1 U ≫ fold = 𝟙 P1 from Limits.pushout.inr_desc (𝟙 P1) (𝟙 P1) rfl,
      Category.id_comp]
  let X₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  have hX₁deg : X₁ ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)
  let evPoly : MvPolynomial (Fin 2) ℂ →+* (MvPolynomial (Fin 1) ℂ) :=
    (MvPolynomial.aeval (R := ℂ) (fun i : Fin 2 ↦
      Fin.cases (MvPolynomial.X (0 : Fin 1)) (fun _ ↦ 1) i)).toRingHom
  have hevX₁ : IsUnit (evPoly X₁) := by
    change IsUnit (MvPolynomial.aeval _ (MvPolynomial.X (1 : Fin 2)))
    rw [MvPolynomial.aeval_X]
    exact isUnit_one
  let liftLoc : Localization.Away X₁ →+* MvPolynomial (Fin 1) ℂ :=
    IsLocalization.Away.lift X₁ hevX₁
  let ψ : HomogeneousLocalization.Away 𝒜 X₁ →+* MvPolynomial (Fin 1) ℂ :=
    liftLoc.comp (algebraMap (HomogeneousLocalization.Away 𝒜 X₁) (Localization.Away X₁))
  let pMv : Spec (.of (MvPolynomial (Fin 1) ℂ)) ⟶ Spec (.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)))
  let γ : Spec (.of (MvPolynomial (Fin 1) ℂ)) ⟶ P1 :=
    Spec.map (CommRingCat.ofHom ψ) ≫ AlgebraicGeometry.Proj.awayι 𝒜 X₁ hX₁deg zero_lt_one
  have hγ : γ ≫ pP1 = pMv := by
    change (Spec.map (CommRingCat.ofHom ψ) ≫
      AlgebraicGeometry.Proj.awayι 𝒜 X₁ hX₁deg zero_lt_one) ≫
      (AlgebraicGeometry.Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (Algebra.ofId ℂ (𝒜 0)).toRingHom)) = pMv
    rw [Category.assoc, ← Category.assoc (AlgebraicGeometry.Proj.awayι 𝒜 X₁ hX₁deg zero_lt_one),
      AlgebraicGeometry.Proj.awayι_toSpecZero, ← Category.assoc, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_))
    change liftLoc (Localization.mk (MvPolynomial.C c) 1) = MvPolynomial.C c
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
    change MvPolynomial.aeval _ (MvPolynomial.C c) = MvPolynomial.C c
    exact MvPolynomial.aeval_C _ c
  let pt : ℂ → ComplexAnalytification pP1 := fun c ↦
    complexAnalytificationMap γ hγ ((affineSpaceAnalytificationHomeomorph ℂ 1).symm (fun _ ↦ c))
  have hpt_cont : Continuous pt :=
    (fieldAnalytificationMap_continuous ℂ γ hγ).comp
      ((affineSpaceAnalytificationHomeomorph ℂ 1).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id))
  let tElem : HomogeneousLocalization.Away 𝒜 X₁ :=
    HomogeneousLocalization.Away.mk 𝒜 hX₁deg 1 (MvPolynomial.X 0)
      (by
        rw [one_smul]
        exact MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2))
  have hψt : ψ tElem = MvPolynomial.X 0 := by
    change liftLoc tElem.val = MvPolynomial.X 0
    rw [HomogeneousLocalization.Away.val_mk]
    simp only [pow_one]
    have hmul : (Localization.mk (MvPolynomial.X 0) ⟨X₁, 1, pow_one X₁⟩ : Localization.Away X₁) *
        algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.Away X₁) X₁ =
        algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.Away X₁) (MvPolynomial.X 0) := by
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
    have hl := congrArg liftLoc hmul
    rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hl
    have h1 : evPoly X₁ = 1 := MvPolynomial.aeval_X _ (1 : Fin 2)
    have h0 : evPoly (MvPolynomial.X 0) = MvPolynomial.X 0 := by
      change MvPolynomial.aeval _ (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0
      simp
    rwa [h1, mul_one, h0] at hl
  have hpt_memU : ∀ c : ℂ, toZariski ℂ pP1 (pt c) ∈ U ↔ c ≠ 0 := fun c ↦ by
    let φc : MvPolynomial (Fin 1) ℂ →+* ℂ := MvPolynomial.eval (fun _ : Fin 1 ↦ c)
    let q : PrimeSpectrum (HomogeneousLocalization.Away 𝒜 X₁) :=
      (Spec.map (CommRingCat.ofHom (φc.comp ψ))).base (⊥ : PrimeSpectrum ℂ)
    have hX₀deg : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ∈ 𝒜 1 :=
      MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)
    have hpre := AlgebraicGeometry.Proj.awayι_preimage_basicOpen (𝒜 := 𝒜)
      (f := X₁) (g := MvPolynomial.X (0 : Fin 2)) hX₁deg zero_lt_one hX₀deg zero_lt_one
    have hpt_eq : toZariski ℂ pP1 (pt c) =
        (AlgebraicGeometry.Proj.awayι 𝒜 X₁ hX₁deg zero_lt_one).base q := by
      change (Spec.map (CommRingCat.ofHom
          (MvPolynomial.aeval (R := ℂ) (fun _ : Fin 1 ↦ c)).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom ψ) ≫
          AlgebraicGeometry.Proj.awayι 𝒜 X₁ hX₁deg zero_lt_one)).base (⊥ : PrimeSpectrum ℂ) = _
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hfc : (MvPolynomial.aeval (R := ℂ) (fun _ : Fin 1 ↦ c)).toRingHom = φc :=
        MvPolynomial.ringHom_ext
          (fun r ↦ (MvPolynomial.aeval_C _ r).trans (MvPolynomial.eval_C r).symm)
          (fun i ↦ by simp [φc])
      rw [hfc]
      rfl
    have hmem_pre : toZariski ℂ pP1 (pt c) ∈ U ↔
        q ∈ AlgebraicGeometry.Proj.awayι 𝒜 X₁ hX₁deg zero_lt_one ⁻¹ᵁ U := by
      rw [hpt_eq]; rfl
    have helem : HomogeneousLocalization.Away.isLocalizationElem hX₁deg hX₀deg = tElem := by
      rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk]
      simp only [pow_one]
    rw [hmem_pre, hpre, helem]
    change φc (ψ tElem) ≠ 0 ↔ c ≠ 0
    rw [hψt, MvPolynomial.eval_X]
  let inlAn := complexAnalytificationMap (doubleInl P1 U) hinl_p
  let inrAn := complexAnalytificationMap (doubleInr P1 U) hinr_p
  let C : Set (ComplexAnalytification pX) := Set.range inlAn
  have hC_comp : IsCompact C :=
    isCompact_range (fieldAnalytificationMap_continuous ℂ (doubleInl P1 U) hinl_p)
  have hinr0_not : inrAn (pt 0) ∉ C := by
    rintro ⟨y, hy⟩
    have hz : (doubleInl P1 U).base (toZariski ℂ pP1 y) =
        (doubleInr P1 U).base (toZariski ℂ pP1 (pt 0)) := congrArg (toZariski ℂ pX) hy
    rcases (doubleInl_eq_doubleInr_iff P1 U _ _).mp hz with ⟨heq, hyU⟩
    exact ((hpt_memU 0).mp (heq ▸ hyU)) rfl
  have hseq_eq : ∀ n : ℕ, inrAn (pt ((n : ℂ) + 1)⁻¹) = inlAn (pt ((n : ℂ) + 1)⁻¹) := fun n ↦ by
    have hnz : ((n : ℂ) + 1)⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
    have hmemU : (⊤ : (Spec (.of ℂ)).Opens) ≤ (pt ((n : ℂ) + 1)⁻¹).1 ⁻¹ᵁ U :=
      (top_le_preimage_iff ℂ _ U).mpr ((hpt_memU _).mpr hnz)
    let uMor : Spec (.of ℂ) ⟶ U.toScheme :=
      IsOpenImmersion.lift U.ι (pt ((n : ℂ) + 1)⁻¹).1 (by
        rintro _ ⟨q, rfl⟩
        exact ⟨⟨_, hmemU (show q ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)⟩, rfl⟩)
    have hufac : uMor ≫ U.ι = (pt ((n : ℂ) + 1)⁻¹).1 := IsOpenImmersion.lift_fac _ _ _
    apply Subtype.ext
    change (pt ((n : ℂ) + 1)⁻¹).1 ≫ doubleInr P1 U = (pt ((n : ℂ) + 1)⁻¹).1 ≫ doubleInl P1 U
    rw [← hufac, Category.assoc, Category.assoc,
      show U.ι ≫ doubleInr P1 U = U.ι ≫ doubleInl P1 U from Limits.pushout.condition.symm]
  have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ one_div ((n : ℝ) + 1)
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
    simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, one_div] using hcomp
  have hinr_tend : Tendsto (fun n : ℕ ↦ inrAn (pt ((n : ℂ) + 1)⁻¹)) atTop (𝓝 (inrAn (pt 0))) :=
    ((fieldAnalytificationMap_continuous ℂ (doubleInr P1 U) hinr_p).comp
      hpt_cont).continuousAt.tendsto.comp hinv_tend
  have hC_not_cl : ¬ IsClosed C := fun hcl ↦
    hinr0_not (hcl.mem_of_tendsto hinr_tend
      (Eventually.of_forall fun n ↦ ⟨pt ((n : ℂ) + 1)⁻¹, (hseq_eq n).symm⟩))
  have hnot_t2 : ¬ T2Space (ComplexAnalytification pX) :=
    fun _ ↦ hC_not_cl hC_comp.isClosed
  have hnot_sep : ¬ IsSeparated pX :=
    fun hs ↦ hnot_t2 ((isSeparated_base_iff_t2Space pX).mp hs)
  have hnot_sep_an :
      ¬ IsTopSeparated (complexAnalytificationMap pX (Category.comp_id pX)) :=
    fun hs ↦ hnot_sep ((isSeparated_iff_fieldAnalytification_of_isAlgClosed ℂ
      pX (𝟙 (Spec (.of ℂ))) pX (Category.comp_id pX)).mpr hs)
  have hnot_prop : ¬ IsProper pX := fun hp ↦ hnot_sep (by have _ := hp; exact inferInstance)
  exact ⟨X, pX, hlftX, hqcX, hucX, hucX_an, hcompX, hnot_sep, hnot_sep_an, hnot_prop,
    hnot_t2, C, hC_comp, hC_not_cl⟩

/-! ### Exact field dichotomy across locally compact nontrivially normed fields -/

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
    PreservesUniversalClosedness K :=
  fun pX pY f hf _ ↦ universallyClosed_preserved_of_properSpace K pX pY f hf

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

private lemma normHomogPoly_isHomogeneous {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]
    (P : Polynomial K) :
    MvPolynomial.IsHomogeneous (MvPolynomial.map (algebraMap K L) (normHomogPoly P))
      P.natDegree := by
  unfold normHomogPoly
  rw [map_sum]
  refine (MvPolynomial.homogeneousSubmodule (Fin 2) L P.natDegree).sum_mem fun j hj ↦ ?_
  rw [map_mul, map_mul, MvPolynomial.map_C, map_pow, map_pow, MvPolynomial.map_X,
    MvPolynomial.map_X]
  have hle : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : MvPolynomial.IsHomogeneous
      (MvPolynomial.C (algebraMap K L (P.coeff j)) *
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ j) j :=
    MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _
  have h2 : MvPolynomial.IsHomogeneous
      ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (P.natDegree - j))
      (P.natDegree - j) :=
    MvPolynomial.isHomogeneous_X_pow _ _
  have h12 : MvPolynomial.IsHomogeneous
      (MvPolynomial.C (algebraMap K L (P.coeff j)) *
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ j *
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (P.natDegree - j))
      (j + (P.natDegree - j)) := h1.mul h2
  rwa [Nat.add_sub_of_le hle] at h12

private lemma homogeneousComponent_of_isHomogeneous_eq {σ L : Type} [CommRing L]
    {φ : MvPolynomial σ L} {m n : ℕ} (hφ : MvPolynomial.IsHomogeneous φ m) :
    MvPolynomial.homogeneousComponent n φ = if n = m then φ else 0 := by
  by_cases hnm : n = m
  · subst hnm
    rw [if_pos rfl]
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1
    · rfl
    · symm
      by_contra hne
      apply h1
      rw [Finsupp.degree_eq_weight_one]
      exact hφ hne
  · rw [if_neg hnm]
    refine MvPolynomial.homogeneousComponent_eq_zero' n φ fun d hd hdn ↦ hnm ?_
    rw [← hdn, Finsupp.degree_eq_weight_one]
    exact hφ (MvPolynomial.mem_support_iff.mp hd)

private lemma homogeneousComponent_mul_eq_sum {σ L : Type} [CommRing L]
    (H₁ H₂ : MvPolynomial σ L) (n : ℕ) :
    MvPolynomial.homogeneousComponent n (H₁ * H₂) =
      ∑ p ∈ Finset.antidiagonal n,
        MvPolynomial.homogeneousComponent p.1 H₁ * MvPolynomial.homogeneousComponent p.2 H₂ := by
  classical
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  have hdeg_eq : ∀ s : σ →₀ ℕ, Finsupp.degree s = (s.sum fun _ e ↦ e) := fun _ ↦ rfl
  by_cases hd : (d.sum fun _ e ↦ e) = n
  · rw [if_pos ((hdeg_eq d).trans hd), MvPolynomial.coeff_mul]
    simp_rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqsum : (q.1.sum fun _ e ↦ e) + (q.2.sum fun _ e ↦ e) = n := by
      rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finset.mem_antidiagonal.mp hq, hd]
    let p₀ : ℕ × ℕ := (q.1.sum fun _ e ↦ e, q.2.sum fun _ e ↦ e)
    rw [Finset.sum_eq_single p₀]
    · simp only [p₀, MvPolynomial.coeff_homogeneousComponent, hdeg_eq, ↓reduceIte]
    · intro p _ hne
      simp only [MvPolynomial.coeff_homogeneousComponent, hdeg_eq]
      by_cases hp1 : (q.1.sum fun _ e ↦ e) = p.1
      · have hp2 : (q.2.sum fun _ e ↦ e) ≠ p.2 := fun h2 ↦ hne (Prod.ext hp1.symm h2.symm)
        rw [if_neg hp2, mul_zero]
      · rw [if_neg hp1, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hqsum) hnot
  · rw [if_neg (fun h ↦ hd ((hdeg_eq d).symm.trans h))]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    simp only [MvPolynomial.coeff_homogeneousComponent, hdeg_eq]
    by_cases hp1 : (q.1.sum fun _ e ↦ e) = p.1
    · have hp2 : (q.2.sum fun _ e ↦ e) ≠ p.2 := fun h2 ↦ hd (by
        rw [← Finset.mem_antidiagonal.mp hq,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hp1, h2,
          Finset.mem_antidiagonal.mp hp])
      rw [if_neg hp2, mul_zero]
    · rw [if_neg hp1, zero_mul]

private lemma homogeneousComponent_totalDegree_ne_zero {σ L : Type} [CommRing L]
    {H : MvPolynomial σ L} (hH : H ≠ 0) :
    MvPolynomial.homogeneousComponent H.totalDegree H ≠ 0 := by
  have hsup_ne : H.support.Nonempty := MvPolynomial.support_nonempty.mpr hH
  rcases Finset.exists_mem_eq_sup H.support hsup_ne (fun s ↦ s.sum fun _ e ↦ e) with
    ⟨d, hd, hdeq⟩
  intro hzero
  have h0 : (0 : MvPolynomial σ L).coeff d = 0 := rfl
  have hc := (congrArg (fun p : MvPolynomial σ L ↦ p.coeff d) hzero).trans h0
  have hwt : Finsupp.degree d = H.totalDegree := hdeq.symm
  rw [MvPolynomial.coeff_homogeneousComponent, if_pos hwt] at hc
  exact (MvPolynomial.mem_support_iff.mp hd) hc

private lemma poly_X_dvd_of_mul_eq_X_pow {L : Type} [Field L] :
    ∀ (m : ℕ) {h q : Polynomial L}, h * q = Polynomial.X ^ m → ¬ IsUnit h → Polynomial.X ∣ h
  | 0, h, q, hmul, hnu => absurd (IsUnit.of_mul_eq_one q (by simpa using hmul)) hnu
  | m + 1, h, q, hmul, hnu => by
    have hdvd : Polynomial.X ∣ h * q := ⟨Polynomial.X ^ m, by rw [hmul, pow_succ']⟩
    rcases Polynomial.prime_X.dvd_or_dvd hdvd with hX | ⟨q', rfl⟩
    · exact hX
    · have hmul' : (h * q') * Polynomial.X = Polynomial.X ^ m * Polynomial.X := by
        rw [pow_succ] at hmul
        simpa only [mul_assoc, mul_comm Polynomial.X q'] using hmul
      exact poly_X_dvd_of_mul_eq_X_pow m
        (mul_right_cancel₀ Polynomial.X_ne_zero hmul') hnu

private lemma monic_irred_coeff_zero_ne_zero {K : Type} [Field K] {P : Polynomial K}
    (hPirr : Irreducible P) (hd : 2 ≤ P.natDegree) : P.coeff 0 ≠ 0 := by
  intro h0
  rcases Polynomial.X_dvd_iff.mpr h0 with ⟨Q, hPQ⟩
  have hQne : Q ≠ 0 := fun hQ ↦ hPirr.ne_zero (by rw [hPQ, hQ, mul_zero])
  rcases hPirr.isUnit_or_isUnit hPQ with huX | huQ
  · exact Polynomial.not_isUnit_X huX
  · have hdQ : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huQ
    have hdP : P.natDegree = 1 := by
      rw [hPQ, Polynomial.natDegree_mul Polynomial.X_ne_zero hQne, Polynomial.natDegree_X, hdQ]
    omega

private lemma normHomogPoly_eval_one_zero {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]
    {P : Polynomial K} (hPmon : P.Monic) (hd : 1 ≤ P.natDegree) :
    MvPolynomial.eval (Fin.cases (1 : L) (fun _ ↦ 0))
      (MvPolynomial.map (algebraMap K L) (normHomogPoly P)) = 1 := by
  unfold normHomogPoly
  rw [map_sum, map_sum, Finset.sum_eq_single P.natDegree]
  · simp [hPmon.coeff_natDegree]
  · intro j hj hne
    have hlt : j < P.natDegree :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
    have hpos : P.natDegree - j ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    have h1 : (Fin.cases (1 : L) (fun _ ↦ 0) : Fin 2 → L) 1 = 0 := rfl
    simp [h1, zero_pow hpos]
  · intro hnot
    have _ := hd
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree)) hnot

private lemma normHomogPoly_eval_zero_one {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]
    {P : Polynomial K} (hd : 1 ≤ P.natDegree) :
    MvPolynomial.eval (Fin.cases (0 : L) (fun _ ↦ 1))
      (MvPolynomial.map (algebraMap K L) (normHomogPoly P)) = algebraMap K L (P.coeff 0) := by
  unfold normHomogPoly
  rw [map_sum, map_sum, Finset.sum_eq_single 0]
  · have h1 : (Fin.cases (0 : L) (fun _ ↦ 1) : Fin 2 → L) 1 = 1 := rfl
    simp [h1]
  · intro j _ hne
    simp [Fin.cases_zero, zero_pow hne]
  · intro hnot
    have _ := hd
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ P.natDegree)) hnot

/-- All-characteristic geometric irreducibility of `normCurvePoly P`: for every field `K`, every
monic irreducible polynomial `P in K[T]` with `2 <= P.natDegree`, and every field extension `L / K`
(without separability or characteristic hypotheses), `G_P(x, y) = F_P(x, y) - x^{d - 1}` remains
irreducible in `L[x, y]`, and the quotient `L[x, y] / (G_P)` is an integral domain. -/
theorem normCurvePoly_geometricallyIrreducible {K : Type} [Field K] {P : Polynomial K}
    (hPmon : P.Monic) (hPirr : Irreducible P) (hd : 2 ≤ P.natDegree)
    (L : Type) [Field L] [Algebra K L] :
    Irreducible (MvPolynomial.map (algebraMap K L) (normCurvePoly P)) ∧
      IsDomain (MvPolynomial (Fin 2) L ⧸
        Ideal.span {MvPolynomial.map (algebraMap K L) (normCurvePoly P)}) := by
  let d := P.natDegree
  have hd1 : 1 ≤ d := le_trans (Nat.le_succ 1) hd
  have hd_sub_pos : d - 1 ≠ 0 := by omega
  let F : MvPolynomial (Fin 2) L := MvPolynomial.map (algebraMap K L) (normHomogPoly P)
  let W : MvPolynomial (Fin 2) L := (MvPolynomial.X (0 : Fin 2)) ^ (d - 1)
  let G : MvPolynomial (Fin 2) L := MvPolynomial.map (algebraMap K L) (normCurvePoly P)
  have hGeq : G = F - W := by
    change MvPolynomial.map (algebraMap K L) (normHomogPoly P - MvPolynomial.X 0 ^ (d - 1)) = _
    rw [map_sub, map_pow, MvPolynomial.map_X]
  have hFhom : MvPolynomial.IsHomogeneous F d := normHomogPoly_isHomogeneous P
  have hWhom : MvPolynomial.IsHomogeneous W (d - 1) := MvPolynomial.isHomogeneous_X_pow 0 (d - 1)
  have hF10 : MvPolynomial.eval (Fin.cases (1 : L) (fun _ ↦ 0)) F = 1 :=
    normHomogPoly_eval_one_zero hPmon hd1
  have hFne : F ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hF10, h0, map_zero])
  have hP0 : P.coeff 0 ≠ 0 := monic_irred_coeff_zero_ne_zero hPirr hd
  have hF01 : MvPolynomial.eval (Fin.cases (0 : L) (fun _ ↦ 1)) F ≠ 0 := by
    rw [normHomogPoly_eval_zero_one hd1]
    exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr hP0
  have hGcomp : ∀ n : ℕ, MvPolynomial.homogeneousComponent n G =
      (if n = d then F else 0) - (if n = d - 1 then W else 0) := fun n ↦ by
    rw [hGeq, map_sub, homogeneousComponent_of_isHomogeneous_eq hFhom,
      homogeneousComponent_of_isHomogeneous_eq hWhom]
  have hGcomp_d : MvPolynomial.homogeneousComponent d G = F := by
    rw [hGcomp d, if_pos rfl, if_neg (by omega), sub_zero]
  have hGne : G ≠ 0 := fun h0 ↦ hFne (by rw [← hGcomp_d, h0, map_zero])
  have hG_not_unit : ¬ IsUnit G := by
    intro hu
    have hev : IsUnit (MvPolynomial.eval (0 : Fin 2 → L) G) := hu.map _
    have hF0 : MvPolynomial.eval (0 : Fin 2 → L) F = 0 := by
      unfold F normHomogPoly
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0
        have hd0 : d ≠ 0 := by omega
        simp [d, zero_pow hd0]
      · simp [zero_pow hj0]
    have hW0 : MvPolynomial.eval (0 : Fin 2 → L) W = 0 := by
      simp [W, zero_pow hd_sub_pos]
    have hG0 : MvPolynomial.eval (0 : Fin 2 → L) G = 0 := by
      rw [hGeq, map_sub, hF0, hW0, sub_self]
    exact not_isUnit_zero (hG0 ▸ hev)
  have hhom_unit : ∀ (H₁ H₂ : MvPolynomial (Fin 2) L) (a₁ b₁ : ℕ),
      G = H₁ * H₂ → a₁ = H₁.totalDegree → b₁ = H₂.totalDegree →
      a₁ + b₁ = d → MvPolynomial.IsHomogeneous H₁ a₁ →
      MvPolynomial.homogeneousComponent a₁ H₁ * MvPolynomial.homogeneousComponent b₁ H₂ = F →
      IsUnit H₁ := by
    intro H₁ H₂ a₁ b₁ hGH ha₁ hb₁ hab hH₁hom htop
    have hH₁ne : H₁ ≠ 0 := fun h0 ↦ hGne (by rw [hGH, h0, zero_mul])
    by_cases ha0 : a₁ = 0
    · subst ha0
      have hH₁C : H₁ = MvPolynomial.C (H₁.coeff 0) := by
        ext s
        by_cases hs : s = 0
        · subst hs; simp
        · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hs)]
          by_contra hne
          have hdeg : (Finsupp.weight 1 s) = 0 := hH₁hom hne
          apply hs
          ext i
          have hsum : (∑ j : Fin 2, s j) = 0 := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
            simpa using hdeg
          exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      have hc_ne : H₁.coeff 0 ≠ 0 := fun h0 ↦
        hH₁ne (by rw [hH₁C, h0, map_zero])
      rw [hH₁C]
      exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
    · exfalso
      have hH₁_self : MvPolynomial.homogeneousComponent a₁ H₁ = H₁ := by
        rw [homogeneousComponent_of_isHomogeneous_eq hH₁hom, if_pos rfl]
      have hdvdF : H₁ ∣ F := ⟨MvPolynomial.homogeneousComponent b₁ H₂, by
        rw [← htop, hH₁_self]⟩
      have hdvdG : H₁ ∣ G := ⟨H₂, hGH⟩
      have hdvdW : H₁ ∣ W := by
        have hsub : F - G = W := by rw [hGeq]; ring
        exact hsub ▸ dvd_sub hdvdF hdvdG
      rcases hdvdW with ⟨Q, hWmul⟩
      have hH₁_10 : MvPolynomial.eval (Fin.cases (1 : L) (fun _ ↦ 0)) H₁ ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval (Fin.cases (1 : L) (fun _ ↦ 0))) hWmul
        rw [map_mul, h0, zero_mul] at hev
        simp [W] at hev
      let sp : MvPolynomial (Fin 2) L →+* Polynomial L :=
        (MvPolynomial.aeval (R := L)
          (Fin.cases (Polynomial.X : Polynomial L) (fun _ ↦ 1))).toRingHom
      have hspW : sp W = Polynomial.X ^ (d - 1) := by
        simp only [W, map_pow]
        change (MvPolynomial.aeval _ (MvPolynomial.X (0 : Fin 2))) ^ (d - 1) = _
        simp
      have hsp_mul : sp H₁ * sp Q = Polynomial.X ^ (d - 1) := by
        rw [← hspW, ← map_mul, ← hWmul]
      have hsp_coeff : (sp H₁).coeff a₁ =
          MvPolynomial.eval (Fin.cases (1 : L) (fun _ ↦ 0)) H₁ := by
        conv_lhs => rw [H₁.as_sum, map_sum, Polynomial.finsetSum_coeff]
        conv_rhs => rw [H₁.as_sum, map_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_deg : s 0 + s 1 = a₁ := by
          have hw := hH₁hom (MvPolynomial.mem_support_iff.mp hs)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_two] at hw
          simpa using hw
        have hterm : sp (MvPolynomial.monomial s (H₁.coeff s)) =
            Polynomial.C (H₁.coeff s) * Polynomial.X ^ (s 0) := by
          change MvPolynomial.aeval _ (MvPolynomial.monomial s (H₁.coeff s)) = _
          rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
          let pX1 : Fin 2 → Polynomial L := Fin.cases Polynomial.X (fun _ ↦ 1)
          have hprod : (∏ i ∈ s.support, pX1 i ^ s i) = (∏ i : Fin 2, pX1 i ^ s i) :=
            Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
              rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
          have hpX1_0 : pX1 0 = Polynomial.X := rfl
          have hpX1_1 : pX1 1 = 1 := rfl
          rw [hprod, Fin.prod_univ_two, hpX1_0, hpX1_1, one_pow, mul_one]
        rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, MvPolynomial.eval_monomial,
          Finsupp.prod]
        let e10 : Fin 2 → L := Fin.cases (1 : L) (fun _ ↦ 0)
        have hprod2 : (∏ i ∈ s.support, e10 i ^ s i) = (∏ i : Fin 2, e10 i ^ s i) :=
          Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
        rw [hprod2, Fin.prod_univ_two]
        have he10_0 : e10 0 = 1 := rfl
        have he10_1 : e10 1 = 0 := rfl
        rw [he10_0, he10_1]
        by_cases hs1 : s 1 = 0
        · have hs0 : s 0 = a₁ := by omega
          simp [hs0, hs1]
        · have hs0 : a₁ ≠ s 0 := by omega
          simp [hs0, zero_pow hs1]
      have hsp_nu : ¬ IsUnit (sp H₁) := fun hu ↦ by
        have hd0 : (sp H₁).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hle : a₁ ≤ (sp H₁).natDegree :=
          Polynomial.le_natDegree_of_ne_zero (hsp_coeff.symm ▸ hH₁_10)
        omega
      have hXdvd : Polynomial.X ∣ sp H₁ :=
        poly_X_dvd_of_mul_eq_X_pow (d - 1) hsp_mul hsp_nu
      have hev0 : Polynomial.eval 0 (sp H₁) = 0 := by
        rcases hXdvd with ⟨R, hR⟩
        rw [hR, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
      have hcomp0 : (Polynomial.evalRingHom (0 : L)).comp sp =
          MvPolynomial.eval (Fin.cases (0 : L) (fun _ ↦ 1)) :=
        MvPolynomial.ringHom_ext
          (fun c ↦ by
            change Polynomial.eval 0 (MvPolynomial.aeval _ (MvPolynomial.C c)) =
              MvPolynomial.eval _ (MvPolynomial.C c)
            simp)
          (fun i ↦ Fin.cases
            (by
              change Polynomial.eval 0 (MvPolynomial.aeval _ (MvPolynomial.X (0 : Fin 2))) =
                MvPolynomial.eval _ (MvPolynomial.X (0 : Fin 2))
              simp)
            (fun j ↦ by
              have hj : j = 0 := Subsingleton.elim _ _
              subst hj
              change Polynomial.eval 0 (MvPolynomial.aeval _ (MvPolynomial.X (1 : Fin 2))) =
                MvPolynomial.eval _ (MvPolynomial.X (1 : Fin 2))
              rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]
              exact Polynomial.eval_one) i)
      have hH₁_01 : MvPolynomial.eval (Fin.cases (0 : L) (fun _ ↦ 1)) H₁ = 0 :=
        (RingHom.congr_fun hcomp0 H₁).symm.trans hev0
      apply hF01
      rcases hdvdF with ⟨R, hFR⟩
      rw [hFR, map_mul, hH₁_01, zero_mul]
  have hirr : Irreducible G := by
    refine ⟨hG_not_unit, fun H₁ H₂ hGH ↦ ?_⟩
    have hH₁ne : H₁ ≠ 0 := fun h0 ↦ hGne (by rw [hGH, h0, zero_mul])
    have hH₂ne : H₂ ≠ 0 := fun h0 ↦ hGne (by rw [hGH, h0, mul_zero])
    let a₁ := H₁.totalDegree
    let b₁ := H₂.totalDegree
    have hH₁_top : MvPolynomial.homogeneousComponent a₁ H₁ ≠ 0 :=
      homogeneousComponent_totalDegree_ne_zero hH₁ne
    have hH₂_top : MvPolynomial.homogeneousComponent b₁ H₂ ≠ 0 :=
      homogeneousComponent_totalDegree_ne_zero hH₂ne
    have htop_eq : MvPolynomial.homogeneousComponent (a₁ + b₁) G =
        MvPolynomial.homogeneousComponent a₁ H₁ * MvPolynomial.homogeneousComponent b₁ H₂ := by
      rw [hGH, homogeneousComponent_mul_eq_sum, Finset.sum_eq_single (a₁, b₁)]
      · intro p hp hne
        have hps : p.1 + p.2 = a₁ + b₁ := Finset.mem_antidiagonal.mp hp
        by_cases h1 : a₁ < p.1
        · rw [MvPolynomial.homogeneousComponent_eq_zero p.1 H₁ h1, zero_mul]
        · have h2 : b₁ < p.2 := by
            rcases lt_or_eq_of_le (not_lt.mp h1) with hlt | heq
            · omega
            · exact lt_of_le_of_ne (by omega) fun h2eq ↦ hne (Prod.ext heq h2eq.symm)
          rw [MvPolynomial.homogeneousComponent_eq_zero p.2 H₂ h2, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : a₁ + b₁ = a₁ + b₁)) hnot
    have htop_ne : MvPolynomial.homogeneousComponent (a₁ + b₁) G ≠ 0 :=
      htop_eq.symm ▸ mul_ne_zero hH₁_top hH₂_top
    have hab_le : a₁ + b₁ ≤ d := by
      by_contra hgt
      apply htop_ne
      rw [hGcomp (a₁ + b₁), if_neg (by omega), if_neg (by omega), sub_self]
    have hab_eq : a₁ + b₁ = d := by
      by_contra hne
      have hlt : a₁ + b₁ < d := lt_of_le_of_ne hab_le hne
      have hGd_zero : MvPolynomial.homogeneousComponent d G = 0 := by
        rw [hGH, homogeneousComponent_mul_eq_sum]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hps : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
        by_cases h1 : a₁ < p.1
        · rw [MvPolynomial.homogeneousComponent_eq_zero p.1 H₁ h1, zero_mul]
        · have h2 : b₁ < p.2 := by omega
          rw [MvPolynomial.homogeneousComponent_eq_zero p.2 H₂ h2, mul_zero]
      exact hFne (hGcomp_d ▸ hGd_zero)
    have htop_F :
        MvPolynomial.homogeneousComponent a₁ H₁ * MvPolynomial.homogeneousComponent b₁ H₂ = F := by
      rw [← htop_eq, hab_eq, hGcomp_d]
    have hex₁ : ∃ k, MvPolynomial.homogeneousComponent k H₁ ≠ 0 := ⟨a₁, hH₁_top⟩
    have hex₂ : ∃ k, MvPolynomial.homogeneousComponent k H₂ ≠ 0 := ⟨b₁, hH₂_top⟩
    let a₀ := @Nat.find (fun k ↦ MvPolynomial.homogeneousComponent k H₁ ≠ 0)
      (fun _ ↦ Classical.propDecidable _) hex₁
    let b₀ := @Nat.find (fun k ↦ MvPolynomial.homogeneousComponent k H₂ ≠ 0)
      (fun _ ↦ Classical.propDecidable _) hex₂
    have ha₀_ne : MvPolynomial.homogeneousComponent a₀ H₁ ≠ 0 :=
      @Nat.find_spec (fun k ↦ MvPolynomial.homogeneousComponent k H₁ ≠ 0)
        (fun _ ↦ Classical.propDecidable _) hex₁
    have hb₀_ne : MvPolynomial.homogeneousComponent b₀ H₂ ≠ 0 :=
      @Nat.find_spec (fun k ↦ MvPolynomial.homogeneousComponent k H₂ ≠ 0)
        (fun _ ↦ Classical.propDecidable _) hex₂
    have ha₀_min : ∀ k < a₀, MvPolynomial.homogeneousComponent k H₁ = 0 := fun k hk ↦
      Classical.not_not.mp
        (@Nat.find_min (fun m ↦ MvPolynomial.homogeneousComponent m H₁ ≠ 0)
          (fun _ ↦ Classical.propDecidable _) hex₁ (m := k) hk)
    have hb₀_min : ∀ k < b₀, MvPolynomial.homogeneousComponent k H₂ = 0 := fun k hk ↦
      Classical.not_not.mp
        (@Nat.find_min (fun m ↦ MvPolynomial.homogeneousComponent m H₂ ≠ 0)
          (fun _ ↦ Classical.propDecidable _) hex₂ (m := k) hk)
    have ha₀_le : a₀ ≤ a₁ :=
      @Nat.find_min' (fun m ↦ MvPolynomial.homogeneousComponent m H₁ ≠ 0)
        (fun _ ↦ Classical.propDecidable _) hex₁ a₁ hH₁_top
    have hb₀_le : b₀ ≤ b₁ :=
      @Nat.find_min' (fun m ↦ MvPolynomial.homogeneousComponent m H₂ ≠ 0)
        (fun _ ↦ Classical.propDecidable _) hex₂ b₁ hH₂_top
    have hbot_eq : MvPolynomial.homogeneousComponent (a₀ + b₀) G =
        MvPolynomial.homogeneousComponent a₀ H₁ * MvPolynomial.homogeneousComponent b₀ H₂ := by
      rw [hGH, homogeneousComponent_mul_eq_sum, Finset.sum_eq_single (a₀, b₀)]
      · intro p hp hne
        have hps : p.1 + p.2 = a₀ + b₀ := Finset.mem_antidiagonal.mp hp
        by_cases h1 : p.1 < a₀
        · rw [ha₀_min p.1 h1, zero_mul]
        · have h2 : p.2 < b₀ := by
            rcases lt_or_eq_of_le (not_lt.mp h1) with hlt | heq
            · omega
            · exact lt_of_le_of_ne (by omega) fun h2eq ↦ hne (Prod.ext heq.symm h2eq)
          rw [hb₀_min p.2 h2, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : a₀ + b₀ = a₀ + b₀)) hnot
    have hbot_ge : d - 1 ≤ a₀ + b₀ := by
      by_contra hlt
      apply mul_ne_zero ha₀_ne hb₀_ne
      rw [← hbot_eq, hGcomp (a₀ + b₀), if_neg (by omega), if_neg (by omega), sub_self]
    have heq_or : a₀ = a₁ ∨ b₀ = b₁ := by omega
    rcases heq_or with haeq | hbeq
    · left
      have hhom₁ : MvPolynomial.IsHomogeneous H₁ a₁ := by
        have hsum : H₁ = MvPolynomial.homogeneousComponent a₁ H₁ := by
          refine (MvPolynomial.sum_homogeneousComponent H₁).symm.trans
            (Finset.sum_eq_single a₁ (fun k hk hne ↦ ?_) (fun hnot ↦
              absurd (Finset.mem_range.mpr (Nat.lt_succ_self a₁)) hnot))
          exact ha₀_min k (haeq.symm ▸
            lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne)
        rw [hsum]
        exact MvPolynomial.homogeneousComponent_isHomogeneous a₁ H₁
      exact hhom_unit H₁ H₂ a₁ b₁ hGH rfl rfl hab_eq hhom₁ htop_F
    · right
      have hhom₂ : MvPolynomial.IsHomogeneous H₂ b₁ := by
        have hsum : H₂ = MvPolynomial.homogeneousComponent b₁ H₂ := by
          refine (MvPolynomial.sum_homogeneousComponent H₂).symm.trans
            (Finset.sum_eq_single b₁ (fun k hk hne ↦ ?_) (fun hnot ↦
              absurd (Finset.mem_range.mpr (Nat.lt_succ_self b₁)) hnot))
          exact hb₀_min k (hbeq.symm ▸
            lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne)
        rw [hsum]
        exact MvPolynomial.homogeneousComponent_isHomogeneous b₁ H₂
      exact hhom_unit H₂ H₁ b₁ a₁ (hGH.trans (mul_comm H₁ H₂)) rfl rfl
        ((add_comm b₁ a₁).trans hab_eq) hhom₂ ((mul_comm _ _).trans htop_F)
  have hprime : (Ideal.span ({G} : Set (MvPolynomial (Fin 2) L))).IsPrime :=
    (Ideal.span_singleton_prime hGne).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
  have _ := hprime
  exact ⟨hirr, Ideal.Quotient.isDomain _⟩

private lemma normHomogPoly_eval_scale {K : Type} [Field K] (P : Polynomial K)
    (c : K) (v : Fin 2 → K) :
    MvPolynomial.eval (c • v) (normHomogPoly P) =
      c ^ P.natDegree * MvPolynomial.eval v (normHomogPoly P) := by
  unfold normHomogPoly
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.smul_apply,
    smul_eq_mul, mul_pow]
  have hpow : c ^ j * c ^ (P.natDegree - j) = c ^ P.natDegree := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  calc
    P.coeff j * (c ^ j * v 0 ^ j) * (c ^ (P.natDegree - j) * v 1 ^ (P.natDegree - j))
        = (c ^ j * c ^ (P.natDegree - j)) * (P.coeff j * v 0 ^ j * v 1 ^ (P.natDegree - j)) := by
          ring
    _ = c ^ P.natDegree * (P.coeff j * v 0 ^ j * v 1 ^ (P.natDegree - j)) := by rw [hpow]

private lemma normHomogPoly_eval_ne_zero {K : Type} [Field K] {P : Polynomial K}
    (hPmon : P.Monic) (hPirr : Irreducible P) (hd : 2 ≤ P.natDegree)
    {v : Fin 2 → K} (hv : v ≠ 0) :
    MvPolynomial.eval v (normHomogPoly P) ≠ 0 := by
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (funext fun i ↦
      Fin.cases hv0 (fun j ↦ (Subsingleton.elim j 0).symm ▸ hv1) i)
    have hsc : v = v 0 • (Fin.cases (1 : K) (fun _ ↦ 0) : Fin 2 → K) :=
      funext fun i ↦ Fin.cases (by simp)
        (fun j ↦ by
          have hj : j = 0 := Subsingleton.elim _ _
          subst hj
          change v 1 = v 0 * 0
          rw [mul_zero, hv1]) i
    rw [hsc, normHomogPoly_eval_scale]
    have h10 : MvPolynomial.eval (Fin.cases (1 : K) (fun _ ↦ 0)) (normHomogPoly P) = 1 := by
      have hm := normHomogPoly_eval_one_zero (L := K) hPmon (le_trans (Nat.le_succ 1) hd)
      have hid : algebraMap K K = RingHom.id K := RingHom.ext fun _ ↦ rfl
      rwa [hid, MvPolynomial.map_id] at hm
    rw [h10, mul_one]
    exact pow_ne_zero P.natDegree hv0
  · have heq : MvPolynomial.eval v (normHomogPoly P) =
        v 1 ^ P.natDegree * Polynomial.eval (v 0 / v 1) P := by
      unfold normHomogPoly
      rw [map_sum, Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, div_pow]
      have hpow : v 1 ^ P.natDegree = v 1 ^ j * v 1 ^ (P.natDegree - j) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]
      have hv1j : v 1 ^ j ≠ 0 := pow_ne_zero j hv1
      field_simp [hv1j]
    rw [heq]
    refine mul_ne_zero (pow_ne_zero P.natDegree hv1) fun hroot ↦ ?_
    rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨Q, hPQ⟩
    have hQne : Q ≠ 0 := fun hQ ↦ hPirr.ne_zero (by rw [hPQ, hQ, mul_zero])
    rcases hPirr.isUnit_or_isUnit hPQ with hu1 | huQ
    · have hd1 := Polynomial.natDegree_eq_zero_of_isUnit hu1
      rw [Polynomial.natDegree_X_sub_C] at hd1
      exact one_ne_zero hd1
    · have hdQ := Polynomial.natDegree_eq_zero_of_isUnit huQ
      have hdP : P.natDegree = 1 := by
        rw [hPQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hQne,
          Polynomial.natDegree_X_sub_C, hdQ]
      omega

private lemma mvPoly_continuous_eval {σ K : Type} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] (q : MvPolynomial σ K) :
    Continuous (fun v : σ → K ↦ MvPolynomial.eval v q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using continuous_const
  | add q₁ q₂ h₁ h₂ =>
    exact (h₁.add h₂).congr fun v ↦ (map_add (MvPolynomial.eval v) q₁ q₂).symm
  | mul_X q i hq =>
    exact (hq.mul (continuous_apply i)).congr fun v ↦
      ((map_mul (MvPolynomial.eval v) q (MvPolynomial.X i)).trans
        (congrArg (MvPolynomial.eval v q * ·) (MvPolynomial.eval_X i))).symm

private lemma normCurve_zeroSet_isCompact (K : Type) [NontriviallyNormedField K] [ProperSpace K]
    {P : Polynomial K} (hPmon : P.Monic) (hPirr : Irreducible P) (hd : 2 ≤ P.natDegree) :
    IsCompact {v : Fin 2 → K | MvPolynomial.eval v (normCurvePoly P) = 0} := by
  let d := P.natDegree
  have hev_cont : Continuous (fun v : Fin 2 → K ↦ MvPolynomial.eval v (normCurvePoly P)) :=
    mvPoly_continuous_eval (normCurvePoly P)
  have hcl : IsClosed {v : Fin 2 → K | MvPolynomial.eval v (normCurvePoly P) = 0} :=
    isClosed_singleton.preimage hev_cont
  rcases NormedField.exists_one_lt_norm K with ⟨π, hπ⟩
  have hπpos : 0 < ‖π‖ := lt_trans zero_lt_one hπ
  have hπne : π ≠ 0 := norm_pos_iff.mp hπpos
  let Ann : Set (Fin 2 → K) := {v : Fin 2 → K | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ ‖π‖}
  have hAnn_cl : IsClosed Ann :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hAnn_sub : Ann ⊆ Metric.closedBall (0 : Fin 2 → K) ‖π‖ := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hv.2
  have hAnn_comp : IsCompact Ann := (isCompact_closedBall 0 ‖π‖).of_isClosed_subset hAnn_cl hAnn_sub
  let v₁ : Fin 2 → K := Fin.cases 1 (fun _ ↦ 0)
  have hv₁_norm : ‖v₁‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
      Fin.cases (by simp [v₁]) (fun j ↦ by
        have hj : j = 0 := Subsingleton.elim _ _; subst hj
        change ‖(0 : K)‖ ≤ 1; simp) i)
    (by simpa [v₁] using norm_le_pi_norm v₁ 0)
  have hAnn_ne : Ann.Nonempty := ⟨v₁, by
    change 1 ≤ ‖v₁‖ ∧ ‖v₁‖ ≤ ‖π‖
    rw [hv₁_norm]
    exact ⟨le_rfl, le_of_lt hπ⟩⟩
  have hF_cont : Continuous (fun v : Fin 2 → K ↦ ‖MvPolynomial.eval v (normHomogPoly P)‖) :=
    continuous_norm.comp (mvPoly_continuous_eval (normHomogPoly P))
  rcases hAnn_comp.exists_isMinOn hAnn_ne hF_cont.continuousOn with ⟨v₀, hv₀Ann, hv₀min⟩
  let m : ℝ := ‖MvPolynomial.eval v₀ (normHomogPoly P)‖
  have hv₀_ne : v₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hv₀Ann.1)
  have hm_pos : 0 < m :=
    norm_pos_iff.mpr (normHomogPoly_eval_ne_zero hPmon hPirr hd hv₀_ne)
  let R : ℝ := max 1 (‖π‖ ^ d / m)
  refine (isCompact_closedBall (0 : Fin 2 → K) R).of_isClosed_subset hcl fun v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hv_le : ‖v‖ ≤ 1
  · exact le_trans hv_le (le_max_left _ _)
  · have hv_gt : 1 < ‖v‖ := not_le.mp hv_le
    rcases exists_nat_gt (Real.log ‖v‖ / Real.log ‖π‖) with ⟨N, hN⟩
    have hlogπ : 0 < Real.log ‖π‖ := Real.log_pos hπ
    have hex_k : ∃ k : ℕ, ‖v‖ ≤ ‖π‖ ^ (k + 1) := by
      refine ⟨N, le_of_lt ?_⟩
      have h1 : Real.log ‖v‖ < (N : ℝ) * Real.log ‖π‖ := (div_lt_iff₀ hlogπ).mp hN
      have h2 : Real.log ‖v‖ < ((N + 1 : ℕ) : ℝ) * Real.log ‖π‖ := by
        push_cast; linarith
      rw [← Real.log_pow] at h2
      exact (Real.log_lt_log_iff (lt_trans zero_lt_one hv_gt) (pow_pos hπpos _)).mp h2
    let k := @Nat.find (fun k : ℕ ↦ ‖v‖ ≤ ‖π‖ ^ (k + 1))
      (fun _ ↦ Classical.propDecidable _) hex_k
    have hk_hi : ‖v‖ ≤ ‖π‖ ^ (k + 1) :=
      @Nat.find_spec (fun k : ℕ ↦ ‖v‖ ≤ ‖π‖ ^ (k + 1))
        (fun _ ↦ Classical.propDecidable _) hex_k
    have hk_lo : ‖π‖ ^ k ≤ ‖v‖ := by
      cases hk : k with
      | zero => simp [le_of_lt hv_gt]
      | succ k' =>
        have hlt_k : k' < k := hk ▸ Nat.lt_succ_self k'
        exact le_of_lt (not_le.mp
          (@Nat.find_min (fun m : ℕ ↦ ‖v‖ ≤ ‖π‖ ^ (m + 1))
            (fun _ ↦ Classical.propDecidable _) hex_k (m := k') hlt_k))
    let w : Fin 2 → K := (π ^ k)⁻¹ • v
    have hw_norm : ‖w‖ = ‖v‖ / ‖π‖ ^ k := by
      rw [norm_smul, norm_inv, norm_pow, div_eq_inv_mul, mul_comm]
    have hπk_pos : 0 < ‖π‖ ^ k := pow_pos hπpos k
    have hwAnn : w ∈ Ann := by
      refine ⟨?_, ?_⟩
      · rw [hw_norm, one_le_div hπk_pos]; exact hk_lo
      · rw [hw_norm, div_le_iff₀ hπk_pos, ← pow_succ']; exact hk_hi
    have hm_le : m ≤ ‖MvPolynomial.eval w (normHomogPoly P)‖ := hv₀min hwAnn
    have hveq : v = (π ^ k) • w := by
      simp [w, smul_smul, pow_ne_zero k hπne]
    have hFv : ‖MvPolynomial.eval v (normHomogPoly P)‖ =
        (‖π‖ ^ k) ^ d * ‖MvPolynomial.eval w (normHomogPoly P)‖ := by
      rw [hveq, normHomogPoly_eval_scale, norm_mul, norm_pow, norm_pow]
    have hFeq : MvPolynomial.eval v (normHomogPoly P) = v 0 ^ (d - 1) := by
      have h0 : MvPolynomial.eval v (normHomogPoly P) - v 0 ^ (d - 1) = 0 := by
        simpa [normCurvePoly, d] using hv
      exact sub_eq_zero.mp h0
    have hv0_le : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
    have hbound1 : m * (‖π‖ ^ k) ^ d ≤ ‖v‖ ^ (d - 1) := by
      calc
        m * (‖π‖ ^ k) ^ d ≤ ‖MvPolynomial.eval w (normHomogPoly P)‖ * (‖π‖ ^ k) ^ d :=
          mul_le_mul_of_nonneg_right hm_le (pow_nonneg (le_of_lt hπk_pos) d)
        _ = ‖MvPolynomial.eval v (normHomogPoly P)‖ := by rw [hFv, mul_comm]
        _ = ‖v 0‖ ^ (d - 1) := by rw [hFeq, norm_pow]
        _ ≤ ‖v‖ ^ (d - 1) := pow_le_pow_left₀ (norm_nonneg _) hv0_le (d - 1)
    have hbound2 : m * (‖v‖ / ‖π‖) ^ d ≤ ‖v‖ ^ (d - 1) := by
      have hdiv_le : ‖v‖ / ‖π‖ ≤ ‖π‖ ^ k := by
        rw [div_le_iff₀ hπpos, ← pow_succ]; exact hk_hi
      have hdiv_nn : 0 ≤ ‖v‖ / ‖π‖ := div_nonneg (norm_nonneg v) (le_of_lt hπpos)
      exact le_trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdiv_nn hdiv_le d) (le_of_lt hm_pos))
        hbound1
    have hv_pow : 0 < ‖v‖ ^ (d - 1) := pow_pos (lt_trans zero_lt_one hv_gt) (d - 1)
    have hπd_pos : 0 < ‖π‖ ^ d := pow_pos hπpos d
    have hd_split : ‖v‖ ^ d = ‖v‖ ^ (d - 1) * ‖v‖ := by
      rw [← pow_succ, show d - 1 + 1 = d by omega]
    have hbound3 : m * ‖v‖ ≤ ‖π‖ ^ d := by
      have h := (mul_le_mul_iff_left₀ hπd_pos).mpr hbound2
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hπd_pos), hd_split] at h
      have h' : ‖v‖ ^ (d - 1) * (m * ‖v‖) ≤ ‖v‖ ^ (d - 1) * ‖π‖ ^ d := by linarith
      exact le_of_mul_le_mul_left h' hv_pow
    exact le_trans ((le_div_iff₀ hm_pos).mpr (by linarith)) (le_max_right _ _)

private lemma normCurve_zeroSet_infinite (K : Type) [NontriviallyNormedField K]
    {P : Polynomial K} (hPmon : P.Monic) (hPirr : Irreducible P) (hd : 2 ≤ P.natDegree) :
    Infinite {v : Fin 2 → K | MvPolynomial.eval v (normCurvePoly P) = 0} := by
  let d := P.natDegree
  rcases NormedField.exists_one_lt_norm K with ⟨π, hπ⟩
  have hπpos : 0 < ‖π‖ := lt_trans zero_lt_one hπ
  have hπ_inj : Function.Injective (fun n : ℕ ↦ π ^ n) := fun m n h ↦ by
    have heq : π ^ m = π ^ n := h
    have hn : ‖π‖ ^ m = ‖π‖ ^ n := by rw [← norm_pow, ← norm_pow, heq]
    exact StrictMono.injective (pow_right_strictMono₀ hπ) hn
  let param : K → {v : Fin 2 → K | MvPolynomial.eval v (normCurvePoly P) = 0} := fun t ↦
    let wt : Fin 2 → K := Fin.cases 1 (fun _ ↦ t)
    let c : K := (MvPolynomial.eval wt (normHomogPoly P))⁻¹
    ⟨c • wt, by
      have hwt_ne : wt ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
      have hFne : MvPolynomial.eval wt (normHomogPoly P) ≠ 0 :=
        normHomogPoly_eval_ne_zero hPmon hPirr hd hwt_ne
      change MvPolynomial.eval (c • wt) (normCurvePoly P) = 0
      unfold normCurvePoly
      rw [map_sub, map_pow, MvPolynomial.eval_X]
      rw [normHomogPoly_eval_scale]
      have hw0 : (c • wt) 0 = c := by simp [wt]
      rw [hw0]
      have hcd : c ^ d * MvPolynomial.eval wt (normHomogPoly P) = c ^ (d - 1) := by
        have hsplit : c ^ d = c ^ (d - 1) * c := by
          rw [← pow_succ, show d - 1 + 1 = d by omega]
        rw [hsplit, mul_assoc, inv_mul_cancel₀ hFne, mul_one]
      exact sub_eq_zero.mpr hcd⟩
  have hparam_inj : Function.Injective param := fun t₁ t₂ h ↦ by
    have h0 : (param t₁).1 0 = (param t₂).1 0 := congrFun (congrArg Subtype.val h) 0
    have h1 : (param t₁).1 1 = (param t₂).1 1 := congrFun (congrArg Subtype.val h) 1
    have hwt1 : (Fin.cases (1 : K) (fun _ ↦ t₁) : Fin 2 → K) ≠ 0 :=
      fun hz ↦ one_ne_zero (congrFun hz 0)
    have hc1_ne : (param t₁).1 0 ≠ 0 := by
      change (MvPolynomial.eval _ (normHomogPoly P))⁻¹ * 1 ≠ 0
      rw [mul_one]
      exact inv_ne_zero (normHomogPoly_eval_ne_zero hPmon hPirr hd hwt1)
    have hr1 : (param t₁).1 1 / (param t₁).1 0 = t₁ := by
      have hp1 : (param t₁).1 1 = (param t₁).1 0 * t₁ := by
        change _ * t₁ = (_ * 1) * t₁; rw [mul_one]
      rw [hp1, mul_div_cancel_left₀ t₁ hc1_ne]
    have hr2 : (param t₂).1 1 / (param t₂).1 0 = t₂ := by
      have hc2_ne : (param t₂).1 0 ≠ 0 := h0 ▸ hc1_ne
      have hp2 : (param t₂).1 1 = (param t₂).1 0 * t₂ := by
        change _ * t₂ = (_ * 1) * t₂; rw [mul_one]
      rw [hp2, mul_div_cancel_left₀ t₂ hc2_ne]
    rw [← hr1, ← hr2, h0, h1]
  exact Infinite.of_injective (fun n : ℕ ↦ param (π ^ n)) (hparam_inj.comp hπ_inj)

private lemma normCurve_pullback_not_closed {K : Type} [Field K] {P : Polynomial K}
    (hPmon : P.Monic) (hd : 2 ≤ P.natDegree) :
    let A := MvPolynomial (Fin 2) K ⧸ Ideal.span {normCurvePoly P}
    let pC : Spec (.of A) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K A))
    let pT : Spec (.of (Polynomial K)) ⟶ Spec (.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))
    ¬ IsClosedMap (pullback.snd pC pT).base := by
  intro A pC pT hcl_map
  let d := P.natDegree
  let iso : pullback pC pT ≅ Spec (.of (TensorProduct K A (Polynomial K))) :=
    pullbackSpecIso K A (Polynomial K)
  have hsnd : iso.inv ≫ pullback.snd pC pT =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := Polynomial K)).toRingHom) :=
    pullbackSpecIso_inv_snd K A (Polynomial K)
  let yA : A := Ideal.Quotient.mk (Ideal.span {normCurvePoly P}) (MvPolynomial.X 1)
  let zElem : TensorProduct K A (Polynomial K) := yA ⊗ₜ[K] (Polynomial.X : Polynomial K) - 1
  let Z : Set (Spec (.of (TensorProduct K A (Polynomial K)))) :=
    PrimeSpectrum.zeroLocus ({zElem} : Set (TensorProduct K A (Polynomial K)))
  have hZcl : IsClosed Z := PrimeSpectrum.isClosed_zeroLocus _
  let Z' : Set (pullback pC pT : Scheme.{0}) := iso.hom.base ⁻¹' Z
  have hZ'cl : IsClosed Z' := hZcl.preimage iso.hom.continuous
  let gRight : Spec (.of (TensorProduct K A (Polynomial K))) ⟶ Spec (.of (Polynomial K)) :=
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := Polynomial K)).toRingHom)
  have himg : (pullback.snd pC pT).base '' Z' = gRight.base '' Z := by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨iso.hom.base w, hw, ?_⟩
      have hhg : iso.hom ≫ gRight = pullback.snd pC pT := by
        rw [← Iso.eq_inv_comp]; exact hsnd.symm
      exact congrArg (fun h ↦ h.base w) hhg
    · rintro ⟨u, hu, rfl⟩
      refine ⟨iso.inv.base u, ?_, ?_⟩
      · change (iso.inv ≫ iso.hom).base u ∈ Z
        rwa [Iso.inv_hom_id]
      · change (iso.inv ≫ pullback.snd pC pT).base u = gRight.base u
        rw [hsnd]
  have hbot_in : ((⊥ : PrimeSpectrum (Polynomial K)) : Spec (.of (Polynomial K))) ∈
      gRight.base '' Z := by
    let E := FractionRing (Polynomial K)
    let _ : Algebra K E :=
      ((algebraMap (Polynomial K) E).comp (algebraMap K (Polynomial K))).toAlgebra
    let tE : E := algebraMap (Polynomial K) E Polynomial.X
    have htE_ne : tE ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero
      (IsFractionRing.injective (Polynomial K) E (h0.trans (map_zero _).symm))
    let Q : Polynomial E :=
      (∑ j ∈ Finset.range (d + 1),
        Polynomial.C (algebraMap K E (P.coeff j) * tE ^ j) * Polynomial.X ^ j) -
        Polynomial.C (tE ^ d) * Polynomial.X ^ (d - 1)
    have hQcoeff_d : Q.coeff d = tE ^ d := by
      simp only [Q, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single d]
      · have hne : d ≠ d - 1 := by omega
        simp [d, hPmon.coeff_natDegree, if_neg hne]
      · intro j _ hne
        simp [if_neg (Ne.symm hne)]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
    have hQdeg_ne : Q.degree ≠ 0 := by
      intro hdeg0
      have hnd : Q.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg0)
      have hle : d ≤ Q.natDegree :=
        Polynomial.le_natDegree_of_ne_zero (hQcoeff_d.symm ▸ pow_ne_zero d htE_ne)
      omega
    let M := Polynomial.SplittingField Q
    have hsplits : (Q.map (algebraMap E M)).Splits := Polynomial.SplittingField.splits Q
    have hmap_deg : (Q.map (algebraMap E M)).degree ≠ 0 := by
      rwa [Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap E M))]
    rcases hsplits.exists_eval_eq_zero hmap_deg with ⟨u, hu⟩
    let _ : Algebra K M := ((algebraMap E M).comp (algebraMap K E)).toAlgebra
    let tM : M := algebraMap E M tE
    have htM_ne : tM ≠ 0 :=
      (map_ne_zero_iff (algebraMap E M) (RingHom.injective _)).mpr htE_ne
    let evM : MvPolynomial (Fin 2) K →ₐ[K] M :=
      MvPolynomial.aeval (R := K) (Fin.cases u (fun _ ↦ tM⁻¹))
    have hevG : evM (normCurvePoly P) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero d htM_ne)
      rw [mul_zero]
      unfold normCurvePoly
      rw [map_sub, mul_sub, map_pow, MvPolynomial.aeval_X]
      simp only [Fin.cases_zero]
      have hsum : tM ^ d * evM (normHomogPoly P) =
          ∑ j ∈ Finset.range (d + 1),
            algebraMap E M (algebraMap K E (P.coeff j) * tE ^ j) * u ^ j := by
        unfold normHomogPoly
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hfc1 : (Fin.cases u (fun _ ↦ tM⁻¹) : Fin 2 → M) 1 = tM⁻¹ := rfl
        simp only [evM, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Fin.cases_zero, hfc1]
        have halg : (algebraMap K M) (P.coeff j) = algebraMap E M (algebraMap K E (P.coeff j)) :=
          rfl
        have htpow : tM ^ d * (tM⁻¹) ^ (d - j) = tM ^ j := by
          have hsp : tM ^ d = tM ^ j * tM ^ (d - j) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          rw [hsp, mul_assoc, ← mul_pow, mul_inv_cancel₀ htM_ne, one_pow, mul_one]
        calc
          tM ^ d * ((algebraMap K M) (P.coeff j) * u ^ j * (tM⁻¹) ^ (d - j))
              = (algebraMap K M) (P.coeff j) * (tM ^ d * (tM⁻¹) ^ (d - j)) * u ^ j := by ring
          _ = algebraMap E M (algebraMap K E (P.coeff j)) * (algebraMap E M tE) ^ j * u ^ j := by
                rw [htpow, halg]
      rw [hsum]
      have hQu : Polynomial.eval u (Q.map (algebraMap E M)) =
          (∑ j ∈ Finset.range (d + 1),
            algebraMap E M (algebraMap K E (P.coeff j) * tE ^ j) * u ^ j) -
            tM ^ d * u ^ (d - 1) := by
        simp only [Q, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, map_pow, tM]
      rw [← hQu]
      exact hu
    have hkerG : Ideal.span ({normCurvePoly P} : Set (MvPolynomial (Fin 2) K)) ≤
        RingHom.ker evM.toRingHom :=
      Ideal.span_le.mpr fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hevG
    let φA : A →ₐ[K] M := Ideal.Quotient.liftₐ _ evM fun a ha ↦ hkerG ha
    let φT : Polynomial K →ₐ[K] M :=
      { toRingHom := (algebraMap E M).comp (algebraMap (Polynomial K) E)
        commutes' := fun _ ↦ rfl }
    let Φ : TensorProduct K A (Polynomial K) →ₐ[K] M :=
      Algebra.TensorProduct.lift φA φT fun _ _ ↦ mul_comm _ _
    let qZ : PrimeSpectrum (TensorProduct K A (Polynomial K)) :=
      ⟨RingHom.ker Φ.toRingHom, RingHom.ker_isPrime Φ.toRingHom⟩
    have hqZ_mem : (qZ : Spec (.of (TensorProduct K A (Polynomial K)))) ∈ Z := by
      intro t ht
      rw [Set.mem_singleton_iff.mp ht]
      have hy : φA yA = tM⁻¹ := MvPolynomial.aeval_X _ (1 : Fin 2)
      have hX : φT Polynomial.X = tM := rfl
      let Φr : TensorProduct K A (Polynomial K) →+* M := Φ.toRingHom
      have htmul : Φr (yA ⊗ₜ[K] Polynomial.X) = 1 :=
        (Algebra.TensorProduct.lift_tmul φA φT _ yA Polynomial.X).trans
          (by rw [hy, hX, inv_mul_cancel₀ htM_ne])
      exact (map_sub Φr _ 1).trans ((congrArg₂ (· - ·) htmul Φr.map_one).trans (sub_self 1))
    have hφT_inj : Function.Injective φT :=
      (RingHom.injective (algebraMap E M)).comp (IsFractionRing.injective (Polynomial K) E)
    refine ⟨qZ, hqZ_mem, PrimeSpectrum.ext (Ideal.ext fun r ↦ ?_)⟩
    have hΦr : Φ (1 ⊗ₜ[K] r) = φT r :=
      (Algebra.TensorProduct.lift_tmul φA φT _ (1 : A) r).trans
        ((congrArg (· * φT r) (map_one φA)).trans (one_mul (φT r)))
    change Φ (1 ⊗ₜ[K] r) = 0 ↔ r ∈ (⊥ : Ideal (Polynomial K))
    rw [hΦr, Ideal.mem_bot]
    exact ⟨fun h ↦ hφT_inj (h.trans (map_zero φT).symm), fun h ↦ h.symm ▸ map_zero φT⟩
  let q₀ : PrimeSpectrum (Polynomial K) :=
    ⟨RingHom.ker (Polynomial.evalRingHom (0 : K)),
      (RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom (0 : K))
        fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩).isPrime⟩
  have hq₀_not : (q₀ : Spec (.of (Polynomial K))) ∉ gRight.base '' Z := by
    rintro ⟨u, huZ, huq⟩
    have hz_mem : zElem ∈ (u : PrimeSpectrum _).asIdeal :=
      huZ (Set.mem_singleton zElem)
    have hX_mem : (1 : A) ⊗ₜ[K] (Polynomial.X : Polynomial K) ∈ (u : PrimeSpectrum _).asIdeal := by
      have hm : (Polynomial.X : Polynomial K) ∈ q₀.asIdeal := Polynomial.eval_X
      rw [← huq] at hm
      exact hm
    have hone : (1 : TensorProduct K A (Polynomial K)) =
        (yA ⊗ₜ[K] (1 : Polynomial K)) * ((1 : A) ⊗ₜ[K] Polynomial.X) - zElem := by
      simp [zElem, Algebra.TensorProduct.tmul_mul_tmul]
    exact (u : PrimeSpectrum _).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _
        (hone ▸ (u : PrimeSpectrum _).asIdeal.sub_mem
          ((u : PrimeSpectrum _).asIdeal.mul_mem_left _ hX_mem) hz_mem)
        isUnit_one)
  have hcl_img : IsClosed (gRight.base '' Z) := himg ▸ hcl_map Z' hZ'cl
  let q₀S : Spec (.of (Polynomial K)) := q₀
  have hq₀_cl : q₀S ∈ closure (gRight.base '' Z) :=
    mem_closure_iff.mpr fun O hO hqO ↦
      ⟨(⊥ : PrimeSpectrum (Polynomial K)),
        ((PrimeSpectrum.le_iff_specializes ⊥ q₀).mp bot_le).mem_open hO hqO, hbot_in⟩
  exact hq₀_not (hcl_img.closure_subset hq₀_cl)

private lemma normCurve_analytification_homeomorph (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K]
    (P : Polynomial K) :
    Nonempty (FieldAnalytification K
        (Spec.map (CommRingCat.ofHom
          (algebraMap K (MvPolynomial (Fin 2) K ⧸ Ideal.span {normCurvePoly P})))) ≃ₜ
      {v : Fin 2 → K // MvPolynomial.eval v (normCurvePoly P) = 0}) := by
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {normCurvePoly P}
  have hcl := affinePresentation_isClosedEmbedding K
    (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  let f : FieldAnalytification K
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K ⧸ I)))) →
      (Fin 2 → K) := fun x i ↦
    affineAnalytificationEquiv K (MvPolynomial (Fin 2) K ⧸ I) x
      (Ideal.Quotient.mk I (MvPolynomial.X i))
  have hrange : Set.range f = {v : Fin 2 → K | MvPolynomial.eval v (normCurvePoly P) = 0} := by
    have hcl2 : Set.range f =
        {v : Fin 2 → K | ∀ q ∈ RingHom.ker (Ideal.Quotient.mkₐ K I).toRingHom,
          MvPolynomial.eval v q = 0} := hcl.2
    rw [hcl2]
    have hker : RingHom.ker (Ideal.Quotient.mkₐ K I).toRingHom = I := Ideal.mk_ker
    ext v
    constructor
    · intro h
      exact h (normCurvePoly P) (hker.symm ▸ Ideal.subset_span (Set.mem_singleton _))
    · intro hv q hq
      rw [hker, Ideal.mem_span_singleton] at hq
      rcases hq with ⟨r, rfl⟩
      rw [map_mul, hv, zero_mul]
  exact ⟨hcl.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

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
      ¬ IsProper pC := by
  intro A pC
  have _ : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ K (Ideal.span {normCurvePoly P})) Ideal.Quotient.mk_surjective
  have hlft : LocallyOfFiniteType pC :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hqc : QuasiCompact pC := inferInstance
  have hsep : IsSeparated pC := inferInstance
  have hgeom : ∀ (L : Type) [Field L] [Algebra K L],
      IsDomain (MvPolynomial (Fin 2) L ⧸
        Ideal.span {MvPolynomial.map (algebraMap K L) (normCurvePoly P)}) :=
    fun L _ _ ↦ (normCurvePoly_geometricallyIrreducible hPmon hPirr hd L).2
  have hdom : IsDomain A := by
    have hK := hgeom K
    have hid : algebraMap K K = RingHom.id K := RingHom.ext fun _ ↦ rfl
    rwa [hid, MvPolynomial.map_id] at hK
  rcases normCurve_analytification_homeomorph K P with ⟨e⟩
  have hZcomp : CompactSpace {v : Fin 2 → K // MvPolynomial.eval v (normCurvePoly P) = 0} :=
    isCompact_iff_compactSpace.mp (normCurve_zeroSet_isCompact K hPmon hPirr hd)
  have hcomp : CompactSpace (FieldAnalytification K pC) := e.symm.compactSpace
  have ht2 : T2Space (FieldAnalytification K pC) := e.symm.t2Space
  have _ : Infinite {v : Fin 2 → K // MvPolynomial.eval v (normCurvePoly P) = 0} :=
    normCurve_zeroSet_infinite K hPmon hPirr hd
  have hinf : Infinite (FieldAnalytification K pC) := Infinite.of_injective e.symm e.symm.injective
  have _ : Subsingleton (FieldAnalytification K (𝟙 (Spec (.of K)))) :=
    baseAnalytification_subsingleton K
  have hne : Nonempty (FieldAnalytification K pC) := hinf.nonempty
  have hsurj : Function.Surjective (fieldAnalytificationMap K pC (Category.comp_id pC)) :=
    fun b ↦ ⟨Classical.choice hne, Subsingleton.elim _ b⟩
  have hprop : IsProperMap (fieldAnalytificationMap K pC (Category.comp_id pC)) := by
    rw [isProperMap_iff_ultrafilter]
    refine ⟨fieldAnalytificationMap_continuous K pC (Category.comp_id pC), fun ℱ _ _ ↦ ?_⟩
    rcases isCompact_univ.ultrafilter_le_nhds ℱ (le_principal_iff.mpr Filter.univ_mem) with
      ⟨x, _, hx⟩
    exact ⟨x, Subsingleton.elim _ _, hx⟩
  have huc_an : IsTopUniversallyClosed (fieldAnalytificationMap K pC (Category.comp_id pC)) :=
    (isTopUniversallyClosed_iff_isProperMap _).mpr hprop
  have hsep_an : IsTopSeparated (fieldAnalytificationMap K pC (Category.comp_id pC)) :=
    isSeparated_preserved K pC (𝟙 (Spec (.of K))) pC (Category.comp_id pC)
  have hnot_pb : ¬ IsClosedMap
      (pullback.snd pC (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))).base :=
    normCurve_pullback_not_closed hPmon hd
  have hnot_uc : ¬ UniversallyClosed pC := fun huc ↦ by
    have _ := huc
    let pT : Spec (.of (Polynomial K)) ⟶ Spec (.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))
    have _ : UniversallyClosed (pullback.snd pC pT) := inferInstance
    exact hnot_pb (pullback.snd pC pT).isClosedMap
  have hnot_proper : ¬ IsProper pC := fun hp ↦ hnot_uc (by have _ := hp; exact inferInstance)
  exact ⟨hlft, hqc, hsep, hdom, hgeom, hcomp, ht2, hinf, hsurj, huc_an, hsep_an,
    hnot_pb, hnot_uc, hnot_proper⟩

/-- Exact field dichotomy for reflection of universal closedness across all locally compact
nontrivially normed fields `K`: whereas preservation holds unconditionally for every such `K`,
reflection for finite-type morphisms holds if and only if `K` is algebraically closed. -/
theorem universalClosedness_reflection_iff_isAlgClosed (K : Type)
    [NontriviallyNormedField K] [ProperSpace K] :
    ReflectsFiniteTypeUniversalClosedness K ↔ IsAlgClosed K := by
  refine ⟨fun hrefl ↦ ?_, fun _ ↦ fun pX pY _ _ f hf _ _ huc ↦
    (universallyClosed_iff_fieldAnalytification_of_isAlgClosed K pX pY f hf).mpr huc⟩
  refine @IsAlgClosed.of_exists_root K _ fun P hPmon hPirr ↦ ?_
  by_cases hd : 2 ≤ P.natDegree
  · exfalso
    rcases normCurve_counterexample K P hPmon hPirr hd with
      ⟨hlft, hqc, _, _, _, _, _, _, _, huc_an, _, _, hnot_uc, _⟩
    exact hnot_uc (@hrefl _ _ _ _ hlft inferInstance _ (Category.comp_id _) hlft hqc huc_an)
  · have hd1 : P.natDegree = 1 :=
      le_antisymm (by omega) hPirr.natDegree_pos
    let c₀ : K := P.coeff 0
    have hc1 : P.coeff 1 = 1 := hd1 ▸ hPmon.coeff_natDegree
    have hPeq : P = Polynomial.X + Polynomial.C c₀ := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (p := P) (le_of_eq hd1)
      change P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C c₀ at hlin
      rw [hlin, hc1, map_one, one_mul]
    exact ⟨-c₀, by
      rw [hPeq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel]⟩

private lemma real_X_sq_add_one_props :
    let P : Polynomial ℝ := Polynomial.X ^ 2 + 1
    P.Monic ∧ Irreducible P ∧ 2 ≤ P.natDegree ∧
      normCurvePoly P = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 := by
  intro P
  have hPdeg : P.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  have hPmon : P.Monic := Polynomial.monic_X_pow_add_C 1 two_ne_zero
  have hPno_root : ∀ r : ℝ, Polynomial.eval r P ≠ 0 := fun r hr ↦ by
    have hval : r ^ 2 + 1 = 0 := by
      simpa only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] using hr
    linarith [sq_nonneg r]
  have hPirr : Irreducible P := by
    refine ⟨fun hu ↦ by have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
      fun a b hPab ↦ ?_⟩
    have hane : a ≠ 0 := fun h0 ↦ by
      have hp0 : P = 0 := by rw [hPab, h0, zero_mul]
      exact two_ne_zero (hPdeg.symm.trans (by rw [hp0]; exact Polynomial.natDegree_zero))
    have hbne : b ≠ 0 := fun h0 ↦ by
      have hp0 : P = 0 := by rw [hPab, h0, mul_zero]
      exact two_ne_zero (hPdeg.symm.trans (by rw [hp0]; exact Polynomial.natDegree_zero))
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hane hbne, ← hPab, hPdeg]
    by_cases ha0 : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at hane ⊢
      exact (isUnit_iff_ne_zero.mpr fun h0 ↦ hane (by rw [h0, map_zero])).map Polynomial.C
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0] at hbne ⊢
        exact (isUnit_iff_ne_zero.mpr fun h0 ↦ hbne (by rw [h0, map_zero])).map Polynomial.C
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hc1 : a.coeff 1 ≠ 0 := ha1 ▸ Polynomial.leadingCoeff_ne_zero.mpr hane
        have haeq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
        let r₀ : ℝ := -a.coeff 0 / a.coeff 1
        have hroot : Polynomial.eval r₀ a = 0 := by
          rw [haeq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_C]
          change a.coeff 1 * (-a.coeff 0 / a.coeff 1) + a.coeff 0 = 0
          rw [mul_div_cancel₀ _ hc1, neg_add_cancel]
        exact hPno_root r₀ (by rw [hPab, Polynomial.eval_mul, hroot, zero_mul])
  have hGP : normCurvePoly P =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 := by
    unfold normCurvePoly normHomogPoly
    rw [hPdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : P.coeff 0 = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega),
        Polynomial.coeff_one_zero, zero_add]
    have hc1 : P.coeff 1 = 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega),
        ← Polynomial.C_1, Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero]
    have hc2 : P.coeff 2 = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl,
        ← Polynomial.C_1, Polynomial.coeff_C_of_ne_zero two_ne_zero, add_zero]
    rw [hc0, hc1, hc2]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul, pow_zero, pow_one, mul_one,
      show (2 - 0 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
      show (2 - 2 : ℕ) = 0 from rfl]
    rw [add_comm]
  exact ⟨hPmon, hPirr, le_of_eq hPdeg.symm, hGP⟩

private lemma realCircle_analytification_homeomorph (P : Polynomial ℝ)
    (hGP : normCurvePoly P =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0) :
    let G : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0
    Nonempty (FieldAnalytification ℝ
        (Spec.map (CommRingCat.ofHom
          (algebraMap ℝ (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {G})))) ≃ₜ
      {q : ℝ × ℝ // (q.1 - 1 / 2) ^ 2 + q.2 ^ 2 = 1 / 4}) := by
  intro G
  rcases normCurve_analytification_homeomorph ℝ P with ⟨e₀⟩
  have heq_eq : ∀ x y : ℝ, x ^ 2 + y ^ 2 - x = 0 ↔ (x - 1 / 2) ^ 2 + y ^ 2 = 1 / 4 :=
    fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hGv : ∀ w : Fin 2 → ℝ, MvPolynomial.eval w G = w 0 ^ 2 + w 1 ^ 2 - w 0 := fun w ↦ by
    simp only [G, map_sub, map_add, map_pow, MvPolynomial.eval_X]
  let mkV : ℝ × ℝ → Fin 2 → ℝ := fun q i ↦ Fin.cases q.1 (fun _ ↦ q.2) i
  have hto : ∀ v : {v : Fin 2 → ℝ // MvPolynomial.eval v G = 0},
      (v.1 0 - 1 / 2) ^ 2 + v.1 1 ^ 2 = 1 / 4 :=
    fun v ↦ (heq_eq (v.1 0) (v.1 1)).mp ((hGv v.1).symm.trans v.2)
  have hinv : ∀ q : {q : ℝ × ℝ // (q.1 - 1 / 2) ^ 2 + q.2 ^ 2 = 1 / 4},
      MvPolynomial.eval (mkV q.1) G = 0 := fun q ↦ by
    have h0 : mkV q.1 0 = q.1.1 := rfl
    have h1 : mkV q.1 1 = q.1.2 := rfl
    rw [hGv, h0, h1]
    exact (heq_eq q.1.1 q.1.2).mpr q.2
  let eCircle : {v : Fin 2 → ℝ // MvPolynomial.eval v G = 0} ≃ₜ
      {q : ℝ × ℝ // (q.1 - 1 / 2) ^ 2 + q.2 ^ 2 = 1 / 4} :=
    { toFun := fun v ↦ ⟨(v.1 0, v.1 1), hto v⟩
      invFun := fun q ↦ ⟨mkV q.1, hinv q⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ Fin.cases rfl (fun j ↦ by
        have hj : j = 0 := Subsingleton.elim _ _; subst hj; rfl) i)
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      continuous_toFun := Continuous.subtype_mk
        (((continuous_apply 0).comp continuous_subtype_val).prodMk
          ((continuous_apply 1).comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun i ↦ Fin.cases (continuous_fst.comp continuous_subtype_val)
          (fun _ ↦ continuous_snd.comp continuous_subtype_val) i) _ }
  revert e₀
  change normCurvePoly P = G at hGP
  rw [hGP]
  exact fun e₀ ↦ ⟨e₀.trans eCircle⟩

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
      ¬ IsProper pC := by
  intro G A pC
  let P : Polynomial ℝ := Polynomial.X ^ 2 + 1
  rcases real_X_sq_add_one_props with ⟨hPmon, hPirr, hd, hGP⟩
  have hmain := normCurve_counterexample ℝ P hPmon hPirr hd
  rw [hGP] at hmain
  rcases hmain with ⟨hlft, hqc, hsep, hdom, hgeom, hcomp, ht2, hinf, hsurj, huc_an, hsep_an,
    hnot_pb, hnot_uc, hnot_proper⟩
  have hhomeo : Nonempty (FieldAnalytification ℝ pC ≃ₜ
      {q : ℝ × ℝ // (q.1 - 1 / 2) ^ 2 + q.2 ^ 2 = 1 / 4}) :=
    realCircle_analytification_homeomorph P hGP
  exact ⟨hlft, hqc, hsep, hdom, hgeom, hhomeo, hcomp, ht2, hinf, hsurj, huc_an, hsep_an,
    hnot_pb, hnot_uc, hnot_proper⟩

end Mathoverflow503523

end
