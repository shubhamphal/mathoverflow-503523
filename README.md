# mathoverflow-503523

Lean 4 formalization answering [MathOverflow question 503523](https://mathoverflow.net/questions/503523) (posed by Elias Guisado Villalgordo) in the affirmative: a finite-type morphism `f : X --> Y` between complex schemes locally of finite type is universally closed if and only if its complex analytification `f^an : X^an -> Y^an` is topologically universally closed, without any separatedness, quasi-separatedness, or projectivity hypothesis.

## Main results

- **Unconditional Chow-free preservation over locally compact normed fields** (`universallyClosed_preserved_of_properSpace`, `universallyClosed_implies_analytification_universallyClosed`): for every `[NormedField K] [ProperSpace K]` (Archimedean or non-Archimedean, algebraically closed or not) and every universally closed `K`-morphism `f : X --> Y` of arbitrary `K`-schemes, the continuous map `f(K) : X(K) -> Y(K)` on presentation-free `K`-analytifications (`FieldAnalytification`) is topologically universally closed and Bourbaki proper, proved via bounded ultrapower valuation rings (`BoundedUltraRing`, `UltraField`) and standard-part specializations.
- **Affirmative solution over `C`, seven-way equivalence, and quasi-compactness boundary** (`mo_503523`, `universallyClosed_analytification_tfae`, `universallyClosed_iff_fieldAnalytification_of_isAlgClosed`, `universallyClosed_iff_quasiCompact_and_analytification`, `nonQuasiCompact_counterexample`): proves the seven-way equivalence for finite-type `C`-morphisms between locally-of-finite-type `C`-schemes (including single-factor base change along `C`, Hausdorff-free compact preimages, and valuative lifting for one fixed countable bounded ultrapower valuation ring `CountableUltraRing C`), together with the characterization `UniversallyClosed f <-> QuasiCompact f /\ IsTopUniversallyClosed f^an` for arbitrary morphisms and its sharpness via `coprod_{n : Nat} Spec C --> A^1_C`.
- **Chow-free SGA 1 Expose XII comparison trinity and non-separated witnesses** (`isSeparated_analytification_tfae`, `isProper_analytification_tfae`, `projectiveSpace_analytification_compact_t2`, `surjective_iff_analytification_surjective`, `closure_analytification_eq_preimage_closure`, `denseRange_iff_analytification_denseRange`, `doubleFold_universallyClosed`, `doubledAffineLine_fold_witness`, `doubledProjectiveLine_witness`): recovers separatedness and properness comparisons without Chow's lemma and constructs finite-type universally closed non-separated witnesses by scheme pushout doubling in both the relative (`A^1_dbl --> A^1_C`) and absolute (`P^1_dbl --> Spec C`, including a compact non-closed subset) settings.
- **Exact field dichotomy across locally compact nontrivially normed fields** (`universalClosedness_reflection_iff_isAlgClosed`, `normCurvePoly_geometricallyIrreducible`, `normCurve_counterexample`, `realCircle_counterexample`): proves that reflection of universal closedness for finite-type morphisms holds if and only if `IsAlgClosed K`, constructing for every monic irreducible `P` of degree `d >= 2` in arbitrary characteristic the geometrically integral affine plane curve `F_P(x, y) - x^(d - 1) = 0` with compact, Hausdorff, infinite `K`-point locus and non-universally-closed structure map (specialized over `R` at `P = T^2 + 1` to the affine real circle `(x - 1/2)^2 + y^2 = 1/4`).

## Repository layout

- `Mathoverflow503523.lean` -- self-contained definitions and complete proofs of all 45 exported theorems (34 public definitions/instances and 45 public theorems).
- `Challenge.lean` and `Solution.lean` -- statement and solution entrypoints checked by `comparator.json`.
- `paper/mathoverflow_503523.tex` and `paper/mathoverflow_503523.pdf` -- companion exposition with benchmark tables and line-anchored declaration summary.
- `formalization.yaml` -- [Palomar](https://submit.palomar-registry.org/) `v0.4` metadata record.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see `lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see `LICENSE`).
