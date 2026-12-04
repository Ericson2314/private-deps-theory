Rough theory of private dependencies
====================================

I want a "monotonic" theory --- only equality constraints and version satisfaction.
Releasing new packages does not invalidate existing solutions.
Relaxing version bounds does not invalidate solutions.
All coherence conditions should be local, with global coherence in the all-public case a lemma, not a definition.

It turns out that deriving this over arbitrary packages made me want to write some gnarly [inductive-inductive types](https://ncatlab.org/nlab/show/inductive-inductive+type), which Lean does not allow.
So I let the LLM do an ugly workaround; that's a bummer.
I was hoping for all the propositions to be human-readable.

The idea
--------

A dependency is *public* if it may appear in the depending package's interface, and *private* if it may not.
With only public dependencies a plan needs one version of each package overall: global coherence.
Private dependencies scope that condition: a package's dependencies must agree with each other, private ones included, but only public ones are visible to whoever depends on the package.

In the `{ <- }` notation, `p <- v { public deps }` is a package with its interface; private dependencies do not appear.
For example, with:

- `foo` depending on `base` publicly
- `bar` on `foo` and `base` privately
- `baz` on all three publicly:

A solution like this is allowed:

```
bar <- 0 {}
  -- privately: {
  --   base <- 1 {},
  --   foo <- 0 { base <- 1 {} },
  -- }
baz <- 0 {
  base <- 0 {},
  foo <- 0 { base <- 0 {} },
  bar <- 0 {},
}
```

Note that `foo` is used at two different `base`s, which global coherence would forbid.

Layout
------

Core data types for all formalizations:

| Module                     | Contents |
|----------------------------|----------|
| `PrivDeps/FinMap.lean`     | Finite maps as partial functions with an exact finite domain (Mathlib's `Finmap` is a quotient, which an inductive cannot recurse through); record-style width/depth order on them. |
| `PrivDeps/ConcretePackage.lean` | The syntax: a `Dependency` is a decidable bound on version symbols plus public/private; a `ConcretePackage` is a finite map of them, anonymous (no name or version). The syntactic order (permissiveness), built by type structure. |
| `PrivDeps/Flat.lean`       | The flat lattice: nothing, one value, or a conflict; a join that ignores any order on values, folded over multisets in any order. |
| `PrivDeps/Model.lean`      | The model: `Index` gives each package `count p` versions, `Fin (count p)`, each with its concrete package, so every version symbol is a release by construction. The syntactic order on indices. |

My purely local theory, as described above:

| Module                     | Contents |
|----------------------------|----------|
| `PrivDeps/LocalCoherence.lean` | Local coherence, independent of any model: instantiations and coherent substitutions. The intended inductive-inductive definition is kept as pseudo-code in the module docs; the real encoding follows. |
| `PrivDeps/Model/LocalCoherence.lean` | Derivability with instantiation trees: `Matches`, `Derives` and `Valid` judge instantiations against the model. |
| `PrivDeps/Mono.lean`       | Monotonicity: derivability respects the syntactic order. The semantic order (entailment) and its equivalence. |
| `PrivDeps/Example.lean`    | The example above, with its instantiation and validity proof, and two incoherent views proven impossible. |

Alternative perspectives:

| Module                     | Contents |
|----------------------------|----------|
| `PrivDeps/ScopeEquiv.lean` | Scopes as charts: a view's scope as a multiset, its chart as a fold into the flat lattice; coherence is a conflict-free chart (`coherent_iff_chart`). |
| `PrivDeps/Model/Graph.lean`      | Derivability with graph plans, the scopes perspective: shared nodes, scopes as public shadows, validity checked node by node. Depends only on the model. |
| `PrivDeps/Model/GraphEquiv.lean` | The tree and graph readings agree (`derives_iff_graph`). |
| `PrivDeps/Model/Equivariance.lean` | Renaming packages and permuting versions changes nothing (`derives_iso`). |

Definitions
-----------

* **`CoherentSubstitution`**: the public view of a set of choices, the `{ n <- w { … } }` tree itself: a finite map from names to versions, each with its own public view, all agreeing with each other.
  Morally inductive-inductive with `Agree`; encoded as a raw `PubView` plus a `Coherent` predicate.
* **`Agree e e'`**: a binary relation on entries `n <- w σ`.
  Same name means same version, and recursively each public entry of either side agrees with the other (`left` steps into `e`, `right` into `e'`).
  Its only content is equalities between versions; names are known in advance.
* **`Instantiation c p`**: an instantiation of the concrete package `c` whose public view is `p`.
  It holds a coherent substitution for exactly `c`'s dependencies, each within its bound, with `p` its public restriction, and a full instantiation of each dependency indexed by the public view recorded for it.
  Private dependencies appear in the premises but not in the index: they are above the line, not below.
* **`Matches idx i`**: every concrete package in `i` is the one the model gives for its version.
* **`Derives idx p v`**, **`Valid idx root`**: some instantiation of `p <- v` (of some version of `root`) matches the model.

Proofs
------

* **Coherence from a global assignment** (`coherent_of_below`): views whose versions all follow one assignment of a version to each name are coherent.
* **Coherence survives shrinking** (`coherent_mono`): renaming versions and dropping entries keeps coherence.
* **Monotonicity** (`Derives.mono`, `Valid.mono`): if `idx ≤ idx'` then every solution in `idx` is one in `idx'`.
  The order covers more packages and more releases (length), fewer dependencies (width), and laxer bounds and private instead of public (depth).
  `Index.Le.entails`: the syntactic order is sound for the semantic order, `Index.Entails`.
* **The syntactic order** is a partial order at every level: visibility, dependencies, concrete packages, and indices. The semantic order is a mere preorder: distinct indices can derive the same judgements.
* **Scopes**: coherence is a conflict-free chart (`coherent_iff_chart`), and validity with trees of instantiations is validity with graph plans of shared nodes (`derives_iff_graph`).
* **Equivariance** (`derives_iso`): derivability is invariant under isomorphisms of indices, renaming packages and permuting each package's versions. A sanity check.
* **The example** (`baz_valid`), and that leaking `bar`'s dependencies, or `bar` disagreeing with its own `foo`, is incoherent (`leakyBazV_incoherent`, `confusedBarV_incoherent`).

Not yet:

* global coherence in the all-public case, as a lemma;
* a human-readable API over the encoding, so statements mention only `CoherentSubstitution`, `Agree` and `Instantiation`.

Building
--------

The toolchain is pinned to Lean 4.29.1 with the matching Mathlib release.

```
nix-shell -p lean4     # or elan
lake exe cache get     # prebuilt Mathlib
lake build
```
