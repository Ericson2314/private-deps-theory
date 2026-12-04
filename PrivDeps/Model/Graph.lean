import PrivDeps.Model

/-!
# Plans as graphs

The scopes perspective, for whole plans. A plan is a graph of package instances
rather than a tree of instantiations: nodes may be shared, and nothing is
nested. Each node's scope is what its dependencies make visible, a public edge
casting a shadow and a private edge cutting it off. Validity is entirely local:
every node's dependencies are within their bounds, and every node's scope has
one version per name.

`PrivDeps.Model.GraphEquiv` proves this is the same notion of derivability as
`Derives`.
-/

namespace PrivDeps

variable {N : Type} (idx : Index N)

/-- A plan: package instances (`Node`), each labelled with a package and
version, and each with an edge to an instance of every dependency its release
declares. Finite derivations, so the edges are well-founded. -/
structure Plan where
  Node     : Type
  lab      : Node → Σ n, idx.Ver n
  edge     : (i : Node) → (n : N) → n ∈ (idx.deps (lab i).1 (lab i).2).deps → Node
  ver      : (i : Node) → (n : N) → n ∈ (idx.deps (lab i).1 (lab i).2).deps → idx.Ver n
  edge_lab : ∀ i n h, lab (edge i n h) = ⟨n, ver i n h⟩
  wf       : WellFounded fun j i => ∃ n h, edge i n h = j

namespace Plan

variable {idx} (P : Plan idx)

/-- The concrete package of a node's release. -/
abbrev pkg (i : P.Node) : ConcretePackage idx.Ver := idx.deps (P.lab i).1 (P.lab i).2

/-- `P.Shadow d j`: `j` is in the shadow of `d`, reachable from it along public
edges. -/
inductive Shadow : P.Node → P.Node → Prop
  | refl (d : P.Node) : Shadow d d
  | step {d j : P.Node} {n : N} {h} {dep} :
      Shadow d j → (P.pkg j).deps.lookup n = some dep → dep.vis = .pub →
      Shadow d (P.edge j n h)

/-- `P.Scope i j`: `j` is visible to `i`, in the shadow of one of its
dependencies, public or private. -/
def Scope (i j : P.Node) : Prop :=
  ∃ n h, P.Shadow (P.edge i n h) j

/-- A node is OK when its dependencies are within their bounds and its scope has
one version per name. -/
structure NodeOk (i : P.Node) : Prop where
  sat : ∀ n h d, (P.pkg i).deps.lookup n = some d → d.bound (P.ver i n h)
  coh : ∀ j k, P.Scope i j → P.Scope i k → (P.lab j).1 = (P.lab k).1 → P.lab j = P.lab k

end Plan

/-- `⊢ p <- v`, the scopes way: some plan whose nodes are all OK has a node for
`p <- v`. -/
def GraphDerives (p : N) (v : idx.Ver p) : Prop :=
  ∃ (P : Plan idx) (r : P.Node), (∀ i, P.NodeOk i) ∧ P.lab r = ⟨p, v⟩

end PrivDeps
