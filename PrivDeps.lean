import Mathlib.Data.Finmap

/-!
# Valid solutions with public and private dependencies

The proposition only: no proofs, no algorithms.

* Versions are arbitrary atoms, and the version type depends on the package.
* A version bound is a decidable predicate on that package's versions.
* All maps are finite maps (`Finmap`).
* Interfaces are flattened: under local coherence, the nested `{ n <- v { … } }`
  tree is determined by the map "visible package ↦ its version" together with
  the index.
* Every declared dependency appears in the premises; only public ones are
  internalized in the conclusion.
-/

namespace PrivDeps

inductive Vis where
  | pub
  | priv
  deriving DecidableEq

/-- Non-dependent finite map. -/
abbrev Map (K α : Type) := Finmap (fun _ : K => α)

/-!
The rest of this namespace assumes a per-package notion of versions (the
black-box identifiers).

There is no need for versions to be per-package (e.g. they could just be
`List Nat` for `a.b.c.d…`), but dependent types make sure we never mix up
which version goes with which package.
-/
variable {N : Type} (V : N → Type)

/-! A declared dependency on package `n`: a bound on `n`'s versions. 

We don't care about a concrete syntactic structure, such as boolean formulae of
inequalities like ">5 && <6". decidable propositions on an abstract type is
good enough.
-/
structure Dep (n : N) where
  bound    : V n → Prop
  decBound : DecidablePred bound
  vis      : Vis

/-- One version's declared deps: dep name `n` ↦ dep on `n`. -/
abbrev Deps := Finmap (Dep V)

/-- One package's releases: version of `p` ↦ its declared deps. -/
abbrev Releases (p : N) := Map (V p) (Deps V)

/-- package `p` ↦ version of `p` ↦ (dep name `n` ↦ dep on `n`) -/
abbrev Index := Finmap (Releases V)

/-- Flattened interface: visible package `n` ↦ its version in `V n`. -/
abbrev Iface := Finmap V

variable {V} [DecidableEq N] [∀ p, DecidableEq (V p)]

/-- The local-coherence primitive: two maps agree on the intersection of
their keys. -/
def Agree (M M' : Iface V) : Prop :=
  ∀ n v v', M.lookup n = some v → M'.lookup n = some v' → v = v'

/-- `Derives idx p v I` is the judgment `⊢ p <- v I`. -/
inductive Derives (idx : Index V) : (p : N) → V p → Iface V → Prop
  | mk {p : N} {v : V p} {ds : Deps V}
      (prems : Finmap (fun n : N => V n × Iface V)) (I : Iface V)
      -- `p <- v` is in the index, with declared deps `ds`
      (known : (idx.lookup p).bind (·.lookup v) = some ds)
      -- one premise per declared dep, public and private alike
      (keys  : prems.keys = ds.keys)
      -- each premise is within its bound
      (sat   : ∀ n d w J, ds.lookup n = some d →
                 prems.lookup n = some (w, J) → d.bound w)
      -- each premise is itself derivable
      (sub   : ∀ n w J, prems.lookup n = some (w, J) → Derives idx n w J)
      -- local coherence: all premises' interfaces agree, private included
      (coh   : ∀ n w J n' w' J', prems.lookup n = some (w, J) →
                 prems.lookup n' = some (w', J') → Agree J J')
      -- conclusion: self, plus the interfaces of public premises only
      (out   : ∀ n w, I.lookup n = some w ↔
                 (⟨n, w⟩ : Σ n, V n) = ⟨p, v⟩ ∨
                 ∃ m d w' J, ds.lookup m = some d ∧ d.vis = .pub ∧
                   prems.lookup m = some (w', J) ∧ J.lookup n = some w) :
      Derives idx p v I

/-- A valid solution for `root`: some version of it is derivable. -/
def Valid (idx : Index V) (root : N) : Prop :=
  ∃ v I, Derives idx root v I

end PrivDeps
