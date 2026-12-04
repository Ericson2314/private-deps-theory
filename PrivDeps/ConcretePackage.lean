import PrivDeps.FinMap

/-!
# Dependencies on a package

A version bound is a decidable predicate on that package's version symbols.
-/

namespace PrivDeps

inductive Vis where
  | pub
  | priv
  deriving DecidableEq

/-!
This assumes a per-package notion of version symbols (black-box identifiers).
There is no need for versions to be per-package (e.g. they could just be
`List Nat` for `a.b.c.d…`), but dependent types make sure we never mix up
which version goes with which package.
-/
variable {N : Type} (V : N → Type)

/-- A declared dependency on package `n`: a bound on `n`'s version symbols.

We don't care about a concrete syntactic structure, such as boolean formulae of
inequalities like ">5 && <6". Decidable propositions on an abstract type are
good enough.
-/
structure Dependency (n : N) where
  bound    : V n → Prop
  decBound : DecidablePred bound
  vis      : Vis

/-- A concrete package: its dependencies, dep name `n` ↦ dependency on `n`.
It is anonymous, with no name and version. However, the possible dependencies
themselves are the opposite of anonymous: names, and predicates on version
symbols, with no interpretation.
-/
structure ConcretePackage where
  deps : FinMap (Dependency V)

end PrivDeps
