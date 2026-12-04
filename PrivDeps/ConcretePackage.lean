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


variable {V} {W : N → Type}

/-- Read a dependency on `W`-versions as one on `V`-versions, along `f`. -/
def Dependency.comap (f : ∀ n, V n → W n) {n : N} (d : Dependency W n) : Dependency V n :=
  ⟨fun w => d.bound (f n w), fun w => d.decBound (f n w), d.vis⟩

/-- Read a concrete package over `W`-versions as one over `V`-versions, along
`f`. -/
def ConcretePackage.comap (f : ∀ n, V n → W n) (c : ConcretePackage W) : ConcretePackage V :=
  ⟨c.deps.map fun _ => Dependency.comap f⟩

/-! ### The order, by type structure

Throughout, `a ≤ b` means `b` is at least as permissive as `a`. -/

/-- Private is more permissive than public: `a ≤ b` unless `b` is public and `a`
is not. -/
instance : LE Vis := ⟨fun a b => b = .pub → a = .pub⟩

/-- Depth: a laxer bound, and a visibility at least as private. -/
structure Dependency.Le {n : N} (d d' : Dependency V n) : Prop where
  bound : ∀ w, d.bound w → d'.bound w
  vis   : d.vis ≤ d'.vis

instance {n : N} : LE (Dependency V n) := ⟨Dependency.Le⟩

/-- Width and depth: `c'` declares a subset of `c`'s dependencies, each at
least as permissive. -/
def ConcretePackage.Le (c c' : ConcretePackage V) : Prop :=
  FinMap.Le (fun _ d d' => d ≤ d') c.deps c'.deps

instance : LE (ConcretePackage V) := ⟨ConcretePackage.Le⟩

end PrivDeps
