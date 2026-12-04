import PrivDeps.Model
import PrivDeps.LocalCoherence

/-!
# Valid solutions with public and private dependencies

The proposition only: no proofs, no algorithms.

* Versions are `Fin (count p)`: exactly the versions in the index.
* Finite maps are our own `FinMap`s (partial functions with finite support),
  not Mathlib's quotient-based `Finmap`; the index itself is total.
* Interfaces are not flattened: an instantiation is the nested
  `{ n <- v { … } }` tree itself, built without reference to the model.
* Every declared dependency is instantiated; when two instantiations are
  compared, only their public fragments must agree.
-/

namespace PrivDeps

variable {N : Type} (idx : Index N)

/-- `Matches idx i`: the instantiation `i` follows the model all the way down:
each chosen version's concrete package is the one the model gives for it. -/
inductive Matches : {c : ConcretePackage idx.Ver} → {p : CoherentSubstitution idx.Ver} →
    Instantiation c p → Prop
  | mk {c : ConcretePackage idx.Ver} {p : CoherentSubstitution idx.Ver} {i : Instantiation c p}
      (pkg   : ∀ n w h, i.pkg n w h = idx.deps n w)
      (child : ∀ n w h, Matches (i.inst n w h)) :
      Matches i

/-- `Derives idx p v` is the judgment `⊢ p <- v`: some instantiation of
`p <- v`'s concrete package follows the model. -/
def Derives (p : N) (v : idx.Ver p) : Prop :=
  ∃ (q : CoherentSubstitution idx.Ver) (i : Instantiation (idx.deps p v) q), Matches idx i

/-- A valid solution for `root`: some version of it is derivable. -/
def Valid (root : N) : Prop :=
  ∃ v, Derives idx root v

end PrivDeps
