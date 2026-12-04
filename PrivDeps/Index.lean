import PrivDeps.ConcretePackage
import PrivDeps.Agree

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

/-- The index: package `p` has exactly `count p` versions, `Fin (count p)`,
each with its declared deps (dep name `n` ↦ dep on `n`). Every version exists,
so none is absent from the index; a package with no releases has
`count p = 0`.

The index is surjective onto version symbols by construction: `deps p` is
total on `Fin (count p)`, so there is no version symbol without a release, and
nothing to state. -/
structure Index (N : Type) where
  count : N → ℕ
  deps  : (p : N) → Fin (count p) → ConcretePackage (fun n => Fin (count n))

variable {N : Type} (idx : Index N)

/-- The versions of package `p` in the index. -/
abbrev Index.Ver (p : N) := Fin (idx.count p)

/-- The syntactic order: `idx ≤ idx'` when `idx'` is at least as permissive as `idx`.

* Length: every package has at least as many releases; old versions keep their
  numbers.
* Width and depth: each old release's concrete package is at least as permissive
  (`ConcretePackage.Le`), read back along the version embedding.
-/
structure Index.Le (idx' : Index N) : Prop where
  length : ∀ p, idx.count p ≤ idx'.count p
  deps   : ∀ p v, idx.deps p v ≤
    (idx'.deps p (Fin.castLE (length p) v)).comap fun n => Fin.castLE (length n)

instance : PartialOrder (Index N) where
  le := Index.Le
  le_refl idx := ⟨fun _ => le_refl _, fun p v =>
    ConcretePackage.le_comap_of_eq _ (fun _ _ => rfl) (idx.deps p v)⟩
  le_trans idx idx' idx'' h₁ h₂ := ⟨fun p => (h₁.length p).trans (h₂.length p), fun p v =>
    le_trans (h₁.deps p v) (le_trans
      (ConcretePackage.comap_mono _ (h₂.deps p (Fin.castLE (h₁.length p) v)))
      (ConcretePackage.comap_comap_le _ _ _))⟩
  le_antisymm := by
    rintro ⟨c, d⟩ ⟨c', d'⟩ h₁ h₂
    obtain rfl : c = c' := funext fun p => le_antisymm (h₁.length p) (h₂.length p)
    obtain rfl : d = d' := funext fun p => funext fun v => le_antisymm
      (le_trans (h₁.deps p v) (ConcretePackage.comap_le_of_eq _ (fun _ _ => rfl) _))
      (le_trans (h₂.deps p v) (ConcretePackage.comap_le_of_eq _ (fun _ _ => rfl) _))
    rfl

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
