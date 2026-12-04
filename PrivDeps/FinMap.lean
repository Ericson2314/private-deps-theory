import Mathlib.Data.Fintype.Basic

/-!
# Finite maps as functions

Partial maps as plain functions to `Option`, with finite support declared
separately. Unlike `Finmap`, which is built on a quotient, a `PMap` can be the
type of a field of an inductive that recurses through it.
-/

namespace PrivDeps

variable {K : Type}

/-- A dependent partial map: each key `k` maybe maps to a `β k`. -/
abbrev PMap (β : K → Type) := (k : K) → Option (β k)

namespace PMap

variable {β : K → Type}

/-- `m` has finite support: only finitely many keys are mapped. -/
def FiniteSupport (m : PMap β) : Prop :=
  ∃ s : Finset K, ∀ k, (m k).isSome ↔ k ∈ s

end PMap

/-- A dependent finite map: a partial map with finite support. -/
def FinMap (β : K → Type) := { m : PMap β // m.FiniteSupport }

namespace FinMap

variable {β : K → Type}

/-- What `m` maps `k` to, if anything. -/
def lookup (m : FinMap β) (k : K) : Option (β k) := m.val k

instance : Membership K (FinMap β) := ⟨fun m k => (m.lookup k).isSome⟩

@[simp] theorem mem_iff (m : FinMap β) (k : K) : k ∈ m ↔ (m.lookup k).isSome := Iff.rfl

/-- Over a finite key type every partial map has finite support: its domain is
the keys it maps. -/
def ofFintype [Fintype K] (m : PMap β) : FinMap β :=
  ⟨m, ⟨Finset.univ.filter (fun k => (m k).isSome), by simp⟩⟩

@[simp] theorem lookup_ofFintype [Fintype K] (m : PMap β) (k : K) :
    (ofFintype m).lookup k = m k := rfl

end FinMap

end PrivDeps
