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

/-- Apply `g` to every value, keeping the domain. -/
def map {γ : K → Type} (g : ∀ k, β k → γ k) (m : FinMap β) : FinMap γ :=
  ⟨fun k => (m.lookup k).map (g k), by
    obtain ⟨s, hs⟩ := m.2
    exact ⟨s, fun k => by simpa [lookup] using hs k⟩⟩

@[simp] theorem lookup_map {γ : K → Type} (g : ∀ k, β k → γ k) (m : FinMap β) (k : K) :
    (m.map g).lookup k = (m.lookup k).map (g k) := rfl


/-- Record-style subtyping on finite maps, for an order `R` on values: `m ≤ m'`
when `m'` has a subset of `m`'s keys (width) and on the keys they share the
values are related by `R` (depth). -/
structure Le (R : ∀ k, β k → β k → Prop) (m m' : FinMap β) : Prop where
  width : ∀ k, k ∈ m' → k ∈ m
  depth : ∀ k a a', m.lookup k = some a → m'.lookup k = some a' → R k a a'

end FinMap

end PrivDeps
