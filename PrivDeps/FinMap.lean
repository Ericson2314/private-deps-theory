import Mathlib.Data.Fintype.Basic

/-!
# Finite maps as functions

Partial maps as plain functions to `Option`, with their finite domain carried
alongside as data. Unlike `Finmap`, which is built on a quotient, a `PMap` can
be the type of a field of an inductive that recurses through it.
-/

namespace PrivDeps

variable {K : Type}

/-- A dependent partial map: each key `k` maybe maps to a `β k`. -/
abbrev PMap (β : K → Type) := (k : K) → Option (β k)

/-- A dependent finite map: a partial map together with its domain, exactly the
keys it maps. -/
structure FinMap (β : K → Type) where
  get     : PMap β
  dom     : Finset K
  mem_dom : ∀ k, (get k).isSome ↔ k ∈ dom

namespace FinMap

variable {β : K → Type}

/-- What `m` maps `k` to, if anything. -/
def lookup (m : FinMap β) (k : K) : Option (β k) := m.get k

instance : Membership K (FinMap β) := ⟨fun m k => (m.lookup k).isSome⟩

@[simp] theorem mem_iff (m : FinMap β) (k : K) : k ∈ m ↔ (m.lookup k).isSome := Iff.rfl

/-- Over a finite key type every partial map has finite support: its domain is
the keys it maps. -/
def ofFintype [Fintype K] (m : PMap β) : FinMap β :=
  ⟨m, Finset.univ.filter (fun k => (m k).isSome), by simp⟩

@[simp] theorem lookup_ofFintype [Fintype K] (m : PMap β) (k : K) :
    (ofFintype m).lookup k = m k := rfl

/-- Apply `g` to every value, keeping the domain. -/
def map {γ : K → Type} (g : ∀ k, β k → γ k) (m : FinMap β) : FinMap γ :=
  ⟨fun k => (m.lookup k).map (g k), m.dom, fun k => by simpa [lookup] using m.mem_dom k⟩

@[simp] theorem lookup_map {γ : K → Type} (g : ∀ k, β k → γ k) (m : FinMap β) (k : K) :
    (m.map g).lookup k = (m.lookup k).map (g k) := rfl


/-- Record-style subtyping on finite maps, for an order `R` on values: `m ≤ m'`
when `m'` has a subset of `m`'s keys (width) and on the keys they share the
values are related by `R` (depth). -/
structure Le (R : ∀ k, β k → β k → Prop) (m m' : FinMap β) : Prop where
  width : ∀ k, k ∈ m' → k ∈ m
  depth : ∀ k a a', m.lookup k = some a → m'.lookup k = some a' → R k a a'

theorem Le.refl {R : ∀ k, β k → β k → Prop} (hR : ∀ k a, R k a a) (m : FinMap β) :
    m.Le R m :=
  ⟨fun _ h => h, fun k a a' h h' => by cases h.symm.trans h'; exact hR k a⟩

theorem Le.trans {R : ∀ k, β k → β k → Prop}
    (hR : ∀ k a b c, R k a b → R k b c → R k a c) {m₁ m₂ m₃ : FinMap β}
    (h₁ : m₁.Le R m₂) (h₂ : m₂.Le R m₃) : m₁.Le R m₃ := by
  refine ⟨fun k h => h₁.width k (h₂.width k h), fun k a c ha hc => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    ((mem_iff _ _).1 (h₂.width k ((mem_iff _ _).2 (by simp [hc]))))
  exact hR k a b c (h₁.depth k a b ha hb) (h₂.depth k b c hb hc)

theorem Le.lookup_eq {R : ∀ k, β k → β k → Prop} (hR : ∀ k a b, R k a b → R k b a → a = b)
    {m m' : FinMap β} (h₁ : m.Le R m') (h₂ : m'.Le R m) (k : K) :
    m.lookup k = m'.lookup k := by
  cases ha : m.lookup k with
  | none =>
    cases hb : m'.lookup k with
    | none => rfl
    | some b => simpa [ha] using h₁.width k (by simp [hb])
  | some a =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((mem_iff _ _).1 (h₂.width k (by simp [ha])))
    rw [hb, hR k a b (h₁.depth k a b ha hb) (h₂.depth k b a hb ha)]

theorem Le.antisymm {R : ∀ k, β k → β k → Prop} (hR : ∀ k a b, R k a b → R k b a → a = b)
    {m m' : FinMap β} (h₁ : m.Le R m') (h₂ : m'.Le R m) : m = m' := by
  obtain ⟨g, d, hd⟩ := m
  obtain ⟨g', d', hd'⟩ := m'
  obtain rfl : g = g' := funext (Le.lookup_eq hR h₁ h₂)
  obtain rfl : d = d' := Finset.ext fun k => (hd k).symm.trans (hd' k)
  rfl

end FinMap

end PrivDeps
