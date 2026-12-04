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

/-! ### The syntactic order, by type structure

Throughout, `a ≤ b` means `b` is at least as permissive as `a`. -/

/-- Private is more permissive than public: `a ≤ b` unless `b` is public and `a`
is not. -/
instance : PartialOrder Vis where
  le a b := b = .pub → a = .pub
  le_refl _ := id
  le_trans _ _ _ h₁ h₂ := h₁ ∘ h₂
  le_antisymm a b h₁ h₂ := by cases a <;> cases b <;> simp_all

/-- Depth: a laxer bound, and a visibility at least as private. -/
structure Dependency.Le {n : N} (d d' : Dependency V n) : Prop where
  bound : ∀ w, d.bound w → d'.bound w
  vis   : d.vis ≤ d'.vis

instance {n : N} : PartialOrder (Dependency V n) where
  le := Dependency.Le
  le_refl _ := ⟨fun _ => id, le_refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun w h => h₂.bound w (h₁.bound w h), le_trans h₁.vis h₂.vis⟩
  le_antisymm := by
    rintro ⟨b, db, v⟩ ⟨b', db', v'⟩ h₁ h₂
    obtain rfl : b = b' := funext fun w => propext ⟨h₁.bound w, h₂.bound w⟩
    obtain rfl : db = db' := Subsingleton.elim _ _
    obtain rfl : v = v' := le_antisymm h₁.vis h₂.vis
    rfl

/-- Width and depth: `c'` declares a subset of `c`'s dependencies, each at
least as permissive. -/
def ConcretePackage.Le (c c' : ConcretePackage V) : Prop :=
  FinMap.Le (fun _ d d' => d ≤ d') c.deps c'.deps

instance : PartialOrder (ConcretePackage V) where
  le := ConcretePackage.Le
  le_refl c := FinMap.Le.refl (R := fun _ d d' => d ≤ d') (fun _ => le_refl) c.deps
  le_trans _ _ _ h₁ h₂ :=
    FinMap.Le.trans (R := fun _ d d' => d ≤ d') (fun _ _ _ _ => le_trans) h₁ h₂
  le_antisymm := by
    rintro ⟨d⟩ ⟨d'⟩ h₁ h₂
    exact congrArg ConcretePackage.mk
      (FinMap.Le.antisymm (R := fun _ d d' => d ≤ d') (fun _ _ _ => le_antisymm) h₁ h₂)

/-- Reading back along `f` is monotone. -/
theorem ConcretePackage.comap_mono (f : ∀ n, V n → W n) {c c' : ConcretePackage W}
    (h : c ≤ c') : c.comap f ≤ c'.comap f := by
  refine ⟨fun n hn => ?_, fun n d d' hd hd' => ?_⟩
  · simpa [comap] using h.width n (by simpa [comap] using hn)
  · simp only [comap, FinMap.lookup_map, Option.map_eq_some_iff] at hd hd'
    obtain ⟨d, hd, rfl⟩ := hd
    obtain ⟨d', hd', rfl⟩ := hd'
    have := h.depth n d d' hd hd'
    exact ⟨fun w => this.bound (f n w), this.vis⟩

/-- Reading back along a map that fixes every version changes nothing. -/
theorem ConcretePackage.le_comap_of_eq (f : ∀ n, V n → V n) (hf : ∀ n w, f n w = w)
    (c : ConcretePackage V) : c ≤ c.comap f := by
  refine ⟨fun n hn => ?_, fun n d d' hd hd' => ?_⟩
  · simpa [comap] using hn
  · simp only [comap, FinMap.lookup_map, Option.map_eq_some_iff] at hd'
    obtain ⟨_, hd', rfl⟩ := hd'
    cases hd.symm.trans hd'
    exact ⟨fun w h => by simpa [Dependency.comap, hf] using h, le_refl _⟩

theorem ConcretePackage.comap_le_of_eq (f : ∀ n, V n → V n) (hf : ∀ n w, f n w = w)
    (c : ConcretePackage V) : c.comap f ≤ c := by
  refine ⟨fun n hn => ?_, fun n d d' hd hd' => ?_⟩
  · simpa [comap] using hn
  · simp only [comap, FinMap.lookup_map, Option.map_eq_some_iff] at hd
    obtain ⟨_, hd, rfl⟩ := hd
    cases hd.symm.trans hd'
    exact ⟨fun w h => by simpa [Dependency.comap, hf] using h, le_refl _⟩

/-- Reading back along `g` then `f` is reading back along their composite. -/
theorem ConcretePackage.comap_comap_le {U : N → Type} (f : ∀ n, U n → V n)
    (g : ∀ n, V n → W n) (c : ConcretePackage W) :
    (c.comap g).comap f ≤ c.comap fun n => g n ∘ f n := by
  refine ⟨fun n hn => ?_, fun n d d' hd hd' => ?_⟩
  · simpa [comap] using hn
  · simp only [comap, FinMap.lookup_map, Option.map_map, Option.map_eq_some_iff] at hd hd'
    obtain ⟨d, hd, rfl⟩ := hd
    obtain ⟨_, hd', rfl⟩ := hd'
    cases hd.symm.trans hd'
    exact le_refl _

end PrivDeps
