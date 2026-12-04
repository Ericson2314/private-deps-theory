import PrivDeps.ConcretePackage
import PrivDeps.FinMap

/-!
# Local coherence

What it means to instantiate a concrete package: a tree choosing, for each
dependency, a version symbol and an instantiation of that version in turn, and
when two such choices agree. Nothing here refers to a model; whether each
node's concrete package is the right one for its version is up to the model.

## The intended definition

Morally, `CoherentSubstitution` and `Agree` are defined inductive-inductively,
with coherence demanded by `CoherentSubstitution`'s constructor. Lean 4 does
not accept that, so this is kept here as pseudo-code; the real definitions
below encode it.

```lean
mutual

/-- A coherent substitution: a name-to-version map `s`, and for each `n ↦ w` in
it the public view of that dependency, again a coherent substitution; all of
them agreeing with each other. Only public fragments are recorded, so this
recurses on the public part alone. -/
structure CoherentSubstitution where
  s   : FinMap V
  get : ∀ n w, s.lookup n = some w → CoherentSubstitution
  coh : ∀ n n' w w' (h : s.lookup n = some w) (h' : s.lookup n' = some w'),
          Agree ⟨n, w, get n w h⟩ ⟨n', w', get n' w' h'⟩

/-- An entry `n <- w σ`: a name, its version, and its public view. -/
structure Entry where
  name : N
  ver  : V name
  view : CoherentSubstitution

/-- `Agree e e'`: the entries `e` and `e'` agree. If they are for the same
package, they pick the same version; and recursively, every public entry of
either agrees with the other. -/
inductive Agree : Entry → Entry → Prop
  | mk {e e' : Entry}
      -- same package, same version
      (same  : e.name = e'.name → HEq e.ver e'.ver)
      -- each public entry of the left agrees with the right
      (left  : ∀ n w h, Agree ⟨n, w, e.view.get n w h⟩ e')
      -- each public entry of the right agrees with the left
      (right : ∀ n w h, Agree e ⟨n, w, e'.view.get n w h⟩) :
      Agree e e'

end

/-- An instantiation of the concrete package `c` with public view `p`: a
coherent substitution `subst` choosing a version for exactly its dependencies,
each within its bound, with `p` its restriction to the public ones; and for
each choice, the concrete package of that version and an instantiation of it
whose public view is the one recorded in `subst`. Like the concrete package, it
is anonymous; its name and version are given by the edge above it. -/
structure Instantiation (c : ConcretePackage V) (p : CoherentSubstitution) where
  subst : CoherentSubstitution
  -- one version per declared dependency, public and private alike
  keys  : ∀ n, n ∈ c.deps ↔ n ∈ subst.s
  -- each chosen version is within its bound
  sat   : ∀ n w d, subst.s.lookup n = some w → c.deps.lookup n = some d → d.bound w
  -- `p` is `subst` restricted to the public dependencies. This only restricts
  -- the top level, but that is enough: the entries of `subst` (and so of `p`)
  -- are already public views, since a `CoherentSubstitution` records nothing
  -- else, and `inst` indexes each child by its entry, so the child's own `pub`
  -- restricts the next level down.
  pub   : ∀ n w, p.s.lookup n = some w ↔
            subst.s.lookup n = some w ∧ ∃ d, c.deps.lookup n = some d ∧ d.vis = .pub
  pubEq : ∀ n w h h', p.get n w h = subst.get n w h'
  -- each dependency's full instantiation, matching its recorded public view
  inst  : ∀ n w h, Σ c' : ConcretePackage V, Instantiation c' (subst.get n w h)
```

## The encoding

The cross-dependency is erased: `PubView` is the raw public view, `Agree` and
`Coherent` are predicates on it, and `CoherentSubstitution` bundles a view with
its coherence. `Instantiation` is then an ordinary inductive family.
-/

namespace PrivDeps

variable {N : Type} {V : N → Type}

/-- A raw public view: a name-to-version map `s`, and for each `n ↦ w` in it
that dependency's public view in turn. No coherence yet. -/
inductive PubView (V : N → Type) : Type
  | mk (s : FinMap V) (get : ∀ n w, s.lookup n = some w → PubView V)

namespace PubView

def s : PubView V → FinMap V
  | mk s _ => s

def get : (σ : PubView V) → ∀ n w, σ.s.lookup n = some w → PubView V
  | mk _ g => g

end PubView

/-- An entry `n <- w σ`: a name, its version, and its public view. -/
structure Entry (V : N → Type) where
  name : N
  ver  : V name
  view : PubView V

/-- The entry of `σ` for `n`. -/
def PubView.entry (σ : PubView V) (n : N) (w : V n) (h : σ.s.lookup n = some w) :
    Entry V :=
  ⟨n, w, σ.get n w h⟩

/-- `Agree e e'`: the entries `e` and `e'` agree. If they are for the same
package, they pick the same version; and recursively, every public entry of
either agrees with the other. Being binary, it recurses into either side:
`left` steps into `e`, `right` into `e'`, so every pair of entries reachable
from the two gets compared. -/
inductive Agree : Entry V → Entry V → Prop
  | mk {e e' : Entry V}
      -- same package, same version
      (same  : e.name = e'.name → HEq e.ver e'.ver)
      -- each public entry of the left agrees with the right
      (left  : ∀ n w h, Agree (e.view.entry n w h) e')
      -- each public entry of the right agrees with the left
      (right : ∀ n w h, Agree e (e'.view.entry n w h)) :
      Agree e e'

/-- `Coherent σ`: all entries of `σ` agree with each other, and each entry's
view is coherent in turn. This is what `CoherentSubstitution`'s constructor
would demand. -/
inductive Coherent : PubView V → Prop
  | mk {σ : PubView V}
      (coh : ∀ n n' w w' h h', Agree (σ.entry n w h) (σ.entry n' w' h'))
      (sub : ∀ n w h, Coherent (σ.get n w h)) :
      Coherent σ

/-! ### Coherence from a global assignment

The easy way to show coherence: if every version in the views, at any depth,
is the one a single assignment `g` picks, they all agree. -/

namespace PubView

@[simp] theorem s_mk (s : FinMap V) (g) : (mk s g).s = s := rfl
@[simp] theorem get_mk (s : FinMap V) (g) n w h : (mk s g).get n w h = g n w h := rfl

/-- `σ.Below g`: every version in `σ`, at any depth, is the one `g` picks. -/
inductive Below (g : (n : N) → Option (V n)) : PubView V → Prop
  | mk {σ : PubView V}
      (ver : ∀ n w, σ.s.lookup n = some w → g n = some w)
      (sub : ∀ n w h, Below g (σ.get n w h)) :
      Below g σ

end PubView

theorem agree_of_below {g : (n : N) → Option (V n)} {e : Entry V}
    (hw : g e.name = some e.ver) (hσ : e.view.Below g) :
    ∀ {e' : Entry V}, g e'.name = some e'.ver → e'.view.Below g → Agree e e' := by
  obtain ⟨n, w, σ⟩ := e
  change g n = some w at hw; change σ.Below g at hσ
  induction hσ generalizing n w with
  | mk ver sub ih =>
    intro e' hw' hσ'
    obtain ⟨n', w', σ'⟩ := e'
    change g n' = some w' at hw'; change σ'.Below g at hσ'
    induction hσ' generalizing n' w' with
    | @mk σ' ver' sub' ih' =>
      refine .mk ?_ (fun m u h => ih m u h m u (ver m u h) (e' := ⟨n', w', σ'⟩) hw' (.mk ver' sub'))
        (fun m u h => ih' m u h m u (ver' m u h))
      rintro (rfl : n = n')
      exact heq_of_eq (Option.some.inj (hw.symm.trans hw'))

theorem coherent_of_below {g : (n : N) → Option (V n)} {σ : PubView V}
    (hσ : σ.Below g) : Coherent σ := by
  induction hσ with
  | mk ver sub ih =>
    exact .mk (fun n n' w w' h h' =>
      agree_of_below (ver n w h) (sub n w h) (ver n' w' h') (sub n' w' h')) ih

/-! ### Shrinking views

Coherence survives renaming versions along any `f` and dropping entries:
everything compared afterwards was compared before. -/

variable {W : N → Type}

/-- `σ'.Le f σ`: `σ'` is `σ` with versions sent along `f` and, at any depth,
some entries dropped. -/
inductive PubView.Le (f : ∀ n, V n → W n) : PubView W → PubView V → Prop
  | mk {σ' : PubView W} {σ : PubView V}
      (ver : ∀ n w', σ'.s.lookup n = some w' → ∃ w, σ.s.lookup n = some w ∧ f n w = w')
      (sub : ∀ n w w' h h', Le f (σ'.get n w' h') (σ.get n w h)) :
      Le f σ' σ

theorem agree_mono {f : ∀ n, V n → W n} {e₁ e₂ : Entry V} (ha : Agree e₁ e₂) :
    ∀ {σ₁ σ₂ : PubView W}, σ₁.Le f e₁.view → σ₂.Le f e₂.view →
      Agree ⟨e₁.name, f _ e₁.ver, σ₁⟩ ⟨e₂.name, f _ e₂.ver, σ₂⟩ := by
  induction ha with
  | @mk e₁ e₂ same _ _ ihl ihr =>
    intro σ₁ σ₂ h₁ h₂
    refine .mk ?_ ?_ ?_
    · intro (hn : e₁.name = e₂.name)
      obtain ⟨n₁, w₁, τ₁⟩ := e₁
      obtain ⟨n₂, w₂, τ₂⟩ := e₂
      cases hn
      cases eq_of_heq (same rfl)
      exact HEq.rfl
    · intro n w' h'
      obtain ⟨ver, sub⟩ := h₁
      obtain ⟨w, h, rfl⟩ := ver n w' h'
      exact ihl n w h (sub n w _ h h') h₂
    · intro n w' h'
      obtain ⟨ver, sub⟩ := h₂
      obtain ⟨w, h, rfl⟩ := ver n w' h'
      exact ihr n w h h₁ (sub n w _ h h')

theorem coherent_mono {f : ∀ n, V n → W n} {σ : PubView V} (hc : Coherent σ) :
    ∀ {σ' : PubView W}, σ'.Le f σ → Coherent σ' := by
  induction hc with
  | mk coh _ ih =>
    intro σ' ⟨ver, sub⟩
    refine .mk (fun n n' w' v' h h' => ?_) (fun n w' h' => ?_)
    · obtain ⟨w, hw, rfl⟩ := ver n w' h
      obtain ⟨v, hv, rfl⟩ := ver n' v' h'
      exact agree_mono (coh n n' w v hw hv) (sub n w _ hw h) (sub n' v _ hv h')
    · obtain ⟨w, hw, rfl⟩ := ver n w' h'
      exact ih n w hw (sub n w _ hw h')

/-- A coherent substitution: a public view together with its coherence. -/
structure CoherentSubstitution (V : N → Type) where
  view     : PubView V
  coherent : Coherent view

namespace CoherentSubstitution

def s (σ : CoherentSubstitution V) : FinMap V := σ.view.s

def get (σ : CoherentSubstitution V) (n : N) (w : V n) (h : σ.s.lookup n = some w) :
    CoherentSubstitution V :=
  ⟨σ.view.get n w h, by cases σ.coherent with | mk _ sub => exact sub n w h⟩

end CoherentSubstitution

/-- An instantiation of the concrete package `c` with public view `p`: a
coherent substitution `subst` choosing a version for exactly its dependencies,
each within its bound, with `p` its restriction to the public ones; and for
each choice, a concrete package and an instantiation of it whose public view is
the one recorded in `subst`. Like the concrete package, it is anonymous; its
name and version are given by the edge above it. -/
inductive Instantiation : ConcretePackage V → CoherentSubstitution V → Type
  | mk {c : ConcretePackage V} {p : CoherentSubstitution V}
      (subst : CoherentSubstitution V)
      -- one version per declared dependency, public and private alike
      (keys  : ∀ n, n ∈ c.deps ↔ n ∈ subst.s)
      -- each chosen version is within its bound
      (sat   : ∀ n w d, subst.s.lookup n = some w → c.deps.lookup n = some d →
                 d.bound w)
      -- `p` is `subst` restricted to the public dependencies. This only
      -- restricts the top level, but that is enough: the entries of `subst`
      -- (and so of `p`) are already public views, since a coherent substitution
      -- records nothing else, and `inst` indexes each child by its entry, so
      -- the child's own `pub` restricts the next level down.
      (pub   : ∀ n w, p.s.lookup n = some w ↔
                 subst.s.lookup n = some w ∧ ∃ d, c.deps.lookup n = some d ∧ d.vis = .pub)
      (pubEq : ∀ n w h h', p.get n w h = subst.get n w h')
      -- each dependency's concrete package and full instantiation, matching
      -- its recorded public view
      (pkg   : ∀ n w, subst.s.lookup n = some w → ConcretePackage V)
      (inst  : ∀ n w h, Instantiation (pkg n w h) (subst.get n w h)) :
      Instantiation c p

namespace Instantiation

variable {c : ConcretePackage V} {p : CoherentSubstitution V}

def subst : Instantiation c p → CoherentSubstitution V
  | mk s .. => s

def pkg : (i : Instantiation c p) → ∀ n w, i.subst.s.lookup n = some w → ConcretePackage V
  | mk _ _ _ _ _ k _ => k

def inst : (i : Instantiation c p) → ∀ n w h, Instantiation (i.pkg n w h) (i.subst.get n w h)
  | mk _ _ _ _ _ _ i => i

theorem keys : (i : Instantiation c p) → ∀ n, n ∈ c.deps ↔ n ∈ i.subst.s
  | mk _ k .. => k

theorem sat : (i : Instantiation c p) → ∀ n w d, i.subst.s.lookup n = some w →
    c.deps.lookup n = some d → d.bound w
  | mk _ _ s .. => s

theorem pub : (i : Instantiation c p) → ∀ n w, p.s.lookup n = some w ↔
    i.subst.s.lookup n = some w ∧ ∃ d, c.deps.lookup n = some d ∧ d.vis = .pub
  | mk _ _ _ q .. => q

theorem pubEq : (i : Instantiation c p) → ∀ n w h h', p.get n w h = i.subst.get n w h'
  | mk _ _ _ _ e .. => e

end Instantiation

end PrivDeps
