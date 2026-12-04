import PrivDeps.ConcretePackage
import PrivDeps.FinMap

/-!
# Local coherence

What it means to instantiate a concrete package: a tree choosing, for each
dependency, a version symbol and an instantiation of that version in turn, and
when two such choices agree. Nothing here refers to a model; whether each
node's concrete package is the right one for its version is up to the model.

**This is pseudo-code.** `CoherentSubstitution` and `Agree` are defined
inductive-inductively, which Lean 4 does not accept. It is written the way it
is meant; a faithful Lean encoding erases the cross-dependency into a raw type
plus a well-formedness predicate, and takes the subtype.
-/

namespace PrivDeps

variable {N : Type} {V : N → Type}

mutual

/-- A coherent substitution: a name-to-version map `s`, and for each `n ↦ w` in
it the public view of that dependency, again a coherent substitution; all of
them agreeing with each other. Only public fragments are recorded, so this
recurses on the public part alone. -/
structure CoherentSubstitution where
  s   : FinMap V
  get : ∀ n w, s.lookup n = some w → CoherentSubstitution
  coh : ∀ n n' w w' (h : s.lookup n = some w) (h' : s.lookup n' = some w'),
          Agree n w (get n w h) n' w' (get n' w' h')

/-- `Agree n w σ n' w' σ'`: `n <- w` with public view `σ` and `n' <- w'`
with public view `σ'` agree. If they are for the same package, they pick the
same version; and recursively, every public entry of either agrees with the
other. -/
inductive Agree : (n : N) → V n → CoherentSubstitution →
    (n' : N) → V n' → CoherentSubstitution → Prop
  | mk {n n' : N} {w : V n} {w' : V n'} {σ σ' : CoherentSubstitution}
      -- same package, same version
      (same  : n = n' → HEq w w')
      -- each public entry of the left agrees with the right
      (left  : ∀ m u h, Agree m u (σ.get m u h) n' w' σ')
      -- each public entry of the right agrees with the left
      (right : ∀ m u h, Agree n w σ m u (σ'.get m u h)) :
      Agree n w σ n' w' σ'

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

end PrivDeps
