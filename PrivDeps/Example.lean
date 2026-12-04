import PrivDeps
import PrivDeps.Agree
import PrivDeps.ConcretePackage
import PrivDeps.FinMap

/-!
# Example: two `base`s, one of everything else

* `foo` depends on `base` publicly
* `bar` depends on `foo` and `base` privately, and wants the new `base`
* `baz` depends on `foo`, `base` and `bar` publicly, and wants the old `base`

Every package has exactly one version except `base`, which has two:
`base₀` (the old `x.y`) and `base₁` (the new `v.w`). Since `foo` has one
version, it is instantiated twice: with `base₁` inside `bar`'s private scope,
and with `base₀` in `baz`'s. In the `{ <- }` notation:

```
bar <- 0 {}                                 -- privately: { base <- 1 {}, foo <- 0 { base <- 1 {} } }
baz <- 0 { base <- 0 {}, foo <- 0 { base <- 0 {} }, bar <- 0 {} }
```

With all-public dependencies this index would have no solution for `baz`.
-/

namespace PrivDeps.Example

inductive Pkg
  | base
  | foo
  | bar
  | baz
  deriving DecidableEq, Fintype

open Pkg

def count : Pkg → ℕ
  | base => 2
  | _    => 1

abbrev Ver (p : Pkg) := Fin (count p)

/-- A dependency on `n` with the given bound and visibility. -/
def dep (n : Pkg) (bound : Ver n → Prop) [DecidablePred bound] (vis : Vis) :
    Dependency Ver n :=
  ⟨bound, inferInstance, vis⟩

/-- A concrete package from its dependency map. -/
def pkg (m : PMap (Dependency Ver)) : ConcretePackage Ver :=
  ⟨FinMap.ofFintype m⟩

def deps : (p : Pkg) → Ver p → ConcretePackage Ver
  | base, _ => pkg fun _ => none
  | foo,  _ => pkg fun
      | base => some (dep base (fun _ => True) .pub)
      | _    => none
  | bar,  _ => pkg fun
      | foo  => some (dep foo  (fun _ => True) .priv)
      | base => some (dep base (· = 1)         .priv)
      | _    => none
  | baz,  _ => pkg fun
      | base => some (dep base (· = 0)         .pub)
      | foo  => some (dep foo  (fun _ => True) .pub)
      | bar  => some (dep bar  (fun _ => True) .pub)
      | _    => none

def index : Index Pkg := ⟨count, deps⟩

/-! ## The instantiation

Public views first, then the instantiations whose indices they are. Only data
is given; the proof fields are left as `sorry`.
-/

abbrev Subst := CoherentSubstitution (V := Ver)

/-- The empty public view: `{}`. -/
def empty : Subst :=
  ⟨FinMap.ofFintype fun _ => none, fun _ _ h => nomatch h, sorry⟩

/-- A public view from its versions and the views of its entries. -/
def mkSubst (vers : PMap Ver) (view : Pkg → Subst) : Subst :=
  ⟨FinMap.ofFintype vers, fun n _ _ => view n, sorry⟩

/-- `foo`'s public view with `base <- b`: `{ base <- b {} }`. -/
def fooView (b : Ver base) : Subst :=
  mkSubst (fun | base => some b | _ => none) fun _ => empty

/-- `bar`'s full substitution: `{ base <- 1 {}, foo <- 0 { base <- 1 {} } }`. -/
def barSubst : Subst :=
  mkSubst (fun | base => some 1 | foo => some 0 | _ => none)
    fun | foo => fooView 1 | _ => empty

/-- `baz`'s substitution, all public, so also its public view:
`{ base <- 0 {}, foo <- 0 { base <- 0 {} }, bar <- 0 {} }`. -/
def bazView : Subst :=
  mkSubst (fun | base => some 0 | foo => some 0 | bar => some 0 | _ => none)
    fun | foo => fooView 0 | _ => empty

def baseInst (v : Ver base) : Instantiation (deps base v) empty where
  subst := empty
  keys  := sorry
  sat   := sorry
  pub   := sorry
  pubEq := sorry
  inst  := fun _ _ h => nomatch h

def fooInst (v : Ver foo) (b : Ver base) : Instantiation (deps foo v) (fooView b) where
  subst := fooView b
  keys  := sorry
  sat   := sorry
  pub   := sorry
  pubEq := sorry
  inst  := fun n w h => match n, w, h with
    | base, w, _ => ⟨_, baseInst w⟩
    | foo,  _, h => nomatch h
    | bar,  _, h => nomatch h
    | baz,  _, h => nomatch h

/-- `bar`'s private scope picks `base <- 1`, and `foo` over it. Its public view
is empty. -/
def barInst (v : Ver bar) : Instantiation (deps bar v) empty where
  subst := barSubst
  keys  := sorry
  sat   := sorry
  pub   := sorry
  pubEq := sorry
  inst  := fun n w h => match n, w, h with
    | base, w, _ => ⟨_, baseInst w⟩
    | foo,  w, _ => ⟨_, fooInst w 1⟩
    | bar,  _, h => nomatch h
    | baz,  _, h => nomatch h

/-- `baz` picks `base <- 0`, and `foo` over that one. -/
def bazInst (v : Ver baz) : Instantiation (deps baz v) bazView where
  subst := bazView
  keys  := sorry
  sat   := sorry
  pub   := sorry
  pubEq := sorry
  inst  := fun n w h => match n, w, h with
    | base, w, _ => ⟨_, baseInst w⟩
    | foo,  w, _ => ⟨_, fooInst w 0⟩
    | bar,  w, _ => ⟨_, barInst w⟩
    | baz,  _, h => nomatch h

/-- The claim the example is meant to illustrate, witnessed by `bazInst`. -/
theorem baz_valid : Valid index baz :=
  ⟨0, bazView, bazInst 0, sorry⟩

end PrivDeps.Example
