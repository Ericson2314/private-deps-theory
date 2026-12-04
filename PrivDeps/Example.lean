import PrivDeps.Model.LocalCoherence
import PrivDeps.LocalCoherence
import PrivDeps.ConcretePackage
import PrivDeps.FinMap
import Mathlib.Tactic.DeriveFintype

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

/-- The old `base`, `x.y`. -/
def base₀ : Ver base := ⟨0, by decide⟩
/-- The new `base`, `v.w`. -/
def base₁ : Ver base := ⟨1, by decide⟩
def foo₀ : Ver foo := ⟨0, by decide⟩
def bar₀ : Ver bar := ⟨0, by decide⟩
def baz₀ : Ver baz := ⟨0, by decide⟩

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
      | base => some (dep base (· = base₁)     .priv)
      | _    => none
  | baz,  _ => pkg fun
      | base => some (dep base (· = base₀)     .pub)
      | foo  => some (dep foo  (fun _ => True) .pub)
      | bar  => some (dep bar  (fun _ => True) .pub)
      | _    => none

abbrev index : Index Pkg := ⟨count, deps⟩

/-! ## The instantiation

Public views first, raw. Each is coherent because all its versions are the ones
a single assignment picks (`coherent_of_below`). Then the instantiations whose
indices they are.
-/

/-- A raw public view from its versions and the views of its entries. -/
def mkView (vers : PMap Ver) (view : Pkg → PubView Ver) : PubView Ver :=
  .mk (FinMap.ofFintype vers) fun n _ _ => view n

/-- `{}`. Its entries are never reached. -/
def emptyV : PubView Ver :=
  .mk (FinMap.ofFintype fun _ => none) fun _ _ h => absurd h (by simp)

/-- `{ base <- b {} }` -/
def fooV (b : Ver base) : PubView Ver :=
  mkView (fun | base => some b | _ => none) fun _ => emptyV

/-- `{ base <- 1 {}, foo <- 0 { base <- 1 {} } }` -/
def barV : PubView Ver :=
  mkView (fun | base => some base₁ | foo => some foo₀ | _ => none)
    fun | foo => fooV base₁ | _ => emptyV

/-- `{ base <- 0 {}, foo <- 0 { base <- 0 {} }, bar <- 0 {} }` -/
def bazV : PubView Ver :=
  mkView (fun | base => some base₀ | foo => some foo₀ | bar => some bar₀ | _ => none)
    fun | foo => fooV base₀ | _ => emptyV

attribute [simp] mkView emptyV fooV barV bazV

/-- Proves `PubView.Below` for the views above, entry by entry. -/
syntax "below_tac" : tactic
macro_rules
  | `(tactic| below_tac) => `(tactic| (
      apply PubView.Below.mk
      · intro n w h; cases n <;> simp_all
      · intro n w h; cases n <;> first
          | (exfalso; simp at h; done)
          | (simp only [mkView, emptyV, fooV, barV, bazV, PubView.get_mk]; below_tac)))

abbrev Subst := CoherentSubstitution Ver

def empty : Subst :=
  ⟨emptyV, coherent_of_below (g := fun _ => none) (by below_tac)⟩
def fooView (b : Ver base) : Subst :=
  ⟨fooV b, coherent_of_below (g := fun | base => some b | _ => none) (by below_tac)⟩
def barSubst : Subst :=
  ⟨barV, coherent_of_below (g := fun | base => some base₁ | foo => some foo₀ | _ => none)
    (by below_tac)⟩
def bazView : Subst :=
  ⟨bazV, coherent_of_below
    (g := fun | base => some base₀ | foo => some foo₀ | bar => some bar₀ | _ => none)
    (by below_tac)⟩

attribute [simp] empty fooView barSubst bazView CoherentSubstitution.s
  CoherentSubstitution.get deps pkg dep

/-- Proves the decidable side conditions of an instantiation. -/
macro "side_tac" : tactic =>
  `(tactic| first
    | (intro n; cases n <;> simp)
    | (intro n w d h₁ h₂; cases n <;> simp at h₁ h₂ <;> subst_vars <;> simp)
    | (intro n w; cases n <;> simp)
    | (intro _ _ _ _; rfl)
    | (intro n w h; exfalso; cases n <;> simp at h))

/-- Dismisses a lookup of a name the substitution has no entry for. -/
macro "no_entry" h:ident : tactic => `(tactic| exact absurd $h (by simp))

def baseInst (v : Ver base) : Instantiation (deps base v) empty :=
  .mk empty (by side_tac) (by side_tac) (by side_tac) (by side_tac)
    (fun n w _ => deps n w) fun _ _ h => by no_entry h

def fooInst (v : Ver foo) (b : Ver base) : Instantiation (deps foo v) (fooView b) :=
  .mk (fooView b) (by side_tac) (by side_tac) (by side_tac) (by side_tac)
    (fun n w _ => deps n w)
    fun n w h => match n, w, h with
      | base, w, _ => baseInst w
      | foo,  _, h | bar, _, h | baz, _, h => by no_entry h

/-- `bar`'s private scope picks `base <- 1`, and `foo` over it. Its public view
is empty. -/
def barInst (v : Ver bar) : Instantiation (deps bar v) empty :=
  .mk barSubst (by side_tac) (by side_tac) (by side_tac) (by side_tac)
    (fun n w _ => deps n w)
    fun n w h => match n, w, h with
      | base, w, _ => baseInst w
      | foo,  w, _ => fooInst w base₁
      | bar,  _, h | baz, _, h => by no_entry h

/-- `baz` picks `base <- 0`, and `foo` over that one. -/
def bazInst (v : Ver baz) : Instantiation (deps baz v) bazView :=
  .mk bazView (by side_tac) (by side_tac) (by side_tac) (by side_tac)
    (fun n w _ => deps n w)
    fun n w h => match n, w, h with
      | base, w, _ => baseInst w
      | foo,  w, _ => fooInst w base₀
      | bar,  w, _ => barInst w
      | baz,  _, h => by no_entry h

attribute [simp] Instantiation.subst

theorem baseInst_matches (v : Ver base) : Matches index (baseInst v) :=
  .mk (fun _ _ _ => rfl) fun _ _ h => by exfalso; simp [baseInst] at h

theorem fooInst_matches (v : Ver foo) (b : Ver base) : Matches index (fooInst v b) :=
  .mk (fun _ _ _ => rfl) fun n w h => by
    cases n
    case base => exact baseInst_matches w
    all_goals exfalso; simp [fooInst] at h

theorem barInst_matches (v : Ver bar) : Matches index (barInst v) :=
  .mk (fun _ _ _ => rfl) fun n w h => by
    cases n
    case base => exact baseInst_matches w
    case foo => exact fooInst_matches w base₁
    all_goals exfalso; simp [barInst] at h

theorem bazInst_matches (v : Ver baz) : Matches index (bazInst v) :=
  .mk (fun _ _ _ => rfl) fun n w h => by
    cases n
    case base => exact baseInst_matches w
    case foo => exact fooInst_matches w base₀
    case bar => exact barInst_matches w
    all_goals exfalso; simp [bazInst] at h

/-- The claim the example is meant to illustrate, witnessed by `bazInst`. -/
theorem baz_valid : Valid index baz :=
  ⟨baz₀, bazView, bazInst baz₀, bazInst_matches baz₀⟩

/-! ## Invalid ones

Views that cannot be made into a `CoherentSubstitution`: there is no coherence
proof for them at all.
-/

/-- If `bar`'s dependencies were public, `baz` would see `bar`'s `base <- 1`
next to its own `base <- 0`:
`{ base <- 0 {}, foo <- 0 { base <- 0 {} }, bar <- 0 { base <- 1 {}, foo <- 0 { base <- 1 {} } } }`. -/
def leakyBazV : PubView Ver :=
  mkView (fun | base => some base₀ | foo => some foo₀ | bar => some bar₀ | _ => none)
    fun | foo => fooV base₀ | bar => barV | _ => emptyV

theorem leakyBazV_incoherent : ¬ Coherent leakyBazV := by
  rintro ⟨coh, -⟩
  obtain ⟨-, -, right⟩ := coh base bar base₀ bar₀ rfl rfl
  obtain ⟨same, -, -⟩ := right base base₁ rfl
  exact absurd (eq_of_heq (same rfl)) (by decide)

/-- Even in a private scope, what `bar` sees must agree: it cannot pick
`base <- 1` while its `foo` uses `base <- 0`:
`{ base <- 1 {}, foo <- 0 { base <- 0 {} } }`. -/
def confusedBarV : PubView Ver :=
  mkView (fun | base => some base₁ | foo => some foo₀ | _ => none)
    fun | foo => fooV base₀ | _ => emptyV

theorem confusedBarV_incoherent : ¬ Coherent confusedBarV := by
  rintro ⟨coh, -⟩
  obtain ⟨-, left, -⟩ := coh foo base foo₀ base₁ rfl rfl
  obtain ⟨same, -, -⟩ := left base base₀ rfl
  exact absurd (eq_of_heq (same rfl)) (by decide)

end PrivDeps.Example
