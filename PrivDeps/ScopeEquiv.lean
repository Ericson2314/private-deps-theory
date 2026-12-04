import PrivDeps.LocalCoherence
import Mathlib.Data.Multiset.Bind
import PrivDeps.Flat

/-!
# Scopes as charts

An alternative reading of coherence. A public dependency casts a shadow: what
it makes visible, and recursively what its public dependencies do. A scope is
everything a view makes visible this way (`PubView.Sees`); scopes of different
packages overlap wherever their shadows do.

Instead of comparing entries pairwise (`Agree`), give a scope a *chart*: one
flat map `g : name ↦ version`, covering it when every version visible in it is
the one `g` picks (`PubView.Below`). A plan is then a cover by charts, one per
node, agreeing where scopes intersect.

The two readings are equivalent: `coherent_iff_chart`.
-/

namespace PrivDeps

variable {N : Type} {V : N → Type}

/-- `EReach e x`: `x` is `e` itself or, recursively, in the shadow of one of the
public entries of `e`'s view. -/
inductive EReach : Entry V → (Σ n, V n) → Prop
  | self {e : Entry V} : EReach e ⟨e.name, e.ver⟩
  | under {e : Entry V} {n w h x} : EReach (e.view.entry n w h) x → EReach e x

/-- `σ.Sees x`: `x` is in the scope of `σ`, i.e. visible at any depth. -/
def PubView.Sees (σ : PubView V) (x : Σ n, V n) : Prop :=
  ∃ n w h, EReach (σ.entry n w h) x

/-- Agreeing entries agree on everything in their shadows. -/
theorem Agree.reach {e e' : Entry V} (ha : Agree e e') :
    ∀ {x y : Σ n, V n}, EReach e x → EReach e' y → x.1 = y.1 → x = y := by
  induction ha with
  | @mk e e' same _ _ ihl ihr =>
    intro x y hx hy hn
    cases hx with
    | under hx => exact ihl _ _ _ hx hy hn
    | self =>
      cases hy with
      | under hy => exact ihr _ _ _ .self hy hn
      | self => exact Sigma.ext hn (same hn)

/-- A coherent view's scope is functional: one version per name. -/
theorem Coherent.sees {σ : PubView V} (hc : Coherent σ) {x y : Σ n, V n}
    (hx : σ.Sees x) (hy : σ.Sees y) (hn : x.1 = y.1) : x = y := by
  obtain ⟨coh, -⟩ := hc
  obtain ⟨n, w, h, hx⟩ := hx
  obtain ⟨n', w', h', hy⟩ := hy
  exact (coh n n' w w' h h').reach hx hy hn

/-- The scope of an entry's view is part of the scope of the view it is in. -/
theorem PubView.sees_get {σ : PubView V} {n : N} {w : V n} {h} {x : Σ n, V n}
    (hx : (σ.get n w h).Sees x) : σ.Sees x := by
  obtain ⟨m, u, h', hx⟩ := hx
  exact ⟨n, w, h, .under (n := m) (w := u) (h := h') hx⟩

/-- Conversely, entries agreeing on everything in their shadows agree. -/
theorem agree_of_reach : ∀ {e e' : Entry V},
    (∀ {x y : Σ n, V n}, EReach e x → EReach e' y → x.1 = y.1 → x = y) → Agree e e' := by
  rintro ⟨n, w, σ⟩
  induction σ generalizing n w with
  | mk s get ih =>
  rintro ⟨n', w', σ'⟩
  induction σ' generalizing n' w' with
  | mk s' get' ih' =>
  intro H
  refine .mk (fun hn => ?_) (fun m u h => ih m u h m u fun hx hy => H (.under hx) hy)
    (fun m u h => ih' m u h m u fun hx hy => H hx (.under hy))
  exact (Sigma.mk.inj (H .self .self hn)).2

/-- A view whose scope has one version per name is coherent. -/
theorem coherent_of_sees {σ : PubView V}
    (H : ∀ {x y : Σ n, V n}, σ.Sees x → σ.Sees y → x.1 = y.1 → x = y) : Coherent σ := by
  induction σ with
  | mk s get ih =>
  exact .mk (fun n n' w w' h h' => agree_of_reach fun hx hy => H ⟨n, w, h, hx⟩ ⟨n', w', h', hy⟩)
    fun n w h => ih n w h fun hx hy => H (PubView.sees_get hx) (PubView.sees_get hy)


/-! ### Computing scopes and charts -/

/-- Everything a view makes visible, at any depth, collected in any order. -/
def PubView.scope : PubView V → Multiset (Σ n, V n)
  | .mk s get => s.dom.attach.val.bind fun x =>
      have hs : (s.lookup x.1).isSome := (s.mem_dom x.1).2 x.2
      ⟨x.1, (s.lookup x.1).get hs⟩ ::ₘ
        scope (get x.1 ((s.lookup x.1).get hs) (Option.some_get hs).symm)

theorem PubView.mem_scope {σ : PubView V} {x : Σ n, V n} : x ∈ σ.scope ↔ σ.Sees x := by
  induction σ generalizing x with
  | mk s get ih =>
    simp only [scope, Multiset.mem_bind, Multiset.mem_cons]
    constructor
    · rintro ⟨⟨n, hn⟩, -, rfl | hx⟩
      · exact ⟨n, _, (Option.some_get _).symm, .self⟩
      · obtain ⟨m, u, h, hx⟩ := (ih _ _ _).1 hx
        exact ⟨n, _, (Option.some_get _).symm, .under (n := m) (w := u) (h := h) hx⟩
    · rintro ⟨n, w, h, hx⟩
      have h' : s.lookup n = some w := h
      have hn : n ∈ s.dom := (s.mem_dom n).1 (by simp [FinMap.lookup] at h'; simp [h'])
      obtain rfl : (s.lookup n).get ((s.mem_dom n).2 hn) = w := by simp [h']
      refine ⟨⟨n, hn⟩, Finset.mem_attach _ _, ?_⟩
      cases hx with
      | self => exact .inl rfl
      | under hx => exact .inr ((ih _ _ _).2 ⟨_, _, _, hx⟩)

variable [DecidableEq N]

/-- An entry of a scope, as seen when looking for the name `n`. -/
def Flat.at (n : N) (x : Σ n, V n) : Flat (V n) :=
  if h : x.1 = n then .val (h ▸ x.2) else .bot

theorem Flat.at_eq_val {n : N} {x : Σ n, V n} {w : V n} :
    Flat.at n x = .val w ↔ x = ⟨n, w⟩ := by
  obtain ⟨m, u⟩ := x
  by_cases h : m = n
  · subst h; simp [Flat.at]
  · simp [Flat.at, h]

variable [∀ n, DecidableEq (V n)]

/-- The chart of a view: for each name, every version its scope sees, joined.
Total and computable; a conflict shows up as `top`. -/
def PubView.chart (σ : PubView V) (n : N) : Flat (V n) :=
  Flat.sup (σ.scope.map (Flat.at n))

theorem PubView.chart_ne_top {σ : PubView V} {n : N} :
    σ.chart n ≠ .top ↔ ∀ w w', σ.Sees ⟨n, w⟩ → σ.Sees ⟨n, w'⟩ → w = w' := by
  have hval : ∀ w, Flat.val w ∈ σ.scope.map (Flat.at n) ↔ σ.Sees ⟨n, w⟩ := fun w => by
    simp [Flat.at_eq_val, mem_scope]
  constructor
  · intro hc w w' hw hw'
    rcases Flat.sup_of_mem ((hval w).2 hw) with h | h
    · rcases Flat.sup_of_mem ((hval w').2 hw') with h' | h'
      · exact Flat.val.inj (h.symm.trans h')
      · exact absurd h' hc
    · exact absurd h hc
  · intro hu
    refine Flat.sup_ne_top (fun h => ?_) fun a b ha hb => hu a b ((hval a).1 ha) ((hval b).1 hb)
    obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 h
    unfold Flat.at at hx; split at hx <;> cases hx

/-- Coherence is a conflict-free chart. -/
theorem coherent_iff_chart {σ : PubView V} : Coherent σ ↔ ∀ n, σ.chart n ≠ .top := by
  constructor
  · intro hc n
    exact PubView.chart_ne_top.2 fun w w' hw hw' =>
      eq_of_heq (Sigma.mk.inj (hc.sees hw hw' rfl)).2
  · intro hc
    -- the chart as a flat map; it covers every view whose scope is inside `σ`'s
    let g : (n : N) → Option (V n) := fun n => match σ.chart n with
      | .val w => some w
      | _      => none
    suffices ∀ τ : PubView V, (∀ x, τ.Sees x → σ.Sees x) → τ.Below g from
      coherent_of_below (this σ fun _ => id)
    intro τ
    induction τ with
    | mk s get ih =>
      intro hτ
      refine .mk (fun n w h => ?_) (fun n w h => ih n w h fun x hx => hτ x (PubView.sees_get hx))
      have hw : σ.Sees ⟨n, w⟩ := hτ _ ⟨n, w, h, .self⟩
      have : Flat.val w ∈ σ.scope.map (Flat.at n) :=
        Multiset.mem_map.2 ⟨_, PubView.mem_scope.2 hw, Flat.at_eq_val.2 rfl⟩
      rcases Flat.sup_of_mem this with h' | h'
      · simp only [g, PubView.chart, h']
      · exact absurd h' (hc n)

end PrivDeps
