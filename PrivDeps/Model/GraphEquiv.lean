import PrivDeps.Model.Graph
import PrivDeps.Model.LocalCoherence
import PrivDeps.ScopeEquiv

/-!
# Trees and graphs agree

`derives_iff_graph`: a judgement is derivable with instantiation trees
(`Derives`) exactly when it is with graph plans (`GraphDerives`).
-/

namespace PrivDeps

variable {N : Type} (idx : Index N)

/-! ### From trees to graphs

Every instantiation inside a tree becomes a node. -/

theorem Matches.pkg_eq {idx : Index N} {c q} {i : Instantiation c q} (h : Matches idx i) :
    ∀ n w h', i.pkg n w h' = idx.deps n w := by
  cases h; assumption

theorem Matches.child {idx : Index N} {c q} {i : Instantiation c q} (h : Matches idx i) :
    ∀ n w h', Matches idx (i.inst n w h') := by
  cases h; assumption

/-- An instantiation in a tree, with the name and version it instantiates. -/
structure TNode where
  n  : N
  w  : idx.Ver n
  c  : ConcretePackage idx.Ver
  q  : CoherentSubstitution idx.Ver
  i  : Instantiation c q
  hc : c = idx.deps n w
  hm : Matches idx i

namespace TNode

variable {idx} (x : TNode idx)

theorem mem_subst {m : N} (hm : m ∈ (idx.deps x.n x.w).deps) : m ∈ x.i.subst.s :=
  (x.i.keys m).1 (x.hc ▸ hm)

/-- The version `x` chose for its dependency `m`. -/
def ver (m : N) (hm : m ∈ (idx.deps x.n x.w).deps) : idx.Ver m :=
  (x.i.subst.s.lookup m).get (by simpa using x.mem_subst hm)

theorem lookup_ver (m : N) (hm : m ∈ (idx.deps x.n x.w).deps) :
    x.i.subst.s.lookup m = some (x.ver m hm) := (Option.some_get _).symm

/-- The instantiation of `x`'s dependency `m`. -/
def child (m : N) (hm : m ∈ (idx.deps x.n x.w).deps) : TNode idx :=
  ⟨m, x.ver m hm, _, _, x.i.inst m _ (x.lookup_ver m hm),
    x.hm.pkg_eq _ _ _, x.hm.child _ _ _⟩

/-- `x` as an entry of the public view its parent sees. -/
def entry : Entry idx.Ver := ⟨x.n, x.w, x.q.view⟩

end TNode

/-- The plan of all instantiations in trees. -/
def treePlan : Plan idx where
  Node     := TNode idx
  lab x    := ⟨x.n, x.w⟩
  edge     := TNode.child
  ver      := TNode.ver
  edge_lab _ _ _ := rfl
  wf       := ⟨fun x => by
    obtain ⟨n, w, c, q, i, hc, hm⟩ := x
    induction hm generalizing n w with
    | mk _ _ ih =>
      exact .intro _ fun y ⟨m, hm, hy⟩ => hy ▸ ih _ _ _ _ _ _⟩

theorem treePlan_shadow {d j : (treePlan idx).Node} (hs : (treePlan idx).Shadow d j) :
    ∀ {x}, EReach j.entry x → EReach d.entry x := by
  induction hs with
  | refl => exact id
  | @step k n hn dep _ hdep hpub ih =>
    intro x hx
    apply ih
    have hu := k.lookup_ver n hn
    have hp : k.q.s.lookup n = some (k.ver n hn) :=
      (k.i.pub n _).2 ⟨hu, dep, k.hc ▸ hdep, hpub⟩
    have hq := k.i.pubEq n _ hp hu
    refine EReach.under (e := k.entry) (n := n) (w := k.ver n hn) (h := hp) ?_
    change EReach ⟨n, k.ver n hn, (k.q.get n _ hp).view⟩ x
    rw [hq]
    exact hx

theorem treePlan_ok (x : (treePlan idx).Node) : (treePlan idx).NodeOk x where
  sat m hm d hd := x.i.sat m _ d (x.lookup_ver m hm) (x.hc ▸ hd)
  coh j k hj hk hn := by
    have sees : ∀ j, (treePlan idx).Scope x j → x.i.subst.view.Sees ⟨j.n, j.w⟩ := by
      rintro j ⟨m, hm, hs⟩
      exact ⟨m, _, x.lookup_ver m hm, treePlan_shadow idx hs .self⟩
    exact x.i.subst.coherent.sees (sees j hj) (sees k hk) hn

theorem graph_of_derives {p : N} {v : idx.Ver p} (h : Derives idx p v) :
    GraphDerives idx p v := by
  obtain ⟨q, i, hm⟩ := h
  exact ⟨treePlan idx, ⟨p, v, _, q, i, rfl, hm⟩, treePlan_ok idx, rfl⟩

/-! ### From graphs to trees

Each node's public view is built by well-founded recursion over the plan; its
full substitution has an entry for every dependency, each carrying that
dependency's public view. Everything such a view makes visible is in the
node's scope, so the node being OK makes it coherent. -/

theorem PubView.s_of_eq {idx : Index N} {σ : PubView idx.Ver} {s g} (h : σ = .mk s g) : σ.s = s := by
  subst h; rfl

theorem PubView.get_of_eq {idx : Index N} {σ : PubView idx.Ver} {s g} (h : σ = .mk s g) {n : N}
    {w : idx.Ver n} (h' : σ.s.lookup n = some w) : ∃ h'', σ.get n w h' = g n w h'' := by
  subst h; exact ⟨h', rfl⟩

namespace Plan

variable {idx} (P : Plan idx)

/-- Whether `j`'s release declares `n` publicly. -/
def isPub (j : P.Node) (n : N) : Bool :=
  match (P.pkg j).deps.lookup n with
  | some d => d.vis == .pub
  | none => false

theorem mem_of_isPub {j : P.Node} {n : N} (h : P.isPub j n = true) : n ∈ (P.pkg j).deps := by
  unfold isPub at h; split at h <;> simp_all

theorem isPub_iff {j : P.Node} {n : N} :
    P.isPub j n = true ↔ ∃ d, (P.pkg j).deps.lookup n = some d ∧ d.vis = .pub := by
  unfold isPub; split <;> simp_all

theorem isSome_of_isPub {j : P.Node} {n : N} (h : P.isPub j n = true) :
    ((P.pkg j).deps.lookup n).isSome = true := (FinMap.mem_iff _ _).1 (P.mem_of_isPub h)

theorem mem_of_isSome {j : P.Node} {n : N} (h : ((P.pkg j).deps.lookup n).isSome = true) :
    n ∈ (P.pkg j).deps := (FinMap.mem_iff _ _).2 h

/-- The versions `j` chose for the dependencies `K` selects. -/
def vers (j : P.Node) (K : N → Bool) (hK : ∀ n, K n = true → n ∈ (P.pkg j).deps) :
    FinMap idx.Ver where
  get n := if h : K n = true then some (P.ver j n (hK n h)) else none
  dom := (P.pkg j).deps.dom.filter (K ·)
  mem_dom n := by
    by_cases h : K n = true
    · have := (FinMap.mem_iff _ _).1 (hK n h)
      simp [h, Finset.mem_filter, ← (P.pkg j).deps.mem_dom n, FinMap.lookup] at this ⊢
      exact this
    · simp [h]

theorem vers_lookup {j : P.Node} {K hK} {n : N} {w : idx.Ver n} :
    (P.vers j K hK).lookup n = some w ↔ ∃ h : K n = true, P.ver j n (hK n h) = w := by
  simp only [vers, FinMap.lookup]
  split <;> simp_all

/-- The public view of a node. -/
noncomputable def pubV : P.Node → PubView idx.Ver :=
  P.wf.fix fun j rec => .mk (P.vers j (P.isPub j) fun _ => P.mem_of_isPub)
    fun n _ h => rec (P.edge j n (P.mem_of_isPub (P.vers_lookup.1 h).1)) ⟨n, _, rfl⟩

theorem pubV_eq (j : P.Node) : P.pubV j = .mk (P.vers j (P.isPub j) fun _ => P.mem_of_isPub)
    fun n _ h => P.pubV (P.edge j n (P.mem_of_isPub (P.vers_lookup.1 h).1)) :=
  WellFounded.fix_eq _ _ _

/-- The full substitution of a node: every dependency, with its public view. -/
noncomputable def fullV (j : P.Node) : PubView idx.Ver :=
  .mk (P.vers j (fun n => ((P.pkg j).deps.lookup n).isSome) fun _ => P.mem_of_isSome)
    fun n _ h => P.pubV (P.edge j n (P.mem_of_isSome (P.vers_lookup.1 h).1))

theorem Shadow.trans {a b c : P.Node} (h₁ : P.Shadow a b) (h₂ : P.Shadow b c) :
    P.Shadow a c := by
  induction h₂ with
  | refl => exact h₁
  | step _ hl hp ih => exact .step ih hl hp

theorem Shadow.edge {j : P.Node} {n : N} (h : P.isPub j n = true) :
    P.Shadow j (P.edge j n (P.mem_of_isPub h)) := by
  unfold isPub at h
  split at h
  · exact .step (.refl j) (by assumption) (by simpa using h)
  · simp at h

/-- Whatever a node's public view makes visible is in its shadow. -/
theorem reach_pubV {e : Entry idx.Ver} {x : Σ n, idx.Ver n} (hx : EReach e x) :
    ∀ k, e.view = P.pubV k → (⟨e.name, e.ver⟩ : Σ n, idx.Ver n) = P.lab k →
      ∃ k', P.Shadow k k' ∧ P.lab k' = x := by
  induction hx with
  | self => intro k _ hl; exact ⟨k, .refl k, hl.symm⟩
  | @under e n w h x _ ih =>
    intro k hv _
    have hs := PubView.s_of_eq (hv.trans (P.pubV_eq k))
    obtain ⟨hpub, hw⟩ := P.vers_lookup.1 (hs ▸ h)
    obtain ⟨_, hg⟩ := PubView.get_of_eq (hv.trans (P.pubV_eq k)) h
    obtain ⟨k', hk, hl⟩ := ih (P.edge k n (P.mem_of_isPub hpub)) hg
      (by rw [P.edge_lab, hw]; rfl)
    exact ⟨k', (Shadow.edge P hpub).trans P hk, hl⟩

theorem sees_fullV {j : P.Node} {x : Σ n, idx.Ver n} (hx : (P.fullV j).Sees x) :
    ∃ k, P.Scope j k ∧ P.lab k = x := by
  obtain ⟨n, w, h, hx⟩ := hx
  obtain ⟨hm, hw⟩ := P.vers_lookup.1 h
  obtain ⟨k, hk, hl⟩ := P.reach_pubV hx _ rfl (by rw [P.edge_lab, hw]; rfl)
  exact ⟨k, ⟨n, _, hk⟩, hl⟩

theorem sees_pubV {j : P.Node} {x : Σ n, idx.Ver n} (hx : (P.pubV j).Sees x) :
    ∃ k, P.Scope j k ∧ P.lab k = x := by
  obtain ⟨n, w, h, hx⟩ := hx
  have hs := PubView.s_of_eq (P.pubV_eq j)
  obtain ⟨hpub, hw⟩ := P.vers_lookup.1 (hs ▸ h)
  obtain ⟨_, hg⟩ := PubView.get_of_eq (P.pubV_eq j) h
  obtain ⟨k, hk, hl⟩ := P.reach_pubV hx _ hg (by rw [P.edge_lab, hw]; rfl)
  exact ⟨k, ⟨n, _, hk⟩, hl⟩

theorem coherent_of_scope {j : P.Node} (hj : P.NodeOk j) {σ : PubView idx.Ver}
    (hσ : ∀ x, σ.Sees x → ∃ k, P.Scope j k ∧ P.lab k = x) : Coherent σ := by
  classical
  refine coherent_iff_chart.2 fun n => PubView.chart_ne_top.2 fun w w' hw hw' => ?_
  obtain ⟨k, hk, hl⟩ := hσ _ hw
  obtain ⟨k', hk', hl'⟩ := hσ _ hw'
  have := hl.symm.trans ((hj.coh k k' hk hk' (by rw [hl, hl'])).trans hl')
  exact eq_of_heq (Sigma.mk.inj this).2

variable {P} (hok : ∀ i, P.NodeOk i)

/-- A node's public view, with its coherence. -/
noncomputable def pubS (j : P.Node) : CoherentSubstitution idx.Ver :=
  ⟨P.pubV j, P.coherent_of_scope (hok j) fun _ => P.sees_pubV⟩

/-- A node's full substitution, with its coherence. -/
noncomputable def fullS (j : P.Node) : CoherentSubstitution idx.Ver :=
  ⟨P.fullV j, P.coherent_of_scope (hok j) fun _ => P.sees_fullV⟩

theorem fullS_keys (j : P.Node) : ∀ n, n ∈ (P.pkg j).deps ↔ n ∈ (fullS hok j).s := by
  intro n
  simp only [FinMap.mem_iff, fullS, fullV, CoherentSubstitution.s, PubView.s_mk, vers,
    FinMap.lookup]
  split <;> simp_all

theorem fullS_sat (j : P.Node) : ∀ n w d, (fullS hok j).s.lookup n = some w →
    (P.pkg j).deps.lookup n = some d → d.bound w := by
  intro n w d h hd
  obtain ⟨_, rfl⟩ := P.vers_lookup.1 h
  exact (hok j).sat n _ d hd

theorem fullS_pub (j : P.Node) : ∀ n w, (pubS hok j).s.lookup n = some w ↔
    (fullS hok j).s.lookup n = some w ∧ ∃ d, (P.pkg j).deps.lookup n = some d ∧ d.vis = .pub := by
  intro n w
  change (P.pubV j).s.lookup n = some w ↔ (P.fullV j).s.lookup n = some w ∧ _
  rw [PubView.s_of_eq (P.pubV_eq j)]
  simp only [fullV, PubView.s_mk, vers_lookup]
  constructor
  · rintro ⟨hp, hw⟩
    exact ⟨⟨P.isSome_of_isPub hp, hw⟩, P.isPub_iff.1 hp⟩
  · rintro ⟨⟨_, hw⟩, hd⟩
    exact ⟨P.isPub_iff.2 hd, hw⟩

theorem fullS_pubEq (j : P.Node) : ∀ n w h h', (pubS hok j).get n w h = (fullS hok j).get n w h' := by
  intro n w h h'
  obtain ⟨_, hg⟩ := PubView.get_of_eq (P.pubV_eq j) h
  unfold CoherentSubstitution.get
  congr 1

/-- Each node's instantiation, by well-founded recursion over the plan. -/
noncomputable def inst : ∀ j, Instantiation (P.pkg j) (pubS hok j) :=
  P.wf.fix fun j rec => .mk (fullS hok j) (fullS_keys hok j) (fullS_sat hok j)
    (fullS_pub hok j) (fullS_pubEq hok j)
    (fun n _ h => P.pkg (P.edge j n (P.mem_of_isSome (P.vers_lookup.1 h).1)))
    (fun n _ _ => rec _ ⟨n, _, rfl⟩)

theorem inst_matches (j : P.Node) : Matches idx (inst hok j) := by
  induction j using P.wf.induction with
  | _ j ih =>
  unfold inst
  rw [WellFounded.fix_eq]
  refine .mk (fun n w h => ?_) (fun n w h => ih _ ⟨n, _, rfl⟩)
  have h' : (P.vers j _ fun _ => P.mem_of_isSome).lookup n = some w := h
  obtain ⟨_, rfl⟩ := P.vers_lookup.1 h'
  simp only [Instantiation.pkg, Plan.pkg]
  rw [P.edge_lab]

end Plan

theorem derives_of_graph {p : N} {v : idx.Ver p} (h : GraphDerives idx p v) :
    Derives idx p v := by
  obtain ⟨P, r, hok, hr⟩ := h
  have : Derives idx (P.lab r).1 (P.lab r).2 :=
    ⟨Plan.pubS hok r, Plan.inst hok r, Plan.inst_matches hok r⟩
  rwa [hr] at this

/-- The tree and graph readings of derivability agree. -/
theorem derives_iff_graph {p : N} {v : idx.Ver p} :
    Derives idx p v ↔ GraphDerives idx p v :=
  ⟨graph_of_derives idx, derives_of_graph idx⟩

end PrivDeps
