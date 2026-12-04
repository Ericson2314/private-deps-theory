import PrivDeps.Model.GraphEquiv

/-!
# Equivariance

Names and versions are only ever compared for equality, so renaming packages
and permuting each package's versions changes nothing: `derives_iso`.

The proof relabels graph plans (`Plan.map`) and goes back to trees with
`derives_iff_graph`.
-/

namespace PrivDeps

variable {N N' : Type}

/-- `d` and `d'` correspond along `f`: the same bound, read through `f`, and the
same visibility. -/
def Dependency.Rel {V : N → Type} {V' : N' → Type} {n : N} {n' : N'} (f : V n → V' n')
    (d : Dependency V n) (d' : Dependency V' n') : Prop :=
  (∀ w, d.bound w ↔ d'.bound (f w)) ∧ d.vis = d'.vis

/-- An isomorphism of indices: names renamed along `name`, each package's
versions permuted along `ver`, and every release declaring corresponding
dependencies. -/
structure Index.Iso (idx : Index N) (idx' : Index N') where
  name : N ≃ N'
  ver  : ∀ n, idx.Ver n ≃ idx'.Ver (name n)
  deps : ∀ p v n, Option.Rel (Dependency.Rel (ver n))
    ((idx.deps p v).deps.lookup n) ((idx'.deps (name p) (ver p v)).deps.lookup (name n))

theorem _root_.Option.Rel.some_right {α β : Type} {r : α → β → Prop} {a : Option α} {b : β}
    (h : Option.Rel r a (some b)) : ∃ x, a = some x ∧ r x b := by
  cases h; exact ⟨_, rfl, ‹_›⟩

theorem _root_.Option.Rel.some_left {α β : Type} {r : α → β → Prop} {a : α} {b : Option β}
    (h : Option.Rel r (some a) b) : ∃ y, b = some y ∧ r a y := by
  cases h; exact ⟨_, rfl, ‹_›⟩

theorem _root_.Option.Rel.isSome_iff {α β : Type} {r : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel r a b) : a.isSome = b.isSome := by
  cases h <;> rfl

namespace Index.Iso

variable {idx : Index N} {idx' : Index N'} (e : idx.Iso idx')

/-- Send a version of `m` to one of `n'`, given that `m` is renamed to `n'`. -/
def tr {n' : N'} (m : N) (hm : e.name m = n') (x : idx.Ver m) : idx'.Ver n' :=
  hm ▸ e.ver m x

theorem sigma_tr {n' : N'} (m : N) (hm : e.name m = n') (x : idx.Ver m) :
    (⟨n', e.tr m hm x⟩ : Σ n, idx'.Ver n) = ⟨e.name m, e.ver m x⟩ := by
  subst hm; rfl

theorem rel_at (p : N) (v : idx.Ver p) {n' : N'} (m : N) (hm : e.name m = n') :
    Option.Rel (Dependency.Rel (e.tr m hm))
      ((idx.deps p v).deps.lookup m) ((idx'.deps (e.name p) (e.ver p v)).deps.lookup n') := by
  subst hm; exact e.deps p v m

theorem mem_iff (p : N) (v : idx.Ver p) {n' : N'} (m : N) (hm : e.name m = n') :
    m ∈ (idx.deps p v).deps ↔ n' ∈ (idx'.deps (e.name p) (e.ver p v)).deps := by
  simp only [FinMap.mem_iff, (e.rel_at p v m hm).isSome_iff]


/-- A version of `a` read back as one of `e.name.symm a`. -/
def back (a : N') (x : idx'.Ver a) : idx.Ver (e.name.symm a) :=
  (e.ver _).symm (cast (congrArg idx'.Ver (e.name.apply_symm_apply a)).symm x)

omit e in
theorem deps_cast {a b : N'} (hb : b = a) (h : idx'.Ver a = idx'.Ver b) (x : idx'.Ver a) :
    idx'.deps b (cast h x) = idx'.deps a x := by
  subst hb; rfl

theorem deps_back (a : N') (x : idx'.Ver a) :
    idx'.deps (e.name (e.name.symm a)) (e.ver _ (e.back a x)) = idx'.deps a x := by
  simp only [back, Equiv.apply_symm_apply]
  exact deps_cast (e.name.apply_symm_apply a) _ x

theorem sigma_cast {m q : N} (hq : q = m) (h : idx'.Ver (e.name m) = idx'.Ver (e.name q))
    (y : idx'.Ver (e.name m)) :
    (⟨q, (e.ver q).symm (cast h y)⟩ : Σ n, idx.Ver n) = ⟨m, (e.ver m).symm y⟩ := by
  subst hq; rfl

theorem sigma_back (m : N) (y : idx'.Ver (e.name m)) :
    (⟨e.name.symm (e.name m), e.back _ y⟩ : Σ n, idx.Ver n) = ⟨m, (e.ver m).symm y⟩ :=
  e.sigma_cast (e.name.symm_apply_apply m) _ y

end Index.Iso

variable {idx : Index N} {idx' : Index N'} (e : idx.Iso idx')

namespace Plan

variable (P : Plan idx)

/-- A plan relabelled along an isomorphism of indices: the same nodes, with
names and versions renamed. -/
def map : Plan idx' where
  Node := P.Node
  lab i := ⟨e.name (P.lab i).1, e.ver _ (P.lab i).2⟩
  edge i n' h := P.edge i (e.name.symm n') ((e.mem_iff _ _ _ (e.name.apply_symm_apply n')).2 h)
  ver i n' h := e.tr _ (e.name.apply_symm_apply n')
    (P.ver i _ ((e.mem_iff _ _ _ (e.name.apply_symm_apply n')).2 h))
  edge_lab i _ _ :=
    (congrArg (fun x : Σ n, idx.Ver n => (⟨e.name x.1, e.ver _ x.2⟩ : Σ n, idx'.Ver n))
      (P.edge_lab i _ _)).trans (e.sigma_tr _ _ _).symm
  wf := Subrelation.wf (fun ⟨_, _, hy⟩ => ⟨_, _, hy⟩) P.wf

theorem shadow_map {d j : P.Node} (hs : (P.map e).Shadow d j) : P.Shadow d j := by
  refine Plan.Shadow.rec (P := P.map e) (motive := fun j _ => P.Shadow d j)
    (Plan.Shadow.refl d) (fun {j n' h dep'} _ hl hp ih => ?_) hs
  have hr := e.rel_at (P.lab j).1 (P.lab j).2 (e.name.symm n') (e.name.apply_symm_apply n')
  change Option.Rel _ _ ((P.map e).pkg j |>.deps.lookup n') at hr
  rw [hl] at hr
  obtain ⟨d', hd, hrel⟩ := hr.some_right
  exact .step ih hd (hrel.2.trans hp)

theorem ok_map (hok : ∀ i, P.NodeOk i) (i : P.Node) : (P.map e).NodeOk i where
  sat n' h d' hd' := by
    have hr := e.rel_at (P.lab i).1 (P.lab i).2 (e.name.symm n') (e.name.apply_symm_apply n')
    change Option.Rel _ _ ((P.map e).pkg i |>.deps.lookup n') at hr
    rw [hd'] at hr
    obtain ⟨d, hd, hrel⟩ := hr.some_right
    exact (hrel.1 _).1 ((hok i).sat _ _ _ hd)
  coh j k hj hk hn := by
    obtain ⟨n', h, hj⟩ := hj
    obtain ⟨m', h', hk⟩ := hk
    have := (hok i).coh j k ⟨_, _, P.shadow_map e hj⟩ ⟨_, _, P.shadow_map e hk⟩
      (e.name.injective hn)
    change (⟨e.name (P.lab j).1, e.ver _ (P.lab j).2⟩ : Σ n, idx'.Ver n) =
      ⟨e.name (P.lab k).1, e.ver _ (P.lab k).2⟩
    rw [this]

end Plan

theorem graphDerives_map {p : N} {v : idx.Ver p} (h : GraphDerives idx p v) :
    GraphDerives idx' (e.name p) (e.ver p v) := by
  obtain ⟨P, r, hok, hr⟩ := h
  refine ⟨P.map e, r, P.ok_map e hok, ?_⟩
  change (⟨e.name (P.lab r).1, e.ver _ (P.lab r).2⟩ : Σ n, idx'.Ver n) = _
  rw [hr]

theorem derives_map {p : N} {v : idx.Ver p} (h : Derives idx p v) :
    Derives idx' (e.name p) (e.ver p v) :=
  (derives_iff_graph idx').2 (graphDerives_map e ((derives_iff_graph idx).1 h))


namespace Plan

variable (Q : Plan idx')

theorem rel_unmap (i : Q.Node) (m : N) :
    Option.Rel (Dependency.Rel (e.ver m))
      ((idx.deps (e.name.symm (Q.lab i).1) (e.back _ (Q.lab i).2)).deps.lookup m)
      ((Q.pkg i).deps.lookup (e.name m)) := by
  have := e.rel_at (e.name.symm (Q.lab i).1) (e.back _ (Q.lab i).2) m rfl
  rwa [e.deps_back] at this

theorem mem_unmap (i : Q.Node) (m : N)
    (h : m ∈ (idx.deps (e.name.symm (Q.lab i).1) (e.back _ (Q.lab i).2)).deps) :
    e.name m ∈ (Q.pkg i).deps := by
  simp only [FinMap.mem_iff] at h ⊢
  rwa [← (Q.rel_unmap e i m).isSome_iff]

/-- A plan over `idx'` relabelled back along an isomorphism `idx ≅ idx'`. -/
def unmap : Plan idx where
  Node := Q.Node
  lab i := ⟨e.name.symm (Q.lab i).1, e.back _ (Q.lab i).2⟩
  edge i m h := Q.edge i (e.name m) (Q.mem_unmap e i m h)
  ver i m h := (e.ver m).symm (Q.ver i (e.name m) (Q.mem_unmap e i m h))
  edge_lab i _ _ :=
    (congrArg (fun y : Σ n, idx'.Ver n => (⟨e.name.symm y.1, e.back _ y.2⟩ : Σ n, idx.Ver n))
      (Q.edge_lab i _ _)).trans (e.sigma_back _ _)
  wf := Subrelation.wf (fun ⟨_, _, hy⟩ => ⟨_, _, hy⟩) Q.wf

theorem shadow_unmap {d j : Q.Node} (hs : (Q.unmap e).Shadow d j) : Q.Shadow d j := by
  refine Plan.Shadow.rec (P := Q.unmap e) (motive := fun j _ => Q.Shadow d j)
    (Plan.Shadow.refl d) (fun {j m h dep} _ hl hp ih => ?_) hs
  have hr := Q.rel_unmap e j m
  change (idx.deps (e.name.symm (Q.lab j).1) (e.back _ (Q.lab j).2)).deps.lookup m = some dep at hl
  rw [hl] at hr
  obtain ⟨d', hd', hrel⟩ := hr.some_left
  exact .step ih hd' (hrel.2.symm.trans hp)

theorem ok_unmap (hok : ∀ i, Q.NodeOk i) (i : Q.Node) : (Q.unmap e).NodeOk i where
  sat m h d hd := by
    have hr := Q.rel_unmap e i m
    change (idx.deps (e.name.symm (Q.lab i).1) (e.back _ (Q.lab i).2)).deps.lookup m = some d at hd
    rw [hd] at hr
    obtain ⟨d', hd', hrel⟩ := hr.some_left
    refine (hrel.1 _).2 ?_
    change d'.bound (e.ver m ((e.ver m).symm _))
    rw [Equiv.apply_symm_apply]
    exact (hok i).sat _ _ _ hd'
  coh j k hj hk hn := by
    obtain ⟨m, h, hj⟩ := hj
    obtain ⟨m', h', hk⟩ := hk
    have := (hok i).coh j k ⟨_, _, Q.shadow_unmap e hj⟩ ⟨_, _, Q.shadow_unmap e hk⟩
      (e.name.symm.injective hn)
    change (⟨e.name.symm (Q.lab j).1, e.back _ (Q.lab j).2⟩ : Σ n, idx.Ver n) =
      ⟨e.name.symm (Q.lab k).1, e.back _ (Q.lab k).2⟩
    rw [this]

end Plan

theorem graphDerives_unmap {p : N} {v : idx.Ver p}
    (h : GraphDerives idx' (e.name p) (e.ver p v)) : GraphDerives idx p v := by
  obtain ⟨Q, r, hok, hr⟩ := h
  refine ⟨Q.unmap e, r, Q.ok_unmap e hok, ?_⟩
  change (⟨e.name.symm (Q.lab r).1, e.back _ (Q.lab r).2⟩ : Σ n, idx.Ver n) = _
  rw [hr, e.sigma_back, Equiv.symm_apply_apply]

/-- Renaming packages and permuting versions changes nothing: derivability is
invariant under isomorphisms of indices. -/
theorem derives_iso {p : N} {v : idx.Ver p} :
    Derives idx p v ↔ Derives idx' (e.name p) (e.ver p v) :=
  ⟨derives_map e, fun h => (derives_iff_graph idx).2
    (graphDerives_unmap e ((derives_iff_graph idx').1 h))⟩

end PrivDeps
