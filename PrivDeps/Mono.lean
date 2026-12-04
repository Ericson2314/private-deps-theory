import PrivDeps.Index

/-!
# Monotonicity

Derivability respects the syntactic order on models (`Index.Le`): more packages, more
releases, fewer dependencies, laxer bounds and private-instead-of-public never
invalidate a solution.

The proof rebuilds an instantiation in the bigger model: each substitution is
kept, its versions sent along the embedding, and the entries for dependencies
that are no longer declared (or no longer public) dropped. Coherence carries
over by `coherent_mono`.
-/

namespace PrivDeps

variable {N : Type} {V W : N → Type}

/-! ### Mapping and restricting a view -/

namespace PubView

variable (σ : PubView V) (f : ∀ n, V n → W n) (K : N → Bool)

/-- The versions of `σ` sent along `f`, keeping only the names `K` selects. -/
def mapVers : FinMap W :=
  ⟨fun n => if K n then (σ.s.lookup n).map (f n) else none, by
    obtain ⟨s, hs⟩ := σ.s.2
    refine ⟨s.filter (K ·), fun n => ?_⟩
    simp only [Finset.mem_filter, ← hs n, FinMap.lookup]
    split <;> simp [*]⟩

variable {σ f K}

theorem mapVers_lookup {n : N} {w' : W n} :
    (σ.mapVers f K).lookup n = some w' ↔
      K n ∧ ∃ w, σ.s.lookup n = some w ∧ f n w = w' := by
  simp only [mapVers, FinMap.lookup]
  split <;> simp [*]

/-- The version an entry of `σ.mapVers f K` came from. -/
def preVer {n : N} {w' : W n} (h : (σ.mapVers f K).lookup n = some w') : V n :=
  (σ.s.lookup n).get (by obtain ⟨-, w, hw, -⟩ := mapVers_lookup.1 h; simp [hw])

theorem preVer_spec {n : N} {w' : W n} (h : (σ.mapVers f K).lookup n = some w') :
    σ.s.lookup n = some (preVer h) ∧ f n (preVer h) = w' := by
  obtain ⟨-, w, hw, rfl⟩ := mapVers_lookup.1 h
  simp [preVer, hw]

variable (f K)

/-- `σ` with versions sent along `f`, restricted to the names `K` selects, and
each remaining entry's view replaced by `Q`'s. -/
def mapView (Q : ∀ n w, σ.s.lookup n = some w → PubView W) : PubView W :=
  .mk (σ.mapVers f K) fun _ _ h => Q _ _ (preVer_spec h).1

variable {f K}

theorem mapView_le {Q : ∀ n w, σ.s.lookup n = some w → PubView W}
    (hQ : ∀ n w h, (Q n w h).Le f (σ.get n w h)) : (σ.mapView f K Q).Le f σ := by
  refine .mk (fun n w' h => ?_) (fun n w w' h h' => ?_)
  · obtain ⟨-, w, hw, rfl⟩ := mapVers_lookup.1 h
    exact ⟨w, hw, rfl⟩
  · obtain ⟨h₁, -⟩ := preVer_spec h'
    have : preVer h' = w := Option.some.inj (h₁.symm.trans h)
    subst this
    exact hQ _ _ _

end PubView

/-! ### Transport along the syntactic order -/

variable {idx idx' : Index N} (hle : idx ≤ idx')

/-- The version embedding of `idx ≤ idx'`. -/
abbrev Index.Le.emb : ∀ n, idx.Ver n → idx'.Ver n := fun n => Fin.castLE (hle.length n)

include hle in
theorem transport {c : ConcretePackage idx.Ver} {q : CoherentSubstitution idx.Ver}
    {i : Instantiation c q} (hm : Matches idx i) :
    ∀ c' : ConcretePackage idx'.Ver, c ≤ c'.comap hle.emb →
      ∃ (q' : CoherentSubstitution idx'.Ver) (i' : Instantiation c' q'),
        Matches idx' i' ∧ q'.view.Le hle.emb q.view := by
  induction hm with
  | @mk c q i pkg _ ih =>
  intro c' hc
  set f := hle.emb
  set σ := i.subst
  -- the children, rebuilt in the bigger model
  choose Q I hM hL using fun n w (hw : σ.s.lookup n = some w) =>
    ih n w hw (idx'.deps n (f n w)) (pkg n w hw ▸ hle.deps n w)
  let Qv : ∀ n w, σ.view.s.lookup n = some w → PubView idx'.Ver :=
    fun n w h => (Q n w h).view
  have hQ : ∀ n w h, (Qv n w h).Le f (σ.view.get n w h) := fun n w h => hL n w h
  -- keep the dependencies `c'` declares, and of those the public ones
  let Kall : N → Bool := fun n => (c'.deps.lookup n).isSome
  let Kpub : N → Bool := fun n => match c'.deps.lookup n with
    | some d => d.vis == .pub
    | none   => false
  let σ' : CoherentSubstitution idx'.Ver :=
    ⟨σ.view.mapView f Kall Qv, coherent_mono σ.coherent (PubView.mapView_le hQ)⟩
  let q' : CoherentSubstitution idx'.Ver :=
    ⟨σ.view.mapView f Kpub Qv, coherent_mono σ.coherent (PubView.mapView_le hQ)⟩
  have hwidth : ∀ n, n ∈ c'.deps → n ∈ c.deps := fun n hn =>
    hc.width n (by simpa [ConcretePackage.comap] using hn)
  have hdepth : ∀ n d d', c.deps.lookup n = some d → c'.deps.lookup n = some d' →
      d ≤ d'.comap f :=
    fun n d d' hd hd' => hc.depth n d (d'.comap f) hd
      (by simp [ConcretePackage.comap, hd'])
  refine ⟨q', .mk σ' ?keys ?sat ?pub ?pubEq
    (fun n _ h => idx'.deps n (f n (PubView.preVer h)))
    (fun n _ h => I n _ (PubView.preVer_spec h).1), ?mtch, ?le⟩
  case keys =>
    intro n
    simp only [FinMap.mem_iff, Option.isSome_iff_exists]
    constructor
    · rintro ⟨d', hd'⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((i.keys n).1 (hwidth n (by simp [hd'])))
      exact ⟨f n w, PubView.mapVers_lookup.2 ⟨by simp [Kall, hd'], w, hw, rfl⟩⟩
    · rintro ⟨w', h⟩
      obtain ⟨hk, -⟩ := PubView.mapVers_lookup.1 h
      simpa [Kall, Option.isSome_iff_exists] using hk
  case sat =>
    intro n w' d' h hd'
    obtain ⟨-, w, hw, rfl⟩ := PubView.mapVers_lookup.1 h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((FinMap.mem_iff _ _).1
      (hwidth n (by simp [hd'])))
    exact (hdepth n d d' hd hd').bound w (i.sat n w d hw hd)
  case pub =>
    intro n w'
    change (σ.view.mapVers f Kpub).lookup n = some w' ↔
      (σ.view.mapVers f Kall).lookup n = some w' ∧ _
    rw [PubView.mapVers_lookup, PubView.mapVers_lookup]
    simp only [Kpub, Kall]
    cases c'.deps.lookup n <;> simp [and_comm]
  case pubEq => intro n w h h'; rfl
  case mtch =>
    refine .mk (fun n w h => ?_) (fun n w h => hM n _ _)
    exact congrArg _ (PubView.preVer_spec h).2
  case le =>
    refine .mk (fun n w' h => ?_) (fun n w w' h h' => ?_)
    · obtain ⟨hk, w, hw, rfl⟩ := PubView.mapVers_lookup.1 h
      obtain ⟨d', hd', hv'⟩ : ∃ d', c'.deps.lookup n = some d' ∧ d'.vis = .pub := by
        simp only [Kpub] at hk; split at hk <;> simp_all
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((FinMap.mem_iff _ _).1
        (hwidth n (by simp [hd'])))
      exact ⟨w, (i.pub n w).2 ⟨hw, d, hd, (hdepth n d d' hd hd').vis hv'⟩, rfl⟩
    · obtain ⟨hσ, -⟩ := ((i.pub n w).1 h)
      obtain ⟨h₁, -⟩ := PubView.preVer_spec h'
      have : PubView.preVer h' = w := Option.some.inj (h₁.symm.trans hσ)
      change (Qv n _ _).Le f (q.get n w h).view
      rw [i.pubEq n w h hσ]
      subst this
      exact hQ _ _ _

/-- Derivability respects the syntactic order: more packages, more releases,
fewer dependencies, laxer bounds and private-instead-of-public never invalidate
a solution. -/
theorem Derives.mono {p : N} {v : idx.Ver p} :
    Derives idx p v → Derives idx' p (hle.emb p v) := by
  rintro ⟨q, i, hm⟩
  obtain ⟨q', i', hm', -⟩ := transport hle hm _ (hle.deps p v)
  exact ⟨q', i', hm'⟩

include hle in
theorem Valid.mono {root : N} : Valid idx root → Valid idx' root :=
  fun ⟨_, hv⟩ => ⟨_, hv.mono hle⟩


/-! ### The semantic order: entailment

The semantic counterpart of the syntactic order: compare indices by what they
derive. Versions of different indices have different types, so the comparison
is along a correspondence of versions. -/

/-- `idx` entails `idx'` along `e`: every judgement `⊢ p <- v` derivable in `idx`
is derivable in `idx'`. -/
def Index.Entails (idx idx' : Index N) (e : ∀ n, idx.Ver n → idx'.Ver n) : Prop :=
  ∀ p v, Derives idx p v → Derives idx' p (e p v)

/-- `idx` and `idx'` are entailment-equivalent along `e`: they derive the same
judgements, versions matched up by `e`. -/
def Index.EntailEquiv (idx idx' : Index N) (e : ∀ n, idx.Ver n ≃ idx'.Ver n) : Prop :=
  ∀ p v, Derives idx p v ↔ Derives idx' p (e p v)

/-- The syntactic order is sound for the semantic order. -/
theorem Index.Le.entails : idx.Entails idx' hle.emb :=
  fun _ _ => Derives.mono hle

end PrivDeps
