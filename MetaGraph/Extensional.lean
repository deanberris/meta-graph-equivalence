import MetaGraph.IsoBisim

/-!
# On extensional graphs, bisimilarity is isomorphism (issue #35)

The question this repository grew out of comes from compilers: are two
instruction DAGs equivalent under `E`, where instructions can be equivalent
without being identical? Relaxing to `E` gives a check that is linear in the
edges (bisimilarity on DAGs is computable in `O(n + m)` by rank; cited, not
formalised: Dovier, Piazza and Policriti 2004). That check decides equal
*unfoldings*; isomorphism also needs the sharing to agree, i.e. a bijection
(`iso_iff_bisim_bijectiveRel`).

This file shows when the bijection comes for free. Call a labelled graph
**extensional** when no two distinct nodes are bisimilar under its own
labels: in compiler terms, common subexpressions have been merged (CSE / GVN
has run to a fixpoint). Then:

* `bisimilar_functional`, `bisimilar_injective`: bisimilarity between two
  extensional graphs relates each node to at most one partner on either side;
* `iso_iff_roots_bisimilar`: if every node of `G` is reachable from the roots
  `rs`, then `G ≅ H` (respecting labels) iff the roots have bisimilar partners
  `ss` in `H` from which every node of `H` is reachable;
* `iso_iff_root_bisimilar`: the single-root case;
* `gvn_extensional`, `gvn_iso_iff_root_bisimilar` (#37): the quotient by
  bisimilarity (the GVN normal form) is extensional and bisimilar to the
  graph, so two rooted graphs have isomorphic normal forms iff their roots
  are bisimilar, with no assumption on the input.

Neither acyclicity nor finiteness is needed for correctness; acyclicity only
gives the linear-time bound. Along the way: `IsBisim.symm` and `IsBisim.comp`
(converse and composition of bisimulations), and `Bisimilar.symm`,
`Bisimilar.trans` under label relations.
-/

namespace MetaGraph

variable {U V W : Type*} {F : Digraph U} {G : Digraph V} {H : Digraph W}

/-! ## Converse and composition -/

/-- The converse of a bisimulation is a bisimulation of the converse `E`. -/
theorem IsBisim.symm {E : V → W → Prop} {R : V → W → Prop} (h : IsBisim G H E R) :
    IsBisim H G (fun b a => E a b) (fun b a => R a b) where
  sub b a hab := h.sub a b hab
  forth b a hab b' hb' := h.back a b hab b' hb'
  back b a hab a' ha' := h.forth a b hab a' ha'

/-- The composite of two bisimulations is a bisimulation of the composite `E`. -/
theorem IsBisim.comp {E : U → V → Prop} {E' : V → W → Prop} {R : U → V → Prop}
    {S : V → W → Prop} (h : IsBisim F G E R) (h' : IsBisim G H E' S) :
    IsBisim F H (fun a c => ∃ b, E a b ∧ E' b c) (fun a c => ∃ b, R a b ∧ S b c) where
  sub a c := fun ⟨b, hab, hbc⟩ => ⟨b, h.sub a b hab, h'.sub b c hbc⟩
  forth a c := fun ⟨b, hab, hbc⟩ a' ha' =>
    let ⟨b', hb', hab'⟩ := h.forth a b hab a' ha'
    let ⟨c', hc', hbc'⟩ := h'.forth b c hbc b' hb'
    ⟨c', hc', b', hab', hbc'⟩
  back a c := fun ⟨b, hab, hbc⟩ c' hc' =>
    let ⟨b', hb', hbc'⟩ := h'.back b c hbc c' hc'
    let ⟨a', ha', hab'⟩ := h.back a b hab b' hb'
    ⟨a', ha', b', hab', hbc'⟩

theorem Bisimilar.symm {L : Type*} {κ₁ : V → L} {κ₂ : W → L} {a : V} {b : W}
    (h : Bisimilar G H (labelRel κ₁ κ₂) a b) : Bisimilar H G (labelRel κ₂ κ₁) b a := by
  obtain ⟨R, hR, hab⟩ := h
  exact ⟨_, hR.symm.mono fun _ _ e => e.symm, hab⟩

theorem Bisimilar.trans {L : Type*} {κ₀ : U → L} {κ₁ : V → L} {κ₂ : W → L} {a : U} {b : V}
    {c : W} (h : Bisimilar F G (labelRel κ₀ κ₁) a b) (h' : Bisimilar G H (labelRel κ₁ κ₂) b c) :
    Bisimilar F H (labelRel κ₀ κ₂) a c := by
  obtain ⟨R, hR, hab⟩ := h
  obtain ⟨S, hS, hbc⟩ := h'
  exact ⟨_, (hR.comp hS).mono fun _ _ ⟨_, e, e'⟩ => e.trans e', b, hab, hbc⟩

/-! ## Extensional graphs -/

/-- A labelled graph is extensional when bisimilar nodes are equal: every
common subexpression has been merged. -/
def Extensional (G : Digraph V) {L : Type*} (κ : V → L) : Prop :=
  ∀ a a', Bisimilar G G (labelRel κ κ) a a' → a = a'

variable {L : Type*} {κ₁ : V → L} {κ₂ : W → L}

/-- Into an extensional graph, bisimilarity is a partial function. -/
theorem bisimilar_functional (hH : Extensional H κ₂) {a : V} {b b' : W}
    (h : Bisimilar G H (labelRel κ₁ κ₂) a b) (h' : Bisimilar G H (labelRel κ₁ κ₂) a b') :
    b = b' :=
  hH b b' (h.symm.trans h')

/-- From an extensional graph, bisimilarity is injective. -/
theorem bisimilar_injective (hG : Extensional G κ₁) {a a' : V} {b : W}
    (h : Bisimilar G H (labelRel κ₁ κ₂) a b) (h' : Bisimilar G H (labelRel κ₁ κ₂) a' b) :
    a = a' :=
  hG a a' (h.trans h'.symm)

/-- Bisimilarity spreads along paths: a node reachable from `a` has a partner
reachable from any partner of `a`. -/
theorem exists_bisimilar_of_reach {E : V → W → Prop} {a v : V} {b : W}
    (hab : Bisimilar G H E a b) (hv : Relation.ReflTransGen G.Adj a v) :
    ∃ w, Bisimilar G H E v w := by
  induction hv with
  | refl => exact ⟨b, hab⟩
  | tail _ hxy ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨w', -, hw'⟩ := (isBisim_bisimilar G H E).forth _ _ hw _ hxy
    exact ⟨w', hw'⟩

theorem exists_bisimilar_of_reach_right {E : V → W → Prop} {a : V} {b w : W}
    (hab : Bisimilar G H E a b) (hw : Relation.ReflTransGen H.Adj b w) :
    ∃ v, Bisimilar G H E v w := by
  induction hw with
  | refl => exact ⟨a, hab⟩
  | tail _ hxy ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨v', -, hv'⟩ := (isBisim_bisimilar G H E).back _ _ hv _ hxy
    exact ⟨v', hv'⟩

/-- **Isomorphism of extensional graphs is bisimilarity of their roots.**
`G` and `H` are extensional, and every node of `G` is reachable from one of
the roots `rs`. Then `G ≅ H` respecting labels iff there are partners `ss`
of the roots, bisimilar to them, from which every node of `H` is reachable. -/
theorem iso_iff_roots_bisimilar {ι : Type*} (hG : Extensional G κ₁) (hH : Extensional H κ₂)
    (rs : ι → V) (hrs : ∀ v, ∃ i, Relation.ReflTransGen G.Adj (rs i) v) :
    Nonempty (Iso G H (labelRel κ₁ κ₂)) ↔
      ∃ ss : ι → W, (∀ i, Bisimilar G H (labelRel κ₁ κ₂) (rs i) (ss i)) ∧
        ∀ w, ∃ i, Relation.ReflTransGen H.Adj (ss i) w := by
  constructor
  · rintro ⟨f⟩
    refine ⟨fun i => f.toEquiv (rs i), fun i => f.bisimilar (rs i), fun w => ?_⟩
    obtain ⟨i, hi⟩ := hrs (f.toEquiv.symm w)
    refine ⟨i, ?_⟩
    have key : ∀ v, Relation.ReflTransGen G.Adj (rs i) v →
        Relation.ReflTransGen H.Adj (f.toEquiv (rs i)) (f.toEquiv v) := by
      intro v hv
      induction hv with
      | refl => exact .refl
      | tail _ hxy ih => exact ih.tail ((f.map_adj _ _).1 hxy)
    simpa using key _ hi
  · rintro ⟨ss, hss, hreach⟩
    rw [iso_iff_bisim_bijectiveRel]
    refine ⟨_, isBisim_bisimilar G H _, fun v => ?_, fun w => ?_⟩
    · obtain ⟨i, hi⟩ := hrs v
      obtain ⟨w, hw⟩ := exists_bisimilar_of_reach (hss i) hi
      exact ⟨w, hw, fun w' hw' => bisimilar_functional hH hw' hw⟩
    · obtain ⟨i, hi⟩ := hreach w
      obtain ⟨v, hv⟩ := exists_bisimilar_of_reach_right (hss i) hi
      exact ⟨v, hv, fun v' hv' => bisimilar_injective hG hv' hv⟩

/-- The single-root case: a rooted extensional graph is isomorphic to another
rooted extensional graph iff their roots are bisimilar. -/
theorem iso_iff_root_bisimilar (hG : Extensional G κ₁) (hH : Extensional H κ₂) (r : V) (s : W)
    (hr : ∀ v, Relation.ReflTransGen G.Adj r v) (hs : ∀ w, Relation.ReflTransGen H.Adj s w) :
    (∃ f : Iso G H (labelRel κ₁ κ₂), f.toEquiv r = s) ↔ Bisimilar G H (labelRel κ₁ κ₂) r s := by
  constructor
  · rintro ⟨f, rfl⟩
    exact f.bisimilar r
  · intro h
    obtain ⟨f⟩ := (iso_iff_roots_bisimilar (ι := Unit) hG hH (fun _ => r) (fun v => ⟨(), hr v⟩)).2
      ⟨fun _ => s, fun _ => h, fun w => ⟨(), hs w⟩⟩
    exact ⟨f, bisimilar_functional hH (f.bisimilar r) h⟩

/-! ## The GVN normal form: quotient by bisimilarity (issue #37) -/

section Quotient

variable (G) (κ : V → L)

/-- The identity is a bisimulation of a labelled graph with itself. -/
theorem bisimilar_refl (a : V) : Bisimilar G G (labelRel κ κ) a a :=
  ⟨fun x y => x = y, ⟨fun _ _ h => h ▸ rfl, fun _ _ h a' ha' => ⟨a', h ▸ ha', rfl⟩,
    fun _ _ h b' hb' => ⟨b', h ▸ hb', rfl⟩⟩, rfl⟩

/-- Bisimilarity of a labelled graph with itself, as a setoid. -/
def bisimSetoid : Setoid V where
  r := Bisimilar G G (labelRel κ κ)
  iseqv := ⟨bisimilar_refl G κ, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The GVN normal form: classes of bisimilar nodes, with an edge between
classes when some members have one. -/
def gvn : Digraph (Quotient (bisimSetoid G κ)) where
  Adj p q := ∃ a b, ⟦a⟧ = p ∧ ⟦b⟧ = q ∧ G.Adj a b

/-- The label of a class (bisimilar nodes have equal labels). -/
def gvnLabel : Quotient (bisimSetoid G κ) → L :=
  Quotient.lift κ fun _ _ h => (isBisim_bisimilar G G _).sub _ _ h

variable {G κ}

/-- Each node is bisimilar to its class. -/
theorem isBisim_mk :
    IsBisim G (gvn G κ) (labelRel κ (gvnLabel G κ)) (fun a p => ⟦a⟧ = p) where
  sub a p h := by subst h; rfl
  forth a p h a' ha' := ⟨⟦a'⟧, ⟨a, a', h, rfl, ha'⟩, rfl⟩
  back a p h q := by
    rintro ⟨x, y, hx, rfl, hxy⟩
    subst h
    have hxa : Bisimilar G G (labelRel κ κ) x a := Quotient.exact hx
    obtain ⟨a', ha', hya'⟩ := (isBisim_bisimilar G G _).forth x a hxa y hxy
    exact ⟨a', ha', (Quotient.sound hya').symm⟩

theorem bisimilar_mk (a : V) :
    Bisimilar G (gvn G κ) (labelRel κ (gvnLabel G κ)) a ⟦a⟧ :=
  ⟨_, isBisim_mk, rfl⟩

/-- **The GVN normal form is extensional.** -/
theorem gvn_extensional : Extensional (gvn G κ) (gvnLabel G κ) := by
  intro p q h
  induction p using Quotient.inductionOn
  induction q using Quotient.inductionOn
  rename_i a b
  exact Quotient.sound (((bisimilar_mk a).trans h).trans (bisimilar_mk b).symm)

/-- Paths in `G` give paths between the classes. -/
theorem gvn_reach {a b : V} (h : Relation.ReflTransGen G.Adj a b) :
    Relation.ReflTransGen (gvn G κ).Adj ⟦a⟧ ⟦b⟧ := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail ⟨_, _, rfl, rfl, hxy⟩

/-- Bisimilarity is unchanged by passing to the normal forms. -/
theorem bisimilar_gvn_iff {κ₂ : W → L} {a : V} {b : W} :
    Bisimilar (gvn G κ) (gvn H κ₂) (labelRel (gvnLabel G κ) (gvnLabel H κ₂)) ⟦a⟧ ⟦b⟧ ↔
      Bisimilar G H (labelRel κ κ₂) a b :=
  ⟨fun h => ((bisimilar_mk a).trans h).trans (bisimilar_mk b).symm,
   fun h => ((bisimilar_mk a).symm.trans h).trans (bisimilar_mk b)⟩

/-- **Two rooted programs have isomorphic GVN normal forms iff their roots are
bisimilar.** No assumption on the input graphs beyond reachability from the
root: the linear-time check decides equality of normal forms. -/
theorem gvn_iso_iff_root_bisimilar {κ₂ : W → L} (r : V) (s : W)
    (hr : ∀ v, Relation.ReflTransGen G.Adj r v) (hs : ∀ w, Relation.ReflTransGen H.Adj s w) :
    (∃ f : Iso (gvn G κ) (gvn H κ₂) (labelRel (gvnLabel G κ) (gvnLabel H κ₂)),
        f.toEquiv ⟦r⟧ = ⟦s⟧) ↔ Bisimilar G H (labelRel κ κ₂) r s := by
  rw [iso_iff_root_bisimilar gvn_extensional gvn_extensional ⟦r⟧ ⟦s⟧
    (fun p => Quotient.inductionOn p fun v => gvn_reach (hr v))
    (fun q => Quotient.inductionOn q fun w => gvn_reach (hs w)), bisimilar_gvn_iff]

end Quotient

end MetaGraph
