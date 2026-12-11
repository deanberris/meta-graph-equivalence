import MetaGraph.Layered
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Layers measured from the individualised nodes, and undirected trees

`Layered.lean` measures layers from every node that refinement *pins*. That is
the right notion for algorithms, but it is hard to reason about: which nodes
refinement pins is a global property. This file measures layers from the
individualised nodes alone (`rootLayer`). The class `RootedLayered G as`
asks the conditions of `LayeredAssemblable` of `G` with that layering. It
does not mention labels or refinement at all, so it is a purely
graph-theoretic condition.

* `iso_iff_exists_rooted`: if `G` is rooted-layered at `as`, then `G ≅ H`
  iff some tuple `bs` of `H` makes counting bisimilarity, with layers added
  to labels and `as` individualised against `bs`, layered-assemblable.
* `IsTree.rootedLayered`: **every undirected tree, finite or infinite, is
  rooted-layered at any single node.**
* `tree_iso_iff`: so isomorphism of a labelled undirected tree `T` with any
  graph `H` is decided by trying each `b` of `H` against one fixed node `c`
  of `T`: one counting refinement and a linear check per candidate.

For finite trees this is the classical fact that colour refinement decides
tree isomorphism (Edmonds; Immerman and Lander), in a form with one
individualisation and an explicit local check. Here it is machine-checked,
for arbitrary labels and for trees of any cardinality.
-/

namespace MetaGraph

variable {V W : Type*} {G : Digraph V} {H : Digraph W}

/-! ### Individualised nodes are pinned -/

theorem individualiseList_iff_of_mem {E : V → W → Prop} {l : List (V × W)} {x : V} {y : W}
    (h : individualiseList E l x y) {p : V × W} (hp : p ∈ l) : (x = p.1 ↔ y = p.2) := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.2
    · exact ih h.1 hp

theorem mem_zip_self {a : V} : ∀ {as : List V}, a ∈ as → (a, a) ∈ as.zip as
  | _ :: _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_self h)

/-- An individualised node is pinned. -/
theorem pinned_of_mem {L : Type*} {κ : V → L} {as : List V} {a : V} (ha : a ∈ as) :
    Pinned G κ as a := by
  intro a'
  constructor
  · intro h
    exact ((individualiseList_iff_of_mem (isCountingBisim_countingBisimilar.sub _ _ h)
      (mem_zip_self ha)).1 rfl)
  · intro h
    exact ((individualiseList_iff_of_mem (isCountingBisim_countingBisimilar.sub _ _ h)
      (mem_zip_self ha)).2 rfl)

/-! ### The class and the decision theorem -/

/-- The layer of each node: its distance from the individualised nodes. -/
noncomputable def rootLayer (G : Digraph V) (as : List V) : V → ℕ :=
  dist G (· ∈ as)

/-- `G` is **rooted-layered at `as`**: layer 0 (distance from `as`) is exactly
`as`, nodes outside it have a unique parent in the layer below, every node is
reached from `as` going down one layer at a time, and every edge goes down
one layer, into layer 0, or back up to a node one layer above. -/
structure RootedLayered (G : Digraph V) (as : List V) : Prop where
  zero : ∀ y, rootLayer G as y = 0 → y ∈ as
  parent : ∀ y, rootLayer G as y ≠ 0 → ∀ x x', G.Adj x y → G.Adj x' y →
    rootLayer G as y = rootLayer G as x + 1 → rootLayer G as y = rootLayer G as x' + 1 → x = x'
  reach : ∀ y, ∃ r, rootLayer G as r = 0 ∧
    Relation.ReflTransGen (LayerStep G (rootLayer G as)) r y
  edge : ∀ a c, G.Adj a c → rootLayer G as c = rootLayer G as a + 1 ∨ rootLayer G as c = 0 ∨
    (G.Adj c a ∧ rootLayer G as a = rootLayer G as c + 1)

/-- The equivalence function of the decision theorem: labels with layers,
`as` individualised against `bs`. -/
noncomputable def rootedRel (G : Digraph V) (H : Digraph W) {L : Type*} (κ₁ : V → L)
    (κ₂ : W → L) (as : List V) (bs : List W) : V → W → Prop :=
  individualiseList (labelRel (withLayer κ₁ (rootLayer G as)) (withLayer κ₂ (rootLayer H bs)))
    (as.zip bs)

/-- **Completeness.** If `G` is rooted-layered at `as` and `f : G ≅ H`, the
conditions hold for `bs = f(as)`. -/
theorem layeredAssemblable_of_iso_rooted {L : Type*} {κ₁ : V → L} {κ₂ : W → L} {as : List V}
    (hG : RootedLayered G as) (f : Iso G H (labelRel κ₁ κ₂)) :
    LayeredAssemblable G H
      (CountingBisimilar G H (rootedRel G H κ₁ κ₂ as (as.map f.toEquiv)))
      (rootLayer G as) (rootLayer H (as.map f.toEquiv)) := by
  have hd : ∀ a, rootLayer H (as.map f.toEquiv) (f.toEquiv a) = rootLayer G as a :=
    fun a => dist_map f.toEquiv f.map_adj (fun a => by simp) a
  have hadj : ∀ a b, G.Adj a b ↔ H.Adj (f.toEquiv a) (f.toEquiv b) := f.map_adj
  let f' : Iso G H (labelRel (withLayer κ₁ (rootLayer G as))
      (withLayer κ₂ (rootLayer H (as.map f.toEquiv)))) :=
    { toEquiv := f.toEquiv
      map_adj := f.map_adj
      compat := fun a => Prod.ext (f.compat a) (hd a).symm }
  have hb : ∀ a, rootLayer G as a = 0 → BiUnique (CountingBisimilar G H
      (rootedRel G H κ₁ κ₂ as (as.map f.toEquiv))) a (f.toEquiv a) := fun a ha =>
    (pinned_of_mem (κ := withLayer κ₁ (rootLayer G as)) (hG.zero a ha)).biUnique f'
  refine
    { resp := fun a b h => by
        have h1 : labelRel (withLayer κ₁ (rootLayer G as))
            (withLayer κ₂ (rootLayer H (as.map f.toEquiv))) a b :=
          individualiseList_le _ (isCountingBisim_countingBisimilar.sub _ _ h)
        exact congrArg Prod.snd h1
      core_left := fun a ha => ⟨_, hb a ha⟩
      core_right := fun b hb0 => ?_
      parent_left := hG.parent
      parent_right := fun y hy x x' hx hx' e1 e2 => ?_
      reach_left := hG.reach
      reach_right := fun y => ?_
      edge_left := hG.edge
      edge_right := fun a c h => ?_ }
  · obtain ⟨a, rfl⟩ := f.toEquiv.surjective b
    rw [hd] at hb0
    exact ⟨a, hb a hb0⟩
  · obtain ⟨y, rfl⟩ := f.toEquiv.surjective y
    obtain ⟨x, rfl⟩ := f.toEquiv.surjective x
    obtain ⟨x', rfl⟩ := f.toEquiv.surjective x'
    rw [hd] at hy
    rw [hd, hd] at e1
    rw [hd, hd] at e2
    exact congrArg _ (hG.parent y hy x x' ((hadj _ _).2 hx) ((hadj _ _).2 hx') e1 e2)
  · obtain ⟨y, rfl⟩ := f.toEquiv.surjective y
    obtain ⟨r, hr, hp⟩ := hG.reach y
    refine ⟨f.toEquiv r, by rw [hd]; exact hr, ?_⟩
    induction hp with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ⟨(hadj _ _).1 hbc.1, by rw [hd, hd]; exact hbc.2⟩
  · obtain ⟨a, rfl⟩ := f.toEquiv.surjective a
    obtain ⟨c, rfl⟩ := f.toEquiv.surjective c
    rw [hd, hd]
    rcases hG.edge a c ((hadj _ _).2 h) with h1 | h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨(hadj _ _).1 h1, h2⟩)

/-- **Isomorphism for rooted-layered graphs.** If `G` is rooted-layered at
`as`, then `G ≅ H` iff some tuple `bs` of `H` makes the layered-assembly
conditions hold for counting bisimilarity, with labels extended by layers
(each graph's layers measured from its own tuple) and `as` individualised
against `bs`. -/
theorem iso_iff_exists_rooted {L : Type*} (κ₁ : V → L) (κ₂ : W → L) (as : List V)
    (hG : RootedLayered G as) :
    Nonempty (Iso G H (labelRel κ₁ κ₂)) ↔
      ∃ bs : List W, bs.length = as.length ∧
        LayeredAssemblable G H (CountingBisimilar G H (rootedRel G H κ₁ κ₂ as bs))
          (rootLayer G as) (rootLayer H bs) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨as.map f.toEquiv, List.length_map _, layeredAssemblable_of_iso_rooted hG f⟩
  · rintro ⟨bs, -, h⟩
    obtain ⟨g⟩ := iso_of_layeredAssemblable isCountingBisim_countingBisimilar h
    refine ⟨g.mono fun a b h => ?_⟩
    have h1 : labelRel (withLayer κ₁ (rootLayer G as)) (withLayer κ₂ (rootLayer H bs)) a b :=
      individualiseList_le _ h
    exact congrArg Prod.fst h1

/-! ### Undirected trees -/

/-- A simple graph as a (symmetric) digraph. -/
def ofSimple (T : SimpleGraph V) : Digraph V where
  Adj := T.Adj

variable {T : SimpleGraph V}

theorem WalkN.cons {n : ℕ} {x x' y : V} (h : WalkN G n x' y) (hx : G.Adj x x') :
    WalkN G (n + 1) x y := by
  induction h with
  | nil => exact .snoc (.nil _) hx
  | snoc _ hyz ih => exact .snoc (ih hx) hyz

theorem walkN_ofSimple_iff {n : ℕ} {x y : V} :
    WalkN (ofSimple T) n x y ↔ ∃ p : T.Walk x y, p.length = n := by
  constructor
  · intro h
    induction h with
    | nil x => exact ⟨.nil, rfl⟩
    | snoc _ hyz ih =>
      obtain ⟨p, rfl⟩ := ih
      exact ⟨p.concat hyz, SimpleGraph.Walk.length_concat _ _⟩
  · rintro ⟨p, rfl⟩
    induction p with
    | nil => exact .nil _
    | cons h _ ih => exact ih.cons h

/-- In a connected graph, `rootLayer` at one node is the graph distance. -/
theorem rootLayer_ofSimple (hT : T.Connected) (c y : V) :
    rootLayer (ofSimple T) [c] y = T.dist c y := by
  unfold rootLayer dist
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist c y
    exact Nat.sInf_le ⟨c, List.mem_singleton_self _, walkN_ofSimple_iff.2 ⟨p, hp⟩⟩
  · apply le_csInf
    · obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist c y
      exact ⟨_, c, List.mem_singleton_self _, walkN_ofSimple_iff.2 ⟨p, hp⟩⟩
    · rintro n ⟨x, hx, hw⟩
      rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨p, rfl⟩ := walkN_ofSimple_iff.1 hw
      exact SimpleGraph.dist_le p

/-- A shortest path to `x` extended by an edge to a node `y`
farther away is a path. -/
theorem concat_isPath_of_dist {c x y : V} (p : T.Walk c x)
    (hp : p.length = T.dist c x) (h : T.Adj x y) (hy : T.dist c x < T.dist c y) :
    (p.concat h).IsPath := by
  classical
  refine (p.isPath_of_length_eq_dist hp).concat ?_ h
  intro hmem
  have := p.length_takeUntil_le_length hmem
  have := SimpleGraph.dist_le (p.takeUntil y hmem)
  omega

/-- **Every undirected tree is rooted-layered at any single node.** -/
theorem _root_.SimpleGraph.IsTree.rootedLayered (hT : T.IsTree) (c : V) : RootedLayered (ofSimple T) [c] := by
  classical
  have hc := hT.connected
  have hd := rootLayer_ofSimple hc c
  -- the key step: adjacent nodes are at different distances from `c`
  have hne : ∀ a b, T.Adj a b → T.dist c a ≠ T.dist c b := by
    intro a b hab heq
    obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist c b
    by_cases ha : a ∈ q.support
    · have h1 := q.length_takeUntil_lt_length ha hab.ne
      have h2 := SimpleGraph.dist_le (q.takeUntil a ha)
      omega
    · have hqp : (q.concat hab.symm).IsPath :=
        (q.isPath_of_length_eq_dist hq).concat ha hab.symm
      obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist c a
      have := congrArg (fun r : T.Path c a => r.1.length)
        ((hT.isAcyclic.subsingleton_path c a).elim ⟨p, p.isPath_of_length_eq_dist hp⟩
          ⟨q.concat hab.symm, hqp⟩)
      simp only [SimpleGraph.Walk.length_concat] at this
      omega
  -- so they differ by exactly one
  have hstep : ∀ a b, T.Adj a b → T.dist c b = T.dist c a + 1 ∨ T.dist c a = T.dist c b + 1 := by
    intro a b hab
    rcases hab.diff_dist_adj (u := c) with h | h | h
    · exact absurd h.symm (hne a b hab)
    · exact Or.inl h
    · have := hne a b hab
      omega
  refine
    { zero := fun y hy => ?_
      parent := fun y hy x x' hx hx' e1 e2 => ?_
      reach := fun y => ⟨c, ?_, ?_⟩
      edge := fun a b hab => ?_ }
  · rw [hd, hc.dist_eq_zero_iff] at hy
    exact hy ▸ List.mem_singleton_self _
  · rw [hd, hd] at e1
    rw [hd, hd] at e2
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist c x
    obtain ⟨p', hp'⟩ := hc.exists_walk_length_eq_dist c x'
    have h1 := concat_isPath_of_dist p hp hx (by omega)
    have h2 := concat_isPath_of_dist p' hp' hx' (by omega)
    have := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path c y).elim ⟨_, h1⟩ ⟨_, h2⟩)
    exact (SimpleGraph.Walk.concat_inj this).1
  · rw [hd]; exact SimpleGraph.dist_self
  · -- induction on the distance of `y`
    suffices ∀ n y, T.dist c y = n →
        Relation.ReflTransGen (LayerStep (ofSimple T) (rootLayer (ofSimple T) [c])) c y from
      this _ y rfl
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [hc.dist_eq_zero_iff] at hy
      exact hy ▸ .refl
    | succ n ih =>
      intro y hy
      obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist y c
      rw [SimpleGraph.dist_comm] at hp
      cases p with
      | nil => simp at hy
      | cons h q =>
        rename_i x
        have hx : T.dist c x = n := by
          rcases hstep x y h.symm with h' | h'
          · omega
          · have := SimpleGraph.dist_le q.reverse
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this hp
            omega
        exact (ih x hx).tail ⟨h.symm, by rw [hd, hd]; omega⟩
  · show rootLayer (ofSimple T) [c] b = _ ∨ _ ∨ (T.Adj b a ∧ _)
    rw [hd, hd]
    rcases hstep a b hab with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hab.symm, h⟩)

/-- **Tree isomorphism with one individualisation.** For a labelled
undirected tree `T` (finite or infinite) and any node `c` of it, `T ≅ H`
iff for some node `b` of `H`, counting bisimilarity, with `c`
individualised against `b` and each node's distance from `c` (resp. `b`)
added to its label, satisfies the local layered-assembly conditions. -/
theorem tree_iso_iff (hT : T.IsTree) (c : V) {L : Type*} (κ₁ : V → L) (κ₂ : W → L) :
    Nonempty (Iso (ofSimple T) H (labelRel κ₁ κ₂)) ↔
      ∃ b : W, LayeredAssemblable (ofSimple T) H
        (CountingBisimilar (ofSimple T) H (rootedRel (ofSimple T) H κ₁ κ₂ [c] [b]))
        (rootLayer (ofSimple T) [c]) (rootLayer H [b]) := by
  rw [iso_iff_exists_rooted κ₁ κ₂ [c] (hT.rootedLayered c)]
  constructor
  · rintro ⟨bs, hl, h⟩
    match bs, hl with
    | [b], _ => exact ⟨b, h⟩
  · rintro ⟨b, h⟩
    exact ⟨[b], rfl, h⟩

end MetaGraph
