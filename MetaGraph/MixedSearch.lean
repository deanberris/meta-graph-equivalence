import MetaGraph.MixedTies

/-!
# Bounding the individualisation search (issue #47)

`mixedIso_iff_mark` makes the search of #45 exact, but it may try every
candidate `a` for a marked node `b`. This file gives the two standard ways
to cut the search down, for mixed graphs.

**Sharper keys.** The keys of #45 look only downwards, at operands. A node's
users also distinguish it. `key_invariant_of_downWellDefined` proves that
a key computed from a node's old key and the multiset of its users' keys is
again preserved by every mixed isomorphism, when the graph has no infinite
backward path. `MixedIso.relabel` lets invariant keys be folded into the
labels, so upward and downward passes can alternate.

**Orbits.** Mixed isomorphisms compose (`MixedIso.trans`) and invert
(`MixedIso.symm`). If an automorphism of `G` that fixes the root takes `a'`
to `a`, the two candidates succeed or fail together (`mark_of_automorphism`).
So when equal keys always mean "same orbit", the search never backtracks:
any candidate with the right key decides the question
(`mixedIso_iff_mark_of_orbit`). The cost is then one pass per mark.

Not proved: that any particular class of compiler graphs has this property
after marking. `bench/test_mixed.py` measures how often the first candidate
is enough.
-/

namespace MetaGraph

variable {V W U L C : Type*} {G : MixedGraph V} {H : MixedGraph W} {K : MixedGraph U}
  {κ₁ : V → L} {κ₂ : W → L} {κ₃ : U → L} {comm : L → Prop}

/-! ## Mixed isomorphisms form a groupoid -/

/-- The identity. -/
def MixedIso.refl (G : MixedGraph V) (κ : V → L) (comm : L → Prop) : MixedIso G G κ κ comm where
  toEquiv := Equiv.refl V
  label _ := rfl
  ops_comm a _ := by simp
  ops_ord a _ := by simp

/-- Composition. -/
def MixedIso.trans (f : MixedIso G H κ₁ κ₂ comm) (g : MixedIso H K κ₂ κ₃ comm) :
    MixedIso G K κ₁ κ₃ comm where
  toEquiv := f.toEquiv.trans g.toEquiv
  label a := (f.label a).trans (g.label (f.toEquiv a))
  ops_comm a hc := by
    show (K.ops (g.toEquiv (f.toEquiv a))).Perm ((G.ops a).map (g.toEquiv ∘ f.toEquiv))
    have hc₂ : comm (κ₂ (f.toEquiv a)) := f.label a ▸ hc
    rw [← List.map_map]
    exact (g.ops_comm _ hc₂).trans ((f.ops_comm a hc).map _)
  ops_ord a hc := by
    show K.ops (g.toEquiv (f.toEquiv a)) = (G.ops a).map (g.toEquiv ∘ f.toEquiv)
    have hc₂ : ¬ comm (κ₂ (f.toEquiv a)) := f.label a ▸ hc
    rw [← List.map_map]
    have h : H.ops (f.toEquiv a) = (G.ops a).map f.toEquiv := f.ops_ord a hc
    rw [← h]
    exact g.ops_ord _ hc₂

/-- The inverse. -/
def MixedIso.symm (f : MixedIso G H κ₁ κ₂ comm) : MixedIso H G κ₂ κ₁ comm where
  toEquiv := f.toEquiv.symm
  label b := by
    have h := f.label (f.toEquiv.symm b)
    show κ₂ b = κ₁ (f.toEquiv.symm b)
    rw [h]
    exact congrArg κ₂ (f.toEquiv.apply_symm_apply b).symm
  ops_comm b hc := by
    show (G.ops (f.toEquiv.symm b)).Perm ((H.ops b).map f.toEquiv.symm)
    have hl : κ₁ (f.toEquiv.symm b) = κ₂ b := by
      have h := f.label (f.toEquiv.symm b)
      rw [h]
      exact congrArg κ₂ (f.toEquiv.apply_symm_apply b)
    have h := (f.ops_comm (f.toEquiv.symm b) (hl ▸ hc)).map f.toEquiv.symm
    have e : f.toFun (f.toEquiv.symm b) = b := f.toEquiv.apply_symm_apply b
    rw [e, List.map_map] at h
    have hid : (G.ops (f.toEquiv.symm b)).map (f.toEquiv.symm ∘ f.toFun) = G.ops (f.toEquiv.symm b) := by
      conv_rhs => rw [← List.map_id (G.ops (f.toEquiv.symm b))]
      exact List.map_congr_left fun x _ => f.toEquiv.symm_apply_apply x
    rw [hid] at h
    exact h.symm
  ops_ord b hc := by
    show G.ops (f.toEquiv.symm b) = (H.ops b).map f.toEquiv.symm
    have hl : κ₁ (f.toEquiv.symm b) = κ₂ b := by
      have h := f.label (f.toEquiv.symm b)
      rw [h]
      exact congrArg κ₂ (f.toEquiv.apply_symm_apply b)
    have h := congrArg (List.map f.toEquiv.symm) (f.ops_ord (f.toEquiv.symm b) (hl ▸ hc))
    have e : f.toFun (f.toEquiv.symm b) = b := f.toEquiv.apply_symm_apply b
    rw [e, List.map_map] at h
    have hid : (G.ops (f.toEquiv.symm b)).map (f.toEquiv.symm ∘ f.toFun) = G.ops (f.toEquiv.symm b) := by
      conv_rhs => rw [← List.map_id (G.ops (f.toEquiv.symm b))]
      exact List.map_congr_left fun x _ => f.toEquiv.symm_apply_apply x
    rw [hid] at h
    exact h.symm

/-! ## Marks and orbits -/

/-- An isomorphism with `a ↦ b` is an isomorphism of the marked graphs. -/
def MixedIso.marked (f : MixedIso G H κ₁ κ₂ comm) {a : V} {b : W} (h : f.toEquiv a = b) :
    MixedIso G H (mark κ₁ a) (mark κ₂ b) (fun l => comm l.1) :=
  ⟨f.toEquiv, fun x => Prod.ext (f.label x) (propext
    ⟨fun hx => by
      show f.toEquiv x = b
      have hx' : x = a := hx
      rw [hx', h],
     fun hx => by
      show x = a
      have hx' : f.toEquiv x = b := hx
      exact f.toEquiv.injective (hx'.trans h.symm)⟩), f.ops_comm, f.ops_ord⟩

/-- An isomorphism of marked graphs is one of the unmarked graphs, with `a ↦ b`. -/
def MixedIso.unmark {a : V} {b : W}
    (f : MixedIso G H (mark κ₁ a) (mark κ₂ b) (fun l => comm l.1)) : MixedIso G H κ₁ κ₂ comm :=
  ⟨f.toEquiv, fun x => congrArg Prod.fst (f.label x), f.ops_comm, f.ops_ord⟩

theorem MixedIso.marked_apply {a : V} {b : W}
    (f : MixedIso G H (mark κ₁ a) (mark κ₂ b) (fun l => comm l.1)) : f.toEquiv a = b := by
  have h := congrArg Prod.snd (f.label a)
  have h' : (a = a) = (f.toEquiv a = b) := h
  exact h' ▸ rfl

/-- **Candidates in one orbit are interchangeable.** If an automorphism of
`G` fixing `r` takes `a'` to `a`, then success with `a` marked gives success
with `a'` marked. -/
theorem mark_of_automorphism {a a' : V} {b : W} {r : V} {s : W}
    (g : MixedIso G G κ₁ κ₁ comm) (hr : g.toEquiv r = r) (ha : g.toEquiv a' = a)
    (h : ∃ f : MixedIso G H (mark κ₁ a) (mark κ₂ b) (fun l => comm l.1), f.toEquiv r = s) :
    ∃ f : MixedIso G H (mark κ₁ a') (mark κ₂ b) (fun l => comm l.1), f.toEquiv r = s := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(g.trans f.unmark).marked ?_, ?_⟩
  · show f.toEquiv (g.toEquiv a') = b
    rw [ha]
    exact f.marked_apply
  · show f.toEquiv (g.toEquiv r) = s
    rw [hr, hf]

/-- **No backtracking when equal keys mean one orbit.** Suppose the keys are
invariant, and any two nodes of `G` with equal keys are related by an
automorphism fixing the root. Then *any* candidate `a` with `b`'s key
decides isomorphism: there is no need to try the others. -/
theorem mixedIso_iff_mark_of_orbit {key₁ : V → C} {key₂ : W → C} {r : V} {s : W}
    (hinv : ∀ (f : MixedIso G H κ₁ κ₂ comm) (x : V), key₂ (f.toEquiv x) = key₁ x)
    (horb : ∀ x y, key₁ x = key₁ y →
      ∃ g : MixedIso G G κ₁ κ₁ comm, g.toEquiv r = r ∧ g.toEquiv x = y)
    {a : V} {b : W} (hab : key₁ a = key₂ b) :
    (∃ f : MixedIso G H κ₁ κ₂ comm, f.toEquiv r = s) ↔
      ∃ f : MixedIso G H (mark κ₁ a) (mark κ₂ b) (fun l => comm l.1), f.toEquiv r = s := by
  constructor
  · rintro ⟨f, hf⟩
    have hk : key₁ a = key₁ (f.toEquiv.symm b) := by
      rw [hab, ← hinv f (f.toEquiv.symm b), Equiv.apply_symm_apply]
    obtain ⟨g, hr, hg⟩ := horb a _ hk
    exact mark_of_automorphism g hr hg
      ⟨f.marked (f.toEquiv.apply_symm_apply b), hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.unmark, hf⟩

/-! ## Sharper keys -/

/-- **Invariant keys can join the labels.** -/
def MixedIso.relabel {key₁ : V → C} {key₂ : W → C} (f : MixedIso G H κ₁ κ₂ comm)
    (hinv : ∀ x, key₂ (f.toEquiv x) = key₁ x) :
    MixedIso G H (fun x => (κ₁ x, key₁ x)) (fun y => (κ₂ y, key₂ y)) (fun l => comm l.1) :=
  ⟨f.toEquiv, fun x => Prod.ext (f.label x) (hinv x).symm, f.ops_comm, f.ops_ord⟩

/-- `preds` lists each node's users, once per use. -/
def IsPreds [DecidableEq V] (G : MixedGraph V) (preds : V → List V) : Prop :=
  ∀ a p, (preds a).count p = (G.ops p).count a

/-- A key computed from the node's base key and the multiset of its users' keys. -/
def DownWellDefined (preds₁ : V → List V) (preds₂ : W → List W) (base₁ : V → C) (base₂ : W → C)
    (down₁ : V → C) (down₂ : W → C) : Prop :=
  ∀ a b, base₁ a = base₂ b → ((preds₁ a).map down₁).Perm ((preds₂ b).map down₂) →
    down₁ a = down₂ b

/-- A mixed isomorphism carries users to users, with multiplicity. -/
theorem MixedIso.preds_perm [DecidableEq V] [DecidableEq W] (f : MixedIso G H κ₁ κ₂ comm)
    {preds₁ : V → List V} {preds₂ : W → List W}
    (h₁ : IsPreds G preds₁) (h₂ : IsPreds H preds₂) (a : V) :
    (preds₂ (f.toEquiv a)).Perm ((preds₁ a).map f.toEquiv) := by
  rw [List.perm_iff_count]
  intro q
  obtain ⟨p, rfl⟩ := f.toEquiv.surjective q
  rw [h₂, List.count_map_of_injective _ _ f.toEquiv.injective, h₁]
  have hops : (H.ops (f.toEquiv p)).count (f.toEquiv a) =
      ((G.ops p).map f.toEquiv).count (f.toEquiv a) := by
    by_cases hc : comm (κ₁ p)
    · exact (f.ops_comm p hc).count_eq _
    · rw [show H.ops (f.toEquiv p) = _ from f.ops_ord p hc]
      rfl
  rw [hops, List.count_map_of_injective _ _ f.toEquiv.injective]

/-- **Keys that look at users are invariant.** On a graph with no infinite
backward path, a key computed from an invariant base key and the multiset
of the users' keys is preserved by every mixed isomorphism. -/
theorem key_invariant_of_downWellDefined [DecidableEq V] [DecidableEq W]
    {preds₁ : V → List V} {preds₂ : W → List W}
    {base₁ : V → C} {base₂ : W → C} {down₁ : V → C} {down₂ : W → C}
    (hwf : WellFounded fun p a => G.toDigraph.Adj p a)
    (h₁ : IsPreds G preds₁) (h₂ : IsPreds H preds₂)
    (hw : DownWellDefined preds₁ preds₂ base₁ base₂ down₁ down₂)
    (f : MixedIso G H κ₁ κ₂ comm) (hbase : ∀ x, base₂ (f.toEquiv x) = base₁ x) (a : V) :
    down₂ (f.toEquiv a) = down₁ a := by
  induction a using hwf.induction with
  | _ a ih =>
    refine (hw a (f.toEquiv a) (hbase a).symm ?_).symm
    have hmap : ((preds₁ a).map f.toEquiv).map down₂ = (preds₁ a).map down₁ := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp => ih p ?_
      show a ∈ G.ops p
      have : 0 < (preds₁ a).count p := List.count_pos_iff.mpr hp
      rw [h₁] at this
      exact List.count_pos_iff.mp this
    rw [← hmap]
    exact ((f.preds_perm h₁ h₂ a).map down₂).symm

end MetaGraph
