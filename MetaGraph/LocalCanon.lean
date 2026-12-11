import MetaGraph.ShapeEquiv

/-!
# Local canonicalisation reduces equivalence under E to the ordered case

A compiler can put each instruction into a canonical form by looking only
at the instruction itself: a fixed traversal of its fields. For example
`gt x y` becomes `lt y x`. Two instructions are then equivalent (the
relation `E`) exactly when their canonical forms are equal.

A `Canonicaliser` is such a function. It may change the label and reorder
the operands, but it cannot look at *which* nodes the operands are
(`natural`), and it neither drops nor invents operands (`mem_iff`).

* `nfShape c` is the shape whose "same observation" is "equal canonical
  forms". It is regular (`nfShape_regular`), so everything in
  `ShapeEquiv.lean` applies: one pass decides equivalence.
* `nfIso_iff_portIso`: an isomorphism up to `E` is exactly a port
  isomorphism of the canonicalised graphs. So no keys, no sorting and no
  search are needed: canonicalise each instruction, then run the single
  traversal of `portIso_iff` (`nfIso_iff_traversal`).
* `mirrorCanon` is the example above: some labels are mirror images of
  others, and canonicalising reverses their operands.

What a local canonicaliser cannot do is order the operands of a
commutative instruction, since that depends on the operands themselves
(`MetaGraph/Mixed.lean`).
-/

universe u

namespace MetaGraph

/-- A canonical form computed from the instruction alone. -/
structure Canonicaliser (L : Type u) where
  /-- The canonical form of a label with its operand list. -/
  nf : ∀ {X : Type u}, L × List X → L × List X
  /-- It does not depend on which nodes the operands are. -/
  natural : ∀ {X Y : Type u} (g : X → Y) (t : L × List X),
    nf (t.1, t.2.map g) = ((nf t).1, (nf t).2.map g)
  /-- It keeps the set of operands. -/
  mem_iff : ∀ {X : Type u} (t : L × List X) (x : X), x ∈ (nf t).2 ↔ x ∈ t.2

variable {L : Type u} {V W : Type u}

/-- Observations are the same when their canonical forms are equal. -/
def nfShape (c : Canonicaliser L) : Shape.{u} where
  F X := L × List X
  map g t := (t.1, t.2.map g)
  mem x t := x ∈ t.2
  sim t t' := c.nf t = c.nf t'
  sim_refl _ := rfl
  sim_symm h := h.symm
  sim_trans h h' := h.trans h'
  map_sim g t t' h := by
    show c.nf (t.1, t.2.map g) = c.nf (t'.1, t'.2.map g)
    have h' : c.nf t = c.nf t' := h
    refine (c.natural g t).trans (Eq.trans ?_ (c.natural g t').symm)
    rw [h']
  map_id t := by simp
  map_comp g h t := by simp
  map_congr := by
    intro α β g g' t h
    exact Prod.ext rfl (List.map_congr_left h)

/-- The shape of a local canonicaliser is regular. -/
theorem nfShape_regular (c : Canonicaliser L) : (nfShape c).Regular where
  rel := by
    intro A B Z C h₁ h₂ k₁ k₂ (t : L × List A) (t' : L × List B) hs hk
    have hs' : c.nf (t.1, t.2.map h₁) = c.nf (t'.1, t'.2.map h₂) := hs
    have hs'' := (c.natural h₁ t).symm.trans (hs'.trans (c.natural h₂ t'))
    have hl : (c.nf t).1 = (c.nf t').1 := congrArg Prod.fst hs''
    have hm : (c.nf t).2.map h₁ = (c.nf t').2.map h₂ := congrArg Prod.snd hs''
    show c.nf (t.1, t.2.map k₁) = c.nf (t'.1, t'.2.map k₂)
    refine (c.natural k₁ t).trans (Eq.trans ?_ (c.natural k₂ t').symm)
    exact Prod.ext hl (map_eq_of_forall₂ (forall₂_of_map_eq hm) fun x hx y hy =>
      hk x ((c.mem_iff t x).mp hx) y ((c.mem_iff t' y).mp hy))
  map_inj := by
    intro A B g hg (t : L × List A) (t' : L × List A) hs
    have hs' : c.nf (t.1, t.2.map g) = c.nf (t'.1, t'.2.map g) := hs
    have hs'' := (c.natural g t).symm.trans (hs'.trans (c.natural g t'))
    show c.nf t = c.nf t'
    obtain ⟨hl, hm⟩ := Prod.mk.inj hs''
    exact Prod.ext hl (List.map_injective_iff.mpr hg hm)
  mem_sim := by
    intro A B C k₁ k₂ (t : L × List A) (t' : L × List B) hs x hx
    have hs' : c.nf (t.1, t.2.map k₁) = c.nf (t'.1, t'.2.map k₂) := hs
    have hs'' := (c.natural k₁ t).symm.trans (hs'.trans (c.natural k₂ t'))
    have hm : (c.nf t).2.map k₁ = (c.nf t').2.map k₂ := congrArg Prod.snd hs''
    have : k₁ x ∈ (c.nf t').2.map k₂ := hm ▸ List.mem_map_of_mem ((c.mem_iff t x).mpr hx)
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp this
    exact ⟨y, (c.mem_iff t' y).mp hy, hxy.symm⟩

/-- The canonical label of a node. -/
def canonLabel (c : Canonicaliser L) (out : V → L × List V) (a : V) : L := (c.nf (out a)).1

/-- The canonical operand list of a node. -/
def canonOps (c : Canonicaliser L) (out : V → L × List V) (a : V) : List V := (c.nf (out a)).2

/-- **Isomorphism up to E is port isomorphism of the canonical forms.** -/
theorem nfIso_iff_portIso (c : Canonicaliser L) {out₁ : V → L × List V} {out₂ : W → L × List W}
    {r : V} {s : W} :
    (∃ e : ShapeIso (nfShape c) out₁ out₂, e.toEquiv r = s) ↔
      ∃ f : PortIso (listPortGraph (canonOps c out₁)) (listPortGraph (canonOps c out₂))
        (canonLabel c out₁) (canonLabel c out₂), f.toEquiv r = s := by
  constructor
  · rintro ⟨e, he⟩
    have h : ∀ a, ((c.nf (out₁ a)).1, (c.nf (out₁ a)).2.map e.toEquiv) = c.nf (out₂ (e.toEquiv a)) :=
      fun a => by
        have := e.hom a
        have h' : c.nf ((out₁ a).1, (out₁ a).2.map e.toEquiv) = c.nf (out₂ (e.toEquiv a)) := this
        exact (c.natural e.toEquiv (out₁ a)).symm.trans h'
    refine ⟨⟨e.toEquiv, fun a => congrArg Prod.fst (h a), fun a p => ?_⟩, he⟩
    show (canonOps c out₂ (e.toEquiv a))[p]? = ((canonOps c out₁ a)[p]?).map e.toEquiv
    have hs : (c.nf (out₁ a)).2.map e.toEquiv = canonOps c out₂ (e.toEquiv a) :=
      congrArg Prod.snd (h a)
    rw [← hs, List.getElem?_map]
    rfl
  · rintro ⟨f, hf⟩
    refine ⟨⟨f.toEquiv, fun a => ?_⟩, hf⟩
    show c.nf ((out₁ a).1, (out₁ a).2.map f.toEquiv) = c.nf (out₂ (f.toEquiv a))
    refine (c.natural f.toEquiv (out₁ a)).trans ?_
    have hl : canonOps c out₂ (f.toEquiv a) = (canonOps c out₁ a).map f.toEquiv :=
      listPortGraph_ext fun p => f.next a p
    exact Prod.ext (f.label a) hl.symm

/-- **Canonicalise locally, then one traversal.** If every node of the
canonicalised `G` is reachable from `r`, an isomorphism up to `E` with
`r ↦ s` exists iff the parallel traversal of the canonical forms succeeds. -/
theorem nfIso_iff_traversal (c : Canonicaliser L) {out₁ : V → L × List V}
    {out₂ : W → L × List W} {r : V} {s : W}
    (hr : ∀ u, (listPortGraph (canonOps c out₁)).Reach r u) :
    (∃ e : ShapeIso (nfShape c) out₁ out₂, e.toEquiv r = s) ↔
      Consistent (listPortGraph (canonOps c out₁)) (listPortGraph (canonOps c out₂))
          (canonLabel c out₁) (canonLabel c out₂) r s ∧
        BijectiveRel (PairReach (listPortGraph (canonOps c out₁))
          (listPortGraph (canonOps c out₂)) r s) :=
  (nfIso_iff_portIso c).trans (portIso_iff hr)

/-- Mirror-image labels: `mirror l` says `l` is the mirror of `base l`, and
its canonical form reverses the operands. With `gt` the mirror of `lt`,
`gt x y` becomes `lt y x`. -/
def mirrorCanon (mirror : L → Bool) (base : L → L) : Canonicaliser L where
  nf t := if mirror t.1 then (base t.1, t.2.reverse) else t
  natural g t := by
    by_cases h : mirror t.1 <;> simp [h, List.map_reverse]
  mem_iff t x := by
    by_cases h : mirror t.1 <;> simp [h]

end MetaGraph
