import MetaGraph.Basic

/-!
# Recursive abstraction: meta-graphs of block graphs

To cut the cost of bisimulation inside an arbitrary `E` on large graphs, solve
a *smaller* problem first and use its answer to prune `E`. Map `V` to blocks
`A` with `α : V → A`, and `W` to blocks `B` with `β : W → B`; the blocks need
not form a stable partition. The block graphs are **modal**:

* `must p p'`: *every* node of block `p` has a successor in block `p'`;
* `may p p'`: *some* node of block `p` has a successor in block `p'`.

A *modal bisimulation* matches each `must` step on one side by a `may` step
on the other. For a concrete graph (`must = may = Adj`) this is exactly
bisimulation (`isModalBisim_ofDigraph`).

Main results:

* `IsModalBisim.map`: the image of a modal bisimulation under any
  abstraction is a modal bisimulation of the abstract modal graphs. So the
  abstract verdict is a **sound over-approximation**.
* `modalBisimilar_iff_prune`: restricting `E` to the pairs whose blocks are
  modally bisimilar loses **nothing**.
* `bisimilar_iff_prune`: the same statement for concrete digraphs.

Because the abstract problem is again a modal-graph problem of the same shape,
the pruning step can be applied **recursively**: abstract the block graphs
into coarser blocks, prune there, and so on up a hierarchy. Each level only
discards pairs that cannot be bisimilar, and the concrete level stays exact.
When the blocks form a stable partition that saturates `E`, a single level is
already exact (`MetaGraph.Saturation`).
-/

namespace MetaGraph

/-- A modal graph: `must` edges (guaranteed) and `may` edges (possible). -/
structure ModalGraph (V : Type*) where
  must : V → V → Prop
  may : V → V → Prop

namespace ModalGraph

variable {V A : Type*}

/-- A digraph as a modal graph: every edge is both a must and a may edge. -/
def ofDigraph (G : Digraph V) : ModalGraph V := ⟨G.Adj, G.Adj⟩

/-- The block graph of `M` under `α`: `must` is `∀∃`, `may` is `∃∃`. -/
def abstract (M : ModalGraph V) (α : V → A) : ModalGraph A where
  must p p' := ∀ x, α x = p → ∃ y, α y = p' ∧ M.must x y
  may p p' := ∃ x y, α x = p ∧ α y = p' ∧ M.may x y

end ModalGraph

variable {V W A B : Type*}

/-- `L` is a modal bisimulation inside `E`: must steps are matched by may steps. -/
structure IsModalBisim (M : ModalGraph V) (N : ModalGraph W) (E : V → W → Prop)
    (L : V → W → Prop) : Prop where
  sub : ∀ a b, L a b → E a b
  forth : ∀ a b, L a b → ∀ a', M.must a a' → ∃ b', N.may b b' ∧ L a' b'
  back : ∀ a b, L a b → ∀ b', N.must b b' → ∃ a', M.may a a' ∧ L a' b'

/-- The greatest modal bisimulation inside `E`. -/
def ModalBisimilar (M : ModalGraph V) (N : ModalGraph W) (E : V → W → Prop) (a : V) (b : W) :
    Prop :=
  ∃ L, IsModalBisim M N E L ∧ L a b

variable {M : ModalGraph V} {N : ModalGraph W} {E : V → W → Prop}

theorem isModalBisim_modalBisimilar : IsModalBisim M N E (ModalBisimilar M N E) where
  sub _ _ := fun ⟨_, hL, h⟩ => hL.sub _ _ h
  forth a b := fun ⟨L, hL, h⟩ a' ha' =>
    let ⟨b', hb', h'⟩ := hL.forth a b h a' ha'
    ⟨b', hb', L, hL, h'⟩
  back a b := fun ⟨L, hL, h⟩ b' hb' =>
    let ⟨a', ha', h'⟩ := hL.back a b h b' hb'
    ⟨a', ha', L, hL, h'⟩

theorem IsModalBisim.mono {E' : V → W → Prop} {L : V → W → Prop} (h : IsModalBisim M N E L)
    (hE : ∀ a b, E a b → E' a b) : IsModalBisim M N E' L :=
  ⟨fun a b hab => hE a b (h.sub a b hab), h.forth, h.back⟩

/-- On concrete graphs, modal bisimulation is bisimulation. -/
theorem isModalBisim_ofDigraph {G : Digraph V} {H : Digraph W} {R : V → W → Prop} :
    IsModalBisim (.ofDigraph G) (.ofDigraph H) E R ↔ IsBisim G H E R :=
  ⟨fun h => ⟨h.sub, h.forth, h.back⟩, fun h => ⟨h.sub, h.forth, h.back⟩⟩

theorem modalBisimilar_ofDigraph {G : Digraph V} {H : Digraph W} {a : V} {b : W} :
    ModalBisimilar (.ofDigraph G) (.ofDigraph H) E a b ↔ Bisimilar G H E a b :=
  ⟨fun ⟨L, h, hab⟩ => ⟨L, isModalBisim_ofDigraph.1 h, hab⟩,
    fun ⟨L, h, hab⟩ => ⟨L, isModalBisim_ofDigraph.2 h, hab⟩⟩

/-- The image of a relation under a pair of abstractions. -/
def imageRel (α : V → A) (β : W → B) (R : V → W → Prop) : A → B → Prop :=
  fun p q => ∃ a b, α a = p ∧ β b = q ∧ R a b

/-- **Abstraction is sound.** The image of a modal bisimulation is a modal
bisimulation between the block graphs, inside the image of `E`. -/
theorem IsModalBisim.map (α : V → A) (β : W → B) {L : V → W → Prop}
    (h : IsModalBisim M N E L) :
    IsModalBisim (M.abstract α) (N.abstract β) (imageRel α β E) (imageRel α β L) where
  sub := by
    rintro _ _ ⟨a, b, rfl, rfl, hab⟩
    exact ⟨a, b, rfl, rfl, h.sub a b hab⟩
  forth := by
    rintro _ _ ⟨a, b, rfl, rfl, hab⟩ p' hmust
    obtain ⟨y, rfl, hy⟩ := hmust a rfl
    obtain ⟨b', hb', h'⟩ := h.forth a b hab y hy
    exact ⟨β b', ⟨b, b', rfl, rfl, hb'⟩, y, b', rfl, rfl, h'⟩
  back := by
    rintro _ _ ⟨a, b, rfl, rfl, hab⟩ q' hmust
    obtain ⟨y, rfl, hy⟩ := hmust b rfl
    obtain ⟨a', ha', h'⟩ := h.back a b hab y hy
    exact ⟨α a', ⟨a, a', rfl, rfl, ha'⟩, a', y, rfl, rfl, h'⟩

/-- Bisimilar nodes have modally bisimilar blocks. -/
theorem ModalBisimilar.map (α : V → A) (β : W → B) {a : V} {b : W}
    (h : ModalBisimilar M N E a b) :
    ModalBisimilar (M.abstract α) (N.abstract β) (imageRel α β E) (α a) (β b) :=
  let ⟨_, hL, hab⟩ := h
  ⟨_, hL.map α β, a, b, rfl, rfl, hab⟩

/-- `E` pruned by the abstract verdict: keep `(a, b)` only if its blocks are
modally bisimilar. -/
def pruneRel (M : ModalGraph V) (N : ModalGraph W) (E : V → W → Prop) (α : V → A)
    (β : W → B) : V → W → Prop :=
  fun a b => E a b ∧ ModalBisimilar (M.abstract α) (N.abstract β) (imageRel α β E) (α a) (β b)

/-- **Pruning loses nothing.** The greatest modal bisimulation inside `E` equals
the one inside the pruned relation. Since the abstract problem has the same
shape, this step can be iterated up any hierarchy of abstractions. -/
theorem modalBisimilar_iff_prune (α : V → A) (β : W → B) {a : V} {b : W} :
    ModalBisimilar M N E a b ↔ ModalBisimilar M N (pruneRel M N E α β) a b := by
  constructor
  · intro h
    refine ⟨ModalBisimilar M N E, ⟨fun a b hab => ⟨isModalBisim_modalBisimilar.sub a b hab,
      hab.map α β⟩, isModalBisim_modalBisimilar.forth, isModalBisim_modalBisimilar.back⟩, h⟩
  · rintro ⟨L, hL, hab⟩
    exact ⟨L, hL.mono fun _ _ h => h.1, hab⟩

/-- **Pruning for concrete graphs.** Bisimilarity inside `E` is unchanged when
`E` is restricted to pairs whose blocks are modally bisimilar. -/
theorem bisimilar_iff_prune (G : Digraph V) (H : Digraph W) (α : V → A) (β : W → B)
    {a : V} {b : W} :
    Bisimilar G H E a b ↔
      Bisimilar G H (pruneRel (.ofDigraph G) (.ofDigraph H) E α β) a b := by
  rw [← modalBisimilar_ofDigraph, ← modalBisimilar_ofDigraph]
  exact modalBisimilar_iff_prune α β

/-- **Two-level hierarchy.** Coarser blocks `γ`, `δ` prune the block-level
problem before it is used to prune the concrete one; nothing is lost. -/
theorem bisimilar_iff_prune_two_levels {C D : Type*} (G : Digraph V) (H : Digraph W)
    (α : V → A) (β : W → B) (γ : A → C) (δ : B → D) {a : V} {b : W} :
    Bisimilar G H E a b ↔
      E a b ∧
      ModalBisimilar ((ModalGraph.ofDigraph G).abstract α) ((ModalGraph.ofDigraph H).abstract β)
        (pruneRel ((ModalGraph.ofDigraph G).abstract α) ((ModalGraph.ofDigraph H).abstract β)
          (imageRel α β E) γ δ) (α a) (β b) ∧
      Bisimilar G H (pruneRel (.ofDigraph G) (.ofDigraph H) E α β) a b := by
  constructor
  · intro h
    have h' := (bisimilar_iff_prune G H α β).1 h
    refine ⟨(isBisim_bisimilar G H E).sub a b h, ?_, h'⟩
    exact (modalBisimilar_iff_prune γ δ).1
      ((modalBisimilar_ofDigraph.2 h).map α β)
  · rintro ⟨-, -, h⟩
    exact (bisimilar_iff_prune G H α β).2 h

end MetaGraph
