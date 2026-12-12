import MetaGraph.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Quot

/-!
# Strongly connected components

For graphs with cycles (recursion, loops kept as back edges) the usual
reduction is to the strongly connected components: contract each component
to a point and what is left, the condensation, has no cycles.

Proved here, for any graphs and any equivalence function `E`:

* `Iso.sc_iff`: an isomorphism carries components onto components: two
  nodes are in one component exactly when their images are.
* `Iso.condensation`: so isomorphic graphs have isomorphic condensations.
  The condensation can be compared first, by the methods for acyclic
  graphs, and a difference there settles the question.
* `condensation_antisymm`: the condensation has no cycle through two
  distinct components.
* `IsBisim.reach_forth` / `reach_back`: a bisimulation matches paths, not
  only edges.
* `sc_map_of_functional_bisim`: a map whose graph is a bisimulation (the
  quotient map onto a bisimulation quotient is one) sends each component
  into one component. Cycles go to cycles; several components may merge.

A bisimulation that is not a map need not preserve components: a self-loop
is bisimilar to an infinite path. So for cyclic graphs isomorphism
preserves the components exactly, and bisimulation preserves them in one
direction, along the quotient map.
-/

namespace MetaGraph

open Relation

variable {V W : Type*}

/-- `u` and `v` are in one strongly connected component. -/
def SC (G : Digraph V) (u v : V) : Prop :=
  ReflTransGen G.Adj u v ∧ ReflTransGen G.Adj v u

theorem SC.refl (G : Digraph V) (u : V) : SC G u u := ⟨.refl, .refl⟩

theorem SC.symm {G : Digraph V} {u v : V} (h : SC G u v) : SC G v u := ⟨h.2, h.1⟩

theorem SC.trans {G : Digraph V} {u v w : V} (h : SC G u v) (h' : SC G v w) : SC G u w :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- The components, as a setoid. -/
def scSetoid (G : Digraph V) : Setoid V :=
  ⟨SC G, SC.refl G, SC.symm, SC.trans⟩

variable {G : Digraph V} {H : Digraph W} {E : V → W → Prop}

theorem Iso.reach (f : Iso G H E) {a a' : V} (h : ReflTransGen G.Adj a a') :
    ReflTransGen H.Adj (f.toEquiv a) (f.toEquiv a') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ((f.map_adj _ _).mp hstep)

theorem Iso.reach_iff (f : Iso G H E) (a a' : V) :
    ReflTransGen G.Adj a a' ↔ ReflTransGen H.Adj (f.toEquiv a) (f.toEquiv a') := by
  refine ⟨f.reach, fun h => ?_⟩
  have key : ∀ b b', ReflTransGen H.Adj b b' →
      ReflTransGen G.Adj (f.toEquiv.symm b) (f.toEquiv.symm b') := by
    intro b b' hb
    induction hb with
    | refl => exact .refl
    | @tail c d _ hstep ih =>
      refine ih.tail ((f.map_adj _ _).mpr ?_)
      have h1 : f.toFun (f.toEquiv.symm c) = c := f.toEquiv.apply_symm_apply c
      have h2 : f.toFun (f.toEquiv.symm d) = d := f.toEquiv.apply_symm_apply d
      rw [h1, h2]; exact hstep
  simpa using key _ _ h

/-- **An isomorphism carries components onto components.** -/
theorem Iso.sc_iff (f : Iso G H E) (u v : V) :
    SC G u v ↔ SC H (f.toEquiv u) (f.toEquiv v) :=
  and_congr (f.reach_iff u v) (f.reach_iff v u)

/-- The condensation: one node per component, an edge between two distinct
components when some edge of the graph goes from one to the other. -/
def condensation (G : Digraph V) : Digraph (Quotient (scSetoid G)) where
  Adj c d := c ≠ d ∧ ∃ u v, Quotient.mk (scSetoid G) u = c ∧ Quotient.mk (scSetoid G) v = d ∧
    G.Adj u v

/-- The map on components induced by an isomorphism. -/
def Iso.scEquiv (f : Iso G H E) : Quotient (scSetoid G) ≃ Quotient (scSetoid H) :=
  Quotient.congr f.toEquiv fun u v => f.sc_iff u v

@[simp]
theorem Iso.scEquiv_mk (f : Iso G H E) (u : V) :
    f.scEquiv (Quotient.mk (scSetoid G) u) = Quotient.mk (scSetoid H) (f.toEquiv u) := rfl

/-- **Isomorphic graphs have isomorphic condensations.** Two components may
be matched when they contain a pair of nodes `E` allows. -/
def Iso.condensation (f : Iso G H E) :
    Iso (condensation G) (condensation H)
      (fun c d => ∃ a b, Quotient.mk (scSetoid G) a = c ∧ Quotient.mk (scSetoid H) b = d ∧
        E a b) where
  toEquiv := f.scEquiv
  map_adj := by
    intro c d
    show (MetaGraph.condensation G).Adj c d ↔
      (MetaGraph.condensation H).Adj (f.scEquiv c) (f.scEquiv d)
    constructor
    · rintro ⟨hne, u, v, rfl, rfl, huv⟩
      exact ⟨fun e => hne (f.scEquiv.injective e), f.toEquiv u, f.toEquiv v, rfl, rfl,
        (f.map_adj u v).mp huv⟩
    · rintro ⟨hne, x, y, hx, hy, hxy⟩
      refine ⟨fun e => hne (by rw [e]), f.toEquiv.symm x, f.toEquiv.symm y, ?_, ?_, ?_⟩
      · apply f.scEquiv.injective; rw [← hx]; simp
      · apply f.scEquiv.injective; rw [← hy]; simp
      · refine (f.map_adj _ _).mpr ?_
        have h1 : f.toFun (f.toEquiv.symm x) = x := f.toEquiv.apply_symm_apply x
        have h2 : f.toFun (f.toEquiv.symm y) = y := f.toEquiv.apply_symm_apply y
        rw [h1, h2]; exact hxy
  compat := by
    intro c
    induction c using Quotient.inductionOn with
    | _ a => exact ⟨a, f.toEquiv a, rfl, rfl, f.compat a⟩

/-- A path in the condensation is a path in the graph, between any
representatives. -/
theorem condensation_reach {c d : Quotient (scSetoid G)}
    (h : ReflTransGen (condensation G).Adj c d) :
    ∀ u v, Quotient.mk (scSetoid G) u = c → Quotient.mk (scSetoid G) v = d →
      ReflTransGen G.Adj u v := by
  induction h with
  | refl =>
    intro u v hu hv
    exact (Quotient.exact (hu.trans hv.symm) : SC G u v).1
  | tail _ hstep ih =>
    intro u v hu hv
    obtain ⟨-, x, y, hx, hy, hxy⟩ := hstep
    have h1 := ih u x hu hx
    have h2 : SC G y v := Quotient.exact (hy.trans hv.symm)
    exact (h1.tail hxy).trans h2.1

/-- **The condensation has no cycle through two distinct components.** -/
theorem condensation_antisymm {c d : Quotient (scSetoid G)}
    (h : ReflTransGen (condensation G).Adj c d) (h' : ReflTransGen (condensation G).Adj d c) :
    c = d := by
  induction c using Quotient.inductionOn with
  | _ u =>
    induction d using Quotient.inductionOn with
    | _ v =>
      exact Quotient.sound ⟨condensation_reach h u v rfl rfl, condensation_reach h' v u rfl rfl⟩

/-- A bisimulation matches paths. -/
theorem IsBisim.reach_forth {R : V → W → Prop} (hR : IsBisim G H E R) {a a' : V} {b : W}
    (hab : R a b) (h : ReflTransGen G.Adj a a') :
    ∃ b', ReflTransGen H.Adj b b' ∧ R a' b' := by
  induction h with
  | refl => exact ⟨b, .refl, hab⟩
  | tail _ hstep ih =>
    obtain ⟨b₁, hb₁, hr₁⟩ := ih
    obtain ⟨b₂, hb₂, hr₂⟩ := hR.forth _ _ hr₁ _ hstep
    exact ⟨b₂, hb₁.tail hb₂, hr₂⟩

theorem IsBisim.reach_back {R : V → W → Prop} (hR : IsBisim G H E R) {a : V} {b b' : W}
    (hab : R a b) (h : ReflTransGen H.Adj b b') :
    ∃ a', ReflTransGen G.Adj a a' ∧ R a' b' := by
  induction h with
  | refl => exact ⟨a, .refl, hab⟩
  | tail _ hstep ih =>
    obtain ⟨a₁, ha₁, hr₁⟩ := ih
    obtain ⟨a₂, ha₂, hr₂⟩ := hR.back _ _ hr₁ _ hstep
    exact ⟨a₂, ha₁.tail ha₂, hr₂⟩

/-- **A map that is a bisimulation sends each component into one component.** -/
theorem sc_map_of_functional_bisim {f : V → W} (hf : IsBisim G H E fun a b => f a = b)
    {u v : V} (h : SC G u v) : SC H (f u) (f v) := by
  obtain ⟨b, hb, rfl⟩ := hf.reach_forth (rfl : f u = f u) h.1
  obtain ⟨b', hb', hb'e⟩ := hf.reach_forth (rfl : f v = f v) h.2
  exact ⟨hb, hb'e ▸ hb'⟩

/-- So it induces a map on components. -/
def scMap {f : V → W} (hf : IsBisim G H E fun a b => f a = b) :
    Quotient (scSetoid G) → Quotient (scSetoid H) :=
  Quotient.map f fun _ _ h => sc_map_of_functional_bisim hf h

end MetaGraph
