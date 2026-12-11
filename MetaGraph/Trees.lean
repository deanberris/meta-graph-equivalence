import MetaGraph.Counting
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Counting bisimulation decides isomorphism of rooted trees

An *out-tree* rooted at `r` is a digraph in which `r` has no parent, every node
has at most one parent, and every node is reachable from `r`. (Infinite and
infinitely branching trees are allowed.)

Main result (`tree_iso_iff_countingBisimilar`): for out-trees `G` (root `r`)
and `H` (root `s`),

  `Nonempty (Iso G H E) ↔ CountingBisimilar G H E r s`.

So on rooted trees the *bijection search* disappears: the counting fixpoint on
the meta-graph alone decides isomorphism. The proof builds the isomorphism
top-down: starting from `(r, s)`, follow the local successor bijections
provided by the counting bisimulation (`TreeMatch`). Unique parents make the
result a function and injective; reachability makes it total and surjective.

`plain_bisim_insufficient_on_trees` shows that the counting condition matters
even here: a root with one leaf child and a root with two leaf children are
(plainly) bisimilar but not isomorphic.
-/

namespace MetaGraph

variable {V W : Type*}

/-- `G` is an out-tree rooted at `r`. -/
structure IsOutTree (G : Digraph V) (r : V) : Prop where
  root_no_parent : ∀ x, ¬ G.Adj x r
  unique_parent : ∀ x x' y, G.Adj x y → G.Adj x' y → x = x'
  reach : ∀ y, Relation.ReflTransGen G.Adj r y

variable {G : Digraph V} {H : Digraph W} {E : V → W → Prop}

/-- The matching built top-down from the roots, following the chosen local
bijections `σ`. -/
inductive TreeMatch (G : Digraph V) (H : Digraph W) (r : V) (s : W) (R : V → W → Prop)
    (σ : ∀ a b, R a b → succ G a ≃ succ H b) : V → W → Prop
  | root : TreeMatch G H r s R σ r s
  | step {p : V} {q : W} {x : V} (hpq : TreeMatch G H r s R σ p q) (h : R p q)
      (hx : G.Adj p x) : TreeMatch G H r s R σ x (σ p q h ⟨x, hx⟩).1

namespace TreeMatch

variable {r : V} {s : W} {R : V → W → Prop} {σ : ∀ a b, R a b → succ G a ≃ succ H b}

theorem inv {x : V} {y : W} (h : TreeMatch G H r s R σ x y) :
    (x = r ∧ y = s) ∨
      ∃ (p : V) (q : W) (hR : R p q) (hx : G.Adj p x),
        TreeMatch G H r s R σ p q ∧ (σ p q hR ⟨x, hx⟩).1 = y := by
  cases h with
  | root => exact Or.inl ⟨rfl, rfl⟩
  | step hpq hR hx => exact Or.inr ⟨_, _, hR, hx, hpq, rfl⟩

theorem sub (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1) (hrs : R r s) {x : V} {y : W}
    (h : TreeMatch G H r s R σ x y) : R x y := by
  induction h with
  | root => exact hrs
  | step _ hR hx _ => exact hσ _ _ hR ⟨_, hx⟩

theorem functional (hG : IsOutTree G r) {x : V} {y : W} (h : TreeMatch G H r s R σ x y) :
    ∀ y', TreeMatch G H r s R σ x y' → y = y' := by
  induction h with
  | root =>
    intro y' h2
    rcases h2.inv with ⟨-, rfl⟩ | ⟨p, q, hR, hx, -, -⟩
    · rfl
    · exact absurd hx (hG.root_no_parent p)
  | @step p q x hpq hR hx ih =>
    intro y' h2
    rcases h2.inv with ⟨rfl, -⟩ | ⟨p', q', hR', hx', hpq', rfl⟩
    · exact absurd hx (hG.root_no_parent p)
    · obtain rfl := hG.unique_parent _ _ _ hx hx'
      obtain rfl := ih _ hpq'
      rfl

theorem injective (hH : IsOutTree H s) {x : V} {y : W} (h : TreeMatch G H r s R σ x y) :
    ∀ x', TreeMatch G H r s R σ x' y → x = x' := by
  induction h with
  | root =>
    intro x' h2
    rcases h2.inv with ⟨rfl, -⟩ | ⟨p, q, hR, hx, -, hy⟩
    · rfl
    · have hq := (σ p q hR ⟨x', hx⟩).2
      rw [hy] at hq
      exact absurd hq (hH.root_no_parent q)
  | @step p q x hpq hR hx ih =>
    intro x' h2
    rcases h2.inv with ⟨-, hy⟩ | ⟨p', q', hR', hx', hpq', hy⟩
    · have hq := (σ p q hR ⟨x, hx⟩).2
      rw [hy] at hq
      exact absurd hq (hH.root_no_parent q)
    · have h1 := (σ p' q' hR' ⟨x', hx'⟩).2
      rw [hy] at h1
      obtain rfl := hH.unique_parent _ _ _ h1 (σ p q hR ⟨x, hx⟩).2
      obtain rfl := ih _ hpq'
      have := (σ _ _ hR).injective (Subtype.ext hy)
      exact (congrArg Subtype.val this).symm

theorem total (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1) (hrs : R r s)
    (hG : IsOutTree G r) (x : V) : ∃ y, TreeMatch G H r s R σ x y := by
  induction hG.reach x with
  | refl => exact ⟨s, .root⟩
  | tail _ hbc ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨_, .step hy (hy.sub hσ hrs) hbc⟩

/-- The matching hits every successor of a matched node of `H`. -/
theorem back_step (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1) (hrs : R r s)
    {p : V} {q : W} (hpq : TreeMatch G H r s R σ p q) {y : W} (hy : H.Adj q y) :
    ∃ x, G.Adj p x ∧ TreeMatch G H r s R σ x y := by
  have hR := hpq.sub hσ hrs
  obtain ⟨z, hz⟩ : ∃ z, σ p q hR z = ⟨y, hy⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
  have h := TreeMatch.step (σ := σ) hpq hR z.2
  simp only [Subtype.coe_eta, hz] at h
  exact ⟨z.1, z.2, h⟩

theorem surjective (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1) (hrs : R r s)
    (hH : IsOutTree H s) (y : W) : ∃ x, TreeMatch G H r s R σ x y := by
  induction hH.reach y with
  | refl => exact ⟨r, .root⟩
  | tail _ hbc ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨z, -, hz⟩ := hx.back_step hσ hrs hbc
    exact ⟨z, hz⟩

theorem isBisim (hσ : ∀ a b (h : R a b) x, R x.1 (σ a b h x).1) (hrs : R r s)
    (hR : IsCountingBisim G H E R) : IsBisim G H E (TreeMatch G H r s R σ) where
  sub a b h := hR.sub a b (h.sub hσ hrs)
  forth _ _ h x hx :=
    ⟨_, (σ _ _ (h.sub hσ hrs) ⟨x, hx⟩).2, .step h (h.sub hσ hrs) hx⟩
  back _ _ h _ hy := h.back_step hσ hrs hy

end TreeMatch

/-- **Counting bisimilar roots ⇒ isomorphic trees.** -/
theorem iso_of_countingBisimilar_roots {r : V} {s : W} (hG : IsOutTree G r)
    (hH : IsOutTree H s) (h : CountingBisimilar G H E r s) : Nonempty (Iso G H E) := by
  obtain ⟨R, hR, hrs⟩ := h
  choose σ hσ using hR.matching
  refine iso_iff_bisim_bijectiveRel.2 ⟨_, TreeMatch.isBisim (σ := σ) hσ hrs hR, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := TreeMatch.total (H := H) (σ := σ) hσ hrs hG x
    exact ⟨y, hy, fun y' hy' => (hy.functional hG y' hy').symm⟩
  · intro y
    obtain ⟨x, hx⟩ := TreeMatch.surjective (σ := σ) hσ hrs hH y
    exact ⟨x, hx, fun x' hx' => (hx.injective hH x' hx').symm⟩

/-- An isomorphism of out-trees maps the root to the root. -/
theorem Iso.map_root {r : V} {s : W} (hH : IsOutTree H s) (hG : IsOutTree G r)
    (f : Iso G H E) : f.toEquiv r = s := by
  rcases Relation.ReflTransGen.cases_tail (hH.reach (f.toEquiv r)) with h | ⟨b, -, hb⟩
  · exact h
  · have hb' : H.Adj (f.toEquiv (f.toEquiv.symm b)) (f.toEquiv r) := by simpa using hb
    exact absurd ((f.map_adj _ _).2 hb') (hG.root_no_parent _)

/-- **Isomorphism of rooted trees is decided by counting bisimilarity of the
roots** (no bijection search needed). -/
theorem tree_iso_iff_countingBisimilar {r : V} {s : W} (hG : IsOutTree G r)
    (hH : IsOutTree H s) : Nonempty (Iso G H E) ↔ CountingBisimilar G H E r s := by
  refine ⟨fun ⟨f⟩ => ?_, iso_of_countingBisimilar_roots hG hH⟩
  have := f.countingBisimilar r
  rwa [f.map_root hH hG] at this

namespace Counterexample

/-- A root `0` with a single leaf child `1`. -/
def path2 : Digraph (Fin 2) where
  Adj a b := a = 0 ∧ b = 1

/-- A root `0` with two leaf children `1`, `2`. -/
def star3 : Digraph (Fin 3) where
  Adj a b := a = 0 ∧ b ≠ 0

theorem isOutTree_path2 : IsOutTree path2 0 where
  root_no_parent x h := absurd h.2 (by decide)
  unique_parent _ _ _ h h' := h.1.trans h'.1.symm
  reach y := by
    fin_cases y
    · exact .refl
    · exact .single (r := path2.Adj) ⟨rfl, rfl⟩

theorem isOutTree_star3 : IsOutTree star3 0 where
  root_no_parent x h := h.2 rfl
  unique_parent _ _ _ h h' := h.1.trans h'.1.symm
  reach y := by
    fin_cases y
    · exact .refl
    · exact .single (r := star3.Adj) ⟨rfl, by decide⟩
    · exact .single (r := star3.Adj) ⟨rfl, by decide⟩

theorem path2_star3_bisimilar : Bisimilar path2 star3 labelEq 0 0 :=
  IsBisim.le_bisimilar (R := fun a b => (a = 0 ↔ b = 0))
    ⟨fun a b _ => labelEq_true a b,
      by
        rintro a b hab a' ⟨rfl, rfl⟩
        exact ⟨1, ⟨hab.1 rfl, by decide⟩, ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩,
      by
        rintro a b hab b' ⟨rfl, hb'⟩
        exact ⟨1, ⟨hab.2 rfl, rfl⟩, ⟨fun h => absurd h (by decide), fun h => absurd h hb'⟩⟩⟩
    ⟨fun _ => rfl, fun _ => rfl⟩

theorem path2_star3_not_iso : ¬ Nonempty (Iso path2 star3 labelEq) := by
  rintro ⟨f⟩
  exact absurd (Fintype.card_congr f.toEquiv) (by simp)

/-- **Plain bisimulation does not decide tree isomorphism**, but counting does:
the roots of `path2` and `star3` are bisimilar, yet not counting bisimilar. -/
theorem plain_bisim_insufficient_on_trees :
    Bisimilar path2 star3 labelEq 0 0 ∧ ¬ CountingBisimilar path2 star3 labelEq 0 0 :=
  ⟨path2_star3_bisimilar, fun h =>
    path2_star3_not_iso (iso_of_countingBisimilar_roots isOutTree_path2 isOutTree_star3 h)⟩

end Counterexample

end MetaGraph
