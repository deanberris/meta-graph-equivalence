import MetaGraph.Trees
import Mathlib.Logic.Equiv.Option

/-!
# Rooted forests: no search either (issue #13)

An *out-forest* is a digraph in which every node has at most one parent and
is reachable from some root (a node with no parent).

* `addRoot G` puts a fresh super-root `none` above every root of `G`. It turns
  an out-forest into an out-tree (`isOutTree_addRoot`), and isomorphisms of
  forests correspond exactly to isomorphisms of the rooted trees
  (`Iso.addRoot`, `Iso.ofAddRoot`).
* `forest_iso_iff_countingBisimilar`: forests are isomorphic iff their
  super-roots are counting bisimilar. By the tree theorem, this needs no
  search.
* `forest_iso_iff_roots` restates this with no super-root: `G ≅ H` iff some
  bijection between the roots of `G` and the roots of `H` pairs only counting
  bisimilar roots. Within each counting class, that is the condition "equally
  many roots on both sides", which can be checked by counting.
-/

namespace MetaGraph

variable {V W : Type*} {G : Digraph V} {H : Digraph W} {E : V → W → Prop}

/-- `a` has no parent in `G`. -/
def IsRoot (G : Digraph V) (a : V) : Prop := ∀ x, ¬ G.Adj x a

/-- `G` is an out-forest. -/
structure IsOutForest (G : Digraph V) : Prop where
  unique_parent : ∀ x x' y, G.Adj x y → G.Adj x' y → x = x'
  reach : ∀ y, ∃ r, IsRoot G r ∧ Relation.ReflTransGen G.Adj r y

/-- `G` with a fresh super-root `none` whose children are the roots of `G`. -/
def addRoot (G : Digraph V) : Digraph (Option V) where
  Adj x y := match x, y with
    | none, some a => IsRoot G a
    | some a, some a' => G.Adj a a'
    | _, _ => False

/-- `E` extended to the super-roots: they match each other and nothing else. -/
def optionRel (E : V → W → Prop) : Option V → Option W → Prop
  | none, none => True
  | some a, some b => E a b
  | _, _ => False

theorem isOutTree_addRoot (hG : IsOutForest G) : IsOutTree (addRoot G) none where
  root_no_parent x h := by cases x <;> exact h
  unique_parent x x' y h1 h2 := by
    rcases y with _ | c
    · cases x <;> exact h1.elim
    · rcases x with _ | p <;> rcases x' with _ | p'
      · rfl
      · exact (h1 p' h2).elim
      · exact (h2 p h1).elim
      · exact congrArg some (hG.unique_parent p p' c h1 h2)
  reach y := by
    rcases y with _ | c
    · exact Relation.ReflTransGen.refl
    · obtain ⟨r, hr, hrc⟩ := hG.reach c
      have lift : ∀ y, Relation.ReflTransGen G.Adj r y →
          Relation.ReflTransGen (addRoot G).Adj (some r) (some y) := by
        intro y h
        induction h with
        | refl => exact .refl
        | tail _ hbc ih => exact ih.tail hbc
      exact Relation.ReflTransGen.head (b := some r) hr (lift c hrc)

/-- Isomorphisms preserve being a root. -/
theorem Iso.isRoot_iff (f : Iso G H E) (a : V) : IsRoot G a ↔ IsRoot H (f.toEquiv a) := by
  constructor
  · intro hr y hy
    apply hr (f.toEquiv.symm y)
    have : H.Adj (f.toEquiv (f.toEquiv.symm y)) (f.toEquiv a) := by simpa using hy
    exact (f.map_adj _ _).2 this
  · intro hr x hx
    exact hr (f.toEquiv x) ((f.map_adj x a).1 hx)

/-- An isomorphism of forests extends to the super-rooted trees. -/
def Iso.addRoot (f : Iso G H E) : Iso (MetaGraph.addRoot G) (MetaGraph.addRoot H) (optionRel E) where
  toEquiv := f.toEquiv.optionCongr
  map_adj x y := by
    rcases x with _ | a <;> rcases y with _ | a'
    · exact Iff.rfl
    · exact f.isRoot_iff a'
    · exact Iff.rfl
    · exact f.map_adj a a'
  compat x := by
    rcases x with _ | a
    · trivial
    · exact f.compat a

/-- An isomorphism of the super-rooted trees restricts to the forests. -/
def Iso.ofAddRoot (F : Iso (MetaGraph.addRoot G) (MetaGraph.addRoot H) (optionRel E)) :
    Iso G H E :=
  have hnone : F.toEquiv none = none := by
    have h := F.compat none
    change optionRel E none (F.toEquiv none) at h
    cases hb : F.toEquiv none with
    | none => rfl
    | some b => rw [hb] at h; simp [optionRel] at h
  have key : ∀ a, some (Equiv.removeNone F.toEquiv a) = F.toEquiv (some a) := fun a =>
    Equiv.removeNone_some _ (Option.ne_none_iff_exists'.mp (fun h =>
      Option.some_ne_none a (F.toEquiv.injective (h.trans hnone.symm))))
  { toEquiv := Equiv.removeNone F.toEquiv
    map_adj := fun a a' => by
      have := F.map_adj (some a) (some a')
      change _ ↔ (MetaGraph.addRoot H).Adj (F.toEquiv (some a)) (F.toEquiv (some a')) at this
      rw [← key a, ← key a'] at this
      exact this
    compat := fun a => by
      have := F.compat (some a)
      change optionRel E (some a) (F.toEquiv (some a)) at this
      rw [← key a] at this
      exact this }

/-- **Forest isomorphism is counting bisimilarity of the super-roots.** -/
theorem forest_iso_iff_countingBisimilar (hG : IsOutForest G) (hH : IsOutForest H) :
    Nonempty (Iso G H E) ↔
      CountingBisimilar (addRoot G) (addRoot H) (optionRel E) none none := by
  rw [← tree_iso_iff_countingBisimilar (isOutTree_addRoot hG) (isOutTree_addRoot hH)]
  exact ⟨fun ⟨f⟩ => ⟨f.addRoot⟩, fun ⟨F⟩ => ⟨F.ofAddRoot⟩⟩

/-! ### Without the super-root -/

/-- The successors of a node of `G`, inside `addRoot G`. -/
def succAddRootSome (G : Digraph V) (a : V) : succ (addRoot G) (some a) ≃ succ G a where
  toFun x := match x with
    | ⟨some a', h⟩ => ⟨a', h⟩
    | ⟨none, h⟩ => h.elim
  invFun x := ⟨some x.1, x.2⟩
  left_inv x := by
    rcases x with ⟨_ | _, h⟩
    · exact h.elim
    · rfl
  right_inv _ := rfl

/-- The children of the super-root are the roots of `G`. -/
def succAddRootNone (G : Digraph V) : succ (addRoot G) none ≃ {r // IsRoot G r} where
  toFun x := match x with
    | ⟨some r, h⟩ => ⟨r, h⟩
    | ⟨none, h⟩ => h.elim
  invFun x := ⟨some x.1, x.2⟩
  left_inv x := by
    rcases x with ⟨_ | _, h⟩
    · exact h.elim
    · rfl
  right_inv _ := rfl

/-- Counting bisimilarity of ordinary nodes is unchanged by adding super-roots. -/
theorem countingBisimilar_addRoot_some {a : V} {b : W} :
    CountingBisimilar (addRoot G) (addRoot H) (optionRel E) (some a) (some b) ↔
      CountingBisimilar G H E a b := by
  constructor
  · rintro ⟨R, hR, hab⟩
    refine IsCountingBisim.le_countingBisimilar (R := fun a b => R (some a) (some b))
      ⟨fun a b h => hR.sub _ _ h, fun a b h => ?_⟩ hab
    obtain ⟨σ, hσ⟩ := hR.matching _ _ h
    refine ⟨(succAddRootSome G a).symm.trans (σ.trans (succAddRootSome H b)), fun x => ?_⟩
    have hx := hσ ((succAddRootSome G a).symm x)
    generalize hy : σ ((succAddRootSome G a).symm x) = y at hx
    rcases y with ⟨_ | b', hb'⟩
    · exact hb'.elim
    · simp only [Equiv.trans_apply, hy]
      exact hx
  · rintro ⟨R, hR, hab⟩
    refine IsCountingBisim.le_countingBisimilar
      (R := fun x y => ∃ a b, x = some a ∧ y = some b ∧ R a b) ⟨?_, ?_⟩ ⟨a, b, rfl, rfl, hab⟩
    · rintro _ _ ⟨a, b, rfl, rfl, h⟩
      exact hR.sub a b h
    · rintro _ _ ⟨a, b, rfl, rfl, h⟩
      obtain ⟨σ, hσ⟩ := hR.matching a b h
      refine ⟨(succAddRootSome G a).trans (σ.trans (succAddRootSome H b).symm), fun x => ?_⟩
      rcases x with ⟨_ | a', hx⟩
      · exact hx.elim
      · exact ⟨_, _, rfl, rfl, hσ ⟨a', hx⟩⟩

/-- **Forest isomorphism without search.** Two out-forests are isomorphic iff
some bijection between their roots pairs only counting bisimilar roots. -/
theorem forest_iso_iff_roots (hG : IsOutForest G) (hH : IsOutForest H) :
    Nonempty (Iso G H E) ↔
      ∃ σ : {r // IsRoot G r} ≃ {s // IsRoot H s}, ∀ r, CountingBisimilar G H E r.1 (σ r).1 := by
  rw [forest_iso_iff_countingBisimilar hG hH]
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := isCountingBisim_countingBisimilar.matching _ _ h
    refine ⟨(succAddRootNone G).symm.trans (σ.trans (succAddRootNone H)), fun r => ?_⟩
    have hx := hσ ((succAddRootNone G).symm r)
    generalize hy : σ ((succAddRootNone G).symm r) = y at hx
    rcases y with ⟨_ | s, hs⟩
    · exact hs.elim
    · simp only [Equiv.trans_apply, hy]
      exact countingBisimilar_addRoot_some.1 hx
  · rintro ⟨σ, hσ⟩
    refine IsCountingBisim.le_countingBisimilar
      (R := fun x y => (x = none ∧ y = none) ∨
        CountingBisimilar (addRoot G) (addRoot H) (optionRel E) x y) ⟨?_, ?_⟩ (Or.inl ⟨rfl, rfl⟩)
    · rintro x y (⟨rfl, rfl⟩ | h)
      · trivial
      · exact isCountingBisim_countingBisimilar.sub _ _ h
    · rintro x y (⟨rfl, rfl⟩ | h)
      · refine ⟨(succAddRootNone G).trans (σ.trans (succAddRootNone H).symm), fun x => ?_⟩
        rcases x with ⟨_ | r, hr⟩
        · exact hr.elim
        · exact Or.inr (countingBisimilar_addRoot_some.2 (hσ ⟨r, hr⟩))
      · obtain ⟨τ, hτ⟩ := isCountingBisim_countingBisimilar.matching _ _ h
        exact ⟨τ, fun x => Or.inr (hτ x)⟩

end MetaGraph
