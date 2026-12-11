import MetaGraph.MixedTies

/-!
# The general pattern: graphs as coalgebras of a shape

The earlier files prove the same three facts four times: for successor
*sets* (bisimulation), successor *multisets* (counting bisimulation),
successor *tuples* (ports) and the *mixed* case. This file states the
pattern once.

A `Shape` says what a node sees of its successors: a type `F X` of
observations over `X`, how to rename them (`map`), which elements occur
(`mem`), and when two observations count as the same (`sim`). A graph is
then a map `out : V → F V` (a coalgebra). The four cases are four shapes:

| shape | observation | same when |
|---|---|---|
| `setShape` | label and set of successors | equal |
| `mixedShape (fun _ => True)` | label and list | lists are permutations |
| `mixedShape (fun _ => False)` | label and list | lists are equal |
| `mixedShape comm` | label and list | by the label |

For every shape:

* `key_invariant_of_hom`: on a graph with no infinite forward path, any key
  computed from a node's observation with successors replaced by their keys
  (`WellDef`, a hash included) is preserved by every homomorphism. So one
  pass from the sinks gives an invariant, for any shape. Homomorphisms need
  not be bijections: they are the functional bisimulations.
* `hom_unique`: into a graph whose keys are injective (value-numbered,
  extensional), there is at most one homomorphism from a well-founded
  graph. Isomorphism into a normal form is therefore a function problem,
  not a search problem, for any shape.
* `exists_quotient`: a key that is faithful (equal keys, same observation)
  makes the set of keys itself a graph, with the key a homomorphism onto
  it. `quotient_wellDef`: that graph is its own normal form. This is value
  numbering, for any shape.

`MixedIso.isHom` and `key_invariant_mixed` recover the mixed theorem of #45
as the instance for `mixedShape`.

Not generalised here: the converse (equal keys imply behavioural
equivalence), which needs relation lifting; individualisation; and the
cost bounds. See `docs/generalities.md`.
-/

universe u

namespace MetaGraph

/-- What a node observes of its successors. -/
structure Shape where
  /-- Observations over `X`. -/
  F : Type u → Type u
  /-- Rename the successors. -/
  map : ∀ {α β : Type u}, (α → β) → F α → F β
  /-- `x` occurs in the observation. -/
  mem : ∀ {α : Type u}, α → F α → Prop
  /-- Two observations count as the same. -/
  sim : ∀ {α : Type u}, F α → F α → Prop
  sim_refl : ∀ {α : Type u} (t : F α), sim t t
  sim_symm : ∀ {α : Type u} {t t' : F α}, sim t t' → sim t' t
  sim_trans : ∀ {α : Type u} {t t' t'' : F α}, sim t t' → sim t' t'' → sim t t''
  map_sim : ∀ {α β : Type u} (g : α → β) {t t' : F α}, sim t t' → sim (map g t) (map g t')
  map_id : ∀ {α : Type u} (t : F α), map id t = t
  map_comp : ∀ {α β γ : Type u} (g : β → γ) (h : α → β) (t : F α),
    map g (map h t) = map (g ∘ h) t
  map_congr : ∀ {α β : Type u} {g g' : α → β} {t : F α},
    (∀ x, mem x t → g x = g' x) → map g t = map g' t

variable {S : Shape.{u}} {V W Z C : Type u}

/-- A homomorphism: the image of a node observes the image of what the node observes. -/
def IsHom (S : Shape.{u}) (out₁ : V → S.F V) (out₂ : W → S.F W) (h : V → W) : Prop :=
  ∀ a, S.sim (S.map h (out₁ a)) (out₂ (h a))

/-- The key is a function of the observation with successors replaced by their keys. -/
def WellDef (S : Shape.{u}) (out₁ : V → S.F V) (out₂ : W → S.F W)
    (key₁ : V → C) (key₂ : W → C) : Prop :=
  ∀ a b, S.sim (S.map key₁ (out₁ a)) (S.map key₂ (out₂ b)) → key₁ a = key₂ b

/-- Equal keys mean the same observation up to keys (no collisions). -/
def Faithful (S : Shape.{u}) (out : V → S.F V) (key : V → C) : Prop :=
  ∀ a b, key a = key b → S.sim (S.map key (out a)) (S.map key (out b))

/-- No infinite forward path. -/
def ShapeWF (S : Shape.{u}) (out : V → S.F V) : Prop :=
  WellFounded fun b a => S.mem b (out a)

/-- **One pass gives an invariant, for any shape.** On a graph with no
infinite forward path, every homomorphism preserves a well-defined key. -/
theorem key_invariant_of_hom {out₁ : V → S.F V} {out₂ : W → S.F W} {key₁ : V → C} {key₂ : W → C}
    (hwf : ShapeWF S out₁) (hw : WellDef S out₁ out₂ key₁ key₂)
    {h : V → W} (hh : IsHom S out₁ out₂ h) (a : V) : key₂ (h a) = key₁ a := by
  induction a using hwf.induction with
  | _ a ih =>
    refine (hw a (h a) ?_).symm
    have e : S.map key₁ (out₁ a) = S.map key₂ (S.map h (out₁ a)) := by
      rw [S.map_comp]
      exact S.map_congr fun x hx => (ih x hx).symm
    rw [e]
    exact S.map_sim key₂ (hh a)

/-- **Into a normal form there is at most one homomorphism.** If the target
has injective well-defined keys, two homomorphisms from a well-founded
graph agree. -/
theorem hom_unique {out₁ : V → S.F V} {outZ : Z → S.F Z} {keyZ : Z → C}
    (hwf : ShapeWF S out₁) (hw : WellDef S outZ outZ keyZ keyZ)
    (hinj : Function.Injective keyZ)
    {h h' : V → Z} (hh : IsHom S out₁ outZ h) (hh' : IsHom S out₁ outZ h') : h = h' := by
  funext a
  apply hinj
  have hw' : WellDef S out₁ outZ (keyZ ∘ h') keyZ := by
    intro a z hs
    refine hw (h' a) z (S.sim_trans (S.sim_symm ?_) hs)
    rw [← S.map_comp]
    exact S.map_sim keyZ (hh' a)
  exact key_invariant_of_hom hwf hw' hh a

/-- **Value numbering, for any shape.** A faithful key onto `C` makes `C` a
graph and the key a homomorphism onto it. -/
theorem exists_quotient {out : V → S.F V} {key : V → C}
    (hsurj : Function.Surjective key) (hf : Faithful S out key) :
    ∃ γ : C → S.F C, IsHom S out γ key ∧
      ∀ c, ∃ a, key a = c ∧ γ c = S.map key (out a) := by
  refine ⟨fun c => S.map key (out (Function.surjInv hsurj c)), fun a => ?_, fun c => ?_⟩
  · exact hf a _ (Function.surjInv_eq hsurj (key a)).symm
  · exact ⟨_, Function.surjInv_eq hsurj c, rfl⟩

/-- The quotient is its own normal form: its nodes are their own keys. -/
theorem quotient_wellDef {out : V → S.F V} {key : V → C} {γ : C → S.F C}
    (hw : WellDef S out out key key)
    (hγ : ∀ c, ∃ a, key a = c ∧ γ c = S.map key (out a)) :
    WellDef S γ γ (id : C → C) id := by
  intro c c' hs
  obtain ⟨a, rfl, ha⟩ := hγ c
  obtain ⟨a', rfl, ha'⟩ := hγ c'
  rw [S.map_id, S.map_id, ha, ha'] at hs
  exact hw a a' hs

/-! ## The shapes of the earlier files -/

/-- Label and list of successors; lists compare by the label: as multisets
when `comm`, in order otherwise. `comm := fun _ => False` is the ordered
(port) shape and `comm := fun _ => True` the counting shape. -/
def mixedShape {L : Type u} (comm : L → Prop) : Shape.{u} where
  F X := L × List X
  map g t := (t.1, t.2.map g)
  mem x t := x ∈ t.2
  sim t t' := t.1 = t'.1 ∧ (comm t.1 → t.2.Perm t'.2) ∧ (¬ comm t.1 → t.2 = t'.2)
  sim_refl t := ⟨rfl, fun _ => List.Perm.refl _, fun _ => rfl⟩
  sim_symm := by
    rintro α ⟨l, xs⟩ ⟨l', ys⟩ ⟨h, hc, hn⟩
    cases (h : l = l')
    exact ⟨rfl, fun c => (hc c).symm, fun c => (hn c).symm⟩
  sim_trans := by
    rintro α ⟨l, xs⟩ ⟨l', ys⟩ ⟨l'', zs⟩ ⟨h, hc, hn⟩ ⟨h', hc', hn'⟩
    cases (h : l = l')
    cases (h' : l = l'')
    exact ⟨rfl, fun c => (hc c).trans (hc' c), fun c => (hn c).trans (hn' c)⟩
  map_sim := by
    rintro α β g ⟨l, xs⟩ ⟨l', ys⟩ ⟨h, hc, hn⟩
    exact ⟨h, fun c => (hc c).map g, fun c => congrArg (List.map g) (hn c)⟩
  map_id t := by simp
  map_comp g h t := by simp
  map_congr := by
    intro α β g g' t h
    exact Prod.ext rfl (List.map_congr_left h)

/-- Label and set of successors: the shape of plain bisimulation. -/
def setShape (L : Type u) : Shape.{u} where
  F X := L × Set X
  map g t := (t.1, g '' t.2)
  mem x t := x ∈ t.2
  sim t t' := t = t'
  sim_refl _ := rfl
  sim_symm h := h.symm
  sim_trans h h' := h.trans h'
  map_sim g _ _ h := by rw [h]
  map_id t := by simp
  map_comp g h t := by simp [Set.image_image]
  map_congr := by
    intro α β g g' t h
    exact Prod.ext rfl (Set.image_congr h)

/-! ## The mixed theorem of #45 as an instance -/

section Mixed

variable {L : Type u} {G : MixedGraph V} {H : MixedGraph W} {κ₁ : V → L} {κ₂ : W → L}
  {comm : L → Prop}

/-- A mixed graph with labels, as a coalgebra. -/
def mixedOut (G : MixedGraph V) (κ : V → L) (a : V) : L × List V := (κ a, G.ops a)

/-- A mixed isomorphism is a homomorphism of the mixed shape. -/
theorem MixedIso.isHom (f : MixedIso G H κ₁ κ₂ comm) :
    IsHom (mixedShape comm) (mixedOut G κ₁) (mixedOut H κ₂) f.toEquiv :=
  fun a => ⟨f.label a, fun c => (f.ops_comm a c).symm, fun c => (f.ops_ord a c).symm⟩

/-- `key_invariant_of_mixedWellDefined` from the general theorem. -/
theorem key_invariant_mixed {key₁ : V → C} {key₂ : W → C}
    (hG : ForwardWF G.toDigraph) (hw : MixedWellDefined G H κ₁ κ₂ comm key₁ key₂)
    (f : MixedIso G H κ₁ κ₂ comm) (a : V) : key₂ (f.toEquiv a) = key₁ a :=
  key_invariant_of_hom (S := mixedShape comm) (out₁ := mixedOut G κ₁) (out₂ := mixedOut H κ₂)
    hG (fun a b hs => hw a b hs.1 hs.2.1 hs.2.2) f.isHom a

end Mixed

end MetaGraph
