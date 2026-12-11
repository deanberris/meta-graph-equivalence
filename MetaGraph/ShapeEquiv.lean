import MetaGraph.Shape

/-!
# Equivalence and isomorphism for any shape (issue #51)

`Shape.lean` proved that one pass gives an invariant. This file proves the
rest of the meta-graph story once, for every *regular* shape.

**Equivalence.** Two nodes are *behaviourally equivalent* (`BehEq`) when
homomorphisms into a common graph identify them. For keys that are
well-defined and have no collisions:

* `key_eq_of_behEq`: equivalent nodes get equal keys, on a graph with no
  infinite forward path (no wrong splits);
* `behEq_of_key_eq`: equal keys mean equivalent nodes (no wrong merges; no
  well-foundedness needed);
* `behEq_iff_key`: together, one pass from the sinks decides behavioural
  equivalence exactly.

`key_invariant_round` is the version for graphs with cycles: one round of
refinement keeps keys invariant, with no well-foundedness, so any number of
rounds does.

**The parameter E.** `eShape E comm` compares labels by an equivalence `E`
(instructions that are equivalent but not identical) and operands in order
or as a multiset. It is regular, so every theorem here holds for any `E`.

**Isomorphism.** `rooted_shapeIso_iff`: when the keys are injective on both
graphs (value-numbered) and every node is reachable from the root, a
root-preserving isomorphism exists iff the root keys are equal. The
bijection that isomorphism needs on top of equivalence then comes for free.
`shapeIso_iff_range` is the unrooted form. `aut_trivial` shows such graphs
are rigid.
-/

universe u

namespace MetaGraph

/-- The three properties of a shape that the converse theorems use. Sets,
multisets and tuples all have them. -/
structure Shape.Regular (S : Shape.{u}) : Prop where
  /-- Observations that agree through `h₁, h₂` agree through any keys that
  are equal wherever `h₁, h₂` are. -/
  rel : ∀ {A B Z C : Type u} (h₁ : A → Z) (h₂ : B → Z) (k₁ : A → C) (k₂ : B → C)
    (t : S.F A) (t' : S.F B), S.sim (S.map h₁ t) (S.map h₂ t') →
    (∀ x, S.mem x t → ∀ y, S.mem y t' → h₁ x = h₂ y → k₁ x = k₂ y) →
    S.sim (S.map k₁ t) (S.map k₂ t')
  /-- Renaming by an injective function reflects sameness. -/
  map_inj : ∀ {A B : Type u} (g : A → B), Function.Injective g → ∀ t t' : S.F A,
    S.sim (S.map g t) (S.map g t') → S.sim t t'
  /-- Same observations have the same keys occurring. -/
  mem_sim : ∀ {A B C : Type u} (k₁ : A → C) (k₂ : B → C) (t : S.F A) (t' : S.F B),
    S.sim (S.map k₁ t) (S.map k₂ t') → ∀ x, S.mem x t → ∃ y, S.mem y t' ∧ k₁ x = k₂ y

variable {S : Shape.{u}} {V W Z C : Type u}

/-! ## Behavioural equivalence -/

/-- Homomorphisms into a common graph identify `a` and `b`. -/
def BehEq (S : Shape.{u}) (out₁ : V → S.F V) (out₂ : W → S.F W) (a : V) (b : W) : Prop :=
  ∃ (Z : Type u) (γ : Z → S.F Z) (h₁ : V → Z) (h₂ : W → Z),
    IsHom S out₁ γ h₁ ∧ IsHom S out₂ γ h₂ ∧ h₁ a = h₂ b

/-- Equal keys across the two graphs mean the same observation up to keys. -/
def Faithful₂ (S : Shape.{u}) (out₁ : V → S.F V) (out₂ : W → S.F W)
    (key₁ : V → C) (key₂ : W → C) : Prop :=
  ∀ a b, key₁ a = key₂ b → S.sim (S.map key₁ (out₁ a)) (S.map key₂ (out₂ b))

/-- **No wrong splits, for any regular shape**: on a graph with no infinite
forward path, behaviourally equivalent nodes have equal well-defined keys. -/
theorem key_eq_of_behEq (hS : S.Regular) {out₁ : V → S.F V} {out₂ : W → S.F W}
    {key₁ : V → C} {key₂ : W → C} (hwf : ShapeWF S out₁)
    (hw : WellDef S out₁ out₂ key₁ key₂) {a : V} {b : W} (h : BehEq S out₁ out₂ a b) :
    key₁ a = key₂ b := by
  obtain ⟨Z, γ, h₁, h₂, hh₁, hh₂, hab⟩ := h
  induction a using hwf.induction generalizing b with
  | _ a ih =>
    refine hw a b (hS.rel h₁ h₂ key₁ key₂ _ _ ?_ fun x hx y _ hxy => ih x hx hxy)
    have := hh₁ a
    rw [hab] at this
    exact S.sim_trans this (S.sim_symm (hh₂ b))

/-- **No wrong merges, for any shape**: equal collision-free keys mean
behaviourally equivalent nodes. The set of keys is the common graph. -/
theorem behEq_of_key_eq {out₁ : V → S.F V} {out₂ : W → S.F W} {key₁ : V → C} {key₂ : W → C}
    (hcov : ∀ c, (∃ a, key₁ a = c) ∨ (∃ b, key₂ b = c))
    (h₁₁ : Faithful S out₁ key₁) (h₁₂ : Faithful₂ S out₁ out₂ key₁ key₂)
    (h₂₂ : Faithful S out₂ key₂) {a : V} {b : W} (h : key₁ a = key₂ b) :
    BehEq S out₁ out₂ a b := by
  classical
  let γ : C → S.F C := fun c =>
    if h : ∃ a, key₁ a = c then S.map key₁ (out₁ h.choose)
    else if h' : ∃ b, key₂ b = c then S.map key₂ (out₂ h'.choose)
    else S.map key₁ (out₁ ((hcov c).resolve_right h').choose)
  refine ⟨C, γ, key₁, key₂, fun a => ?_, fun b => ?_, h⟩
  · have hex : ∃ a', key₁ a' = key₁ a := ⟨a, rfl⟩
    show S.sim _ (γ (key₁ a))
    simp only [γ, dite_eq_left hex]
    exact h₁₁ a _ hex.choose_spec.symm
  · show S.sim _ (γ (key₂ b))
    by_cases hex : ∃ a', key₁ a' = key₂ b
    · simp only [γ, dite_eq_left hex]
      exact S.sim_symm (h₁₂ _ b hex.choose_spec)
    · have hex' : ∃ b', key₂ b' = key₂ b := ⟨b, rfl⟩
      simp only [γ, dite_eq_right hex, dite_eq_left hex']
      exact h₂₂ b _ hex'.choose_spec.symm

/-- **One pass decides behavioural equivalence, for any regular shape.** -/
theorem behEq_iff_key (hS : S.Regular) {out₁ : V → S.F V} {out₂ : W → S.F W}
    {key₁ : V → C} {key₂ : W → C} (hwf : ShapeWF S out₁)
    (hw : WellDef S out₁ out₂ key₁ key₂)
    (hcov : ∀ c, (∃ a, key₁ a = c) ∨ (∃ b, key₂ b = c))
    (h₁₁ : Faithful S out₁ key₁) (h₁₂ : Faithful₂ S out₁ out₂ key₁ key₂)
    (h₂₂ : Faithful S out₂ key₂) {a : V} {b : W} :
    BehEq S out₁ out₂ a b ↔ key₁ a = key₂ b :=
  ⟨key_eq_of_behEq hS hwf hw, behEq_of_key_eq hcov h₁₁ h₁₂ h₂₂⟩

/-- **One round keeps keys invariant, with or without cycles.** If the new
key is a function of the observation with successors replaced by their old
keys, and the old keys are preserved by a homomorphism, so are the new. -/
theorem key_invariant_round {out₁ : V → S.F V} {out₂ : W → S.F W}
    {key₁ new₁ : V → C} {key₂ new₂ : W → C} {h : V → W} (hh : IsHom S out₁ out₂ h)
    (hround : ∀ a b, S.sim (S.map key₁ (out₁ a)) (S.map key₂ (out₂ b)) → new₁ a = new₂ b)
    (hinv : ∀ a, key₂ (h a) = key₁ a) (a : V) : new₂ (h a) = new₁ a := by
  refine (hround a (h a) ?_).symm
  have e : S.map key₁ (out₁ a) = S.map key₂ (S.map h (out₁ a)) := by
    rw [S.map_comp]
    exact S.map_congr fun x _ => (hinv x).symm
  rw [e]
  exact S.map_sim key₂ (hh a)

/-! ## Isomorphism -/

/-- An isomorphism of graphs of a shape. -/
structure ShapeIso (S : Shape.{u}) (out₁ : V → S.F V) (out₂ : W → S.F W) extends V ≃ W where
  hom : IsHom S out₁ out₂ toFun

/-- Graphs with injective keys are rigid: the only homomorphism to itself is
the identity. -/
theorem aut_trivial {out : V → S.F V} {key : V → C} (hwf : ShapeWF S out)
    (hw : WellDef S out out key key) (hinj : Function.Injective key)
    {h : V → V} (hh : IsHom S out out h) : h = id :=
  hom_unique hwf hw hinj hh fun a => by rw [S.map_id]; exact S.sim_refl _

/-- **Isomorphism of normal forms is equality of key sets.** -/
theorem shapeIso_iff_range (hS : S.Regular) {out₁ : V → S.F V} {out₂ : W → S.F W}
    {key₁ : V → C} {key₂ : W → C} (hwf : ShapeWF S out₁)
    (hw : WellDef S out₁ out₂ key₁ key₂) (hf : Faithful₂ S out₁ out₂ key₁ key₂)
    (hi₁ : Function.Injective key₁) (hi₂ : Function.Injective key₂) :
    Nonempty (ShapeIso S out₁ out₂) ↔ Set.range key₁ = Set.range key₂ := by
  constructor
  · rintro ⟨e⟩
    have hk := key_invariant_of_hom hwf hw e.hom
    ext c
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e.toFun a, hk a⟩
    · rintro ⟨b, rfl⟩
      exact ⟨e.invFun b, by rw [← hk (e.invFun b)]; exact congrArg key₂ (e.right_inv b)⟩
  · intro hr
    have ex₁ : ∀ a, ∃ b, key₂ b = key₁ a := fun a => by
      have : key₁ a ∈ Set.range key₂ := hr ▸ ⟨a, rfl⟩
      exact this
    have ex₂ : ∀ b, ∃ a, key₁ a = key₂ b := fun b => by
      have : key₂ b ∈ Set.range key₁ := hr ▸ ⟨b, rfl⟩
      exact this
    let f : V → W := fun a => (ex₁ a).choose
    let g : W → V := fun b => (ex₂ b).choose
    have hf' : ∀ a, key₂ (f a) = key₁ a := fun a => (ex₁ a).choose_spec
    have hg' : ∀ b, key₁ (g b) = key₂ b := fun b => (ex₂ b).choose_spec
    refine ⟨⟨⟨f, g, fun a => hi₁ ?_, fun b => hi₂ ?_⟩, fun a => ?_⟩⟩
    · rw [hg', hf']
    · rw [hf', hg']
    · show S.sim (S.map f (out₁ a)) (out₂ (f a))
      refine hS.map_inj key₂ hi₂ _ _ ?_
      have e : S.map key₂ (S.map f (out₁ a)) = S.map key₁ (out₁ a) := by
        rw [S.map_comp]
        exact S.map_congr fun x _ => hf' x
      rw [e]
      exact hf a (f a) (hf' a).symm

/-- Reachable from `r` along occurrences. -/
inductive ShapeReach (S : Shape.{u}) (out : V → S.F V) (r : V) : V → Prop
  | refl : ShapeReach S out r r
  | step {a b : V} : ShapeReach S out r a → S.mem b (out a) → ShapeReach S out r b

/-- **Rooted isomorphism of normal forms is equality of the root keys.**
When keys are injective on both graphs and every node is reachable from
its root, an isomorphism with `r ↦ s` exists iff `r` and `s` have equal
keys. Equivalence of the roots is enough: the bijection is forced. -/
theorem rooted_shapeIso_iff (hS : S.Regular) {out₁ : V → S.F V} {out₂ : W → S.F W}
    {key₁ : V → C} {key₂ : W → C} (hwf : ShapeWF S out₁)
    (hw : WellDef S out₁ out₂ key₁ key₂) (hf : Faithful₂ S out₁ out₂ key₁ key₂)
    (hi₁ : Function.Injective key₁) (hi₂ : Function.Injective key₂)
    {r : V} {s : W} (hr : ∀ a, ShapeReach S out₁ r a) (hs : ∀ b, ShapeReach S out₂ s b) :
    (∃ e : ShapeIso S out₁ out₂, e.toFun r = s) ↔ key₁ r = key₂ s := by
  constructor
  · rintro ⟨e, rfl⟩
    exact (key_invariant_of_hom hwf hw e.hom r).symm
  · intro hrs
    have h₁ : ∀ a, ∃ b, key₁ a = key₂ b := fun a => by
      induction hr a with
      | refl => exact ⟨s, hrs⟩
      | step _ hmem ih =>
        obtain ⟨b, hb⟩ := ih
        obtain ⟨y, _, hy⟩ := hS.mem_sim key₁ key₂ _ _ (hf _ b hb) _ hmem
        exact ⟨y, hy⟩
    have h₂ : ∀ b, ∃ a, key₁ a = key₂ b := fun b => by
      induction hs b with
      | refl => exact ⟨r, hrs⟩
      | step _ hmem ih =>
        obtain ⟨a, ha⟩ := ih
        obtain ⟨x, _, hx⟩ := hS.mem_sim key₂ key₁ _ _ (S.sim_symm (hf a _ ha)) _ hmem
        exact ⟨x, hx.symm⟩
    have hrange : Set.range key₁ = Set.range key₂ := by
      ext c
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := h₁ a
        exact ⟨b, hb.symm⟩
      · rintro ⟨b, rfl⟩
        exact h₂ b
    obtain ⟨e⟩ := (shapeIso_iff_range hS hwf hw hf hi₁ hi₂).mpr hrange
    exact ⟨e, hi₂ ((key_invariant_of_hom hwf hw e.hom r).trans hrs)⟩

/-! ## The shape with the parameter E -/

section EShape

variable {L : Type u}

/-- Labels compared by an equivalence `E`; operands as a multiset when
`comm`, in order otherwise. `mixedShape comm` is the case `E = Eq`. -/
def eShape (E : L → L → Prop) (hE : Equivalence E) (comm : L → Prop)
    (hcomm : ∀ l l', E l l' → (comm l ↔ comm l')) : Shape.{u} where
  F X := L × List X
  map g t := (t.1, t.2.map g)
  mem x t := x ∈ t.2
  sim t t' := E t.1 t'.1 ∧ (comm t.1 → t.2.Perm t'.2) ∧ (¬ comm t.1 → t.2 = t'.2)
  sim_refl t := ⟨hE.refl _, fun _ => List.Perm.refl _, fun _ => rfl⟩
  sim_symm := by
    rintro α ⟨l, xs⟩ ⟨l', ys⟩ ⟨h, hc, hn⟩
    exact ⟨hE.symm h, fun c => (hc ((hcomm _ _ h).mpr c)).symm,
      fun c => (hn fun c' => c ((hcomm _ _ h).mp c')).symm⟩
  sim_trans := by
    rintro α ⟨l, xs⟩ ⟨l', ys⟩ ⟨l'', zs⟩ ⟨h, hc, hn⟩ ⟨h', hc', hn'⟩
    exact ⟨hE.trans h h', fun c => (hc c).trans (hc' ((hcomm _ _ h).mp c)),
      fun c => (hn c).trans (hn' fun c' => c ((hcomm _ _ h).mpr c'))⟩
  map_sim := by
    rintro α β g ⟨l, xs⟩ ⟨l', ys⟩ ⟨h, hc, hn⟩
    exact ⟨h, fun c => (hc c).map g, fun c => congrArg (List.map g) (hn c)⟩
  map_id t := by simp
  map_comp g h t := by simp
  map_congr := by
    intro α β g g' t h
    exact Prod.ext rfl (List.map_congr_left h)

theorem forall₂_of_map_eq {A B Z : Type u} {h₁ : A → Z} {h₂ : B → Z} :
    ∀ {xs : List A} {ys : List B}, xs.map h₁ = ys.map h₂ →
      List.Forall₂ (fun x y => h₁ x = h₂ y) xs ys
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (forall₂_of_map_eq h.2)

theorem map_eq_of_forall₂ {A B Z C : Type u} {h₁ : A → Z} {h₂ : B → Z} {k₁ : A → C} {k₂ : B → C} :
    ∀ {xs : List A} {ys : List B}, List.Forall₂ (fun x y => h₁ x = h₂ y) xs ys →
      (∀ x ∈ xs, ∀ y ∈ ys, h₁ x = h₂ y → k₁ x = k₂ y) → xs.map k₁ = ys.map k₂
  | _, _, .nil, _ => rfl
  | _, _, .cons hxy hrest, hk => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hk _ (List.mem_cons_self) _ (List.mem_cons_self) hxy,
      map_eq_of_forall₂ hrest fun x hx y hy => hk x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy)⟩

/-- The shape with `E` is regular, for every `E`. -/
theorem eShape_regular (E : L → L → Prop) (hE : Equivalence E) (comm : L → Prop)
    (hcomm : ∀ l l', E l l' → (comm l ↔ comm l')) : (eShape E hE comm hcomm).Regular where
  rel := by
    rintro A B Z C h₁ h₂ k₁ k₂ ⟨l, xs⟩ ⟨l', ys⟩ ⟨hl, hc, hn⟩ hk
    refine ⟨hl, fun c => ?_, fun c => ?_⟩
    · have hp : (xs.map h₁).Perm (ys.map h₂) := hc c
      have hfa : List.Forall₂ (fun z y => z = h₂ y) (ys.map h₂) ys :=
        List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ => rfl)
      obtain ⟨w, hw, hwy⟩ := List.perm_comp_forall₂ hp hfa
      have hw' : List.Forall₂ (fun x y => h₁ x = h₂ y) xs w := List.forall₂_map_left_iff.mp hw
      have : xs.map k₁ = w.map k₂ :=
        map_eq_of_forall₂ hw' fun x hx y hy => hk x hx y (hwy.mem_iff.mp hy)
      show (xs.map k₁).Perm (ys.map k₂)
      rw [this]
      exact hwy.map k₂
    · have he : xs.map h₁ = ys.map h₂ := hn c
      exact map_eq_of_forall₂ (forall₂_of_map_eq he) hk
  map_inj := by
    rintro A B g hg ⟨l, xs⟩ ⟨l', ys⟩ ⟨hl, hc, hn⟩
    exact ⟨hl, fun c => (List.map_perm_map_iff hg).mp (hc c),
      fun c => List.map_injective_iff.mpr hg (hn c)⟩
  mem_sim := by
    rintro A B C k₁ k₂ ⟨l, xs⟩ ⟨l', ys⟩ ⟨hl, hc, hn⟩ x hx
    have hx' : k₁ x ∈ xs.map k₁ := List.mem_map_of_mem hx
    have : k₁ x ∈ ys.map k₂ := by
      by_cases c : comm l
      · exact (hc c).mem_iff.mp hx'
      · have he : xs.map k₁ = ys.map k₂ := hn c
        exact he ▸ hx'
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp this
    exact ⟨y, hy, hxy.symm⟩

/-- The set shape is regular. -/
theorem setShape_regular : (setShape L).Regular where
  rel := by
    rintro A B Z C h₁ h₂ k₁ k₂ ⟨l, s⟩ ⟨l', s'⟩ hs hk
    have hl : l = l' := congrArg Prod.fst hs
    have hi : h₁ '' s = h₂ '' s' := congrArg Prod.snd hs
    refine Prod.ext hl (Set.ext fun c => ⟨?_, ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      have : h₁ x ∈ h₂ '' s' := hi ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := this
      exact ⟨y, hy, (hk x hx y hy hxy.symm).symm⟩
    · rintro ⟨y, hy, rfl⟩
      have : h₂ y ∈ h₁ '' s := hi ▸ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := this
      exact ⟨x, hx, hk x hx y hy hxy⟩
  map_inj := by
    rintro A B g hg ⟨l, s⟩ ⟨l', s'⟩ hs
    have hl : l = l' := congrArg Prod.fst hs
    have hi : g '' s = g '' s' := congrArg Prod.snd hs
    exact Prod.ext hl (Set.image_injective.mpr hg hi)
  mem_sim := by
    rintro A B C k₁ k₂ ⟨l, s⟩ ⟨l', s'⟩ hs x hx
    have hi : k₁ '' s = k₂ '' s' := congrArg Prod.snd hs
    have : k₁ x ∈ k₂ '' s' := hi ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := this
    exact ⟨y, hy, hxy.symm⟩

end EShape

end MetaGraph
