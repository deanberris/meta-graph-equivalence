import MetaGraph.ColourRefinement
import MetaGraph.Extensional

/-!
# One pass of refinement by rank computes bisimilarity on DAGs (issue #38)

On a graph with no infinite forward path, in particular a finite DAG, nodes
can be coloured in one pass from the sinks up: a node's colour is computed
from its label and the colours of its successors, which are already known.
No fixpoint iteration is needed. This is the linear-time check of the
compiler setting (#35): value numbering, or hash-consing.

A colouring `c` is a *signature colouring* when equal colours mean equal
labels and equal successor-colour data, in both directions:

* plain bisimulation compares the **sets** of successor colours
  (`IsSetSig`); counting bisimulation compares the **counts** of each
  successor colour, i.e. the multisets (`IsCountSig`).

Each condition splits into two halves, which matter separately for an
implementation that hashes:

* *well-defined* (equal data ⇒ equal colour): any function of the data meets
  it, a hash included. With well-foundedness it gives **no wrong splits**:
  `bisimilar_le_setSig`, `countingBisimilar_le_countSig`;
* *faithful* (equal colour ⇒ equal data): fails only on a hash collision,
  and needs no well-foundedness. It gives **no wrong merges**:
  `setSig_le_bisimilar`, `countSig_le_countingBisimilar`. For the counting
  case, the Pia checker of #8 tests exactly this at run time.

Together: `bisimilar_iff_setSig` (two graphs) and
`countingBisimilar_iff_countSig` (one graph; use the disjoint union for two).
`exists_setSig_colouring` shows the one-pass colouring exists, by
well-founded recursion on the successor relation.
-/

namespace MetaGraph

variable {V W : Type*} {G : Digraph V} {H : Digraph W}

/-- No infinite forward path: the successor relation is well-founded. -/
def ForwardWF (G : Digraph V) : Prop := WellFounded fun a' a => G.Adj a a'

/-! ## Sets of successor colours: plain bisimulation, two graphs -/

section Sets

variable {L C : Type*} {κ₁ : V → L} {κ₂ : W → L} {c₁ : V → C} {c₂ : W → C}

/-- Colours of the successors. -/
def succColours (G : Digraph V) (c : V → C) (a : V) : Set C := c '' {a' | G.Adj a a'}

/-- Equal colours mean equal data (no collisions). -/
def SetFaithful (G : Digraph V) (H : Digraph W) (κ₁ : V → L) (κ₂ : W → L)
    (c₁ : V → C) (c₂ : W → C) : Prop :=
  ∀ a b, c₁ a = c₂ b → κ₁ a = κ₂ b ∧ succColours G c₁ a = succColours H c₂ b

/-- Equal data give equal colours (the colour is a function of the data). -/
def SetWellDefined (G : Digraph V) (H : Digraph W) (κ₁ : V → L) (κ₂ : W → L)
    (c₁ : V → C) (c₂ : W → C) : Prop :=
  ∀ a b, κ₁ a = κ₂ b → succColours G c₁ a = succColours H c₂ b → c₁ a = c₂ b

/-- **No wrong merges.** A faithful colouring's "same colour" is a
bisimulation, on any graphs. -/
theorem isBisim_of_setFaithful (h : SetFaithful G H κ₁ κ₂ c₁ c₂) :
    IsBisim G H (labelRel κ₁ κ₂) (fun a b => c₁ a = c₂ b) where
  sub a b hab := (h a b hab).1
  forth a b hab a' ha' := by
    have hm : c₁ a' ∈ succColours H c₂ b := (h a b hab).2 ▸ ⟨a', ha', rfl⟩
    obtain ⟨b', hb', e⟩ := hm
    exact ⟨b', hb', e.symm⟩
  back a b hab b' hb' := by
    have hm : c₂ b' ∈ succColours G c₁ a := (h a b hab).2.symm ▸ ⟨b', hb', rfl⟩
    obtain ⟨a', ha', e⟩ := hm
    exact ⟨a', ha', e⟩

theorem setSig_le_bisimilar (h : SetFaithful G H κ₁ κ₂ c₁ c₂) {a : V} {b : W}
    (hab : c₁ a = c₂ b) : Bisimilar G H (labelRel κ₁ κ₂) a b :=
  ⟨_, isBisim_of_setFaithful h, hab⟩

/-- **No wrong splits.** On a graph with no infinite forward path, a
well-defined colouring gives bisimilar nodes one colour. -/
theorem bisimilar_le_setSig (hG : ForwardWF G) (h : SetWellDefined G H κ₁ κ₂ c₁ c₂)
    {a : V} {b : W} (hab : Bisimilar G H (labelRel κ₁ κ₂) a b) : c₁ a = c₂ b := by
  induction a using hG.induction generalizing b with
  | _ a ih =>
    have B := isBisim_bisimilar G H (labelRel κ₁ κ₂)
    refine h a b (B.sub a b hab) (Set.ext fun v => ⟨?_, ?_⟩)
    · rintro ⟨a', ha', rfl⟩
      obtain ⟨b', hb', hab'⟩ := B.forth a b hab a' ha'
      exact ⟨b', hb', (ih a' ha' hab').symm⟩
    · rintro ⟨b', hb', rfl⟩
      obtain ⟨a', ha', hab'⟩ := B.back a b hab b' hb'
      exact ⟨a', ha', ih a' ha' hab'⟩

/-- **One pass computes bisimilarity.** -/
theorem bisimilar_iff_setSig (hG : ForwardWF G) (hf : SetFaithful G H κ₁ κ₂ c₁ c₂)
    (hw : SetWellDefined G H κ₁ κ₂ c₁ c₂) {a : V} {b : W} :
    c₁ a = c₂ b ↔ Bisimilar G H (labelRel κ₁ κ₂) a b :=
  ⟨setSig_le_bisimilar hf, bisimilar_le_setSig hG hw⟩

/-- The one-pass colouring exists: define the colour of `a` from its label and
its successors' colours by well-founded recursion, with any `F`. -/
theorem exists_setSig_colouring (hG : ForwardWF G) (κ : V → L) (F : L → Set C → C) :
    ∃ c : V → C, ∀ a, c a = F (κ a) (succColours G c a) := by
  refine ⟨hG.fix (fun a rec => F (κ a) {x | ∃ a', ∃ h : G.Adj a a', rec a' h = x}),
    fun a => ?_⟩
  rw [hG.fix_eq]
  congr 1
  ext x
  simp [succColours]

end Sets

/-! ## Counts of successor colours: counting bisimulation -/

section Counts

variable {K : Digraph V} {L C : Type*} {κ : V → L} {c : V → C}

/-- How many successors of `a` have colour `v`. -/
noncomputable def sigCount (K : Digraph V) (c : V → C) (a : V) (v : C) : ℕ :=
  Nat.card {x : succ K a // c x.1 = v}

def CountFaithful (K : Digraph V) (κ : V → L) (c : V → C) : Prop :=
  ∀ a b, c a = c b → κ a = κ b ∧ ∀ v, sigCount K c a v = sigCount K c b v

def CountWellDefined (K : Digraph V) (κ : V → L) (c : V → C) : Prop :=
  ∀ a b, κ a = κ b → (∀ v, sigCount K c a v = sigCount K c b v) → c a = c b

theorem colour_equivalence (c : V → C) : Equivalence fun a b : V => c a = c b :=
  ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- **No wrong merges** (what the checker of #8 certifies). -/
theorem isCountingBisim_of_countFaithful [∀ a, Finite (succ K a)] (h : CountFaithful K κ c) :
    IsCountingBisim K K (labelRel κ κ) (fun a b => c a = c b) :=
  isCountingBisim_of_equitable (colour_equivalence c) (fun a b hab => (h a b hab).1)
    (fun a b hab d => (h a b hab).2 (c d))

theorem countSig_le_countingBisimilar [∀ a, Finite (succ K a)] (h : CountFaithful K κ c)
    {a b : V} (hab : c a = c b) : CountingBisimilar K K (labelRel κ κ) a b :=
  ⟨_, isCountingBisim_of_countFaithful h, hab⟩

/-- **No wrong splits**, for any well-defined colouring, hashes included. -/
theorem countingBisimilar_le_countSig (hK : ForwardWF K) (h : CountWellDefined K κ c)
    {a b : V} (hab : CountingBisimilar K K (labelRel κ κ) a b) : c a = c b := by
  induction a using hK.induction generalizing b with
  | _ a ih =>
    have B := isCountingBisim_countingBisimilar (G := K) (H := K) (E := labelRel κ κ)
    obtain ⟨σ, hσ⟩ := B.matching a b hab
    refine h a b (B.sub a b hab) fun v => Nat.card_congr ?_
    exact σ.subtypeEquiv fun x => by rw [ih x.1 x.2 (hσ x)]

/-- **One pass computes counting bisimilarity.** -/
theorem countingBisimilar_iff_countSig [∀ a, Finite (succ K a)] (hK : ForwardWF K)
    (hf : CountFaithful K κ c) (hw : CountWellDefined K κ c) {a b : V} :
    c a = c b ↔ CountingBisimilar K K (labelRel κ κ) a b :=
  ⟨countSig_le_countingBisimilar hf, countingBisimilar_le_countSig hK hw⟩

end Counts

end MetaGraph
