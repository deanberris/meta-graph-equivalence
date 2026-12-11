import MetaGraph.ColourRefinement

/-!
# What the Pia kernels' results mean (issue #8)

The colour refinement kernel `stable_counting` (`bench/pia/Bisim.pia`) is
proved memory safe, not correct: it compares 64-bit hashes of each node's
colour and the multiset of its successors' colours, so a collision could merge
two nodes that differ. This file supplies the two halves that make its result
trustworthy.

**Soundness: no wrong merges, checked at run time.** The Pia kernel
`check_equitable` takes an untrusted certificate (edge owners `src`, a matching
`pi` of each node's edges onto its representative's edges, and its inverse
`back`) and is *proved* to accept only when the quantified postconditions
collected in `EquitableCert` hold. `isCountingBisim_of_cert` shows that those
facts make "same colour" a counting bisimulation that respects the labels, so
every pair of nodes the kernel merged is counting bisimilar
(`countingBisimilar_of_cert`). The graph is the compressed sparse row (CSR)
model `csrGraph`: node `x`'s successors are `adj k` for `off x ≤ k < off (x + 1)`.

Transcribing the Pia `ensures` clauses into `EquitableCert` is a manual step:
both are short and field for field (see the docstring of each field), but no
tool checks that they agree.

**Completeness: no wrong splits, for any hash.** `crRel_le_of_rounds` shows
that any sequence of rounds `P i` that starts no finer than the labels and
keeps two nodes together whenever they were together and their successors
match inside `P i`, contains colour refinement round by round, and so contains
counting bisimilarity (`countingBisimilar_le_of_rounds`).
`hash_rounds_step` shows that a colouring which is any function of
(own colour, sum of `h` over the successors' colours) in a commutative monoid
meets the step condition: that is the shape of `refine_counting`'s signature
(wrapping `u64` addition is a commutative monoid). That a round of the kernel's
code *is* such a function, and that its renumbering is a function of the
signature, is checked by the proved Pia kernel `check_round`; see
`MetaGraph/RoundSpec.lean` (issue #33).
-/

namespace MetaGraph

/-! ## The certificate's facts and the CSR graph -/

/-- The postconditions of `check_equitable` on acceptance, read over `ℕ` with
`n = len blk` and `m = len adj` (blocks are named by their least node). -/
structure EquitableCert (n m : ℕ) (off adj src blk pi back : ℕ → ℕ) {L : Type*}
    (init : ℕ → L) : Prop where
  /-- `off.[0] = 0 && off.[len blk] = len adj` -/
  off_n : off n = m
  /-- `off.[x] <= off.[x + 1] && off.[x + 1] <= len adj` -/
  mono : ∀ x < n, off x ≤ off (x + 1)
  /-- `adj.[k] < len blk` -/
  adj_lt : ∀ k < m, adj k < n
  /-- `owns off (len blk) src.[k] k` -/
  owns : ∀ k < m, src k < n ∧ off (src k) ≤ k ∧ k < off (src k + 1)
  /-- `sorted_at off adj src k` -/
  sorted : ∀ k < m, k + 1 < off (src k + 1) → adj k < adj (k + 1)
  /-- `blk_at off blk init x`: the block is a node, -/
  blk_lt : ∀ x < n, blk x < n
  /-- with the same label, -/
  label : ∀ x < n, init x = init (blk x)
  /-- and the same degree. -/
  degree : ∀ x < n, off (x + 1) + off (blk x) = off (blk x + 1) + off x
  /-- `pi_at`: edge `k` maps into its owner's representative's range, -/
  pi_range : ∀ k < m, off (blk (src k)) ≤ pi k ∧ pi k < off (blk (src k) + 1)
  /-- to a target in the same block, -/
  pi_blk : ∀ k < m, blk (adj (pi k)) = blk (adj k)
  /-- and `back` hits every slot of the representative's range. -/
  back_range : ∀ k < m, off (src k) ≤ back k ∧ back k < off (src k + 1)
  back_pi : ∀ k < m, off (src k) ≤ k ∧ off (blk (src k)) ≤ pi (back k) ∧
    pi (back k) - off (blk (src k)) = k - off (src k)

/-- The graph a CSR pair describes, on the nodes `Fin n`. -/
def csrGraph (n : ℕ) (off adj : ℕ → ℕ) : Digraph (Fin n) where
  Adj x y := ∃ k, off x ≤ k ∧ k < off (x + 1) ∧ adj k = y

/-- The edge slots of node `r`. -/
def Slots (off : ℕ → ℕ) (r : ℕ) : Type := {k : ℕ // off r ≤ k ∧ k < off (r + 1)}

instance (off : ℕ → ℕ) (r : ℕ) : Finite (Slots off r) :=
  Finite.of_injective (fun k : Slots off r => (⟨k.1 - off r, by
    have := k.2; omega⟩ : Fin (off (r + 1) - off r))) (by
    intro a b h
    have ha := a.2; have hb := b.2
    simp only [Fin.mk.injEq] at h
    exact Subtype.ext (by omega))

theorem nat_card_slots (off : ℕ → ℕ) (r : ℕ) : Nat.card (Slots off r) = off (r + 1) - off r := by
  have e : Slots off r ≃ Fin (off (r + 1) - off r) :=
    { toFun := fun k => ⟨k.1 - off r, by have := k.2; omega⟩
      invFun := fun i => ⟨off r + i.1, by have := i.2; omega⟩
      left_inv := fun k => Subtype.ext (by have := k.2; simp; omega)
      right_inv := fun i => Fin.ext (by simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem slots_cast_val {off : ℕ → ℕ} {r r' : ℕ} (h : r = r') (k : Slots off r) :
    (Equiv.cast (congrArg (Slots off) h) k).1 = k.1 := by
  subst h; rfl

section Cert

variable {n m : ℕ} {off adj src blk pi back : ℕ → ℕ} {L : Type*} {init : ℕ → L}

theorem EquitableCert.off_mono (h : EquitableCert n m off adj src blk pi back init) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : off i ≤ off j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.mono j (by omega))

/-- An edge in node `x`'s range is owned by `x`, and is an edge index. -/
theorem EquitableCert.src_eq (h : EquitableCert n m off adj src blk pi back init) {x k : ℕ}
    (hx : x < n) (h1 : off x ≤ k) (h2 : k < off (x + 1)) : k < m ∧ src k = x := by
  have hkm : k < m := by
    have := h.off_mono (i := x + 1) (j := n) (by omega) le_rfl
    rw [h.off_n] at this; omega
  refine ⟨hkm, ?_⟩
  obtain ⟨hs, hs1, hs2⟩ := h.owns k hkm
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h.off_mono (i := src k + 1) (j := x) (by omega) hx.le; omega
  · have := h.off_mono (i := x + 1) (j := src k) (by omega) hs.le; omega

/-- Targets strictly increase along a node's range. -/
theorem EquitableCert.adj_strictMono (h : EquitableCert n m off adj src blk pi back init)
    {x : ℕ} (hx : x < n) {k k' : ℕ} (hk : off x ≤ k) (hkk' : k < k') (hk' : k' < off (x + 1)) :
    adj k < adj k' := by
  induction k', hkk' using Nat.le_induction with
  | base =>
    obtain ⟨hkm, hs⟩ := h.src_eq hx hk (by omega)
    exact h.sorted k hkm (by rw [hs]; omega)
  | succ j hkj ih =>
    obtain ⟨hjm, hs⟩ := h.src_eq hx (by omega) (by omega : j < off (x + 1))
    exact (ih (by omega)).trans (h.sorted j hjm (by rw [hs]; omega))

/-- Node `x`'s slots are its successors. -/
noncomputable def EquitableCert.slotsEquiv (h : EquitableCert n m off adj src blk pi back init)
    (x : Fin n) : Slots off x ≃ succ (csrGraph n off adj) x :=
  Equiv.ofBijective
    (fun k => ⟨⟨adj k.1, by
        obtain ⟨hkm, -⟩ := h.src_eq x.2 k.2.1 k.2.2
        exact h.adj_lt _ hkm⟩, k.1, k.2.1, k.2.2, rfl⟩)
    (by
      constructor
      · intro a b hab
        have hab' : adj a.1 = adj b.1 := congrArg (fun z => z.1.1) hab
        apply Subtype.ext
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact absurd hab' (h.adj_strictMono x.2 a.2.1 hlt b.2.2).ne
        · exact absurd hab' (h.adj_strictMono x.2 b.2.1 hlt a.2.2).ne'
      · rintro ⟨y, k, hk1, hk2, hky⟩
        exact ⟨⟨k, hk1, hk2⟩, Subtype.ext (Fin.ext hky)⟩)

theorem EquitableCert.slotsEquiv_val (h : EquitableCert n m off adj src blk pi back init)
    (x : Fin n) (k : Slots off x) : (h.slotsEquiv x k).1.1 = adj k.1 := rfl

/-- `pi` maps node `x`'s slots one to one onto its block representative's. -/
noncomputable def EquitableCert.piEquiv (h : EquitableCert n m off adj src blk pi back init)
    (x : Fin n) : Slots off x ≃ Slots off (blk x) := by
  have hdeg := h.degree x x.2
  refine Equiv.ofBijective (fun k => ⟨pi k.1, ?_⟩) ?_
  · obtain ⟨hkm, hs⟩ := h.src_eq x.2 k.2.1 k.2.2
    have := h.pi_range k.1 hkm
    rw [hs] at this
    exact this
  · have hmono := h.mono x x.2
    have hsurj : Function.Surjective (fun k : Slots off x => (⟨pi k.1, by
        obtain ⟨hkm, hs⟩ := h.src_eq x.2 k.2.1 k.2.2
        have := h.pi_range k.1 hkm
        rw [hs] at this
        exact this⟩ : Slots off (blk x))) := by
      rintro ⟨j, hj1, hj2⟩
      -- the slot of `x` at the same position as `j`
      set k := off x + (j - off (blk x)) with hk
      have hk1 : off x ≤ k := by omega
      have hk2 : k < off (x + 1) := by omega
      obtain ⟨hkm, hs⟩ := h.src_eq x.2 hk1 hk2
      obtain ⟨b1, b2⟩ := h.back_range k hkm
      obtain ⟨-, hp1, hp2⟩ := h.back_pi k hkm
      rw [hs] at b1 b2 hp1 hp2
      refine ⟨⟨back k, b1, b2⟩, Subtype.ext ?_⟩
      show pi (back k) = j
      omega
    refine ⟨?_, hsurj⟩
    refine (Function.Surjective.bijective_of_nat_card_le hsurj ?_).1
    have e1 := nat_card_slots off x
    have e2 := nat_card_slots off (blk x)
    simp only [Slots] at e1 e2 ⊢
    rw [e1, e2]
    omega

theorem EquitableCert.piEquiv_val (h : EquitableCert n m off adj src blk pi back init)
    (x : Fin n) (k : Slots off x) : (h.piEquiv x k).1 = pi k.1 := rfl

/-- The block of each node, as a node. -/
def blkNode (h : ∀ x < n, blk x < n) (x : Fin n) : Fin n := ⟨blk x, h x x.2⟩

/-- Each node's successors match its representative's slots, block for block:
the slot a successor `y` goes to has a target in `y`'s block. -/
theorem EquitableCert.matchSlots (h : EquitableCert n m off adj src blk pi back init)
    (x : Fin n) :
    ∃ τ : succ (csrGraph n off adj) x ≃ Slots off (blk x),
      ∀ y, blk (adj (τ y).1) = blk y.1.1 := by
  refine ⟨(h.slotsEquiv x).symm.trans (h.piEquiv x), fun y => ?_⟩
  set k := (h.slotsEquiv x).symm y
  have hy : y = h.slotsEquiv x k := by simp [k]
  have hkm := (h.src_eq x.2 k.2.1 k.2.2)
  simp only [Equiv.trans_apply, h.piEquiv_val]
  rw [hy, h.slotsEquiv_val, Equiv.symm_apply_apply]
  exact h.pi_blk k.1 hkm.1

/-- **Soundness of an accepted certificate.** "Same block" is a counting
bisimulation of the CSR graph with itself that respects the labels. -/
theorem isCountingBisim_of_cert (h : EquitableCert n m off adj src blk pi back init) :
    IsCountingBisim (csrGraph n off adj) (csrGraph n off adj)
      (labelRel (fun x : Fin n => init x) (fun x : Fin n => init x))
      (fun a b => blk a = blk b) where
  sub a b hab := by
    show init a = init b
    rw [h.label a a.2, h.label b b.2, hab]
  matching a b hab := by
    obtain ⟨τa, ha⟩ := h.matchSlots a
    obtain ⟨τb, hb⟩ := h.matchSlots b
    refine ⟨τa.trans ((Equiv.cast (congrArg (Slots off) hab)).trans τb.symm), fun y => ?_⟩
    simp only [Equiv.trans_apply]
    set z := τb.symm (Equiv.cast (congrArg (Slots off) hab) (τa y))
    have hz : τb z = Equiv.cast (congrArg (Slots off) hab) (τa y) := by simp [z]
    have := hb z
    rw [hz, slots_cast_val hab, ha y] at this
    exact this

/-- Every two nodes that an accepted certificate puts in one block are
counting bisimilar under their labels. -/
theorem countingBisimilar_of_cert (h : EquitableCert n m off adj src blk pi back init)
    {a b : Fin n} (hab : blk a = blk b) :
    CountingBisimilar (csrGraph n off adj) (csrGraph n off adj)
      (labelRel (fun x : Fin n => init x) (fun x : Fin n => init x)) a b :=
  ⟨_, isCountingBisim_of_cert h, hab⟩

end Cert

/-! ## Completeness of hashed rounds -/

section Rounds

variable {V : Type*} {K : Digraph V}

/-- **No wrong splits.** Rounds `P i` that start no finer than the labels, and
keep two nodes together whenever they were together and their successors match
one to one inside `P i`, contain colour refinement round by round. -/
theorem crRel_le_of_rounds [∀ a, Finite (succ K a)] {L : Type*} (κ : V → L)
    (P : ℕ → V → V → Prop) (h0 : ∀ a b, κ a = κ b → P 0 a b)
    (hstep : ∀ i a b, P i a b → (∃ σ : succ K a ≃ succ K b, ∀ x, P i x.1 (σ x).1) →
      P (i + 1) a b) :
    ∀ i a b, crRel K κ i a b → P i a b := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    intro a b ⟨hab, hcount⟩
    obtain ⟨σ, hσ⟩ := (matching_iff_counts (crRel_equivalence κ i)).2 hcount
    exact hstep i a b (ih a b hab) ⟨σ, fun x => ih _ _ (hσ x)⟩

/-- So such rounds never separate counting bisimilar nodes, whenever they stop. -/
theorem countingBisimilar_le_of_rounds [∀ a, Finite (succ K a)] {L : Type*} (κ : V → L)
    (P : ℕ → V → V → Prop) (h0 : ∀ a b, κ a = κ b → P 0 a b)
    (hstep : ∀ i a b, P i a b → (∃ σ : succ K a ≃ succ K b, ∀ x, P i x.1 (σ x).1) →
      P (i + 1) a b)
    (i : ℕ) {a b : V} (h : CountingBisimilar K K (labelRel κ κ) a b) : P i a b := by
  apply crRel_le_of_rounds κ P h0 hstep i a b
  rw [crRel_eq_cbIter]
  exact countingBisimilar_le_cbIter i h

/-- **Hashed signatures meet the step condition.** If round `i + 1`'s colour of
`x` is any function of its round-`i` colour and the sum, in a commutative
monoid, of a hash of its successors' round-`i` colours, then nodes of one
colour whose successors match inside round `i` keep one colour. -/
theorem hash_rounds_step [∀ a, Fintype (succ K a)] {C M : Type*} [AddCommMonoid M]
    (c : ℕ → V → C) (hsh : C → M) (Φ : ℕ → C → M → C)
    (hc : ∀ i x, c (i + 1) x = Φ i (c i x) (∑ y : succ K x, hsh (c i y.1)))
    (i : ℕ) (a b : V) (hab : c i a = c i b)
    (hσ : ∃ σ : succ K a ≃ succ K b, ∀ x, c i x.1 = c i (σ x).1) :
    c (i + 1) a = c (i + 1) b := by
  obtain ⟨σ, hσ⟩ := hσ
  rw [hc, hc, hab]
  congr 1
  exact Fintype.sum_equiv σ _ _ (fun x => by rw [hσ x])

end Rounds

end MetaGraph
