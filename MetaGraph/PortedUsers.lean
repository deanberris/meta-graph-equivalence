import MetaGraph.MixedSearch

/-!
# Keys over users that see operand positions (issue #58)

`key_invariant_of_downWellDefined` (#47) refines keys by the multiset of a
node's users. That pass cannot tell the operands of one ordered user
apart: the twelve heads feeding a `concat` all have "one user, the
concat". Yet a mixed isomorphism keeps operand positions at ordered nodes,
so the position is invariant information.

Here a node's uses are split in two:

* `IsCommPreds`: its commutative users, once per use;
* `IsOrdUses`: the pairs (ordered user, operand position) at which it
  occurs.

`PortedDown` says the new key is a function of the old key, the multiset
of the commutative users' keys, and the multiset of (ordered user's key,
position). `key_invariant_of_portedDown`: on a graph with no infinite
backward path every mixed isomorphism preserves such a key. The Pia kernel
`rank_users_ported` computes one, as a hash.
-/

namespace MetaGraph

variable {V W L C : Type*} {G : MixedGraph V} {H : MixedGraph W}
  {κ₁ : V → L} {κ₂ : W → L} {comm : L → Prop}

/-- `cp a` lists the commutative users of `a`, once per use. -/
def IsCommPreds [DecidableEq V] (G : MixedGraph V) (κ : V → L)
    (comm : L → Prop) [DecidablePred comm] (cp : V → List V) : Prop :=
  ∀ a p, (cp a).count p = if comm (κ p) then (G.ops p).count a else 0

/-- `ou a` lists the (ordered user, position) pairs at which `a` is an operand. -/
def IsOrdUses [DecidableEq V] (G : MixedGraph V) (κ : V → L)
    (comm : L → Prop) [DecidablePred comm] (ou : V → List (V × ℕ)) : Prop :=
  ∀ a p j, (ou a).count (p, j) = if ¬ comm (κ p) ∧ (G.ops p)[j]? = some a then 1 else 0

/-- The key is a function of the base key, the commutative users' keys as
a multiset, and the ordered users' keys with positions as a multiset. -/
def PortedDown (cp₁ : V → List V) (cp₂ : W → List W) (ou₁ : V → List (V × ℕ))
    (ou₂ : W → List (W × ℕ)) (base₁ : V → C) (base₂ : W → C)
    (down₁ : V → C) (down₂ : W → C) : Prop :=
  ∀ a b, base₁ a = base₂ b → ((cp₁ a).map down₁).Perm ((cp₂ b).map down₂) →
    ((ou₁ a).map fun u => (down₁ u.1, u.2)).Perm ((ou₂ b).map fun u => (down₂ u.1, u.2)) →
    down₁ a = down₂ b

variable [DecidableEq V] [DecidableEq W] [DecidablePred comm]

/-- A mixed isomorphism carries commutative users to commutative users. -/
theorem MixedIso.commPreds_perm (f : MixedIso G H κ₁ κ₂ comm)
    {cp₁ : V → List V} {cp₂ : W → List W}
    (h₁ : IsCommPreds G κ₁ comm cp₁) (h₂ : IsCommPreds H κ₂ comm cp₂) (a : V) :
    (cp₂ (f.toEquiv a)).Perm ((cp₁ a).map f.toEquiv) := by
  rw [List.perm_iff_count]
  intro q
  obtain ⟨p, rfl⟩ := f.toEquiv.surjective q
  rw [h₂, List.count_map_of_injective _ _ f.toEquiv.injective, h₁]
  have hl : κ₂ (f.toEquiv p) = κ₁ p := (f.label p).symm
  rw [hl]
  split
  · next hc =>
    have h : (H.ops (f.toEquiv p)).count (f.toEquiv a) =
        ((G.ops p).map f.toEquiv).count (f.toEquiv a) := (f.ops_comm p hc).count_eq _
    rw [h, List.count_map_of_injective _ _ f.toEquiv.injective]
  · rfl

/-- A mixed isomorphism carries ordered uses to ordered uses, position kept. -/
theorem MixedIso.ordUses_perm (f : MixedIso G H κ₁ κ₂ comm)
    {ou₁ : V → List (V × ℕ)} {ou₂ : W → List (W × ℕ)}
    (h₁ : IsOrdUses G κ₁ comm ou₁) (h₂ : IsOrdUses H κ₂ comm ou₂) (a : V) :
    (ou₂ (f.toEquiv a)).Perm ((ou₁ a).map (Prod.map f.toEquiv id)) := by
  have hinj : Function.Injective (Prod.map f.toEquiv (id : ℕ → ℕ)) :=
    Function.Injective.prodMap f.toEquiv.injective Function.injective_id
  rw [List.perm_iff_count]
  rintro ⟨q, j⟩
  obtain ⟨p, rfl⟩ := f.toEquiv.surjective q
  rw [show (f.toEquiv p, j) = Prod.map f.toEquiv id (p, j) from rfl,
    List.count_map_of_injective _ _ hinj, h₁, h₂]
  have hl : κ₂ (f.toEquiv p) = κ₁ p := (f.label p).symm
  show (if ¬ comm (κ₂ (f.toEquiv p)) ∧ (H.ops (f.toEquiv p))[j]? = some (f.toEquiv a)
    then 1 else 0) = _
  rw [hl]
  by_cases hc : comm (κ₁ p)
  · simp [hc]
  · have hops : H.ops (f.toEquiv p) = (G.ops p).map f.toEquiv := f.ops_ord p hc
    have : (H.ops (f.toEquiv p))[j]? = some (f.toEquiv a) ↔ (G.ops p)[j]? = some a := by
      rw [hops, List.getElem?_map]
      cases h : (G.ops p)[j]? with
      | none => simp
      | some z => simp [f.toEquiv.injective.eq_iff]
    simp [hc, this]

/-- **Keys over users with operand positions are invariant.** -/
theorem key_invariant_of_portedDown
    {cp₁ : V → List V} {cp₂ : W → List W} {ou₁ : V → List (V × ℕ)} {ou₂ : W → List (W × ℕ)}
    {base₁ : V → C} {base₂ : W → C} {down₁ : V → C} {down₂ : W → C}
    (hwf : WellFounded fun p a => G.toDigraph.Adj p a)
    (hc₁ : IsCommPreds G κ₁ comm cp₁) (hc₂ : IsCommPreds H κ₂ comm cp₂)
    (ho₁ : IsOrdUses G κ₁ comm ou₁) (ho₂ : IsOrdUses H κ₂ comm ou₂)
    (hw : PortedDown cp₁ cp₂ ou₁ ou₂ base₁ base₂ down₁ down₂)
    (f : MixedIso G H κ₁ κ₂ comm) (hbase : ∀ x, base₂ (f.toEquiv x) = base₁ x) (a : V) :
    down₂ (f.toEquiv a) = down₁ a := by
  induction a using hwf.induction with
  | _ a ih =>
    refine (hw a (f.toEquiv a) (hbase a).symm ?_ ?_).symm
    · have hmap : ((cp₁ a).map f.toEquiv).map down₂ = (cp₁ a).map down₁ := by
        rw [List.map_map]
        refine List.map_congr_left fun p hp => ih p ?_
        show a ∈ G.ops p
        have hpos : 0 < (cp₁ a).count p := List.count_pos_iff.mpr hp
        rw [hc₁] at hpos
        split at hpos
        · exact List.count_pos_iff.mp hpos
        · exact absurd hpos (lt_irrefl 0)
      rw [← hmap]
      exact ((f.commPreds_perm hc₁ hc₂ a).map down₂).symm
    · have hmap : ((ou₁ a).map (Prod.map f.toEquiv id)).map (fun u => (down₂ u.1, u.2)) =
          (ou₁ a).map fun u => (down₁ u.1, u.2) := by
        rw [List.map_map]
        refine List.map_congr_left fun u hu => ?_
        obtain ⟨p, j⟩ := u
        have hpos : 0 < (ou₁ a).count (p, j) := List.count_pos_iff.mpr hu
        rw [ho₁] at hpos
        split at hpos
        · next h =>
          have hmem : a ∈ G.ops p := List.mem_of_getElem? h.2
          show (down₂ (f.toEquiv p), j) = (down₁ p, j)
          rw [ih p hmem]
        · exact absurd hpos (lt_irrefl 0)
      rw [← hmap]
      exact ((f.ordUses_perm ho₁ ho₂ a).map _).symm

end MetaGraph
