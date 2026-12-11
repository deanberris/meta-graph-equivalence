import MetaGraph.Basic

/-!
# Saturation: compressing the greatest bisimulation inside `E`

Suppose `S` is a bisimulation of `G` with itself and `T` one of `H` with
itself (for example, the block relations of stable partitions), and the
equivalence function `E` is *saturated* by them: `a ~S a₀`, `E a₀ b₀` and
`b₀ ~T b` imply `E a b`. Then:

* `bisimilar_saturated`: the greatest bisimulation inside `E` is itself
  saturated, i.e. a union of `S`-block × `T`-block rectangles.
* `bisimilar_iff_quotient`: when `S`, `T` are setoids, deciding
  bisimilarity inside `E` reduces exactly to the quotient graphs `G/S`, `H/T`
  with the lifted relation.
* `saturated_of_le`: any `S` that only relates nodes with the same `E`-row and
  any `T` that only relates nodes with the same `E`-column saturate `E`.

Algorithmically: partition `V` by `E`-rows and `W` by `E`-columns, refine to a
stable partition (Paige–Tarjan, `O(m log n)`), quotient, and solve the
remaining general problem on the (possibly much smaller) quotients.
-/

namespace MetaGraph

variable {V W : Type*} {G : Digraph V} {H : Digraph W} {E : V → W → Prop}

/-- `S` is a bisimulation of `G` with itself, with no constraint on matched nodes. -/
abbrev IsAutoBisim (G : Digraph V) (S : V → V → Prop) : Prop :=
  IsBisim G G (fun _ _ => True) S

/-- `E` is saturated by `S` (on the left) and `T` (on the right). -/
def Saturated (S : V → V → Prop) (T : W → W → Prop) (E : V → W → Prop) : Prop :=
  ∀ a a₀ b₀ b, S a a₀ → E a₀ b₀ → T b₀ b → E a b

/-- Composing a bisimulation inside `E` with self-bisimulations on either side
gives a bisimulation, still inside `E` when `E` is saturated. -/
theorem IsBisim.saturate {S : V → V → Prop} {T : W → W → Prop} {R : V → W → Prop}
    (hS : IsAutoBisim G S) (hT : IsAutoBisim H T) (hsat : Saturated S T E)
    (hR : IsBisim G H E R) :
    IsBisim G H E (fun a b => ∃ a₀ b₀, S a a₀ ∧ R a₀ b₀ ∧ T b₀ b) where
  sub := fun a b ⟨a₀, b₀, h1, h2, h3⟩ => hsat a a₀ b₀ b h1 (hR.sub _ _ h2) h3
  forth := by
    rintro a b ⟨a₀, b₀, h1, h2, h3⟩ a' ha'
    obtain ⟨a₀', ha₀', h1'⟩ := hS.forth a a₀ h1 a' ha'
    obtain ⟨b₀', hb₀', h2'⟩ := hR.forth a₀ b₀ h2 a₀' ha₀'
    obtain ⟨b', hb', h3'⟩ := hT.forth b₀ b h3 b₀' hb₀'
    exact ⟨b', hb', a₀', b₀', h1', h2', h3'⟩
  back := by
    rintro a b ⟨a₀, b₀, h1, h2, h3⟩ b' hb'
    obtain ⟨b₀', hb₀', h3'⟩ := hT.back b₀ b h3 b' hb'
    obtain ⟨a₀', ha₀', h2'⟩ := hR.back a₀ b₀ h2 b₀' hb₀'
    obtain ⟨a', ha', h1'⟩ := hS.back a a₀ h1 a₀' ha₀'
    exact ⟨a', ha', a₀', b₀', h1', h2', h3'⟩

/-- **Saturation lemma.** The greatest bisimulation inside a saturated `E` is a
union of blocks: if `a ~S a₀`, `a₀` and `b₀` are bisimilar, and `b₀ ~T b`, then
`a` and `b` are bisimilar. -/
theorem bisimilar_saturated {S : V → V → Prop} {T : W → W → Prop}
    (hS : IsAutoBisim G S) (hT : IsAutoBisim H T) (hsat : Saturated S T E)
    {a a₀ : V} {b₀ b : W} (h1 : S a a₀) (h2 : Bisimilar G H E a₀ b₀) (h3 : T b₀ b) :
    Bisimilar G H E a b :=
  (IsBisim.saturate hS hT hsat (isBisim_bisimilar G H E)).le_bisimilar ⟨a₀, b₀, h1, h2, h3⟩

/-- Nodes with the same `E`-row. -/
def RowEquiv (E : V → W → Prop) (a a' : V) : Prop := ∀ b, E a b ↔ E a' b

/-- Nodes with the same `E`-column. -/
def ColEquiv (E : V → W → Prop) (b b' : W) : Prop := ∀ a, E a b ↔ E a b'

/-- Relations that refine the row and column partitions of `E` saturate `E`. -/
theorem saturated_of_le {S : V → V → Prop} {T : W → W → Prop}
    (hS : ∀ a a', S a a' → RowEquiv E a a') (hT : ∀ b b', T b b' → ColEquiv E b b') :
    Saturated S T E :=
  fun a a₀ b₀ b h1 h2 h3 => (hS a a₀ h1 b).2 ((hT b₀ b h3 a₀).1 h2)

section Quotient

variable [sV : Setoid V] [sW : Setoid W]

/-- The quotient digraph: `[x] ⟶ [y]` iff some representatives are adjacent. -/
def quotientGraph (G : Digraph V) (s : Setoid V) : Digraph (Quotient s) where
  Adj p q := ∃ x y, Quotient.mk s x = p ∧ Quotient.mk s y = q ∧ G.Adj x y

/-- The equivalence function lifted to blocks. -/
def liftRel (sV : Setoid V) (sW : Setoid W) (E : V → W → Prop) :
    Quotient sV → Quotient sW → Prop :=
  fun p q => ∃ a b, Quotient.mk sV a = p ∧ Quotient.mk sW b = q ∧ E a b

/-- **Reduction to quotients.** If the setoids are self-bisimulations (stable
partitions) and saturate `E`, then bisimilarity inside `E` coincides with
bisimilarity of the blocks in the quotient graphs. -/
theorem bisimilar_iff_quotient
    (hS : IsAutoBisim G (fun x y : V => x ≈ y)) (hT : IsAutoBisim H (fun x y : W => x ≈ y))
    (hsat : Saturated (fun x y : V => x ≈ y) (fun x y : W => x ≈ y) E) (a : V) (b : W) :
    Bisimilar G H E a b ↔
      Bisimilar (quotientGraph G sV) (quotientGraph H sW) (liftRel sV sW E) ⟦a⟧ ⟦b⟧ := by
  constructor
  · intro h
    refine IsBisim.le_bisimilar (R := fun p q => ∃ a b, ⟦a⟧ = p ∧ ⟦b⟧ = q ∧
      Bisimilar G H E a b) ⟨?_, ?_, ?_⟩ ⟨a, b, rfl, rfl, h⟩
    · rintro _ _ ⟨a, b, rfl, rfl, h⟩
      exact ⟨a, b, rfl, rfl, (isBisim_bisimilar G H E).sub a b h⟩
    · rintro _ _ ⟨a, b, rfl, rfl, h⟩ _ ⟨x, y, hx, rfl, hxy⟩
      have hxb : Bisimilar G H E x b :=
        bisimilar_saturated hS hT hsat (Quotient.exact hx) h (Quotient.exact rfl)
      obtain ⟨b', hb', h'⟩ := (isBisim_bisimilar G H E).forth x b hxb y hxy
      exact ⟨⟦b'⟧, ⟨b, b', rfl, rfl, hb'⟩, y, b', rfl, rfl, h'⟩
    · rintro _ _ ⟨a, b, rfl, rfl, h⟩ _ ⟨x, y, hx, rfl, hxy⟩
      have hax : Bisimilar G H E a x :=
        bisimilar_saturated hS hT hsat (Quotient.exact rfl) h (Quotient.exact hx.symm)
      obtain ⟨a', ha', h'⟩ := (isBisim_bisimilar G H E).back a x hax y hxy
      exact ⟨⟦a'⟧, ⟨a, a', rfl, rfl, ha'⟩, a', y, rfl, rfl, h'⟩
  · rintro ⟨R', hR', hab⟩
    refine IsBisim.le_bisimilar (R := fun a b => R' ⟦a⟧ ⟦b⟧) ⟨?_, ?_, ?_⟩ hab
    · intro a b h
      obtain ⟨a₀, b₀, e1, e2, hE⟩ := hR'.sub _ _ h
      exact hsat a a₀ b₀ b (Quotient.exact e1.symm) hE (Quotient.exact e2)
    · intro a b h a' ha'
      obtain ⟨_, ⟨x, y, hx, rfl, hxy⟩, h'⟩ := hR'.forth _ _ h ⟦a'⟧ ⟨a, a', rfl, rfl, ha'⟩
      obtain ⟨b', hb', hyb'⟩ := hT.forth x b (Quotient.exact hx) y hxy
      refine ⟨b', hb', ?_⟩
      have : (⟦b'⟧ : Quotient sW) = ⟦y⟧ := (Quotient.sound hyb').symm
      simpa only [this] using h'
    · intro a b h b' hb'
      obtain ⟨_, ⟨x, y, hx, rfl, hxy⟩, h'⟩ := hR'.back _ _ h ⟦b'⟧ ⟨b, b', rfl, rfl, hb'⟩
      obtain ⟨a', ha', hya'⟩ := hS.forth x a (Quotient.exact hx) y hxy
      refine ⟨a', ha', ?_⟩
      have : (⟦a'⟧ : Quotient sV) = ⟦y⟧ := (Quotient.sound hya').symm
      simpa only [this] using h'

end Quotient

end MetaGraph
