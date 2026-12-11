import MetaGraph.Counting
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Iterate

/-!
# The refinement algorithm computes counting bisimilarity, in at most |V|·|W| rounds

`CountingBisimilar` is defined as the greatest counting bisimulation. Here it
is computed by iteration on the meta-graph:

    R₀ = E,
    R_{i+1}(a, b) = R_i(a, b) ∧ ∃ σ : succ a ≃ succ b, ∀ x, R_i(x, σ x).

* `countingBisimilar_le_cbIter`: every round over-approximates counting
  bisimilarity.
* `cbIter_stable_le`: once a round changes nothing, the relation is a
  counting bisimulation, so it equals counting bisimilarity.
* `exists_stable_le_card`: on finite graphs some round `i ≤ |V × W|` is
  stable. Each unstable round removes at least one pair.
* `countingBisimilar_iff_cbIter`: **counting bisimilarity is round
  `|V|·|W|` of the iteration.**

Each round asks, for every pair, whether a perfect matching between two
successor sets exists inside the current relation. That is bipartite
matching, which is polynomial (cited). So the whole fixpoint is polynomial,
and the round bound is proved here. When `E` is an equivalence, a round is
ordinary colour refinement: compare the multisets of successor classes.

With `iso_iff_exists_tuple`, this makes the `IR_k` decision procedure an
algorithm with a proved polynomial number of rounds. Only the per-round
matching cost is cited.
-/

namespace MetaGraph

variable {V W : Type*} (G : Digraph V) (H : Digraph W)

/-- One refinement round on the meta-graph. -/
def cbStep (R : V → W → Prop) : V → W → Prop :=
  fun a b => R a b ∧ ∃ σ : succ G a ≃ succ H b, ∀ x, R x.1 (σ x).1

/-- Round `i` of the refinement, starting from `E`. -/
def cbIter (E : V → W → Prop) (i : ℕ) : V → W → Prop := (cbStep G H)^[i] E

variable {G H} {E : V → W → Prop}

theorem cbIter_zero : cbIter G H E 0 = E := rfl

theorem cbIter_succ (i : ℕ) : cbIter G H E (i + 1) = cbStep G H (cbIter G H E i) :=
  Function.iterate_succ_apply' _ _ _

theorem cbIter_succ_le {i : ℕ} {a : V} {b : W} (h : cbIter G H E (i + 1) a b) :
    cbIter G H E i a b := by
  rw [cbIter_succ] at h
  exact h.1

theorem cbIter_le_zero (i : ℕ) {a : V} {b : W} (h : cbIter G H E i a b) : E a b := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih (cbIter_succ_le h)

/-- Every round contains counting bisimilarity. -/
theorem countingBisimilar_le_cbIter (i : ℕ) {a : V} {b : W}
    (h : CountingBisimilar G H E a b) : cbIter G H E i a b := by
  induction i generalizing a b with
  | zero => exact isCountingBisim_countingBisimilar.sub a b h
  | succ i ih =>
    rw [cbIter_succ]
    obtain ⟨σ, hσ⟩ := isCountingBisim_countingBisimilar.matching a b h
    exact ⟨ih h, σ, fun x => ih (hσ x)⟩

/-- A stable round is a counting bisimulation, hence inside counting
bisimilarity. -/
theorem cbIter_stable_le {i : ℕ} (hst : cbStep G H (cbIter G H E i) = cbIter G H E i)
    {a : V} {b : W} (h : cbIter G H E i a b) : CountingBisimilar G H E a b := by
  refine IsCountingBisim.le_countingBisimilar (R := cbIter G H E i)
    ⟨fun a b h => cbIter_le_zero i h, fun a b h => ?_⟩ h
  rw [← hst] at h
  exact h.2

/-- Once a round is stable, all later rounds are the same. -/
theorem cbIter_eq_of_stable {i j : ℕ} (hij : i ≤ j)
    (hst : cbStep G H (cbIter G H E i) = cbIter G H E i) :
    cbIter G H E j = cbIter G H E i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  unfold cbIter at hst ⊢
  rw [add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed hst k

/-- The pairs of a relation, as a set. -/
def pairs (R : V → W → Prop) : Set (V × W) := {p | R p.1 p.2}

/-- **Termination.** On finite graphs, some round `i ≤ |V × W|` is stable. -/
theorem exists_stable_le_card [Finite V] [Finite W] :
    ∃ i ≤ Nat.card (V × W), cbStep G H (cbIter G H E i) = cbIter G H E i := by
  by_contra hne
  push Not at hne
  have key : ∀ i, i ≤ Nat.card (V × W) + 1 →
      (pairs (cbIter G H E i)).ncard + i ≤ Nat.card (V × W) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using Set.ncard_le_card (pairs (cbIter G H E 0))
    | succ i ih =>
      intro hi
      have hle := ih (by omega)
      have hss : pairs (cbIter G H E (i + 1)) ⊂ pairs (cbIter G H E i) := by
        refine ⟨fun p hp => cbIter_succ_le hp, fun hsub => hne i (by omega) ?_⟩
        rw [← cbIter_succ]
        funext a b
        exact propext ⟨fun h => cbIter_succ_le h, fun h => hsub (show (a, b) ∈ _ from h)⟩
      have hlt := Set.ncard_lt_ncard hss (Set.toFinite _)
      omega
  have := key (Nat.card (V × W) + 1) le_rfl
  omega

/-- **The refinement algorithm is correct, with a proved round bound.** On
finite graphs, counting bisimilarity is exactly round `|V × W|` of the
iteration. -/
theorem countingBisimilar_iff_cbIter [Finite V] [Finite W] {a : V} {b : W} :
    CountingBisimilar G H E a b ↔ cbIter G H E (Nat.card (V × W)) a b := by
  obtain ⟨i, hi, hst⟩ := exists_stable_le_card (G := G) (H := H) (E := E)
  rw [cbIter_eq_of_stable hi hst]
  exact ⟨countingBisimilar_le_cbIter i, cbIter_stable_le hst⟩

end MetaGraph
