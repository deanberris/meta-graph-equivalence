import MetaGraph.KernelSpec
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Checked refinement rounds never split bisimilar nodes (issue #33)

`KernelSpec.lean` covers one half of the kernel's correctness: an accepted
certificate means no wrong merges. This file covers the other half for the
code that ran.

The Pia kernel `check_round` accepts a refinement round only when

* `sgn x` is the signature of `x`: a function `Φ` of its block and of the
  sum, over its edge slots, of a hash of the target's block (`RoundCert.sig`,
  the postcondition `sig_at`), and
* the new block is a function of the signature. The kernel checks this with
  a sorted order: `ord` is a permutation, signatures do not decrease along
  it, and neighbours with equal signatures share a block (`FnCert`, the
  postconditions `perm_at` and `step_at`). `FnCert.fn` derives the function
  property from those local facts.

`no_wrong_splits`: if round 0 and every later round were accepted, nodes
that are counting bisimilar have the same block after any number of rounds.
No property of the hash is used: sums are in any commutative monoid, and
wrapping `u64` addition is one.

`blocks_exact`: together with an accepted `EquitableCert` for the final
blocks, "same block" is exactly counting bisimilarity.

As in `KernelSpec.lean`, the match between these structures and the Pia
postconditions is by reading; no tool checks it.
-/

namespace MetaGraph

/-- The postconditions of `check_fn` on acceptance: `ord` is a permutation of
the nodes, keys do not decrease along it, and neighbours with equal keys have
equal blocks. -/
structure FnCert {S : Type*} [LinearOrder S] (n : ℕ) (key : ℕ → S) (blk ord inv : ℕ → ℕ) :
    Prop where
  /-- `perm_at ord inv j` -/
  perm : ∀ j < n, ord j < n ∧ inv (ord j) = j
  /-- `step_at key blk ord j` -/
  step : ∀ j, j + 1 < n → key (ord j) ≤ key (ord (j + 1)) ∧
    (key (ord j) = key (ord (j + 1)) → blk (ord j) = blk (ord (j + 1)))

section Fn

variable {S : Type*} [LinearOrder S] {n : ℕ} {key : ℕ → S} {blk ord inv : ℕ → ℕ}

theorem FnCert.surj (h : FnCert n key blk ord inv) {x : ℕ} (hx : x < n) :
    ∃ j < n, ord j = x := by
  let f : Fin n → Fin n := fun j => ⟨ord j, (h.perm j j.2).1⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have e : ord i = ord j := congrArg Fin.val hij
    have hi := (h.perm i i.2).2
    have hj := (h.perm j j.2).2
    rw [e] at hi
    exact Fin.ext (hi.symm.trans hj)
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨x, hx⟩
  exact ⟨j, j.2, congrArg Fin.val hj⟩

theorem FnCert.mono (h : FnCert n key blk ord inv) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    key (ord i) ≤ key (ord j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.step j hj).1

theorem FnCert.chain (h : FnCert n key blk ord inv) {i j : ℕ} (hij : i ≤ j) (hj : j < n)
    (he : key (ord i) = key (ord j)) : blk (ord i) = blk (ord j) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h1 : key (ord i) ≤ key (ord j) := h.mono hij (by omega)
    have h2 := (h.step j hj).1
    have e1 : key (ord i) = key (ord j) := le_antisymm h1 (he ▸ h2)
    exact (ih (by omega) e1).trans ((h.step j hj).2 (e1.symm.trans he))

/-- **The block is a function of the key.** -/
theorem FnCert.fn (h : FnCert n key blk ord inv) {x y : ℕ} (hx : x < n) (hy : y < n)
    (he : key x = key y) : blk x = blk y := by
  obtain ⟨i, hi, rfl⟩ := h.surj hx
  obtain ⟨j, hj, rfl⟩ := h.surj hy
  rcases le_total i j with hij | hij
  · exact h.chain hij hj he
  · exact (h.chain hij hi he.symm).symm

end Fn

/-- The postconditions of `check_round` on acceptance. `hsh` and `Φ` stand
for the kernel's hash of a block and its signature function; nothing is
assumed about them. -/
structure RoundCert {S M : Type*} [LinearOrder S] [AddCommMonoid M] (n : ℕ)
    (off adj blk nblk : ℕ → ℕ) (sgn : ℕ → S) (ord inv : ℕ → ℕ) (hsh : ℕ → M) (Φ : ℕ → M → S) :
    Prop where
  /-- `sig_at off adj blk sgn x`: the signature, with the spec sum `ssum`
  over the node's edge slots. -/
  sig : ∀ x < n, sgn x = Φ (blk x) (∑ k ∈ Finset.Ico (off x) (off (x + 1)), hsh (blk (adj k)))
  /-- the new block is a function of the signature -/
  fn : FnCert n sgn nblk ord inv

section Rounds

variable {n m : ℕ} {off adj src blk pi back : ℕ → ℕ} {L : Type*} {init : ℕ → L}

/-- A matching of the successors of `a` and `b` that respects a colouring
makes the slot sums equal. -/
theorem slot_sum_eq {M : Type*} [AddCommMonoid M]
    (h : EquitableCert n m off adj src blk pi back init) (c : ℕ → ℕ) (hsh : ℕ → M)
    {a b : Fin n} (σ : succ (csrGraph n off adj) a ≃ succ (csrGraph n off adj) b)
    (hσ : ∀ x, c x.1 = c (σ x).1) :
    ∑ k ∈ Finset.Ico (off a) (off (a + 1)), hsh (c (adj k)) =
      ∑ k ∈ Finset.Ico (off b) (off (b + 1)), hsh (c (adj k)) := by
  let e : Slots off a ≃ Slots off b := (h.slotsEquiv a).trans (σ.trans (h.slotsEquiv b).symm)
  have he : ∀ k : Slots off a, c (adj (e k).1) = c (adj k.1) := by
    intro k
    have h1 : (h.slotsEquiv b (e k)).1.1 = adj (e k).1 := h.slotsEquiv_val b (e k)
    have h2 : h.slotsEquiv b (e k) = σ (h.slotsEquiv a k) := by simp [e]
    have h3 := hσ (h.slotsEquiv a k)
    rw [h.slotsEquiv_val] at h3
    rw [← h1, h2, ← h3]
  refine Finset.sum_bij' (fun k hk => (e (⟨k, Finset.mem_Ico.mp hk⟩ : Slots off a)).1)
    (fun k hk => (e.symm (⟨k, Finset.mem_Ico.mp hk⟩ : Slots off b)).1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_Ico.mpr (e (⟨k, Finset.mem_Ico.mp hk⟩ : Slots off a)).2
  · intro k hk
    exact Finset.mem_Ico.mpr (e.symm (⟨k, Finset.mem_Ico.mp hk⟩ : Slots off b)).2
  · intro k hk
    exact congrArg Subtype.val (e.symm_apply_apply (⟨k, Finset.mem_Ico.mp hk⟩ : Slots off a))
  · intro k hk
    exact congrArg Subtype.val (e.apply_symm_apply (⟨k, Finset.mem_Ico.mp hk⟩ : Slots off b))
  · intro k hk
    exact congrArg hsh (he (⟨k, Finset.mem_Ico.mp hk⟩ : Slots off a)).symm

/-- **No wrong splits for the run that was checked.** Suppose the graph is a
valid CSR graph (`h`), the initial blocks `c 0` are a function of the labels
(round 0 accepted by `check_fn`), and each of the first `R` rounds was
accepted by `check_round`. Then counting bisimilar nodes have the same block
after `R` rounds, whatever the hash. -/
theorem no_wrong_splits {S M : Type*} [LinearOrder S] [AddCommMonoid M] [LinearOrder L]
    (h : EquitableCert n m off adj src blk pi back init)
    (c : ℕ → ℕ → ℕ) (R : ℕ) {ord₀ inv₀ : ℕ → ℕ} (h0 : FnCert n init (c 0) ord₀ inv₀)
    (hsh : ℕ → M) (Φ : ℕ → M → S)
    (hr : ∀ i < R, ∃ (sgn : ℕ → S) (ord inv : ℕ → ℕ),
      RoundCert n off adj (c i) (c (i + 1)) sgn ord inv hsh Φ)
    {a b : Fin n}
    (hab : CountingBisimilar (csrGraph n off adj) (csrGraph n off adj)
      (labelRel (fun x : Fin n => init x) (fun x : Fin n => init x)) a b) :
    c R a = c R b := by
  have : ∀ a, Finite (succ (csrGraph n off adj) a) := fun a =>
    Finite.of_equiv _ (h.slotsEquiv a)
  have key := countingBisimilar_le_of_rounds (K := csrGraph n off adj)
    (fun x : Fin n => init x) (fun i x y => R < i ∨ c i x = c i y)
    (fun x y hxy => Or.inr (h0.fn x.2 y.2 hxy))
    (fun i x y hP hm => by
      by_cases hi : R < i + 1
      · exact Or.inl hi
      · right
        have hiR : i < R := by omega
        obtain ⟨sgn, ord, inv, hc⟩ := hr i hiR
        have hxy : c i x = c i y := hP.resolve_left (by omega)
        obtain ⟨σ, hσ⟩ := hm
        have hσ' : ∀ z, c i z.1 = c i (σ z).1 := fun z => (hσ z).resolve_left (by omega)
        refine hc.fn.fn x.2 y.2 ?_
        rw [hc.sig x x.2, hc.sig y y.2, hxy, slot_sum_eq h (c i) hsh σ hσ'])
    R hab
  exact key.resolve_left (lt_irrefl R)

/-- **The checked result is exactly counting bisimilarity.** If, in addition,
the certificate's blocks `blk` (accepted by `check_equitable`) are a function
of the final round's blocks, then two nodes have the same final block iff
they are counting bisimilar. -/
theorem blocks_exact {S M : Type*} [LinearOrder S] [AddCommMonoid M] [LinearOrder L]
    (h : EquitableCert n m off adj src blk pi back init)
    (c : ℕ → ℕ → ℕ) (R : ℕ) {ord₀ inv₀ : ℕ → ℕ} (h0 : FnCert n init (c 0) ord₀ inv₀)
    (hsh : ℕ → M) (Φ : ℕ → M → S)
    (hr : ∀ i < R, ∃ (sgn : ℕ → S) (ord inv : ℕ → ℕ),
      RoundCert n off adj (c i) (c (i + 1)) sgn ord inv hsh Φ)
    {ordF invF : ℕ → ℕ} (hF : FnCert n (c R) blk ordF invF) {a b : Fin n} :
    c R a = c R b ↔
      CountingBisimilar (csrGraph n off adj) (csrGraph n off adj)
        (labelRel (fun x : Fin n => init x) (fun x : Fin n => init x)) a b :=
  ⟨fun hab => countingBisimilar_of_cert h (hF.fn a.2 b.2 hab),
   no_wrong_splits h c R h0 hsh Φ hr⟩

end Rounds

end MetaGraph
