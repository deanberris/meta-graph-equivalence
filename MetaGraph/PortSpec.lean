import MetaGraph.Ports

/-!
# What `check_port_iso` certifies (issue #39)

The Pia kernel `port_iso` (`bench/pia/Bisim.pia`) finds the map of the
parallel traversal; it is proved memory safe and within `3n + m` iterations,
not correct. Its answer is certified by `check_port_iso`, which is proved to
accept only when the postconditions collected in `PortCert` hold.
`portIso_of_cert` shows that those make the map an isomorphism of the CSR port
graphs (`csrPortGraph`: port `p` of `x` is its `p`-th successor
`adj (off x + p)`).

A rejection is the right answer too: by `portIso_unique` and `portIso_iff`
the traversal's map is the only candidate. That the kernel computes that map
is not proved in Pia (#33 closed the analogous gap for refinement by checking each round; #56 tracks this one).

As in `KernelSpec.lean`, transcribing the Pia `ensures` clauses into
`PortCert` is a manual step, field for field.
-/

namespace MetaGraph

/-- The port graph of a CSR pair on `Fin n`: port `p` of `x` is present when
`p` is below the degree, and leads to `adj (off x + p)`. -/
def csrPortGraph (n : ℕ) (off adj : ℕ → ℕ) : PortGraph (Fin n) ℕ where
  next x p := if h : p < off (x + 1) - off x ∧ adj (off x + p) < n then
    some ⟨adj (off x + p), h.2⟩ else none

/-- The postconditions of `check_port_iso` on acceptance, over `ℕ`, with
`n = len f` and `m = len adj1`. -/
structure PortCert (n m : ℕ) (off1 adj1 src1 off2 adj2 f g : ℕ → ℕ) {L : Type*}
    (init1 init2 : ℕ → L) : Prop where
  /-- `off1.[len f] = len adj1` -/
  off_n : off1 n = m
  /-- `off1.[x] <= off1.[x + 1]` -/
  mono : ∀ x < n, off1 x ≤ off1 (x + 1)
  /-- `adj1.[k] < len f` -/
  adj_lt : ∀ k < m, adj1 k < n
  /-- `owns off1 (len f) src1.[k] k` -/
  owns : ∀ k < m, src1 k < n ∧ off1 (src1 k) ≤ k ∧ k < off1 (src1 k + 1)
  /-- `perm_at f g x` -/
  perm : ∀ x < n, f x < n ∧ g (f x) = x
  /-- `node_at`: labels, -/
  label : ∀ x < n, init1 x = init2 (f x)
  /-- and degrees. -/
  degree : ∀ x < n, off1 (x + 1) + off2 (f x) = off2 (f x + 1) + off1 x
  /-- `edge_at` -/
  edge : ∀ k < m, adj2 (off2 (f (src1 k)) + (k - off1 (src1 k))) = f (adj1 k)

variable {n m : ℕ} {off1 adj1 src1 off2 adj2 f g : ℕ → ℕ} {L : Type*} {init1 init2 : ℕ → L}

theorem PortCert.off_mono (h : PortCert n m off1 adj1 src1 off2 adj2 f g init1 init2)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : off1 i ≤ off1 j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.mono j (by omega))

theorem PortCert.src_eq (h : PortCert n m off1 adj1 src1 off2 adj2 f g init1 init2) {x k : ℕ}
    (hx : x < n) (h1 : off1 x ≤ k) (h2 : k < off1 (x + 1)) : k < m ∧ src1 k = x := by
  have hkm : k < m := by
    have := h.off_mono (i := x + 1) (j := n) (by omega) le_rfl
    rw [h.off_n] at this; omega
  refine ⟨hkm, ?_⟩
  obtain ⟨hs, hs1, hs2⟩ := h.owns k hkm
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h.off_mono (i := src1 k + 1) (j := x) (by omega) hx.le; omega
  · have := h.off_mono (i := x + 1) (j := src1 k) (by omega) hs.le; omega

/-- **An accepted certificate is a port isomorphism** sending each `x` to
`f x`. -/
theorem portIso_of_cert (h : PortCert n m off1 adj1 src1 off2 adj2 f g init1 init2) :
    ∃ e : PortIso (csrPortGraph n off1 adj1) (csrPortGraph n off2 adj2)
      (fun x : Fin n => init1 x) (fun x : Fin n => init2 x), ∀ x, (e.toEquiv x : ℕ) = f x := by
  let φ : Fin n → Fin n := fun x => ⟨f x, (h.perm x x.2).1⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    have : f a = f b := congrArg Fin.val hab
    apply Fin.ext
    rw [← (h.perm a a.2).2, ← (h.perm b b.2).2, this]
  let e : Fin n ≃ Fin n := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφ)
  have he : ∀ x, e x = φ x := fun _ => rfl
  refine ⟨{ toEquiv := e, label := fun x => h.label x x.2, next := ?_ }, fun x => rfl⟩
  intro x p
  simp only [Equiv.toFun_as_coe, he]
  have hdeg := h.degree x x.2
  have hmono := h.mono x x.2
  by_cases hp : p < off1 (x + 1) - off1 x
  · obtain ⟨hkm, hs⟩ := h.src_eq x.2 (k := off1 x + p) (by omega) (by omega)
    have hadj := h.adj_lt _ hkm
    have hedge := h.edge _ hkm
    rw [hs, show off1 x + p - off1 x = p by omega] at hedge
    have hlt2 : adj2 (off2 (f x) + p) < n := by rw [hedge]; exact (h.perm _ hadj).1
    have hp2 : p < off2 (f x + 1) - off2 (f x) := by omega
    simp only [csrPortGraph, φ, dite_eq_left (And.intro hp hadj), dite_eq_left (And.intro hp2 hlt2),
      Option.map_some, Option.some.injEq]
    exact Fin.ext hedge
  · have hp2 : ¬ p < off2 (f x + 1) - off2 (f x) := by omega
    simp only [csrPortGraph, φ]
    rw [dite_eq_right (fun hh => hp2 hh.1), dite_eq_right (fun hh => hp hh.1)]
    rfl

end MetaGraph
