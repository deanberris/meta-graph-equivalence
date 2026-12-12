import MetaGraph.Alloc

/-!
# Register allocation with reuse, across loops (issue #59)

`MetaGraph/Alloc.lean` covers straight-line code. Here the program has
loops, encoded as in `bench/regions.py`:

* a program is a flat list of tokens: an instruction, a loop-begin marker
  carrying the loop's label (its count), or a loop-end marker;
* a loop is an entry node and an exit node; every instruction's operand 0
  is the entry of the region it is in;
* a location that the loop body writes, read in the body before the body
  has written it, is read through a `carry` node (entry, value before the
  loop), created at the first such read; at the end of the body each carry
  is closed by a `latch` node (carry, value at the end of the body);
* after the loop, a location the body touched has the body's last value.

`run` is that translation, with a stack of open regions. The operands of
an exit node (the region's sinks) are a function `Syn.sinks` of the nodes
emitted so far and the region's entry, which is all they depend on.

An allocation `a` from values to locations is `ValidL` when

1. every source read is the value its location holds at that point
   (as in `Alloc.Valid`);
2. when a loop body reads a value it has not written, and the body never
   writes that value, the body does not write the value's location either
   (a loop-invariant value's register is not reused inside the loop);
3. at the end of a loop body, every carried value is in its location
   (a loop-carried value is back in its register for the next iteration).

`run_alloc`: under a valid allocation the allocated program has the same
graph, node for node. `translateL_two_allocs`: two valid allocations give
equal graphs.

Not covered: groups; the iteration register; the converse.
-/

namespace MetaGraph

variable {L Val Loc Loc' : Type*}

/-- A token of a program with loops. -/
inductive Tok (L Loc : Type*) where
  | instr (i : Instr L Loc)
  | loopBegin (c : L)
  | loopEnd

/-- The same token over renamed locations. -/
def Tok.rename (a : Val → Loc) : Tok L Val → Tok L Loc
  | .instr i => .instr (i.rename a)
  | .loopBegin c => .loopBegin c
  | .loopEnd => .loopEnd

/-- Does the rest of the enclosing loop body (at nesting depth `d`) write `r`? -/
def writes [DecidableEq Loc] : List (Tok L Loc) → ℕ → Loc → Bool
  | [], _, _ => false
  | .instr i :: p, d, r => decide (i.dst = r) || writes p d r
  | .loopBegin _ :: p, d, r => writes p (d + 1) r
  | .loopEnd :: _, 0, _ => false
  | .loopEnd :: p, d + 1, r => writes p d r

theorem writes_rename [DecidableEq Val] [DecidableEq Loc] (a : Val → Loc) (v : Val) :
    ∀ (p : List (Tok L Val)) (d : ℕ), writes p d v = true →
      writes (p.map (Tok.rename a)) d (a v) = true := by
  intro p
  induction p with
  | nil => intro d h; simp [writes] at h
  | cons t p ih =>
    intro d h
    cases t with
    | instr i =>
      simp only [List.map_cons, Tok.rename, Instr.rename, writes, Bool.or_eq_true,
        decide_eq_true_eq] at h ⊢
      rcases h with h | h
      · exact Or.inl (congrArg a h)
      · exact Or.inr (ih d h)
    | loopBegin c => exact ih (d + 1) h
    | loopEnd =>
      cases d with
      | zero => simp [writes] at h
      | succ d => exact ih d h

/-- A graph node: label and operands. -/
abbrev LNode (L : Type*) := L × List (Option ℕ)

/-- An open region. `loc` gives the last writer of each location inside it. -/
structure Frame (Loc : Type*) where
  entry : ℕ
  loop : Bool
  W : Loc → Bool
  loc : Loc → Option ℕ
  carries : List (Loc × ℕ)

/-- The labels of the synthetic nodes, and the sinks of a region. -/
structure Syn (L : Type*) where
  carry : L
  latch : L
  exit : L
  start : L
  fin : L
  sinks : List (LNode L) → ℕ → List (Option ℕ)

variable (S : Syn L)

/-- The current definition of `r`, creating carry nodes on the way. -/
def lookup [DecidableEq Loc] (r : Loc) :
    List (Frame Loc) → List (LNode L) → Option ℕ × List (Frame Loc) × List (LNode L)
  | [], g => (none, [], g)
  | f :: fs, g =>
    match f.loc r with
    | some x => (some x, f :: fs, g)
    | none =>
      let res := lookup r fs g
      if f.loop && f.W r then
        (some res.2.2.length,
          { f with loc := Function.update f.loc r (some res.2.2.length),
                   carries := f.carries ++ [(r, res.2.2.length)] } :: res.2.1,
          res.2.2 ++ [(S.carry, [some f.entry, res.1])])
      else (res.1, f :: res.2.1, res.2.2)

/-- The operands for a list of sources. -/
def srcsFold [DecidableEq Loc] :
    List Loc → List (Frame Loc) → List (LNode L) →
      List (Option ℕ) × List (Frame Loc) × List (LNode L)
  | [], st, g => ([], st, g)
  | r :: rs, st, g =>
    let res := lookup S r st g
    let rest := srcsFold rs res.2.1 res.2.2
    (res.1 :: rest.1, rest.2.1, rest.2.2)

/-- Emit an instruction's node and record its write. -/
def writeStep [DecidableEq Loc] (lab : L) (dst : Loc) (ops : List (Option ℕ)) :
    List (Frame Loc) → List (LNode L) → List (Frame Loc) × List (LNode L)
  | [], g => ([], g)
  | f :: fs, g =>
    ({ f with loc := Function.update f.loc dst (some g.length) } :: fs,
      g ++ [(lab, some f.entry :: ops)])

/-- Open a loop whose body is the start of `rest`. -/
def beginStep [DecidableEq Loc] (c : L) (rest : List (Tok L Loc)) (st : List (Frame Loc))
    (g : List (LNode L)) : List (Frame Loc) × List (LNode L) :=
  ({ entry := g.length, loop := true, W := writes rest 0, loc := fun _ => none,
     carries := [] } :: st,
    g ++ [(c, [st.head?.map Frame.entry])])

/-- The nodes after the latches of the region `f`. -/
def withLatches (f : Frame Loc) (g : List (LNode L)) : List (LNode L) :=
  g ++ f.carries.map fun rc => (S.latch, [some rc.2, f.loc rc.1])

/-- Close the innermost loop. -/
def endStep : List (Frame Loc) → List (LNode L) → List (Frame Loc) × List (LNode L)
  | f :: f2 :: fs, g =>
    ({ f2 with loc := fun r => (f.loc r).orElse fun _ => f2.loc r } :: fs,
      withLatches S f g ++ [(S.exit, S.sinks (withLatches S f g) f.entry)])
  | st, g => (st, g)

/-- The translation of a token list from a given state. -/
def run [DecidableEq Loc] :
    List (Tok L Loc) → List (Frame Loc) → List (LNode L) → List (LNode L)
  | [], _, g => g
  | .instr i :: p, st, g =>
    let r := srcsFold S i.srcs st g
    let w := writeStep i.lab i.dst r.1 r.2.1 r.2.2
    run p w.1 w.2
  | .loopBegin c :: p, st, g =>
    let b := beginStep c p st g
    run p b.1 b.2
  | .loopEnd :: p, st, g =>
    let e := endStep S st g
    run p e.1 e.2

/-- The outermost region. -/
def frame0 (Loc : Type*) : Frame Loc :=
  { entry := 0, loop := false, W := fun _ => false, loc := fun _ => none, carries := [] }

/-- The graph of a whole program: start node, the program, end node. -/
def translateL [DecidableEq Loc] (p : List (Tok L Loc)) : List (LNode L) :=
  let g := run S p [frame0 Loc] [(S.start, [])]
  g ++ [(S.fin, S.sinks g 0)]

/-! ## Valid allocations -/

variable (a : Val → Loc)

/-- Condition 2 for one read of `v`: in every open loop that has not yet
written `v` and never writes it, the location of `v` is not written. `ws`
gives, for each open region, the locations the allocated body writes. -/
def Exposed (v : Val) : List (Frame Val) → List (Loc → Bool) → Prop
  | f :: fs, w :: ws =>
    f.loc v = none → (f.loop = true → w (a v) = true → f.W v = true) ∧ Exposed v fs ws
  | _, _ => True

/-- Conditions 1 and 2 for the sources of one instruction, in order. -/
def ValidSrcs [DecidableEq Val] (holder : Loc → Option Val) :
    List Val → List (Frame Val) → List (Loc → Bool) → List (LNode L) → Prop
  | [], _, _, _ => True
  | v :: vs, st, ws, g =>
    holder (a v) = some v ∧ Exposed a v st ws ∧
      ValidSrcs holder vs (lookup S v st g).2.1 ws (lookup S v st g).2.2

/-- The allocation `a` is valid for the rest of the program. -/
def ValidL [DecidableEq Val] [DecidableEq Loc] :
    List (Tok L Val) → (Loc → Option Val) → List (Frame Val) → List (Loc → Bool) →
      List (LNode L) → Prop
  | [], _, _, _, _ => True
  | .instr i :: p, holder, st, ws, g =>
    ValidSrcs S a holder i.srcs st ws g ∧
      ValidL p (Function.update holder (a i.dst) (some i.dst))
        (writeStep i.lab i.dst (srcsFold S i.srcs st g).1 (srcsFold S i.srcs st g).2.1
          (srcsFold S i.srcs st g).2.2).1 ws
        (writeStep i.lab i.dst (srcsFold S i.srcs st g).1 (srcsFold S i.srcs st g).2.1
          (srcsFold S i.srcs st g).2.2).2
  | .loopBegin c :: p, holder, st, ws, g =>
    ValidL p holder (beginStep c p st g).1 (writes (p.map (Tok.rename a)) 0 :: ws)
      (beginStep c p st g).2
  | .loopEnd :: p, holder, st, ws, g =>
    (∀ f f2 fs, st = f :: f2 :: fs → ∀ rc ∈ f.carries, holder (a rc.1) = some rc.1) ∧
      ValidL p holder (endStep S st g).1 (if 2 ≤ st.length then ws.tail else ws) (endStep S st g).2

/-! ## The invariant -/

/-- The two stacks have the same shape. -/
def FramesRel : List (Frame Val) → List (Frame Loc) → List (Loc → Bool) → Prop
  | [], [], [] => True
  | f :: fs, f' :: fs', w :: ws =>
    f'.entry = f.entry ∧ f'.loop = f.loop ∧ f'.W = w ∧ (∀ v, f.W v = true → w (a v) = true) ∧
      f'.carries = f.carries.map (Prod.map a id) ∧ FramesRel fs fs' ws
  | _, _, _ => False

/-- The two stacks agree on where the value `v` is defined. -/
def Agree (v : Val) : List (Frame Val) → List (Frame Loc) → Prop
  | f :: fs, f' :: fs' => f'.loc (a v) = f.loc v ∧ (f.loc v = none → Agree v fs fs')
  | _, _ => True

theorem lookup_rel [DecidableEq Val] [DecidableEq Loc] (v : Val) :
    ∀ (st : List (Frame Val)) (st' : List (Frame Loc)) (ws : List (Loc → Bool))
      (g : List (LNode L)),
      FramesRel a st st' ws → Agree a v st st' → Exposed a v st ws →
      (lookup S (a v) st' g).1 = (lookup S v st g).1 ∧
      (lookup S (a v) st' g).2.2 = (lookup S v st g).2.2 ∧
      FramesRel a (lookup S v st g).2.1 (lookup S (a v) st' g).2.1 ws ∧
      ∀ u, (u = v ∨ a u ≠ a v) → Agree a u st st' →
        Agree a u (lookup S v st g).2.1 (lookup S (a v) st' g).2.1 := by
  intro st
  induction st with
  | nil =>
    intro st' ws g hf _ _
    cases st' with
    | nil => cases ws <;> simp_all [lookup, FramesRel, Agree]
    | cons f' fs' => cases ws <;> simp [FramesRel] at hf
  | cons f fs ih =>
    intro st' ws g hf hag hex
    cases st' with
    | nil => cases ws <;> simp [FramesRel] at hf
    | cons f' fs' =>
      cases ws with
      | nil => simp [FramesRel] at hf
      | cons w ws =>
        obtain ⟨he, hl, hW, hWa, hc, hfs⟩ := hf
        obtain ⟨hloc, htail⟩ := hag
        cases hv : f.loc v with
        | some x =>
          have hv' : f'.loc (a v) = some x := hloc.trans hv
          simp only [lookup, hv, hv']
          exact ⟨trivial, trivial, ⟨he, hl, hW, hWa, hc, hfs⟩, fun u _ hu => hu⟩
        | none =>
          have hv' : f'.loc (a v) = none := hloc.trans hv
          obtain ⟨hexW, hexT⟩ := hex hv
          obtain ⟨h1, h2, h3, h4⟩ := ih fs' ws g hfs (htail hv) hexT
          have hcond : (f'.loop && f'.W (a v)) = (f.loop && f.W v) := by
            rw [hl, hW]
            cases hlp : f.loop with
            | false => rfl
            | true =>
              cases hw : f.W v with
              | true => simpa using hWa v hw
              | false =>
                cases hw' : w (a v) with
                | false => rfl
                | true => exact absurd (hexW hlp hw') (by simp [hw])
          simp only [lookup, hv, hv', hcond]
          cases hb : (f.loop && f.W v) with
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            refine ⟨h1, h2, ⟨he, hl, hW, hWa, hc, h3⟩, ?_⟩
            intro u hu hagu
            exact ⟨hagu.1, fun hn => h4 u hu (hagu.2 hn)⟩
          | true =>
            simp only [ite_true]
            refine ⟨by rw [h2], by rw [h2, h1, he], ⟨he, hl, hW, hWa, ?_, h3⟩, ?_⟩
            · simp [hc, h2]
            · intro u hu hagu
              rcases hu with rfl | hne
              · exact ⟨by simp [h2], fun hn => by simp at hn⟩
              · have huv : u ≠ v := fun e => hne (congrArg a e)
                refine ⟨?_, fun hn => ?_⟩
                · simp only [Function.update_of_ne hne, Function.update_of_ne huv]
                  exact hagu.1
                · simp only [Function.update_of_ne huv] at hn
                  exact h4 u (Or.inr hne) (hagu.2 hn)

theorem srcs_rel [DecidableEq Val] [DecidableEq Loc] (holder : Loc → Option Val) :
    ∀ (vs : List Val) (st : List (Frame Val)) (st' : List (Frame Loc)) (ws : List (Loc → Bool))
      (g : List (LNode L)),
      FramesRel a st st' ws → (∀ u, holder (a u) = some u → Agree a u st st') →
      ValidSrcs S a holder vs st ws g →
      (srcsFold S (vs.map a) st' g).1 = (srcsFold S vs st g).1 ∧
      (srcsFold S (vs.map a) st' g).2.2 = (srcsFold S vs st g).2.2 ∧
      FramesRel a (srcsFold S vs st g).2.1 (srcsFold S (vs.map a) st' g).2.1 ws ∧
      ∀ u, holder (a u) = some u →
        Agree a u (srcsFold S vs st g).2.1 (srcsFold S (vs.map a) st' g).2.1 := by
  intro vs
  induction vs with
  | nil => intro st st' ws g hf hag _; exact ⟨rfl, rfl, hf, hag⟩
  | cons v vs ih =>
    intro st st' ws g hf hag hval
    obtain ⟨hh, hex, hrest⟩ := hval
    obtain ⟨h1, h2, h3, h4⟩ := lookup_rel S a v st st' ws g hf (hag v hh) hex
    have hag' : ∀ u, holder (a u) = some u →
        Agree a u (lookup S v st g).2.1 (lookup S (a v) st' g).2.1 := by
      intro u hu
      refine h4 u ?_ (hag u hu)
      by_cases e : a u = a v
      · left
        rw [e, hh] at hu
        exact (Option.some.inj hu).symm
      · exact Or.inr e
    obtain ⟨k1, k2, k3, k4⟩ := ih _ _ ws _ h3 hag' hrest
    simp only [List.map_cons, srcsFold]
    rw [h2]
    exact ⟨by rw [h1, k1], k2, k3, k4⟩

/-- **A valid allocation does not change the graph, across loops.** -/
theorem run_alloc [DecidableEq Val] [DecidableEq Loc] :
    ∀ (p : List (Tok L Val)) (holder : Loc → Option Val) (st : List (Frame Val))
      (st' : List (Frame Loc)) (ws : List (Loc → Bool)) (g : List (LNode L)),
      ValidL S a p holder st ws g → FramesRel a st st' ws →
      (∀ u, holder (a u) = some u → Agree a u st st') →
      run S (p.map (Tok.rename a)) st' g = run S p st g := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons t p ih =>
    intro holder st st' ws g hval hf hag
    cases t with
    | instr i =>
      obtain ⟨hsrc, hrest⟩ := hval
      obtain ⟨k1, k2, k3, k4⟩ := srcs_rel S a holder i.srcs st st' ws g hf hag hsrc
      simp only [List.map_cons, Tok.rename, Instr.rename, run]
      rw [k1, k2]
      generalize (srcsFold S i.srcs st g).1 = ops at *
      generalize (srcsFold S i.srcs st g).2.2 = g1 at *
      generalize hs1 : (srcsFold S i.srcs st g).2.1 = st1 at *
      generalize hs1' : (srcsFold S (i.srcs.map a) st' g).2.1 = st1' at *
      cases st1 with
      | nil =>
        cases st1' with
        | nil => exact ih _ _ _ ws _ hrest k3 (fun u _ => trivial)
        | cons f' fs' => cases ws <;> simp [FramesRel] at k3
      | cons f fs =>
        cases st1' with
        | nil => cases ws <;> simp [FramesRel] at k3
        | cons f' fs' =>
          cases ws with
          | nil => simp [FramesRel] at k3
          | cons w ws =>
            obtain ⟨he, hl, hW, hWa, hc, hfs⟩ := k3
            simp only [writeStep] at hrest ⊢
            rw [he]
            refine ih _ _ _ (w :: ws) _ hrest ⟨rfl, hl, hW, hWa, hc, hfs⟩ ?_
            intro u hu
            by_cases e : a u = a i.dst
            · rw [e, Function.update_self] at hu
              have hud : u = i.dst := (Option.some.inj hu).symm
              subst hud
              exact ⟨by simp, fun hn => by simp at hn⟩
            · rw [Function.update_of_ne e] at hu
              have hne : u ≠ i.dst := fun e' => e (congrArg a e')
              obtain ⟨g1', g2'⟩ := k4 u hu
              refine ⟨?_, fun hn => ?_⟩
              · simp only [Function.update_of_ne e, Function.update_of_ne hne]
                exact g1'
              · simp only [Function.update_of_ne hne] at hn
                exact g2' hn
    | loopBegin c =>
      simp only [List.map_cons, Tok.rename, run, beginStep] at hval ⊢
      have hentry : (st'.head?.map Frame.entry) = (st.head?.map Frame.entry) := by
        cases st with
        | nil => cases st' with
          | nil => rfl
          | cons f' fs' => cases ws <;> simp [FramesRel] at hf
        | cons f fs => cases st' with
          | nil => cases ws <;> simp [FramesRel] at hf
          | cons f' fs' => cases ws with
            | nil => simp [FramesRel] at hf
            | cons w ws => simp [hf.1]
      rw [hentry]
      refine ih _ _ _ (writes (p.map (Tok.rename a)) 0 :: ws) _ hval ?_ ?_
      · exact ⟨rfl, rfl, rfl, fun v hv => writes_rename a v p 0 hv, rfl, hf⟩
      · intro u hu
        exact ⟨rfl, fun _ => hag u hu⟩
    | loopEnd =>
      obtain ⟨hcar, hrest⟩ := hval
      simp only [List.map_cons, Tok.rename, run]
      cases st with
      | nil =>
        cases st' with
        | nil => exact ih _ _ _ _ _ (by simpa [endStep] using hrest) hf hag
        | cons f' fs' => cases ws <;> simp [FramesRel] at hf
      | cons f fs =>
        cases st' with
        | nil => cases ws <;> simp [FramesRel] at hf
        | cons f' fs' =>
          cases ws with
          | nil => simp [FramesRel] at hf
          | cons w ws =>
            obtain ⟨he, hl, hW, hWa, hc, hfs⟩ := hf
            cases fs with
            | nil =>
              cases fs' with
              | nil =>
                exact ih _ _ _ (w :: ws) _ (by simpa [endStep] using hrest)
                  ⟨he, hl, hW, hWa, hc, hfs⟩ hag
              | cons f2' fs2' => cases ws <;> simp [FramesRel] at hfs
            | cons f2 fs2 =>
              cases fs' with
              | nil => cases ws <;> simp [FramesRel] at hfs
              | cons f2' fs2' =>
                cases ws with
                | nil => simp [FramesRel] at hfs
                | cons w2 ws2 =>
                  obtain ⟨he2, hl2, hW2, hWa2, hc2, hfs2⟩ := hfs
                  have hlat : withLatches S f' g = withLatches S f g := by
                    simp only [withLatches, hc, List.map_map]
                    congr 1
                    refine List.map_congr_left fun rc hrc => ?_
                    have hh := hcar f f2 fs2 rfl rc hrc
                    simp only [Function.comp, Prod.map, id]
                    rw [(hag rc.1 hh).1]
                  simp only [endStep] at hrest ⊢
                  rw [hlat, he]
                  refine ih _ _ _ (w2 :: ws2) _ (by simpa using hrest)
                    ⟨he2, hl2, hW2, hWa2, hc2, hfs2⟩ ?_
                  intro u hu
                  obtain ⟨g1', g2'⟩ := hag u hu
                  cases hfu : f.loc u with
                  | some x =>
                    refine ⟨by simp [g1', hfu], fun hn => by simp [hfu] at hn⟩
                  | none =>
                    obtain ⟨g3, g4⟩ := g2' hfu
                    refine ⟨by simp [g1', hfu, g3], fun hn => ?_⟩
                    simp only [hfu, Option.orElse_none] at hn
                    exact g4 hn

/-- A valid allocation for a whole program. -/
def ValidProg [DecidableEq Val] [DecidableEq Loc] (p : List (Tok L Val)) : Prop :=
  ValidL S a p (fun _ => none) [frame0 Val] [fun _ => false] [(S.start, [])]

/-- **Across loops, a valid allocation gives the same graph.** -/
theorem translateL_alloc [DecidableEq Val] [DecidableEq Loc] (p : List (Tok L Val))
    (hv : ValidProg S a p) : translateL S (p.map (Tok.rename a)) = translateL S p := by
  have h : run S (p.map (Tok.rename a)) [frame0 Loc] [(S.start, [])] =
      run S p [frame0 Val] [(S.start, [])] :=
    run_alloc S a p _ _ _ _ _ hv ⟨rfl, rfl, rfl, fun _ h => by simp [frame0] at h, rfl, trivial⟩
      (fun u hu => by simp at hu)
  simp only [translateL, h]

/-- **Two valid allocations of a program with loops give equal graphs.** -/
theorem translateL_two_allocs [DecidableEq Val] [DecidableEq Loc] [DecidableEq Loc']
    (b : Val → Loc') (p : List (Tok L Val)) (ha : ValidProg S a p) (hb : ValidProg S b p) :
    translateL S (p.map (Tok.rename a)) = translateL S (p.map (Tok.rename b)) :=
  (translateL_alloc S a p ha).trans (translateL_alloc S b p hb).symm

end MetaGraph
