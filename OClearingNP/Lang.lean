import NPComplete

/-!
# A small language of bounded computations

`Tm` is a first-order language of natural-number terms over an input bit string `P`: variables,
constants, arithmetic, comparison, reading one input bit, and one iteration construct `loop`,
whose accumulator is capped by a value computed beforehand. Bounded quantifiers, bounded sums and
bounded scans are all instances of `loop`.

This file compiles every term to a program of the `BoundedWhile` language of the `np-complete`
library and proves, once and for all,

* `compile_correct`: the compiled program leaves the value of the term in its result register and
  changes only its own scratch registers;
* `compile_bounded`: every address and every intermediate value of the run is bounded by `bd t X`,
  where `X` bounds the environment, and `bd t` is a fixed polynomial (`bd_poly`).

The library turns such programs into polynomial-time Turing machines, so later files only define
functions by terms; they never reason about machines.
-/

namespace OClearing.Lang

open NPComplete.BoundedWhile NPComplete.RAMToTM

/-- Extend an environment (or a register assignment) by a new variable `0`. -/
def push (v : ℕ) (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => v
  | k + 1 => e k

@[simp] theorem push_zero (v : ℕ) (e : ℕ → ℕ) : push v e 0 = v := rfl
@[simp] theorem push_succ (v : ℕ) (e : ℕ → ℕ) (k : ℕ) : push v e (k + 1) = e k := rfl

/-- Terms. In `loop n cap init step`, the term `step` has two more variables than the others:
variable `0` is the accumulator and variable `1` the index of the round. -/
inductive Tm : Type
  | var : ℕ → Tm
  | const : ℕ → Tm
  | len : Tm
  | bit : Tm → Tm
  | add : Tm → Tm → Tm
  | sub : Tm → Tm → Tm
  | mul : Tm → Tm → Tm
  | lt : Tm → Tm → Tm
  | eq : Tm → Tm → Tm
  | ite : Tm → Tm → Tm → Tm
  | loop : Tm → Tm → Tm → Tm → Tm

/-- `n` rounds of `f index accumulator`, every value capped at `cap`. -/
def iterCap (cap init : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => min init cap
  | n + 1 => min (f n (iterCap cap init f n)) cap

theorem iterCap_le (cap init : ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ) : iterCap cap init f n ≤ cap := by
  cases n <;> exact Nat.min_le_right _ _

/-- The value of a term on the input `P` in the environment `e`. -/
def Tm.eval (P : List Bool) : Tm → (ℕ → ℕ) → ℕ
  | .var k, e => e k
  | .const c, _ => c
  | .len, _ => P.length
  | .bit t, e => if P.getD (t.eval P e) false then 1 else 0
  | .add a b, e => a.eval P e + b.eval P e
  | .sub a b, e => a.eval P e - b.eval P e
  | .mul a b, e => a.eval P e * b.eval P e
  | .lt a b, e => if a.eval P e < b.eval P e then 1 else 0
  | .eq a b, e => if a.eval P e = b.eval P e then 1 else 0
  | .ite c a b, e => if c.eval P e ≠ 0 then a.eval P e else b.eval P e
  | .loop n cap init step, e =>
      iterCap (cap.eval P e) (init.eval P e) (fun i acc => step.eval P (push acc (push i e)))
        (n.eval P e)

/-- `min a b` as an expression. -/
def minE (a b : Expr) : Expr := .sub a (.sub a b)

/-- One round of a compiled loop. -/
def roundP (r : ℕ) (body : Program) : Program :=
  body.seq ((Program.assign r (minE (.reg (r + 3)) (.reg (r + 1)))).seq
    (.assign (r + 2) (.add (.reg (r + 2)) (.const 1))))

/-- Compile a term. Variable `k` lives in register `ρ k`; the result goes to register `r`; only
registers from `r` on are written. Register `0` holds the input length and register `1` the
address of the first input bit. -/
def compile : (ℕ → ℕ) → ℕ → Tm → Program
  | ρ, r, .var k => .assign r (.reg (ρ k))
  | _, r, .const c => .assign r (.const c)
  | _, r, .len => .assign r (.reg 0)
  | ρ, r, .bit t => (compile ρ r t).seq
      (.assign r (.mul (.lt (.reg r) (.reg 0)) (.regInd (.add (.reg 1) (.reg r)))))
  | ρ, r, .add a b => (compile ρ r a).seq ((compile ρ (r + 1) b).seq
      (.assign r (.add (.reg r) (.reg (r + 1)))))
  | ρ, r, .sub a b => (compile ρ r a).seq ((compile ρ (r + 1) b).seq
      (.assign r (.sub (.reg r) (.reg (r + 1)))))
  | ρ, r, .mul a b => (compile ρ r a).seq ((compile ρ (r + 1) b).seq
      (.assign r (.mul (.reg r) (.reg (r + 1)))))
  | ρ, r, .lt a b => (compile ρ r a).seq ((compile ρ (r + 1) b).seq
      (.assign r (.lt (.reg r) (.reg (r + 1)))))
  | ρ, r, .eq a b => (compile ρ r a).seq ((compile ρ (r + 1) b).seq
      (.assign r (.eq (.reg r) (.reg (r + 1)))))
  | ρ, r, .ite c a b => (compile ρ r c).seq (.ifNZ (.reg r) (compile ρ r a) (compile ρ r b))
  | ρ, r, .loop n cap init step =>
      (compile ρ r init).seq ((compile ρ (r + 1) cap).seq ((compile ρ (r + 3) n).seq
        ((Program.assign r (minE (.reg r) (.reg (r + 1)))).seq
          ((Program.assign (r + 2) (.const 0)).seq
            (.forN (.reg (r + 3))
              (roundP r (compile (push r (push (r + 2) ρ)) (r + 3) step)))))))

/-- The number of registers a compiled term uses. -/
def Tm.width : Tm → ℕ
  | .var _ => 1
  | .const _ => 1
  | .len => 1
  | .bit t => t.width
  | .add a b => max a.width (b.width + 1)
  | .sub a b => max a.width (b.width + 1)
  | .mul a b => max a.width (b.width + 1)
  | .lt a b => max a.width (b.width + 1)
  | .eq a b => max a.width (b.width + 1)
  | .ite c a b => max c.width (max a.width b.width)
  | .loop n cap init step =>
      max init.width (max (cap.width + 1) (max (n.width + 3) (step.width + 3)))

theorem Tm.one_le_width (t : Tm) : 1 ≤ t.width := by
  induction t <;> simp only [Tm.width] <;> omega

/-- The store `σ` represents the input `P` and the environment `e`: registers below `r` are
reserved, and the input bits lie at or above `K`. -/
structure Rel (P : List Bool) (K r : ℕ) (ρ e : ℕ → ℕ) (σ : Store) : Prop where
  two_le : 2 ≤ r
  len : σ 0 = P.length
  base : K ≤ σ 1
  bits : ∀ i < P.length, σ (σ 1 + i) = if P.getD i false then 1 else 0
  reg_lt : ∀ k, ρ k < r
  env : ∀ k, σ (ρ k) = e k

/-- Writing registers in `[r, K)` keeps the representation. -/
theorem Rel.mono {P : List Bool} {K r r' : ℕ} {ρ e : ℕ → ℕ} {σ τ : Store}
    (h : Rel P K r ρ e σ) (hr : r ≤ r') (hτ : ∀ q, q < r ∨ K ≤ q → τ q = σ q) :
    Rel P K r' ρ e τ := by
  have h2 := h.two_le
  have hb : τ 1 = σ 1 := hτ 1 (Or.inl (by omega))
  refine ⟨by omega, (hτ 0 (Or.inl (by omega))).trans h.len, by rw [hb]; exact h.base, ?_,
    fun k => (h.reg_lt k).trans_le hr, fun k => (hτ _ (Or.inl (h.reg_lt k))).trans (h.env k)⟩
  intro i hi
  rw [hb, hτ _ (Or.inr (by have := h.base; omega))]
  exact h.bits i hi

theorem Rel.push {P : List Bool} {K r : ℕ} {ρ e : ℕ → ℕ} {σ : Store}
    (h : Rel P K r ρ e σ) {q v : ℕ} (hq : q < r) (hv : σ q = v) :
    Rel P K r (push q ρ) (push v e) σ :=
  ⟨h.two_le, h.len, h.base, h.bits, fun k => by cases k <;> simp [hq, h.reg_lt],
    fun k => by cases k <;> simp [hv, h.env]⟩

theorem eval_minE (a b : Expr) (σ : Store) :
    (minE a b).eval σ = min (a.eval σ) (b.eval σ) := by
  simp only [minE, Expr.eval]; omega

/-- What a compiled term must achieve. -/
def Good (P : List Bool) (K : ℕ) (t : Tm) : Prop :=
  ∀ (ρ e : ℕ → ℕ) (r : ℕ) (σ : Store), Rel P K r ρ e σ → r + t.width ≤ K →
    ((compile ρ r t).eval σ) r = t.eval P e ∧
      ∀ q, q < r ∨ r + t.width ≤ q → ((compile ρ r t).eval σ) q = σ q

theorem read_bit {P : List Bool} {K r : ℕ} {ρ e : ℕ → ℕ} {σ : Store}
    (h : Rel P K r ρ e σ) (v : ℕ) :
    (if v < P.length then 1 else 0) * σ (σ 1 + v) = if P.getD v false then 1 else 0 := by
  by_cases hv : v < P.length
  · rw [h.bits v hv]; simp [hv]
  · simp [hv]

/-- Two operands in consecutive registers. -/
theorem good_pair {P : List Bool} {K : ℕ} {a b : Tm} (ha : Good P K a) (hb : Good P K b)
    {ρ e : ℕ → ℕ} {r : ℕ} {σ : Store} (h : Rel P K r ρ e σ)
    (hw : r + max a.width (b.width + 1) ≤ K) :
    let τ := (compile ρ (r + 1) b).eval ((compile ρ r a).eval σ)
    τ r = a.eval P e ∧ τ (r + 1) = b.eval P e ∧
      ∀ q, q < r ∨ r + max a.width (b.width + 1) ≤ q → τ q = σ q := by
  obtain ⟨ha1, ha2⟩ := ha ρ e r σ h (by omega)
  have h' : Rel P K (r + 1) ρ e ((compile ρ r a).eval σ) :=
    h.mono (by omega) fun q hq => ha2 q (by omega)
  obtain ⟨hb1, hb2⟩ := hb ρ e (r + 1) _ h' (by omega)
  exact ⟨(hb2 r (by omega)).trans ha1, hb1,
    fun q hq => (hb2 q (by omega)).trans (ha2 q (by omega))⟩

/-- The loop invariant after `i` rounds. -/
def LoopInv (r W cap init : ℕ) (f : ℕ → ℕ → ℕ) (σ : Store) (i : ℕ) (τ : Store) : Prop :=
  τ r = iterCap cap init f i ∧ τ (r + 1) = cap ∧ τ (r + 2) = i ∧
    ∀ q, q < r ∨ r + W ≤ q → τ q = σ q

theorem LoopInv.rel {P : List Bool} {K r W cap init i : ℕ} {f : ℕ → ℕ → ℕ} {ρ e : ℕ → ℕ}
    {σ τ : Store} (h : Rel P K r ρ e σ) (hW : r + W ≤ K) (hi : LoopInv r W cap init f σ i τ) :
    Rel P K (r + 3) (Lang.push r (Lang.push (r + 2) ρ))
      (Lang.push (iterCap cap init f i) (Lang.push i e)) τ :=
  ((h.mono (by omega) fun q hq => hi.2.2.2 q (by omega)).push (by omega) hi.2.2.1).push
    (by omega) hi.1

theorem loopInv_step {P : List Bool} {K r W cap init i : ℕ} {step : Tm} {ρ e : ℕ → ℕ}
    {σ τ : Store} (hs : Good P K step) (h : Rel P K r ρ e σ) (hW : r + W ≤ K)
    (hsW : step.width + 3 ≤ W)
    (hi : LoopInv r W cap init (fun i acc => step.eval P (push acc (push i e))) σ i τ) :
    LoopInv r W cap init (fun i acc => step.eval P (push acc (push i e))) σ (i + 1)
      ((roundP r (compile (push r (push (r + 2) ρ)) (r + 3) step)).eval τ) := by
  obtain ⟨h1, h2⟩ := hs _ _ _ _ (hi.rel h hW) (by omega)
  have hw := step.one_le_width
  obtain ⟨i1, i2, i3, i4⟩ := hi
  simp only [roundP, eval_seq, eval_assign, eval_minE, Expr.eval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_same, h1, h2 (r + 1) (by omega), i2]
    rfl
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega),
      h2 (r + 1) (by omega), i2]
  · rw [writeReg_same, writeReg_diff _ _ _ _ (by omega), h2 (r + 2) (by omega), i3]
  · intro q hq
    rw [writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega),
      h2 q (by omega), i4 q hq]

/-- The store at the entry of the loop. -/
def loopEntry (ρ : ℕ → ℕ) (r : ℕ) (n cap init : Tm) (σ : Store) : Store :=
  let τ := (compile ρ (r + 3) n).eval ((compile ρ (r + 1) cap).eval ((compile ρ r init).eval σ))
  writeReg (writeReg τ r (min (τ r) (τ (r + 1)))) (r + 2) 0

theorem loop_head {P : List Bool} {K : ℕ} {n cap init : Tm} (hn : Good P K n)
    (hc : Good P K cap) (hi : Good P K init) {W : ℕ} {ρ e : ℕ → ℕ} {r : ℕ} {σ : Store}
    (h : Rel P K r ρ e σ) (hW : r + W ≤ K)
    (hiW : init.width ≤ W) (hcW : cap.width + 1 ≤ W) (hnW : n.width + 3 ≤ W) :
    let τ := (compile ρ (r + 3) n).eval ((compile ρ (r + 1) cap).eval ((compile ρ r init).eval σ))
    τ r = init.eval P e ∧ τ (r + 1) = cap.eval P e ∧ τ (r + 3) = n.eval P e ∧
      ∀ q, q < r ∨ r + W ≤ q → τ q = σ q := by
  obtain ⟨i1, i2⟩ := hi ρ e r σ h (by omega)
  have h1 : Rel P K (r + 1) ρ e ((compile ρ r init).eval σ) :=
    h.mono (by omega) fun q hq => i2 q (by omega)
  obtain ⟨c1, c2⟩ := hc ρ e (r + 1) _ h1 (by omega)
  have h2 : Rel P K (r + 3) ρ e ((compile ρ (r + 1) cap).eval ((compile ρ r init).eval σ)) :=
    h1.mono (by omega) fun q hq => c2 q (by omega)
  obtain ⟨n1, n2⟩ := hn ρ e (r + 3) _ h2 (by omega)
  exact ⟨(n2 r (by omega)).trans ((c2 r (by omega)).trans i1), (n2 (r + 1) (by omega)).trans c1,
    n1, fun q hq => (n2 q (by omega)).trans ((c2 q (by omega)).trans (i2 q (by omega)))⟩

theorem loopEntry_inv {P : List Bool} {K : ℕ} {n cap init : Tm} (hn : Good P K n)
    (hc : Good P K cap) (hi : Good P K init) {W : ℕ} {ρ e : ℕ → ℕ} {r : ℕ} {σ : Store}
    (h : Rel P K r ρ e σ) (hW : r + W ≤ K)
    (hiW : init.width ≤ W) (hcW : cap.width + 1 ≤ W) (hnW : n.width + 3 ≤ W) (f : ℕ → ℕ → ℕ) :
    LoopInv r W (cap.eval P e) (init.eval P e) f σ 0 (loopEntry ρ r n cap init σ) ∧
      loopEntry ρ r n cap init σ (r + 3) = n.eval P e := by
  obtain ⟨h1, h2, h3, h4⟩ := loop_head hn hc hi h hW hiW hcW hnW
  simp only [loopEntry]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_same, h1, h2]; rfl
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega), h2]
  · rw [writeReg_same]
  · intro q hq
    rw [writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega), h4 q hq]
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega), h3]

theorem compile_loop_eval (ρ : ℕ → ℕ) (r : ℕ) (n cap init step : Tm) (σ : Store) :
    (compile ρ r (.loop n cap init step)).eval σ =
      loopEval (roundP r (compile (push r (push (r + 2) ρ)) (r + 3) step))
        (loopEntry ρ r n cap init σ (r + 3)) (loopEntry ρ r n cap init σ) := by
  simp only [compile, eval_seq, eval_assign, eval_forN, Expr.eval, eval_minE, loopEntry]

/-- The invariant holds in every round. -/
theorem loop_rounds {P : List Bool} {K : ℕ} {n cap init step : Tm} (hn : Good P K n)
    (hc : Good P K cap) (hi : Good P K init) (hs : Good P K step) {ρ e : ℕ → ℕ} {r : ℕ}
    {σ : Store} (h : Rel P K r ρ e σ) (hW : r + (Tm.loop n cap init step).width ≤ K) (k : ℕ) :
    LoopInv r (Tm.loop n cap init step).width (cap.eval P e) (init.eval P e)
      (fun i acc => step.eval P (push acc (push i e))) σ k
      (loopEval (roundP r (compile (push r (push (r + 2) ρ)) (r + 3) step)) k
        (loopEntry ρ r n cap init σ)) := by
  have hdef : (Tm.loop n cap init step).width =
    max init.width (max (cap.width + 1) (max (n.width + 3) (step.width + 3))) := rfl
  induction k with
  | zero =>
    rw [loopEval_zero]
    exact (loopEntry_inv hn hc hi h hW (by omega) (by omega) (by omega) _).1
  | succ k ih =>
    rw [loopEval_succ_snoc]
    exact loopInv_step hs h hW (by omega) ih

/-- **Correctness of compilation.** -/
theorem compile_correct (P : List Bool) (K : ℕ) (t : Tm) : Good P K t := by
  induction t with
  | var k =>
    intro ρ e r σ h _
    refine ⟨by simp [compile, Expr.eval, Tm.eval, h.env], fun q hq => ?_⟩
    simp only [Tm.width] at hq
    simp only [compile, eval_assign]
    exact writeReg_diff _ _ _ _ (by omega)
  | const c =>
    intro ρ e r σ h _
    refine ⟨by simp [compile, Expr.eval, Tm.eval], fun q hq => ?_⟩
    simp only [Tm.width] at hq
    simp only [compile, eval_assign]
    exact writeReg_diff _ _ _ _ (by omega)
  | len =>
    intro ρ e r σ h _
    refine ⟨by simp [compile, Expr.eval, Tm.eval, h.len], fun q hq => ?_⟩
    simp only [Tm.width] at hq
    simp only [compile, eval_assign]
    exact writeReg_diff _ _ _ _ (by omega)
  | bit t ih =>
    intro ρ e r σ h hw
    have hw1 := t.one_le_width
    simp only [Tm.width] at hw ⊢
    obtain ⟨h1, h2⟩ := ih ρ e r σ h hw
    have h' : Rel P K (r + 1) ρ e ((compile ρ r t).eval σ) :=
      h.mono (by omega) fun q hq => h2 q (by omega)
    simp only [compile, eval_seq, eval_assign, Expr.eval, Tm.eval]
    refine ⟨?_, fun q hq => ?_⟩
    · simp only [writeReg_same, h1, h'.len]
      exact read_bit h' _
    · rw [writeReg_diff _ _ _ _ (by omega), h2 q hq]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | lt a b iha ihb | eq a b iha ihb =>
    intro ρ e r σ h hw
    have hw1 := a.one_le_width
    simp only [Tm.width] at hw ⊢
    obtain ⟨h1, h2, h3⟩ := good_pair iha ihb h hw
    simp only [compile, eval_seq, eval_assign, Expr.eval, Tm.eval]
    refine ⟨by simp only [writeReg_same, h1, h2], fun q hq => ?_⟩
    rw [writeReg_diff _ _ _ _ (by omega), h3 q hq]
  | ite c a b ihc iha ihb =>
    intro ρ e r σ h hw
    simp only [Tm.width] at hw ⊢
    have hwc := c.one_le_width
    obtain ⟨h1, h2⟩ := ihc ρ e r σ h (by omega)
    have h' : Rel P K r ρ e ((compile ρ r c).eval σ) :=
      h.mono le_rfl fun q hq => h2 q (by omega)
    simp only [compile, eval_seq, eval_ifNZ, Expr.eval, Tm.eval, h1]
    split
    · obtain ⟨a1, a2⟩ := iha ρ e r _ h' (by omega)
      exact ⟨a1, fun q hq => (a2 q (by omega)).trans (h2 q (by omega))⟩
    · obtain ⟨b1, b2⟩ := ihb ρ e r _ h' (by omega)
      exact ⟨b1, fun q hq => (b2 q (by omega)).trans (h2 q (by omega))⟩
  | loop n cap init step hn hc hi hs =>
    intro ρ e r σ h hw
    have hdef : (Tm.loop n cap init step).width =
      max init.width (max (cap.width + 1) (max (n.width + 3) (step.width + 3))) := rfl
    have hentry := (loopEntry_inv hn hc hi h hw (by omega) (by omega) (by omega)
      (fun _ _ => 0)).2
    rw [compile_loop_eval, hentry]
    have hinv := loop_rounds hn hc hi hs h hw (n.eval P e)
    exact ⟨hinv.1, hinv.2.2.2⟩

/-! ## Bounds -/

/-- A bound on every address and value occurring in the run of the compiled term, given a bound
`X` on the environment, the registers and the input region. -/
def Tm.bd : Tm → ℕ → ℕ
  | .var _, X => X
  | .const c, X => X + c
  | .len, X => X
  | .bit t, X => t.bd X + X
  | .add a b, X => a.bd X + b.bd X
  | .sub a b, X => a.bd X + b.bd X
  | .mul a b, X => a.bd X + b.bd X + a.bd X * b.bd X
  | .lt a b, X => a.bd X + b.bd X
  | .eq a b, X => a.bd X + b.bd X
  | .ite c a b, X => c.bd X + a.bd X + b.bd X
  | .loop n cap init step, X =>
      init.bd X + (X + n.bd X + cap.bd X) + step.bd (X + n.bd X + cap.bd X)

theorem Tm.le_bd (t : Tm) : ∀ X, X ≤ t.bd X := by
  induction t with
  | loop n cap init step hn hc hi hs =>
    intro X; have := hi X; simp only [Tm.bd]; omega
  | mul a b iha ihb => intro X; have := iha X; simp only [Tm.bd]; omega
  | ite c a b ihc iha ihb => intro X; have := iha X; simp only [Tm.bd]; omega
  | _ => intro X; simp only [Tm.bd]; first | omega | (rename_i ih _; have := ih X; omega)

theorem Tm.eval_le_bd (P : List Bool) (t : Tm) : ∀ (e : ℕ → ℕ) (X : ℕ), 1 ≤ X → P.length ≤ X →
    (∀ k, e k ≤ X) → t.eval P e ≤ t.bd X := by
  induction t with
  | var k => intro e X _ _ he; exact he k
  | const c => intro e X _ _ _; simp only [Tm.eval, Tm.bd]; omega
  | len => intro e X _ hP _; exact hP
  | bit t ih => intro e X hX _ _; simp only [Tm.eval, Tm.bd]; split <;> omega
  | add a b iha ihb =>
    intro e X hX hP he
    have := iha e X hX hP he; have := ihb e X hX hP he; simp only [Tm.eval, Tm.bd]; omega
  | sub a b iha ihb =>
    intro e X hX hP he
    have := iha e X hX hP he; simp only [Tm.eval, Tm.bd]; omega
  | mul a b iha ihb =>
    intro e X hX hP he
    have := Nat.mul_le_mul (iha e X hX hP he) (ihb e X hX hP he)
    simp only [Tm.eval, Tm.bd]; omega
  | lt a b iha ihb =>
    intro e X hX _ _
    have := a.le_bd X; simp only [Tm.eval, Tm.bd]; split <;> omega
  | eq a b iha ihb =>
    intro e X hX _ _
    have := a.le_bd X; simp only [Tm.eval, Tm.bd]; split <;> omega
  | ite c a b ihc iha ihb =>
    intro e X hX hP he
    have := iha e X hX hP he; have := ihb e X hX hP he
    simp only [Tm.eval, Tm.bd]; split <;> omega
  | loop n cap init step hn hc hi hs =>
    intro e X hX hP he
    have := hc e X hX hP he
    have := iterCap_le (cap.eval P e) (init.eval P e)
      (fun i acc => step.eval P (push acc (push i e))) (n.eval P e)
    simp only [Tm.eval, Tm.bd]; omega

open Polynomial in
/-- The bound is a polynomial. -/
theorem Tm.bd_poly (t : Tm) : ∃ q : Polynomial ℕ, ∀ X, t.bd X = q.eval X := by
  induction t with
  | var | len => exact ⟨X, fun x => by simp [Tm.bd]⟩
  | const c => exact ⟨X + C c, fun x => by simp [Tm.bd]⟩
  | bit t ih => obtain ⟨q, hq⟩ := ih; exact ⟨q + X, fun x => by simp [Tm.bd, hq]⟩
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eq a b iha ihb =>
    obtain ⟨p, hp⟩ := iha; obtain ⟨q, hq⟩ := ihb
    exact ⟨p + q, fun x => by simp [Tm.bd, hp, hq]⟩
  | mul a b iha ihb =>
    obtain ⟨p, hp⟩ := iha; obtain ⟨q, hq⟩ := ihb
    exact ⟨p + q + p * q, fun x => by simp [Tm.bd, hp, hq]⟩
  | ite c a b ihc iha ihb =>
    obtain ⟨s, hs⟩ := ihc; obtain ⟨p, hp⟩ := iha; obtain ⟨q, hq⟩ := ihb
    exact ⟨s + p + q, fun x => by simp [Tm.bd, hs, hp, hq]⟩
  | loop n cap init step hn hc hi hs =>
    obtain ⟨n', hn⟩ := hn; obtain ⟨c', hc⟩ := hc
    obtain ⟨i', hi⟩ := hi; obtain ⟨s', hs⟩ := hs
    exact ⟨i' + (X + n' + c') + s'.comp (X + n' + c'),
      fun x => by simp [Tm.bd, hn, hc, hi, hs]⟩

/-- What the resource analysis of a compiled term must achieve. -/
def Safe (P : List Bool) (K : ℕ) (t : Tm) : Prop :=
  ∀ (ρ e : ℕ → ℕ) (r X : ℕ) (σ : Store), Rel P K r ρ e σ → r + t.width ≤ K → K ≤ X →
    σ 1 + P.length ≤ X → (∀ k, e k ≤ X) → ProgramBoundedIn (t.bd X) σ (compile ρ r t)

/-- Boundedness of two operands in consecutive registers. -/
theorem safe_pair {P : List Bool} {K : ℕ} {a b : Tm} (ha : Safe P K a) (hb : Safe P K b)
    {ρ e : ℕ → ℕ} {r X B : ℕ} {σ : Store} (h : Rel P K r ρ e σ)
    (hw : r + max a.width (b.width + 1) ≤ K) (hK : K ≤ X) (hP : σ 1 + P.length ≤ X)
    (he : ∀ k, e k ≤ X) (hB : a.bd X + b.bd X ≤ B) :
    ProgramBoundedIn B σ (compile ρ r a) ∧
      ProgramBoundedIn B ((compile ρ r a).eval σ) (compile ρ (r + 1) b) := by
  have h2 := h.two_le
  obtain ⟨-, ha2⟩ := compile_correct P K a ρ e r σ h (by omega)
  have h' : Rel P K (r + 1) ρ e ((compile ρ r a).eval σ) :=
    h.mono (by omega) fun q hq => ha2 q (by omega)
  refine ⟨programBoundedIn_mono _ (by omega) (ha ρ e r X σ h (by omega) hK hP he),
    programBoundedIn_mono _ (by omega) (hb ρ e (r + 1) X _ h' (by omega) hK ?_ he)⟩
  rw [ha2 1 (by omega)]; exact hP

theorem minE_bounded {B : ℕ} {σ : Store} {a b : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hv : σ a ≤ B) :
    ExprBoundedIn B σ (minE (.reg a) (.reg b)) :=
  ⟨ha, ⟨ha, hb, hv⟩, hv⟩

theorem loop_safe {P : List Bool} {K : ℕ} {n cap init step : Tm} (sn : Safe P K n)
    (sc : Safe P K cap) (si : Safe P K init) (ss : Safe P K step) :
    Safe P K (.loop n cap init step) := by
  intro ρ e r X σ h hw hK hP he
  have hdef : (Tm.loop n cap init step).width =
    max init.width (max (cap.width + 1) (max (n.width + 3) (step.width + 3))) := rfl
  have gn := compile_correct P K n
  have gc := compile_correct P K cap
  have gi := compile_correct P K init
  have gs := compile_correct P K step
  have h2 := h.two_le
  have hX1 : 1 ≤ X := by omega
  have hPX : P.length ≤ X := by omega
  set Y := X + n.bd X + cap.bd X with hY
  have hB : (Tm.loop n cap init step).bd X = init.bd X + Y + step.bd Y := rfl
  have hnX := n.eval_le_bd P e X hX1 hPX he
  have hcX := cap.eval_le_bd P e X hX1 hPX he
  have hiX := init.eval_le_bd P e X hX1 hPX he
  have hYs := step.le_bd Y
  -- the three operands
  obtain ⟨i1, i2⟩ := gi ρ e r σ h (by omega)
  have h1 : Rel P K (r + 1) ρ e ((compile ρ r init).eval σ) :=
    h.mono (by omega) fun q hq => i2 q (by omega)
  obtain ⟨c1, c2⟩ := gc ρ e (r + 1) _ h1 (by omega)
  have h3 : Rel P K (r + 3) ρ e ((compile ρ (r + 1) cap).eval ((compile ρ r init).eval σ)) :=
    h1.mono (by omega) fun q hq => c2 q (by omega)
  obtain ⟨t1, t2, t3, -⟩ := loop_head gn gc gi h hw (by omega) (by omega) (by omega)
  rw [hB]
  simp only [compile]
  refine ⟨programBoundedIn_mono _ (by omega) (si ρ e r X σ h (by omega) hK hP he),
    programBoundedIn_mono _ (by omega) (sc ρ e (r + 1) X _ h1 (by omega) hK
      (by rw [i2 1 (by omega)]; exact hP) he),
    programBoundedIn_mono _ (by omega) (sn ρ e (r + 3) X _ h3 (by omega) hK
      (by rw [c2 1 (by omega), i2 1 (by omega)]; exact hP) he),
    ⟨by omega, minE_bounded (by omega) (by omega) (by rw [t1]; omega)⟩,
    ⟨by omega, by simp [ExprBoundedIn]⟩, by simp only [ExprBoundedIn]; omega, ?_⟩
  intro k hk
  have hentry := (loopEntry_inv gn gc gi h hw (by omega) (by omega) (by omega)
      (fun _ _ => 0)).2
  have hst : (Program.assign (r + 2) (.const 0)).eval
      ((Program.assign r (minE (.reg r) (.reg (r + 1)))).eval
        ((compile ρ (r + 3) n).eval
          ((compile ρ (r + 1) cap).eval ((compile ρ r init).eval σ)))) =
      loopEntry ρ r n cap init σ := by
    simp only [eval_assign, Expr.eval, eval_minE, loopEntry]
  rw [hst] at hk ⊢
  simp only [Expr.eval, hentry] at hk
  have hinv := loop_rounds gn gc gi gs h hw k
  set τ := loopEval (roundP r (compile (push r (push (r + 2) ρ)) (r + 3) step)) k
    (loopEntry ρ r n cap init σ) with hτ
  have hrel := hinv.rel h hw
  obtain ⟨s1, s2⟩ := gs _ _ _ _ hrel (by omega)
  have hcap := iterCap_le (cap.eval P e) (init.eval P e)
    (fun i acc => step.eval P (push acc (push i e))) k
  have henv : ∀ j, push (iterCap (cap.eval P e) (init.eval P e)
      (fun i acc => step.eval P (push acc (push i e))) k) (push k e) j ≤ Y := by
    intro j
    match j with
    | 0 => simp only [push_zero]; omega
    | 1 => simp only [push_succ, push_zero]; omega
    | j + 2 => simp only [push_succ]; have := he j; omega
  have hval := step.eval_le_bd P _ Y (by omega) (by omega) henv
  have hw1 := step.one_le_width
  refine ⟨programBoundedIn_mono _ (by omega) (ss _ _ (r + 3) Y τ hrel (by omega) (by omega)
      (by rw [hinv.2.2.2 1 (by omega)]; omega) henv),
    ⟨by omega, minE_bounded (by omega) (by omega) (by rw [s1]; omega)⟩, by omega, ?_⟩
  simp only [ExprBoundedIn, eval_assign, Expr.eval]
  rw [writeReg_diff _ _ _ _ (by omega), s2 (r + 2) (by omega), hinv.2.2.1]
  omega

/-- **Resource bound of compilation.** -/
theorem compile_bounded (P : List Bool) (K : ℕ) (t : Tm) : Safe P K t := by
  induction t with
  | var k =>
    intro ρ e r X σ h hw hK _ _
    have := h.reg_lt k
    simp only [Tm.width] at hw
    exact ⟨by simp only [Tm.bd]; omega, by simp only [ExprBoundedIn, Tm.bd]; omega⟩
  | const c =>
    intro ρ e r X σ h hw hK _ _
    simp only [Tm.width] at hw
    exact ⟨by simp only [Tm.bd]; omega, by simp only [ExprBoundedIn, Tm.bd]; omega⟩
  | len =>
    intro ρ e r X σ h hw hK _ _
    simp only [Tm.width] at hw
    exact ⟨by simp only [Tm.bd]; omega, by simp only [ExprBoundedIn, Tm.bd]; omega⟩
  | bit t ih =>
    intro ρ e r X σ h hw hK hP he
    simp only [Tm.width] at hw
    have h2 := h.two_le
    have hw1 := t.one_le_width
    obtain ⟨h1, h3⟩ := compile_correct P K t ρ e r σ h hw
    have h' : Rel P K (r + 1) ρ e ((compile ρ r t).eval σ) :=
      h.mono (by omega) fun q hq => h3 q (by omega)
    have hv := t.eval_le_bd P e X (by omega) (by omega) he
    have hrd := read_bit h' (t.eval P e)
    have hrd' : (if P.getD (t.eval P e) false then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
    simp only [Tm.bd, compile]
    refine ⟨programBoundedIn_mono _ (by omega) (ih ρ e r X σ h hw hK hP he), by omega, ?_⟩
    simp only [ExprBoundedIn, Expr.eval]
    simp only [h1, h'.len, hrd]
    rw [h3 1 (by omega)]
    refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩ <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eq a b iha ihb =>
    intro ρ e r X σ h hw hK hP he
    simp only [Tm.width] at hw
    have h2 := h.two_le
    have hw1 := a.one_le_width
    have hb1 := b.one_le_width
    obtain ⟨h1, h3, -⟩ := good_pair (compile_correct P K a) (compile_correct P K b) h hw
    have hva := a.eval_le_bd P e X (by omega) (by omega) he
    have hvb := b.eval_le_bd P e X (by omega) (by omega) he
    have hle := a.le_bd X
    obtain ⟨s1, s2⟩ := safe_pair iha ihb h hw hK hP he le_rfl
    simp only [Tm.bd, compile]
    refine ⟨s1, s2, by omega, ?_⟩
    simp only [ExprBoundedIn, Expr.eval, h1, h3]
    omega
  | mul a b iha ihb =>
    intro ρ e r X σ h hw hK hP he
    simp only [Tm.width] at hw
    have h2 := h.two_le
    have hw1 := a.one_le_width
    have hb1 := b.one_le_width
    obtain ⟨h1, h3, -⟩ := good_pair (compile_correct P K a) (compile_correct P K b) h hw
    have hva := a.eval_le_bd P e X (by omega) (by omega) he
    have hvb := b.eval_le_bd P e X (by omega) (by omega) he
    have hmul := Nat.mul_le_mul hva hvb
    have hle := a.le_bd X
    obtain ⟨s1, s2⟩ := safe_pair iha ihb h hw hK hP he (Nat.le_add_right _ (a.bd X * b.bd X))
    simp only [Tm.bd, compile]
    refine ⟨s1, s2, by omega, ?_⟩
    simp only [ExprBoundedIn, Expr.eval, h1, h3]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  | ite c a b ihc iha ihb =>
    intro ρ e r X σ h hw hK hP he
    simp only [Tm.width] at hw
    have h2 := h.two_le
    have hw1 := c.one_le_width
    obtain ⟨-, h3⟩ := compile_correct P K c ρ e r σ h (by omega)
    have h' : Rel P K r ρ e ((compile ρ r c).eval σ) :=
      h.mono le_rfl fun q hq => h3 q (by omega)
    have hP' : ((compile ρ r c).eval σ) 1 + P.length ≤ X := by rw [h3 1 (by omega)]; exact hP
    have hle := c.le_bd X
    simp only [Tm.bd, compile]
    refine ⟨programBoundedIn_mono _ (by omega) (ihc ρ e r X σ h (by omega) hK hP he),
      by simp only [ExprBoundedIn]; omega,
      programBoundedIn_mono _ (by omega) (iha ρ e r X _ h' (by omega) hK hP' he),
      programBoundedIn_mono _ (by omega) (ihb ρ e r X _ h' (by omega) hK hP' he)⟩
  | loop n cap init step hn hc hi hs => exact loop_safe hn hc hi hs

/-- Compiled programs use neither tables nor scans of compile-time lists. -/
theorem scanFree_compile (t : Tm) : ∀ (ρ : ℕ → ℕ) (r : ℕ), ScanFree (compile ρ r t) := by
  induction t with
  | loop n cap init step hn hc hi hs =>
    intro ρ r
    exact ⟨hi _ _, hc _ _, hn _ _, trivial, trivial, hs _ _, trivial, trivial⟩
  | ite c a b ihc iha ihb => intro ρ r; exact ⟨ihc _ _, iha _ _, ihb _ _⟩
  | bit t ih => intro ρ r; exact ⟨ih _ _, trivial⟩
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | lt a b iha ihb | eq a b iha ihb =>
    intro ρ r; exact ⟨iha _ _, ihb _ _, trivial⟩
  | _ => intro ρ r; trivial

end OClearing.Lang
