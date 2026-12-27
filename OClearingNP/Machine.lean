import OClearingNP.Lang

/-!
# From terms to polynomial-time Turing machines

* `decider`: a term that takes the value `1` exactly on the encodings of the members of `L`
  gives a `BoundedWhileDecider`, hence (by the `np-complete` library) a polynomial-time Turing
  machine.
* `transducer`: a term for the length and a term for the `i`-th bit of the output give a
  polynomial-time Turing machine computing the encoded function.
-/

namespace OClearing.Lang

open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin
open NPComplete.BitEncoding (Bits)

/-- Copy the input to the address `dst`, publish that address in register `1` and clear
register `2`. -/
def setup (dst : Expr) : Program :=
  (forwardCopyProg 1 0 1 2 dst).seq ((Program.assign 1 dst).seq (.assign 2 (.const 0)))

theorem scanFree_setup (dst : Expr) : ScanFree (setup dst) :=
  ⟨scanFree_forwardCopyProg _ _ _ _ _, trivial, trivial⟩

/-- An address expression that depends on register `0` only. -/
def DstOK (dst : Expr) : Prop := ∀ σ τ : Store, σ 0 = τ 0 → dst.eval σ = dst.eval τ

theorem setup_spec (P : Bits) {dst : Expr} (hd : DstOK dst)
    (hgap : P.length + 2 < dst.eval (bitInputStore P)) :
    let D := dst.eval (bitInputStore P)
    let τ := (setup dst).eval (bitInputStore P)
    τ 0 = P.length ∧ τ 1 = D ∧ τ 2 = 0 ∧
      ∀ i < P.length, τ (D + i) = if P.getD i false then 1 else 0 := by
  obtain ⟨h1, h2⟩ := forwardCopyProg_correct_bitInputStore P dst hgap
  have h0 : ((forwardCopyProg 1 0 1 2 dst).eval (bitInputStore P)) 0 = (bitInputStore P) 0 :=
    h2 0 (Nat.zero_le _)
  have hD := hd _ _ h0
  simp only [setup, eval_seq, eval_assign, Expr.eval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega), h0]; rfl
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_same, hD]
  · rw [writeReg_same]
  · intro i hi
    rw [writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega), h1 i hi,
      List.getD_eq_getElem _ _ hi]

theorem setup_bounded (P : Bits) {dst : Expr} {B : ℕ}
    (hgap : P.length + 2 < dst.eval (bitInputStore P))
    (hdst : ∀ σ : Store, σ 0 = P.length → ExprBoundedIn B σ dst)
    (hB : dst.eval (bitInputStore P) + P.length ≤ B) :
    ProgramBoundedIn B (bitInputStore P) (setup dst) := by
  obtain ⟨-, h2⟩ := forwardCopyProg_correct_bitInputStore P dst hgap
  exact ⟨forwardCopyProg_programBoundedIn_bitInputStore P dst B hgap (hdst _ rfl) hB,
    ⟨by omega, hdst _ (h2 0 (Nat.zero_le _))⟩, by omega, by simp [ExprBoundedIn]⟩

/-! ## Deciders -/

/-- Registers reserved for a decision term. -/
def decK (t : Tm) : ℕ := t.width + 10

def decDst (t : Tm) : Expr := .add (.reg 0) (.const (decK t + 3))

/-- The decision program of a term. -/
def decProg (t : Tm) : Program := (setup (decDst t)).seq (compile (fun _ => 2) 3 t)

theorem decDst_ok (t : Tm) : DstOK (decDst t) := fun σ τ h => by simp [decDst, Expr.eval, h]

theorem decDst_eval (t : Tm) (P : Bits) :
    (decDst t).eval (bitInputStore P) = P.length + (decK t + 3) := rfl

theorem dec_rel (t : Tm) (P : Bits) :
    Rel P (decK t) 3 (fun _ => 2) (fun _ => 0) ((setup (decDst t)).eval (bitInputStore P)) := by
  obtain ⟨h0, h1, h2, h3⟩ := setup_spec P (decDst_ok t) (by rw [decDst_eval]; omega)
  refine ⟨by omega, h0, ?_, ?_, fun _ => by omega, fun _ => h2⟩
  · rw [h1, decDst_eval]; omega
  · intro i hi; rw [h1]; exact h3 i hi

theorem decProg_eval (t : Tm) (P : Bits) :
    ((decProg t).eval (bitInputStore P)) 3 = t.eval P (fun _ => 0) := by
  rw [decProg, eval_seq]
  exact (compile_correct P (decK t) t _ _ 3 _ (dec_rel t P) (by unfold decK; omega)).1

/-- The value bound of the decision program on inputs of length `L`. -/
def decB (t : Tm) (L : ℕ) : ℕ := t.bd (2 * L + (decK t + 3))

theorem decProg_bounded (t : Tm) (P : Bits) :
    ProgramBoundedIn (decB t P.length) (bitInputStore P) (decProg t) := by
  have hle : 2 * P.length + (decK t + 3) ≤ decB t P.length := t.le_bd _
  obtain ⟨-, h1, -, -⟩ := setup_spec P (decDst_ok t) (by rw [decDst_eval]; omega)
  refine ⟨setup_bounded P (by rw [decDst_eval]; omega) ?_
      (by rw [decDst_eval]; omega),
    compile_bounded P (decK t) t _ _ 3 (2 * P.length + (decK t + 3)) _ (dec_rel t P)
      (by unfold decK; omega) (by omega) ?_ (fun _ => Nat.zero_le _)⟩
  · intro σ hσ
    simp only [decDst, ExprBoundedIn, Expr.eval, hσ]; omega
  · rw [h1, decDst_eval]; omega

open Polynomial in
theorem decB_poly (t : Tm) : ∃ q : Polynomial ℕ, ∀ L, decB t L ≤ q.eval L := by
  obtain ⟨q, hq⟩ := t.bd_poly
  exact ⟨q.comp (C 2 * X + C (decK t + 3)), fun L => by simp [decB, hq]⟩

/-- **Deciders from terms.** -/
noncomputable def decider {α : Type} (enc : α → Bits) (L : α → Prop) (t : Tm)
    (h : ∀ x, t.eval (enc x) (fun _ => 0) = 1 ↔ L x) :
    BoundedWhileDecider enc (fun _ => True) L :=
  let d := BoundedWhileDecider.ofProgramBoundedIn enc (decProg t) 3 (decB t)
    (decB_poly t).choose (decB_poly t).choose_spec
    ⟨scanFree_setup _, scanFree_compile _ _ _⟩ (fun x => decProg_bounded t (enc x))
  { p := d.p
    outReg := d.outReg
    c := d.c
    correct := fun x hx => (d.correct x hx).trans (by rw [decProg_eval]; exact h x)
    cost_le := d.cost_le
    bit_c := d.bit_c
    compiled_operands_le := d.compiled_operands_le }

/-- **NP membership from a term.** `V` is a verifier term reading the paired input
`pairBits (enc x) w`. -/
theorem inNP_of_term {α : Type} (enc : α → Bits) (L : α → Prop) (p : Polynomial ℕ)
    (R : α → Bits → Prop) (hspec : ∀ x, L x ↔ ∃ w, w.length ≤ p.eval (enc x).length ∧ R x w)
    (V : Tm) (hV : ∀ x w, V.eval (pairBits (enc x) w) (fun _ => 0) = 1 ↔ R x w) : InNP enc L :=
  InNP.of_bounded_while_verifier enc L p R hspec
    (decider (fun xw : α × List Bool => pairBits (enc xw.1) xw.2) (fun xw => R xw.1 xw.2) V
      fun xw => hV xw.1 xw.2)

/-! ## Transducers -/

/-- `(L + 1) ^ k` as an expression in register `0`. -/
def powE : ℕ → Expr
  | 0 => .const 1
  | k + 1 => .mul (powE k) (.add (.reg 0) (.const 1))

theorem powE_eval (k : ℕ) (σ : Store) : (powE k).eval σ = (σ 0 + 1) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [powE, Expr.eval, ih, pow_succ]

theorem powE_bounded {k c B : ℕ} {σ : Store} (hk : k ≤ c) (hB : (σ 0 + 1) ^ c + σ 0 + 1 ≤ B) :
    ExprBoundedIn B σ (powE k) := by
  induction k with
  | zero => simp only [powE, ExprBoundedIn]; omega
  | succ k ih =>
    refine ⟨ih (by omega), ⟨by simp [ExprBoundedIn], by simp only [ExprBoundedIn]; omega,
      by simp only [Expr.eval]; omega⟩, ?_⟩
    simp only [powE_eval, Expr.eval, ← pow_succ]
    have := Nat.pow_le_pow_right (show 0 < σ 0 + 1 by omega) hk
    omega

/-- Registers reserved for the two terms of a transducer; also the address of the output. -/
def outK (tl tb : Tm) : ℕ := max tl.width tb.width + 10

/-- The address of the input copy: above every output cell. -/
def outDst (tl tb : Tm) (c : ℕ) : Expr :=
  .add (.add (.reg 0) (.const (outK tl tb + 3))) (.mul (.const c) (powE c))

/-- One output bit. -/
def outBody (tl tb : Tm) : Program :=
  (compile (push 3 fun _ => 2) 5 tb).seq
    ((Program.assignInd (.add (.const (outK tl tb)) (.reg 3)) (.reg 5)).seq
      (.assign 3 (.add (.reg 3) (.const 1))))

/-- The transducer: evaluate the length, then write the bits one after another. -/
def outProg (tl tb : Tm) (c : ℕ) : Program :=
  (setup (outDst tl tb c)).seq ((compile (fun _ => 2) 5 tl).seq
    ((Program.assign 4 (.reg 5)).seq ((Program.assign 3 (.const 0)).seq
      ((Program.forN (.reg 4) (outBody tl tb)).seq
        ((Program.assign 1 (.reg 4)).seq (.assign 0 (.const (outK tl tb))))))))

theorem scanFree_outProg (tl tb : Tm) (c : ℕ) : ScanFree (outProg tl tb c) :=
  ⟨scanFree_setup _, scanFree_compile _ _ _, trivial, trivial,
    ⟨scanFree_compile _ _ _, trivial, trivial⟩, trivial, trivial⟩

theorem outDst_ok (tl tb : Tm) (c : ℕ) : DstOK (outDst tl tb c) := fun σ τ h => by
  simp [outDst, Expr.eval, powE_eval, h]

/-- The address of the input copy as a number. -/
def outD (tl tb : Tm) (c L : ℕ) : ℕ := L + (outK tl tb + 3) + c * (L + 1) ^ c

theorem outDst_eval (tl tb : Tm) (c : ℕ) (P : Bits) :
    (outDst tl tb c).eval (bitInputStore P) = outD tl tb c P.length := by
  simp [outDst, Expr.eval, powE_eval, outD, bitInputStore]

/-- A bound on the environment, the registers and the input region of the transducer. -/
def outX (tl tb : Tm) (c L : ℕ) : ℕ := 2 * L + (outK tl tb + 4) + (c + 1) * (L + 1) ^ c

/-- The value bound of the transducer. -/
def outB (tl tb : Tm) (c L : ℕ) : ℕ := tl.bd (outX tl tb c L) + tb.bd (outX tl tb c L)

open Polynomial in
theorem outB_poly (tl tb : Tm) (c : ℕ) : ∃ q : Polynomial ℕ, ∀ L, outB tl tb c L ≤ q.eval L := by
  obtain ⟨q, hq⟩ := tl.bd_poly
  obtain ⟨q', hq'⟩ := tb.bd_poly
  refine ⟨(q + q').comp (C 2 * X + C (outK tl tb + 4) + C (c + 1) * (X + 1) ^ c), fun L => ?_⟩
  simp [outB, outX, hq, hq']

section Run

variable {tl tb : Tm} {c : ℕ} {P : Bits}

theorem out_start (hlen : tl.eval P (fun _ => 0) ≤ c * (P.length + 1) ^ c) :
    let τ := (compile (fun _ => 2) 5 tl).eval ((setup (outDst tl tb c)).eval (bitInputStore P))
    Rel P (outK tl tb) 3 (fun _ => 2) (fun _ => 0)
        ((setup (outDst tl tb c)).eval (bitInputStore P)) ∧
      Rel P (outK tl tb) 3 (fun _ => 2) (fun _ => 0) τ ∧
      ((setup (outDst tl tb c)).eval (bitInputStore P)) 1 = outD tl tb c P.length ∧
      τ 1 = outD tl tb c P.length ∧ τ 5 = tl.eval P (fun _ => 0) := by
  have hD : (outDst tl tb c).eval (bitInputStore P) = outD tl tb c P.length := outDst_eval _ _ _ _
  have hgap : P.length + 2 < outD tl tb c P.length := by unfold outD; omega
  obtain ⟨h0, h1, h2, h3⟩ := setup_spec P (outDst_ok tl tb c) (by rw [hD]; exact hgap)
  rw [hD] at h1 h3
  have hr : Rel P (outK tl tb) 3 (fun _ => 2) (fun _ => 0)
      ((setup (outDst tl tb c)).eval (bitInputStore P)) :=
    ⟨by omega, h0, by rw [h1]; unfold outD; omega, fun i hi => by rw [h1]; exact h3 i hi,
      fun _ => by omega, fun _ => h2⟩
  obtain ⟨c1, c2⟩ := compile_correct P (outK tl tb) tl _ _ 5 _
    (hr.mono (by omega) fun _ _ => rfl) (by unfold outK; omega)
  have hw : 5 + tl.width ≤ outK tl tb := by unfold outK; omega
  exact ⟨hr, hr.mono le_rfl fun q hq => c2 q (by omega), h1, (c2 1 (by omega)).trans h1, c1⟩

/-- The state of the output loop after `j` bits. -/
def OutInv (tl tb : Tm) (c : ℕ) (P : Bits) (j : ℕ) (τ : Store) : Prop :=
  Rel P (outK tl tb) 3 (fun _ => 2) (fun _ => 0) τ ∧ τ 1 = outD tl tb c P.length ∧ τ 3 = j ∧
    τ 4 = tl.eval P (fun _ => 0) ∧
    ∀ i < j, τ (outK tl tb + i) = tb.eval P (push i fun _ => 0)

theorem OutInv.rel5 {j : ℕ} {τ : Store} (h : OutInv tl tb c P j τ) :
    Rel P (outK tl tb) 5 (push 3 fun _ => 2) (push j fun _ => 0) τ :=
  (h.1.mono (r' := 5) (by omega) fun _ _ => rfl).push (by omega) h.2.2.1

theorem outInv_step (hlen : tl.eval P (fun _ => 0) ≤ c * (P.length + 1) ^ c) {j : ℕ}
    (hj : j < tl.eval P (fun _ => 0)) {τ : Store} (h : OutInv tl tb c P j τ) :
    OutInv tl tb c P (j + 1) ((outBody tl tb).eval τ) := by
  obtain ⟨c1, c2⟩ := compile_correct P (outK tl tb) tb _ _ 5 _ h.rel5 (by unfold outK; omega)
  have hw : 5 + tb.width ≤ outK tl tb := by unfold outK; omega
  have hw1 := tb.one_le_width
  obtain ⟨hr, h1, h3, h4, hbits⟩ := h
  have hK : 10 ≤ outK tl tb := by unfold outK; omega
  have hjD : outK tl tb + j < outD tl tb c P.length := by unfold outD; omega
  have hev : ∀ q, ((outBody tl tb).eval τ) q = if q = 3 then j + 1 else
      if q = outK tl tb + j then tb.eval P (push j fun _ => 0) else
        ((compile (push 3 fun _ => 2) 5 tb).eval τ) q := by
    intro q
    simp only [outBody, eval_seq, eval_assign, eval_assignInd, Expr.eval, writeReg]
    rw [c1, c2 3 (by omega), h3, ite_eq_right (show ¬ (3 = outK tl tb + j) by omega)]
  have hframe : ∀ q, q < 5 ∧ q ≠ 3 ∨ outK tl tb ≤ q ∧ q ≠ outK tl tb + j →
      ((outBody tl tb).eval τ) q = τ q := by
    intro q hq
    rw [hev, ite_eq_right (by omega), ite_eq_right (by omega), c2 q (by omega)]
  refine ⟨⟨by omega, (hframe 0 (by omega)).trans hr.len, ?_, ?_, fun _ => by omega,
    fun _ => (hframe 2 (by omega)).trans (hr.env 0)⟩, (hframe 1 (by omega)).trans h1, ?_,
    (hframe 4 (by omega)).trans h4, ?_⟩
  · rw [hframe 1 (by omega)]; exact hr.base
  · intro i hi
    rw [hframe 1 (by omega), hframe _ (by rw [h1]; omega)]
    exact hr.bits i hi
  · rw [hev, ite_eq_left rfl]
  · intro i hi
    rcases Nat.lt_or_ge i j with hij | hij
    · rw [hframe _ (by omega)]; exact hbits i hij
    · obtain rfl : i = j := by omega
      rw [hev, ite_eq_right (by omega), ite_eq_left rfl]

/-- The store before the output loop. -/
def outEntry (tl tb : Tm) (c : ℕ) (P : Bits) : Store :=
  let τ := (compile (fun _ => 2) 5 tl).eval ((setup (outDst tl tb c)).eval (bitInputStore P))
  writeReg (writeReg τ 4 (τ 5)) 3 0

theorem outEntry_inv (hlen : tl.eval P (fun _ => 0) ≤ c * (P.length + 1) ^ c) :
    OutInv tl tb c P 0 (outEntry tl tb c P) := by
  obtain ⟨-, hr, -, h1, h5⟩ := out_start (tb := tb) hlen
  have hK : 10 ≤ outK tl tb := by unfold outK; omega
  simp only [outEntry]
  refine ⟨hr.mono le_rfl fun q hq => ?_, ?_, writeReg_same _ _ _, ?_, fun i hi => by omega⟩
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega)]
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega), h1]
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_same, h5]

theorem out_loop (hlen : tl.eval P (fun _ => 0) ≤ c * (P.length + 1) ^ c) (j : ℕ)
    (hj : j ≤ tl.eval P (fun _ => 0)) :
    OutInv tl tb c P j (loopEval (outBody tl tb) j (outEntry tl tb c P)) := by
  induction j with
  | zero => rw [loopEval_zero]; exact outEntry_inv hlen
  | succ j ih => rw [loopEval_succ_snoc]; exact outInv_step hlen (by omega) (ih (by omega))

theorem outProg_eval_eq (hlen : tl.eval P (fun _ => 0) ≤ c * (P.length + 1) ^ c) :
    (outProg tl tb c).eval (bitInputStore P) =
      let τ := loopEval (outBody tl tb) (tl.eval P fun _ => 0) (outEntry tl tb c P)
      writeReg (writeReg τ 1 (τ 4)) 0 (outK tl tb) := by
  have h4 := (outEntry_inv (tb := tb) hlen).2.2.2.1
  simp only [outEntry] at h4 ⊢
  simp only [outProg, eval_seq, eval_assign, eval_forN, Expr.eval, h4]

/-- **What the transducer leaves in memory.** -/
theorem outProg_spec (hlen : tl.eval P (fun _ => 0) ≤ c * (P.length + 1) ^ c) :
    let τ := (outProg tl tb c).eval (bitInputStore P)
    τ 0 = outK tl tb ∧ τ 1 = tl.eval P (fun _ => 0) ∧
      ∀ i < tl.eval P (fun _ => 0), τ (outK tl tb + i) = tb.eval P (push i fun _ => 0) := by
  obtain ⟨-, -, -, h4, hb⟩ := out_loop (tb := tb) hlen _ le_rfl
  have hK : 10 ≤ outK tl tb := by unfold outK; omega
  rw [outProg_eval_eq hlen]
  refine ⟨writeReg_same _ _ _, ?_, fun i hi => ?_⟩
  · simp only
    rw [writeReg_diff _ _ _ _ (by omega), writeReg_same, h4]
  · simp only
    rw [writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega)]
    exact hb i hi

theorem outX_facts (hlen : tl.eval P (fun _ => 0) ≤ c * (P.length + 1) ^ c) :
    outD tl tb c P.length + P.length ≤ outX tl tb c P.length ∧
      outK tl tb + tl.eval P (fun _ => 0) + 1 ≤ outX tl tb c P.length ∧
      (P.length + 1) ^ c + P.length + 1 ≤ outX tl tb c P.length ∧
      outX tl tb c P.length ≤ outB tl tb c P.length := by
  have h1 := tl.le_bd (outX tl tb c P.length)
  have h2 : (c + 1) * (P.length + 1) ^ c = c * (P.length + 1) ^ c + (P.length + 1) ^ c := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold outD outX; omega
  · unfold outX; omega
  · unfold outX; omega
  · unfold outB; omega

theorem outBody_bounded (hlen : tl.eval P (fun _ => 0) ≤ c * (P.length + 1) ^ c) {j : ℕ}
    (hj : j < tl.eval P (fun _ => 0)) {τ : Store} (h : OutInv tl tb c P j τ) :
    ProgramBoundedIn (outB tl tb c P.length) τ (outBody tl tb) := by
  obtain ⟨x1, x2, x3, x4⟩ := outX_facts (tb := tb) hlen
  obtain ⟨c1, c2⟩ := compile_correct P (outK tl tb) tb _ _ 5 _ h.rel5 (by unfold outK; omega)
  have hw : 5 + tb.width ≤ outK tl tb := by unfold outK; omega
  have hw1 := tb.one_le_width
  have hK : 10 ≤ outK tl tb := by unfold outK; omega
  have hs := compile_bounded P (outK tl tb) tb _ _ 5 (outX tl tb c P.length) _ h.rel5
    (by omega) (by omega) (by rw [h.2.1]; exact x1)
    (fun k => by cases k <;> simp only [push_zero, push_succ] <;> omega)
  refine ⟨programBoundedIn_mono _ (by unfold outB; omega) hs, ⟨?_, ?_, ?_⟩, by omega, ?_⟩
  · simp only [ExprBoundedIn, Expr.eval]; rw [c2 3 (by omega), h.2.2.1]; omega
  · simp only [ExprBoundedIn]; omega
  · simp only [Expr.eval]; rw [c2 3 (by omega), h.2.2.1]; omega
  · simp only [ExprBoundedIn, Expr.eval, eval_assignInd]
    rw [c2 3 (by omega), h.2.2.1, writeReg_diff _ _ _ _ (by omega), c2 3 (by omega), h.2.2.1]
    omega

theorem outProg_bounded (hlen : tl.eval P (fun _ => 0) ≤ c * (P.length + 1) ^ c) :
    ProgramBoundedIn (outB tl tb c P.length) (bitInputStore P) (outProg tl tb c) := by
  obtain ⟨x1, x2, x3, x4⟩ := outX_facts (tb := tb) hlen
  obtain ⟨hr, hr', s1, -, -⟩ := out_start (tb := tb) hlen
  have hK : 10 ≤ outK tl tb := by unfold outK; omega
  have hgap : P.length + 2 < outD tl tb c P.length := by unfold outD; omega
  have hD : outD tl tb c P.length = P.length + (outK tl tb + 3) + c * (P.length + 1) ^ c := rfl
  have hc : c ≤ outX tl tb c P.length := by
    have : c * 1 ≤ c * (P.length + 1) ^ c := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    omega
  refine ⟨setup_bounded P (by rw [outDst_eval]; exact hgap) ?_
      (by rw [outDst_eval]; omega),
    programBoundedIn_mono _ (by unfold outB; omega)
      (compile_bounded P (outK tl tb) tl _ _ 5 (outX tl tb c P.length) _
        (hr.mono (by omega) fun _ _ => rfl) (by unfold outK; omega) (by omega)
        (by rw [s1]; exact x1) (fun _ => Nat.zero_le _)),
    ⟨by omega, by simp only [ExprBoundedIn]; omega⟩, ⟨by omega, by simp [ExprBoundedIn]⟩,
    ⟨by simp only [ExprBoundedIn]; omega, ?_⟩, ⟨by omega, by simp only [ExprBoundedIn]; omega⟩,
    by omega, by simp only [ExprBoundedIn]; omega⟩
  · intro σ hσ
    have hp := powE_bounded (k := c) (c := c) (B := outB tl tb c P.length) (σ := σ) le_rfl
      (by rw [hσ]; omega)
    simp only [outDst, ExprBoundedIn, Expr.eval, powE_eval, hσ] at hp ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, hp, ?_⟩, ?_⟩ <;> omega
  · intro j hj
    have h4 := (outEntry_inv (tb := tb) hlen).2.2.2.1
    simp only [outEntry] at h4
    simp only [eval_assign, Expr.eval, h4] at hj ⊢
    exact outBody_bounded hlen hj (out_loop (tb := tb) hlen j hj.le)

end Run

/-- **Polynomial-time functions from terms.** The term `tl` gives the length of the encoded
output, the term `tb` its bits. -/
theorem transducer {α β : Type} {ea : α → Bits} {eb : β → Bits} {f : α → β} (tl tb : Tm)
    (hl : ∀ x, tl.eval (ea x) (fun _ => 0) = (eb (f x)).length)
    (hb : ∀ x i, i < (eb (f x)).length →
      tb.eval (ea x) (push i fun _ => 0) = if (eb (f x)).getD i false then 1 else 0)
    (hends : ∀ x, ∃ xs, eb (f x) = xs ++ [true]) (hlen2 : ∀ x, 2 ≤ (eb (f x)).length) :
    Nonempty (TM0ComputableInPolyTime ea eb f) := by
  obtain ⟨q, hq⟩ := tl.bd_poly
  let q1 : Polynomial ℕ := q.comp (Polynomial.X + 1)
  have hq1 : ∀ x, (eb (f x)).length ≤ q1.eval (ea x).length := by
    intro x
    rw [← hl x]
    refine (tl.eval_le_bd (ea x) (fun _ => 0) ((ea x).length + 1) (by omega) (by omega)
      (fun _ => Nat.zero_le _)).trans ?_
    simp [q1, hq]
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, tl.eval (ea x) (fun _ => 0) ≤ c * ((ea x).length + 1) ^ c :=
    ⟨_, fun x => ((hl x).trans_le (hq1 x)).trans (polynomial_nat_eval_le_power q1 _)⟩
  obtain ⟨Q, hQ⟩ := outB_poly tl tb c
  refine ⟨TM0ComputableInPolyTime.of_forwardBitProducer
    (BoundedWhileDecider.ofProgramBoundedIn ea (outProg tl tb c) 0 (outB tl tb c) Q hQ
      (scanFree_outProg tl tb c) (fun x => outProg_bounded (hc x)))
    (outK tl tb) q1 (fun x => (outProg_spec (hc x)).1)
    (fun x => (outProg_spec (hc x)).2.1.trans (hl x)) (fun x i hi => ?_) hq1 hends hlen2⟩
  refine ((outProg_spec (hc x)).2.2 i (by rw [hl x]; exact hi)).trans ?_
  rw [hb x i hi, List.getD_eq_getElem _ _ hi]

end OClearing.Lang
