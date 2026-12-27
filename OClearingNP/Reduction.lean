import OClearingNP.Source
import OClearingNP.Verifier

/-!
# The reduction from 3-SAT is computable in polynomial time

Every output bit is a definable function of the source string: the numbers of variables and
clauses, the literals, the openness of a cell and the piece count are computed by bounded scans of
the encoded formula. `Machine.lean` turns these terms into a polynomial-time Turing machine that
writes the encoding of the instance `reduce f`.
-/

namespace OClearing

open NPComplete.BitEncoding (Bits encodeNat encodeNat_length)
open NPComplete.SAT (Literal ThreeClause ThreeCNF ValidThreeCNF ThreeSAT encodeLiteral
  encodeThreeClause encodeThreeCNF encodeThreeCNF_eq)
open NPComplete.CookLevin (TM0ComputableInPolyTime PolyTimeReduction NPHard)
open Lang

/-! ## Reading the source formula -/

/-- The number of variables. -/
noncomputable def sn (s : Bits) : ℕ := zrun (ones s) s.length 0

/-- The number of clauses. -/
noncomputable def sm (s : Bits) : ℕ := zrun (ones s) s.length (sn s + 1)

/-- The position of literal `q`. -/
noncomputable def stp (s : Bits) (q : ℕ) : ℕ :=
  iterCap s.length (sn s + sm s + 2) (fun _ acc => acc + 2 + zrun (ones s) s.length (acc + 1)) q

open Classical in
/-- The code of literal `q`. -/
noncomputable def slit (s : Bits) (q : ℕ) : ℕ :=
  2 * zrun (ones s) s.length (stp s q + 1) + if ones s (stp s q) then 1 else 0

theorem ones_append_left {A B : Bits} {i : ℕ} (h : i < A.length) : ones (A ++ B) i ↔ ones A i := by
  unfold ones; rw [List.getD_append _ _ _ _ h]

theorem ones_append_right (A B : Bits) (i : ℕ) : ones (A ++ B) (A.length + i) ↔ ones B i := by
  unfold ones; rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- A unary number inside a string is read correctly. -/
theorem zrun_encodeNat {s A B : Bits} {v p : ℕ} (hs : s = A ++ (encodeNat v ++ B))
    (hp : p = A.length) : zrun (ones s) s.length p = v := by
  subst hs hp
  have hkey : ∀ j ≤ v, ones (A ++ (encodeNat v ++ B)) (A.length + j) ↔ j = v := by
    intro j hj
    rw [ones_append_right, ones_append_left (by rw [encodeNat_length]; omega)]
    exact encodeNat_getD v j
  refine zrun_eq (fun j hj h => ?_) ((hkey v le_rfl).2 rfl) ?_
  · have := (hkey j hj.le).1 h; omega
  · simp only [List.length_append, encodeNat_length]; omega

/-- All literals of a formula, in order. -/
def allLits (f : ThreeCNF) : List Literal := f.clauses.flatMap ThreeClause.literals

theorem encode_lits (f : ThreeCNF) : encodeThreeCNF f = encodeNat f.numVars ++
    (encodeNat f.clauses.length ++ (allLits f).flatMap encodeLiteral) := by
  rw [encodeThreeCNF_eq, allLits, List.flatMap_assoc]
  congr 3
  funext C
  simp [ThreeClause.literals, encodeThreeClause]

theorem sn_encode (f : ThreeCNF) : sn (encodeThreeCNF f) = f.numVars :=
  zrun_encodeNat (A := []) (by rw [encode_lits]; rfl) rfl

theorem sm_encode (f : ThreeCNF) : sm (encodeThreeCNF f) = f.clauses.length := by
  unfold sm
  rw [sn_encode]
  exact zrun_encodeNat (encode_lits f) (encodeNat_length _).symm

theorem encodeLiteral_eq (l : Literal) :
    encodeLiteral l = decide (litCode l % 2 = 1) :: encodeNat (litCode l / 2) := by
  cases l with
  | pos i =>
    have h1 : ¬ (2 * i) % 2 = 1 := by omega
    have h2 : 2 * i / 2 = i := by omega
    simp [encodeLiteral, litCode, h2]
  | neg i =>
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [encodeLiteral, litCode, h1, h2]

/-- The part of the encoding before literal `q`. -/
def before (f : ThreeCNF) (q : ℕ) : Bits := encodeNat f.numVars ++
  (encodeNat f.clauses.length ++ ((allLits f).take q).flatMap encodeLiteral)

theorem before_zero_length (f : ThreeCNF) :
    (before f 0).length = f.numVars + f.clauses.length + 2 := by
  simp [before, encodeNat_length]; omega

/-- The encoding around literal `q`. -/
theorem encode_split (f : ThreeCNF) {q : ℕ} (hq : q < (allLits f).length) :
    encodeThreeCNF f = before f q ++ (decide (litCode (allLits f)[q] % 2 = 1) ::
      (encodeNat (litCode (allLits f)[q] / 2) ++
        ((allLits f).drop (q + 1)).flatMap encodeLiteral)) := by
  rw [encode_lits, before]
  conv_lhs => rw [← List.take_append_drop q (allLits f), List.drop_eq_getElem_cons hq]
  simp only [List.flatMap_append, List.flatMap_cons, encodeLiteral_eq, List.append_assoc,
    List.cons_append]

theorem before_succ_length (f : ThreeCNF) {q : ℕ} (hq : q < (allLits f).length) :
    (before f (q + 1)).length = (before f q).length + 2 + litCode (allLits f)[q] / 2 := by
  simp only [before, List.take_add_one, List.getElem?_eq_getElem hq, Option.toList_some,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    encodeLiteral_eq, List.length_cons, encodeNat_length]
  omega

theorem zrun_literal (f : ThreeCNF) {q : ℕ} (hq : q < (allLits f).length) :
    zrun (ones (encodeThreeCNF f)) (encodeThreeCNF f).length ((before f q).length + 1) =
      litCode (allLits f)[q] / 2 := by
  refine zrun_encodeNat (A := before f q ++ [decide (litCode (allLits f)[q] % 2 = 1)])
    (B := ((allLits f).drop (q + 1)).flatMap encodeLiteral) ?_ (by simp)
  rw [encode_split f hq]
  simp

theorem before_length_le (f : ThreeCNF) {q : ℕ} (hq : q ≤ (allLits f).length) :
    (before f q).length ≤ (encodeThreeCNF f).length := by
  rcases Nat.lt_or_ge q (allLits f).length with h | h
  · rw [encode_split f h]; simp
  · obtain rfl : q = (allLits f).length := by omega
    rw [encode_lits, before, List.take_length]

theorem stp_encode (f : ThreeCNF) {q : ℕ} (hq : q ≤ (allLits f).length) :
    stp (encodeThreeCNF f) q = (before f q).length := by
  unfold stp
  rw [sn_encode, sm_encode]
  induction q with
  | zero =>
    have := before_length_le f hq
    rw [before_zero_length] at this ⊢
    exact min_eq_left this
  | succ q ih =>
    have hle := before_length_le f hq
    rw [iterCap, ih (by omega), zrun_literal f (by omega), ← before_succ_length f (by omega)]
    exact min_eq_left hle

theorem slit_encode (f : ThreeCNF) {q : ℕ} (hq : q < (allLits f).length) :
    slit (encodeThreeCNF f) q = litCode (allLits f)[q] := by
  unfold slit
  rw [stp_encode f hq.le, zrun_literal f hq]
  have : ones (encodeThreeCNF f) (before f q).length ↔ litCode (allLits f)[q] % 2 = 1 := by
    have h := ones_append_right (before f q) (decide (litCode (allLits f)[q] % 2 = 1) ::
      (encodeNat (litCode (allLits f)[q] / 2) ++
        ((allLits f).drop (q + 1)).flatMap encodeLiteral)) 0
    rw [← encode_split f hq, Nat.add_zero] at h
    rw [h]
    simp [ones]
  split
  · rename_i h; have := this.1 h; omega
  · rename_i h; have := mt this.2 h; omega

theorem allLits_length (cs : List ThreeClause) :
    (cs.flatMap ThreeClause.literals).length = 3 * cs.length := by
  induction cs with
  | nil => rfl
  | cons C cs ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
      ThreeClause.literals, List.length_nil]; omega

theorem allLits_getElem? (cs : List ThreeClause) (k i : ℕ) (hk : k < cs.length) (hi : i < 3) :
    (cs.flatMap ThreeClause.literals)[3 * k + i]? = cs[k].literals[i]? := by
  induction cs generalizing k with
  | nil => simp at hk
  | cons C cs ih =>
    have h3 : C.literals.length = 3 := rfl
    rw [List.flatMap_cons]
    cases k with
    | zero =>
      rw [List.getElem?_append_left (by omega)]; simp
    | succ k =>
      rw [List.getElem?_append_right (by omega), h3, show 3 * (k + 1) + i - 3 = 3 * k + i by omega,
        ih k (by simpa using hk)]
      simp

/-- **The literals are read correctly.** -/
theorem litsOf_slit (f : ThreeCNF) : LitsOf f (slit (encodeThreeCNF f)) := by
  intro k hk
  have hlen : (allLits f).length = 3 * f.clauses.length := allLits_length _
  have key : ∀ i < 3, ∀ l, f.clauses[k].literals[i]? = some l →
      slit (encodeThreeCNF f) (3 * k + i) = litCode l := by
    intro i hi l hl
    have h1 : 3 * k + i < (allLits f).length := by omega
    have h2 := allLits_getElem? f.clauses k i hk hi
    rw [hl] at h2
    rw [slit_encode f h1]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans h2)
  exact ⟨key 0 (by omega) _ rfl, key 1 (by omega) _ rfl, key 2 (by omega) _ rfl⟩

/-! ## The output -/

/-- The width of the output board. -/
noncomputable def oW (s : Bits) : ℕ := 8 * (sm s + 2 * (sn s + 1)) + 3

/-- The height of the output board. -/
noncomputable def oH (s : Bits) : ℕ := 8 * (2 * (sn s + 1)) + 5

/-- The open cells of the output board. -/
def oOpen (s : Bits) (r c : ℕ) : Prop := Open (slit s) (sn s) (sm s) r c

open Classical in
/-- The number of open cells of the output board. -/
noncomputable def oCells (s : Bits) : ℕ :=
  ∑ r ∈ Finset.range (oH s), ∑ c ∈ Finset.range (oW s), if oOpen s r c then 1 else 0

/-- The piece count of the output. -/
noncomputable def oN (s : Bits) : ℕ := oCells s / 4

/-- The length of the output with `k` extra empty rows and piece count `N`. -/
noncomputable def oLen (s : Bits) (k N : ℕ) : ℕ :=
  oW s + (oH s + k) + 3 + (oH s + k) * oW s + N

/-- The ones of the output with `k` extra empty rows and piece count `N`. -/
def oBit (s : Bits) (k N i : ℕ) : Prop :=
  i = oW s ∨ i = oW s + 1 + (oH s + k) ∨ i = oW s + (oH s + k) + 2 + (oH s + k) * oW s + N ∨
    ∃ r < oH s + k, ∃ c < oW s, i = oW s + (oH s + k) + 2 + (r * oW s + c) ∧
      ¬ (oH s ≤ r ∨ oOpen s r c)

section Output

variable (f : ValidThreeCNF)

theorem encode_eq : f.encode = encodeThreeCNF f.1 := NPComplete.SAT.ValidThreeCNF.encode_eq f

theorem oW_encode : oW f.encode = (reduce f).board.W := by
  unfold oW
  rw [encode_eq, sn_encode, sm_encode]
  simp [reduce, MCNF.toInstance, MCNF.board, MCNF.width, MCNF.m, translate]

theorem oH_encode : oH f.encode = (reduce f).board.H := by
  unfold oH
  rw [encode_eq, sn_encode]
  simp [reduce, MCNF.toInstance, MCNF.board, MCNF.height, translate]

theorem oOpen_encode (r c : ℕ) : oOpen f.encode r c ↔ c ∈ (translate f.1).openRow r := by
  unfold oOpen
  rw [encode_eq, sn_encode, sm_encode]
  exact (mem_openRow_iff f.1 (litsOf_slit f.1) r c).symm

theorem oN_encode : oN f.encode = (reduce f).count := by
  have h1 : (reduce f).count = (translate f.1).count := rfl
  have h2 : oH f.encode = (translate f.1).height := oH_encode f
  have h3 : oW f.encode = (translate f.1).width := oW_encode f
  rw [h1]
  unfold oN oCells MCNF.count
  congr 1
  rw [h2, h3, ← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_range, oOpen_encode]
  constructor
  · exact fun h => h.2
  · intro h
    have := (translate f.1).openRow_lt h
    exact ⟨by unfold MCNF.width; omega, h⟩

/-- `I` has the board of `reduce f` with `k` empty rows added at the top. -/
structure Pads (k : ℕ) (I : Instance) : Prop where
  W_eq : I.board.W = (reduce f).board.W
  H_eq : I.board.H = (reduce f).board.H + k
  cell : ∀ r c, I.board.filled c r ↔ (reduce f).board.filled c r

theorem Pads.zero {I : Instance} (hI : I.board = (reduce f).board) : Pads f 0 I :=
  ⟨by rw [hI], by rw [hI]; rfl, fun _ _ => by rw [hI]⟩

theorem oLen_encode {k : ℕ} {I : Instance} (hI : Pads f k I) :
    oLen f.encode k I.count = I.encode.length := by
  unfold oLen
  rw [oW_encode, oH_encode, Instance.encode_length, hI.W_eq, hI.H_eq]

theorem filled_iff {r c : ℕ} (hr : r < (reduce f).board.H) (hc : c < (reduce f).board.W) :
    (reduce f).board.filled c r ↔ ¬ oOpen f.encode r c := by
  rw [oOpen_encode]
  have hr' : r < (translate f.1).height := hr
  have hc' : c < (translate f.1).width := hc
  unfold Board.filled
  show c ∈ ((List.range (translate f.1).height).map fun r =>
    Finset.range (translate f.1).width \ (translate f.1).openRow r).getD r ∅ ↔ _
  rw [List.getD_eq_getElem _ _ (by simpa using hr')]
  simp [hc']

theorem oBit_encode {k : ℕ} {I : Instance} (hI : Pads f k I) (i : ℕ) :
    oBit f.encode k I.count i ↔ I.encode.getD i false = true := by
  rw [Instance.encode_getD, hI.W_eq, hI.H_eq]
  unfold oBit
  rw [oW_encode, oH_encode]
  have key : ∀ r c, c < (reduce f).board.W →
      (¬ ((reduce f).board.H ≤ r ∨ oOpen f.encode r c) ↔ I.board.filled c r) := by
    intro r c hc
    rw [hI.cell]
    by_cases hr : r < (reduce f).board.H
    · rw [filled_iff f hr hc]
      exact not_congr (or_iff_right (by omega))
    · refine iff_of_false (fun h => h (Or.inl (by omega))) fun h => hr ?_
      exact ((reduce f).rep.ranged r c (((reduce f).rep.cell r c).1 h)).1
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  constructor
  · rintro ⟨r, hr, c, hc, h1, h2⟩
    exact ⟨r, hr, c, hc, h1, (key r c hc).1 h2⟩
  · rintro ⟨r, hr, c, hc, h1, h2⟩
    exact ⟨r, hr, c, hc, h1, (key r c hc).2 h2⟩

end Output

/-! ## Definability of the output -/

section Definable

variable {α : Type} [Ctx α]

theorem PT.sn {g : α → List Bool} (hg : Mor g) : PT fun a => sn (g a) :=
  PT.zrun (b := fun a => ones (g a)) (PB.ones (hg.comp (Mor.fst Mor.id)) (PT.fst_snd Mor.id))
    (PT.len hg) (PT.const 0)

theorem PT.sm {g : α → List Bool} (hg : Mor g) : PT fun a => sm (g a) :=
  PT.zrun (b := fun a => ones (g a)) (PB.ones (hg.comp (Mor.fst Mor.id)) (PT.fst_snd Mor.id))
    (PT.len hg) ((PT.sn hg).add (PT.const 1))

theorem PT.zones {g : α → List Bool} (hg : Mor g) {p : α → ℕ} (hp : PT p) :
    PT fun a => OClearing.zrun (ones (g a)) (g a).length (p a) :=
  PT.zrun (b := fun a => ones (g a)) (PB.ones (hg.comp (Mor.fst Mor.id)) (PT.fst_snd Mor.id))
    (PT.len hg) hp

theorem PT.stp {g : α → List Bool} (hg : Mor g) {q : α → ℕ} (hq : PT q) :
    PT fun a => stp (g a) (q a) :=
  PT.loop (step := fun a _ acc => acc + 2 + OClearing.zrun (ones (g a)) (g a).length (acc + 1)) hq
    (PT.len hg) (((PT.sn hg).add (PT.sm hg)).add (PT.const 2))
    (((PT.fst_snd Mor.id).add (PT.const 2)).add
      (PT.zones (g := fun x : (α × ℕ) × ℕ => g x.1.1) (hg.comp (Mor.fst (Mor.fst Mor.id)))
        ((PT.fst_snd Mor.id).add (PT.const 1))))

theorem PT.slit {g : α → List Bool} (hg : Mor g) {q : α → ℕ} (hq : PT q) :
    PT fun a => slit (g a) (q a) :=
  ((PT.const 2).mul (PT.zones hg ((PT.stp hg hq).add (PT.const 1)))).add
    (PT.ite (inst := fun _ => Classical.propDecidable _) (PB.ones hg (PT.stp hg hq)) (PT.const 1)
      (PT.const 0))

theorem PB.Open {L : α → ℕ → ℕ} (hL : PT fun x : α × ℕ => L x.1 x.2) {n m r c : α → ℕ}
    (hn : PT n) (hm : PT m) (hr : PT r) (hc : PT c) :
    PB fun a => Open (L a) (n a) (m a) (r a) (c a) := by
  unfold OClearing.Open CellOpen Occurs IsPos InSlot; pt

theorem PB.oOpen {g : α → List Bool} (hg : Mor g) {r c : α → ℕ} (hr : PT r) (hc : PT c) :
    PB fun a => oOpen (g a) (r a) (c a) :=
  PB.Open (L := fun a => OClearing.slit (g a))
    (PT.slit (hg.comp (Mor.fst Mor.id)) (PT.fst_snd Mor.id)) (PT.sn hg) (PT.sm hg) hr hc

theorem PT.oW {g : α → List Bool} (hg : Mor g) : PT fun a => oW (g a) := by
  have h1 := PT.sn hg
  have h2 := PT.sm hg
  exact ((PT.const 8).mul (h2.add ((PT.const 2).mul (h1.add (PT.const 1))))).add (PT.const 3)

theorem PT.oH {g : α → List Bool} (hg : Mor g) : PT fun a => oH (g a) :=
  ((PT.const 8).mul ((PT.const 2).mul ((PT.sn hg).add (PT.const 1)))).add (PT.const 5)

theorem PT.oCells {g : α → List Bool} (hg : Mor g) : PT fun a => oCells (g a) := by
  classical
  refine PT.sum (cap := fun a => OClearing.oH (g a) * OClearing.oW (g a)) (PT.oH hg)
    (PT.count (PT.oW (hg.comp (Mor.fst Mor.id))) ?_) ((PT.oH hg).mul (PT.oW hg)) fun a => ?_
  · exact PB.oOpen (hg.comp (Mor.fst (Mor.fst Mor.id))) (PT.fst_snd (Mor.fst Mor.id))
      (PT.fst_snd Mor.id)
  · calc _ ≤ ∑ _r ∈ Finset.range (OClearing.oH (g a)), OClearing.oW (g a) := by
          refine Finset.sum_le_sum fun r _ => ?_
          calc _ ≤ ∑ _c ∈ Finset.range (OClearing.oW (g a)), 1 :=
                Finset.sum_le_sum fun _ _ => by split <;> omega
            _ = _ := by simp
      _ = _ := by simp

theorem PT.oN {g : α → List Bool} (hg : Mor g) : PT fun a => oN (g a) :=
  (PT.oCells hg).div (PT.const 4)

theorem PT.oLen {g : α → List Bool} (hg : Mor g) (k : ℕ) {N : α → ℕ} (hN : PT N) :
    PT fun a => oLen (g a) k (N a) := by
  have hW := PT.oW hg
  have hH := (PT.oH hg).add (PT.const k)
  exact (((hW.add hH).add (PT.const 3)).add (hH.mul hW)).add hN

theorem PB.oBit {g : α → List Bool} (hg : Mor g) (k : ℕ) {N i : α → ℕ} (hN : PT N) (hi : PT i) :
    PB fun a => oBit (g a) k (N a) (i a) := by
  have key : ∀ (W H0 H N : α → ℕ) (O : α → ℕ → ℕ → Prop), PT W → PT H0 → PT H → PT N →
      PB (fun x : (α × ℕ) × ℕ => O x.1.1 x.1.2 x.2) →
      PB fun a => i a = W a ∨ i a = W a + 1 + H a ∨ i a = W a + H a + 2 + H a * W a + N a ∨
        ∃ r < H a, ∃ c < W a, i a = W a + H a + 2 + (r * W a + c) ∧ ¬ (H0 a ≤ r ∨ O a r c) := by
    intro W H0 H N O hW hH0 hH hN hO; pt
  exact key _ _ (fun a => OClearing.oH (g a) + k) _ (fun a => OClearing.oOpen (g a)) (PT.oW hg)
    (PT.oH hg) ((PT.oH hg).add (PT.const k)) hN
    (PB.oOpen (hg.comp (Mor.fst (Mor.fst Mor.id))) (PT.fst_snd (Mor.fst Mor.id))
      (PT.fst_snd Mor.id))

end Definable

/-! ## The machine -/

theorem encode_ends (I : Instance) : ∃ xs, I.encode = xs ++ [true] := by
  have hn : ∀ n : ℕ, ∃ xs, encodeNat n = xs ++ [true] := by
    intro n
    induction n with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      obtain ⟨xs, h⟩ := ih
      exact ⟨false :: xs, by rw [NPComplete.BitEncoding.encodeNat_succ, h]; rfl⟩
  obtain ⟨xs, h⟩ := hn I.count
  exact ⟨encodeNat I.board.W ++ (encodeNat I.board.H ++
    (I.board.rows.flatMap (rowBits I.board.W) ++ xs)), by simp [Instance.encode, h]⟩

/-- A polynomial-time Turing machine writes the board of `reduce f`, with a fixed number `k` of
extra empty rows at the top and any definable piece count `N`, for any typing `F` of the output with that encoding. -/
theorem board_computable {β : Type} {eb : β → Bits} {F : ValidThreeCNF → β} {N : Bits → ℕ}
    (hN : PT N) (I : ValidThreeCNF → Instance) {k : ℕ} (hI : ∀ f, Pads f k (I f))
    (hc : ∀ f, N f.encode = (I f).count) (hF : ∀ f, eb (F f) = (I f).encode) :
    Nonempty (TM0ComputableInPolyTime ValidThreeCNF.encode eb F) := by
  obtain ⟨tl, htl⟩ := PT.oLen (α := Bits) Mor.id k hN
  obtain ⟨tb, htb⟩ := PB.oBit (α := Bits × ℕ) (Mor.fst Mor.id) k (hN.comp (Mor.fst Mor.id))
    (PT.fst_snd Mor.id)
  refine transducer tl tb (fun f => ?_) (fun f i _ => ?_) (fun f => ?_) (fun f => ?_)
  · rw [hF, ← oLen_encode f (hI f), ← hc]; exact htl f.encode
  · have h := htb (f.encode, i)
    have hb := oBit_encode f (hI f) i
    rw [← hc] at hb
    rw [hF]
    by_cases ho : oBit f.encode k (N f.encode) i
    · rw [ite_eq_left (hb.1 ho)]; exact h.1 ho
    · rw [ite_eq_right (mt hb.2 ho)]; exact h.2 ho
  · rw [hF]; exact encode_ends _
  · rw [hF, Instance.encode_length]; omega

/-- **The reduction is computed by a polynomial-time Turing machine**, for any typing of the
output whose encoding is the string `(reduce f).encode`. -/
theorem reduce_computable {β : Type} {eb : β → Bits} {F : ValidThreeCNF → β}
    (hF : ∀ f, eb (F f) = (reduce f).encode) :
    Nonempty (TM0ComputableInPolyTime ValidThreeCNF.encode eb F) :=
  board_computable (PT.oN Mor.id) reduce (fun f => Pads.zero f rfl) oN_encode hF

/-- **The polynomial-time many-one reduction from 3-SAT to O-clearing.** -/
def threeSAT_to_oClearing : PolyTimeReduction ValidThreeCNF.encode Instance.encode
    (ThreeSAT ∘ Subtype.val) Instance.Clears where
  map := reduce
  computable := reduce_computable fun _ => rfl
  correct := reduce_correct

/-- **O-clearing is NP-hard.** -/
theorem oClearing_NPHard : NPHard Instance.encode Instance.Clears :=
  NPHard.of_threeSAT threeSAT_to_oClearing

end OClearing
