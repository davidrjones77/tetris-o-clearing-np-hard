import OClearingNP.Lang

/-!
# Definable functions and predicates

A function `f : α → ℕ` on a context `α` (the input string together with finitely many numbers) is
*definable*, `PT f`, if some term of `Lang` computes it; a predicate is definable, `PB p`, if its
truth value is. This file proves the closure properties: arithmetic, comparison, Boolean
connectives, bounded quantifiers, bounded sums, capped recursion, and substitution. Later files
write the reduction and the verifier as ordinary Lean definitions and obtain their terms from
these lemmas with the tactic `pt`.
-/

namespace OClearing.Lang

/-! ## Renaming and substitution -/

/-- Extend a renaming below the two variables bound by `loop`. -/
def liftR (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => s k + 2

def Tm.rename : (ℕ → ℕ) → Tm → Tm
  | s, .var k => .var (s k)
  | _, .const c => .const c
  | _, .len => .len
  | s, .bit t => .bit (t.rename s)
  | s, .add a b => .add (a.rename s) (b.rename s)
  | s, .sub a b => .sub (a.rename s) (b.rename s)
  | s, .mul a b => .mul (a.rename s) (b.rename s)
  | s, .lt a b => .lt (a.rename s) (b.rename s)
  | s, .eq a b => .eq (a.rename s) (b.rename s)
  | s, .ite c a b => .ite (c.rename s) (a.rename s) (b.rename s)
  | s, .loop n cap init step =>
      .loop (n.rename s) (cap.rename s) (init.rename s) (step.rename (liftR s))

theorem push_liftR (s : ℕ → ℕ) (e : ℕ → ℕ) (u v : ℕ) :
    (fun k => push u (push v e) (liftR s k)) = push u (push v fun k => e (s k)) := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => rfl

theorem Tm.eval_rename (P : List Bool) (t : Tm) : ∀ (s : ℕ → ℕ) (e : ℕ → ℕ),
    (t.rename s).eval P e = t.eval P fun k => e (s k) := by
  induction t with
  | loop n cap init step hn hc hi hs =>
    intro s e
    simp only [Tm.rename, Tm.eval, hn, hc, hi, hs, push_liftR]
  | ite c a b ihc iha ihb => intro s e; simp only [Tm.rename, Tm.eval, ihc, iha, ihb]
  | bit t ih => intro s e; simp only [Tm.rename, Tm.eval, ih]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | lt a b iha ihb | eq a b iha ihb =>
    intro s e; simp only [Tm.rename, Tm.eval, iha, ihb]
  | _ => intro s e; rfl

/-- Extend a substitution below the two variables bound by `loop`. -/
def liftS (s : ℕ → Tm) : ℕ → Tm
  | 0 => .var 0
  | 1 => .var 1
  | k + 2 => (s k).rename (· + 2)

def Tm.subst : (ℕ → Tm) → Tm → Tm
  | s, .var k => s k
  | _, .const c => .const c
  | _, .len => .len
  | s, .bit t => .bit (t.subst s)
  | s, .add a b => .add (a.subst s) (b.subst s)
  | s, .sub a b => .sub (a.subst s) (b.subst s)
  | s, .mul a b => .mul (a.subst s) (b.subst s)
  | s, .lt a b => .lt (a.subst s) (b.subst s)
  | s, .eq a b => .eq (a.subst s) (b.subst s)
  | s, .ite c a b => .ite (c.subst s) (a.subst s) (b.subst s)
  | s, .loop n cap init step =>
      .loop (n.subst s) (cap.subst s) (init.subst s) (step.subst (liftS s))

theorem push_liftS (P : List Bool) (s : ℕ → Tm) (e : ℕ → ℕ) (u v : ℕ) :
    (fun k => (liftS s k).eval P (push u (push v e))) =
      push u (push v fun k => (s k).eval P e) := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => simp only [liftS, Tm.eval_rename, push_succ]

theorem Tm.eval_subst (P : List Bool) (t : Tm) : ∀ (s : ℕ → Tm) (e : ℕ → ℕ),
    (t.subst s).eval P e = t.eval P fun k => (s k).eval P e := by
  induction t with
  | loop n cap init step hn hc hi hs =>
    intro s e
    simp only [Tm.subst, Tm.eval, hn, hc, hi, hs, push_liftS]
  | ite c a b ihc iha ihb => intro s e; simp only [Tm.subst, Tm.eval, ihc, iha, ihb]
  | bit t ih => intro s e; simp only [Tm.subst, Tm.eval, ih]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | lt a b iha ihb | eq a b iha ihb =>
    intro s e; simp only [Tm.subst, Tm.eval, iha, ihb]
  | _ => intro s e; rfl

/-! ## Contexts -/

/-- A context: the input string and an environment. -/
class Ctx (α : Type) where
  bits : α → List Bool
  env : α → ℕ → ℕ

instance : Ctx (List Bool) := ⟨id, fun _ _ => 0⟩

instance {α : Type} [Ctx α] : Ctx (α × ℕ) := ⟨fun a => Ctx.bits a.1, fun a => push a.2 (Ctx.env a.1)⟩

variable {α β γ : Type} [Ctx α] [Ctx β] [Ctx γ]

/-- `f` is computed by a term. -/
def PT (f : α → ℕ) : Prop := ∃ t : Tm, ∀ a, t.eval (Ctx.bits a) (Ctx.env a) = f a

/-- The truth value of `p` is computed by a term. -/
def PB (p : α → Prop) : Prop :=
  ∃ t : Tm, ∀ a, (p a → t.eval (Ctx.bits a) (Ctx.env a) = 1) ∧
    (¬ p a → t.eval (Ctx.bits a) (Ctx.env a) = 0)

/-- `g` changes the environment by a definable substitution. -/
def Mor (g : α → β) : Prop :=
  (∀ a, Ctx.bits (g a) = Ctx.bits a) ∧
    ∃ s : ℕ → Tm, ∀ a k, (s k).eval (Ctx.bits a) (Ctx.env a) = Ctx.env (g a) k

theorem PT.comp {f : β → ℕ} {g : α → β} (hf : PT f) (hg : Mor g) : PT fun a => f (g a) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨h1, s, hs⟩ := hg
  refine ⟨t.subst s, fun a => ?_⟩
  rw [Tm.eval_subst, funext (hs a), ← h1 a]; exact ht (g a)

theorem PB.comp {p : β → Prop} {g : α → β} (hp : PB p) (hg : Mor g) : PB fun a => p (g a) := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨h1, s, hs⟩ := hg
  refine ⟨t.subst s, fun a => ?_⟩
  rw [Tm.eval_subst, funext (hs a), ← h1 a]; exact ht (g a)

theorem Mor.id : Mor fun a : α => a := ⟨fun _ => rfl, .var, fun _ _ => rfl⟩

theorem PT.fst_snd {g : α → β × ℕ} (hg : Mor g) : PT fun a => (g a).2 := by
  obtain ⟨-, s, hs⟩ := hg
  exact ⟨s 0, fun a => hs a 0⟩

theorem Mor.fst {g : α → β × ℕ} (hg : Mor g) : Mor fun a => (g a).1 := by
  obtain ⟨h1, s, hs⟩ := hg
  exact ⟨h1, fun k => s (k + 1), fun a k => hs a (k + 1)⟩

theorem Mor.pair {g : α → β} {u : α → ℕ} (hg : Mor g) (hu : PT u) : Mor fun a => (g a, u a) := by
  obtain ⟨h1, s, hs⟩ := hg
  obtain ⟨t, ht⟩ := hu
  refine ⟨h1, fun k => Nat.casesOn k t s, fun a k => ?_⟩
  cases k with
  | zero => exact ht a
  | succ k => exact hs a k

/-! ## Arithmetic -/

theorem PT.const (c : ℕ) : PT fun _ : α => c := ⟨.const c, fun _ => rfl⟩

theorem PT.len {g : α → List Bool} (hg : Mor g) : PT fun a => (g a).length :=
  PT.comp (f := fun P : List Bool => P.length) ⟨.len, fun _ => rfl⟩ hg

theorem PB.bit {g : α → List Bool} (hg : Mor g) {u : α → ℕ} (hu : PT u) :
    PB fun a => (g a).getD (u a) false = true := by
  obtain ⟨t, ht⟩ := hu
  refine ⟨.bit t, fun a => ?_⟩
  have := hg.1 a
  simp only [Ctx.bits, id_eq] at this
  simp only [Tm.eval, ht, this]
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

variable {f g h : α → ℕ} {p q : α → Prop}

theorem PT.add (hf : PT f) (hg : PT g) : PT fun a => f a + g a := by
  obtain ⟨s, hs⟩ := hf; obtain ⟨t, ht⟩ := hg
  exact ⟨.add s t, fun a => by simp only [Tm.eval, hs, ht]⟩

theorem PT.sub (hf : PT f) (hg : PT g) : PT fun a => f a - g a := by
  obtain ⟨s, hs⟩ := hf; obtain ⟨t, ht⟩ := hg
  exact ⟨.sub s t, fun a => by simp only [Tm.eval, hs, ht]⟩

theorem PT.mul (hf : PT f) (hg : PT g) : PT fun a => f a * g a := by
  obtain ⟨s, hs⟩ := hf; obtain ⟨t, ht⟩ := hg
  exact ⟨.mul s t, fun a => by simp only [Tm.eval, hs, ht]⟩

theorem PB.lt (hf : PT f) (hg : PT g) : PB fun a => f a < g a := by
  obtain ⟨s, hs⟩ := hf; obtain ⟨t, ht⟩ := hg
  exact ⟨.lt s t, fun a => by
    simp only [Tm.eval, hs, ht]; exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩

theorem PB.eq (hf : PT f) (hg : PT g) : PB fun a => f a = g a := by
  obtain ⟨s, hs⟩ := hf; obtain ⟨t, ht⟩ := hg
  exact ⟨.eq s t, fun a => by
    simp only [Tm.eval, hs, ht]; exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩

theorem PB.congr (hp : PB p) (hpq : ∀ a, p a ↔ q a) : PB q := by
  obtain ⟨t, ht⟩ := hp
  exact ⟨t, fun a => by rw [← hpq a]; exact ht a⟩

theorem PT.congr (hf : PT f) (hfg : ∀ a, f a = g a) : PT g := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨t, fun a => (ht a).trans (hfg a)⟩

/-! ## Connectives -/

theorem PB.not (hp : PB p) : PB fun a => ¬ p a := by
  obtain ⟨t, ht⟩ := hp
  refine ⟨.sub (.const 1) t, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [Tm.eval, (ht a).2 h]
  · simp only [Tm.eval, (ht a).1 (not_not.1 h)]

theorem PB.and (hp : PB p) (hq : PB q) : PB fun a => p a ∧ q a := by
  obtain ⟨s, hs⟩ := hp; obtain ⟨t, ht⟩ := hq
  refine ⟨.mul s t, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [Tm.eval, (hs a).1 h.1, (ht a).1 h.2]
  · by_cases hp : p a
    · simp only [Tm.eval, (ht a).2 fun hq => h ⟨hp, hq⟩, Nat.mul_zero]
    · simp only [Tm.eval, (hs a).2 hp, Nat.zero_mul]

theorem PB.or (hp : PB p) (hq : PB q) : PB fun a => p a ∨ q a :=
  (hp.not.and hq.not).not.congr fun a => by tauto

theorem PB.imp (hp : PB p) (hq : PB q) : PB fun a => p a → q a :=
  (hp.and hq.not).not.congr fun a => by tauto

theorem PB.iff (hp : PB p) (hq : PB q) : PB fun a => p a ↔ q a :=
  ((hp.imp hq).and (hq.imp hp)).congr fun a => by tauto

theorem PB.le (hf : PT f) (hg : PT g) : PB fun a => f a ≤ g a :=
  (PB.lt hg hf).not.congr fun _ => Nat.not_lt

theorem PB.ne (hf : PT f) (hg : PT g) : PB fun a => f a ≠ g a := (PB.eq hf hg).not

theorem PT.ite [inst : ∀ a, Decidable (p a)] (hp : PB p) (hf : PT f) (hg : PT g) :
    PT fun a => if p a then f a else g a := by
  obtain ⟨c, hc⟩ := hp; obtain ⟨s, hs⟩ := hf; obtain ⟨t, ht⟩ := hg
  refine ⟨.ite c s t, fun a => ?_⟩
  simp only [Tm.eval, hs, ht]
  by_cases h : p a
  · simp [(hc a).1 h, h]
  · simp [(hc a).2 h, h]

/-! ## Loops -/

/-- Capped recursion. -/
theorem PT.loop {n cap init : α → ℕ} {step : α → ℕ → ℕ → ℕ} (hn : PT n) (hc : PT cap)
    (hi : PT init) (hs : PT fun x : (α × ℕ) × ℕ => step x.1.1 x.1.2 x.2) :
    PT fun a => iterCap (cap a) (init a) (step a) (n a) := by
  obtain ⟨n', hn⟩ := hn; obtain ⟨c', hc⟩ := hc; obtain ⟨i', hi⟩ := hi; obtain ⟨s', hs⟩ := hs
  refine ⟨.loop n' c' i' s', fun a => ?_⟩
  have : (fun i acc => s'.eval (Ctx.bits a) (push acc (push i (Ctx.env a)))) = step a := by
    funext i acc; exact hs ((a, i), acc)
  simp only [Tm.eval, hn, hc, hi, this]

/-- Bounded sums, given a definable bound. -/
theorem PT.sum {n cap : α → ℕ} {f : α → ℕ → ℕ} (hn : PT n)
    (hf : PT fun x : α × ℕ => f x.1 x.2) (hc : PT cap)
    (hle : ∀ a, ∑ i ∈ Finset.range (n a), f a i ≤ cap a) :
    PT fun a => ∑ i ∈ Finset.range (n a), f a i := by
  have h := PT.loop (step := fun a i acc => acc + f a i) hn hc (PT.const 0)
    ((PT.fst_snd Mor.id).add (hf.comp (Mor.fst Mor.id)))
  refine h.congr fun a => ?_
  have key : ∀ m ≤ n a, iterCap (cap a) 0 (fun i acc => acc + f a i) m =
      ∑ i ∈ Finset.range m, f a i := by
    intro m hm
    induction m with
    | zero => simp [iterCap]
    | succ m ih =>
      have hmono : ∑ i ∈ Finset.range (m + 1), f a i ≤ ∑ i ∈ Finset.range (n a), f a i :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hm)
      rw [Finset.sum_range_succ] at hmono
      have := hle a
      rw [iterCap, ih (by omega), Finset.sum_range_succ]
      omega
  exact key _ le_rfl

/-- Counting. -/
theorem PT.count {n : α → ℕ} {p : α → ℕ → Prop} [inst : ∀ a i, Decidable (p a i)] (hn : PT n)
    (hp : PB fun x : α × ℕ => p x.1 x.2) :
    PT fun a => ∑ i ∈ Finset.range (n a), if p a i then 1 else 0 :=
  PT.sum hn (PT.ite hp (PT.const 1) (PT.const 0)) hn fun a => by
    calc ∑ i ∈ Finset.range (n a), (if p a i then 1 else 0) ≤ ∑ _i ∈ Finset.range (n a), 1 :=
          Finset.sum_le_sum fun _ _ => by split <;> omega
      _ = n a := by simp

/-- Bounded universal quantification. -/
theorem PB.ball {n : α → ℕ} {p : α → ℕ → Prop} (hn : PT n)
    (hp : PB fun x : α × ℕ => p x.1 x.2) : PB fun a => ∀ i < n a, p a i := by
  classical
  refine (PB.eq (PT.count hn hp) hn).congr fun a => ?_
  rw [← Finset.card_filter]
  constructor
  · intro h i hi
    have := (Finset.card_filter_eq_iff (s := Finset.range (n a)) (p := p a)).1 (by simpa using h)
    exact this i (Finset.mem_range.2 hi)
  · intro h
    rw [Finset.filter_true_of_mem fun i hi => h i (Finset.mem_range.1 hi), Finset.card_range]

/-- Bounded existential quantification. -/
theorem PB.bex {n : α → ℕ} {p : α → ℕ → Prop} (hn : PT n)
    (hp : PB fun x : α × ℕ => p x.1 x.2) : PB fun a => ∃ i < n a, p a i :=
  (PB.ball (p := fun a i => ¬ p a i) hn hp.not).not.congr fun a => by push Not; rfl

theorem div_eq_sum (a b : ℕ) :
    a / b = ∑ k ∈ Finset.range a, if 0 < b ∧ (k + 1) * b ≤ a then 1 else 0 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [← Finset.card_filter]
  have : (Finset.range a).filter (fun k => 0 < b ∧ (k + 1) * b ≤ a) = Finset.range (a / b) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, hb, true_and]
    rw [← Nat.le_div_iff_mul_le hb]
    have := Nat.div_le_self a b
    omega
  rw [this, Finset.card_range]

theorem PT.div (hf : PT f) (hg : PT g) : PT fun a => f a / g a := by
  have h := PT.count (p := fun a k => 0 < g a ∧ (k + 1) * g a ≤ f a) hf
    ((PB.lt (PT.const 0) (hg.comp (Mor.fst Mor.id))).and
      (PB.le (((PT.fst_snd Mor.id).add (PT.const 1)).mul (hg.comp (Mor.fst Mor.id)))
        (hf.comp (Mor.fst Mor.id))))
  exact h.congr fun a => (div_eq_sum _ _).symm

theorem PT.mod (hf : PT f) (hg : PT g) : PT fun a => f a % g a :=
  (hf.sub (hg.mul (hf.div hg))).congr fun a => by
    have := Nat.div_add_mod (f a) (g a); omega

/-! ## Automation

`pt` closes goals `PT _` and `PB _` whose bodies are built from the operations above, from
definable functions given as hypotheses, and from functions registered with `macro_rules`. -/

theorem Mor.comp {g : β → γ} {k : α → β} (hg : Mor g) (hk : Mor k) : Mor fun a => g (k a) := by
  obtain ⟨h1, s, hs⟩ := hg
  obtain ⟨h2, r, hr⟩ := hk
  refine ⟨fun a => (h1 _).trans (h2 a), fun j => (s j).subst r, fun a j => ?_⟩
  rw [Tm.eval_subst, funext (hr a), ← h2 a]; exact hs (k a) j

theorem PT.app {b : β → ℕ → ℕ} (hb : PT fun x : β × ℕ => b x.1 x.2) {k : α → β} (hk : Mor k)
    {u : α → ℕ} (hu : PT u) : PT fun a => b (k a) (u a) :=
  PT.comp (f := fun x : β × ℕ => b x.1 x.2) hb (hk.pair hu)

theorem PB.app {b : β → ℕ → Prop} (hb : PB fun x : β × ℕ => b x.1 x.2) {k : α → β} (hk : Mor k)
    {u : α → ℕ} (hu : PT u) : PB fun a => b (k a) (u a) :=
  PB.comp (p := fun x : β × ℕ => b x.1 x.2) hb (hk.pair hu)

syntax "pt_mor" : tactic
macro_rules
  | `(tactic| pt_mor) => `(tactic| with_reducible first
      | exact Mor.id
      | assumption
      | (refine Mor.fst ?_; pt_mor)
      | (refine Mor.comp (by assumption) ?_; pt_mor))

/-- One step of `pt`; new definable functions are added by `macro_rules`. -/
syntax "pt_step" : tactic

macro_rules
  | `(tactic| pt_step) => `(tactic| with_reducible first
      | assumption
      | exact PT.const _
      | (refine PT.fst_snd ?_; pt_mor)
      | (refine PT.len ?_; pt_mor)
      | (refine PB.bit ?hmor ?_; pt_mor)
      | refine PT.add ?_ ?_
      | refine PT.sub ?_ ?_
      | refine PT.mul ?_ ?_
      | refine PT.div ?_ ?_
      | refine PT.mod ?_ ?_
      | refine PT.count (inst := _) ?_ ?_
      | refine PT.ite (inst := _) ?_ ?_ ?_
      | refine PB.ball ?_ ?_
      | refine PB.bex ?_ ?_
      | refine PB.ne ?_ ?_
      | refine PB.not ?_
      | refine PB.and ?_ ?_
      | refine PB.or ?_ ?_
      | refine PB.iff ?_ ?_
      | refine PB.lt ?_ ?_
      | refine PB.le ?_ ?_
      | refine PB.eq ?_ ?_
      | refine PB.imp ?_ ?_
      | (refine PT.comp (by assumption) ?_; pt_mor)
      | (refine PB.comp (by assumption) ?_; pt_mor)
      | (refine PT.app (by assumption) ?_ ?_; pt_mor)
      | (refine PB.app (by assumption) ?_ ?_; pt_mor)
      | pt_mor)

macro "pt" : tactic => `(tactic| repeat' pt_step)

section Test

example {u v : α → ℕ} (hu : PT u) (hv : PT v) :
    PB fun a => ∀ i < u a, ∃ j < v a, i + u a < 3 * j ∧ ¬ (j = 5 → i ≤ 2) := by pt

example {g : α → List Bool} (hg : Mor g) {u : α → ℕ} (hu : PT u) :
    PB fun a => ∀ i < u a, (g a).getD (i + 1) false = true ↔ i / 2 < (g a).length % 7 := by pt

example {b : α → ℕ → Prop} (hb : PB fun x : α × ℕ => b x.1 x.2) {u : α → ℕ} (hu : PT u) :
    PB fun a => ∀ i < u a, ∃ j < i, b a (i + j * u a) := by pt

end Test

end OClearing.Lang
