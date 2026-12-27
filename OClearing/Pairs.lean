import OClearing.Initial

/-!
# Designated pairs of the reduction's board

Slot `A` pairs rows `(3,4), (5,6), …, (3+8n, 4+8n)`; the target rows `(1,2)` pair at every `X`;
inside a block, `X` of a positive occurrence pairs local rows `(4,5)`, `X` and `B` of a negative
occurrence pair `(1,2)`, and `B` pairs `(6,7)`; `Z` pairs the anchor with the upper cap.
-/

namespace OClearing.MCNF

variable (φ : MCNF)

/-- A column `x < 8m` belongs to compartment `x / 8`. -/
theorem mem_openRow_of_lt {x r : ℕ} (hx : x < 8 * φ.m) :
    x ∈ φ.openRow r ↔ ∃ h : x / 8 < φ.clauses.length, x ∈ φ.compOpen φ.clauses[x / 8] (x / 8) r := by
  rw [mem_openRow]
  constructor
  · rintro (⟨k, hk, hc⟩ | ⟨hz, -⟩)
    · have := φ.compOpen_range hc
      have hk' : x / 8 = k := by omega
      subst hk'; exact ⟨hk, hc⟩
    · unfold colZ at hz; omega
  · rintro ⟨hk, hc⟩; exact Or.inl ⟨_, hk, hc⟩

theorem mem_openRow_colZ (r : ℕ) : φ.colZ ∈ φ.openRow r ↔ r = 0 ∨ r = 4 + 8 * φ.n := by
  rw [mem_openRow]
  constructor
  · rintro (⟨k, hk, hc⟩ | ⟨-, hr⟩)
    · have := φ.compOpen_range hc; unfold colZ m at this; omega
    · exact hr
  · intro hr; exact Or.inr ⟨Or.inl rfl, hr⟩

/-- Openings at the `A` column of a compartment. -/
theorem compOpen_A (C : MClause) (k r : ℕ) : 8 * k ∈ φ.compOpen C k r ↔ 3 ≤ r := by
  unfold compOpen extra slot colA colB colX
  split_ifs <;> simp <;> omega

/-- Openings at column `8k+2` (`X` of a positive clause, `B` of a negative one). -/
theorem compOpen_2 (C : MClause) (k r : ℕ) : 8 * k + 2 ∈ φ.compOpen C k r ↔
    (C.pos ∧ (r = 1 ∨ r = 2)) ∨
    (3 ≤ r ∧ r < 3 + 8 * φ.n ∧ (r - 3) / 8 ∈ C.vars ∧
      (if C.pos then (r - 3) % 8 = 4 ∨ (r - 3) % 8 = 5
       else (r - 3) % 8 = 1 ∨ (r - 3) % 8 = 2 ∨ (r - 3) % 8 = 6 ∨ (r - 3) % 8 = 7)) := by
  unfold compOpen extra slot colA colB colX
  by_cases hp : C.pos <;> split_ifs <;> simp_all <;> omega

/-- Openings at column `8k+4` (`X` of a negative clause). -/
theorem compOpen_4 (C : MClause) (k r : ℕ) : 8 * k + 4 ∈ φ.compOpen C k r ↔
    ¬ C.pos ∧ ((r = 1 ∨ r = 2) ∨
      (3 ≤ r ∧ r < 3 + 8 * φ.n ∧ (r - 3) / 8 ∈ C.vars ∧ ((r - 3) % 8 = 1 ∨ (r - 3) % 8 = 2))) := by
  unfold compOpen extra slot colA colB colX
  by_cases hp : C.pos <;> split_ifs
  all_goals simp_all
  omega

theorem compOpen_6 (C : MClause) (k r : ℕ) : 8 * k + 6 ∉ φ.compOpen C k r := by
  intro h; have := φ.compOpen_range h; omega

/-- Pairs of local rows inside a block. -/
def LP (j j' : ℕ) : Prop :=
  (j = 1 ∧ j' = 2) ∨ (j = 2 ∧ j' = 1) ∨ (j = 4 ∧ j' = 5) ∨ (j = 5 ∧ j' = 4) ∨
    (j = 6 ∧ j' = 7) ∨ (j = 7 ∧ j' = 6)

/-- The pairing rule at column `x`. -/
def Rel (x a b : ℕ) : Prop :=
  if x = φ.colZ then (a = 0 ∧ b = 4 + 8 * φ.n) ∨ (a = 4 + 8 * φ.n ∧ b = 0)
  else if x % 8 = 0 then (a % 2 = 1 ∧ b = a + 1) ∨ (b % 2 = 1 ∧ a = b + 1)
  else (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (3 ≤ a ∧ 3 ≤ b ∧ (a - 3) / 8 = (b - 3) / 8 ∧ LP ((a - 3) % 8) ((b - 3) % 8))

/-- The designated pairs. -/
def M (x a b : ℕ) : Prop :=
  Even x ∧ x + 1 < φ.width ∧ a < φ.height ∧ b < φ.height ∧
    x ∈ φ.openRow a ∧ x ∈ φ.openRow b ∧ φ.Rel x a b

theorem Rel.symm {x a b : ℕ} (h : φ.Rel x a b) : φ.Rel x b a := by
  unfold Rel LP at *; split_ifs at h ⊢
  · omega
  · omega
  · rcases h with h | h | ⟨ha, hb, hv, hl⟩
    · omega
    · omega
    · right; right; refine ⟨hb, ha, hv.symm, by omega⟩

theorem Rel.unique {x a b c : ℕ} (h1 : φ.Rel x a b) (h2 : φ.Rel x a c) : b = c := by
  unfold Rel at *; split_ifs at h1 h2
  · omega
  · omega
  · rcases h1 with h1 | h1 | ⟨ha, hb, hv, hl⟩ <;> rcases h2 with h2 | h2 | ⟨ha', hc, hv', hl'⟩
    all_goals try omega
    unfold LP at hl hl'
    rcases hl with hl | hl | hl | hl | hl | hl <;> rcases hl' with hl' | hl' | hl' | hl' | hl' | hl' <;>
      omega

theorem Rel.ne {x a b : ℕ} (h : φ.Rel x a b) : a ≠ b := by
  unfold Rel LP at *; split_ifs at h
  · omega
  · omega
  · rcases h with h | h | ⟨ha, hb, hv, hl⟩
    · omega
    · omega
    · rintro rfl; omega

theorem notin_ini_iff {x r : ℕ} (hx : x < φ.width) : x ∉ φ.ini r ↔ x ∈ φ.openRow r := by
  simp [ini, hx]

theorem height_eq : φ.height = 5 + 8 * φ.n := by unfold height; ring
theorem width_eq : φ.width = 8 * φ.m + 3 := rfl

theorem M.shape {x a b : ℕ} (h : φ.M x a b) :
    (b = a + 1 ∨ a = b + 1) ∨ (∀ c < φ.height, x ∉ φ.ini c → c = a ∨ c = b) := by
  obtain ⟨-, hxW, -, -, -, -, hR⟩ := h
  by_cases hz : x = φ.colZ
  · right; intro c _ hc
    rw [φ.notin_ini_iff (by omega), hz, mem_openRow_colZ] at hc
    unfold Rel at hR; simp only [hz, ite_true] at hR; omega
  · left; unfold Rel at hR; simp only [hz, ite_false] at hR
    split_ifs at hR
    · omega
    · rcases hR with hR | hR | ⟨ha, hb, hv, hl⟩
      · omega
      · omega
      · unfold LP at hl; omega

/-- The partner of a local row. -/
def partner (j : ℕ) : ℕ :=
  if j = 1 then 2 else if j = 2 then 1 else if j = 4 then 5 else if j = 5 then 4
  else if j = 6 then 7 else 6

theorem block_partner {a : ℕ} (ha : 3 ≤ a) (hn : a < 3 + 8 * φ.n)
    (hj : (a - 3) % 8 = 1 ∨ (a - 3) % 8 = 2 ∨ (a - 3) % 8 = 4 ∨ (a - 3) % 8 = 5 ∨
      (a - 3) % 8 = 6 ∨ (a - 3) % 8 = 7) :
    let b := 3 + 8 * ((a - 3) / 8) + partner ((a - 3) % 8)
    3 ≤ b ∧ b < 3 + 8 * φ.n ∧ (b - 3) / 8 = (a - 3) / 8 ∧ (b - 3) % 8 = partner ((a - 3) % 8) ∧
      LP ((a - 3) % 8) ((b - 3) % 8) := by
  intro b
  have hpv : (partner ((a - 3) % 8) = 2 ∧ (a - 3) % 8 = 1) ∨ (partner ((a - 3) % 8) = 1 ∧ (a - 3) % 8 = 2) ∨
      (partner ((a - 3) % 8) = 5 ∧ (a - 3) % 8 = 4) ∨ (partner ((a - 3) % 8) = 4 ∧ (a - 3) % 8 = 5) ∨
      (partner ((a - 3) % 8) = 7 ∧ (a - 3) % 8 = 6) ∨ (partner ((a - 3) % 8) = 6 ∧ (a - 3) % 8 = 7) := by
    unfold partner; rcases hj with hj | hj | hj | hj | hj | hj <;> simp [hj]
  unfold LP
  have hb : b = 3 + 8 * ((a - 3) / 8) + partner ((a - 3) % 8) := rfl
  clear_value b
  rcases hpv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1] at hb ⊢ <;> omega

theorem partner_pos {j : ℕ} (h : j = 4 ∨ j = 5) : partner j = 4 ∨ partner j = 5 := by
  unfold partner; rcases h with rfl | rfl <;> simp
theorem partner_negB {j : ℕ} (h : j = 1 ∨ j = 2 ∨ j = 6 ∨ j = 7) :
    partner j = 1 ∨ partner j = 2 ∨ partner j = 6 ∨ partner j = 7 := by
  unfold partner; rcases h with rfl | rfl | rfl | rfl <;> simp
theorem partner_negX {j : ℕ} (h : j = 1 ∨ j = 2) : partner j = 1 ∨ partner j = 2 := by
  unfold partner; rcases h with rfl | rfl <;> simp

theorem exists_mate {x a : ℕ} (hx : Even x) (hxW : x + 1 < φ.width) (ha : a < φ.height)
    (hxa : x ∉ φ.ini a) : ∃ b, φ.M x a b := by
  have hxo : x ∈ φ.openRow a := (φ.notin_ini_iff (by omega)).mp hxa
  have hW := φ.width_eq; have hH := φ.height_eq
  by_cases hz : x = φ.colZ
  · have ha' := (φ.mem_openRow_colZ a).mp (hz ▸ hxo)
    refine ⟨if a = 0 then 4 + 8 * φ.n else 0, hx, hxW, ha, by split_ifs <;> omega, hxo, ?_, ?_⟩
    · rw [hz, mem_openRow_colZ]; split_ifs <;> simp
    · unfold Rel; simp only [hz, ite_true]; split_ifs <;> omega
  have hx8 : x < 8 * φ.m := by
    have : x ≠ 8 * φ.m := hz; obtain ⟨j, hj⟩ := hx; omega
  obtain ⟨hk, hc⟩ := (φ.mem_openRow_of_lt hx8).mp hxo
  have hopen : ∀ b, x ∈ φ.compOpen φ.clauses[x / 8] (x / 8) b → x ∈ φ.openRow b :=
    fun b h => (φ.mem_openRow_of_lt hx8).mpr ⟨hk, h⟩
  have hxk : x = 8 * (x / 8) + x % 8 := (Nat.div_add_mod x 8).symm
  generalize φ.clauses[x / 8] = C at hc hopen
  generalize x / 8 = k at hc hopen hxk
  have hmod : x % 8 = 0 ∨ x % 8 = 2 ∨ x % 8 = 4 ∨ x % 8 = 6 := by obtain ⟨j, hj⟩ := hx; omega
  have hRel : ∀ b, (x % 8 = 0 → (a % 2 = 1 ∧ b = a + 1) ∨ (b % 2 = 1 ∧ a = b + 1)) →
      (x % 8 ≠ 0 → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
        (3 ≤ a ∧ 3 ≤ b ∧ (a - 3) / 8 = (b - 3) / 8 ∧ LP ((a - 3) % 8) ((b - 3) % 8))) →
      φ.Rel x a b := by
    intro b h0 h1; unfold Rel; simp only [hz, ite_false]
    split_ifs with h
    · exact h0 h
    · exact h1 h
  rcases hmod with h0 | h2 | h4 | h6
  · rw [hxk, h0, add_zero, compOpen_A] at hc
    refine ⟨if a % 2 = 1 then a + 1 else a - 1, hx, hxW, ha, by split_ifs <;> omega, hxo,
      hopen _ (by rw [hxk, h0, add_zero, compOpen_A]; split_ifs <;> omega), hRel _ ?_ (by omega)⟩
    intro; split_ifs <;> omega
  · rw [hxk, h2, compOpen_2] at hc
    rcases hc with ⟨hp, h12⟩ | ⟨h3, hn, hv, hj⟩
    · refine ⟨3 - a, hx, hxW, ha, by omega, hxo,
        hopen _ (by rw [hxk, h2, compOpen_2]; left; exact ⟨hp, by omega⟩), hRel _ (by omega) ?_⟩
      intro; omega
    · have hj' : (a - 3) % 8 = 1 ∨ (a - 3) % 8 = 2 ∨ (a - 3) % 8 = 4 ∨ (a - 3) % 8 = 5 ∨
          (a - 3) % 8 = 6 ∨ (a - 3) % 8 = 7 := by split_ifs at hj <;> omega
      obtain ⟨hb3, hbn, hbv, hbj, hLP⟩ := φ.block_partner h3 hn hj'
      refine ⟨_, hx, hxW, ha, by omega, hxo, hopen _ ?_, hRel _ (by omega)
        (fun _ => Or.inr (Or.inr ⟨h3, hb3, hbv.symm, hLP⟩))⟩
      rw [hxk, h2, compOpen_2]; right
      refine ⟨hb3, hbn, by rw [hbv]; exact hv, ?_⟩
      rw [hbj]; split_ifs at hj ⊢
      · exact partner_pos hj
      · exact partner_negB hj
  · rw [hxk, h4, compOpen_4] at hc
    obtain ⟨hp, hc⟩ := hc
    rcases hc with h12 | ⟨h3, hn, hv, hj⟩
    · refine ⟨3 - a, hx, hxW, ha, by omega, hxo,
        hopen _ (by rw [hxk, h4, compOpen_4]; exact ⟨hp, Or.inl (by omega)⟩), hRel _ (by omega) ?_⟩
      intro; omega
    · obtain ⟨hb3, hbn, hbv, hbj, hLP⟩ := φ.block_partner h3 hn (by omega)
      refine ⟨_, hx, hxW, ha, by omega, hxo, hopen _ ?_, hRel _ (by omega)
        (fun _ => Or.inr (Or.inr ⟨h3, hb3, hbv.symm, hLP⟩))⟩
      rw [hxk, h4, compOpen_4]
      exact ⟨hp, Or.inr ⟨hb3, hbn, by rw [hbv]; exact hv, by rw [hbj]; exact partner_negX hj⟩⟩
  · rw [hxk, h6] at hc; exact absurd hc (φ.compOpen_6 _ _ _)

theorem pairStructure : LBoard.PairStructure φ.ini φ.height φ.width φ.M where
  even := fun _ _ _ h => h.1
  exists_mate := fun _ _ hx hxW ha hxa => φ.exists_mate hx hxW ha hxa
  symm := fun _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h4, h3, h6, h5, Rel.symm φ h7⟩
  unique := fun _ _ _ _ h1 h2 => Rel.unique φ h1.2.2.2.2.2.2 h2.2.2.2.2.2.2
  ne := fun _ _ _ h => Rel.ne φ h.2.2.2.2.2.2
  shape := fun _ _ _ h => M.shape φ h

theorem lboard_openAt {x r : ℕ} (hx : x < φ.width) (hr : r < φ.height) (ho : x ∈ φ.openRow r) :
    φ.lboard.OpenAt x r :=
  ⟨hx, (some r, φ.ini r), φ.mem_lboard.mpr ⟨r, hr, rfl⟩, rfl, (φ.notin_ini_iff hx).mpr ho⟩

theorem lboard_pi : LBoard.PI φ.M φ.lboard := by
  intro x a b ⟨_, hxW, ha, hb, hxa, hxb, _⟩
  exact ⟨fun _ => φ.lboard_openAt (by omega) hb hxb, fun _ => φ.lboard_openAt (by omega) ha hxa⟩

/-- All invariants hold on the initial board. -/
theorem lboard_playInv (hm : 0 < φ.m) : φ.lboard.PlayInv φ.ini φ.height φ.M where
  odd := φ.odd_width
  inv := φ.lboard_inv
  g0 := φ.lboard_g0 hm
  paired := φ.lboard_paired
  ordered := φ.lboard_ordered
  grows := φ.lboard_grows
  pi := φ.lboard_pi
  pairs := φ.pairStructure

end OClearing.MCNF
