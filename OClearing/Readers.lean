import OClearing.Trace
import OClearing.Funnel
import OClearing.Pairs

/-!
# The order readers

At the lock hitting a clause's target, the first surviving row above the targets determines
a variable of the clause and the order in which two rows of its block clear.
-/

namespace OClearing.LBoard

variable {L : LBoard}

theorem Ordered.labelled_below (hO : L.Ordered) {i j : ℕ} (hij : i ≤ j) (hj : j < L.rows.length)
    {c : ℕ} (hc : (L.rows[j]).1 = some c) : ∃ d, (L.rows[i]'(by omega)).1 = some d ∧ d ≤ c := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · exact ⟨c, hc, le_rfl⟩
  · unfold Ordered at hO; rw [List.pairwise_iff_getElem] at hO
    have := hO i j (by simpa using (by omega : i < L.rows.length)) (by simpa using hj) h
    simp only [List.getElem_map] at this
    obtain ⟨d, hd, hlt⟩ := this c hc
    exact ⟨d, hd, hlt.le⟩

theorem Ordered.index_le_label (hO : L.Ordered) {j : ℕ} (hj : j < L.rows.length) {c : ℕ}
    (hc : (L.rows[j]).1 = some c) : j ≤ c := by
  induction j generalizing c with
  | zero => omega
  | succ j ih =>
    obtain ⟨d, hd, -⟩ := hO.labelled_below (Nat.le_succ j) hj hc
    have := ih (by omega) hd
    have hlt := hO.lt_of_adj hj hd hc
    omega

theorem Ordered.succ_above (hO : L.Ordered) {y : ℕ} (hy : y < L.rows.length) {c : ℕ}
    (hc : (L.rows[y]).1 = some c) {e} (he : e ∈ L.rows) (hl : e.1 = some (c + 1)) :
    ∃ h : y + 1 < L.rows.length, L.rows[y + 1] = e := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  unfold Ordered at hO
  have hO' := hO
  rw [List.pairwise_iff_getElem] at hO
  have hyj : y < j := by
    by_contra h
    rcases Nat.lt_or_ge j y with h' | h'
    · have := hO j y (by simpa using hj) (by simpa using hy) h'
      simp only [List.getElem_map] at this
      obtain ⟨x, hx, hlt⟩ := this c hc; rw [hl] at hx; cases hx; omega
    · have : j = y := by omega
      subst this; rw [hc] at hl; cases hl
  refine ⟨by omega, ?_⟩
  by_contra hne
  have hj1 : y + 1 < j := by
    rcases Nat.lt_or_ge (y + 1) j with h | h
    · exact h
    · exact absurd (by congr 1; omega) hne
  have h1 := hO (y + 1) j (by simpa using (by omega : y + 1 < L.rows.length)) (by simpa using hj) hj1
  simp only [List.getElem_map] at h1
  obtain ⟨d, hd, hdc⟩ := h1 (c + 1) hl
  have h2 := hO y (y + 1) (by simpa using hy) (by simpa using (by omega : y + 1 < L.rows.length))
    (by omega)
  simp only [List.getElem_map] at h2
  obtain ⟨d', hd', hdc'⟩ := h2 d hd
  rw [hc] at hd'; cases hd'; omega

theorem placeAll_W (L : LBoard) (ps) : (L.placeAll ps).W = L.W := by
  induction ps generalizing L with
  | nil => rfl
  | cons p ps ih => exact ih (L.place p)

theorem placeAll_H (L : LBoard) (ps) : (L.placeAll ps).H = L.H := by
  induction ps generalizing L with
  | nil => rfl
  | cons p ps ih => exact ih (L.place p)

end OClearing.LBoard

namespace OClearing.MCNF

open LBoard

variable (φ : MCNF) {L : LBoard}

/-- An empty cell of a labelled row was open initially. -/
theorem open_of_not_filled (hI : L.PlayInv φ.ini φ.height φ.M) (_hW : L.W = φ.width)
    {j : ℕ} (hj : j < L.rows.length) {c : ℕ} (hc : (L.rows[j]).1 = some c) {q : ℕ}
    (hq : q < φ.width) (hnf : ¬ L.toBoard.filled q j) : q ∈ φ.openRow c := by
  rw [← φ.notin_ini_iff hq]
  intro hm
  exact hnf ((L.filled_iff _ _).mpr ⟨hj, (hI.grows _ (List.getElem_mem hj) c hc).2 hm⟩)

/-- Wall columns are never open. -/
theorem wall_not_open {q r : ℕ} (hq : q < 8 * φ.m) (h8 : q % 8 = 6 ∨ q % 8 = 7) :
    q ∉ φ.openRow r := by
  intro h
  obtain ⟨_, hc⟩ := (φ.mem_openRow_of_lt hq).mp h
  have := φ.compOpen_range hc
  omega

/-- A free position only covers cells open initially in the two rows. -/
theorem open_of_free (hI : L.PlayInv φ.ini φ.height φ.M) (hW : L.W = φ.width) {x y : ℕ}
    (hf : L.toBoard.Free (x, y)) {jj : ℕ} (hjj : jj < 2) (hj : y + jj < L.rows.length) {c : ℕ}
    (hc : (L.rows[y + jj]).1 = some c) {ii : ℕ} (hii : ii < 2) : x + ii ∈ φ.openRow c := by
  have hxW : x + 1 < φ.width := hW ▸ hf.1
  exact φ.open_of_not_filled hI hW hj hc (by omega) (hf.2.2 ii hii jj hjj)

theorem filled_of_wall (hI : L.PlayInv φ.ini φ.height φ.M) {j : ℕ} (hj : j < L.rows.length)
    {c : ℕ} (hc : (L.rows[j]).1 = some c) {q : ℕ} (hq : q < 8 * φ.m) (h8 : q % 8 = 6 ∨ q % 8 = 7) :
    L.toBoard.filled q j := by
  refine (L.filled_iff _ _).mpr ⟨hj, (hI.grows _ (List.getElem_mem hj) c hc).2 ?_⟩
  simp only [ini, Finset.mem_sdiff, Finset.mem_range]
  exact ⟨by rw [width_eq]; omega, φ.wall_not_open hq h8⟩

/-- **Funnel in a compartment.** If the piece reaches a position of compartment `k` at a level
`≤ Lv`, and row `Lv + 1` is an original row, then it passed down through level `Lv` inside the
compartment. -/
theorem comp_funnel (hI : L.PlayInv φ.ini φ.height φ.M) (hH : L.H = φ.height) {k : ℕ}
    (hk : k < φ.m) {Lv : ℕ} (hLv : Lv + 1 < L.rows.length) {c : ℕ}
    (hc : (L.rows[Lv + 1]).1 = some c) {p : ℕ × ℕ} (hp : L.toBoard.Reach p) (hpy : p.2 ≤ Lv)
    (hpx : 8 * k ≤ p.1 ∧ p.1 ≤ 8 * k + 4) :
    ∃ x, 8 * k ≤ x ∧ x ≤ 8 * k + 4 ∧ L.toBoard.Free (x, Lv) ∧ L.toBoard.Free (x, Lv + 1) := by
  have hcH := (hI.grows _ (List.getElem_mem hLv) c hc).1
  have hidx := hI.ordered.index_le_label hLv hc
  have hlab : ∀ y (hy : y ≤ Lv), ∃ d, (L.rows[y]'(by omega)).1 = some d := fun y hy => by
    obtain ⟨d, hd, -⟩ := hI.ordered.labelled_below (by omega : y ≤ Lv + 1) hLv hc
    exact ⟨d, hd⟩
  refine Board.funnel (a := 8 * k) (c := 8 * k + 4) (L := Lv) (by show Lv < L.H; omega)
    ?_ ?_ hp hpy hpx
  · intro y hy hk1 hfree
    obtain ⟨d, hd⟩ := hlab y hy
    have := hfree.2.2 0 (by norm_num) 0 (by norm_num)
    simp only [Nat.add_zero] at this
    exact this (φ.filled_of_wall hI (by omega) hd (by omega) (by omega))
  · intro y hy hfree
    obtain ⟨d, hd⟩ := hlab y hy
    have := hfree.2.2 1 (by norm_num) 0 (by norm_num)
    simp only [Nat.add_zero] at this
    exact this (φ.filled_of_wall hI (by omega) hd (by omega) (by omega))

theorem col_open_iff {k : ℕ} (hk : k < φ.clauses.length) {o r : ℕ} (ho : o < 8) :
    8 * k + o ∈ φ.openRow r ↔ 8 * k + o ∈ φ.compOpen φ.clauses[k] k r := by
  have hkm : 8 * k + o < 8 * φ.m := by unfold m; omega
  have hdiv : (8 * k + o) / 8 = k := by omega
  rw [φ.mem_openRow_of_lt hkm]
  constructor
  · rintro ⟨h, hc⟩; simp only [hdiv] at hc; exact hc
  · intro hc; exact ⟨by rw [hdiv]; exact hk, by simp only [hdiv]; exact hc⟩

theorem label_lt_index_lt {L : LBoard} (hO : L.Ordered) {i j : ℕ} (hi : i < L.rows.length)
    (hj : j < L.rows.length) {a c : ℕ} (ha : (L.rows[i]).1 = some a) (hc : (L.rows[j]).1 = some c)
    (hac : a < c) : i < j := by
  by_contra h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h) with rfl | h'
  · rw [ha] at hc; cases hc; omega
  · unfold Ordered at hO; rw [List.pairwise_iff_getElem] at hO
    have := hO j i (by simpa using hj) (by simpa using hi) h'
    simp only [List.getElem_map] at this
    obtain ⟨x, hx, hlt⟩ := this a ha; rw [hc] at hx; cases hx; omega

/-- The row above the targets, while the cap survives. -/
theorem row_above {L : LBoard} (hI : L.PlayInv φ.ini φ.height φ.M) {y : ℕ}
    (hy : y < L.rows.length) {b : ℕ} (hb : (L.rows[y]).1 = some b) (hb4 : b < 4 + 8 * φ.n)
    (hcap : L.Alive (4 + 8 * φ.n)) :
    ∃ h : y + 1 < L.rows.length, ∃ r, (L.rows[y + 1]).1 = some r ∧ b < r := by
  obtain ⟨e, he, hl⟩ := hcap
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hyj := label_lt_index_lt hI.ordered hy hj hb hl hb4
  obtain ⟨r, hr, -⟩ := hI.ordered.labelled_below (by omega : y + 1 ≤ j) hj hl
  exact ⟨by omega, r, hr, hI.ordered.lt_of_adj (by omega) hb hr⟩

theorem notin_of_free_row {L : LBoard} {x y : ℕ} (hf : L.toBoard.Free (x, y)) {jj : ℕ}
    (hjj : jj < 2) (hj : y + jj < L.rows.length) {ii : ℕ} (hii : ii < 2) :
    x + ii ∉ (L.rows[y + jj]).2 := fun hm =>
  hf.2.2 ii hii jj hjj ((L.filled_iff _ _).mpr ⟨hj, hm⟩)

/-- The mate of an open cell is open, hence its row survives. -/
theorem mate_alive {L : LBoard} (hI : L.PlayInv φ.ini φ.height φ.M) (hW : L.W = φ.width)
    {x r r' : ℕ} (hM : φ.M x r r') {j : ℕ} (hj : j < L.rows.length) (hr : (L.rows[j]).1 = some r)
    (hx : x ∉ (L.rows[j]).2) : L.Alive r' := by
  have hxW : x < L.W := by rw [hW]; have := hM.2.1; omega
  obtain ⟨-, e, he, hl, -⟩ := (hI.pi x r r' hM).mp ⟨hxW, _, List.getElem_mem hj, hr, hx⟩
  exact ⟨e, he, hl⟩

/-- **Positive reader.** At the lock hitting the target of a positive clause, some variable `v`
of the clause has row 2 of its block cleared while row 5 survives. -/
theorem reader_pos {L : LBoard} (hI : L.PlayInv φ.ini φ.height φ.M) (hW : L.W = φ.width)
    (hH : L.H = φ.height) {p : ℕ × ℕ} (hlock : L.toBoard.Lock p) (hy : p.2 + 1 < L.rows.length)
    (h1 : (L.rows[p.2]).1 = some 1) (h2 : (L.rows[p.2 + 1]).1 = some 2) {k : ℕ}
    (hk : k < φ.clauses.length) (hpos : (φ.clauses[k]).pos = true) (hx : p.1 = 8 * k + 2)
    (hcap : L.Alive (4 + 8 * φ.n)) :
    ∃ v ∈ (φ.clauses[k]).vars, ¬ L.Alive (3 + 8 * v + 2) ∧ L.Alive (3 + 8 * v + 5) := by
  obtain ⟨hy2, r, hr, h2r⟩ := φ.row_above hI hy h2 (by omega) hcap
  have hkm : k < φ.m := hk
  obtain ⟨x', hx1, hx2, hf0, hf1⟩ := φ.comp_funnel hI hH hkm hy h2 hlock.1 le_rfl (by omega)
  have hy0 : p.2 + 0 < L.rows.length := by omega
  have h1' : (L.rows[p.2 + 0]).1 = some 1 := by simpa using h1
  have hopen1 : ∀ ii < 2, x' + ii ∈ φ.openRow 1 := fun ii hii =>
    φ.open_of_free hI hW hf0 (by norm_num) hy0 h1' hii
  -- the even cell under the piece in the target row must be `X = 8k+2`
  obtain ⟨d, rfl⟩ : ∃ d, x' = 8 * k + d := ⟨x' - 8 * k, by omega⟩
  have hd : d = 1 ∨ d = 2 := by
    have hA : 8 * k + 0 ∉ φ.openRow 1 := by
      intro h; rw [φ.col_open_iff hk (by norm_num), add_zero, compOpen_A] at h; omega
    have h4 : 8 * k + 4 ∉ φ.openRow 1 := by
      intro h; rw [φ.col_open_iff hk (by norm_num), compOpen_4] at h; simp [hpos] at h
    have : d ≤ 4 := by omega
    interval_cases d
    · exact absurd (by simpa using hopen1 0 (by norm_num)) hA
    · left; rfl
    · right; rfl
    · exact absurd (by simpa using hopen1 1 (by norm_num)) h4
    · exact absurd (by simpa using hopen1 0 (by norm_num)) h4
  -- so cell `8k+2` of the row above is open
  have hii : ∃ ii < 2, 8 * k + d + ii = 8 * k + 2 := by
    rcases hd with rfl | rfl
    · exact ⟨1, by norm_num, by ring⟩
    · exact ⟨0, by norm_num, by ring⟩
  obtain ⟨ii, hii2, hiieq⟩ := hii
  have hyr : p.2 + 1 + 1 < L.rows.length := hy2
  have hnot : 8 * k + 2 ∉ (L.rows[p.2 + 1 + 1]).2 := hiieq ▸ notin_of_free_row hf1 (jj := 1) (by norm_num) hyr hii2
  have hor : 8 * k + 2 ∈ φ.openRow r :=
    hiieq ▸ φ.open_of_free hI hW hf1 (jj := 1) (by norm_num) hyr hr hii2
  rw [φ.col_open_iff hk (by norm_num), compOpen_2] at hor
  simp only [hpos, true_and, ite_true] at hor
  rcases hor with h12 | ⟨h3, hn, hv, hj⟩
  · omega
  -- the mate of row `r` at `X`
  have hrH := (hI.grows _ (List.getElem_mem hyr) r hr).1
  have hxW : 8 * k + 2 + 1 < φ.width := by rw [width_eq]; unfold m; omega
  obtain ⟨r', hM⟩ := φ.exists_mate (x := 8 * k + 2) ⟨4 * k + 1, by ring⟩ hxW hrH
    ((φ.notin_ini_iff (by omega)).mpr ((φ.col_open_iff hk (by norm_num)).mpr
      (by rw [compOpen_2]; right; simp only [hpos, ite_true]; exact ⟨h3, hn, hv, hj⟩)))
  have hR := hM.2.2.2.2.2.2
  unfold Rel at hR
  have hz : 8 * k + 2 ≠ φ.colZ := by unfold colZ m at *; omega
  simp only [hz, ite_false, show (8 * k + 2) % 8 ≠ 0 by omega] at hR
  rcases hR with hR | hR | ⟨-, hr'3, hblk, hLP⟩
  · omega
  · omega
  have halive := φ.mate_alive hI hW hM hyr hr hnot
  unfold LP at hLP
  rcases hj with hj | hj
  · -- `r` is local row 4: row 2 of the block is gone, row 5 survives
    refine ⟨(r - 3) / 8, hv, ?_, ?_⟩
    · rintro ⟨e, he, hl⟩
      rcases hI.ordered.no_between hyr h2 hr he hl with h | h <;> omega
    · have : r' = 3 + 8 * ((r - 3) / 8) + 5 := by omega
      rw [← this]; exact halive
  · -- `r` is local row 5: its mate, local row 4, would survive between the targets and `r`
    exfalso
    obtain ⟨e, he, hl⟩ := halive
    rcases hI.ordered.no_between hyr h2 hr he hl with h | h <;> omega

/-- **Negative reader.** At the lock hitting the target of a negative clause, some variable `v`
of the clause has row 5 of its block cleared while row 2 survives. -/
theorem reader_neg {L : LBoard} (hI : L.PlayInv φ.ini φ.height φ.M) (hW : L.W = φ.width)
    (hH : L.H = φ.height) {p : ℕ × ℕ} (hlock : L.toBoard.Lock p) (hy : p.2 + 1 < L.rows.length)
    (h1 : (L.rows[p.2]).1 = some 1) (h2 : (L.rows[p.2 + 1]).1 = some 2) {k : ℕ}
    (hk : k < φ.clauses.length) (hneg : (φ.clauses[k]).pos = false) (hx : p.1 = 8 * k + 4)
    (hcap : L.Alive (4 + 8 * φ.n)) :
    ∃ v ∈ (φ.clauses[k]).vars, L.Alive (3 + 8 * v + 2) ∧ ¬ L.Alive (3 + 8 * v + 5) := by
  obtain ⟨hy2, r, hr, h2r⟩ := φ.row_above hI hy h2 (by omega) hcap
  have hkm : k < φ.m := hk
  obtain ⟨x', hx1, hx2, hf0, hf1⟩ := φ.comp_funnel hI hH hkm hy h2 hlock.1 le_rfl (by omega)
  have hy0 : p.2 + 0 < L.rows.length := by omega
  have h1' : (L.rows[p.2 + 0]).1 = some 1 := by simpa using h1
  have hopen1 : ∀ ii < 2, x' + ii ∈ φ.openRow 1 := fun ii hii =>
    φ.open_of_free hI hW hf0 (by norm_num) hy0 h1' hii
  obtain ⟨d, rfl⟩ : ∃ d, x' = 8 * k + d := ⟨x' - 8 * k, by omega⟩
  have hd : d = 3 ∨ d = 4 := by
    have hA : 8 * k + 0 ∉ φ.openRow 1 := by
      intro h; rw [φ.col_open_iff hk (by norm_num), add_zero, compOpen_A] at h; omega
    have hB : 8 * k + 2 ∉ φ.openRow 1 := by
      intro h; rw [φ.col_open_iff hk (by norm_num), compOpen_2] at h; simp [hneg] at h
    have : d ≤ 4 := by omega
    interval_cases d
    · exact absurd (by simpa using hopen1 0 (by norm_num)) hA
    · exact absurd (by simpa using hopen1 1 (by norm_num)) hB
    · exact absurd (by simpa using hopen1 0 (by norm_num)) hB
    · left; rfl
    · right; rfl
  have hii : ∃ ii < 2, 8 * k + d + ii = 8 * k + 4 := by
    rcases hd with rfl | rfl
    · exact ⟨1, by norm_num, by ring⟩
    · exact ⟨0, by norm_num, by ring⟩
  obtain ⟨ii, hii2, hiieq⟩ := hii
  have hyr : p.2 + 1 + 1 < L.rows.length := hy2
  have hnot : 8 * k + 4 ∉ (L.rows[p.2 + 1 + 1]).2 :=
    hiieq ▸ notin_of_free_row hf1 (jj := 1) (by norm_num) hyr hii2
  have hor : 8 * k + 4 ∈ φ.openRow r :=
    hiieq ▸ φ.open_of_free hI hW hf1 (jj := 1) (by norm_num) hyr hr hii2
  rw [φ.col_open_iff hk (by norm_num), compOpen_4] at hor
  obtain ⟨-, hor⟩ := hor
  rcases hor with h12 | ⟨h3, hn, hv, hj⟩
  · omega
  have hrH := (hI.grows _ (List.getElem_mem hyr) r hr).1
  have hxW : 8 * k + 4 + 1 < φ.width := by rw [width_eq]; unfold m; omega
  obtain ⟨r', hM⟩ := φ.exists_mate (x := 8 * k + 4) ⟨4 * k + 2, by ring⟩ hxW hrH
    ((φ.notin_ini_iff (by omega)).mpr ((φ.col_open_iff hk (by norm_num)).mpr
      (by rw [compOpen_4]; exact ⟨by simp [hneg], Or.inr ⟨h3, hn, hv, hj⟩⟩)))
  have hR := hM.2.2.2.2.2.2
  unfold Rel at hR
  have hz : 8 * k + 4 ≠ φ.colZ := by unfold colZ m at *; omega
  simp only [hz, ite_false, show (8 * k + 4) % 8 ≠ 0 by omega] at hR
  rcases hR with hR | hR | ⟨-, hr'3, hblk, hLP⟩
  · omega
  · omega
  have halive := φ.mate_alive hI hW hM hyr hr hnot
  unfold LP at hLP
  rcases hj with hj | hj
  swap
  · -- `r` is local row 2: its mate, local row 1, would survive between the targets and `r`
    exfalso
    obtain ⟨e, he, hl⟩ := halive
    rcases hI.ordered.no_between hyr h2 hr he hl with h | h <;> omega
  -- `r` is local row 1; its mate `r + 1` (local row 2) survives directly above it
  have hr' : r' = r + 1 := by omega
  subst hr'
  obtain ⟨e2, he2, hl2⟩ := halive
  obtain ⟨hy3, hrow3⟩ := hI.ordered.succ_above hyr hr he2 hl2
  have hr3 : (L.rows[p.2 + 1 + 1 + 1]).1 = some (r + 1) := by rw [hrow3]; exact hl2
  obtain ⟨hy4, s, hs, hrs⟩ := φ.row_above hI hy3 hr3 (by omega) hcap
  -- second funnel, at the level of local rows 1 and 2
  obtain ⟨x'', hx''1, hx''2, hg0, hg1⟩ :=
    φ.comp_funnel hI hH hkm hy3 hr3 hlock.1 (by omega) (by omega)
  -- slot `A` of row `r` is filled: its mate (local row 0) is gone
  have hA0 : 8 * k ∈ (L.rows[p.2 + 1 + 1]).2 := by
    by_contra hA
    have hxAW : 8 * k + 1 < φ.width := by rw [width_eq]; unfold m; omega
    obtain ⟨ra, hMa⟩ := φ.exists_mate (x := 8 * k) ⟨4 * k, by ring⟩ hxAW hrH
      ((φ.notin_ini_iff (by omega)).mpr ((φ.col_open_iff (o := 0) hk (by norm_num)).mpr
        (by rw [add_zero, compOpen_A]; exact h3)))
    have hRa := hMa.2.2.2.2.2.2
    unfold Rel at hRa
    have hza : 8 * k ≠ φ.colZ := by unfold colZ m at *; omega
    simp only [hza, ite_false, show (8 * k) % 8 = 0 by omega, ite_true] at hRa
    obtain ⟨e0, he0, hl0⟩ := φ.mate_alive hI hW hMa hyr hr hA
    rcases hI.ordered.no_between hyr h2 hr he0 hl0 with h | h <;> omega
  have hA1 : 8 * k + 1 ∈ (L.rows[p.2 + 1 + 1]).2 :=
    (hI.paired _ (List.getElem_mem hyr) (by rw [hr]; simp) (8 * k) ⟨4 * k, by ring⟩
      (by rw [hW, width_eq]; unfold m; omega)).mp hA0
  obtain ⟨e, rfl⟩ : ∃ e, x'' = 8 * k + e := ⟨x'' - 8 * k, by omega⟩
  have hE2 : 2 ≤ e := by
    by_contra hlt
    have h0 := notin_of_free_row hg0 (jj := 0) (by norm_num) (by simpa using hyr) (ii := 0) (by norm_num)
    have h1 := notin_of_free_row hg0 (jj := 0) (by norm_num) (by simpa using hyr) (ii := 1) (by norm_num)
    simp only [Nat.add_zero] at h0 h1
    interval_cases e
    · exact h0 (by simpa using hA0)
    · exact h0 (by simpa using hA1)
  -- an even cell of `B` or `X` is open in row `s`
  have hEven : ∃ c, (c = 8 * k + 2 ∨ c = 8 * k + 4) ∧ c ∈ φ.openRow s := by
    have hs' : (L.rows[p.2 + 1 + 1 + 1 + 1]).1 = some s := hs
    have hop := fun ii (hii : ii < 2) => φ.open_of_free hI hW hg1 (jj := 1) (by norm_num) hy4 hs' hii
    have : e ≤ 4 := by omega
    interval_cases e
    · exact ⟨_, Or.inl rfl, by simpa using hop 0 (by norm_num)⟩
    · exact ⟨_, Or.inr rfl, by simpa using hop 1 (by norm_num)⟩
    · exact ⟨_, Or.inr rfl, by simpa using hop 0 (by norm_num)⟩
  obtain ⟨c, hc, hcs⟩ := hEven
  -- so `s` is not one of the local rows 3, 4, 5 of the block, and local row 5 is gone
  have hsH := (hI.grows _ (List.getElem_mem hy4) s hs).1
  have hsblk : ¬ (3 + 8 * ((r - 3) / 8) + 3 ≤ s ∧ s ≤ 3 + 8 * ((r - 3) / 8) + 5) := by
    rintro ⟨hs1, hs2⟩
    rcases hc with rfl | rfl
    · rw [φ.col_open_iff hk (by norm_num), compOpen_2] at hcs
      simp only [hneg] at hcs; simp at hcs; omega
    · rw [φ.col_open_iff hk (by norm_num), compOpen_4] at hcs
      obtain ⟨-, hcs⟩ := hcs; omega
  refine ⟨(r - 3) / 8, hv, ⟨e2, he2, by rw [hl2]; congr 1; omega⟩, ?_⟩
  rintro ⟨e5, he5, hl5⟩
  rcases hI.ordered.no_between hy4 hr3 hs he5 hl5 with h | h <;> omega

end OClearing.MCNF
