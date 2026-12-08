import SaloRealizability.Basic

/-!
# The construction and the proof of Theorem 1

States are `Option σ × ZMod 2 × ZMod 2`: a marker (`none` plays the role of `#`, otherwise a
state of the automaton) and two lanes `u, v`. The rule of a letter `a` copies the marker; a cell
with marker `q ∈ σ` checks its own step of the guessed run (`Valid`); valid cells XOR their lanes
along the folded cycle `u₁ → ⋯ → uₙ → vₙ → ⋯ → v₁ → u₁` of their region.
-/

namespace SaloRealizability

open Classical

variable {Δ σ : Type} (M : NFA Δ σ)

/-- States: a marker and two lanes. -/
abbrev St (σ : Type) := Option σ × ZMod 2 × ZMod 2

/-- A cell with marker `q` and letter `a`, whose neighbours carry markers `ml`, `mr`, is valid if:
at a left end `q` is initial; at a right end some `a`-transition from `q` is accepting; otherwise
the right neighbour's marker is an `a`-successor of `q`. -/
def Valid (a : Δ) (q : σ) (ml mr : Option σ) : Prop :=
  (ml = none → q ∈ M.start) ∧
    match mr with
    | none => ∃ q' ∈ M.step q a, q' ∈ M.accept
    | some q' => q' ∈ M.step q a

/-- Validity of a cell given its three markers (a `#` cell is never valid). -/
def CellValid (a : Δ) (ml mc mr : Option σ) : Prop :=
  ∃ q, mc = some q ∧ Valid M a q ml mr

/-- The radius-1 local map of the letter `a`. -/
noncomputable def ruleFn (a : Δ) (l c r : St σ) : St σ :=
  if CellValid M a l.1 c.1 r.1 then
    (c.1, c.2.1 + (if r.1 = none then c.2.2 else r.2.1),
      c.2.2 + (if l.1 = none then c.2.1 else l.2.2))
  else c

/-- The local rule assigned to the letter `a`. -/
noncomputable def rule (a : Δ) : LocalRule (St σ) where
  P := {-1, 0, 1}
  f g := ruleFn M a (g ⟨-1, by simp⟩) (g ⟨0, by simp⟩) (g ⟨1, by simp⟩)

/-- The global map read off from `δ`. -/
noncomputable def G (δ : ℤ → Δ) (x : ℤ → St σ) (i : ℤ) : St σ :=
  ruleFn M (δ i) (x (i - 1)) (x i) (x (i + 1))

lemma nonuniformCA_rule (δ : ℤ → Δ) : nonuniformCA (fun i => rule M (δ i)) = G M δ := by
  funext x i
  simp [nonuniformCA, rule, G, sub_eq_add_neg]

lemma G_fst (δ : ℤ → Δ) (x : ℤ → St σ) (i : ℤ) : (G M δ x i).1 = (x i).1 := by
  unfold G ruleFn
  split_ifs <;> rfl

lemma G_local (δ : ℤ → Δ) (i : ℤ) :
    ∃ D : Finset ℤ, ∀ x x' : ℤ → St σ, (∀ j ∈ D, x j = x' j) → G M δ x i = G M δ x' i :=
  ⟨{i - 1, i, i + 1}, fun x x' h => by
    simp only [G]
    rw [h (i - 1) (by simp), h i (by simp), h (i + 1) (by simp)]⟩

/-! ## A forbidden word gives a missed target -/

lemma not_surjective_of_accepts (δ : ℤ → Δ) (s : ℤ) (m : ℕ)
    (hw : factor δ s (m + 1) ∈ M.accepts) : ¬ Function.Surjective (G M δ) := by
  rw [NFA.mem_accepts] at hw
  obtain ⟨qf, hqf, hmem⟩ := hw
  obtain ⟨q, h0, hq, hqn⟩ := run_of_mem_evalFrom M δ s M.start (m + 1) qf hmem
  let mk : ℤ → Option σ := fun j => if s ≤ j ∧ j ≤ s + m then some (q (j - s).toNat) else none
  let y : ℤ → St σ := fun j => (mk j, if j = s then 1 else 0, 0)
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj y
  have hmark : ∀ j, (x j).1 = mk j := fun j => by
    rw [← G_fst M δ x j, hx]
  have hmk : ∀ k : ℕ, k ≤ m → mk (s + k) = some (q k) := fun k hk => by
    simp only [mk]
    rw [ite_eq_left (by omega)]
    simp
  have hR : ∀ k : ℕ, k ≤ m → (mk (s + k + 1) = none ↔ k = m) := fun k hk => by
    simp only [mk]
    split_ifs with h <;> simp <;> omega
  have hL : ∀ k : ℕ, k ≤ m → (mk (s + k - 1) = none ↔ k = 0) := fun k hk => by
    simp only [mk]
    split_ifs with h <;> simp <;> omega
  have hvalid : ∀ k : ℕ, k ≤ m →
      CellValid M (δ (s + k)) (mk (s + k - 1)) (mk (s + k)) (mk (s + k + 1)) := by
    intro k hk
    refine ⟨q k, hmk k hk, ?_⟩
    unfold Valid
    refine ⟨fun hl => ?_, ?_⟩
    · have hk0 : k = 0 := (hL k hk).1 hl
      subst hk0
      exact h0
    · by_cases hkm : k = m
      · rw [(hR k hk).2 hkm]
        subst hkm
        exact ⟨q (k + 1), hq k (by omega), hqn ▸ hqf⟩
      · rw [show s + (k : ℤ) + 1 = s + ((k + 1 : ℕ) : ℤ) by push_cast; ring,
          hmk (k + 1) (by omega)]
        exact hq k (by omega)
  have hcell : ∀ k : ℕ, k ≤ m →
      (y (s + k)).2.1 + (y (s + k)).2.2 =
        ((x (s + k)).2.1 + if k = m then (x (s + k)).2.2 else (x (s + ((k + 1 : ℕ) : ℤ))).2.1) +
        ((x (s + k)).2.2 + if k = 0 then (x (s + k)).2.1 else (x (s + ((k - 1 : ℕ) : ℤ))).2.2) := by
    intro k hk
    rw [← congrFun hx (s + k)]
    have hv := hvalid k hk
    rw [G, ruleFn, ite_eq_left (by simpa only [hmark] using hv)]
    simp only [hmark, hR k hk, hL k hk]
    rw [show s + ((k + 1 : ℕ) : ℤ) = s + k + 1 by push_cast; ring]
    by_cases h2 : k = 0
    · simp [h2]
    · rw [show s + ((k - 1 : ℕ) : ℤ) = s + k - 1 by omega]
  have hsum1 : ∑ k ∈ Finset.range (m + 1), ((y (s + k)).2.1 + (y (s + k)).2.2) = 0 := by
    rw [Finset.sum_congr rfl (fun k hk => hcell k (by simp at hk; omega))]
    exact cycle_sum (fun k => (x (s + k)).2.1) (fun k => (x (s + k)).2.2) m
  have hsum2 : ∑ k ∈ Finset.range (m + 1), ((y (s + k)).2.1 + (y (s + k)).2.2) = 1 := by
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [y, hb]) (by simp)]
    simp [y]
  exact absurd (hsum1.symm.trans hsum2) (by decide)

/-! ## Without forbidden words every target is hit -/

/-- Validity of cell `j` under the marker configuration `m`. -/
def cv (δ : ℤ → Δ) (m : ℤ → Option σ) (j : ℤ) : Prop :=
  CellValid M (δ j) (m (j - 1)) (m j) (m (j + 1))

/-- The successor on the folded cycle: lane nodes are `(j, false)` (`u_j`) and `(j, true)`
(`v_j`); invalid and `#` cells have no successor. -/
noncomputable def nextNode (δ : ℤ → Δ) (m : ℤ → Option σ) (z : ℤ × Bool) : Option (ℤ × Bool) :=
  if cv M δ m z.1 then
    some (if z.2 then (if m (z.1 - 1) = none then (z.1, false) else (z.1 - 1, true))
      else (if m (z.1 + 1) = none then (z.1, true) else (z.1 + 1, false)))
  else none

lemma walk_right (δ : ℤ → Δ) (m : ℤ → Option σ) (K : ℕ) :
    ∀ (n : ℕ) (i : ℤ), (∀ k : ℕ, k ≤ n → m (i + k) ≠ none) → m (i + n + 1) = none →
      (Ends (nextNode M δ m) K (i + n, true) ∨ ∃ k : ℕ, k ≤ n ∧ ¬ cv M δ m (i + k)) →
      Ends (nextNode M δ m) (K + n + 1) (i, false)
  | 0, i, _, hend, h => by
    by_cases hv : cv M δ m i
    · have hend' : m (i + 1) = none := by simpa using hend
      have hn : nextNode M δ m (i, false) = some (i, true) := by simp [nextNode, hv, hend']
      simp only [Ends, hn, Option.elim]
      rcases h with h | ⟨k, hk, hk'⟩
      · simpa using h
      · obtain rfl : k = 0 := by omega
        simp at hk'
        exact absurd hv hk'
    · have hn : nextNode M δ m (i, false) = none := by simp [nextNode, hv]
      simp [Ends, hn]
  | n + 1, i, hm, hend, h => by
    by_cases hv : cv M δ m i
    · have hm1 : m (i + 1) ≠ none := by simpa using hm 1 (by omega)
      have hn : nextNode M δ m (i, false) = some (i + 1, false) := by simp [nextNode, hv, hm1]
      have ih := walk_right δ m K n (i + 1)
        (fun k hk => by
          rw [show i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) by push_cast; ring]
          exact hm (k + 1) (by omega))
        (by rw [show i + 1 + (n : ℤ) + 1 = i + ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring]
            exact hend)
        (by
          rcases h with h | ⟨k, hk, hk'⟩
          · left
            rw [show i + 1 + (n : ℤ) = i + ((n + 1 : ℕ) : ℤ) by push_cast; ring]
            exact h
          · right
            rcases Nat.eq_zero_or_pos k with rfl | hpos
            · simp at hk'
              exact absurd hv hk'
            · refine ⟨k - 1, by omega, ?_⟩
              rw [show i + 1 + ((k - 1 : ℕ) : ℤ) = i + (k : ℤ) by omega]
              exact hk')
      simp only [Ends, hn, Option.elim]
      exact ih
    · have hn : nextNode M δ m (i, false) = none := by simp [nextNode, hv]
      simp [Ends, hn]

lemma walk_left (δ : ℤ → Δ) (m : ℤ → Option σ) (K : ℕ) :
    ∀ (n : ℕ) (i : ℤ), (∀ k : ℕ, k ≤ n → m (i - k) ≠ none) → m (i - n - 1) = none →
      (Ends (nextNode M δ m) K (i - n, false) ∨ ∃ k : ℕ, k ≤ n ∧ ¬ cv M δ m (i - k)) →
      Ends (nextNode M δ m) (K + n + 1) (i, true)
  | 0, i, _, hend, h => by
    by_cases hv : cv M δ m i
    · have hend' : m (i - 1) = none := by simpa using hend
      have hn : nextNode M δ m (i, true) = some (i, false) := by simp [nextNode, hv, hend']
      simp only [Ends, hn, Option.elim]
      rcases h with h | ⟨k, hk, hk'⟩
      · simpa using h
      · obtain rfl : k = 0 := by omega
        simp at hk'
        exact absurd hv hk'
    · have hn : nextNode M δ m (i, true) = none := by simp [nextNode, hv]
      simp [Ends, hn]
  | n + 1, i, hm, hend, h => by
    by_cases hv : cv M δ m i
    · have hm1 : m (i - 1) ≠ none := by simpa using hm 1 (by omega)
      have hn : nextNode M δ m (i, true) = some (i - 1, true) := by simp [nextNode, hv, hm1]
      have ih := walk_left δ m K n (i - 1)
        (fun k hk => by
          rw [show i - 1 - (k : ℤ) = i - ((k + 1 : ℕ) : ℤ) by push_cast; ring]
          exact hm (k + 1) (by omega))
        (by rw [show i - 1 - (n : ℤ) - 1 = i - ((n + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
            exact hend)
        (by
          rcases h with h | ⟨k, hk, hk'⟩
          · left
            rw [show i - 1 - (n : ℤ) = i - ((n + 1 : ℕ) : ℤ) by push_cast; ring]
            exact h
          · right
            rcases Nat.eq_zero_or_pos k with rfl | hpos
            · simp at hk'
              exact absurd hv hk'
            · refine ⟨k - 1, by omega, ?_⟩
              rw [show i - 1 - ((k - 1 : ℕ) : ℤ) = i - (k : ℤ) by omega]
              exact hk')
      simp only [Ends, hn, Option.elim]
      exact ih
    · have hn : nextNode M δ m (i, true) = none := by simp [nextNode, hv]
      simp [Ends, hn]

/-- An all-valid region `[s, s+L]` (with `#` on both sides) carries an accepted word. -/
lemma accepts_of_all_valid (δ : ℤ → Δ) (m : ℤ → Option σ) (s : ℤ) (L : ℕ)
    (hs : m (s - 1) = none) (ht : m (s + L + 1) = none)
    (hv : ∀ k : ℕ, k ≤ L → cv M δ m (s + k)) : factor δ s (L + 1) ∈ M.accepts := by
  obtain ⟨qL, hqL, hvL⟩ := hv L le_rfl
  unfold Valid at hvL
  rw [ht] at hvL
  obtain ⟨qf, hqf1, hqf2⟩ := hvL.2
  let qq : ℕ → σ := fun k => if k = L + 1 then qf else (m (s + k)).getD qf
  have hqq : ∀ k : ℕ, k ≤ L →
      m (s + k) = some (qq k) ∧ Valid M (δ (s + k)) (qq k) (m (s + k - 1)) (m (s + k + 1)) := by
    intro k hk
    obtain ⟨q, hq, hvq⟩ := hv k hk
    have : qq k = q := by simp [qq, show k ≠ L + 1 by omega, hq]
    rw [this]
    exact ⟨hq, hvq⟩
  have hqfL : qq (L + 1) = qf := by simp [qq]
  rw [NFA.mem_accepts]
  refine ⟨qf, hqf2, ?_⟩
  rw [← hqfL]
  apply mem_evalFrom_of_run
  · exact (hqq 0 (by omega)).2.1 (by simpa using hs)
  · intro k hk
    by_cases hkL : k = L
    · subst hkL
      rw [hqfL, show qq k = qL from Option.some_injective _ ((hqq k le_rfl).1.symm.trans hqL)]
      exact hqf1
    · have h := (hqq k (by omega)).2.2
      rw [show s + (k : ℤ) + 1 = s + ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        (hqq (k + 1) (by omega)).1] at h
      exact h

/-- If `δ` has no forbidden factor and the markers are `#` outside `[-N, N]`, every walk on the
folded cycles stops within `4N + 3` steps. -/
lemma ends_bound (δ : ℤ → Δ) (hδ : δ ∈ forbiddenShift M.accepts) (m : ℤ → Option σ) (N : ℕ)
    (hm : ∀ j : ℤ, N < j.natAbs → m j = none) (z : ℤ × Bool) :
    Ends (nextNode M δ m) (4 * N + 3) z := by
  obtain ⟨j, b⟩ := z
  by_cases hj : m j = none
  · have hn : nextNode M δ m (j, b) = none := by simp [nextNode, cv, CellValid, hj]
    show Ends _ (4 * N + 2 + 1) _
    simp [Ends, hn]
  have hjN : j.natAbs ≤ N := by
    by_contra h
    exact hj (hm j (by omega))
  -- right end of the region
  have hexR : ∃ n : ℕ, m (j + n + 1) = none := ⟨2 * N, hm _ (by omega)⟩
  have hnr : m (j + (Nat.find hexR : ℕ) + 1) = none := Nat.find_spec hexR
  have hR : ∀ k : ℕ, k ≤ Nat.find hexR → m (j + k) ≠ none := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simpa using hj
    · have := Nat.find_min hexR (show k - 1 < Nat.find hexR by omega)
      rwa [show j + ((k - 1 : ℕ) : ℤ) + 1 = j + k by omega] at this
  -- left end of the region
  have hexL : ∃ n : ℕ, m (j - n - 1) = none := ⟨2 * N, hm _ (by omega)⟩
  have hnl : m (j - (Nat.find hexL : ℕ) - 1) = none := Nat.find_spec hexL
  have hLf : ∀ k : ℕ, k ≤ Nat.find hexL → m (j - k) ≠ none := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simpa using hj
    · have := Nat.find_min hexL (show k - 1 < Nat.find hexL by omega)
      rwa [show j - ((k - 1 : ℕ) : ℤ) - 1 = j - k by omega] at this
  set nr := Nat.find hexR
  set nl := Nat.find hexL
  have hbr : (j + nr).natAbs ≤ N := by
    by_contra h
    exact hR nr le_rfl (hm _ (by omega))
  have hbl : (j - nl).natAbs ≤ N := by
    by_contra h
    exact hLf nl le_rfl (hm _ (by omega))
  -- the region is `[s, s + L]`
  have hreg : ∀ k : ℕ, k ≤ nl + nr → m (j - nl + k) ≠ none := by
    intro k hk
    by_cases hkl : k ≤ nl
    · rw [show j - (nl : ℤ) + k = j - ((nl - k : ℕ) : ℤ) by omega]
      exact hLf _ (by omega)
    · rw [show j - (nl : ℤ) + k = j + ((k - nl : ℕ) : ℤ) by omega]
      exact hR _ (by omega)
  have hinv : ∃ k : ℕ, k ≤ nl + nr ∧ ¬ cv M δ m (j - nl + k) := by
    by_contra hall
    push Not at hall
    exact hδ (j - nl) (nl + nr + 1) (by omega) (accepts_of_all_valid M δ m (j - nl) (nl + nr)
      (by rw [show j - (nl : ℤ) - 1 = j - nl - 1 by ring]; exact hnl)
      (by rw [show j - (nl : ℤ) + ((nl + nr : ℕ) : ℤ) + 1 = j + nr + 1 by push_cast; ring]
          exact hnr)
      hall)
  cases b with
  | false =>
    have hT : Ends (nextNode M δ m) (0 + (nl + nr) + 1) (j + nr, true) := by
      apply walk_left M δ m 0 (nl + nr) (j + nr)
      · intro k hk
        by_cases hkr : k ≤ nr
        · rw [show j + (nr : ℤ) - k = j + ((nr - k : ℕ) : ℤ) by omega]
          exact hR _ (by omega)
        · rw [show j + (nr : ℤ) - k = j - ((k - nr : ℕ) : ℤ) by omega]
          exact hLf _ (by omega)
      · rw [show j + (nr : ℤ) - ((nl + nr : ℕ) : ℤ) - 1 = j - nl - 1 by push_cast; ring]
        exact hnl
      · right
        obtain ⟨k, hk, hk'⟩ := hinv
        refine ⟨nl + nr - k, by omega, ?_⟩
        rw [show j + (nr : ℤ) - ((nl + nr - k : ℕ) : ℤ) = j - nl + k by omega]
        exact hk'
    have := walk_right M δ m _ nr j hR hnr (Or.inl hT)
    exact ends_mono _ _ _ this _ (by omega)
  | true =>
    have hS : Ends (nextNode M δ m) (0 + (nl + nr) + 1) (j - nl, false) := by
      apply walk_right M δ m 0 (nl + nr) (j - nl) hreg
      · rw [show j - (nl : ℤ) + ((nl + nr : ℕ) : ℤ) + 1 = j + nr + 1 by push_cast; ring]
        exact hnr
      · exact Or.inr hinv
    have := walk_left M δ m _ nl j hLf hnl (Or.inl hS)
    exact ends_mono _ _ _ this _ (by omega)

/-- A target whose markers are `#` outside `[-N, N]` has a preimage when `δ ∈ X_F`. -/
lemma exists_preimage (δ : ℤ → Δ) (hδ : δ ∈ forbiddenShift M.accepts) (N : ℕ) (y : ℤ → St σ)
    (hy : ∀ j : ℤ, N < j.natAbs → (y j).1 = none) : ∃ x, G M δ x = y := by
  obtain ⟨xs, hxs⟩ := solve (nextNode M δ (fun j => (y j).1))
    (fun z => if z.2 then (y z.1).2.2 else (y z.1).2.1) (4 * N + 3)
    (ends_bound M δ hδ (fun j => (y j).1) N hy)
  refine ⟨fun j => ((y j).1, xs (j, false), xs (j, true)), ?_⟩
  funext j
  have hf := hxs (j, false)
  have ht := hxs (j, true)
  by_cases hv : cv M δ (fun j => (y j).1) j
  · have hv' : CellValid M (δ j) (y (j - 1)).1 (y j).1 (y (j + 1)).1 := hv
    simp only [G, ruleFn, ite_eq_left hv']
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show xs (j, false) + (if (y (j + 1)).1 = none then xs (j, true) else xs (j + 1, false))
        = (y j).2.1
      split_ifs with hr
      · simp [nextNode, hv, hr] at hf
        linear_combination hf + xs (j, true) * two_eq_zero
      · simp [nextNode, hv, hr] at hf
        linear_combination hf + xs (j + 1, false) * two_eq_zero
    · show xs (j, true) + (if (y (j - 1)).1 = none then xs (j, false) else xs (j - 1, true))
        = (y j).2.2
      split_ifs with hl
      · simp [nextNode, hv, hl] at ht
        linear_combination ht + xs (j, false) * two_eq_zero
      · simp [nextNode, hv, hl] at ht
        linear_combination ht + xs (j - 1, true) * two_eq_zero
  · have hv' : ¬ CellValid M (δ j) (y (j - 1)).1 (y j).1 (y (j + 1)).1 := hv
    simp only [G, ruleFn, ite_eq_right hv']
    simp [nextNode, hv] at hf ht
    exact Prod.ext rfl (Prod.ext hf ht)

/-! ## Theorem 1 -/

theorem nfaRealizable : NFARealizable := by
  intro Δ σ _ M
  refine ⟨St σ, inferInstance, ?_, rule M, fun a => rfl, fun δ => ?_⟩
  · show Fintype.card (Option σ × ZMod 2 × ZMod 2) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, ZMod.card]
    ring
  rw [nonuniformCA_rule]
  constructor
  · intro hs
    by_contra hX
    simp only [forbiddenShift, Set.mem_ofPred_eq] at hX
    push Not at hX
    obtain ⟨s, n, hn, hw⟩ := hX
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact not_surjective_of_accepts M δ s m hw hs
  · intro hX
    refine surjective_of_window (G M δ) (G_local M δ) fun N y => ?_
    obtain ⟨x, hx⟩ := exists_preimage M δ hX N
      (fun j => if j.natAbs ≤ N then y j else (none, 0, 0))
      (fun j hj => by simp [show ¬ j.natAbs ≤ N by omega])
    exact ⟨x, fun i hi => by rw [hx]; simp [hi]⟩

theorem soficRealizable : SoficRealizable := by
  rintro Δ X ⟨F, ⟨σ, hσ, D, hD⟩, hX⟩
  obtain ⟨S, hS, _, π, _, hπ⟩ := nfaRealizable Δ σ D.toNFA
  refine ⟨S, hS, π, fun δ => ?_⟩
  rw [hπ δ, hX, DFA.toNFA_correct, hD]

theorem realizableIffSofic : RealizableIffSofic := by
  intro hDFP Δ _ X
  exact ⟨hDFP Δ X, soficRealizable Δ X⟩

end SaloRealizability
