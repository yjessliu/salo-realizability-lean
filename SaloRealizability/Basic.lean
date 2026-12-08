import SaloRealizability.Statement

/-!
# General lemmas

* factors and runs of a nondeterministic automaton;
* a surjectivity criterion on `S^ℤ` (compactness);
* solving a system `x z = y z + x (next z)` over `ZMod 2` when every forward walk stops;
* the parity identity behind the folded XOR cycle.
-/

namespace SaloRealizability

/-! ## Factors and automaton runs -/

lemma factor_succ {Δ : Type} (δ : ℤ → Δ) (s : ℤ) (n : ℕ) :
    factor δ s (n + 1) = factor δ s n ++ [δ (s + n)] := by
  rw [factor, factor, List.ofFn_succ', List.concat_eq_append]
  simp

section Run

variable {Δ σ : Type} (M : NFA Δ σ)

/-- A run of the automaton along a factor ends in the set of reachable states. -/
lemma mem_evalFrom_of_run (δ : ℤ → Δ) (s : ℤ) (S : Set σ) (q : ℕ → σ) :
    ∀ n : ℕ, q 0 ∈ S → (∀ k < n, q (k + 1) ∈ M.step (q k) (δ (s + k))) →
      q n ∈ M.evalFrom S (factor δ s n)
  | 0, h0, _ => by simpa [factor] using h0
  | n + 1, h0, h => by
    rw [factor_succ, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    exact ⟨q n, mem_evalFrom_of_run δ s S q n h0 (fun k hk => h k (by omega)), h n (by omega)⟩

/-- Every reachable state is the end of a run. -/
lemma run_of_mem_evalFrom (δ : ℤ → Δ) (s : ℤ) (S : Set σ) :
    ∀ (n : ℕ) (p : σ), p ∈ M.evalFrom S (factor δ s n) →
      ∃ q : ℕ → σ, q 0 ∈ S ∧ (∀ k < n, q (k + 1) ∈ M.step (q k) (δ (s + k))) ∧ q n = p
  | 0, p, hp => ⟨fun _ => p, by simpa [factor] using hp, fun k hk => absurd hk (by omega), rfl⟩
  | n + 1, p, hp => by
    rw [factor_succ, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet] at hp
    obtain ⟨t, ht, hpt⟩ := hp
    obtain ⟨q, h0, hq, hqn⟩ := run_of_mem_evalFrom δ s S n t ht
    refine ⟨fun k => if k = n + 1 then p else q k, by simpa using h0, ?_, by simp⟩
    intro k hk
    by_cases hkn : k = n
    · subst hkn
      simp [hqn, hpt]
    · simp only [show k ≠ n + 1 by omega, show k + 1 ≠ n + 1 by omega, ↓reduceIte]
      exact hq k (by omega)

end Run

/-! ## Surjectivity from surjectivity on every window -/

/-- A map on `S^ℤ` (`S` finite) whose coordinates each depend on finitely many coordinates,
and which hits every target on every window `[-N, N]`, is surjective. -/
theorem surjective_of_window {S : Type} [Finite S] (g : (ℤ → S) → (ℤ → S))
    (hloc : ∀ i, ∃ D : Finset ℤ, ∀ x x' : ℤ → S, (∀ j ∈ D, x j = x' j) → g x i = g x' i)
    (hwin : ∀ (N : ℕ) (y : ℤ → S), ∃ x, ∀ i : ℤ, i.natAbs ≤ N → g x i = y i) :
    Function.Surjective g := by
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  have hcont : Continuous g := by
    refine continuous_pi fun i => ?_
    obtain ⟨D, hD⟩ := hloc i
    refine IsLocallyConstant.continuous ?_
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h : ∀ᶠ x' in nhds x, ∀ j ∈ D, x' j = x j := by
      rw [Filter.eventually_all_finset]
      intro j _
      have ho : IsOpen ((fun p : ℤ → S => p j) ⁻¹' {x j}) :=
        (isOpen_discrete _).preimage (continuous_apply j)
      exact ho.mem_nhds rfl
    exact h.mono fun x' hx' => hD x' x hx'
  intro y
  have hclosed : IsClosed (Set.range g) := (isCompact_range hcont).isClosed
  choose x hx using fun N : ℕ => hwin N y
  have htend : Filter.Tendsto (fun N => g (x N)) Filter.atTop (nhds y) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [nhds_discrete, Filter.tendsto_pure]
    exact Filter.eventually_atTop.2 ⟨i.natAbs, fun N hN => hx N i hN⟩
  exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun N => ⟨x N, rfl⟩)

/-! ## Solving `x z = y z + x (next z)` -/

section Solve

variable {N : Type} (next : N → Option N) (y : N → ZMod 2)

/-- `Ends next k z`: the walk `z, next z, next (next z), …` stops (reaches `none`)
within `k` steps. -/
def Ends : ℕ → N → Prop
  | 0, _ => False
  | k + 1, z => (next z).elim True (Ends k)

/-- Back-substitution with fuel `k`. -/
def sol : ℕ → N → ZMod 2
  | 0, _ => 0
  | k + 1, z => y z + (next z).elim 0 (sol k)

lemma ends_mono : ∀ (j : ℕ) (z : N), Ends next j z → ∀ k, j ≤ k → Ends next k z
  | 0, _, h, _, _ => h.elim
  | j + 1, z, h, k, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases hn : next z with
    | none => simp [Ends, hn]
    | some w =>
      simp only [Ends, hn, Option.elim] at h ⊢
      exact ends_mono j w h k (by omega)

lemma sol_stable : ∀ (j : ℕ) (z : N), Ends next j z → ∀ k, j ≤ k → sol next y k z = sol next y j z
  | 0, _, h, _, _ => h.elim
  | j + 1, z, h, k, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases hn : next z with
    | none => simp [sol, hn]
    | some w =>
      simp only [Ends, hn, Option.elim] at h
      simp only [sol, hn, Option.elim]
      rw [sol_stable j w h k (by omega)]

/-- If every walk stops within `K` steps, the system has a solution. -/
lemma solve (K : ℕ) (h : ∀ z, Ends next K z) :
    ∃ x : N → ZMod 2, ∀ z, x z = y z + (next z).elim 0 x :=
  ⟨sol next y K, fun z => by
    rw [← sol_stable next y K z (h z) (K + 1) (by omega)]
    rfl⟩

end Solve

/-! ## Parity of the folded cycle -/

lemma two_eq_zero : (2 : ZMod 2) = 0 := rfl

lemma telescope (U : ℕ → ZMod 2) (m : ℕ) :
    ∑ k ∈ Finset.range m, (U k + U (k + 1)) = U 0 + U m := by
  induction m with
  | zero => simp; linear_combination (-U 0) * two_eq_zero
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    linear_combination (U m) * two_eq_zero

/-- The sum of all outputs of an all-valid region of `m + 1` cells is `0`. -/
lemma cycle_sum (U V : ℕ → ZMod 2) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      ((U k + if k = m then V k else U (k + 1)) + (V k + if k = 0 then U k else V (k - 1))) = 0 := by
  rw [Finset.sum_add_distrib]
  have hA : ∑ k ∈ Finset.range (m + 1), (U k + if k = m then V k else U (k + 1))
      = U 0 + U m + (U m + V m) := by
    rw [Finset.sum_range_succ, ite_eq_left rfl, ← telescope U m]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (by simp at hk; omega)]
  have hB : ∑ k ∈ Finset.range (m + 1), (V k + if k = 0 then U k else V (k - 1))
      = V 0 + V m + (V 0 + U 0) := by
    rw [Finset.sum_range_succ', ite_eq_left rfl, ← telescope V m]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, add_comm]
  rw [hA, hB]
  linear_combination (U 0 + U m + V m + V 0) * two_eq_zero

end SaloRealizability
