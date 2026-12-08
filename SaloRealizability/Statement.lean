import Mathlib

/-!
# Statement: every sofic ℤ-shift is realizable through surjectivity

This file is frozen. It contains only definitions and the claims, stated as
`def … : Prop`. The proofs are in other files, and `SaloRealizability/Main.lean`
checks them against these `Prop`s by type.

We follow V. Salo, *Realization problems for nonuniform cellular automata*,
Theoret. Comput. Sci. 559 (2014), Section 2.
-/

namespace SaloRealizability

/-- A local rule over the state set `S`: a finite neighbourhood `P ⊆ ℤ` and a map `S^P → S`. -/
structure LocalRule (S : Type) where
  /-- The neighbourhood. -/
  P : Finset ℤ
  /-- The local map. -/
  f : (P → S) → S

/-- The nonuniform cellular automaton given by a sequence of local rules: cell `i` applies
the rule `rules i` to the states at `i + P`. -/
def nonuniformCA {S : Type} (rules : ℤ → LocalRule S) (x : ℤ → S) : ℤ → S :=
  fun i => (rules i).f (fun p => x (i + p))

/-- `X ⊆ Δ^ℤ` is *realizable through surjectivity* if there is a finite state set `S` and an
assignment `π` of local rules to letters (not necessarily injective) such that the nonuniform
CA read off from `δ` is surjective on `S^ℤ` exactly when `δ ∈ X`. -/
def RealizableThroughSurjectivity {Δ : Type} (X : Set (ℤ → Δ)) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (π : Δ → LocalRule S),
    ∀ δ : ℤ → Δ, Function.Surjective (nonuniformCA (fun i => π (δ i))) ↔ δ ∈ X

/-- The factor `δ_s δ_{s+1} ⋯ δ_{s+n-1}` of length `n` starting at position `s`. -/
def factor {Δ : Type} (δ : ℤ → Δ) (s : ℤ) (n : ℕ) : List Δ :=
  List.ofFn (fun k : Fin n => δ (s + k))

/-- `X_F`: the sequences none of whose nonempty finite factors lies in `F`. -/
def forbiddenShift {Δ : Type} (F : Language Δ) : Set (ℤ → Δ) :=
  {δ | ∀ (s : ℤ) (n : ℕ), 0 < n → factor δ s n ∉ F}

/-- A subshift is *sofic* if it is `X_F` for a regular language `F`
(Mathlib's `Language.IsRegular`: accepted by a DFA with finitely many states). -/
def IsSofic {Δ : Type} (X : Set (ℤ → Δ)) : Prop :=
  ∃ F : Language Δ, F.IsRegular ∧ X = forbiddenShift F

/-! ## Claims -/

/-- **Theorem 1 of the note (quantitative form).** For a nondeterministic finite automaton `M`
with state set `σ` (finite), the shift `X_F` with `F` the language of `M` is realizable with
`4 (|σ| + 1)` states and rules of radius 1 (neighbourhood `{-1, 0, 1}`). -/
def NFARealizable : Prop :=
  ∀ (Δ σ : Type) [Fintype σ] (M : NFA Δ σ),
    ∃ (S : Type) (_ : Fintype S), Fintype.card S = 4 * (Fintype.card σ + 1) ∧
      ∃ π : Δ → LocalRule S, (∀ a, (π a).P = {-1, 0, 1}) ∧
        ∀ δ : ℤ → Δ,
          Function.Surjective (nonuniformCA (fun i => π (δ i))) ↔ δ ∈ forbiddenShift M.accepts

/-- **Answer to Salo's question (Q62356761):** every sofic ℤ-shift is realizable through
surjectivity. -/
def SoficRealizable : Prop :=
  ∀ (Δ : Type) (X : Set (ℤ → Δ)), IsSofic X → RealizableThroughSurjectivity X

/-- **Cited theorem (hypothesis, not proved here).** The converse direction: every subshift
realizable through surjectivity (over a finite alphabet) is sofic. Dennunzio, Formenti and
Provillard, LATA 2012, Theorem 10; reproved in Salo (2014), Proposition 11. -/
def DFPRealizableImpliesSofic : Prop :=
  ∀ (Δ : Type) [Fintype Δ] (X : Set (ℤ → Δ)), RealizableThroughSurjectivity X → IsSofic X

/-- **Corollary.** Assuming the cited converse, over a finite alphabet the realizable subshifts
are exactly the sofic shifts. -/
def RealizableIffSofic : Prop :=
  DFPRealizableImpliesSofic →
    ∀ (Δ : Type) [Fintype Δ] (X : Set (ℤ → Δ)), RealizableThroughSurjectivity X ↔ IsSofic X

end SaloRealizability
