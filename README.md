# Every sofic ℤ-shift is realizable through surjectivity: a Lean proof

This repository contains a complete Lean 4 + Mathlib proof that every sofic ℤ-shift is
*realizable through surjectivity of nonuniform cellular automata*. This answers a question of
V. Salo. The proof formalizes the note "Every sofic ℤ-shift is realizable through
surjectivity of nonuniform cellular automata" (December 2026).

## The question

V. Salo, *Realization problems for nonuniform cellular automata*, Theoret. Comput. Sci. 559
(2014), Section 1:

> **Question 1.** Which sofic shifts are realizable through surjectivity?

The question is also listed on Salo's open-problems page (Q62356761): "Are all sofic ℤ-shifts X
realizable through surjectivity of nonuniform cellular automata, in the sense that we can find a set
of local rules such that the set of sequences over these rules which give a surjective map is
exactly X (up to renaming symbols)?"

**Theorem.** Yes. Let X be the set of sequences over an alphabet Δ that have no factor in F, where
F is a language of nonempty words accepted by a nondeterministic finite automaton with state set Q.
Then there are a finite state set Σ with |Σ| = 4(|Q| + 1) and, for each letter a ∈ Δ, a local
rule π(a) of radius 1 on Σ, with the following property. For every δ ∈ Δ^ℤ, the nonuniform
cellular automaton that applies rule π(δ_i) at cell i is surjective on Σ^ℤ if and only if δ ∈ X.
In particular, every sofic ℤ-shift is realizable through surjectivity.

## The statement

Everything the theorem depends on is in
[`SaloRealizability/Statement.lean`](SaloRealizability/Statement.lean), which imports only Mathlib:

```lean
/-- A local rule over the state set `S`: a finite neighbourhood `P ⊆ ℤ` and a map `S^P → S`. -/
structure LocalRule (S : Type) where
  P : Finset ℤ
  f : (P → S) → S

def nonuniformCA {S : Type} (rules : ℤ → LocalRule S) (x : ℤ → S) : ℤ → S :=
  fun i => (rules i).f (fun p => x (i + p))

def RealizableThroughSurjectivity {Δ : Type} (X : Set (ℤ → Δ)) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (π : Δ → LocalRule S),
    ∀ δ : ℤ → Δ, Function.Surjective (nonuniformCA (fun i => π (δ i))) ↔ δ ∈ X

def factor {Δ : Type} (δ : ℤ → Δ) (s : ℤ) (n : ℕ) : List Δ :=
  List.ofFn (fun k : Fin n => δ (s + k))

def forbiddenShift {Δ : Type} (F : Language Δ) : Set (ℤ → Δ) :=
  {δ | ∀ (s : ℤ) (n : ℕ), 0 < n → factor δ s n ∉ F}

def IsSofic {Δ : Type} (X : Set (ℤ → Δ)) : Prop :=
  ∃ F : Language Δ, F.IsRegular ∧ X = forbiddenShift F

def NFARealizable : Prop :=
  ∀ (Δ σ : Type) [Fintype σ] (M : NFA Δ σ),
    ∃ (S : Type) (_ : Fintype S), Fintype.card S = 4 * (Fintype.card σ + 1) ∧
      ∃ π : Δ → LocalRule S, (∀ a, (π a).P = {-1, 0, 1}) ∧
        ∀ δ : ℤ → Δ,
          Function.Surjective (nonuniformCA (fun i => π (δ i))) ↔ δ ∈ forbiddenShift M.accepts

def SoficRealizable : Prop :=
  ∀ (Δ : Type) (X : Set (ℤ → Δ)), IsSofic X → RealizableThroughSurjectivity X

def DFPRealizableImpliesSofic : Prop :=
  ∀ (Δ : Type) [Fintype Δ] (X : Set (ℤ → Δ)), RealizableThroughSurjectivity X → IsSofic X

def RealizableIffSofic : Prop :=
  DFPRealizableImpliesSofic →
    ∀ (Δ : Type) [Fintype Δ] (X : Set (ℤ → Δ)), RealizableThroughSurjectivity X ↔ IsSofic X
```

[`SaloRealizability/Main.lean`](SaloRealizability/Main.lean) proves

```lean
theorem main_nfa : NFARealizable
theorem main_sofic : SoficRealizable
theorem main_iff : RealizableIffSofic
```

What the definitions say:

- A **local rule** is Salo's: a finite neighbourhood P ⊆ ℤ and a map Σ^P → Σ. The **nonuniform
  cellular automaton** of a sequence of rules applies rule i at cell i.
- **Realizable through surjectivity** is Salo's definition. There must be a finite state set Σ and
  an assignment π of rules to letters such that the automaton read off from δ is surjective exactly
  when δ ∈ X. As in Salo's paper, π does not have to be injective.
- **Sofic.** A set X ⊆ Δ^ℤ is sofic if X = X_F for a regular language F. Here X_F is the set of
  sequences with no nonempty factor in F, and "regular" is Mathlib's `Language.IsRegular`
  (accepted by a DFA with finitely many states). This is the description of sofic shifts used in
  the note. Every sofic shift has this form, with F the set of nonempty words not in its language.
- **Theorem 1 (`NFARealizable`)** is the quantitative form. It uses a nondeterministic automaton
  `M` with finite state set σ, the language `M.accepts` (Mathlib's `NFA`), 4(|σ| + 1) states and
  neighbourhood {−1, 0, 1}.

## Hypotheses

The main results `main_nfa` and `main_sofic` have **no hypotheses**.

The corollary `main_iff` ("the realizable subshifts are exactly the sofic shifts") assumes the
converse direction, which is a published theorem. It is stated as the named hypothesis
`DFPRealizableImpliesSofic`: over a finite alphabet, every subshift that is realizable through
surjectivity is sofic. This is due to Dennunzio, Formenti and Provillard (LATA 2012, Theorem 10),
and Salo states and reproves it (2014, Section 2 and Proposition 11); it is assumed here in the form stated by Salo. It is not proved here. Once it is assumed, the
corollary follows directly from `main_sofic`.

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints

    'SaloRealizability.main_nfa' depends on axioms: [propext, Classical.choice, Quot.sound]
    'SaloRealizability.main_sofic' depends on axioms: [propext, Classical.choice, Quot.sound]
    'SaloRealizability.main_iff' depends on axioms: [propext, Classical.choice, Quot.sound]

These are Lean's three standard axioms: there is no `sorry`, no `native_decide` and no added axiom.

## The proof in plain words

**States.** A state is a triple (m, u, v). The **marker** m is either `#` or a state of the
automaton. The two **lanes** u and v are bits.

**Rules.** The rule of a letter a copies the marker. A maximal interval of non-`#` markers is
called a **region**. In a region, the markers are a guessed run of the automaton, and each cell
checks its own step of that run against its letter. A cell is **valid** if all of the following
hold:

- if it is the left end of its region, its marker is an initial state;
- if it is not the right end, the next marker is a successor of its marker under its letter;
- if it is the right end, some transition on its letter from its marker reaches an accepting state.

A valid cell XORs each lane bit with the next bit on the cycle u₁ → ⋯ → uₙ → vₙ → ⋯ → v₁ → u₁ of
its region. This cycle is folded onto the two lanes, so radius 1 is enough. Invalid cells and `#`
cells leave their lanes unchanged.

**A forbidden factor makes the map non-surjective.** Suppose δ has a factor w in F. Mark w with an
accepting run of the automaton and put `#` everywhere else. Then every cell of the region is valid.
The outputs of the region's lanes then sum to 0 mod 2, because each lane bit is counted twice.
So the target with a single 1 in the region has no preimage.

**No forbidden factor makes the map surjective.** Since the map is continuous on the compact space
Σ^ℤ, it is enough to hit every target on every finite window [−N, N]. Outside the window we may
choose the markers to be `#`, so all regions are finite. A finite region that is all valid would
carry an accepted word. That is impossible when δ ∈ X, so every region has an invalid cell. The
lane equations are then x(z) = y(z) + x(next z) along the folded cycle. They are solved by
back-substitution, because every walk along the cycle reaches an invalid cell within 4N + 3 steps.

| File | Content |
|---|---|
| `Statement.lean` | definitions and the claims (frozen) |
| `Basic.lean` | factors and automaton runs; the compactness criterion for surjectivity; solving x(z) = y(z) + x(next z) by back-substitution; the parity identity of the folded cycle |
| `Construction.lean` | the states and rules; the non-surjectivity direction; walks along a region; all-valid region ⇒ accepted word; the surjectivity direction; Theorem 1 and the sofic corollary |
| `Main.lean` | the main theorems, checked against the claims by type |

## Deviations from the note and scope

- **Regions are cut at the window boundary.** For surjectivity, the note treats infinite regions
  separately (Lemma 6, by compactness). Here compactness is applied once, to the whole map, and
  only finite regions occur. The construction itself is the one in the note.
- **Empty word.** `forbiddenShift F` looks only at nonempty factors. This matches the note's
  assumption F ⊆ Δ⁺ and does not change the class of sofic shifts.
- **Alphabet.** The main theorems hold for any alphabet type Δ, including the finite alphabets in
  Salo's setting. Finiteness of Δ is used only in the cited converse.
- **Not formalized.**
  - Salo's Question 2: that the three example shifts X₁, X₂, X₃ are realizable. Each is sofic, so
    this follows from `main_sofic` once an automaton is given, but no automaton for them is
    written here.
  - Salo's Question 3: closure of the class under conjugacy. This needs "sofic shifts are closed
    under conjugacy", which is not in Mathlib.
  - The converse "realizable ⇒ sofic", which is a hypothesis (see above).
  - The equivalence between `IsSofic` (X = X_F for a regular F) and other textbook definitions of
    sofic shifts, such as factors of shifts of finite type or labelled-graph presentations. This
    equivalence is standard, but it is not proved here, and the hypothesis
    `DFPRealizableImpliesSofic` is also stated using `IsSofic`. Note that `IsSofic` is literally
    Salo's own definition of sofic in the 2014 paper.
- **Renaming of symbols.** As in Salo's paper, the map π from the alphabet to local rules need not
  be one-to-one. Salo's web page phrases the question "up to renaming symbols"; if that is read as
  requiring a one-to-one π, the Lean result is slightly weaker than that reading. The fix is easy on
  paper but is not formalized here.

## Credits and context

- The construction and the paper proof are from the note "Every sofic ℤ-shift is
  realizable through surjectivity of nonuniform cellular automata" (December 2026). This repository
  formalizes that note.
- The question is from V. Salo, Theoret. Comput. Sci. 559 (2014) 91–107. The converse direction is
  due to A. Dennunzio, E. Formenti and J. Provillard (LATA 2012). The note's closest prior work is
  Salo's Theorem 1 (all SFTs are realizable) and his Lemma 4 (cyclic XOR).

The formalization checks that the proof is correct. It is not itself a claim of novelty.

## The paper

The accompanying note is in `paper/` (PDF and LaTeX source); it is posted as aiXiv:2612.02579 (https://aixiv.online/abs/2612.02579).

## Use of generative AI

The construction and the proof were found by Claude (Anthropic) agents in a human-designed research
program in December 2026, and checked by AI referees. This Lean formalization was also written by a
Claude agent. The formal statement was compared with Salo's definitions by an independent AI
auditor (verdict: faithful, with the caveats above), not by a human expert; readers should check
`SaloRealizability/Statement.lean` themselves. The Lean kernel checks the proof, and anyone can
rerun the check above.

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
