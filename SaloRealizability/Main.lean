import SaloRealizability.Construction

/-!
# Main results, checked against the frozen statements by type
-/

namespace SaloRealizability

/-- Theorem 1 (quantitative): `X_F` for `F` accepted by an NFA with state set `σ` is realizable
through surjectivity with `4 (|σ| + 1)` states and radius-1 rules. -/
theorem main_nfa : NFARealizable := nfaRealizable

/-- Every sofic ℤ-shift is realizable through surjectivity (answer to Salo's Question 1 /
Q62356761). -/
theorem main_sofic : SoficRealizable := soficRealizable

/-- Assuming the cited converse (Dennunzio–Formenti–Provillard), realizable = sofic. -/
theorem main_iff : RealizableIffSofic := realizableIffSofic

end SaloRealizability
