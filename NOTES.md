# Formalization notes

Choices made where the Lean statements differ from, or reconstruct, the text of Bohner and
Peterson, *Dynamic Equations on Time Scales* (2001), Definitions 7.41–7.42, Theorem 7.43 and
Theorem 6.47. Paths refer to this repository. Definitions taken from the core library
(`TimeScale.IsDense`, `TimeScale.Symplectic.HasNoFocalPoints`, `TimeScale.Symplectic.IsDisconjugate`)
are the book's, unchanged: a dense point is left-dense **and** right-dense (Definition 1.1).

## 1. Reid's roundabout theorem (Definitions 7.41–7.42, Theorem 7.43)

The book quotes Theorem 7.43 without proof and refers to Hilscher. Lean proves (iii) ⇔ (iv) ⇒ (i)
(`TimeScale.Symplectic.reid_iii_iff_iv`, `TimeScale.Symplectic.isPosDefSymp_of_conjoinedBasis`,
`TimeScale.Symplectic.isPosDefSymp_of_isRiccatiSolOn`, in `ReidRoundabout/Roundabout.lean`
and `RoundaboutPicone.lean`), by Picone's identity as in the proof of Theorem 5.57. Choices:
- **Intervals.** The intervals in (iii) and (iv) are garbled in our copy. Lean reads (iii) as:
  a conjoined basis `(X; U)` with `X` invertible on `[a, b]` and `X (X^σ)⁻¹ B ≥ 0` on `[a, b)`
  (`TimeScale.Symplectic.HasNoFocalPointsIcc`). This implies "no focal points in `(a, b]`" in
  the sense of Definition 7.39 (`TimeScale.Symplectic.HasNoFocalPointsIcc.hasNoFocalPoints`).
  Lean reads (iv) as: `Q` Hermitian on `[a, b]`, continuous on `T ∩ [a, b]`, `I + μ (A + B Q)`
  invertible and `(I + μ (A + B Q))⁻¹ B ≥ 0` on `[a, b)`
  (`TimeScale.Symplectic.IsRiccatiSolOn`).
- **Derivative of `Q` at `a`.** `IsRiccatiSolOn` asks for the `Δ`-derivative of `Q` in `T` at
  each `t ∈ [a, b)`. At a left-dense `a` this also involves `Q` to the left of `a`. The
  `Q = U X⁻¹` built from (iii) has this property, so (iii) ⇔ (iv) holds as stated.
- **Admissible pairs.** `TimeScale.Symplectic.IsAdmissibleSymp` takes the derivative `x'` of
  `x` as an argument and uses one common partition of `[a, b]` for `x ∈ C¹_prd` and
  `u ∈ C_prd`. The book's `ℳ z ≢ 0` is "`x(t) ≠ 0` for some `t ∈ T ∩ [a, b]`".
- **Proof of (iv) ⇒ (iii).** `A + B Q` is regressive only on `[a, b)`, so Lean solves
  `X^Δ = (A + B Q) X` on the time scale `T ∩ [a, b]` (where `μ(b) = 0`), using an
  rd-continuous version of `A + B Q` there. For this, `ReidRoundabout/RestrictIcc.lean` copies
  `exists_isRdContinuous_restrictIcc`, which is private in `TimeScales/DeltaIntegral.lean`.
- **(i) ⇒ (ii)** (`TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp`, in
  `ReidRoundabout/RoundaboutDisconj.lean`). Lean proves the three conditions of
  Definition 7.39 for the principal solution at `a` with test pairs built from it:
  invertibility at dense points (using dense normality,
  `TimeScale.Symplectic.IsDenseNormal`, Definition 7.42), the kernel condition, and
  `X̂ X̂†(σ) B ≥ 0` at right-scattered points. At right-dense points of `(a, b)` this theorem
  takes `X̂ X̂† B ≥ 0` as a hypothesis (`hLeg`).
- **Legendre condition** (`TimeScale.Symplectic.posSemidef_B_of_isPosDefSymp`, in
  `ReidRoundabout/RoundaboutLegendre.lean`): if `ℱ > 0`, `(X; U)` is a conjoined basis
  and `X(t)` is invertible at a right-dense `t ∈ [a, b)`, then `B(t) ≥ 0`. Hilscher cites
  this from Došlý and Hilscher (2001, Remark 12), whose proof uses polynomial test functions.
  Lean uses a different proof: piecewise constant `w = c_k (det X^σ) d` on `n + 1` short
  intervals to the right of `t`, with `c` chosen so that `x = X ∫ (X^σ)⁻¹ B w` returns to `0`,
  and Picone's identity. The adjugate in `(det X^σ)(X^σ)⁻¹ = adj X^σ` keeps the test
  functions rd-continuous on all of `T`.
- **(i) ⇒ (ii) under normality**
  (`TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp_of_normal`). Lean asks that (7.2) be
  dense normal on `[a, s]` for every `s ∈ (a, b]` that is dense **or right-dense**. At a
  right-dense `t` this makes `X̂(t)` invertible, so `hLeg` reduces to `B(t) ≥ 0`, which the
  Legendre condition supplies. Hilscher's "dense point" means left-dense or right-dense, so
  this hypothesis is weaker than the paper's dense normality.
- **(i) ⇒ (iii)** (`TimeScale.Symplectic.exists_conjoinedBasis_of_isPosDefSymp`, with
  `TimeScale.Symplectic.reid_i_iff_iii`, in `ReidRoundabout/RoundaboutPerturb.lean`).
  Hilscher proves (ii) ⇒ (iii) with the conjoined basis `X(a) = ε I`, `U(a) = I` and
  positivity results for general boundary conditions that rest on the extended Picone
  identity with Moore–Penrose inverses. Lean starts from (i) instead and needs neither that
  identity nor normality: a Wronskian argument shows every reachable `x(a)` (with `x(b) = 0`)
  lies in `Im X̌(a)` for the principal solution `Ž` at `b`, and subtracting `Ž c` gives
  `ℱ(z) + |x(a)|² / ε > 0` for small `ε`. The cutoff and jump test pairs of (i) ⇒ (ii)
  (`TimeScale.Symplectic.exists_jump_solution`, for any solution) and the Legendre condition
  then show that `X` is invertible on `[a, b]` with `X (X^σ)⁻¹ B ≥ 0` on `[a, b)`.
- **(ii) ⇒ (i)** (`TimeScale.Symplectic.isPosDefSymp_of_isDisconjugate`, in
  `ReidRoundabout/RoundaboutJacobi.lean`). Lean asks, in addition to disconjugacy, that
  the principal solution `X̂(t)` at `a` be invertible at every `t ∈ (a, b]` that is left-dense
  **or** right-dense. Definition 7.39 asks this only at points that are both, and
  with that alone the implication is false. Counterexample: `T = [0, 1] ∪ {2}`, `a = 0`,
  `b = 2`, and the Sturm–Liouville equation `x^ΔΔ + π² x^σ = 0` written as (7.2). On `[0, 1]`
  the principal solution is `X̂(t) = -sin(πt)/π`, which vanishes only at the left-dense,
  right-scattered point `1`. It has no focal points in `(0, 2]` in Lean's sense (the kernel
  and positivity conditions hold at `1` because `X̂(1) = 0`), but the pair `x = sin(πt)` on
  `[0, 1]`, `x(2) = 0`, `u = π cos(πt)` on `[0, 1)`, `u(1) = 0` is admissible with `ℱ = 0`.
  Hilscher (2001) and Došlý and Hilscher (2001) read "dense" as left-dense or right-dense,
  and then the extra hypothesis is part of disconjugacy. Under dense normality at the
  left-dense points and at the points with `σ(s) = s`, the extra hypothesis follows from (i),
  and Lean proves (i) ⇔ (ii) in that form (`TimeScale.Symplectic.reid_i_iff_ii`).
  The proof avoids Došlý and Hilscher's extended Picone identity: a Picone identity with
  Moore–Penrose inverses at right-scattered points (`TimeScale.Symplectic.picone_scattered`)
  and the induction principle give `x* U X† x |_α^t ≤ ∫_α^t z* W z` whenever
  `x(α) ∈ Im X(α)` (`TimeScale.Symplectic.piconeP_le_deltaIntegral`). At a right-dense `a`,
  Lean subtracts the solution `Z̃ d` of the associated basis that matches `x` at `α > a` and
  lets `α → a` (`TimeScale.Symplectic.piconeP_le_of_noFocal`).

## 2. Theorem 6.47

**Theorem 6.47** (`TimeScale.Inequalities.HamHyp.isDisconjugate`, in
`ReidRoundabout/HamiltonianDisconj.lean`). As the book indicates, the proof goes
through positive definiteness of the functional (`TimeScale.Inequalities.HamHyp.isPosDefSymp`)
and the implication (i) ⇒ (ii) of Theorem 7.43 (note 1). Choices:
- "Disconjugate" is Definition 7.39 for (6.12) written as the symplectic system with
  `S = (ΛA ΛB; -GΛ, -μGΛB - A*)`, `Λ = (I - μA)⁻¹` (Example 7.21).
- The book's hypothesis refers to "the notation from Theorem 6.45", whose `λ` depends on the
  maximum point `c` of a solution. Lean asks, for every `c ∈ (a, b)`, that `F(b, c)` and
  `F(c, a)` be invertible and `∫_a^b ν < 4 / λ_c` with `λ_c` the largest eigenvalue of
  `∫_a^b W*(t, c) B W(t, c) Δt`.
- Theorem 7.43 assumes dense normality, and the book's Theorem 6.47 states none. Lean asks
  that (6.12) be dense normal on `[a, s]` for every dense or right-dense `s ∈ (a, b]`, the
  hypothesis of `TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp_of_normal` (note
  1).
- Lemma 6.43 is reproved for the piecewise admissible pairs of Definition 7.41
  (`TimeScale.Inequalities.HamHyp.qf_inv_le_of_admissible`).

