// Save as finalproof.typ and compile with:
//   typst compile finalproof.typ

#let bg-base    = rgb("#090a0f")
#let bg-panel   = rgb("#0f1219")
#let bg-elev    = rgb("#141822")
#let fg-primary = rgb("#e6e8ee")
#let fg-muted   = rgb("#8e95a8")
#let gold       = rgb("#d4af37")
#let gold-soft  = rgb("#b89635")
#let gold-dim   = rgb("#4a3f1d")
#let line-dim   = rgb("#1e2330")

#set page(
  paper: "a4",
  fill: bg-base,
  margin: (x: 1.55cm, y: 1.75cm),
  numbering: "01",
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 7.5pt, fill: fg-muted, tracking: 0.08em)
      #upper[IMO 2008 · Problem 05 · Formal Proof Walkthrough]
      #h(1fr)
      #text(fill: gold-soft)[`2008IMOP5.agda`]
      #v(3pt)
      #line(length: 100%, stroke: 0.4pt + line-dim)
    ]
  },
  footer: context {
    set text(size: 7.5pt, fill: fg-muted, tracking: 0.1em)
    line(length: 100%, stroke: 0.4pt + line-dim)
    v(4pt)
    [MATHEMATICS / DEPENDENT TYPE THEORY]
    h(1fr)
    text(fill: gold)[#counter(page).display("01 / 01", both: true)]
  },
)

#set text(
  font: ("Inter", "SF Pro Text", "Libertinus Serif", "DejaVu Sans"),
  size: 9.2pt,
  fill: fg-primary,
  lang: "en",
)
#set par(leading: 0.65em, justify: true)
#set heading(numbering: "01.1")

#show raw: set text(
  font: ("JetBrains Mono", "JuliaMono", "Fira Code", "DejaVu Sans Mono", "New Computer Modern Math"),
  size: 7.55pt,
  fill: rgb("#e5dfd0"),
)

#show heading.where(level: 1): it => {
  v(1.1em)
  block(
    width: 100%,
    below: 0.65em,
    stroke: (bottom: 0.6pt + gold-dim),
    inset: (bottom: 5pt),
  )[
    #set text(size: 11.5pt, weight: "semibold", fill: gold, tracking: 0.06em)
    #upper(it)
  ]
}

#show heading.where(level: 2): it => {
  v(0.35em)
  block(below: 0.45em)[
    #set text(size: 9.8pt, weight: "semibold", fill: rgb("#f3e5ab"))
    #it
  ]
}

// Minimalist dark-and-gold components
#let spec-block(label, body, accent: gold) = block(
  width: 100%,
  breakable: true,
  fill: bg-panel,
  stroke: (left: 1.5pt + accent, rest: 0.4pt + line-dim),
  inset: (x: 12pt, y: 10pt),
  below: 0.9em,
)[
  #text(size: 7.3pt, weight: "semibold", fill: accent, tracking: 0.12em)[#upper(label)]
  #v(3pt)
  #body
]

#let agda-box(code) = block(
  width: 100%,
  breakable: true,
  fill: bg-panel,
  stroke: (left: 1.5pt + gold-soft, rest: 0.4pt + line-dim),
  inset: (x: 10pt, y: 8pt),
  below: 0.45em,
)[#raw(code.trim("\n"), block: true)]

#let agda-note(body) = block(
  width: 100%,
  breakable: true,
  inset: (left: 6pt, top: 2pt, bottom: 2pt),
  stroke: (left: 0.8pt + gold-dim),
)[
  #set text(size: 8.3pt, fill: fg-muted)
  #text(fill: gold-soft, weight: "semibold")[Note · ]
  #body
]

#let side-by-side(math-col, agda-col) = block(
  width: 100%,
  breakable: true,
  below: 1.05em,
)[
  #grid(
    columns: (1fr, 1.2fr),
    column-gutter: 1.3em,
    [
      #block(
        width: 100%,
        breakable: true,
        inset: (top: 2pt, right: 2pt),
      )[#math-col]
    ],
    [
      #agda-col
    ],
  )
]

// ── Header / Title ──────────────────────────────────────────────────────
#v(0.2em)
#line(length: 42pt, stroke: 1.5pt + gold)
#v(0.5em)
#text(size: 7.8pt, fill: gold-soft, tracking: 0.16em, weight: "semibold")[
  IMO 2008 // PROBLEM 05 // FORMALIZATION WALKTHROUGH
]
#v(0.2em)
#text(size: 19pt, weight: "bold", fill: fg-primary, tracking: -0.01em)[
  Lamps, Parity, and the $psi$-Preimage Proof
]
#v(0.25em)
#text(size: 9.5pt, fill: fg-muted)[
  A parallel reading of the classical combinatorial proof and its constructive verification in `2008IMOP5.agda`.
]
#v(0.8em)

#spec-block([Problem Statement])[
  Let $n$ and $k$ be positive integers with $k >= n$ and $k - n$ even. Consider $2n$ lamps labelled $1, dots, 2n$, initially all OFF. In a sequence of $k$ steps, one lamp is toggled at each step.
  - Let $N$ be the number of $k$-step sequences leaving lamps $1, dots, n$ ON and lamps $n+1, dots, 2n$ OFF.
  - Let $M$ be the number of such sequences that #emph[never] toggle any of the lamps $n+1, dots, 2n$.

  Prove that $N / M = 2^(k - n)$ — equivalently, $N = 2^(k - n) dot M$ with $M > 0$.
]

#heading(numbering: none)[Agda Primer]

Agda is both a functional programming language and a proof assistant built on dependent type theory. Under the #emph[Curry–Howard correspondence], a *type* represents a mathematical proposition (or set), and a *program* of that type is its proof (or an element of that set). Type-checking the file verifies every step mechanically.

#table(
  columns: (auto, 1fr, 1.15fr),
  stroke: (x, y) => if y == 0 { (bottom: 0.8pt + gold) } else { (bottom: 0.4pt + line-dim) },
  fill: (_, y) => if y == 0 { bg-elev } else if calc.odd(y) { bg-base } else { bg-panel },
  inset: (x: 7pt, y: 5.5pt),
  [#text(fill: gold, size: 8pt, tracking: 0.08em)[*SYNTAX*]],
  [#text(fill: gold, size: 8pt, tracking: 0.08em)[*MEANING*]],
  [#text(fill: gold, size: 8pt, tracking: 0.08em)[*EXAMPLE*]],
  [`x : T`], [`x` has type `T`], [`n : ℕ` states that $n$ is a natural number.],
  [`A → B`], [Function from `A` to `B` (implication)], [`Even d → 0 < M-count n (n + d)` reads "if $d$ is even, then $M > 0$".],
  [`∀ {n} → ...`], [Universal quantification (`{n}` is inferred)], [`∀ {n k} → ...` quantifies over $n$ and $k$ implicitly.],
  [`Set`], [Universe of types / propositions], [`LampState : ℕ → Set` maps $n$ to the type of $2n$-lamp states.],
  [`x ≡ y`], [Propositional equality], [`refl` proves `x ≡ x` when both sides compute to the same value.],
  [`Fin m`], [The finite set $\{0, 1, dots, m - 1\}$], [0-indexed lamp labels: `Fin (n + n)` is $\{0, dots, 2n - 1\}$.],
  [`Vec A m`], [List of `A` of exact length `m`], [`Vec Bool (n + n)` holds $2n$ booleans; `[]` is empty, `x ∷ xs` prepends `x`.],
  [`a ∸ b`], [Truncated subtraction on `ℕ`: $max(a - b, 0)$], [`3 ∸ 5` computes to `0`.],
  [`j ↑ˡ r` / `m ↑ʳ j`], [Inject `Fin m` left or right into `Fin (m + r)`], [`j ↑ˡ n` is lamp $j$ in the 1st half; `n ↑ʳ j` is lamp $n + j$ in the 2nd half.],
  [`data ...`], [Inductive type or relation], [`Even`, `Bool`, `List`, and membership `_∈_` are defined inductively.],
  [`begin ... ∎`], [Equational proof chain], [`x ≡⟨ p ⟩ y ≡⟨ q ⟩ z ∎` chains equality proofs `p` and `q`.],
  [`()`], [Absurd pattern], [Discharges an impossible case, such as a value of type `Fin 0`.],
)

#v(0.5em)
#spec-block([Convention & Scope], accent: gold-soft)[
  Agda uses *0-indexing*: lamps $0, dots, n-1$ form the first half, and $n, dots, 2n-1$ form the second half. The formalization proves $N = 2^(k ∸ n) dot M$ unconditionally for all $n, k in NN$ (both counts vanish when $k < n$ or $k - n$ is odd), and then specializes to the official IMO hypotheses and proves $M > 0$.
]

// =========================================================================
= Modeling Lamps, Switches, and Sequences
// =========================================================================

#side-by-side[
  == Lamp States
  A configuration of $2n$ lamps is a boolean vector of length $2n$ (`false` = OFF, `true` = ON).
  - *Initial state*: `falses (n + n)` (all OFF).
  - *Target state*: `trues n ++ falses n` (first $n$ ON, last $n$ OFF).
][
  #agda-box("
LampState : ℕ → Set
LampState n = Vec Bool (n + n)

falses : (m : ℕ) → Vec Bool m
falses zero    = []
falses (suc m) = false ∷ falses m

trues : (m : ℕ) → Vec Bool m
trues zero    = []
trues (suc m) = true ∷ trues m

initState : (n : ℕ) → LampState n
initState n = falses (n + n)

targetState : (n : ℕ) → LampState n
targetState n = trues n ++ falses n
")
  #agda-note[
    Indexing `Vec Bool (n + n)` by length prevents out-of-bounds states at compile time.
  ]
]

#side-by-side[
  == Switching Operations
  A $k$-step sequence chooses one lamp $i in \{0, dots, 2n-1\}$ at each step and applies boolean negation (`not`). `runSeq` folds the sequence across the lamp vector from left to right.
][
  #agda-box("
flipAt : ∀ {m} → Fin m → (Bool → Bool) → Vec Bool m → Vec Bool m
flipAt zero    f (x ∷ xs) = f x ∷ xs
flipAt (suc i) f (x ∷ xs) = x ∷ flipAt i f xs

toggleLamp : ∀ {n} → Fin (n + n) → LampState n → LampState n
toggleLamp {n} i s = flipAt {m = n + n} i not s

StepSeq : ℕ → ℕ → Set
StepSeq n k = Vec (Fin (n + n)) k

runSeq : ∀ {n k} → LampState n → StepSeq n k → LampState n
runSeq {n} {zero}  s []       = s
runSeq {n} {suc k} s (i ∷ is) =
  runSeq {n = n} {k = k} (toggleLamp {n = n} i s) is
")
  #agda-note[
    Simultaneous recursion on `Fin m` and `Vec Bool m` makes the `[]` branch unreachable, so no runtime bounds checks are needed.
  ]
]

#side-by-side[
  == Admissibility Predicates
  - `isSecondHalf i` tests $i >= n$ (lamps $n, dots, 2n-1$).
  - `validN is` checks whether running `is` from `initState n` equals `targetState n`.
  - `onlyFirstB is` checks that no step in `is` lies in the second half.
  - `validM is` is the conjunction of `validN is` and `onlyFirstB is`.
][
  #agda-box("
isSecondHalf : ∀ {n} → Fin (n + n) → Bool
isSecondHalf {n} i = does (n ≤? toℕ i)

eqVec : ∀ {m} → Vec Bool m → Vec Bool m → Bool
eqVec []       []       = true
eqVec (x ∷ xs) (y ∷ ys) = andB (eqBool x y) (eqVec xs ys)

onlyFirstB : ∀ {n k} → StepSeq n k → Bool
onlyFirstB {n} {zero}  []       = true
onlyFirstB {n} {suc k} (i ∷ is) =
  andB (not (isSecondHalf {n = n} i)) (onlyFirstB {n = n} {k = k} is)

validN : ∀ {n k} → StepSeq n k → Bool
validN {n} {k} is = eqVec (runSeq {n = n} {k = k} (initState n) is) (targetState n)

validM : ∀ {n k} → StepSeq n k → Bool
validM {n} {k} is = andB (validN {n = n} {k = k} is) (onlyFirstB {n = n} {k = k} is)
")
  #agda-note[
    `n ≤? toℕ i` yields a proof-carrying `Dec` value (`yes` or `no`), which `does` projects to `Bool`. Helper lemmas in Section 8.1 invert `does` back into order proofs.
  ]
]

// =========================================================================
= Finite Enumeration and Counting
// =========================================================================

#side-by-side[
  == Explicit Enumeration of $N$ and $M$
  Rather than working with abstract set cardinalities, the formalization builds the list `allSeq n k` of all $(2n)^k$ sequences of length $k$ and defines `N-count` and `M-count` via `countBy`.
][
  #agda-box("
allFin : (m : ℕ) → List (Fin m)
allFin zero    = nil
allFin (suc m) = cons zero (mapL suc (allFin m))

allSeq : (n k : ℕ) → List (StepSeq n k)
allSeq n zero    = cons [] nil
allSeq n (suc k) =
  concatMapL
    (λ (i : Fin (n + n)) → mapL (λ (is : StepSeq n k) → i ∷ is) (allSeq n k))
    (allFin (n + n))

countBy : ∀ {A : Set} → (A → Bool) → List A → ℕ
countBy p nil         = zero
countBy p (cons x xs) with p x
... | true  = suc (countBy p xs)
... | false = countBy p xs

N-count : ℕ → ℕ → ℕ
N-count n k = countBy (validN {n = n} {k = k}) (allSeq n k)

M-count : ℕ → ℕ → ℕ
M-count n k = countBy (validM {n = n} {k = k}) (allSeq n k)
")
  #agda-note[
    The `with p x` clause pattern-matches on the computed boolean `p x`, incrementing the accumulator only on `true`.
  ]
]

// =========================================================================
= Parity
// =========================================================================

#side-by-side[
  == Inductive Evenness
  A natural number is even if it is $0$ (`evenZ`) or $m + 2$ for an even $m$ (`evenS`). Structural induction on this predicate immediately gives `even+even`.
][
  #agda-box("
data Even : ℕ → Set where
  evenZ : Even zero
  evenS : ∀ {m} → Even m → Even (suc (suc m))

even+even : ∀ {a b} → Even a → Even b → Even (a + b)
even+even evenZ      eb = eb
even+even (evenS ea) eb = evenS (even+even ea eb)
")
  #agda-note[
    `Even 4` is inhabited by `evenS (evenS evenZ)`, whereas `Even 3` has no constructors that apply (an empty type).
  ]
]

// =========================================================================
= The $psi$ Projection and Fiber Decomposition
// =========================================================================

#spec-block([Proof Architecture])[
  Define a projection $psi$ mapping every $k$-step sequence to a first-half sequence by folding each second-half switch $n + j$ down to $j$. We establish two facts:
  1. A sequence `is` is $N$-valid iff $psi("is")$ is $M$-valid and every second-half lamp is toggled an even number of times.
  2. Each $M$-valid sequence $tau$ has exactly $2^(k - n)$ preimages under $psi$ that are $N$-valid.

  Summing $2^(k - n)$ over all $M$ valid choices of $tau$ yields $N = 2^(k - n) dot M$.
]

#side-by-side[
  == Splitting `Fin (n + n)` and Defining $psi$
  Every lamp index $i in \{0, dots, 2n-1\}$ decomposes uniquely into:
  - `halfIdx i` $in \{0, dots, n-1\}$ (lamp index modulo $n$),
  - `flagIdx i` $in \{"false", "true"\}$ (first half vs. second half).

  Conversely, `liftSeq τ bs` reconstructs a `StepSeq n k` from $tau in \{0, dots, n-1\}^k$ and $"bs" in \{"false", "true"\}^k$. The map $psi$ keeps `halfIdx` and resets every flag to `false`:
  $ psi("liftSeq" tau "bs") = "liftSeq" tau ("falses" k). $
][
  #agda-box("
halfIdx : ∀ {n} → Fin (n + n) → Fin n
halfIdx {n} i = [ id , id ]′ (splitAt n i)

flagIdx : ∀ {n} → Fin (n + n) → Bool
flagIdx {n} i = [ const false , const true ]′ (splitAt n i)

foldIdx : ∀ {n} → Fin (n + n) → Fin (n + n)
foldIdx {n} i = halfIdx {n} i ↑ˡ n

ψ : ∀ {n k} → StepSeq n k → StepSeq n k
ψ {n} = map (foldIdx {n})

liftStep : ∀ {n} → Fin n → Bool → Fin (n + n)
liftStep {n} j false = j ↑ˡ n
liftStep {n} j true  = n ↑ʳ j

liftSeq : ∀ {n k} → Vec (Fin n) k → Vec Bool k → StepSeq n k
liftSeq []          []       = []
liftSeq {n} (j ∷ τ) (b ∷ bs) = liftStep {n} j b ∷ liftSeq τ bs
")
  #agda-note[
    `splitAt n i` returns `Fin n ⊎ Fin n`, and `[ f , g ]′` eliminates the sum. Lemmas `lift-reconstruct` and `ψ-reconstruct` prove the bijection between `StepSeq n k` and pairs `(τ, bs)`.
  ]
]

// =========================================================================
= Re-Indexing Sums over Fibers
// =========================================================================

#side-by-side[
  == From `countBy` to Double Sums
  Replacing `countBy` with natural-number summation `sumN f xs` $= sum_(x in "xs") f(x)$ allows algebraic manipulation (linearity and pulling out constants). Re-indexing `allSeq n k` by `(τ, bs)` yields:
  $ sum_("is" in "allSeq") P("is") = sum_(tau) sum_("bs") P("liftSeq" tau "bs"). $

  When $P = "validM"$, only `"bs" = "falses" k` survives, proving `M-count-eq`: $M$ counts all $tau$ satisfying $"runFlip" ("falses" n) tau = "trues" n$.
][
  #agda-box("
sumN : ∀ {A : Set} → (A → ℕ) → List A → ℕ
sumN _ nil         = 0
sumN f (cons x xs) = f x + sumN f xs

sumN-allSeq-ψ :
  ∀ n k (P : StepSeq n k → ℕ) →
  sumN P (allSeq n k)
  ≡ sumN (λ τ → sumN (λ bs → P (liftSeq τ bs)) (allBools k)) (allFirstSeq n k)

M-count-eq :
  ∀ n k →
  M-count n k
  ≡ sumN (λ τ → if eqVec (runFlip (falses n) τ) (trues n) then 1 else 0)
         (allFirstSeq n k)
")
  #agda-note[
    Section 8.3 supplies the sum algebra (`sumN-append`, `sumN-map`, `sumN-concatMap`, `sumN-+`, `sumN-*ˡ`) and splits sums over $2n$ into sums over $n$ (`sumN-allFin2`).
  ]
]

// =========================================================================
= The XOR Invariant
// =========================================================================

#side-by-side[
  == Decoupling the Two Halves
  Split the lamp state into $s_1 "++" s_2$. Under `liftSeq τ bs`:
  - $s_1$ is updated only by steps with `b = false` (`runCond false`).
  - $s_2$ is updated only by steps with `b = true` (`runCond true`).

  At every step $t$, lamp $tau[t]$ toggles in *either* $s_1$ *or* $s_2$, never both. Hence their bitwise XOR satisfies:
  $ "xorVec" s_1 s_2 = "runFlip" ("falses" n) tau $
  completely independent of `"bs"`.
][
  #agda-box("
runFlip : ∀ {m k} → Vec Bool m → Vec (Fin m) k → Vec Bool m
runFlip s []      = s
runFlip s (j ∷ τ) = runFlip (flipAt j not s) τ

runCond : ∀ {m k} → Bool → Vec Bool m → Vec (Fin m) k → Vec Bool k → Vec Bool m
runCond _    s []      []       = s
runCond flag s (j ∷ τ) (b ∷ bs) with eqBool b flag
... | true  = runCond flag (flipAt j not s) τ bs
... | false = runCond flag s τ bs

xorVec-runCond :
  ∀ {n k} (s₁ s₂ : Vec Bool n) (τ : Vec (Fin n) k) (bs : Vec Bool k) →
  xorVec (runCond false s₁ τ bs) (runCond true s₂ τ bs)
  ≡ runFlip (xorVec s₁ s₂) τ
")
]

#side-by-side[
  == Characterization of $N$-Validity
  If `liftSeq τ bs` reaches `trues n ++ falses n`, then $s_2 = "falses" n$. Substituting $s_2 = "falses" n$ into the XOR invariant forces:
  $ s_1 = s_1 xor "falses" n = s_1 xor s_2 = "runFlip" ("falses" n) tau. $

  Thus `liftSeq τ bs` is $N$-valid iff:
  1. $"runFlip" ("falses" n) tau = "trues" n$ ($psi("liftSeq" tau "bs")$ is $M$-valid), and
  2. $"runCond true" ("falses" n) tau "bs" = "falses" n$ (every second-half lamp ends OFF).
][
  #agda-box("
validN-lift :
  ∀ {n k} (τ : Vec (Fin n) k) (bs : Vec Bool k) →
  validN {n} (liftSeq τ bs)
  ≡ andB (eqVec (runFlip (falses n) τ) (trues n))
         (eqVec (runCond true (falses n) τ bs) (falses n))
")
  #agda-note[
    It follows immediately (`ψ-valid`) that every $N$-valid sequence maps under `ψ` to an $M$-valid sequence.
  ]
]

// =========================================================================
= Counting Preimages per Fiber
// =========================================================================

#spec-block([Mechanism for $n = 2, k = 4$], accent: gold-soft)[
  Take $tau = [0, 1, 0, 0]$ (which turns both lamps ON) and initial second-half state $s = ["F", "F"]$. Scanning left to right to choose flags $b_1, b_2, b_3, b_4$:
  - Step 1 ($tau[0] = 0$): Lamp $0$ reappears in the tail $[1, 0, 0]$. Either choice of $b_1$ can be corrected later ($times 2$).
  - Step 2 ($tau[1] = 1$): Final occurrence of lamp $1$. Exactly one choice of $b_2$ leaves lamp $1$ OFF ($times 1$).
  - Step 3 ($tau[2] = 0$): Lamp $0$ reappears in $[0]$. Both choices of $b_3$ survive ($times 2$).
  - Step 4 ($tau[3] = 0$): Final occurrence of lamp $0$. Exactly one choice of $b_4$ turns it OFF ($times 1$).

  Count: $2 times 1 times 2 times 1 = 2^(4 - 2) = 4$. In general, each of the $n$ lamps has one final occurrence ($times 1$) and the other $k - n$ steps double the count ($times 2$).
]

#side-by-side[
  == Support of $tau$
  `supp τ` marks which lamps appear at least once in $tau$, and `subset s v` tests $s subset.eq v$. Any lamp absent from $tau$ remains unchanged (`runFlip-untouched`). Since an $M$-valid $tau$ flips all $n$ lamps from OFF to ON, it must touch every lamp:
  $ "supp" tau = "trues" n, quad |"supp" tau| = n. $
][
  #agda-box("
supp : ∀ {n k} → Vec (Fin n) k → Vec Bool n
supp {n} []      = falses n
supp     (j ∷ τ) = setTrueAt j (supp τ)

subset : ∀ {m} → Vec Bool m → Vec Bool m → Bool
subset []           []           = true
subset (false ∷ xs) (_     ∷ ys) = subset xs ys
subset (true  ∷ _)  (false ∷ _)  = false
subset (true  ∷ xs) (true  ∷ ys) = subset xs ys

runFlip-trues→supp :
  ∀ {n k} (τ : Vec (Fin n) k) →
  runFlip (falses n) τ ≡ trues n → supp τ ≡ trues n
")
]

#side-by-side[
  == The Fiber-Counting Lemma (`count-lift`)
  For any $tau$ of length $k$ and any initial second-half state $s$, the number of flag vectors `"bs"` driving $s$ to `"falses" n` is:
  $ cases(2^(k - |"supp" tau|) & "if" s subset.eq "supp" tau\,, 0 & "otherwise".) $

  *Induction on $tau$*:
  - *Base ($tau = []$)*: Only `"bs" = []` exists, succeeding iff $s = "falses" n$, giving $2^0 = 1$ or $0$.
  - *Step (`j ∷ τ'`)*: Split by the first flag (`false` preserves $s$, `true` flips $s[j]$):
    - If $j in "supp" tau'$: both branches agree on inclusion in $v = "supp" tau'$, doubling the count: $2^(k' - c) + 2^(k' - c) = 2^((1+k') - c)$.
    - If $j in.not "supp" tau'$: $|"supp"|$ increases to $c + 1$. Looking at $s[j]$ (`false` vs. `true`), exactly one branch leaves lamp $j$ OFF, preserving $2^(k' - c) = 2^((1+k') - (1+c))$.

  Evaluating at $s = "falses" n$ with $|"supp" tau| = n$ yields `N-fiber-count`: every $M$-valid $tau$ has $2^(k ∸ n)$ valid preimages.
][
  #agda-box("
count-lift :
  ∀ {n k} (τ : Vec (Fin n) k) (s : Vec Bool n) →
  countBy (λ bs → eqVec (runCond true s τ bs) (falses n)) (allBools k)
  ≡ (if subset s (supp τ) then pow2 (k ∸ countTrues (supp τ)) else 0)

N-fiber-count :
  ∀ {n k} (τ : Vec (Fin n) k) →
  sumN (λ bs → if validN {n} (liftSeq τ bs) then 1 else 0) (allBools k)
  ≡ (if eqVec (runFlip (falses n) τ) (trues n) then pow2 (k ∸ n) else 0)
")
  #agda-note[
    Generalizing `count-lift` to an arbitrary state `s` is necessary so the induction hypothesis applies after `b = true` changes `s` to `flipAt j not s`.
  ]
]

// =========================================================================
= Main Theorem, Vanishing Cases, and Positivity
// =========================================================================

#side-by-side[
  == The Counting Relation
  Summing `N-fiber-count` over all $tau in "allFirstSeq" n k$ and factoring out $2^(k ∸ n)$ gives:
  $ N(n, k) = 2^(k ∸ n) dot M(n, k) $
  for all $n, k in NN$. The IMO statements `imo-2008-p5` and `imo-2008-p5-+` are immediate specializations.
][
  #agda-box("
count-relation : ∀ n k → N-count n k ≡ pow2 (k ∸ n) * M-count n k

imo-2008-p5 :
  ∀ n k → n ≤ k → Even (k ∸ n) → N-count n k ≡ pow2 (k ∸ n) * M-count n k
imo-2008-p5 n k _ _ = count-relation n k

imo-2008-p5-+ :
  ∀ n d → Even d → N-count n (n + d) ≡ pow2 d * M-count n (n + d)
imo-2008-p5-+ n d _ =
  subst (λ r → N-count n (n + d) ≡ pow2 r * M-count n (n + d))
        (+-∸-cancel n d)
        (count-relation n (n + d))
")
]

#side-by-side[
  == Necessity of $n <= k$ and Even $k - n$
  1. *Length bound ($n <= k$)*: Each step turns ON at most one lamp, so reaching $n$ ON lamps requires $k >= n$ (`τ-n≤k`).
  2. *Parity (`Even (k ∸ n)`)*: Each toggle changes `(steps) + (ON lamps)` by $0$ or $2$. Moving from $0 + 0$ to $k + n$ forces $k + n$ (and hence $k - n$) to be even (`τ-even`).

  Whenever $k < n$ or $k - n$ is odd, both $M = 0$ and $N = 0$. Multiplying by $2^n$ removes truncated subtraction altogether: $2^n N = 2^k M$ (`count-relation-exact`).
][
  #agda-box("
τ-n≤k  : ∀ {n k} (τ : Vec (Fin n) k) → eqVec (runFlip (falses n) τ) (trues n) ≡ true → n ≤ k
τ-even : ∀ {n k} (τ : Vec (Fin n) k) → eqVec (runFlip (falses n) τ) (trues n) ≡ true → Even (k ∸ n)

M-count-zero-below : ∀ n k → k < n → M-count n k ≡ 0
M-count-zero-odd   : ∀ n k → ¬ Even (k ∸ n) → M-count n k ≡ 0
N-count-zero-below : ∀ n k → k < n → N-count n k ≡ 0
N-count-zero-odd   : ∀ n k → ¬ Even (k ∸ n) → N-count n k ≡ 0

count-relation-exact : ∀ n k → pow2 n * N-count n k ≡ pow2 k * M-count n k
")
]

#side-by-side[
  == Positivity Witness ($M > 0, N > 0$)
  For $n > 0$ and $k = n + d$ with $d$ even, the quotient $N / M$ is well-defined because `ex = allFinV n ++ repeatZ d` is an explicit $M$-valid sequence: toggle every lamp $0, dots, n-1$ once, then toggle lamp $0$ an even number $d$ of times. Membership in `allFirstSeq n (n + d)` proves `0 < M-count n (n + d)`, and `N-count-pos` follows.
][
  #agda-box("
data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ cons x xs
  there : ∀ {y xs} → x ∈ xs → x ∈ cons y xs

M-count-pos : ∀ n d → 0 < n → Even d → 0 < M-count n (n + d)
M-count-pos zero     _ () _
M-count-pos (suc n') d _ ed =
  subst (0 <_) (sym (M-count-eq (suc n') (suc n' + d)))
        (∈-sumN-pos ... (allFirstSeq-complete ex) ...)
  where
    ex : Vec (Fin (suc n')) (suc n' + d)
    ex = allFinV (suc n') ++ repeatZ d

N-count-pos : ∀ n d → 0 < n → Even d → 0 < N-count n (n + d)
N-count-pos n d 0<n ed =
  subst (0 <_) (sym (imo-2008-p5-+ n d ed)) (*-pos (pow2-suc d) (M-count-pos n d 0<n ed))
")
  #agda-note[
    In `M-count-pos`, the `zero` case is discharged immediately via `()` since `0 < zero` is uninhabited, ensuring lamp `zero` exists for `repeatZ d`.
  ]
]