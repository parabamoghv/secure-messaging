# PRF-PRNG Security Notes

These notes record a candidate reduction argument for the PRF-PRNG construction
from a PRP and a PRG. The goal is to guide the later Lean formalization in
`SecureMessaging/PRFPRNG/Defs.lean`.

## Construction

The current construction is:

```text
Up(s, x) = PRG(PRP_s(x))
```

Equivalently:

```text
y       := PRP_s(x)
(s', r) := PRG(y)
```

Here:

- `s` is the current PRF-PRNG state.
- `x` is the input.
- `y` is the PRP output used as a PRG seed.
- `(s', r)` is the new state and output produced by the PRG.

## One-Query Hybrid Argument

First restrict attention to an adversary `A` that makes at most one relevant
query. This removes much of the bookkeeping needed for many-query hybrids.

Define three games.

```text
H0: Real PRF-PRNG game
  y       := PRP_s(x)
  (s', r) := PRG(y)

H1: PRP replaced
  y       := pi(x)              where pi is a random permutation
  (s', r) := PRG(y)

H2: PRG replaced
  y       := pi(x)
  (s', r) := random element of S x R
```

The PRF-PRNG distinguishing advantage between the real game and the final
idealized game is:

```text
| Pr[A(H0) = true] - Pr[A(H2) = true] |
```

By the triangle inequality:

```text
| Pr[A(H0) = true] - Pr[A(H2) = true] |
<=
| Pr[A(H0) = true] - Pr[A(H1) = true] |
+
| Pr[A(H1) = true] - Pr[A(H2) = true] |
```

Thus, a possible proof strategy is to bound the two neighboring gaps.

## PRP Reduction

The intended PRP reduction would define a PRP adversary `prpRed`.

The reduction receives access to a PRP challenge oracle `O`. This oracle is
either:

```text
real:   O(x) = PRP_s(x)
ideal:  O(x) = pi(x), for random permutation pi
```

The reduction runs `A` internally. When the simulated PRF-PRNG game needs the
PRP value on input `x`, the reduction asks its own challenge oracle:

```text
y := O(x)
(s', r) := PRG(y)
```

It would then answer `A` as the simulated PRF-PRNG game would, and finally
output the same Boolean that `A` outputs.

If `O` is real, then `prpRed` simulates `H0` for `A`.

If `O` is ideal, then `prpRed` simulates `H1` for `A`.

If the simulation identities hold, then:

```text
Adv_PRP(prpRed)
=
| Pr[prpRed(PRP-real) = true] - Pr[prpRed(PRP-ideal) = true] |
=
| Pr[A(H0) = true] - Pr[A(H1) = true] |
```

So the first hybrid gap would be exactly the PRP advantage of the constructed
reduction.

## PRG Reduction

The intended PRG reduction would define a PRG adversary `prgRed`.

The reduction receives a PRG challenge value `z : S x R`. This value is either:

```text
real:   z = PRG(y)
ideal:  z is random in S x R
```

The reduction runs `A` internally. When the simulated PRF-PRNG game needs the
PRG output on seed `y`, the reduction uses its own challenge value:

```text
(s', r) := z
```

It would then answer `A` as the simulated game would, and finally output the
same Boolean that `A` outputs.

If `z` is real, then `prgRed` simulates `H1` for `A`.

If `z` is ideal, then `prgRed` simulates `H2` for `A`.

If the simulation identities hold, then:

```text
Adv_PRG(prgRed)
=
| Pr[prgRed(PRG-real) = true] - Pr[prgRed(PRG-ideal) = true] |
=
| Pr[A(H1) = true] - Pr[A(H2) = true] |
```

So the second hybrid gap would be exactly the PRG advantage of the constructed
reduction.

## One-Query Bound

Combining the triangle inequality with the two candidate reduction equalities
would give:

```text
Adv_PRFPRNG(A)
<= Adv_PRP(prpRed) + Adv_PRG(prgRed)
```

The reduction does not rely on `A` "guessing right" inside one experiment.
Each reduction is intended to output exactly the bit that `A` outputs, with the
real/ideal experiments of the reduction reproducing two neighboring hybrids.

## Many-Query Bound

For an adversary making at most `q` relevant queries, the same argument would
need to be applied one query at a time.

The hybrid chain replaces:

1. each PRP call with a random-permutation call;
2. each PRG output with a random value.

There are at most `q` PRP-changing hops and at most `q` PRG-changing hops.
Applying the triangle inequality across the whole chain suggests the following
coarse bound:

```text
Adv_PRFPRNG(A)
<= q * Adv_PRP(prpRed) + q * Adv_PRG(prgRed)
```

In Lean, a proposed theorem shape is:

```lean
OracleComp.IsTotalQueryBound adversary q ->
  exists prpRed : PRPScheme.PRPAdversary X,
  exists prgRed : PRGScheme.PRGAdversary (S x R),
    pppAdvantage (PRFPRNG prp prg) adversary <=
      (q : Real) * PRPScheme.prpAdvantage prp prpRed +
        (q : Real) * PRGScheme.prgAdvantage prg prgRed
```

This uses `q` as a safe upper bound. Some oracle queries, such as uniform
randomness or corruption alone, may not actually trigger both cryptographic
steps. The final formal statement may admit a tighter bound, for example by
counting only challenge queries or only oracle calls that actually evaluate the
PRP or PRG.

## Key Difficulties

The hybrid argument above gives a possible proof outline, but turning it into
Lean definitions is not just a textual replacement of `PRP` or `PRG`.

### The PRP reduction cannot directly replace `prp`

In the informal game `H1`, we say "replace `PRP_s` by a random permutation."
But a PRP reduction does not get to edit the field:

```lean
prp.perm : S -> X -> X
```

inside the already-defined construction. Instead, the reduction is an
`OracleComp` program with access to a PRP challenge oracle. So the reduction
would need to define a new simulator for the PRF-PRNG game, where calls that
would have used:

```text
prp.perm s x
```

are routed through:

```text
queryPerm x
```

The simulator would still have to answer all of `A`'s PRF-PRNG game oracles, maintain
the PRF-PRNG game state, update flags, and return answers with exactly the
right distribution.

The goal would be to prove two simulation identities:

```text
prpRed in the real PRP game  = H0
prpRed in the ideal PRP game = H1
```

Only after those identities are established would the PRP advantage become the
hybrid gap.

### The PRG reduction has the same simulator issue

Similarly, the PRG reduction does not literally modify:

```text
PRG(y)
```

inside the existing PRF-PRNG construction. It would need to run `A` inside a
simulator and, at the selected PRG call, use its own PRG challenge value.

The simulation identities to prove would be:

```text
prgRed in the real PRG game  = H1
prgRed in the ideal PRG game = H2
```

This may require a projection argument if the PRF-PRNG oracle only
returns the `R` component while the PRG security game gives a whole value in
`S x R`.

### The one-query case avoids guessing

With one relevant query, the reduction appears to know which cryptographic call matters:
it is the only one. This makes the one-query proof a useful starting point.

For `q` queries, a reduction proving a single PRP or PRG advantage would usually
have to choose which query/hybrid hop to embed its challenge into. This is one
source of the factor `q`.

Informally:

```text
There are q possible PRP hops.
There are q possible PRG hops.
If A distinguishes somewhere, one of those hops should have noticeable gap.
The reduction would guess or select that hop.
```

The formal proof would need to make this precise using the query-bound
hypothesis and a hybrid sequence.

### The exact oracle matters

Not every oracle query corresponds to a PRP or PRG call. For example:

- a uniform-randomness query is answered the same way in all games;
- a single corruption query is answered the same way in the real and ideal
  games;
- a process query may call `up`, but the process oracle itself is identical in
  the real and ideal PRF-PRNG experiments;
- the challenge oracles are where the real/ideal bit changes the adversary's
  view.

So `q` is a safe but coarse bound. A sharper theorem may count only the queries
that actually contribute to the hybrid gap.

## Caveats for Formalization

The hybrid argument suggests a proof shape, but the formal proof must
track the exact game behavior.

- The process oracle is identical in the real and ideal PRF-PRNG experiments,
  so a single process query does not by itself create a distinguishing gap.
- The corruption oracle matters when combined with later challenge queries.
- The PRF challenge oracle may reveal the new state while randomizing only the
  output component. If the PRG assumption only says that `PRG(seed)` is
  pseudorandom as a whole pair in `S x R`, we may need a projection or
  component-security lemma to match the exact ideal game.
- `OracleComp.IsTotalQueryBound adversary q` counts all oracle queries. A
  sharper theorem may later count only the queries that trigger PRP or PRG
  calls.
