# Even Case Formalization — Status & Research Notes

## Current State

The even-case formalization for Claude's Cycles (even m ≥ 8) has **one remaining
sorry**: `macro_orbit_surj` in `EvenMain.lean:71`.

Everything else compiles:
- `EvenBasic.lean`: dLayerM2 (25-branch direction function), dEven, evenStep
- `EvenArith.lean`, `EvenDecomp.lean`: supporting arithmetic and decomposition lemmas
- `EvenSweep.lean`: evenSucc, evenMacro = evenSucc^[m], vsum/s-value properties
- `EvenInj.lean`: evenSucc_injective, evenMacro_injective
- `EvenMacroMap.lean`: return map classification, first_batch theorem
- `EvenMain.lean`: main theorem structure (depends on the sorry)
- `EvenVerify.lean`: native_decide checks for m = 8, 10, 12, 14, 16

## The Sorry

```lean
private theorem macro_orbit_surj (m : ℕ) (hm : m ≥ 8) (heven : Even m)
    (cIdx : Fin 3) (w : ℕ × ℕ × ℕ) (hw : inRange m w) (hs : vsum w % m = 0) :
    ∃ n, n < m ^ 2 ∧ (evenMacro m cIdx)^[n] (0, 0, 0) = w
```

This says: for each coordinate cycle (cIdx ∈ {0,1,2}), the macro-step orbit of
(0,0,0) covers all m² vertices in the s=0 fiber. Equivalently, the return map
`evenMacro m cIdx` is a single m²-cycle on {(i,j,k) : i+j+k ≡ 0 (mod m)}.

## What Has Been Proved

### Return Map Classification (EvenMacroMap.lean, cIdx = 0)

The macro step evenMacro = evenSucc^[m] decomposes into:
- m−2 uniform steps (s ∈ {0,…,m−3}): always bump i
- 1 boundary step (s = m−2): direction from dLayerM2
- 1 boundary step (s = m−1): repair check at i ∈ {c−1, c}

Six return map variants proved:

| Variant | dLM2 dir | Repair? | Result (i,j,k) → | r-shift |
|---------|----------|---------|-------------------|---------|
| default (A) | 0 | No | (i−1, j+1, k) | 0 |
| repair (B) | 0 | Yes | (i−1, j, k+1) | −1 |
| center d1 (C) | 1 | No | (i−2, j+2, k) | 0 |
| center d1 repair (D) | 1 | Yes | (i−2, j+1, k+1) | −1 |
| center d2 (E) | 2 | No | (i−2, j+1, k+1) | −1 |
| center d2 repair (F) | 2 | Yes | (i−2, j, k+2) | −2 |

where r = (i+j) mod m is the "r-invariant."

### First Batch (first_batch theorem)

```lean
theorem first_batch (m : ℕ) (hm : m ≥ 8) (heven : Even m) :
    (evenMacro m 0)^[m] (0, 0, 0) = (0, m - 2, 2)
```

The first m macro steps from (0,0,0) give (0, m−2, 2). Proof decomposes into:
1. c−1 default steps: (0,0,0) → (c+1, c−1, 0)
2. Repair at i = c+1: (c+1, c−1, 0) → (c, c−1, 1)
3. Repair at i = c: (c, c−1, 1) → (c−1, c−1, 2)
4. c−1 default steps: (c−1, c−1, 2) → (0, m−2, 2)

### Period Lower Bound (implicit in first_batch proof)

For all 0 < d ≤ m: evenMacro^[d](0,0,0) ≠ (0,0,0).
- d ≤ c−1: i-coordinate is m−d > 0
- d ∈ {c, c+1}: i-coordinate is c or c−1 > 0
- c+1 < d < m: i-coordinate is c−1−(d−c−1) ≥ 1
- d = m: position is (0, m−2, 2) with k = 2 ≠ 0

So the period of (0,0,0) under evenMacro is strictly > m.

### Step Type Counts (from C analysis, verified computationally)

Over the full m²-step orbit:
- Type A (default): (m−2)² steps
- Type B (repair): 2(m−2) steps
- Type C (center d1): m−2 steps
- Type D (center d1 repair): m steps
- Type F (center d2 repair): 2 steps
- Total: m²
- Total r-shift: −3m ≡ 0 (mod m) ✓

## Strategies Explored

### 1. Period Analysis (partial success)
Proved period > m. To complete: need period = m², i.e., rule out all proper
divisors of m² that exceed m. For m = 2c, these depend on the factorization
of c and cannot be handled uniformly.

### 2. Odd-Case Adaptation (blocked)
The odd case proves single-cyclicity via:
- **Block decomposition**: i constant within blocks of m² steps
- **i-coordinate argument**: gcd(2,m)=1 ⇒ 2d ≡ 0 (mod m) ⇒ d ≡ 0
- **Cardinality**: injective on Fin(m³) ⇒ surjective

For even m, gcd(2,m) = 2 breaks the i-coordinate argument. The macro step
shifts i by −2 at repair/center-band points, so the i-coordinate alone cannot
distinguish orbit positions. Tracking (i,j) jointly is needed but the
position-dependent branching of dLayerM2 prevents uniform analysis.

### 3. Algebraic / ZMod Approach (not attempted)
Model the return map as a permutation on ZMod m × ZMod m. The default map
is translation by (−1,+1) with order m and m orbits. Perturbations at ~3m
vertices should merge orbits. Would need: proving perturbation creates a
single cycle, which is equivalent to the original problem.

### 4. r-invariant Analysis (insufficient)
The r = (i+j) mod m invariant decomposes the fiber into m classes of size m.
Default steps stay within a class; perturbations cross between classes.
Tracking which class the orbit visits at each step requires knowing the
exact position, which depends on the full orbit history.

### 5. Batch-by-Batch Tracking (infeasible)
After batch 1: position (0, m−2, 2), r = m−2.
Batch 2 starts with j = m−2 (near boundary), triggering wall/diagonal hits
in dLayerM2. The orbit structure becomes position-dependent with different
behavior for different m values. A uniform symbolic argument seems impossible.

## Why This Is Hard

The single-cyclicity claim for the even case is fundamentally different from
the odd case:

1. **No clean block structure**: The odd case has blocks where i is constant
   for m² steps. The even macro step changes i by −1 or −2, giving no
   analogous invariant.

2. **Position-dependent branching**: dLayerM2 has 25 branches based on
   arithmetic conditions (center band, far zones, walls, diagonals). The
   orbit path through these branches depends on the accumulated position,
   creating a complex state machine.

3. **No known paper proof**: Unlike the odd case (which has clean algebraic
   structure), no symbolic proof of single-cyclicity for even m exists in
   the literature. The construction was found computationally by Ho Boon Suan.

4. **Possible approaches that might work**:
   - A deep structural insight about dLayerM2 that makes single-cyclicity
     "obvious" at a high level
   - An extremely detailed case analysis (estimated 1000+ lines)
   - A reduction to a known algebraic result about perturbations of
     cyclic permutations
   - A novel invariant that captures the full orbit structure

## File Guide

| File | Lines | Status | Contents |
|------|-------|--------|----------|
| EvenBasic.lean | ~130 | ✓ | dLayerM2, dEven, evenStep, verification |
| EvenArith.lean | ~50 | ✓ | Arithmetic helpers |
| EvenDecomp.lean | ~80 | ✓ | Decomposition lemmas |
| EvenSweep.lean | ~70 | ✓ | evenSucc, evenMacro, vsum |
| EvenInj.lean | ~200 | ✓ | Injectivity (slow, 200M heartbeats) |
| EvenMacroMap.lean | ~610 | ✓ | Return map variants, first_batch |
| EvenMain.lean | ~220 | 1 sorry | Main theorem, orbit surjectivity |
| EvenVerify.lean | ~17 | ✓ | native_decide for m=8,10,12,14,16 |
