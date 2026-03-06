# Proof Plan: Claude's Cycles

## Goal
Prove that for all odd m ≥ 3, the digraph on m³ vertices (i,j,k) ∈ (ZMod m)³
admits a decomposition of all 3m³ arcs into three directed Hamiltonian cycles.

Reference: Don Knuth, "Claude's Cycles" (2026).

## What's Done (no sorry)

| File | Status | Contents |
|------|--------|----------|
| `Basic.lean` | ✅ | Vertex, fiberIndex, bumpI/J/K, stepCycle0/1/2, iterStep, fiberIndex for all 3 cycles, iterStep helpers, ZMod helpers |
| `Segment.lean` | ✅ | Single-step characterizations, phase helpers, segment_middle/first/last, segment_injective |
| `Block.lean` | ✅ | block_exit (all cases), block_i_constant, block_surjective, block_no_collision |
| `Cycle0.lean` | ✅ | orbit_block_entry, cycle0_surjective, cycle0_bijective |
| `Decomposition.lean` | ✅ | Arc partition: at each vertex the 3 cycles use distinct arc directions |
| `Decide.lean` | ✅ | Computational verification for m = 3, 5, 7 (all 3 cycles + arc decomposition) |

## What Remains (4 sorries in Main.lean)

### Cycle 1 — Hamiltonian proof

**Step function (c=1):**
- s = 0: bump j (always)
- 0 < s < m−1: bump i (always)
- s = m−1, i > 0: bump k
- s = m−1, i = 0: bump j

**Block structure (from Knuth's appendix):**
The s=0 vertices are visited in order, for k = 0, 1, ..., m−1:
  0·k·(−k), (−2)·(1+k)·(1−k), (−4)·(2+k)·(2−k), ..., 2·(−1+k)·(−1−k)

Key observations:
- i changes at EVERY step with 0 < s < m−1 (always bump i)
- j changes at s=0 (always) and s=m−1 when i=0
- k changes at s=m−1 when i>0
- The i-progression at s=0 goes by steps of −2 (coprime to m since m odd)
- Within each "round" of m steps, i advances by m−2 ≡ −2 (mod m)

**Proof approach:** Similar to cycle 0 but with different coordinate roles.
The block decomposition may be organized differently (e.g., by j-value or k-value
rather than i-value). Need to identify the right invariant.

Alternatively: define blockEntry for cycle 1, prove segment lemmas for
the three regimes (s=0, middle, s=m−1), chain them, prove i-constant
(or j-constant or k-constant) within blocks, then surjectivity.

### Cycle 2 — Hamiltonian proof

**Step function (c=2):**
- s = 0, j < m−1: bump i
- s = 0, j = m−1: bump k
- 0 < s < m−1, i < m−1: bump k
- 0 < s < m−1, i = m−1: bump j
- s = m−1: bump i (always)

**Block structure (from Knuth's appendix):**
Two cases for s=0:
1. j < m−1: vertices 0·j·(−j), 2·j·(−2−j), 4·j·(−4−j), ..., (−2)·j·(2−j)
   (i goes by +2, coprime to m)
   Successor chain: (−1)·j·(2−j), (−1)·(j+1)·(2−j), ..., 0·(j−2)·(2−j)
2. j = m−1: vertices 0·(−1)·1, 1·(−1)·0, 2·(−1)·(−1), ..., (−1)·(−1)·2
   (i goes by +1)
   Successor chain: (−1)·(−1)·3, (−1)·0·3, ..., 0·(−3)·3

Each j-sequence at s=0 is followed by j−2 (mod m).

**Proof approach:** Similar structure to cycle 0/1 adapted for cycle 2's rules.

## Dependency Graph

```
Basic.lean
├── Segment.lean
│   └── Block.lean
│       └── Cycle0.lean
├── Decomposition.lean
├── Decide.lean
└── Main.lean ← final theorem (imports Cycle0 + Decomposition)
```

## Execution Order

1. ✅ Cycle 0 complete (Basic → Segment → Block → Cycle0)
2. ✅ Arc decomposition complete (Decomposition)
3. ✅ Computational verification complete (Decide)
4. ✅ Final theorem stated with sorry (Main)
5. 🔲 Prove cycle 1 Hamiltonian
6. 🔲 Prove cycle 2 Hamiltonian
7. 🔲 Remove all sorry, verify full compilation
