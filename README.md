# Claude's Cycles — Lean 4 Formalization

## Author's Notes

*This section is reserved for human commentary by the repository maintainer.*

I was excited to read Knuth's announcement of Claude finding a solution to his 3D
hamiltonian grid decomposition problem. I read the paper, but couldn't quite understand 
the proof arguments. Also I really wished there was more visualization. I had a
long conversation with claude asking it to explain various arguments and visualize. 

At some point I was convinced there is a simpler proof composing the proofs of 2d
serpentine solution in 3d. Since I am also interested in formalization I asked 
Claude to start formalizing that proof strategy.

However, what I was hoping to be a more beautiful proof did not pan out when I added cycles 1 and 2.
Since I already had claude code spinning, I just left it grinding a proof as it see fit. In 
roughly two days it completed the full proof.

I have checked manually the core statements that they correctly represent the problem, but I would
not say I fully grok the proof steps claude used. Seems like a lot of case-by-case analysis was
involved and my eyes glaze over all the indices. I also do not fully grok Knuth's
paper arguments as details seem to be missing in the paper. 

It was still an interesting exercise to see what would claude produce on this task - 
would it be able to complete the proof or not. So I am putting this slop-proof out there 
for interested parties to see and comment.

Lean takes surprisingly long time to check this project. I would be very interested if a human or AI
can refactor the proof so it checks faster. Open PRs.

Note, I plan to keep claude running for some extra days to see if it can prove the experimentally found even solution
too.

---

> **Note**: Everything below this line — including all Lean source code, proofs,
> documentation, and this README — was written by Claude Opus 4.6 (Anthropic),
> guided and directed by a human collaborator. The `EVEN_PROOF_PLAN.md` was
> also produced by Claude.

---

## About

A formal proof in Lean 4 + Mathlib of the main theorem from Don Knuth's
**"Claude's Cycles"** (2026):

> For all odd m ≥ 3, the digraph on m³ vertices (i,j,k) with arcs to
> (i+1,j,k), (i,j+1,k), (i,j,k+1) (all mod m) admits a decomposition
> of all 3m³ arcs into three directed Hamiltonian m³-cycles.

The three cycle step functions were discovered by Claude Opus 4.6 in a session
with Filip Stappers, as described in Knuth's paper.

## Status

All proofs are complete. Zero `sorry` in the codebase.

| Component | Status |
|-----------|--------|
| Definitions (vertices, step functions, arc directions) | ✅ Complete |
| Consistency (step functions match arc directions) | ✅ Complete |
| Arc decomposition (3 cycles use distinct arcs at each vertex) | ✅ Complete |
| Cycle 0 is Hamiltonian | ✅ Complete |
| Cycle 1 is Hamiltonian | ✅ Complete |
| Cycle 2 is Hamiltonian | ✅ Complete |
| **Final theorem** | ✅ **Fully proved** |

## File Structure

```
ClaudeCycles/
  Basic.lean          -- Core definitions: Vertex, bumps, step functions, cycleDir,
                      -- consistency theorems, iterStep, fiberIndex, ZMod helpers
  Segment.lean        -- Single-segment lemmas (m steps between s=0 returns)
  Block.lean          -- Block-level lemmas (m² steps with constant i-coordinate)
  Cycle0.lean         -- Cycle 0 Hamiltonian proof (surjectivity via blocks)
  Cycle1.lean         -- Cycle 1 Hamiltonian proof (injectivity via no-collision)
  Cycle2.lean         -- Cycle 2 Hamiltonian proof (injectivity via no-collision)
  Decomposition.lean  -- Arc partition proof (case analysis via grind)
  Main.lean           -- Final combined theorem: claude_cycles
```

## The Three Cycles

Let s = (i + j + k) mod m.

**Cycle 0:**
- s = 0: bump i if j = m−1, else bump k
- 0 < s < m−1: bump k if i = m−1, else bump j
- s = m−1: bump j if i > 0, else bump k

**Cycle 1:**
- s = 0: bump j
- 0 < s < m−1: bump i
- s = m−1: bump k if i > 0, else bump j

**Cycle 2:**
- s = 0: bump i if j < m−1, else bump k
- 0 < s < m−1: bump k if i < m−1, else bump j
- s = m−1: bump i

## Proof Structure

Each cycle proof follows Knuth's approach:

1. **Segment analysis**: Trace m steps from one s=0 vertex to the next,
   determining the net effect on (i, j, k).
2. **Block structure**: Chain m segments (m² steps total) to show
   each block covers all (j, k) pairs for a fixed i.
3. **Block chaining**: Show consecutive blocks connect, visiting all m
   values of i over the full m³-step orbit.
4. **Hamiltonicity**: Prove bijectivity of the orbit map on Fin(m³) → Vertex m.

The arc decomposition is a separate case analysis showing the three cycles
use distinct directions (bumpI/bumpJ/bumpK) at every vertex.

## Building

Requires Lean 4 (v4.28.0) and Mathlib. Run:

```bash
lake build
```

## Other Formalizations

- https://github.com/septract/claudes-cycles-lean
- https://github.com/kim-em/KnuthClaudeLean

## References

- Don Knuth, "Claude's Cycles" (2026).
  https://www-cs-faculty.stanford.edu/~knuth/papers/claude-cycles.pdf
