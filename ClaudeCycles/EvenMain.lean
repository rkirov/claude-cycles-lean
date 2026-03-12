/-
# Even m ≥ 8 — Main Theorem

For all even m ≥ 8, the construction from Ho Boon Suan's `even_closed_form.c`
(referenced in Knuth's "Claude's Cycles") produces a valid 3-cycle Hamiltonian
decomposition of the Cayley digraph on ℤₘ³.
-/

import ClaudeCycles.EvenBasic
import ClaudeCycles.EvenArith
import ClaudeCycles.EvenDecomp
import ClaudeCycles.EvenSweep
import ClaudeCycles.EvenInj

/-! ### Helper: sweeping forward from a predecessor -/

/-- Sweeping s steps from (evenPred)^s(v) recovers v,
    provided v and all intermediate predecessors are in range. -/
private theorem sweep_pred_cancel (m : ℕ) (hm : m ≥ 8) (heven : Even m)
    (cIdx : Fin 3) (v : ℕ × ℕ × ℕ) (hv : inRange m v) (s : ℕ)
    (hir : ∀ k, k ≤ s → inRange m ((evenPred m cIdx)^[k] v)) :
    (evenSucc m cIdx)^[s] ((evenPred m cIdx)^[s] v) = v := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ' (evenPred m cIdx),
        Function.comp_apply,
        Function.iterate_succ' (evenSucc m cIdx),
        Function.comp_apply]
    have hir_n : inRange m ((evenPred m cIdx)^[n] v) := hir n (by omega)
    rw [evenPred_right_inv m hm heven cIdx _ hir_n]
    exact ih (fun k hk => hir k (by omega))

/-- evenPred decreases the s-value by 1 (mod m). -/
private theorem evenPred_s (m : ℕ) (hm : m ≥ 8) (heven : Even m) (cIdx : Fin 3)
    (w : ℕ × ℕ × ℕ) (hw : inRange m w) :
    vsum (evenPred m cIdx w) % m = (vsum w + m - 1) % m := by
  have hri := evenPred_right_inv m hm heven cIdx w hw
  have hs := evenSucc_s m cIdx (evenPred m cIdx w)
  rw [hri] at hs
  -- hs : (vsum (evenPred m cIdx w) + 1) % m = vsum w % m  (mod m)
  -- We want: vsum (evenPred m cIdx w) % m = (vsum w + m - 1) % m
  omega

/-! ### The orbit from (0,0,0) visits all m³ vertices -/

/-- **Macro-transitivity**: the macro-step orbit of (0,0,0) covers the
    entire s = 0 fiber. This is the core single-cyclicity claim.

    **Proof strategy** (for cIdx = 0, the others are analogous):

    The macro-step M = evenSucc^m decomposes into:
    • m-2 uniform steps (s ∈ {0,...,m-3}): always increment coordinate 0
    • 1 boundary step (s = m-2): direction from dLayerM2(m, (i+m-2)%m, j)
    • 1 boundary step (s = m-1): direction from perm210/perm120 at current i

    Far from center (i₁ ∉ {c-2,...,c+1}):
      M(i,j) = (i-1, j+1) when i₁+1 ∉ {c-1,c}  (default shift)
      M(i,j) = (i-1, j)   when i₁+1 ∈ {c-1,c}   (repair: k bumped instead of j)

    The default shift (i,j) → (i-1,j+1) creates m orbits of length m,
    parametrized by (i+j) mod m. The repair at i ∈ {c,c+1} shifts the
    (i+j) invariant by -1, connecting adjacent orbits. The center-band
    deviations (dLayerM2 ≠ perm012) create additional cross-links.

    Together, these stitchings merge all m short orbits into a single
    m²-cycle on the s = 0 fiber. -/
private theorem macro_orbit_surj (m : ℕ) (hm : m ≥ 8) (heven : Even m)
    (cIdx : Fin 3) (w : ℕ × ℕ × ℕ) (hw : inRange m w) (hs : vsum w % m = 0) :
    ∃ n, n < m ^ 2 ∧ (evenMacro m cIdx)^[n] (0, 0, 0) = w := by
  sorry

/-- The orbit of (0,0,0) under evenSucc visits every in-range vertex.
    Reduced to macro_orbit_surj: each vertex v with vsum v % m = s is
    reached by first macro-stepping to the s = 0 preimage, then sweeping
    s steps forward. -/
private theorem even_orbit_surj (m : ℕ) (hm : m ≥ 8) (heven : Even m) (cIdx : Fin 3)
    (v : ℕ × ℕ × ℕ) (hv : inRange m v) :
    ∃ t, t < m ^ 3 ∧ (evenSucc m cIdx)^[t] (0, 0, 0) = v := by
  set s := vsum v % m with hs_def
  set w := (evenPred m cIdx)^[s] v with hw_def
  -- w is in range
  have hw_ir : inRange m w := by
    rw [hw_def]; induction s with
    | zero => simpa
    | succ n ih =>
      rw [Function.iterate_succ', Function.comp_apply]
      exact evenPred_inRange m (by omega) cIdx _ ih
  -- w has s-value 0
  have hw_s : vsum w % m = 0 := by
    rw [hw_def]; induction s with
    | zero => simpa
    | succ n ih =>
      rw [Function.iterate_succ', Function.comp_apply]
      have hir : inRange m ((evenPred m cIdx)^[n] v) := by
        induction n with
        | zero => simpa
        | succ k ihk =>
          rw [Function.iterate_succ', Function.comp_apply]
          exact evenPred_inRange m (by omega) cIdx _ ihk
      rw [evenPred_s m hm heven cIdx _ hir, ih]
      have : n < m := by
        have := Nat.mod_lt (vsum v) (by omega : m > 0)
        omega
      omega
  -- Macro-orbit hits w
  obtain ⟨n, hn, hn_eq⟩ := macro_orbit_surj m hm heven cIdx w hw_ir hw_s
  -- Sweep s steps forward from w to reach v
  refine ⟨n * m + s, ?_, ?_⟩
  · -- n * m + s < m³
    have hs_lt : s < m := Nat.mod_lt _ (by omega)
    nlinarith [sq_nonneg m]
  · -- f^[n*m + s](0) = v
    rw [Function.iterate_add_apply]
    -- f^[n*m](0) = evenMacro^[n](0) = w
    rw [show n * m = m * n from by ring, Function.iterate_mul]
    change (evenSucc m cIdx)^[s] ((evenMacro m cIdx)^[n] (0, 0, 0)) = v
    rw [hn_eq, hw_def]
    -- f^[s]((evenPred)^[s](v)) = v
    exact sweep_pred_cancel m hm heven cIdx v hv s (fun k _ => by
      induction k with
      | zero => simpa
      | succ n ihn =>
        rw [Function.iterate_succ', Function.comp_apply]
        exact evenPred_inRange m (by omega) cIdx _ (ihn (by omega)))

/-- If the orbit of (0,0,0) is d-periodic with 0 < d < m³, then the orbit visits
    at most d distinct vertices, but even_orbit_surj requires m³ visits — contradiction. -/
private theorem orbit_period_ge (m : ℕ) (hm : m ≥ 8) (heven : Even m)
    (cIdx : Fin 3) (d : ℕ) (hd0 : 0 < d) (hdm : d < m ^ 3)
    (hfix : (evenSucc m cIdx)^[d] (0, 0, 0) = (0, 0, 0)) : False := by
  set f := evenSucc m cIdx
  -- Periodicity: f^(n*d)(0) = 0
  have hperiod : ∀ n, f^[n * d] (0, 0, 0) = (0, 0, 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n + 1) * d = n * d + d from by ring,
          Function.iterate_add_apply, hfix, ih]
  -- f^t(0) = f^(t%d)(0)
  have hmod : ∀ t, f^[t] (0, 0, 0) = f^[t % d] (0, 0, 0) := by
    intro t
    have : t = t % d + t / d * d := by omega
    conv_lhs => rw [this]
    rw [Function.iterate_add_apply, hperiod]
  -- Surjection Fin d → S: every in-range vertex is f^r(0) for some r < d
  let S := {v : ℕ × ℕ × ℕ // inRange m v}
  haveI : Finite S := Finite.of_surjective
    (fun (v : Fin m × Fin m × Fin m) =>
      (⟨(v.1.val, v.2.1.val, v.2.2.val), v.1.isLt, v.2.1.isLt, v.2.2.isLt⟩ : S))
    (fun ⟨⟨i, j, k⟩, hi, hj, hk⟩ => ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), rfl⟩)
  have h_surj : Function.Surjective (fun (r : Fin d) =>
      (⟨f^[r.val] (0, 0, 0),
        evenIter_inRange m (by omega) cIdx (0,0,0) ⟨by omega, by omega, by omega⟩ r.val⟩ : S)) := by
    intro ⟨v, hv⟩
    obtain ⟨t, _, htv⟩ := even_orbit_surj m hm heven cIdx v hv
    exact ⟨⟨t % d, Nat.mod_lt t hd0⟩, Subtype.ext (by rw [← hmod]; exact htv)⟩
  -- Nat.card S ≤ d (from surjection)
  have hcard_le : Nat.card S ≤ d := by
    calc Nat.card S ≤ Nat.card (Fin d) := Finite.card_le_of_surjective _ h_surj
    _ = d := Nat.card_fin d
  -- m³ ≤ Nat.card S (from injection Fin m × Fin m × Fin m ↪ S)
  have hcard_ge : m ^ 3 ≤ Nat.card S := by
    have h_inj : Function.Injective (fun (v : Fin m × Fin m × Fin m) =>
        (⟨(v.1.val, v.2.1.val, v.2.2.val), v.1.isLt, v.2.1.isLt, v.2.2.isLt⟩ : S)) := by
      intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
      have := Subtype.val_injective h
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Fin.ext this.1) (Prod.ext (Fin.ext this.2.1) (Fin.ext this.2.2))
    calc m ^ 3 = Nat.card (Fin m) * (Nat.card (Fin m) * Nat.card (Fin m)) := by
            simp [Nat.card_fin, pow_succ, pow_zero, one_mul]
    _ = Nat.card (Fin m × Fin m × Fin m) := by simp [Nat.card_prod]
    _ ≤ Nat.card S := Finite.card_le_of_injective _ h_inj
  omega

/-- The orbit of (0,0,0) under evenSucc visits m³ distinct vertices
    and returns to (0,0,0) after exactly m³ steps. -/
theorem even_cycle_hamiltonian (m : ℕ) (hm : m ≥ 8) (heven : Even m)
    (cIdx : Fin 3) :
    -- The orbit has length exactly m³
    (evenSucc m cIdx)^[m ^ 3] (0, 0, 0) = (0, 0, 0) ∧
    -- All m³ vertices in the orbit are distinct
    (∀ t₁ t₂ : ℕ, t₁ < m ^ 3 → t₂ < m ^ 3 → t₁ ≠ t₂ →
      (evenSucc m cIdx)^[t₁] (0, 0, 0) ≠ (evenSucc m cIdx)^[t₂] (0, 0, 0)) := by
  constructor
  · -- Part 1: f^[m³](0,0,0) = (0,0,0)
    -- f^[m³](0) ∈ S. By even_orbit_surj, f^[m³](0) = f^[t₀](0) for some t₀ < m³.
    -- If t₀ > 0: f^[t₀](0) = f^[m³](0) = f^[t₀](f^[m³-t₀](0)).
    -- By evenIter_injective: (0,0,0) = f^[m³-t₀](0,0,0) with 0 < m³-t₀ < m³.
    -- This contradicts orbit_period_ge (a short period exists).
    have hir := evenIter_inRange m (by omega) cIdx (0,0,0) ⟨by omega, by omega, by omega⟩ (m^3)
    obtain ⟨t₀, ht₀, heq₀⟩ := even_orbit_surj m hm heven cIdx _ hir
    by_cases ht0z : t₀ = 0
    · simpa [ht0z] using heq₀
    · exfalso
      have hlt : 0 < m ^ 3 - t₀ ∧ m ^ 3 - t₀ < m ^ 3 := ⟨by omega, by omega⟩
      have : (evenSucc m cIdx)^[m ^ 3 - t₀] (0, 0, 0) = (0, 0, 0) := by
        apply evenIter_injective m hm heven cIdx t₀
        · exact ⟨by omega, by omega, by omega⟩
        · exact evenIter_inRange m (by omega) cIdx (0,0,0) ⟨by omega, by omega, by omega⟩ _
        · rw [← Function.iterate_add_apply, show t₀ + (m ^ 3 - t₀) = m ^ 3 from by omega, heq₀]
      exact orbit_period_ge m hm heven cIdx (m ^ 3 - t₀) hlt.1 hlt.2 this
  · -- Part 2: all m³ orbit points are distinct
    intro t₁ t₂ ht₁ ht₂ hne heq
    -- WLOG t₁ < t₂
    have h : t₁ < t₂ ∨ t₂ < t₁ := by omega
    rcases h with h | h
    · have hd : 0 < t₂ - t₁ ∧ t₂ - t₁ < m ^ 3 := ⟨by omega, by omega⟩
      have : (evenSucc m cIdx)^[t₂ - t₁] (0, 0, 0) = (0, 0, 0) :=
        evenIter_injective m hm heven cIdx t₁ _ _ ⟨by omega, by omega, by omega⟩
          (evenIter_inRange m (by omega) cIdx (0,0,0) ⟨by omega, by omega, by omega⟩ _)
          (by rw [← Function.iterate_add_apply,
                   show t₁ + (t₂ - t₁) = t₂ from by omega, heq])
      exact orbit_period_ge m hm heven cIdx (t₂ - t₁) hd.1 hd.2 this
    · have hd : 0 < t₁ - t₂ ∧ t₁ - t₂ < m ^ 3 := ⟨by omega, by omega⟩
      have : (evenSucc m cIdx)^[t₁ - t₂] (0, 0, 0) = (0, 0, 0) :=
        evenIter_injective m hm heven cIdx t₂ _ _ ⟨by omega, by omega, by omega⟩
          (evenIter_inRange m (by omega) cIdx (0,0,0) ⟨by omega, by omega, by omega⟩ _)
          (by rw [← Function.iterate_add_apply,
                   show t₂ + (t₁ - t₂) = t₁ from by omega, heq.symm])
      exact orbit_period_ge m hm heven cIdx (t₁ - t₂) hd.1 hd.2 this

/-- The main theorem: for all even m ≥ 8, the three cycles partition
    all 3m³ arcs into three directed Hamiltonian cycles. -/
theorem claude_even_cycles (m : ℕ) (hm : m ≥ 8) (heven : Even m) :
    -- Each cycle is Hamiltonian
    (∀ cIdx : Fin 3, (evenSucc m cIdx)^[m ^ 3] (0, 0, 0) = (0, 0, 0) ∧
      ∀ t₁ t₂ : ℕ, t₁ < m ^ 3 → t₂ < m ^ 3 → t₁ ≠ t₂ →
        (evenSucc m cIdx)^[t₁] (0, 0, 0) ≠ (evenSucc m cIdx)^[t₂] (0, 0, 0)) ∧
    -- The three cycles use distinct arcs at every vertex
    (∀ i j k : ℕ, let d := dEven m i j k;
      d 0 ≠ d 1 ∧ d 0 ≠ d 2 ∧ d 1 ≠ d 2) := by
  constructor
  · intro cIdx; exact even_cycle_hamiltonian m hm heven cIdx
  · intro i j k; exact even_arcs_distinct m i j k
