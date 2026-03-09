/-
# Even m ≥ 8 — Successor Injectivity

Since dEven returns a bijection at every vertex, each vertex has a unique
predecessor for each cycle. This makes evenSucc injective on in-range
vertices, and therefore its iterates (including evenMacro) are also injective.
-/

import ClaudeCycles.EvenBasic
import ClaudeCycles.EvenSweep
import ClaudeCycles.EvenDecomp
import Mathlib.Data.Fintype.Card

/-! ### In-range vertices -/

/-- A vertex is in range if all coordinates are < m. -/
def inRange (m : ℕ) (v : ℕ × ℕ × ℕ) : Prop :=
  v.1 < m ∧ v.2.1 < m ∧ v.2.2 < m

/-- evenStep produces in-range vertices from in-range inputs. -/
theorem evenStep_inRange (m : ℕ) (hm : m ≥ 1) (cIdx : Fin 3)
    (i j k : ℕ) (hi : i < m) (hj : j < m) (hk : k < m) :
    inRange m (evenStep m cIdx i j k) := by
  simp only [evenStep, inRange]
  split
  · exact ⟨Nat.mod_lt _ (by omega), hj, hk⟩
  · exact ⟨hi, Nat.mod_lt _ (by omega), hk⟩
  · exact ⟨hi, hj, Nat.mod_lt _ (by omega)⟩

/-- evenSucc preserves in-range. -/
theorem evenSucc_inRange (m : ℕ) (hm : m ≥ 1) (cIdx : Fin 3)
    (v : ℕ × ℕ × ℕ) (hv : inRange m v) :
    inRange m (evenSucc m cIdx v) :=
  evenStep_inRange m hm cIdx v.1 v.2.1 v.2.2 hv.1 hv.2.1 hv.2.2

/-- Iteration preserves in-range. -/
theorem evenIter_inRange (m : ℕ) (hm : m ≥ 1) (cIdx : Fin 3)
    (v : ℕ × ℕ × ℕ) (hv : inRange m v) (t : ℕ) :
    inRange m ((evenSucc m cIdx)^[t] v) := by
  induction t with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    exact evenSucc_inRange m hm cIdx _ ih

/-! ### Predecessor construction and surjectivity -/

/-- The predecessor function: given a vertex w and cycle cIdx, find the unique
    vertex v such that evenSucc v = w. We check which of the 3 candidate
    predecessors (un-bumping each coordinate) has the matching dEven direction. -/
def evenPred (m : ℕ) (cIdx : Fin 3) (w : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let u0 := ((w.1 + m - 1) % m, w.2.1, w.2.2)
  let u1 := (w.1, (w.2.1 + m - 1) % m, w.2.2)
  let u2 := (w.1, w.2.1, (w.2.2 + m - 1) % m)
  if (dEven m u0.1 u0.2.1 u0.2.2 cIdx).val = 0 then u0
  else if (dEven m u1.1 u1.2.1 u1.2.2 cIdx).val = 1 then u1
  else u2

/-- evenPred preserves in-range. -/
theorem evenPred_inRange (m : ℕ) (hm : m ≥ 1) (cIdx : Fin 3)
    (w : ℕ × ℕ × ℕ) (hw : inRange m w) :
    inRange m (evenPred m cIdx w) := by
  simp only [evenPred, inRange]
  split
  · exact ⟨Nat.mod_lt _ (by omega), hw.2.1, hw.2.2⟩
  · split
    · exact ⟨hw.1, Nat.mod_lt _ (by omega), hw.2.2⟩
    · exact ⟨hw.1, hw.2.1, Nat.mod_lt _ (by omega)⟩

/-- Key arithmetic: decrementing then incrementing mod m is identity. -/
private theorem mod_pred_succ (m x : ℕ) (hm : m ≥ 1) (hx : x < m) :
    ((x + m - 1) % m + 1) % m = x := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        show m - 1 + 1 = m from by omega, Nat.mod_self]
  · rw [show x + m - 1 = x - 1 + m from by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show x - 1 < m by omega),
      show x - 1 + 1 = x from by omega, Nat.mod_eq_of_lt hx]

/-- evenSucc on a predecessor candidate restores the original vertex,
    given that dEven picks the right direction. -/
private theorem evenSucc_pred_coord0 (m : ℕ) (hm : m ≥ 1) (cIdx : Fin 3)
    (w : ℕ × ℕ × ℕ) (hw : inRange m w)
    (hd : (dEven m ((w.1 + m - 1) % m) w.2.1 w.2.2 cIdx).val = 0) :
    evenSucc m cIdx ((w.1 + m - 1) % m, w.2.1, w.2.2) = w := by
  simp only [evenSucc, evenStep, hd]
  exact Prod.ext (mod_pred_succ m w.1 hm hw.1) rfl

private theorem evenSucc_pred_coord1 (m : ℕ) (hm : m ≥ 1) (cIdx : Fin 3)
    (w : ℕ × ℕ × ℕ) (hw : inRange m w)
    (hd : (dEven m w.1 ((w.2.1 + m - 1) % m) w.2.2 cIdx).val = 1) :
    evenSucc m cIdx (w.1, (w.2.1 + m - 1) % m, w.2.2) = w := by
  simp only [evenSucc, evenStep]
  split
  · rename_i h; omega
  · exact Prod.ext rfl (Prod.ext (mod_pred_succ m w.2.1 hm hw.2.1) rfl)
  · rename_i _ _ h; exact absurd hd h

private theorem evenSucc_pred_coord2 (m : ℕ) (hm : m ≥ 1) (cIdx : Fin 3)
    (w : ℕ × ℕ × ℕ) (hw : inRange m w)
    (hd : (dEven m w.1 w.2.1 ((w.2.2 + m - 1) % m) cIdx).val = 2) :
    evenSucc m cIdx (w.1, w.2.1, (w.2.2 + m - 1) % m) = w := by
  simp only [evenSucc, evenStep]
  split
  · rename_i h; omega
  · rename_i h; omega
  · exact Prod.ext rfl (Prod.ext rfl (mod_pred_succ m w.2.2 hm hw.2.2))

/-- Eliminate mod for predecessor: i ≥ 1 → (i + m - 1) % m = i - 1 -/
private theorem pred_mod_pos (m i : ℕ) (hm : m ≥ 1) (hi : i < m) (hi0 : i ≠ 0) :
    (i + m - 1) % m = i - 1 := by
  rw [show i + m - 1 = (i - 1) + m from by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- Eliminate mod for predecessor: (0 + m - 1) % m = m - 1 -/
private theorem pred_mod_zero (m : ℕ) (hm : m ≥ 1) :
    (0 + m - 1) % m = m - 1 := by
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

-- Closing tactic for the no-derangement case analysis.
-- split_ifs resolves j-conditions; omega kills impossible branches;
-- fin_cases + simp_all closes valid permutation triples.
set_option hygiene false in
macro "close_perm" : tactic =>
  `(tactic| split_ifs <;>
    first | omega | (fin_cases cIdx <;>
      simp_all [perm012, perm021, perm102, perm120, perm201, perm210]))

set_option maxHeartbeats 200000000 in
private theorem dLayerM2_no_derangement (m : ℕ) (hm : m ≥ 8) (heven : Even m)
    (i j : ℕ) (hi : i < m) (hj : j < m) (cIdx : Fin 3) :
    (dLayerM2 m ((i + m - 1) % m) j cIdx).val = 0 ∨
    (dLayerM2 m i ((j + m - 1) % m) cIdx).val = 1 ∨
    (dLayerM2 m i j cIdx).val = 2 := by
  by_cases hi0 : i = 0
  · -- ── i = 0 ──
    subst hi0; rw [pred_mod_zero m (by omega)]
    by_cases hj0 : j = 0
    · subst hj0; rw [pred_mod_zero m (by omega)]
      -- σ₁: first arg m-1 (far_hi), σ₂: first arg 0, j=m-1, σ₃: first arg 0, j=0
      have : ¬(m - 1 = 0) := by omega
      have : ¬(m - 1 = 1) := by omega
      have : ¬(m - 1 + 3 ≤ m / 2) := by omega
      have : m / 2 + 2 ≤ m - 1 := by omega
      have : 0 + (m - 1) = m - 1 := by omega
      have : ¬((0:ℕ) = m - 2) := by omega
      have : ¬((0:ℕ) = m - 1) := by omega
      have : ¬(m - 1 = m - 2) := by omega
      simp only [dLayerM2, *, ite_true, ite_false]
      fin_cases cIdx <;> simp [perm102, perm012]
    · rw [pred_mod_pos m j (by omega) hj hj0]
      have : ¬(m - 1 = 0) := by omega
      have : ¬(m - 1 = 1) := by omega
      have : ¬(m - 1 + 3 ≤ m / 2) := by omega
      have : m / 2 + 2 ≤ m - 1 := by omega
      simp only [dLayerM2, *, ite_true, ite_false]
      close_perm
  · -- ── i ≠ 0 ──
    rw [pred_mod_pos m i (by omega) hi hi0]
    by_cases hj0 : j = 0
    · -- ── j = 0 ──
      subst hj0; rw [pred_mod_zero m (by omega)]
      by_cases hi1 : i = 1
      · subst hi1
        simp only [dLayerM2, *, ite_true, ite_false]; close_perm
      · by_cases hflo : i + 3 ≤ m / 2
        · -- far_lo zone
          have : ¬(i = 0) := hi0; have : ¬(i = 1) := hi1
          by_cases hi2 : i = 2
          · subst hi2
            have : ¬((1:ℕ) = 0) := by omega
            simp only [dLayerM2, *, ite_true, ite_false]; close_perm
          · -- i ≥ 3, i-1 in far_lo
            have : ¬(i - 1 = 0) := by omega
            have : ¬(i - 1 = 1) := by omega
            have : i - 1 + 3 ≤ m / 2 := by omega
            simp only [dLayerM2, *, ite_true, ite_false]; close_perm
        · by_cases hfhi : m / 2 + 2 ≤ i
          · -- far_hi zone
            have : ¬(i = 0) := hi0; have : ¬(i = 1) := hi1
            have : ¬(i + 3 ≤ m / 2) := hflo
            by_cases hfhi2 : m / 2 + 3 ≤ i
            · -- i-1 in far_hi
              have : ¬(i - 1 = 0) := by omega
              have : ¬(i - 1 = 1) := by omega
              have : ¬(i - 1 + 3 ≤ m / 2) := by omega
              have : m / 2 + 2 ≤ i - 1 := by omega
              simp only [dLayerM2, *, ite_true, ite_false]; close_perm
            · -- i = m/2+2, i-1 = m/2+1 (center c+1 fallthrough)
              have : ¬(i - 1 = 0) := by omega
              have : ¬(i - 1 = 1) := by omega
              have : ¬(i - 1 + 3 ≤ m / 2) := by omega
              have : ¬(m / 2 + 2 ≤ i - 1) := by omega
              have : ¬(i - 1 = m / 2 - 2) := by omega
              have : ¬(i - 1 = m / 2 - 1) := by omega
              have : ¬(i - 1 = m / 2) := by omega
              simp only [dLayerM2, *, ite_true, ite_false]; close_perm
          · -- center band: m/2-2 ≤ i ≤ m/2+1
            have : ¬(i = 0) := hi0; have : ¬(i = 1) := hi1
            have : ¬(i + 3 ≤ m / 2) := hflo
            have : ¬(m / 2 + 2 ≤ i) := hfhi
            by_cases hcm2 : i = m / 2 - 2
            · subst hcm2
              have hm23 : m / 2 - 2 - 1 = m / 2 - 3 := by omega
              rw [hm23]
              have : ¬(m / 2 - 3 = 0) := by omega
              by_cases hm10 : m / 2 - 3 = 1
              · -- m = 8, i-1 = 1
                simp only [dLayerM2, *, ite_true, ite_false]; close_perm
              · -- m ≥ 10, i-1 in far_lo
                have : m / 2 - 3 + 3 ≤ m / 2 := by omega
                simp only [dLayerM2, *, ite_true, ite_false]; close_perm
            · by_cases hcm1 : i = m / 2 - 1
              · subst hcm1
                have hm12 : m / 2 - 1 - 1 = m / 2 - 2 := by omega
                rw [hm12]
                have : ¬(m / 2 - 2 = 0) := by omega
                have : ¬(m / 2 - 2 = 1) := by omega
                have : ¬(m / 2 - 2 + 3 ≤ m / 2) := by omega
                have : ¬(m / 2 + 2 ≤ m / 2 - 2) := by omega
                have : m / 2 - 2 = m / 2 - 2 := rfl
                have : ¬(m / 2 - 1 = m / 2 - 2) := by omega
                have : m / 2 - 1 = m / 2 - 1 := rfl
                simp only [dLayerM2, *, ite_true, ite_false]; close_perm
              · by_cases hc : i = m / 2
                · subst hc
                  have : m / 2 - 1 = m / 2 - 1 := rfl
                  have : ¬(m / 2 - 1 = 0) := by omega
                  have : ¬(m / 2 - 1 = 1) := by omega
                  have : ¬(m / 2 - 1 + 3 ≤ m / 2) := by omega
                  have : ¬(m / 2 + 2 ≤ m / 2 - 1) := by omega
                  have : ¬(m / 2 - 1 = m / 2 - 2) := by omega
                  have : ¬(m / 2 = m / 2 - 2) := by omega
                  have : ¬(m / 2 = m / 2 - 1) := by omega
                  have : m / 2 = m / 2 := rfl
                  simp only [dLayerM2, *, ite_true, ite_false]; close_perm
                · -- i = m/2+1 (fallthrough)
                  have : i - 1 = m / 2 := by omega
                  have : ¬((m / 2 : ℕ) = 0) := by omega
                  have : ¬((m / 2 : ℕ) = 1) := by omega
                  have : ¬(m / 2 + 3 ≤ m / 2) := by omega
                  have : ¬(m / 2 + 2 ≤ m / 2) := by omega
                  have : ¬((m / 2 : ℕ) = m / 2 - 2) := by omega
                  have : ¬((m / 2 : ℕ) = m / 2 - 1) := by omega
                  simp only [dLayerM2, *, ite_true, ite_false]; close_perm
    · -- ── j ≠ 0 ──
      rw [pred_mod_pos m j (by omega) hj hj0]
      by_cases hi1 : i = 1
      · subst hi1
        have : ¬((0:ℕ) = 1) := by omega
        simp only [dLayerM2, *, ite_true, ite_false]; close_perm
      · by_cases hflo : i + 3 ≤ m / 2
        · -- far_lo zone
          have : ¬(i = 0) := hi0; have : ¬(i = 1) := hi1
          by_cases hi2 : i = 2
          · subst hi2
            have : ¬((1:ℕ) = 0) := by omega
            simp only [dLayerM2, *, ite_true, ite_false]; close_perm
          · have : ¬(i - 1 = 0) := by omega
            have : ¬(i - 1 = 1) := by omega
            have : i - 1 + 3 ≤ m / 2 := by omega
            simp only [dLayerM2, *, ite_true, ite_false]; close_perm
        · by_cases hfhi : m / 2 + 2 ≤ i
          · -- far_hi zone
            have : ¬(i = 0) := hi0; have : ¬(i = 1) := hi1
            have : ¬(i + 3 ≤ m / 2) := hflo
            by_cases hfhi2 : m / 2 + 3 ≤ i
            · have : ¬(i - 1 = 0) := by omega
              have : ¬(i - 1 = 1) := by omega
              have : ¬(i - 1 + 3 ≤ m / 2) := by omega
              have : m / 2 + 2 ≤ i - 1 := by omega
              simp only [dLayerM2, *, ite_true, ite_false]; close_perm
            · -- i = m/2+2, i-1 = m/2+1
              have : ¬(i - 1 = 0) := by omega
              have : ¬(i - 1 = 1) := by omega
              have : ¬(i - 1 + 3 ≤ m / 2) := by omega
              have : ¬(m / 2 + 2 ≤ i - 1) := by omega
              have : ¬(i - 1 = m / 2 - 2) := by omega
              have : ¬(i - 1 = m / 2 - 1) := by omega
              have : ¬(i - 1 = m / 2) := by omega
              simp only [dLayerM2, *, ite_true, ite_false]; close_perm
          · -- center band
            have : ¬(i = 0) := hi0; have : ¬(i = 1) := hi1
            have : ¬(i + 3 ≤ m / 2) := hflo
            have : ¬(m / 2 + 2 ≤ i) := hfhi
            by_cases hcm2 : i = m / 2 - 2
            · subst hcm2
              have hm23 : m / 2 - 2 - 1 = m / 2 - 3 := by omega
              rw [hm23]
              have : ¬(m / 2 - 3 = 0) := by omega
              by_cases hm10 : m / 2 - 3 = 1
              · simp only [dLayerM2, *, ite_true, ite_false]; close_perm
              · have : m / 2 - 3 + 3 ≤ m / 2 := by omega
                simp only [dLayerM2, *, ite_true, ite_false]; close_perm
            · by_cases hcm1 : i = m / 2 - 1
              · subst hcm1
                have hm12 : m / 2 - 1 - 1 = m / 2 - 2 := by omega
                rw [hm12]
                have : ¬(m / 2 - 2 = 0) := by omega
                have : ¬(m / 2 - 2 = 1) := by omega
                have : ¬(m / 2 - 2 + 3 ≤ m / 2) := by omega
                have : ¬(m / 2 + 2 ≤ m / 2 - 2) := by omega
                have : m / 2 - 2 = m / 2 - 2 := rfl
                have : ¬(m / 2 - 1 = m / 2 - 2) := by omega
                have : m / 2 - 1 = m / 2 - 1 := rfl
                simp only [dLayerM2, *, ite_true, ite_false]; close_perm
              · by_cases hc : i = m / 2
                · subst hc
                  have : m / 2 - 1 = m / 2 - 1 := rfl
                  have : ¬(m / 2 - 1 = 0) := by omega
                  have : ¬(m / 2 - 1 = 1) := by omega
                  have : ¬(m / 2 - 1 + 3 ≤ m / 2) := by omega
                  have : ¬(m / 2 + 2 ≤ m / 2 - 1) := by omega
                  have : ¬(m / 2 - 1 = m / 2 - 2) := by omega
                  have : ¬(m / 2 = m / 2 - 2) := by omega
                  have : ¬(m / 2 = m / 2 - 1) := by omega
                  have : m / 2 = m / 2 := rfl
                  simp only [dLayerM2, *, ite_true, ite_false]; close_perm
                · -- i = m/2+1
                  have : i - 1 = m / 2 := by omega
                  have : ¬((m / 2 : ℕ) = 0) := by omega
                  have : ¬((m / 2 : ℕ) = 1) := by omega
                  have : ¬(m / 2 + 3 ≤ m / 2) := by omega
                  have : ¬(m / 2 + 2 ≤ m / 2) := by omega
                  have : ¬((m / 2 : ℕ) = m / 2 - 2) := by omega
                  have : ¬((m / 2 : ℕ) = m / 2 - 1) := by omega
                  simp only [dLayerM2, *, ite_true, ite_false]; close_perm

/-- In the uniform zone (s + 3 ≤ m), dEven returns perm012. -/
private theorem dEven_uniform_eq (m i j k : ℕ) (hs : (i + j + k) % m + 3 ≤ m) :
    dEven m i j k = perm012 := by
  simp only [dEven]; split_ifs with h
  · rfl

/-- perm012 is the identity on Fin 3. -/
private theorem perm012_id : ∀ c : Fin 3, perm012 c = c := by decide

/-- All three predecessors have the same s-value mod m: (vsum w + m - 1) % m.
    This is the key structural fact: decrementing any coordinate decreases s by 1. -/
private theorem pred_s_eq (m : ℕ) (hm : m ≥ 1) (a b : ℕ) :
    ((a + m - 1) % m + b) % m = (a + b + m - 1) % m := by
  conv_lhs => rw [show (a + m - 1) % m + b = (a + m - 1) % m + b from rfl]
  rw [Nat.mod_add_mod]; congr 1; omega

/-- When vsum w % m ∈ {1,...,m-2}, predecessor s-value is in the uniform zone. -/
private theorem pred_in_uniform (m : ℕ) (hm : m ≥ 8) (w : ℕ × ℕ × ℕ)
    (h1 : 1 ≤ vsum w % m) (h2 : vsum w % m + 2 ≤ m) :
    (vsum w + m - 1) % m + 3 ≤ m := by
  have : (vsum w + m - 1) % m = vsum w % m - 1 := by
    rw [show vsum w + m - 1 = vsum w + (m - 1) from by omega, Nat.add_mod,
        Nat.mod_eq_of_lt (show m - 1 < m by omega),
        show vsum w % m + (m - 1) = (vsum w % m - 1) + m from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The function d ↦ dEven(pred_d(w))(cIdx) always has a fixed point.
    This ensures evenPred always picks a valid predecessor. -/
private theorem pred_has_fixed_point (m : ℕ) (hm : m ≥ 8) (heven : Even m) (cIdx : Fin 3)
    (w : ℕ × ℕ × ℕ) (hw : inRange m w) :
    (dEven m ((w.1 + m - 1) % m) w.2.1 w.2.2 cIdx).val = 0 ∨
    (dEven m w.1 ((w.2.1 + m - 1) % m) w.2.2 cIdx).val = 1 ∨
    (dEven m w.1 w.2.1 ((w.2.2 + m - 1) % m) cIdx).val = 2 := by
  set sw := vsum w % m with hsw_def
  -- Case 1: sw ∈ {1,...,m-2} — predecessors in uniform zone
  by_cases h_unif : 1 ≤ sw ∧ sw + 2 ≤ m
  · have hs := pred_in_uniform m hm w h_unif.1 h_unif.2
    -- All three predecessors have s-value in uniform zone.
    -- We need to show the s-value at each predecessor satisfies the uniform bound.
    -- pred_0: s = ((w.1+m-1)%m + w.2.1 + w.2.2) % m
    have hs0 : ((w.1 + m - 1) % m + w.2.1 + w.2.2) % m + 3 ≤ m := by
      rw [show (w.1+m-1)%m + w.2.1 + w.2.2 = (w.1+m-1)%m + (w.2.1+w.2.2) from by omega,
          Nat.mod_add_mod,
          show w.1 + m - 1 + (w.2.1 + w.2.2) = vsum w + m - 1 from by unfold vsum; omega]
      exact hs
    have hs1 : (w.1 + (w.2.1 + m - 1) % m + w.2.2) % m + 3 ≤ m := by
      rw [show w.1 + (w.2.1+m-1)%m + w.2.2 = (w.2.1+m-1)%m + (w.1+w.2.2) from by omega,
          Nat.mod_add_mod,
          show w.2.1 + m - 1 + (w.1 + w.2.2) = vsum w + m - 1 from by unfold vsum; omega]
      exact hs
    have hs2 : (w.1 + w.2.1 + (w.2.2 + m - 1) % m) % m + 3 ≤ m := by
      rw [show w.1 + w.2.1 + (w.2.2+m-1)%m = (w.2.2+m-1)%m + (w.1+w.2.1) from by omega,
          Nat.mod_add_mod,
          show w.2.2 + m - 1 + (w.1 + w.2.1) = vsum w + m - 1 from by unfold vsum; omega]
      exact hs
    have h0 := dEven_uniform_eq m ((w.1+m-1)%m) w.2.1 w.2.2 hs0
    have h1 := dEven_uniform_eq m w.1 ((w.2.1+m-1)%m) w.2.2 hs1
    have h2 := dEven_uniform_eq m w.1 w.2.1 ((w.2.2+m-1)%m) hs2
    -- perm012 is identity, so g(d) = cIdx for all d
    simp only [h0, h1, h2, perm012_id]
    fin_cases cIdx <;> simp
  · -- Case 2: sw = 0 — predecessors at s = m-1
    by_cases h_zero : sw = 0
    · -- At s = m-1, dEven depends only on i. pred_1 and pred_2 share i = w.1.
      have hvw0 : vsum w % m = 0 := by rw [← hsw_def]; exact h_zero
      -- Predecessor s-value is m - 1
      have hs_pred : (vsum w + m - 1) % m = m - 1 := by
        rw [show vsum w + m - 1 = vsum w + (m - 1) from by omega,
            Nat.add_mod, hvw0, Nat.zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      -- Each predecessor has the same s-value mod m (via Nat.mod_add_mod)
      have hs0 : ((w.1+m-1)%m + w.2.1 + w.2.2) % m = m - 1 := by
        rw [show (w.1+m-1)%m + w.2.1 + w.2.2 = (w.1+m-1)%m + (w.2.1+w.2.2) from by omega,
            Nat.mod_add_mod,
            show w.1+m-1+(w.2.1+w.2.2) = vsum w+m-1 from by unfold vsum; omega, hs_pred]
      have hs1 : (w.1 + (w.2.1+m-1)%m + w.2.2) % m = m - 1 := by
        rw [show w.1+(w.2.1+m-1)%m+w.2.2 = (w.2.1+m-1)%m+(w.1+w.2.2) from by omega,
            Nat.mod_add_mod,
            show w.2.1+m-1+(w.1+w.2.2) = vsum w+m-1 from by unfold vsum; omega, hs_pred]
      have hs2 : (w.1 + w.2.1 + (w.2.2+m-1)%m) % m = m - 1 := by
        rw [show w.1+w.2.1+(w.2.2+m-1)%m = (w.2.2+m-1)%m+(w.1+w.2.1) from by omega,
            Nat.mod_add_mod,
            show w.2.2+m-1+(w.1+w.2.1) = vsum w+m-1 from by unfold vsum; omega, hs_pred]
      -- dEven at s = m-1 reduces to: if i = c-1 ∨ i = c then perm210 else perm120
      -- Use dEven unfolding with the known s-values
      -- pred_1 (i=w.1) and pred_2 (i=w.1) get the same permutation.
      -- For each cIdx, at least one of f(0)=0, f(1)=1, f(2)=2 holds.
      -- perm210: 0→2, 1→1, 2→0;  perm120: 0→1, 1→2, 2→0
      -- Both map 2→0, so cIdx=2 always has f(0)=f(1)=f(2)=0, giving f(0)=0.
      -- For cIdx=0: perm210 gives 2 (f(2)=2), perm120 gives 1 (f(1)=1).
      -- For cIdx=1: perm210 gives 1 (f(1)=1), perm120 gives 2 (f(2)=2).
      -- Formalize via unfolding + fin_cases
      unfold dEven at *
      simp only [hs0, hs1, hs2, show ¬(m - 1 + 3 ≤ m) from by omega,
                  show m - 1 + 1 = m from by omega, ite_false, ite_true]
      -- Now the goal has if-expressions on i-values, and cIdx
      fin_cases cIdx
      · -- cIdx = 0: perm210(0)=2, perm120(0)=1
        right; split_ifs <;> simp [perm210, perm120]
      · -- cIdx = 1: perm210(1)=1, perm120(1)=2
        right; split_ifs <;> simp [perm210, perm120]
      · -- cIdx = 2: both perms map 2→0
        left; split_ifs <;> simp [perm210, perm120]
    · -- Case 3: sw = m-1 — predecessors at s = m-2 (dLayerM2 zone)
      have hsw_lt : sw < m := by rw [hsw_def]; exact Nat.mod_lt _ (by omega)
      have hsw_m1 : sw = m - 1 := by omega
      have hsw_val : vsum w % m = m - 1 := by rw [← hsw_def]; exact hsw_m1
      -- Predecessor s-value is m - 2
      have hs_pred : (vsum w + m - 1) % m = m - 2 := by
        rw [show vsum w + m - 1 = vsum w + (m - 1) from by omega,
            Nat.add_mod, hsw_val, Nat.mod_eq_of_lt (show m - 1 < m by omega),
            show m - 1 + (m - 1) = (m - 2) + m from by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      -- Each predecessor has s-value m - 2 via Nat.mod_add_mod
      have hs0 : ((w.1+m-1)%m + w.2.1 + w.2.2) % m = m - 2 := by
        rw [show (w.1+m-1)%m + w.2.1 + w.2.2 = (w.1+m-1)%m + (w.2.1+w.2.2) from by omega,
            Nat.mod_add_mod,
            show w.1+m-1+(w.2.1+w.2.2) = vsum w+m-1 from by unfold vsum; omega, hs_pred]
      have hs1 : (w.1 + (w.2.1+m-1)%m + w.2.2) % m = m - 2 := by
        rw [show w.1+(w.2.1+m-1)%m+w.2.2 = (w.2.1+m-1)%m+(w.1+w.2.2) from by omega,
            Nat.mod_add_mod,
            show w.2.1+m-1+(w.1+w.2.2) = vsum w+m-1 from by unfold vsum; omega, hs_pred]
      have hs2 : (w.1 + w.2.1 + (w.2.2+m-1)%m) % m = m - 2 := by
        rw [show w.1+w.2.1+(w.2.2+m-1)%m = (w.2.2+m-1)%m+(w.1+w.2.1) from by omega,
            Nat.mod_add_mod,
            show w.2.2+m-1+(w.1+w.2.1) = vsum w+m-1 from by unfold vsum; omega, hs_pred]
      -- dEven at s = m-2 reduces to dLayerM2 (¬(m-2+3≤m), ¬(m-2+1=m))
      have hd0 : dEven m ((w.1+m-1)%m) w.2.1 w.2.2 = dLayerM2 m ((w.1+m-1)%m) w.2.1 := by
        unfold dEven; simp only [hs0, show ¬(m - 2 + 3 ≤ m) from by omega,
          show ¬(m - 2 + 1 = m) from by omega, ite_false]
      have hd1 : dEven m w.1 ((w.2.1+m-1)%m) w.2.2 = dLayerM2 m w.1 ((w.2.1+m-1)%m) := by
        unfold dEven; simp only [hs1, show ¬(m - 2 + 3 ≤ m) from by omega,
          show ¬(m - 2 + 1 = m) from by omega, ite_false]
      have hd2 : dEven m w.1 w.2.1 ((w.2.2+m-1)%m) = dLayerM2 m w.1 w.2.1 := by
        unfold dEven; simp only [hs2, show ¬(m - 2 + 3 ≤ m) from by omega,
          show ¬(m - 2 + 1 = m) from by omega, ite_false]
      rw [hd0, hd1, hd2]
      exact dLayerM2_no_derangement m hm heven w.1 w.2.1 hw.1 hw.2.1 cIdx

/-- The predecessor always maps forward to the original vertex. -/
theorem evenPred_right_inv (m : ℕ) (hm : m ≥ 8) (heven : Even m) (cIdx : Fin 3)
    (w : ℕ × ℕ × ℕ) (hw : inRange m w) :
    evenSucc m cIdx (evenPred m cIdx w) = w := by
  have hfp := pred_has_fixed_point m hm heven cIdx w hw
  simp only [evenPred]
  split
  · exact evenSucc_pred_coord0 m (by omega) cIdx w hw ‹_›
  · split
    · exact evenSucc_pred_coord1 m (by omega) cIdx w hw ‹_›
    · -- Else-else: from fixed point lemma, must have g(2) = 2
      rename_i h0 h1
      apply evenSucc_pred_coord2 m (by omega) cIdx w hw
      rcases hfp with h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · exact h

/-! ### Successor injectivity via Fintype surjectivity -/

/-- evenSucc is injective on in-range vertices.
    Proof: evenSucc maps in-range vertices to in-range vertices (a finite set).
    By evenPred_right_inv, it has a right inverse, hence is surjective.
    On a finite set, surjective → injective. -/
theorem evenSucc_injective (m : ℕ) (hm : m ≥ 8) (heven : Even m) (cIdx : Fin 3)
    (v₁ v₂ : ℕ × ℕ × ℕ) (h₁ : inRange m v₁) (h₂ : inRange m v₂)
    (heq : evenSucc m cIdx v₁ = evenSucc m cIdx v₂) : v₁ = v₂ := by
  -- Work on the finite subtype {v // inRange m v}
  let S := {v : ℕ × ℕ × ℕ // inRange m v}
  -- S is finite (equivalent to Fin m × Fin m × Fin m)
  haveI : Finite S := Finite.of_surjective
    (fun (v : Fin m × Fin m × Fin m) =>
      (⟨(v.1.val, v.2.1.val, v.2.2.val), v.1.isLt, v.2.1.isLt, v.2.2.isLt⟩ : S))
    (fun ⟨⟨i, j, k⟩, hi, hj, hk⟩ => ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), rfl⟩)
  -- Restricted successor on S
  let f : S → S := fun ⟨v, hv⟩ =>
    ⟨evenSucc m cIdx v, evenSucc_inRange m (by omega) cIdx v hv⟩
  -- f is surjective via evenPred right inverse
  have hf_surj : Function.Surjective f := fun ⟨w, hw⟩ =>
    ⟨⟨evenPred m cIdx w, evenPred_inRange m (by omega) cIdx w hw⟩,
     Subtype.ext (evenPred_right_inv m hm heven cIdx w hw)⟩
  -- On finite type, surjective → injective
  have hf_inj := Finite.injective_iff_surjective.mpr hf_surj
  -- Apply to our specific vertices
  have hfeq : f ⟨v₁, h₁⟩ = f ⟨v₂, h₂⟩ := Subtype.ext heq
  have hinj := @hf_inj ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ hfeq
  exact congrArg Subtype.val hinj

/-- Injectivity of iterates follows from injectivity of the base function. -/
theorem evenIter_injective (m : ℕ) (hm : m ≥ 8) (heven : Even m) (cIdx : Fin 3) (t : ℕ)
    (v₁ v₂ : ℕ × ℕ × ℕ) (h₁ : inRange m v₁) (h₂ : inRange m v₂)
    (heq : (evenSucc m cIdx)^[t] v₁ = (evenSucc m cIdx)^[t] v₂) :
    v₁ = v₂ := by
  induction t with
  | zero => simpa using heq
  | succ n ih =>
    apply ih
    apply evenSucc_injective m hm heven cIdx
    · exact evenIter_inRange m (by omega) cIdx v₁ h₁ n
    · exact evenIter_inRange m (by omega) cIdx v₂ h₂ n
    · simp only [Function.iterate_succ', Function.comp_apply] at heq
      exact heq

/-- Macro-successor is injective on in-range vertices. -/
theorem evenMacro_injective (m : ℕ) (hm : m ≥ 8) (heven : Even m) (cIdx : Fin 3)
    (v₁ v₂ : ℕ × ℕ × ℕ) (h₁ : inRange m v₁) (h₂ : inRange m v₂)
    (heq : evenMacro m cIdx v₁ = evenMacro m cIdx v₂) : v₁ = v₂ :=
  evenIter_injective m hm heven cIdx m v₁ v₂ h₁ h₂ heq
