/-
# Even m ≥ 8 — Return Map Computation

The macro-step (m iterations of evenSucc) restricted to the s=0 fiber
defines a return map F on ℤ_m². We compute F(i,j) in closed form by
decomposing the m steps into:
  • m−2 uniform steps (s = 0 to m−3): each bumps coordinate 0 (i)
  • 1 step at s = m−2: direction from dLayerM2
  • 1 step at s = m−1: direction from perm120 or perm210

This file proves the closed-form return map, which is the key
ingredient for the single-cyclicity proof.
-/

import ClaudeCycles.EvenBasic
import ClaudeCycles.EvenSweep

/-! ### Step 1: Uniform steps bump coordinate 0 for cIdx = 0 -/

/-- In the uniform zone (s + 3 ≤ m), dEven = perm012, so cIdx=0 bumps i. -/
theorem evenSucc_bump_i (m : ℕ) (i j k : ℕ)
    (hs : (i + j + k) % m + 3 ≤ m) :
    evenSucc m 0 (i, j, k) = ((i + 1) % m, j, k) := by
  simp only [evenSucc, evenStep, dEven]
  simp only [hs, ite_true, perm012, Matrix.cons_val_zero]

/-- After t uniform steps from an s=0 vertex, only i changes. -/
theorem uniform_iter (m : ℕ) (hm : m ≥ 8) (i j k : ℕ)
    (hi : i < m) (_hj : j < m) (_hk : k < m)
    (hs0 : (i + j + k) % m = 0) (t : ℕ) (ht : t ≤ m - 2) :
    (evenSucc m 0)^[t] (i, j, k) = ((i + t) % m, j, k) := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    have hn : n ≤ m - 2 := by omega
    rw [ih hn]
    have hs_n : ((i + n) % m + j + k) % m = n := by
      rw [Nat.add_assoc, Nat.mod_add_mod]
      rw [show i + n + (j + k) = (i + j + k) + n from by omega]
      rw [Nat.add_mod, hs0, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hunif : ((i + n) % m + j + k) % m + 3 ≤ m := by rw [hs_n]; omega
    rw [evenSucc_bump_i m ((i + n) % m) j k hunif]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-! ### Step 2: The state after m-2 uniform steps -/

/-- After m-2 steps from (i, j, k) with s=0, we're at ((i+(m-2))%m, j, k). -/
theorem after_uniform (m : ℕ) (hm : m ≥ 8) (i j k : ℕ)
    (hi : i < m) (hj : j < m) (hk : k < m)
    -- hj, hk needed by uniform_iter
    (hs0 : (i + j + k) % m = 0) :
    (evenSucc m 0)^[m - 2] (i, j, k) = ((i + (m - 2)) % m, j, k) := by
  exact uniform_iter m hm i j k hi hj hk hs0 (m - 2) (le_refl _)

/-! ### Step 3: One step at s = m-2 (dLayerM2 determines direction) -/

/-- At s = m-2, dEven reduces to dLayerM2. -/
theorem dEven_at_m2 (m : ℕ) (hm : m ≥ 8) (i j k : ℕ)
    (hs : (i + j + k) % m = m - 2) :
    dEven m i j k = dLayerM2 m i j := by
  simp only [dEven]
  have h1 : ¬((i + j + k) % m + 3 ≤ m) := by rw [hs]; omega
  have h2 : ¬((i + j + k) % m + 1 = m) := by rw [hs]; omega
  simp [h1, h2]

/-- At s = m-1, dEven returns perm210 if i ∈ {c-1, c}, else perm120. -/
theorem dEven_at_m1 (m : ℕ) (hm : m ≥ 8) (i j k : ℕ)
    (hs : (i + j + k) % m = m - 1) :
    dEven m i j k = if i = m / 2 - 1 ∨ i = m / 2 then perm210 else perm120 := by
  simp only [dEven]
  have h1 : ¬((i + j + k) % m + 3 ≤ m) := by rw [hs]; omega
  have h2 : (i + j + k) % m + 1 = m := by rw [hs]; omega
  simp [h1, h2]

/-! ### Step 4: Direction values for cIdx = 0 -/

@[simp] theorem perm012_0 : perm012 (0 : Fin 3) = 0 := by decide
@[simp] theorem perm120_0 : perm120 (0 : Fin 3) = 1 := by decide
@[simp] theorem perm210_0 : perm210 (0 : Fin 3) = 2 := by decide
@[simp] theorem perm102_0 : perm102 (0 : Fin 3) = 1 := by decide
@[simp] theorem perm021_0 : perm021 (0 : Fin 3) = 0 := by decide
@[simp] theorem perm201_0 : perm201 (0 : Fin 3) = 2 := by decide

/-! ### Step 5: s-value helpers -/

/-- Helper: s-value at ((i+m-2)%m, j, k) when starting s=0. -/
theorem s_after_m2_steps (m : ℕ) (hm : m ≥ 8) (i j k : ℕ)
    (hs0 : (i + j + k) % m = 0) :
    ((i + (m - 2)) % m + j + k) % m = m - 2 := by
  rw [Nat.add_assoc, Nat.mod_add_mod,
      show i + (m - 2) + (j + k) = (i + j + k) + (m - 2) from by omega,
      Nat.add_mod, hs0, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : m - 2 < m)]

/-! ### Step 6: Stepping lemmas by direction -/

/-- When dEven maps cIdx=0 to direction 0, evenSucc bumps i. -/
theorem evenSucc_of_dir0 (m : ℕ) (i j k : ℕ)
    (hd : (dEven m i j k) (0 : Fin 3) = 0) :
    evenSucc m 0 (i, j, k) = ((i + 1) % m, j, k) := by
  simp only [evenSucc, evenStep]
  have hval : ((dEven m i j k) (0 : Fin 3)).val = 0 := by
    rw [hd]; rfl
  simp only [hval]

/-- When dEven maps cIdx=0 to direction 1, evenSucc bumps j. -/
theorem evenSucc_of_dir1 (m : ℕ) (i j k : ℕ)
    (hd : (dEven m i j k) (0 : Fin 3) = 1) :
    evenSucc m 0 (i, j, k) = (i, (j + 1) % m, k) := by
  simp only [evenSucc, evenStep]
  have hval : ((dEven m i j k) (0 : Fin 3)).val = 1 := by
    rw [hd]; rfl
  simp only [hval]

/-- When dEven maps cIdx=0 to direction 2, evenSucc bumps k. -/
theorem evenSucc_of_dir2 (m : ℕ) (i j k : ℕ)
    (hd : (dEven m i j k) (0 : Fin 3) = 2) :
    evenSucc m 0 (i, j, k) = (i, j, (k + 1) % m) := by
  simp only [evenSucc, evenStep]
  have hval : ((dEven m i j k) (0 : Fin 3)).val = 2 := by
    rw [hd]; rfl
  simp only [hval]

/-! ### Step 7: s-value after m-1 steps -/

/-- s-value at ((i+m-1)%m, j, k) when starting s=0 is m-1. -/
theorem s_after_m1_steps (m : ℕ) (hm : m ≥ 8) (i j k : ℕ)
    (hs0 : (i + j + k) % m = 0) :
    ((i + (m - 1)) % m + j + k) % m = m - 1 := by
  rw [Nat.add_assoc, Nat.mod_add_mod,
      show i + (m - 1) + (j + k) = (i + j + k) + (m - 1) from by omega,
      Nat.add_mod, hs0, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : m - 1 < m)]

/-! ### The default return map: F(i,j) = (i-1, j+1) -/

/-- In the default case (dLayerM2(0)=0 at s=m-2, and not in center rows at s=m-1),
    the return map is F(i,j) = ((i+(m-1))%m, (j+1)%m, k'). -/
theorem macro_default (m : ℕ) (hm : m ≥ 8) (_heven : Even m)
    (i j : ℕ) (hi : i < m) (hj : j < m)
    (hs0 : (i + j + (m - i - j) % m) % m = 0)
    (hdlm : (dLayerM2 m ((i + (m - 2)) % m) j) (0 : Fin 3) = 0)
    (hnotc : ¬((i + (m - 1)) % m = m / 2 - 1 ∨ (i + (m - 1)) % m = m / 2)) :
    evenMacro m 0 (i, j, (m - i - j) % m) =
      ((i + (m - 1)) % m, (j + 1) % m, (m - i - j) % m) := by
  set k := (m - i - j) % m with hk_def
  have hk_lt : k < m := Nat.mod_lt _ (by omega)
  simp only [evenMacro]
  -- Step 1: after m-2 uniform steps
  have h_m2 : (evenSucc m 0)^[m - 2] (i, j, k) = ((i + (m - 2)) % m, j, k) :=
    after_uniform m hm i j k hi hj hk_lt hs0
  -- Step 2: after m-1 steps (one more after m-2)
  set i₁ := (i + (m - 2)) % m with hi₁_def
  have hs_m2 : (i₁ + j + k) % m = m - 2 := s_after_m2_steps m hm i j k hs0
  have hd_m2 : (dEven m i₁ j k) (0 : Fin 3) = 0 := by
    rw [dEven_at_m2 m hm i₁ j k hs_m2]; exact hdlm
  have hi₁_succ : (i₁ + 1) % m = (i + (m - 1)) % m := by
    simp only [i₁]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have h_m1 : (evenSucc m 0)^[m - 1] (i, j, k) = ((i + (m - 1)) % m, j, k) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 2)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 2).succ = m - 1 from by omega] at hsplit
    rw [hsplit, h_m2, evenSucc_of_dir0 m i₁ j k hd_m2, hi₁_succ]
  -- Step 3: after m steps (one more after m-1)
  set i₂ := (i + (m - 1)) % m with hi₂_def
  have hs_m1 : (i₂ + j + k) % m = m - 1 := s_after_m1_steps m hm i j k hs0
  have hd_m1 : (dEven m i₂ j k) (0 : Fin 3) = 1 := by
    rw [dEven_at_m1 m hm i₂ j k hs_m1]; simp [hnotc]
  have h_m : (evenSucc m 0)^[m] (i, j, k) = (i₂, (j + 1) % m, k) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 1)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 1).succ = m from by omega] at hsplit
    rw [hsplit, h_m1, evenSucc_of_dir1 m i₂ j k hd_m1]
  exact h_m

/-! ### The repair return map: F(i,j) = (i-1, j, k+1) at center rows -/

/-- When i+(m-1) ∈ {c-1, c} (i.e., original i ∈ {c, c+1}), and dLayerM2(0)=0,
    the return map bumps k instead of j: F(i,j,k) = ((i+(m-1))%m, j, (k+1)%m). -/
theorem macro_repair (m : ℕ) (hm : m ≥ 8)
    (i j : ℕ) (hi : i < m) (hj : j < m)
    (hs0 : (i + j + (m - i - j) % m) % m = 0)
    (hdlm : (dLayerM2 m ((i + (m - 2)) % m) j) (0 : Fin 3) = 0)
    (hc : (i + (m - 1)) % m = m / 2 - 1 ∨ (i + (m - 1)) % m = m / 2) :
    evenMacro m 0 (i, j, (m - i - j) % m) =
      ((i + (m - 1)) % m, j, ((m - i - j) % m + 1) % m) := by
  set k := (m - i - j) % m with hk_def
  have hk_lt : k < m := Nat.mod_lt _ (by omega)
  simp only [evenMacro]
  -- After m-2 uniform steps
  have h_m2 : (evenSucc m 0)^[m - 2] (i, j, k) = ((i + (m - 2)) % m, j, k) :=
    after_uniform m hm i j k hi hj hk_lt hs0
  -- Step m-1: same as default (bump i)
  set i₁ := (i + (m - 2)) % m with hi₁_def
  have hs_m2 : (i₁ + j + k) % m = m - 2 := s_after_m2_steps m hm i j k hs0
  have hd_m2 : (dEven m i₁ j k) (0 : Fin 3) = 0 := by
    rw [dEven_at_m2 m hm i₁ j k hs_m2]; exact hdlm
  have hi₁_succ : (i₁ + 1) % m = (i + (m - 1)) % m := by
    simp only [i₁]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  have h_m1 : (evenSucc m 0)^[m - 1] (i, j, k) = ((i + (m - 1)) % m, j, k) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 2)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 2).succ = m - 1 from by omega] at hsplit
    rw [hsplit, h_m2, evenSucc_of_dir0 m i₁ j k hd_m2, hi₁_succ]
  -- Step m: perm210 since i₂ ∈ {c-1, c}, so cIdx=0 → direction 2 → bump k
  set i₂ := (i + (m - 1)) % m with hi₂_def
  have hs_m1 : (i₂ + j + k) % m = m - 1 := s_after_m1_steps m hm i j k hs0
  have hd_m1 : (dEven m i₂ j k) (0 : Fin 3) = 2 := by
    rw [dEven_at_m1 m hm i₂ j k hs_m1]; simp [hc]
  have h_m : (evenSucc m 0)^[m] (i, j, k) = (i₂, j, (k + 1) % m) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 1)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 1).succ = m from by omega] at hsplit
    rw [hsplit, h_m1, evenSucc_of_dir2 m i₂ j k hd_m1]
  exact h_m

/-! ### The invariant (i+j) mod m under the return map -/

/-- In the default case, the return map preserves i+j mod m. -/
theorem macro_default_preserves_sum (m : ℕ) (hm : m ≥ 8)
    (i j : ℕ) :
    ((i + (m - 1)) % m + (j + 1) % m) % m = (i + j) % m := by
  rw [Nat.add_mod ((i + (m - 1)) % m), Nat.mod_mod, ← Nat.add_mod]
  conv_lhs => rw [Nat.add_comm (i + (m - 1))]
  rw [Nat.mod_add_mod, show j + 1 + (i + (m - 1)) = i + j + m from by omega,
      Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]

/-- In the repair case, the return map shifts i+j mod m by m-1 (≡ -1). -/
theorem macro_repair_shifts_sum (m : ℕ) (_hm : m ≥ 8)
    (i j : ℕ) :
    ((i + (m - 1)) % m + j) % m = (i + j + (m - 1)) % m := by
  rw [Nat.add_mod ((i + (m - 1)) % m), Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

/-! ### Center-band return map variants (dLayerM2(0) ≠ 0) -/

/-- When dLayerM2(0)=1 at s=m-2 (bumps j) and not in center at s=m-1 (bumps j again),
    the return map is: i stays at (i+(m-2))%m, j advances by 2. -/
theorem macro_center_d1_nonrepair (m : ℕ) (hm : m ≥ 8)
    (i j : ℕ) (hi : i < m) (hj : j < m)
    (hs0 : (i + j + (m - i - j) % m) % m = 0)
    (hdlm : (dLayerM2 m ((i + (m - 2)) % m) j) (0 : Fin 3) = 1)
    (hnotc : ¬((i + (m - 2)) % m = m / 2 - 1 ∨ (i + (m - 2)) % m = m / 2)) :
    evenMacro m 0 (i, j, (m - i - j) % m) =
      ((i + (m - 2)) % m, (j + 2) % m, (m - i - j) % m) := by
  set k := (m - i - j) % m with hk_def
  have hk_lt : k < m := Nat.mod_lt _ (by omega)
  simp only [evenMacro]
  have h_m2 : (evenSucc m 0)^[m - 2] (i, j, k) = ((i + (m - 2)) % m, j, k) :=
    after_uniform m hm i j k hi hj hk_lt hs0
  set i₁ := (i + (m - 2)) % m
  have hs_m2 : (i₁ + j + k) % m = m - 2 := s_after_m2_steps m hm i j k hs0
  -- Step m-1: dLayerM2(0) = 1, so bump j
  have hd_m2 : (dEven m i₁ j k) (0 : Fin 3) = 1 := by
    rw [dEven_at_m2 m hm i₁ j k hs_m2]; exact hdlm
  -- After step m-1: (i₁, (j+1)%m, k)
  -- s-value: i₁ + (j+1)%m + k ≡ m-2+1 = m-1 (mod m)
  have hs_after : (i₁ + (j + 1) % m + k) % m = m - 1 := by
    conv_lhs => rw [show i₁ + (j + 1) % m + k = (j + 1) % m + (i₁ + k) from by omega]
    rw [Nat.mod_add_mod, show j + 1 + (i₁ + k) = (i₁ + j + k) + 1 from by omega,
        Nat.add_mod, hs_m2, Nat.mod_eq_of_lt (show 1 < m by omega),
        Nat.mod_eq_of_lt (show m - 2 + 1 < m by omega)]; omega
  -- Step m: perm120 (not center), so bump j again
  have hd_m1 : (dEven m i₁ ((j + 1) % m) k) (0 : Fin 3) = 1 := by
    rw [dEven_at_m1 m hm i₁ ((j + 1) % m) k hs_after]; simp [hnotc]
  -- Chain the steps
  have h_m1 : (evenSucc m 0)^[m - 1] (i, j, k) = (i₁, (j + 1) % m, k) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 2)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 2).succ = m - 1 from by omega] at hsplit
    rw [hsplit, h_m2, evenSucc_of_dir1 m i₁ j k hd_m2]
  have h_m : (evenSucc m 0)^[m] (i, j, k) = (i₁, (j + 2) % m, k) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 1)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 1).succ = m from by omega] at hsplit
    rw [hsplit, h_m1, evenSucc_of_dir1 m i₁ ((j + 1) % m) k hd_m1]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  exact h_m

/-- When dLayerM2(0)=1 at s=m-2 (bumps j) and in center at s=m-1 (bumps k),
    the return map is: i stays at (i+(m-2))%m, j advances by 1, k advances by 1. -/
theorem macro_center_d1_repair (m : ℕ) (hm : m ≥ 8)
    (i j : ℕ) (hi : i < m) (hj : j < m)
    (hs0 : (i + j + (m - i - j) % m) % m = 0)
    (hdlm : (dLayerM2 m ((i + (m - 2)) % m) j) (0 : Fin 3) = 1)
    (hc : (i + (m - 2)) % m = m / 2 - 1 ∨ (i + (m - 2)) % m = m / 2) :
    evenMacro m 0 (i, j, (m - i - j) % m) =
      ((i + (m - 2)) % m, (j + 1) % m, ((m - i - j) % m + 1) % m) := by
  set k := (m - i - j) % m with hk_def
  have hk_lt : k < m := Nat.mod_lt _ (by omega)
  simp only [evenMacro]
  have h_m2 : (evenSucc m 0)^[m - 2] (i, j, k) = ((i + (m - 2)) % m, j, k) :=
    after_uniform m hm i j k hi hj hk_lt hs0
  set i₁ := (i + (m - 2)) % m
  have hs_m2 : (i₁ + j + k) % m = m - 2 := s_after_m2_steps m hm i j k hs0
  have hd_m2 : (dEven m i₁ j k) (0 : Fin 3) = 1 := by
    rw [dEven_at_m2 m hm i₁ j k hs_m2]; exact hdlm
  have hs_after : (i₁ + (j + 1) % m + k) % m = m - 1 := by
    conv_lhs => rw [show i₁ + (j + 1) % m + k = (j + 1) % m + (i₁ + k) from by omega]
    rw [Nat.mod_add_mod, show j + 1 + (i₁ + k) = (i₁ + j + k) + 1 from by omega,
        Nat.add_mod, hs_m2, Nat.mod_eq_of_lt (show 1 < m by omega),
        Nat.mod_eq_of_lt (show m - 2 + 1 < m by omega)]; omega
  have hd_m1 : (dEven m i₁ ((j + 1) % m) k) (0 : Fin 3) = 2 := by
    rw [dEven_at_m1 m hm i₁ ((j + 1) % m) k hs_after]; simp [hc]
  have h_m1 : (evenSucc m 0)^[m - 1] (i, j, k) = (i₁, (j + 1) % m, k) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 2)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 2).succ = m - 1 from by omega] at hsplit
    rw [hsplit, h_m2, evenSucc_of_dir1 m i₁ j k hd_m2]
  have h_m : (evenSucc m 0)^[m] (i, j, k) = (i₁, (j + 1) % m, (k + 1) % m) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 1)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 1).succ = m from by omega] at hsplit
    rw [hsplit, h_m1, evenSucc_of_dir2 m i₁ ((j + 1) % m) k hd_m1]
  exact h_m

/-! ### Center-band return map variants (dLayerM2(0) = 2) -/

/-- When dLayerM2(0)=2 at s=m-2 (bumps k) and not in center at s=m-1 (bumps j),
    the return map is: i stays at (i+(m-2))%m, j advances by 1, k advances by 1. -/
theorem macro_center_d2_nonrepair (m : ℕ) (hm : m ≥ 8)
    (i j : ℕ) (hi : i < m) (hj : j < m)
    (hs0 : (i + j + (m - i - j) % m) % m = 0)
    (hdlm : (dLayerM2 m ((i + (m - 2)) % m) j) (0 : Fin 3) = 2)
    (hnotc : ¬((i + (m - 2)) % m = m / 2 - 1 ∨ (i + (m - 2)) % m = m / 2)) :
    evenMacro m 0 (i, j, (m - i - j) % m) =
      ((i + (m - 2)) % m, (j + 1) % m, ((m - i - j) % m + 1) % m) := by
  set k := (m - i - j) % m with hk_def
  have hk_lt : k < m := Nat.mod_lt _ (by omega)
  simp only [evenMacro]
  have h_m2 : (evenSucc m 0)^[m - 2] (i, j, k) = ((i + (m - 2)) % m, j, k) :=
    after_uniform m hm i j k hi hj hk_lt hs0
  set i₁ := (i + (m - 2)) % m
  have hs_m2 : (i₁ + j + k) % m = m - 2 := s_after_m2_steps m hm i j k hs0
  have hd_m2 : (dEven m i₁ j k) (0 : Fin 3) = 2 := by
    rw [dEven_at_m2 m hm i₁ j k hs_m2]; exact hdlm
  have hk_bound : k < m - 1 ∨ k = m - 1 := by omega
  have hs_after : (i₁ + j + (k + 1) % m) % m = m - 1 := by
    rcases hk_bound with h | h
    · rw [Nat.mod_eq_of_lt (by omega : k + 1 < m)]
      rw [show i₁ + j + (k + 1) = (i₁ + j + k) + 1 from by omega,
          Nat.add_mod, hs_m2, Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show m - 2 + 1 < m by omega)]; omega
    · rw [h, show m - 1 + 1 = m from by omega, Nat.mod_self, Nat.add_zero]
      have h1 := hs_m2; rw [h] at h1
      rw [← Nat.add_mod_right (i₁ + j) m,
          show i₁ + j + m = i₁ + j + (m - 1) + 1 from by omega,
          Nat.add_mod, h1, Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show m - 2 + 1 < m by omega)]
      omega
  have hd_m1 : (dEven m i₁ j ((k + 1) % m)) (0 : Fin 3) = 1 := by
    rw [dEven_at_m1 m hm i₁ j ((k + 1) % m) hs_after]; simp [hnotc]
  have h_m1 : (evenSucc m 0)^[m - 1] (i, j, k) = (i₁, j, (k + 1) % m) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 2)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 2).succ = m - 1 from by omega] at hsplit
    rw [hsplit, h_m2, evenSucc_of_dir2 m i₁ j k hd_m2]
  have h_m : (evenSucc m 0)^[m] (i, j, k) = (i₁, (j + 1) % m, (k + 1) % m) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 1)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 1).succ = m from by omega] at hsplit
    rw [hsplit, h_m1, evenSucc_of_dir1 m i₁ j ((k + 1) % m) hd_m1]
  exact h_m

/-- When dLayerM2(0)=2 at s=m-2 (bumps k) and in center at s=m-1 (bumps k again),
    the return map is: i stays at (i+(m-2))%m, j unchanged, k advances by 2. -/
theorem macro_center_d2_repair (m : ℕ) (hm : m ≥ 8)
    (i j : ℕ) (hi : i < m) (hj : j < m)
    (hs0 : (i + j + (m - i - j) % m) % m = 0)
    (hdlm : (dLayerM2 m ((i + (m - 2)) % m) j) (0 : Fin 3) = 2)
    (hc : (i + (m - 2)) % m = m / 2 - 1 ∨ (i + (m - 2)) % m = m / 2) :
    evenMacro m 0 (i, j, (m - i - j) % m) =
      ((i + (m - 2)) % m, j, ((m - i - j) % m + 2) % m) := by
  set k := (m - i - j) % m with hk_def
  have hk_lt : k < m := Nat.mod_lt _ (by omega)
  simp only [evenMacro]
  have h_m2 : (evenSucc m 0)^[m - 2] (i, j, k) = ((i + (m - 2)) % m, j, k) :=
    after_uniform m hm i j k hi hj hk_lt hs0
  set i₁ := (i + (m - 2)) % m
  have hs_m2 : (i₁ + j + k) % m = m - 2 := s_after_m2_steps m hm i j k hs0
  have hd_m2 : (dEven m i₁ j k) (0 : Fin 3) = 2 := by
    rw [dEven_at_m2 m hm i₁ j k hs_m2]; exact hdlm
  have hk_bound : k < m - 1 ∨ k = m - 1 := by omega
  have hs_after : (i₁ + j + (k + 1) % m) % m = m - 1 := by
    rcases hk_bound with h | h
    · rw [Nat.mod_eq_of_lt (by omega : k + 1 < m)]
      rw [show i₁ + j + (k + 1) = (i₁ + j + k) + 1 from by omega,
          Nat.add_mod, hs_m2, Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show m - 2 + 1 < m by omega)]; omega
    · rw [h, show m - 1 + 1 = m from by omega, Nat.mod_self, Nat.add_zero]
      have h1 := hs_m2; rw [h] at h1
      rw [← Nat.add_mod_right (i₁ + j) m,
          show i₁ + j + m = i₁ + j + (m - 1) + 1 from by omega,
          Nat.add_mod, h1, Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show m - 2 + 1 < m by omega)]
      omega
  have hd_m1 : (dEven m i₁ j ((k + 1) % m)) (0 : Fin 3) = 2 := by
    rw [dEven_at_m1 m hm i₁ j ((k + 1) % m) hs_after]; simp [hc]
  have h_m1 : (evenSucc m 0)^[m - 1] (i, j, k) = (i₁, j, (k + 1) % m) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 2)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 2).succ = m - 1 from by omega] at hsplit
    rw [hsplit, h_m2, evenSucc_of_dir2 m i₁ j k hd_m2]
  have h_m : (evenSucc m 0)^[m] (i, j, k) = (i₁, j, ((k + 1) % m + 1) % m) := by
    have hsplit := congr_fun (Function.iterate_succ' (evenSucc m 0) (m - 1)) (i, j, k)
    simp only [Function.comp_apply] at hsplit
    rw [show (m - 1).succ = m from by omega] at hsplit
    rw [hsplit, h_m1, evenSucc_of_dir2 m i₁ j ((k + 1) % m) hd_m1]
  rw [h_m]; congr 1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ### First-batch lemma: m macro steps from (0,0,0) -/

-- split_ifs on 25-branch dLayerM2 needs extra heartbeats
set_option maxHeartbeats 400000 in
/-- When j < m-2 and j + i₁ ≠ m-1, dLayerM2 gives direction 0 for cIdx=0.
    This covers all branches: perm012(0)=0 and perm021(0)=0, while the conditions
    exclude all branches returning perm102/perm120/perm201/perm210. -/
theorem dLayerM2_dir0 (m : ℕ) (hm : m ≥ 8) (heven : Even m) (i₁ j : ℕ)
    (_hi₁ : i₁ < m) (hj : j < m - 2) (hsum : j + i₁ ≠ m - 1) :
    (dLayerM2 m i₁ j) (0 : Fin 3) = 0 := by
  obtain ⟨c, hc⟩ := heven
  simp only [dLayerM2]
  -- Pre-simplify: j < m-2 eliminates j=m-2, j=m-1 branches and makes j+3≤m true
  have hj1 : ¬(j = m - 2) := by omega
  have hj2 : ¬(j = m - 1) := by omega
  have hj3 : j + 3 ≤ m := by omega
  simp only [hj1, hj2, hsum, hj3, ↓reduceIte]
  split_ifs <;> first | (simp only [perm012]; rfl) | (simp only [perm021]; rfl) | omega

/-! ### Mod arithmetic helpers for first_batch -/

/-- s=0 fiber condition: i + j + k ≡ 0 when k = (m - i - j) % m. -/
private lemma s0_cond (m i j : ℕ) (hm : m ≥ 1) (hij : i + j ≤ m) :
    (i + j + (m - i - j) % m) % m = 0 := by
  have hsub : m - i - j = m - (i + j) := by omega
  rcases eq_or_lt_of_le hij with h | h
  · rw [hsub, h, Nat.sub_self, Nat.zero_mod, Nat.add_zero, Nat.mod_self]
  · rcases Nat.eq_zero_or_pos (i + j) with h0 | h0
    · simp [hsub, h0, Nat.mod_self]
    · rw [hsub, Nat.mod_eq_of_lt (by omega : m - (i + j) < m),
          show i + j + (m - (i + j)) = m from by omega, Nat.mod_self]

/-- Default steps: macro_default applied to (i, j, k) with j < m-2, j+i₁ ≠ m-1,
    i₁+1 ∉ center. Returns ((i+(m-1))%m, (j+1)%m, k). -/
private lemma apply_default (m : ℕ) (hm : m ≥ 8) (heven : Even m)
    (i j : ℕ) (hi : i < m) (hj : j < m) (hij : i + j ≤ m)
    (hdlm_j : j < m - 2) (hdlm_diag : j + (i + (m - 2)) % m ≠ m - 1)
    (hnotc : (i + (m - 1)) % m ≠ m / 2 - 1 ∧ (i + (m - 1)) % m ≠ m / 2) :
    evenMacro m 0 (i, j, (m - i - j) % m) =
      ((i + (m - 1)) % m, (j + 1) % m, (m - i - j) % m) := by
  exact macro_default m hm heven i j hi hj (s0_cond m i j (by omega) hij)
    (dLayerM2_dir0 m hm heven _ j (Nat.mod_lt _ (by omega)) hdlm_j hdlm_diag)
    (by push_neg; exact hnotc)

/-- Repair steps: macro_repair applied with dLM2(0)=0 and center condition. -/
private lemma apply_repair (m : ℕ) (hm : m ≥ 8) (heven : Even m)
    (i j : ℕ) (hi : i < m) (hj : j < m) (hij : i + j ≤ m)
    (hdlm_j : j < m - 2) (hdlm_diag : j + (i + (m - 2)) % m ≠ m - 1)
    (hc : (i + (m - 1)) % m = m / 2 - 1 ∨ (i + (m - 1)) % m = m / 2) :
    evenMacro m 0 (i, j, (m - i - j) % m) =
      ((i + (m - 1)) % m, j, ((m - i - j) % m + 1) % m) := by
  exact macro_repair m hm i j hi hj (s0_cond m i j (by omega) hij)
    (dLayerM2_dir0 m hm heven _ j (Nat.mod_lt _ (by omega)) hdlm_j hdlm_diag) hc

/-- Helper: (a + m) % m = a % m. -/
private lemma add_m_mod (m a : ℕ) (hm : m ≥ 1) : (a + m) % m = a % m :=
  Nat.add_mod_right a m

/-- Helper: for 0 < a < m, (a + (m-1)) % m = a - 1. -/
private lemma pred_mod (m a : ℕ) (ha : 0 < a) (ha' : a < m) :
    (a + (m - 1)) % m = a - 1 := by
  rw [show a + (m - 1) = (a - 1) + m from by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem first_batch (m : ℕ) (hm : m ≥ 8) (heven : Even m) :
    (evenMacro m 0)^[m] (0, 0, 0) = (0, m - 2, 2) := by
  obtain ⟨c, hc⟩ := heven
  have heven' : Even m := ⟨c, hc⟩
  have hc4 : c ≥ 4 := by omega
  set F := evenMacro m 0
  -- Phase 1: c-1 default steps from (0,0,0) → (c+1, c-1, 0)
  -- Position at time t: ((m - t) % m, t, 0) for 0 ≤ t ≤ c-1
  have phase1 : ∀ t, t ≤ c - 1 →
      F^[t] (0, 0, 0) = ((m - t) % m, t, 0) := by
    intro t ht; induction t with
    | zero => simp only [Function.iterate_zero, id, Nat.sub_zero, Nat.mod_self]
    | succ n ih =>
      rw [Function.iterate_succ', Function.comp_apply, ih (by omega)]
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · -- n = 0: F (m%m, 0, 0) → ((m-1)%m, 1, 0)
        subst hn0
        simp only [Nat.sub_zero, Nat.zero_add, Nat.mod_self]
        -- goal: F (0, 0, 0) = ((m - 1) % m, 1, 0)
        conv_lhs => rw [show (0, 0, (0 : ℕ)) = (0, 0, (m - 0 - 0) % m) from by
          rw [show m - 0 - 0 = m from by omega, Nat.mod_self]]
        rw [show F = evenMacro m 0 from rfl, apply_default m hm heven' 0 0
          (by omega) (by omega) (by omega) (by omega)
          (by rw [show 0 + (m - 2) = m - 2 from by omega,
                Nat.mod_eq_of_lt (by omega : m - 2 < m)]; omega)
          (by rw [show 0 + (m - 1) = m - 1 from by omega,
                Nat.mod_eq_of_lt (by omega : m - 1 < m)];
              constructor <;> omega)]
        rw [show 0 + (m - 1) = m - 1 from by omega,
            show 0 + 1 = 1 from by omega,
            Nat.mod_eq_of_lt (show 1 < m by omega),
            show m - 0 - 0 = m from by omega, Nat.mod_self]
      · -- n ≥ 1: (m-n) % m = m-n
        have hn_val : (m - n) % m = m - n := Nat.mod_eq_of_lt (by omega)
        have hk_eq : (m - (m - n) % m - n) % m = 0 := by
          rw [hn_val, show m - (m - n) - n = 0 from by omega, Nat.zero_mod]
        conv_lhs => rw [show ((m - n) % m, n, (0 : ℕ)) =
          ((m - n) % m, n, (m - (m - n) % m - n) % m) from by rw [hk_eq]]
        have hdlm_i : ((m - n) % m + (m - 2)) % m = m - n - 2 := by
          rw [hn_val, show m - n + (m - 2) = (m - n - 2) + m from by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hrc : ((m - n) % m + (m - 1)) % m = m - n - 1 := by
          rw [hn_val]; exact pred_mod m (m - n) (by omega) (by omega)
        rw [show F = evenMacro m 0 from rfl,
            apply_default m hm heven' _ n (Nat.mod_lt _ (by omega)) (by omega)
          (by rw [hn_val]; omega) (by omega) (by rw [hdlm_i]; omega)
          (by rw [hrc]; constructor <;> omega)]
        rw [hrc, Nat.mod_eq_of_lt (by omega : n + 1 < m), hk_eq,
            show m - (n + 1) = m - n - 1 from by omega,
            Nat.mod_eq_of_lt (by omega : m - n - 1 < m)]
  have h_p1 : F^[c - 1] (0, 0, 0) = (c + 1, c - 1, 0) := by
    rw [phase1 (c - 1) le_rfl]
    congr 1; rw [show m - (c - 1) = c + 1 from by omega]; exact Nat.mod_eq_of_lt (by omega)
  -- Repair 1: (c+1, c-1, 0) → (c, c-1, 1)
  have h_r1 : F (c + 1, c - 1, 0) = (c, c - 1, 1) := by
    conv_lhs => rw [show (c + 1, c - 1, (0 : ℕ)) =
      (c + 1, c - 1, (m - (c + 1) - (c - 1)) % m) from by
      congr 1; congr 1; rw [show m - (c + 1) - (c - 1) = 0 from by omega, Nat.zero_mod]]
    have hdlm_i : ((c + 1) + (m - 2)) % m = c - 1 := by
      rw [show c + 1 + (m - 2) = (c - 1) + m from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hrc : ((c + 1) + (m - 1)) % m = c := by
      rw [show c + 1 + (m - 1) = c + m from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [show F = evenMacro m 0 from rfl,
        apply_repair m hm heven' (c + 1) (c - 1) (by omega) (by omega)
      (by omega) (by omega) (by rw [hdlm_i]; omega)
      (by rw [hrc]; right; omega)]
    rw [hrc, show (m - (c + 1) - (c - 1)) % m = 0 from by
      rw [show m - (c + 1) - (c - 1) = 0 from by omega]; exact Nat.zero_mod m]
    simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  -- Repair 2: (c, c-1, 1) → (c-1, c-1, 2)
  have h_r2 : F (c, c - 1, 1) = (c - 1, c - 1, 2) := by
    conv_lhs => rw [show (c, c - 1, (1 : ℕ)) =
      (c, c - 1, (m - c - (c - 1)) % m) from by
      congr 1; rw [show m - c - (c - 1) = 1 from by omega,
        Nat.mod_eq_of_lt (by omega : 1 < m)]]
    have hdlm_i : (c + (m - 2)) % m = c - 2 := by
      rw [show c + (m - 2) = (c - 2) + m from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hrc : (c + (m - 1)) % m = c - 1 := pred_mod m c (by omega) (by omega)
    rw [show F = evenMacro m 0 from rfl,
        apply_repair m hm heven' c (c - 1) (by omega) (by omega)
      (by omega) (by omega) (by rw [hdlm_i]; omega)
      (by rw [hrc]; left; omega)]
    rw [hrc, show (m - c - (c - 1)) % m = 1 from by
      rw [show m - c - (c - 1) = 1 from by omega, Nat.mod_eq_of_lt (by omega : 1 < m)],
      Nat.mod_eq_of_lt (by omega : 2 < m)]
  -- Phase 2: c-1 default steps from (c-1, c-1, 2) → (0, m-2, 2)
  -- Position at step s: ((c-1-s)%m, c-1+s, 2)
  have phase2 : ∀ s, s ≤ c - 1 →
      F^[s] (c - 1, c - 1, 2) = ((c - 1 - s) % m, c - 1 + s, 2) := by
    intro s hs; induction s with
    | zero => simp [Nat.mod_eq_of_lt (by omega : c - 1 < m)]
    | succ n ih =>
      rw [Function.iterate_succ', Function.comp_apply, ih (by omega)]
      -- c-1-n ≥ 1 since n ≤ c-2
      have hn_pos : c - 1 - n ≥ 1 := by omega
      have hn_val : (c - 1 - n) % m = c - 1 - n := Nat.mod_eq_of_lt (by omega)
      have hk_eq : (m - (c - 1 - n) % m - (c - 1 + n)) % m = 2 := by
        rw [hn_val, show m - (c - 1 - n) - (c - 1 + n) = 2 from by omega,
            Nat.mod_eq_of_lt (by omega : 2 < m)]
      conv_lhs => rw [show ((c - 1 - n) % m, c - 1 + n, (2 : ℕ)) =
        ((c - 1 - n) % m, c - 1 + n,
         (m - (c - 1 - n) % m - (c - 1 + n)) % m) from by rw [hk_eq]]
      have hrc : ((c - 1 - n) % m + (m - 1)) % m = c - 2 - n := by
        rw [hn_val, show c - 1 - n + (m - 1) = (c - 2 - n) + m from by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [show F = evenMacro m 0 from rfl,
          apply_default m hm heven' _ (c - 1 + n) (Nat.mod_lt _ (by omega))
        (by omega) (by rw [hn_val]; omega) (by omega)
        (by -- diagonal condition
            rw [hn_val]
            by_cases hn3 : n ≤ c - 3
            · rw [show c - 1 - n + (m - 2) = (c - 3 - n) + m from by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · have hn2 : n = c - 2 := by omega
              subst hn2
              rw [show c - 1 - (c - 2) + (m - 2) = m - 1 from by omega,
                  Nat.mod_eq_of_lt (show m - 1 < m by omega)]; omega)
        (by rw [hrc]; constructor <;> omega)]
      rw [hrc, Nat.mod_eq_of_lt (by omega : c - 1 + n + 1 < m), hk_eq,
          show c - 1 - (n + 1) = c - 2 - n from by omega,
          Nat.mod_eq_of_lt (by omega : c - 2 - n < m),
          show c - 1 + n + 1 = c - 1 + (n + 1) from by omega]
  have h_p2 : F^[c - 1] (c - 1, c - 1, 2) = (0, m - 2, 2) := by
    rw [phase2 (c - 1) le_rfl, Nat.sub_self, Nat.zero_mod,
        show c - 1 + (c - 1) = m - 2 from by omega]
  -- Compose: m = (c-1) + 1 + 1 + (c-1)
  have key : F^[m] (0, 0, 0) = F^[c - 1] (F (F (F^[c - 1] (0, 0, 0)))) := by
    rw [show m = (c - 1) + 1 + 1 + (c - 1) from by omega,
        Function.iterate_add, Function.iterate_add, Function.iterate_add]; rfl
  rw [key, h_p1, h_r1, h_r2, h_p2]
