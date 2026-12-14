import Target

private def powerfulPart (m : ℕ) : ℕ :=
  (m.factorization.support.filter fun p => 2 ≤ m.factorization p).prod
    fun p => p ^ m.factorization p

private theorem le_powerfulPart {d m : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (hdPowerful : ∀ p, d.factorization p ≠ 1) : d ≤ powerfulPart m := by
  classical
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hd
  have hfac := (Nat.factorization_le_iff_dvd hd0 hm).mpr hd
  have hsubset : d.factorization.support ⊆
      m.factorization.support.filter (fun p => 2 ≤ m.factorization p) := by
    intro p hp
    have hdp := Finsupp.mem_support_iff.mp hp
    have hmp : d.factorization p ≤ m.factorization p := hfac p
    have htwo : 2 ≤ m.factorization p := by have := hdPowerful p; omega
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), htwo⟩
  calc
    d = ∏ p ∈ d.factorization.support, p ^ d.factorization p :=
      (Nat.prod_factorization_pow_eq_self hd0).symm
    _ ≤ ∏ p ∈ d.factorization.support, p ^ m.factorization p := by
      apply Finset.prod_le_prod
      intro p hp
      exact Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors (by simpa using hp)) (hfac p)
    _ ≤ powerfulPart m := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsubset
      intro p hp _
      exact Nat.one_le_pow _ _ (Nat.pos_of_mem_primeFactors (by
        simpa using (Finset.mem_filter.mp hp).1))

private theorem pow_is_powerful (a e : ℕ) (he : 2 ≤ e) (p : ℕ) :
    (a ^ e).factorization p ≠ 1 := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  intro h
  have hone := Nat.eq_one_of_mul_eq_one_right h
  omega

private theorem pell_neighbors (k : ℕ) :
    ∃ x u v : ℕ, k + 2 < x ∧ 3 ^ (k + 1) ∣ x ∧
      x = 2 * u ^ 2 + 1 ∧ x + 1 = 4 * v ^ 2 := by
  induction k with
  | zero => exact ⟨3, 1, 1, by decide, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨x, u, v, hx, hDiv, hu, hv⟩ := ih
    let f := 4 * x ^ 2 - 3
    have hf : 2 ≤ f := by
      have hsq := Nat.pow_le_pow_left (by omega : 2 ≤ x) 2
      norm_num at hsq
      dsimp [f]
      omega
    have hIncrease := Nat.mul_le_mul_left x hf
    have hThree : 3 ∣ x := (dvd_pow_self 3 (by omega : k + 1 ≠ 0)).trans hDiv
    have hfDiv : 3 ∣ f := by
      dsimp [f]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_pow hThree (by decide : 2 ≠ 0)) _) (dvd_refl 3)
    have hCastF : (f : ℤ) = 4 * (x : ℤ) ^ 2 - 3 := by
      have hsq := Nat.pow_le_pow_left (by omega : 2 ≤ x) 2
      norm_num at hsq
      dsimp [f]
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have hCastX : (↑(2 * x - 1 : ℕ) : ℤ) = 2 * (x : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have huZ : (x : ℤ) = 2 * (u : ℤ) ^ 2 + 1 := by exact_mod_cast hu
    have hvZ : (x : ℤ) + 1 = 4 * (v : ℤ) ^ 2 := by exact_mod_cast hv
    refine ⟨x * f, u * (2 * x + 1), v * (2 * x - 1), by omega, ?_, ?_, ?_⟩
    · rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ]
      exact mul_dvd_mul hDiv hfDiv
    · have hEq : (x : ℤ) * f = 2 * ((u : ℤ) * (2 * (x : ℤ) + 1)) ^ 2 + 1 := by
        rw [hCastF]
        linear_combination ((2 * (x : ℤ) + 1) ^ 2) * huZ
      exact_mod_cast hEq
    · have hEq : (x : ℤ) * f + 1 = 4 * ((v : ℤ) * (↑(2 * x - 1 : ℕ) : ℤ)) ^ 2 := by
        rw [hCastF, hCastX]
        linear_combination ((2 * (x : ℤ) - 1) ^ 2) * hvZ
      exact_mod_cast hEq

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  change ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (((Finset.range k).prod (fun i => powerfulPart (n + i + 1)) : ℕ) : ℝ) <
        C * (n : ℝ) ^ (2 : ℕ) at h
  obtain ⟨C, hC, N, hN, hBound⟩ := h 3 (by decide)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * C) (by norm_num : (1 : ℝ) < 3)
  let k := N + j + 1
  obtain ⟨x, u, v, hx, hDiv, hu, hv⟩ := pell_neighbors k
  let n := x - 2
  have hNn : N ≤ n := by dsimp [k, n] at *; omega
  have h1 : n + 1 = 2 * u ^ 2 := by dsimp [n]; omega
  have h2 : n + 1 + 1 = x := by dsimp [n]; omega
  have h3 : n + 2 + 1 = (2 * v) ^ 2 := by
    rw [mul_pow]
    norm_num
    dsimp [n]
    omega
  have hFirst : u ^ 2 ≤ powerfulPart (n + 1) :=
    le_powerfulPart (by omega) (by rw [h1]; exact dvd_mul_left _ _) (pow_is_powerful u 2 le_rfl)
  have hMiddle : 3 ^ (k + 1) ≤ powerfulPart (n + 1 + 1) :=
    le_powerfulPart (by omega) (by rwa [h2]) (pow_is_powerful 3 (k + 1) (by dsimp [k]; omega))
  have hLast : (2 * v) ^ 2 ≤ powerfulPart (n + 2 + 1) :=
    le_powerfulPart (by omega) (by rw [h3]) (pow_is_powerful (2 * v) 2 le_rfl)
  have hProd : u ^ 2 * 3 ^ (k + 1) * (2 * v) ^ 2 ≤
      (Finset.range 3).prod (fun i => powerfulPart (n + i + 1)) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    simp only [Nat.zero_add, one_mul, Nat.add_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul hFirst hMiddle) hLast
  have hSize : 2 * n ^ 2 ≤ 2 * u ^ 2 * (2 * v) ^ 2 * 2 := by
    have ha : n ≤ 2 * u ^ 2 := by omega
    have hb : n ≤ (2 * v) ^ 2 := by dsimp [n]; rw [mul_pow]; norm_num; omega
    have hc := Nat.mul_le_mul ha hb
    nlinarith
  have hSizeReal : (n : ℝ) ^ 2 ≤ 2 * (u : ℝ) ^ 2 * (2 * (v : ℝ)) ^ 2 := by
    have hh : (2 : ℝ) * (n : ℝ) ^ 2 ≤ 2 * (u : ℝ) ^ 2 * (2 * (v : ℝ)) ^ 2 * 2 := by
      exact_mod_cast hSize
    linarith
  have hGrow : 2 * C < (3 : ℝ) ^ (k + 1) :=
    hj.trans_le (pow_le_pow_right₀ (by norm_num) (by dsimp [k]; omega))
  have hReal : (u : ℝ) ^ 2 * (3 : ℝ) ^ (k + 1) * (2 * (v : ℝ)) ^ 2 ≤
      (((Finset.range 3).prod (fun i => powerfulPart (n + i + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hProd
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply (not_lt_of_ge ?_) (hBound n hNn)
  calc
    C * (n : ℝ) ^ (2 : ℕ) ≤ C * (2 * (u : ℝ) ^ 2 * (2 * (v : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hSizeReal hC.le
    _ = (2 * C) * ((u : ℝ) ^ 2 * (2 * (v : ℝ)) ^ 2) := by ring
    _ ≤ (3 : ℝ) ^ (k + 1) * ((u : ℝ) ^ 2 * (2 * (v : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right hGrow.le (by positivity)
    _ = (u : ℝ) ^ 2 * (3 : ℝ) ^ (k + 1) * (2 * (v : ℝ)) ^ 2 := by ring
    _ ≤ _ := hReal
