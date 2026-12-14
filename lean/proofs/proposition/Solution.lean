import Target

def tablePrimes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
  409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
  641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
  757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
  881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
  1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
  1103, 1109, 1117, 1123, 1129, 1151]

def tableFastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 34).all (fun m => decide (m < 2) || decide (n ≤ m) || n % m != 0)

theorem tableFastPrime_iff (n : ℕ) (hn : n < 1156) : Nat.Prime n ↔ tableFastPrime n = true := by
  simp only [tableFastPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_contra hc
    have hd : n % m = 0 := by omega
    rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  · rintro ⟨h2, h⟩
    by_contra hp
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hlt := (Nat.not_prime_iff_minFac_lt h2).mp hp
    have hmin2 : 2 ≤ Nat.minFac n := (Nat.minFac_prime (by omega)).two_le
    have hmin34 : Nat.minFac n < 34 := by nlinarith
    have hmod : n % Nat.minFac n = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    have := h (Nat.minFac n) hmin34
    omega

theorem tableCount_eq (n : ℕ) (hn : n ≤ 1156) :
    Nat.count Nat.Prime n = Nat.count (fun m => tableFastPrime m = true) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (by omega)]
    by_cases h : Nat.Prime n
    · simp [h, (tableFastPrime_iff n (by omega)).mp h]
    · have h' : ¬ tableFastPrime n = true := fun h' => h ((tableFastPrime_iff n (by omega)).mpr h')
      simp [h, h']

theorem tablePrimes_check : ∀ k, k < 189 →
    tablePrimes.getD k 0 < tablePrimes.getD (k + 1) 0 ∧
      Nat.count (fun j => tableFastPrime (tablePrimes.getD k 0 + j) = true)
        (tablePrimes.getD (k + 1) 0 - tablePrimes.getD k 0) = 1 := by
  decide +kernel

theorem tablePrimes_prime : ∀ k, k < 190 →
    tableFastPrime (tablePrimes.getD k 0) = true ∧ tablePrimes.getD k 0 < 1156 := by
  decide +kernel

theorem tablePrimes_count (k : ℕ) (hk : k < 190) :
    Nat.count (fun m => tableFastPrime m = true) (tablePrimes.getD k 0) = k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    obtain ⟨hlt, hc⟩ := tablePrimes_check k (by omega)
    have e : tablePrimes.getD (k + 1) 0 =
        tablePrimes.getD k 0 + (tablePrimes.getD (k + 1) 0 - tablePrimes.getD k 0) := by
      omega
    rw [e, Nat.count_add, ih (by omega), hc]

theorem tablePrimes_nth (k : ℕ) (hk : k < 190) : Nat.nth Nat.Prime k = tablePrimes.getD k 0 := by
  obtain ⟨hf, hb⟩ := tablePrimes_prime k hk
  have hp : Nat.Prime (tablePrimes.getD k 0) := (tableFastPrime_iff _ hb).mpr hf
  have h := Nat.nth_count hp
  rw [tableCount_eq _ hb.le, tablePrimes_count k hk] at h
  exact h

theorem tableRoots_check : archivedRoots.getD 0 0 = 1 ∧ ∀ k, k < 190 →
    archivedRoots.getD (k + 1) 0 = archivedRoots.getD k 0 * tablePrimes.getD k 0 := by
  decide +kernel

theorem tableRoots_prod (n : ℕ) (hn : n ≤ 190) :
    archivedRoots.getD n 0 = (Finset.range n).prod (Nat.nth Nat.Prime) := by
  induction n with
  | zero => rw [tableRoots_check.1, Finset.prod_range_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih (by omega), tablePrimes_nth n (by omega)]
    exact tableRoots_check.2 n (by omega)

theorem tableRoots_length : archivedRoots.length = 191 := by
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨by simp only [archivedValues, List.length_map, tableRoots_length], ?_⟩
  intro i
  have hi : i.val < archivedRoots.length := by
    rw [tableRoots_length]
    exact i.isLt
  have hr := tableRoots_prod i.val (by omega)
  rw [archivedValues, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    campbell, ← hr, List.getD_eq_getElem _ _ hi]
