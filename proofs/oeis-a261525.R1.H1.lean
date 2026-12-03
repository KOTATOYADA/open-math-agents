import OMAReductions.R_oeis_a261525_R1

private def primeTest (x : ℕ) : Bool :=
  decide (2 ≤ x ∧ ∀ d : Fin (x.sqrt + 1), 2 ≤ d.val → ¬ d.val ∣ x)

private theorem primeTest_iff (x : ℕ) : primeTest x = true ↔ x.Prime := by
  rw [primeTest, decide_eq_true_eq, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun d hd htop => h ⟨d, by omega⟩ hd⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun d hd => h d hd (by omega)⟩

private theorem interval_count (p t : ℕ) :
    Nat.count (fun k => (p + k).Prime) t = Nat.count (fun k => primeTest (p + k) = true) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Nat.count_succ, ih, primeTest_iff]

private theorem gap_of_interval (n p : ℕ) (hp : primeTest p = true)
    (hq : primeTest (p + 2 * n) = true)
    (hc : Nat.count (fun k => primeTest (p + k) = true) (2 * n) = 2) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + 2 * n = Nat.nth Nat.Prime (m + 1) := by
  refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_⟩
  have h : Nat.count Nat.Prime (p + 2 * n) = Nat.count Nat.Prime p + 2 := by
    rw [Nat.count_add, interval_count, hc]
  rw [Nat.add_sub_cancel, Nat.nth_count ((primeTest_iff p).mp hp)]
  change p + 2 * n = Nat.nth Nat.Prime (Nat.count Nat.Prime p + 2)
  rw [← h, Nat.nth_count ((primeTest_iff _).mp hq)]

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a261525_R1.H1 := by
  intro n hn hmax
  apply gap_of_interval n (([3, 5, 23, 19, 47, 83, 211, 109, 317, 619, 199,
    1373, 1123, 1627, 4751, 2557, 3413, 4289, 1321, 2161, 2477] : List ℕ)[n - 2]!)
  all_goals interval_cases n <;> decide +kernel
