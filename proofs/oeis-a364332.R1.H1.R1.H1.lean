import OMAReductions.R_oeis_a364332_R1_H1_R1

open OMA.S_oeis_a364332

private lemma fuel_step (k n : ℕ) : fAux k n ≤ fAux (k+1) n := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [fAux]
    split_ifs <;> first | exact le_rfl | exact Finset.sup_mono_fun fun b _ => Nat.succ_le_succ (ih b)

theorem OMA.solution : OMA.R_oeis_a364332_R1_H1_R1.H1 := by
  intro p q hp hgt hq hf hd
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hdiv := Nat.dvd_of_mem_primeFactors hq
  have hle : q ≤ gpf (p-1) := Finset.le_sup (f := id) hq
  have hne : q ≠ gpf (p-1) := fun h => (Nat.lt_irrefl _ (h ▸ hf))
  have hmem : gpf (p-1) ∈ (p-1).primeFactors := by
    simpa [gpf] using (Finset.sup_mem_of_nonempty (f := id) ⟨q,hq⟩)
  have hcop := (Nat.coprime_primes hprime (Nat.prime_of_mem_primeFactors hmem)).mpr hne
  have hprod := Nat.le_of_dvd (show 0 < p-1 by omega)
    (hcop.mul_dvd_of_dvd_of_dvd hdiv (Nat.dvd_of_mem_primeFactors hmem))
  have hq2 := hprime.two_le
  constructor
  · have hmul := Nat.mul_lt_mul_of_pos_left (show 2 < gpf (p-1) by omega) hprime.pos
    omega
  · have hmon := monotone_nat_of_le_succ (fun i => fuel_step i q)
    have h := hmon (show q ≤ 2*q by omega)
    change fAux q q ≤ fAux (2*q) q at h
    have hm : q ∈ (2*q).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hprime, dvd_mul_left _ _, by positivity⟩
    have hs := Finset.le_sup (f := fun b => fAux (2*q) b + 1) hm
    change fAux q q < fAux (2*q+1) (2*q+1)
    rw [fAux, if_neg (by omega), Nat.add_sub_cancel]
    omega


