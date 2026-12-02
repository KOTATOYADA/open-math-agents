import OMAReductions.R_oeis_a364332_R1

namespace OMA.R_oeis_a364332_R1_H1_R1
open OMA.S_oeis_a364332

/-- A Sophie Germain factor supplies the explicit taller prime 2*q+1 below p. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → 2 < p → q ∈ (p-1).primeFactors →
    f (gpf (p-1)) < f q → (2*q+1).Prime →
    2*q+1 < p ∧ f q < f (2*q+1)

/-- The remaining case, where the next link cannot be supplied by doubling q. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → 2 < p → q ∈ (p-1).primeFactors →
    f (gpf (p-1)) < f q → ¬ (2*q+1).Prime →
    ∃ r < p, Nat.Prime r ∧ f q < f r

theorem main : H1 → H2 → OMA.R_oeis_a364332_R1.H1 := by
  intro hs hc p q hp hgt hq hf
  by_cases hd : (2*q+1).Prime
  · obtain ⟨hlt, ht⟩ := hs p q hp hgt hq hf hd
    exact ⟨_, hlt, hd, ht⟩
  · exact hc p q hp hgt hq hf hd
end OMA.R_oeis_a364332_R1_H1_R1
