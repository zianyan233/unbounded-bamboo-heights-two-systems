import Locks
import Mixing
import Season
open Finset
noncomputable section
namespace Thicket.System

lemma upper_size (D k : ℕ) :
    (forest D k).size ≤ (D+2)^(2^k-1) := by
  induction k with
  | zero => change Fintype.card Unit ≤ _; simp
  | succ k ih =>
    let n := (forest D k).size
    have u : 0 < n := (forest D k).size_pos
    have z : 0 < (2:ℕ)^k := by positivity
    have e : 2^(k+1)-1 = (1+(2^k-1))+(2^k-1) := by rw [pow_succ];omega
    rw [forest_size,e,pow_add,pow_add,pow_one]
    have b : D*n+2 ≤ (D+2)*n := by rw [Nat.add_mul];omega
    exact Nat.mul_le_mul (b.trans (Nat.mul_le_mul_left _ ih)) ih

lemma lower_size (D k : ℕ) (p : 2 ≤ D) :
    2^(2^k-1) ≤ (forest D k).size := by
  induction k with
  | zero => change _ ≤ Fintype.card Unit; simp
  | succ k ih =>
    have z : 0 < (2:ℕ)^k := by positivity
    have e : 2^(k+1)-1 = (1+(2^k-1))+(2^k-1) := by rw [pow_succ];omega
    rw [forest_size,e,pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul ((Nat.mul_le_mul p ih).trans (Nat.le_add_right _ _)) ih

/-- The stronger statement compares each maximal independent set with
the whole restriction. The period and height refer to the same schedule. -/
theorem sharp (D k : ℕ) (p : 2 ≤ D) :
    let G := forest D k
    G.Near D ∧ G.Uniform (rate D) ∧ G.Gap k ∧ G.Cover (k+1) ∧
    (2^(2^k-1) ≤ G.size ∧ G.size ≤ (D+2)^(2^k-1)) ∧
    (∀ s, G.Legal s → ∀ b, ∃ x, ((k:ℚ)+1)*rate D ≤ high s (rate D) x (b+k)) ∧
    ∃ s, G.Legal s ∧ (∀ t, s (t+k+1) = s t) ∧
      ∀ x t, high s (rate D) x t ≤ ((k:ℚ)+1)*rate D := by
  obtain ⟨a,b⟩ := forest_colours D k (by omega)
  refine ⟨near_of_sparse _ (forest_sparse D k),standard_rate (forest_deck D k) p,a,b,
    ⟨lower_size D k p,upper_size D k⟩,exact_height a b ?_⟩
  have t : (1:ℚ) < D := by exact_mod_cast (show 1 < D from p)
  have q : (0:ℚ) < D := by linarith
  exact sub_nonneg.mpr ((div_le_iff₀ q).mpr (by linarith))

/-- Both common indexing conventions give an unbounded sequence of
heights, even when all marginal probabilities equal one half. -/
theorem counter (B : ℕ) :
    ∃ G : System, G.Ratio 2 ∧ G.Uniform (1/2) ∧
      ∀ s, G.Legal s → ∀ b, ∃ x t, b ≤ t ∧
        (B:ℚ) < (age s x t : ℚ)*(1/2) ∧ (B:ℚ) < high s (1/2) x t := by
  let k := 2*B+1
  let G := forest 2 k
  obtain ⟨p,u,a,_⟩ := sharp 2 k (by decide)
  have e : rate 2 = 1/2 := by norm_num [rate]
  rw [e] at u
  refine ⟨G,G.two_system p,u,?_⟩
  intro s v b
  obtain ⟨x,h⟩ := long_gap a v b
  have q : 2*(B:ℚ)+1 ≤ (age s x (b+k):ℚ) := by exact_mod_cast h
  refine ⟨x,b+k,Nat.le_add_right _ _,?_,?_⟩
  · linarith
  · unfold high; linarith

/-- Even the constant-rate version of the proposed bound is impossible. -/
theorem no_function :
    ¬ ∃ f : ℕ → ℕ, ∀ (ell : ℕ) (G : System) (r : ℚ), G.Ratio ell → G.Uniform r →
      ∃ s, G.Legal s ∧ ∀ x t, high s r x t ≤ f ell := by
  rintro ⟨f,h⟩
  obtain ⟨G,p,u,v⟩ := counter (f 2)
  obtain ⟨s,k,z⟩ := h 2 G _ p u
  obtain ⟨x,t,_,_,e⟩ := v s k 0
  exact e.not_ge (z x t)

end Thicket.System
#print axioms Thicket.System.upper_size
#print axioms Thicket.System.lower_size
#print axioms Thicket.System.sharp
#print axioms Thicket.System.counter
#print axioms Thicket.System.no_function
