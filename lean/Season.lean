import Colours
open Finset
open scoped Classical
noncomputable section
namespace Thicket

variable {A : Type}

/-- Age immediately after the first t cuts, beginning at zero. -/
def age (s : ℕ → Finset A) (x : A) : ℕ → ℕ
  | 0 => 0
  | t+1 => if x ∈ s t then 0 else age s x t + 1

/-- Height just before the cut on day t+1. -/
def high (s : ℕ → Finset A) (r : ℚ) (x : A) (t : ℕ) : ℚ :=
  ((age s x t:ℚ)+1) * r

lemma fresh (s : ℕ → Finset A) (x : A) (b k : ℕ)
    (p : ∀ i : Fin k, x ∉ s (b+i.val)) :
    age s x (b+k) = age s x b + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ∉ s (b+k) := p (Fin.last k)
    rw [← Nat.add_assoc,age,if_neg e,ih (fun i => p i.castSucc)]
    omega

lemma since (s : ℕ → Finset A) (x : A) (b k : ℕ) :
    age s x (b+k) ≤ age s x b + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,age]
    split <;> omega

lemma residues (t k : ℕ) (c : Fin (k+1)) :
    ∃ u ≤ k, (t+u) % (k+1) = c.val := by
  have m := Nat.mod_lt t (Nat.succ_pos k)
  change t%(k+1) < k+1 at m
  by_cases p : t%(k+1) ≤ c.val
  · refine ⟨c.val - t%(k+1),by omega,?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le p,Nat.mod_eq_of_lt c.isLt]
  · refine ⟨c.val + (k+1) - t%(k+1),by omega,?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (by omega), Nat.add_mod_right,
      Nat.mod_eq_of_lt c.isLt]

def cycle {k : ℕ} (s : Fin (k+1) → Finset A) (t : ℕ) :=
  s ⟨t%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

lemma cycle_age {k : ℕ} (s : Fin (k+1) → Finset A)
    (cov : ∀ x, ∃ i, x ∈ s i) (x : A) (t : ℕ) : age (cycle s) x t ≤ k := by
  by_cases e : t ≤ k
  · simpa [age] using (since (cycle s) x 0 t).trans (by rw [age];omega : _ ≤ k)
  obtain ⟨i,h⟩ := cov x
  let b := t - (k+1)
  obtain ⟨u,hu,m⟩ := residues b k i
  have a : x ∈ cycle s (b+u) := by
    unfold cycle
    rw [show (⟨(b+u)%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k+1)) = i from Fin.ext m]
    exact h
  have v := since (cycle s) x (b+u+1) (k-u)
  have hit : age (cycle s) x (b+u+1) = 0 := by rw [age,if_pos a]
  rw [show b+u+1+(k-u)=t by dsimp [b];omega,hit] at v
  omega

namespace System
variable {G : System} {k : ℕ}

def Legal (G : System) (s : ℕ → Finset G.Point) := ∀ t, G.ok (s t)

lemma long_gap (p : G.Gap k) {s} (h : G.Legal s) (b : ℕ) :
    ∃ x, k ≤ age s x (b+k) := by
  obtain ⟨x,q⟩ := p (fun i => s (b+i.val)) (fun _ => h _)
  exact ⟨x,by rw [fresh s x b k q]; omega⟩

theorem optimal_ages (p : G.Gap k) (u : G.Cover (k+1)) :
    (∀ s, G.Legal s → ∀ b, ∃ x, k ≤ age s x (b+k)) ∧
    ∃ s, G.Legal s ∧ (∀ t, s (t+k+1) = s t) ∧ ∀ x t, age s x t ≤ k := by
  refine ⟨fun _ h => long_gap p h,?_⟩
  obtain ⟨f,v,w⟩ := u
  refine ⟨cycle f,fun _ => v _,?_,cycle_age _ w⟩
  intro t
  unfold cycle
  apply congrArg f
  apply Fin.ext
  exact Nat.add_mod_right t (k+1)

theorem exact_height (p : G.Gap k) (u : G.Cover (k+1)) {r : ℚ} (hr : 0 ≤ r) :
    (∀ s, G.Legal s → ∀ b, ∃ x, ((k:ℚ)+1)*r ≤ high s r x (b+k)) ∧
    ∃ s, G.Legal s ∧ (∀ t, s (t+k+1) = s t) ∧ ∀ x t, high s r x t ≤ ((k:ℚ)+1)*r := by
  obtain ⟨a,s,v,t,w⟩ := optimal_ages p u
  constructor
  · intro l z b
    obtain ⟨x,h⟩ := a l z b
    refine ⟨x,mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) hr⟩
    exact_mod_cast h
  · refine ⟨s,v,t,fun x i => mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) hr⟩
    exact_mod_cast w x i

end System
#print axioms residues
#print axioms cycle_age
#print axioms System.optimal_ages
#print axioms System.exact_height
end Thicket
