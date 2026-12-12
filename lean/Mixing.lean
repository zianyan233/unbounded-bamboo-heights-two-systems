import Deck
open Finset
open scoped Classical
noncomputable section
namespace Thicket.System
variable {G : System} {D : ℕ}

lemma weighted_foreach (f : G.Point → Finset G.Point) (u v : ℚ)
    (t : Finset G.Point → ℚ) :
    (∑ S, ((∑ x, if S = f x then u else 0) + (if S = ∅ then v else 0)) * t S) =
    (∑ x, u * t (f x)) + v * t ∅ := by
  simp_rw [add_mul,sum_mul,ite_mul,zero_mul]
  rw [sum_add_distrib,sum_comm]
  simp

lemma deck_rate (a : G.Deck D) (r : ℚ) (lo : 0 ≤ r)
    (hi : r * (G.size:ℚ) ≤ a.card) : G.Uniform r := by
  let u := r / (a.card : ℚ)
  let v := 1 - G.size*u
  have p : (0:ℚ) < a.card := by exact_mod_cast a.pos
  have hu : 0 ≤ u := div_nonneg lo p.le
  have hv : 0 ≤ v := by
    apply sub_nonneg.mpr
    rw [show u = r / (a.card:ℚ) from rfl,←mul_div_assoc,div_le_iff₀ p,one_mul,mul_comm]
    exact hi
  let w := fun S : Finset G.Point =>
    (∑ x, if S = a.deal x then u else 0) + (if S = ∅ then v else 0)
  refine ⟨w,?_,?_,?_,?_⟩
  · intro S
    apply add_nonneg
    · apply sum_nonneg; intro x _; split <;> first | exact hu | exact le_rfl
    · split <;> first | exact hv | exact le_rfl
  · intro S bad
    have e : S ≠ ∅ := fun p => bad (p ▸ G.empty)
    have b (x) : S ≠ a.deal x := fun p => bad (p ▸ (a.valid x))
    simp [w,e,b]
  · simpa [w,v,System.size] using weighted_foreach a.deal u v (fun _ => 1)
  · intro e
    have t := weighted_foreach a.deal u v (fun S => if e ∈ S then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,notMem_empty,if_false,add_zero] at t
    rw [show (∑ S, if e ∈ S then w S else 0) = ∑ x, if e ∈ a.deal x then u else 0 from t]
    simp_rw [a.symm e]
    rw [← sum_filter]
    simp [a.reg,u]; field_simp

lemma rate_ceiling (a : G.Deck D) {r : ℚ} (h : G.Uniform r) :
    r * (G.size:ℚ) ≤ a.card := by
  obtain ⟨w,p,z,q,c⟩ := h
  calc
    r * (G.size:ℚ) = ∑ _ : G.Point, r := by simp [size,mul_comm]
    _ = ∑ S, w S * S.card := by
      calc
        _ = ∑ x : G.Point, ∑ S, if x ∈ S then w S else 0 := sum_congr rfl fun x _ => (c x).symm
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl; intro S _
          rw [←sum_filter]; simp [mul_comm]
    _ ≤ ∑ S, w S * a.card := by
      apply sum_le_sum; intro S _
      by_cases v : G.ok S
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast a.largest S v) (p S)
      · simp [z S v]
    _ = _ := by rw [←sum_mul,q,one_mul]

theorem uniform_rates (a : G.Deck D) (r : ℚ) (hr : 0 ≤ r) :
    G.Uniform r ↔ r * (G.size:ℚ) ≤ a.card := ⟨rate_ceiling a,deck_rate a r hr⟩

def rate (D : ℕ) : ℚ := 1 - 1 / (D:ℚ)

theorem standard_rate (a : G.Deck D) (hd : 2 ≤ D) : G.Uniform (rate D) := by
  have p : (1:ℚ) < D := by exact_mod_cast (show 1 < D from hd)
  have d : (0:ℚ) < D := by linarith
  have q : (D:ℚ)*G.size + 1 ≤ (G.size:ℚ) + (D:ℚ)*a.card := by exact_mod_cast a.dense
  apply deck_rate a
  · unfold rate
    exact sub_nonneg.mpr ((div_le_iff₀ d).mpr (by linarith))
  · unfold rate
    field_simp
    linarith

end Thicket.System
#print axioms Thicket.System.uniform_rates
#print axioms Thicket.System.standard_rate
