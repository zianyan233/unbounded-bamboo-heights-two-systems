import Plant
open Finset
open scoped Classical
noncomputable section
namespace Thicket.System
variable (G : System)

/-- A symmetric list of legal maximum-size cuts, with a large common
degree. The list is indexed by points, not by subsets. -/
structure Deck (D : ℕ) where
  card : ℕ
  pos : 0 < card
  deal : G.Point → Finset G.Point
  valid : ∀ x, G.ok (deal x)
  reg : ∀ x, (deal x).card = card
  symm : ∀ x y, x ∈ deal y ↔ y ∈ deal x
  largest : ∀ S, G.ok S → S.card ≤ card
  dense : D * G.size + 1 ≤ G.size + D * card

lemma single_sum {m : ℕ} (i : Fin (m+2)) (w : ℕ) :
    (∑ j : Fin (m+2), if j = i then 0 else w) = (m+1)*w := by
  have p : (∑ j : Fin (m+2), if j = i then w else 0) = w := by simp
  have q : (∑ j : Fin (m+2), ((if j=i then 0 else w) + (if j=i then w else 0))) =
      (m+2)*w := by
    have t (j : Fin (m+2)) : (if j=i then 0 else w) + (if j=i then w else 0) = w := by
      split <;> simp
    simp only [t,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [sum_add_distrib,p,Nat.add_mul] at q
  rw [Nat.add_mul]
  omega

def omitOne {m : ℕ} (i : Fin (m+2)) (S : Finset G.Point) :=
  pack fun j => if j = i then ∅ else S

lemma branch_bound {m w : ℕ} (cap : ∀ S, G.ok S → S.card ≤ w)
    (A : Finset (Fin (m+2) × G.Point)) (h : (G.branch m).ok A) :
    A.card ≤ (m+1)*w := by
  obtain ⟨i,z⟩ := h.2
  rw [← row_sum A,← single_sum i w]
  apply sum_le_sum; intro j _
  split
  · subst j; simp [z]
  · exact cap _ (h.1 j)

def next_deck {D : ℕ} (a : G.Deck D) : (G.grow D).Deck D := by
  let m := D * G.size
  change (G.branch m).Deck D
  refine ⟨(m+1)*a.card,Nat.mul_pos (Nat.succ_pos _) a.pos,
    fun p => G.omitOne p.1 (a.deal p.2),?_,?_,?_,branch_bound _ a.largest,?_⟩
  · rintro ⟨i,x⟩
    refine ⟨fun j => ?_,i,?_⟩
    · rw [omitOne,row_pack]; split
      · exact G.empty
      · exact a.valid _
    · simp [omitOne]
  · rintro ⟨i,x⟩
    change (G.omitOne i (a.deal x)).card = (m+1)*a.card
    rw [omitOne,←row_sum,←single_sum i a.card]
    apply sum_congr rfl; intro j _
    rw [row_pack]; split
    · rfl
    · exact a.reg x
  · rintro ⟨i,x⟩ ⟨j,y⟩
    change ((i,x) ∈ G.omitOne j (a.deal y) ↔ (j,y) ∈ G.omitOne i (a.deal x))
    simp only [omitOne,mem_pack]
    by_cases t : i=j
    · subst i; simp
    · simp [t,Ne.symm t,a.symm x y]
  · rw [size_branch]
    have t := Nat.mul_le_mul_left (m+1) a.dense
    calc
      D * ((m+2)*G.size) + 1 =
          (m+1) * (D*G.size+1) := by dsimp [m]; ring
      _ ≤ (m+1)*(G.size+D*a.card) := t
      _ ≤ (m+2)*G.size + D*((m+1)*a.card) := by
        rw [Nat.mul_add,show (m+1)*(D*a.card) = D*((m+1)*a.card) by ring]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

def base_deck (D : ℕ) : seed.Deck D where
  card := 1
  pos := by decide
  deal _ := univ
  valid _ := True.intro
  reg _ := by change (univ : Finset Unit).card = 1; simp
  symm _ _ := by simp
  largest S _ := by
    have h := card_le_univ S
    change S.card ≤ Fintype.card Unit at h
    simpa using h
  dense := by
    change D * Fintype.card Unit + 1 ≤ Fintype.card Unit + D * 1
    simp [Nat.add_comm]

def forest_deck (D : ℕ) : (k : ℕ) → (forest D k).Deck D
  | 0 => base_deck D
  | k+1 => next_deck _ (forest_deck D k)

end Thicket.System
#print axioms Thicket.System.next_deck
#print axioms Thicket.System.forest_deck
