import Plant
open Finset
open scoped Classical
noncomputable section
namespace Thicket

section Insert
variable {A B : Type} [Fintype B] [DecidableEq (A × B)]

lemma row_changed (S : Finset (A × B)) (i : A) (x : B) :
    row (insert (i,x) S) i = insert x (row S i) := by
  ext; simp

lemma row_unchanged (S : Finset (A × B)) {i j : A} (u : j ≠ i) (x : B) :
    row (insert (i,x) S) j = row S j := by
  ext; simp [u]

end Insert

namespace System
variable (G : System)

def locked (I : Finset G.Point) : Finset G.Point := univ.filter (fun e => ¬ G.ok (insert e I))

@[simp] lemma locked_mem {e : G.Point} {I : Finset G.Point} :
    e ∈ G.locked I ↔ ¬ G.ok (insert e I) := by simp [locked]

def Sparse (D : ℕ) : Prop :=
  ∀ I, G.ok I → D * (G.locked I).card + (if I = ∅ then 0 else 1) ≤ I.card

lemma near_of_sparse {D : ℕ} (p : G.Sparse D) : G.Near D := by
  intro S I h
  have v : S ⊆ I ∪ G.locked I := by
    intro x hx
    by_cases u : x ∈ I
    · exact mem_union_left _ u
    exact mem_union_right _ (G.locked_mem.mpr fun k =>
      u ((h.2.2 _ (subset_insert x I) (insert_subset hx h.1) k) ▸ mem_insert_self x I))
  have t := Nat.mul_le_mul_left D ((card_le_card v).trans (card_union_le _ _))
  rw [Nat.mul_add] at t
  have b := p I h.2.1
  rw [Nat.add_mul,one_mul]
  omega

lemma remote {h : ℕ} {A : Finset (Fin (h+2) × G.Point)} (ok : (G.branch h).ok A)
    (i j : Fin (h+2)) (sep : j ≠ i) (hole : row A j = ∅) :
    row ((G.branch h).locked A) i ⊆ G.locked (row A i) := by
  intro x u
  apply (G.locked_mem).mpr
  intro added
  apply ((G.branch h).locked_mem.mp (mem_row.mp u))
  let _ : DecidableEq (Fin (h+2) × G.Point) := fun a b => Classical.propDecidable (a = b)
  change (∀ t, G.ok (row (insert (i,x) A) t)) ∧ ∃ t, row (insert (i,x) A) t = ∅
  refine ⟨?_,j,(row_unchanged A sep x).trans hole⟩
  intro t
  by_cases w : t = i
  · subst t; rw [row_changed]; exact added
  · rw [row_unchanged A w]; exact ok.1 t

lemma next_sparse {D : ℕ} (p : G.Sparse D) : (G.grow D).Sparse D := by
  let b := D * G.size
  change (G.branch b).Sparse D
  intro A ok
  let L := (G.branch b).locked A
  have a : ∑ i, (row A i).card = A.card := row_sum A
  have l : ∑ i, (row L i).card = L.card := row_sum L
  obtain ⟨e,hole⟩ := ok.2
  have incl (i : Fin (b+2)) (ex : ∃ j, j ≠ i ∧ row A j = ∅) :
      D * (row L i).card + (if row A i = ∅ then 0 else 1) ≤ (row A i).card := by
    obtain ⟨j,u,z⟩ := ex
    have t := Nat.mul_le_mul_left D (card_le_card (G.remote ok i j u z))
    exact (Nat.add_le_add_right t _).trans (p _ (ok.1 i))
  change D * L.card + _ ≤ _
  by_cases other : ∃ j, j ≠ e ∧ row A j = ∅
  · have s := sum_le_sum (s := univ) fun i _ => incl i (by
      by_cases he : e = i
      · subst i; exact other
      · exact ⟨e,he,hole⟩)
    rw [sum_add_distrib,← mul_sum,l,a] at s
    by_cases n : A = ∅
    · rw [if_pos n]; omega
    · obtain ⟨⟨i,x⟩,w⟩ := Finset.nonempty_iff_ne_empty.mpr n
      have ne := Finset.nonempty_iff_ne_empty.mp (show (row A i).Nonempty from ⟨x,mem_row.mpr w⟩)
      have t : 1 ≤ ∑ j, if row A j = ∅ then 0 else 1 := by
        simpa [ne] using (single_le_sum (f:=fun j => if row A j = ∅ then (0:ℕ) else 1)
          (fun k _ => Nat.zero_le _) (mem_univ i))
      rw [if_neg n]; omega
  · have s (i : Fin (b+2)) :
        D * (row L i).card + 1 ≤ (row A i).card + (if i = e then b + 1 else 0) := by
      by_cases u : i = e
      · rw [if_pos u]
        have t : D * (row L i).card ≤ b := Nat.mul_le_mul_left D (card_le_univ _)
        omega
      · have q := incl i ⟨e,Ne.symm u,hole⟩
        have v : row A i ≠ ∅ := fun z => other ⟨i,u,z⟩
        simpa [u,v] using q
    have t := sum_le_sum (s:=univ) fun i _ => s i
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,l,a] at t
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_ite_eq',mem_univ,
      if_true] at t
    split <;> omega

lemma forest_sparse (D k : ℕ) : (forest D k).Sparse D := by
  induction k with
  | zero =>
    change seed.Sparse _
    intro I _
    have e : seed.locked I = ∅ := by
      ext x; simp [show seed.ok (insert x I) from True.intro]
    rw [e,card_empty,Nat.mul_zero,zero_add]
    split
    · omega
    · exact card_pos.mpr (nonempty_iff_ne_empty.mpr (by assumption))
  | succ k ih => exact next_sparse _ ih

end System
#print axioms System.near_of_sparse
#print axioms System.next_sparse
#print axioms System.forest_sparse
end Thicket
