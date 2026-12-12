import Plant
open Finset
open scoped Classical
noncomputable section
namespace Thicket.System
variable (G : System)

/-- A new color is forced: the final cut leaves a whole copy untouched. -/
theorem next_gap {k : ℕ} (p : G.Gap k) (h : ℕ) : (G.branch h).Gap (k+1) := by
  intro s v
  obtain ⟨i,m⟩ := (v 0).2
  obtain ⟨x,w⟩ := p (fun j => row (s j.succ) i) (fun j => (v _).1 _)
  refine ⟨(i,x),?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    intro b
    have l : x ∈ row (s 0) i := mem_row.mpr b
    simp [m] at l
  | succ j => exact fun b => w j (mem_row.mpr b)

/-- Add one new color, collecting exactly the slices displaced by
each old color's mandatory omission. -/
theorem next_cover {k h : ℕ} (p : G.Cover k) (fit : k ≤ h+1) :
    (G.branch h).Cover (k+1) := by
  obtain ⟨s,v,w⟩ := p
  let fresh : Fin (h+2) → Finset G.Point := fun i =>
    if b : i.val < k then s ⟨i.val,b⟩ else ∅
  let old : Fin k → Fin (h+2) → Finset G.Point := fun j i =>
    if i.val = j.val then ∅ else s j
  let f : Fin (k+1) → Fin (h+2) → Finset G.Point := Fin.cons fresh old
  refine ⟨fun j => pack (f j),?_,?_⟩
  · intro j
    refine ⟨fun i => ?_,?_⟩
    · rw [row_pack]
      cases j using Fin.cases with
      | zero =>
        simp only [f,Fin.cons_zero,fresh]
        split
        · exact v _
        · exact G.empty
      | succ j =>
        simp only [f,Fin.cons_succ,old]
        split
        · exact G.empty
        · exact v _
    · cases j using Fin.cases with
      | zero =>
        refine ⟨⟨k,by omega⟩,?_⟩
        rw [row_pack]; simp [f,fresh]
      | succ j =>
        refine ⟨⟨j.val,by omega⟩,?_⟩
        rw [row_pack]; simp [f,old]
  · rintro ⟨i,x⟩
    obtain ⟨j,vj⟩ := w x
    by_cases hit : i.val = j.val
    · refine ⟨0,mem_pack.mpr ?_⟩
      simpa [f,fresh,hit,j.isLt] using vj
    · refine ⟨j.succ,mem_pack.mpr ?_⟩
      simpa [f,old,hit] using vj

lemma forest_size (D k : ℕ) : (forest D (k+1)).size =
    (D * (forest D k).size + 2) * (forest D k).size := size_branch _ _

lemma small_size (D k : ℕ) : k + 1 ≤ (forest D k).size := by
  induction k with
  | zero => exact (forest D 0).size_pos
  | succ k ih =>
    rw [forest_size,Nat.add_mul]
    omega

theorem forest_colours (D k : ℕ) (d : 0 < D) :
    (forest D k).Gap k ∧ (forest D k).Cover (k+1) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => ⟨(),fun i => Fin.elim0 i⟩,fun _ => univ,fun _ => True.intro,?_⟩
    exact fun _ => ⟨0,mem_univ _⟩
  | succ k ih =>
    have h : k+1 ≤ D * (forest D k).size :=
      (small_size D k).trans (Nat.le_mul_of_pos_left _ d)
    exact ⟨next_gap _ ih.1 _, next_cover _ ih.2 (h.trans (Nat.le_succ _))⟩

end Thicket.System
#print axioms Thicket.System.next_gap
#print axioms Thicket.System.next_cover
#print axioms Thicket.System.forest_colours
