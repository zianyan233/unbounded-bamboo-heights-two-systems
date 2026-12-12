import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical
noncomputable section
namespace Thicket

/-- An independence system on a nonempty finite ground set. -/
structure System where
  Point : Type
  finite : Fintype Point
  inhabited : Nonempty Point
  ok : Finset Point → Prop
  empty : ok ∅
  lower : ∀ {S T : Finset Point}, S ⊆ T → ok T → ok S

attribute [instance] System.finite System.inhabited

namespace System
variable (G : System)

abbrev size := Fintype.card G.Point

theorem size_pos : 0 < G.size := Fintype.card_pos

def IsMax (S I : Finset G.Point) : Prop :=
  I ⊆ S ∧ G.ok I ∧ ∀ J, I ⊆ J → J ⊆ S → G.ok J → J = I

/-- Stronger than comparing with another maximal set: compare with the
whole restriction. The integer D is the reciprocal error parameter. -/
def Near (D : ℕ) : Prop :=
  ∀ S I, G.IsMax S I → D * S.card ≤ (D + 1) * I.card

def Ratio (ell : ℕ) : Prop :=
  ∀ S I J, G.IsMax S I → G.IsMax S J → J.card ≤ ell * I.card

theorem two_system (h : G.Near 2) : G.Ratio 2 := by
  intro S I J a b
  have u := h S I a
  have v := card_le_card b.1
  omega

/-- A finite rational mixture of legal cuts, with constant rate r. -/
def Uniform (r : ℚ) : Prop :=
  ∃ w : Finset G.Point → ℚ, (∀ A, 0 ≤ w A) ∧ (∀ A, ¬G.ok A → w A = 0) ∧
    (∑ A, w A) = 1 ∧ ∀ e : G.Point, (∑ A, if e ∈ A then w A else 0) = r

def Gap (k : ℕ) : Prop :=
  ∀ s : Fin k → Finset G.Point, (∀ i, G.ok (s i)) → ∃ e, ∀ i, e ∉ s i

def Cover (k : ℕ) : Prop :=
  ∃ s : Fin k → Finset G.Point, (∀ i, G.ok (s i)) ∧ ∀ e, ∃ i, e ∈ s i

end System

def seed : System where
  Point := Unit
  finite := inferInstance
  inhabited := inferInstance
  ok _ := True
  empty := True.intro
  lower _ _ := True.intro

section Slices
variable {A B : Type} [Fintype A] [Fintype B]

def row (S : Finset (A × B)) (i : A) : Finset B :=
  univ.filter fun x => (i,x) ∈ S

omit [Fintype A] in
@[simp] lemma mem_row {S : Finset (A × B)} {i : A} {x : B} :
    x ∈ row S i ↔ (i,x) ∈ S := by simp [row]

def pack (s : A → Finset B) : Finset (A × B) :=
  univ.filter fun z => z.2 ∈ s z.1

@[simp] lemma mem_pack {s : A → Finset B} {i : A} {x : B} :
    (i,x) ∈ pack s ↔ x ∈ s i := by simp [pack]

@[simp] lemma row_pack (s : A → Finset B) (i : A) : row (pack s) i = s i := by
  ext; simp

lemma row_sum (S : Finset (A × B)) : ∑ i, (row S i).card = S.card := by
  have u (i : A) : (row S i).card = ∑ x : B, if (i,x) ∈ S then 1 else 0 := by simp [row]
  simp_rw [u]
  rw [← Fintype.sum_prod_type' (fun i x => if (i,x) ∈ S then (1:ℕ) else 0)]
  simp

omit [Fintype A] in
@[simp] lemma row_empty (i : A) : row (∅ : Finset (A × B)) i = ∅ := by
  ext; simp

omit [Fintype A] in
lemma row_sub {S T : Finset (A × B)} (u : S ⊆ T) (i : A) : row S i ⊆ row T i := by
  intro x h; exact mem_row.mpr (u (mem_row.mp h))

lemma pack_sub {s t : A → Finset B} (u : ∀ i, s i ⊆ t i) : pack s ⊆ pack t := by
  rintro ⟨i,x⟩ h; exact mem_pack.mpr (u i (mem_pack.mp h))

end Slices

namespace System

def branch (G : System) (h : ℕ) : System where
  Point := Fin (h+2) × G.Point
  finite := inferInstance
  inhabited := inferInstance
  ok S := (∀ i, G.ok (row S i)) ∧ ∃ i, row S i = ∅
  empty := ⟨fun i => by rw [row_empty]; exact G.empty,0,row_empty 0⟩
  lower u a := by
    refine ⟨fun i => G.lower (row_sub u i) (a.1 i),?_⟩
    obtain ⟨i,v⟩ := a.2
    have z := row_sub u i; rw [v] at z; exact ⟨i,Finset.Subset.antisymm z (empty_subset _)⟩

@[simp] lemma size_branch (G : System) (h : ℕ) :
    (G.branch h).size = (h+2)*G.size := by
  change Fintype.card (Fin (h+2) × G.Point) = _
  rw [Fintype.card_prod,Fintype.card_fin]

def grow (G : System) (D : ℕ) : System := G.branch (D * G.size)

def forest (D : ℕ) : ℕ → System
  | 0 => seed
  | k+1 => (forest D k).grow D

end System
#print axioms System.two_system
#print axioms row_sum
#print axioms System.size_branch
end Thicket
