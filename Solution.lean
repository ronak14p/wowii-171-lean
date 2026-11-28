-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace Peripheral
open SimpleGraph Finset

/-- Vertices at one end of a diametral pair. -/
noncomputable def boundary {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact univ.filter fun x => ∃ y, ∀ u v, G.dist u v ≤ G.dist x y

/-- The number of vertices with exactly one neighbor. -/
noncomputable def leaves {V : Type*} [Fintype V] (T : SimpleGraph V) : ℕ := by
  classical
  exact (univ.filter fun x => ∃! y, T.Adj x y).card

/-- Cross-multiplied WOWII 171. Sum over ordered pairs; diagonal distances are zero. -/
def Conjecture171 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V),
  G.Connected → ∀ x : V, ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
    (((univ.filter fun y => G.dist x y % 2 = 0).card - 1) *
        (boundary G).card * ((boundary G).card - 1)) ≤
    leaves T * (∑ a ∈ boundary G, ∑ b ∈ boundary G, G.dist a b)

/-- Alternate convention counting strictly positive even distances. -/
def Conjecture171Positive : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V),
  G.Connected → ∀ x : V, ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
    (((univ.filter fun y => 0 < G.dist x y ∧ G.dist x y % 2 = 0).card - 1) *
        (boundary G).card * ((boundary G).card - 1)) ≤
    leaves T * (∑ a ∈ boundary G, ∑ b ∈ boundary G, G.dist a b)

inductive Arm
  | long | brush | short (i : Fin 24)
  deriving DecidableEq, Fintype

inductive Vtx
  | root | spoke (a : Arm) (i : Fin 14) | tip | crown (j : Fin 33)
  deriving DecidableEq, Fintype

open Vtx
instance : Nontrivial Vtx := ⟨⟨root, tip, by decide⟩⟩

def parent : Vtx → Vtx
  | root => root
  | spoke a i => if i.val = 0 then root else spoke a ⟨i.val-1, by omega⟩
  | tip => spoke .long 13
  | crown _ => spoke .brush 13

def child (x y : Vtx) : Prop := x ≠ root ∧ parent x = y
instance (x y : Vtx) : Decidable (child x y) := inferInstanceAs (Decidable (_ ∧ _))
private theorem parent_ne (x : Vtx) : x ≠ root → parent x ≠ x := by
  cases x <;> simp [parent, -Fin.val_eq_zero_iff]
  split <;> simp_all [Fin.ext_iff, -Fin.val_eq_zero_iff]
  omega

def tree : SimpleGraph Vtx where
  Adj x y := child x y ∨ child y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => by rcases h with h | h <;> exact parent_ne x h.1 h.2⟩

instance : DecidableRel tree.Adj := fun x y => inferInstanceAs (Decidable (child x y ∨ child y x))

/-- Distance from the root in the construction. The index on a spoke starts at zero. -/
def depth : Vtx → ℕ
  | root => 0
  | spoke _ i => i.val + 1
  | _ => 15

def branch : Vtx → Option Arm
  | root => none
  | spoke a _ => some a
  | tip => some .long
  | crown _ => some .brush

/-- Same-arm distances are depth differences, except between two distinct brush leaves. -/
def metric (x y : Vtx) : ℕ :=
  if x = y then 0 else if branch x ≠ branch y then depth x + depth y
  else if depth x = depth y then 2 else (depth x - depth y) + (depth y - depth x)

private theorem metric_zero (x : Vtx) : metric x x = 0 := by simp [metric]

set_option maxHeartbeats 4000000

private theorem descent (x y : Vtx) : x ≠ y →
    (child x (parent x) ∧ metric (parent x) y + 1 = metric x y) ∨
    (child y (parent y) ∧ metric x (parent y) + 1 = metric x y) := by
  cases x <;> cases y <;>
    simp only [child, ne_eq, and_true, parent, eq_self] <;>
    (try split_ifs) <;> simp [metric, depth, branch, -Fin.val_eq_zero_iff] <;>
    (try split_ifs) <;> grind [Fin.ext_iff]

private theorem local_bound (x y : Vtx) :
    metric x y ≤ metric (parent x) y + 1 ∧ metric (parent x) y ≤ metric x y + 1 := by
  cases x <;> cases y <;>
    simp only [parent] <;> (try split_ifs) <;> simp [metric, depth, branch, -Fin.val_eq_zero_iff] <;>
    (try split_ifs) <;> grind [Fin.ext_iff]

private theorem realize (x y : Vtx) : ∃ w : tree.Walk x y, w.length = metric x y := by
  by_cases h : x = y
  · subst y; exact ⟨.nil, (metric_zero x).symm⟩
  rcases descent x y h with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · obtain ⟨w,hw⟩ := realize (parent x) y
    exact ⟨.cons (.inl hc) w, by change w.length + 1 = _; omega⟩
  · obtain ⟨w,hw⟩ := realize x (parent y)
    have edge : tree.Adj (parent y) y := .inr hc
    exact ⟨w.concat edge, (Walk.length_concat w edge).trans (by omega)⟩
termination_by metric x y
decreasing_by all_goals omega

theorem connected : tree.Connected := { preconnected := fun x y => ⟨(realize x y).choose⟩ }

private theorem bound {x y : Vtx} (w : tree.Walk x y) : metric x y ≤ w.length := by
  induction w with
  | nil => simp [metric_zero]
  | @cons a b c hab w ih =>
    have h : metric a c ≤ metric b c + 1 := by
      rcases hab with ⟨_, h⟩ | ⟨_, h⟩
      · subst b; exact (local_bound a c).1
      · subst a; exact (local_bound b c).2
    simp only [Walk.length_cons]; omega

theorem dist_eq (x y : Vtx) : tree.dist x y = metric x y := by
  obtain ⟨w, hw⟩ := realize x y
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist x y
  exact le_antisymm (hw ▸ tree.dist_le w) (hp ▸ bound p)

/-- Each nonroot vertex contributes at most one undirected edge. -/
theorem isTree : tree.IsTree := by
  classical
  let children := (univ : Finset Vtx).erase root
  have sub : tree.edgeFinset ⊆ children.image (fun x => s(x, parent x)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have h : tree.Adj a b := mem_edgeFinset.mp he
      rcases h with ⟨hn,hp⟩ | ⟨hn,hp⟩
      · exact mem_image.mpr ⟨a, by simpa [children], by rw [hp]⟩
      · exact mem_image.mpr ⟨b, by simpa [children], by rw [hp, Sym2.eq_swap]⟩
  have upper := (card_le_card sub).trans card_image_le
  have lower := connected.card_vert_le_card_edgeSet_add_one
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected, le_antisymm ?_ ?_⟩
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
    have hc : children.card + 1 = Fintype.card Vtx := by
      simpa [children] using card_erase_add_one (mem_univ root)
    omega
  · exact lower

def peripheral : Vtx → Bool
  | tip | crown _ => true
  | _ => false

def opposite : Vtx → Vtx
  | tip => crown 0
  | _ => tip

private theorem depth_bound (x : Vtx) : depth x ≤ 15 := by
  cases x <;> simp [depth]
  omega

private theorem diameter_bound (x y : Vtx) : metric x y ≤ 30 := by
  have := depth_bound x; have := depth_bound y
  unfold metric; split_ifs <;> omega

private theorem near_bound (x y : Vtx) (h : peripheral x = false) : metric x y < 30 := by
  have hx : depth x < 15 := by
    cases x <;> simp_all [peripheral, depth]
    omega
  have := depth_bound y
  unfold metric; split_ifs <;> omega

private theorem opposite_dist (x : Vtx) (hx : peripheral x) : metric x (opposite x) = 30 := by
  cases x <;> simp_all [peripheral, opposite, metric, depth, branch]

def outer := (univ : Finset Vtx).filter (fun x => peripheral x = true)

theorem boundary_eq : boundary tree = outer := by
  classical
  ext x
  simp only [boundary, outer, mem_filter, mem_univ, true_and, dist_eq]
  constructor
  · rintro ⟨y,hy⟩
    by_contra! h
    have := near_bound x y (by simpa using h)
    have := hy tip (crown 0)
    have : metric tip (crown 0) = 30 := by decide
    omega
  · intro h
    exact ⟨opposite x, by rw [opposite_dist x h]; exact diameter_bound⟩

def isEnd : Vtx → Bool
  | tip | crown _ => true
  | spoke (.short _) i => decide (i.val = 13)
  | _ => false

/-- Two distinct neighbors of any internal vertex. -/
def neighbors (x : Vtx) : Vtx × Vtx :=
  match x with
  | root => (spoke .long 0, spoke .brush 0)
  | spoke a i =>
    let next := if h : i.val + 1 < 14 then spoke a ⟨i.val + 1,h⟩
                else if a = .long then tip else crown 0
    (parent x, next)
  | _ => (root, root)

private theorem internal_check : ∀ x : Vtx, isEnd x = false →
    (tree.Adj x (neighbors x).1 ∧ tree.Adj x (neighbors x).2 ∧
      (neighbors x).1 ≠ (neighbors x).2) := by decide +kernel

private theorem leaf_bound : leaves tree ≤ 58 := by
  classical
  let ends := univ.filter (fun x : Vtx => isEnd x = true)
  have hcard : ends.card = 58 := by decide +kernel
  rw [← hcard]
  apply Finset.card_le_card
  intro x hx
  have hx' : ∃! y, tree.Adj x y := (mem_filter.mp hx).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  by_contra! hn
  obtain ⟨ha, hb, hn'⟩ := internal_check x (by simpa using hn)
  obtain ⟨y, _, hu⟩ := hx'
  exact hn' ((hu _ ha).trans (hu _ hb).symm)

set_option maxRecDepth 12000

private theorem outer_card : outer.card = 34 := by decide +kernel
private theorem sum_metric : (∑ a ∈ outer, ∑ b ∈ outer, metric a b) = 4092 := by decide +kernel
private theorem parity_card :
    (univ.filter fun y => metric (spoke .long 0) y % 2 = 0).card = 216 := by decide +kernel

/-- The proposed bound fails on the tree with 24 short arms and 34 peripheral leaves. -/
theorem not_conjecture171 : ¬ Conjecture171 := by
  classical
  intro h
  obtain ⟨T, hsub, ht, hle⟩ := h Vtx tree connected (spoke .long 0)
  have heq : T = tree := le_antisymm hsub ((isTree_iff_minimal_connected.mp isTree).2 ht.connected hsub)
  subst T
  simp only [dist_eq, boundary_eq, outer_card, sum_metric, parity_card] at hle
  have := leaf_bound
  omega

private theorem positive_card :
    (univ.filter fun y => 0 < metric (spoke .long 0) y ∧ metric (spoke .long 0) y % 2 = 0).card =
      215 := by decide +kernel

/-- The same tree refutes the strictly positive even-distance convention. -/
theorem not_conjecture171_positive : ¬ Conjecture171Positive := by
  classical
  intro h
  obtain ⟨T, hsub, ht, hle⟩ := h Vtx tree connected (spoke .long 0)
  have heq : T = tree := le_antisymm hsub ((isTree_iff_minimal_connected.mp isTree).2 ht.connected hsub)
  subst T
  simp only [dist_eq, boundary_eq, outer_card, sum_metric, positive_card] at hle
  have := leaf_bound
  omega

#print axioms not_conjecture171
#print axioms not_conjecture171_positive
end Peripheral
