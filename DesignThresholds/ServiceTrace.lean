module

public import DesignThresholds.RolePreparation

@[expose] public section

/-! Persistent histories of successful placements in independently serviced roles. -/
noncomputable section
namespace DesignThresholds.Shared
open Finset
open scoped Classical
variable {I W E V : Type*} [Fintype I] [DecidableEq I] [DecidableEq E] [DecidableEq V] [DecidableEq W]
variable {bd : E→Finset V} {host : Finset E} {H : Finset (I×E)} {N : ℕ} {D ν C : ℝ}

def traceRequests (row : W→I→E) (l : List W) (i : I) := (l.map (fun w=>row w i)).toFinset

structure ServiceTrace (p : Prepared univ bd host H N D ν C) (faces : W→Finset V) (row : W→I→E) where
  visits : List W
  current : I→Finset (Finset E)
  state : ∀i,Pruning.Service ((1/8)/D) (p.family i) (traceRequests row visits i) (current i)
  apart : ∀ w∈visits,Disjoint (faces w) (univ.biUnion p.K)
  distinct : visits.Pairwise (fun u v=>Disjoint (faces u) (faces v))

namespace ServiceTrace
variable {p : Prepared univ bd host H N D ν C} {faces : W→Finset V} {row : W→I→E}

def start (p : Prepared univ bd host H N D ν C) (faces : W→Finset V) (row : W→I→E) : ServiceTrace p faces row := by
  choose cur state using (fun i=>(p.service i (mem_univ _)).initial_state)
  exact ⟨[],cur,by simpa [traceRequests] using state,by simp,by simp⟩

def used (s : ServiceTrace p faces row) := univ.biUnion p.K∪s.visits.toFinset.biUnion faces
def lost (s : ServiceTrace p faces row) := univ.biUnion (fun i=>host \ Pruning.support (s.current i))

theorem install (s : ServiceTrace p faces row) (w : W) (fresh : Disjoint (faces w) s.used)
    (eligible : ∀i,row w i∈Pruning.support (s.current i)) :
    ∃ t : ServiceTrace p faces row,t.visits=s.visits++[w] ∧ (∀ i,t.current i⊆s.current i) ∧ s.used⊆t.used ∧ s.lost⊆t.lost := by
  choose cur subcur stepp using (fun i=>(p.service i (mem_univ _)).advance (s.state i) _ (eligible i))
  let t : ServiceTrace p faces row := {
    visits := s.visits++[w]
    current := cur
    state := fun i=>by simpa [traceRequests,union_comm] using stepp i
    apart := by
      intro v hv
      rcases List.mem_append.mp hv with old|eq
      · exact s.apart v old
      · exact (List.mem_singleton.mp eq) ▸ fresh.mono_right subset_union_left
    distinct := List.pairwise_append.mpr ⟨s.distinct,by simp,fun v hv u hu=>by
      obtain rfl := List.mem_singleton.mp hu
      exact (fresh.mono_right ((subset_biUnion_of_mem faces (List.mem_toFinset.mpr hv)).trans subset_union_right)).symm⟩ }
  refine ⟨t,rfl,subcur,?_,?_⟩
  · apply union_subset_union_right
    rintro e he
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨v,List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hv)),he⟩
  · intro e he
    obtain ⟨i,_,absent⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨(mem_sdiff.mp absent).1,by
      rintro hp
      obtain ⟨P,hP,hit⟩ := mem_biUnion.mp hp
      exact (mem_sdiff.mp absent).2 (mem_biUnion.mpr ⟨P,subcur i hP,hit⟩)⟩⟩

theorem global (s : ServiceTrace p faces row) {k : ℕ} (width : ∀ w∈s.visits,(faces w).card≤k) (dp : 0≤D) (cp : 0≤C) :
    (s.used.card:ℝ)≤ν*N+s.visits.length*k ∧ (s.lost.card:ℝ)≤(Fintype.card I:ℝ)*((ν*N+C*s.visits.length)*D) := by
  have small := (card_biUnion_le_card_mul s.visits.toFinset faces k (fun w hw=>width w (List.mem_toFinset.mp hw))).trans
    (Nat.mul_le_mul_right _ s.visits.toFinset_card_le)
  have u := Nat.cast_le (α:=ℝ).mpr (card_union_le (univ.biUnion p.K) (s.visits.toFinset.biUnion faces))
  rw [Nat.cast_add] at u
  refine ⟨u.trans (add_le_add p.small (by exact_mod_cast small)),?_⟩
  have per (i : I) : ((host \ Pruning.support (s.current i)).card:ℝ)≤(ν*N+C*s.visits.length)*D := by
    have req : (traceRequests row s.visits i).card≤s.visits.length := by
      simpa only [List.length_map] using! (s.visits.map (fun w=>row w i)).toFinset_card_le
    exact ((p.service i (mem_univ _)).missing (s.state i)).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr req) cp)) dp)
  have all := Nat.cast_le (α:=ℝ).mpr (card_biUnion_le (s:=univ) (t:=fun i=>host \ Pruning.support (s.current i)))
  rw [Nat.cast_sum] at all
  exact all.trans ((sum_le_sum (fun i _=>per i)).trans_eq (by simp))

end ServiceTrace
end DesignThresholds.Shared
