module

public import DesignThresholds.MarkedCoordinates
public import DesignThresholds.FreeCoordinates
public import DesignThresholds.LowResidual

@[expose] public section

/-! Conditioning on the entire low-face set is equivalent to degree
inequalities only on the free core, after all marks on low stars are fixed. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk
open scoped Classical
variable {V : Type} [DecidableEq V] {Q F L : Finset (Finset V)}

def lowSet (Q F : Finset (Finset V)) (t : ℕ) (x : Q→Mark) := F.filter (fun f=>degree (flags Q x Prod.fst) f<t)

def need (Q L : Finset (Finset V)) (t : ℕ) (y : Q→Mark) (f : Finset V) :=
  t-degree (flags (L.biUnion (star Q)) y Prod.fst) f

theorem flags_domain (D : Finset (Finset V)) (x : Q→Mark) (bit : Mark→Bool) : flags D x bit ⊆ D∩Q := by
  intro B hb
  obtain ⟨i,inside,rfl⟩ := mem_map.mp hb
  exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp inside).1).2,i.property⟩

theorem flags_split {H : Finset (Finset V)} {x y : Q→Mark} (fixed : pinned H y x) (bit : Mark→Bool) :
    flags Q x bit=flags H y bit∪flags (Q\H) x bit := by
  ext B
  by_cases bq : B∈Q
  · let i : Q := ⟨B,bq⟩
    change i.val∈_ ↔ i.val∈_
    simp only [mem_union,mem_flags,mem_sdiff]
    by_cases seen : B∈H
    · simp [i,seen,fixed i seen,bq]
    · simp [i,seen]
  · have no (D : Finset (Finset V)) (z : Q→Mark) : B∉flags D z bit := fun hh=>bq (mem_inter.mp (flags_domain D z bit hh)).2
    simp [no]

theorem degree_star_inter {C : Finset (Finset V)} (inside : C⊆Q) (f : Finset V) :
    (star Q f∩C).card=degree C f := by
  unfold degree;congr 1;ext B;simp only [star,mem_inter,mem_filter]
  exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨inside h.1,h.2⟩,h.1⟩⟩

theorem degree_split {H : Finset (Finset V)} {x y : Q→Mark} (fixed : pinned H y x) (f : Finset V) :
    degree (flags Q x Prod.fst) f=degree (flags H y Prod.fst) f+degree (flags (Q\H) x Prod.fst) f := by
  have dis : Disjoint (flags H y Prod.fst) (flags (Q\H) x Prod.fst) := by
    apply disjoint_left.mpr;intro B a b
    exact (mem_sdiff.mp (mem_inter.mp (flags_domain _ _ _ b)).1).2 (mem_inter.mp (flags_domain _ _ _ a)).1
  rw [flags_split fixed]
  simp only [degree,filter_union]
  exact card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))

theorem free_avoids_low (e) (he : e∈L) (x : Q→Mark) :
    degree (flags (Q\L.biUnion (star Q)) x Prod.fst) e=0 := by
  apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr;intro B hb
  obtain ⟨a,b⟩ := mem_filter.mp hb
  obtain ⟨inQ,off⟩ := mem_sdiff.mp (mem_inter.mp (flags_domain _ _ _ a)).1
  exact off (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨inQ,b⟩⟩)

theorem fixed_low_degree {x y : Q→Mark} (fixed : pinned (L.biUnion (star Q)) y x) (e) (he : e∈L) :
    degree (flags Q x Prod.fst) e=degree (flags (L.biUnion (star Q)) y Prod.fst) e := by
  rw [degree_split fixed,free_avoids_low e he x,add_zero]

theorem fibre_iff {t : ℕ} (lf : L⊆F) (y x : Q→Mark)
    (seenLow : ∀e∈L,degree (flags (L.biUnion (star Q)) y Prod.fst) e<t) :
    (pinned (L.biUnion (star Q)) y x ∧ lowSet Q F t x=L) ↔
      pinned (L.biUnion (star Q)) y x ∧ enough (F\L) (star Q) (need Q L t y) (flags (Q\L.biUnion (star Q)) x Prod.fst) := by
  let H := L.biUnion (star Q)
  apply and_congr_right;intro fixed
  have eq (f) : need Q L t y f≤(star Q f∩flags (Q\H) x Prod.fst).card ↔ t≤degree (flags Q x Prod.fst) f := by
    rw [degree_star_inter ((flags_domain _ _ _).trans inter_subset_right),degree_split fixed]
    dsimp only [need,H]
    omega
  constructor
  · intro low f hf
    obtain ⟨fF,fl⟩ := mem_sdiff.mp hf
    apply (eq f).mpr; by_contra! lt
    exact fl (low ▸ mem_filter.mpr ⟨fF,lt⟩)
  · intro full;ext f
    constructor
    · intro hf
      obtain ⟨fF,small⟩ := mem_filter.mp hf
      by_contra no;exact small.not_ge ((eq f).mp (full f (mem_sdiff.mpr ⟨fF,no⟩)))
    · intro hf
      exact mem_filter.mpr ⟨lf hf,(fixed_low_degree fixed f hf).trans_lt (seenLow f hf)⟩

end DesignThresholds.Process.Arrival
