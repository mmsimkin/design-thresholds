module

public import DesignThresholds.PartiteBatchTickets
public import DesignThresholds.PartiteDependencyCosts

@[expose] public section

/-! Close the full partite deletion rule and repair its exact output.
The same log certifies freshness, survivor identity and ticket issuance. -/
noncomputable section
namespace DesignThresholds.ReservePattern.PartiteDamage
open Finset Cascade PartiteLift
open scoped Classical
variable {q h n m k : ℕ} {p : PlacementPlan q h m} {D : PartiteDamage q h n}
  {initial R T fixed orig Y blocks : Finset (Physical q n)} {κ χ η ε δ base : ℝ}
  {overloaded : Physical q n→Prop}

private theorem fresh_log {V : Type} [DecidableEq V] {rule : Closing n h V} {before after : Finset (Finset V)} {log}
    (run : rule.Run before log after) : Disjoint before (log.map Prod.snd).toFinset := by
  induction run with
  | nil => simp
  | @cons R j S rest Z pick tail ih =>
    apply disjoint_left.mpr
    intro f hf hit
    rw [List.map_cons,List.toFinset_cons] at hit
    rcases mem_insert.mp hit with eq|mem
    · exact pick.new _ (by simpa only [eq] using hf)
    · exact disjoint_left.mp ih (mem_insert_of_mem hf) mem

theorem closed_tickets (a : Archive D κ χ η initial R T overloaded)
    (s : LocalState p orig Y blocks (D.remaining R T) (fixed∪T) (terminalGood (h+1) R) ε)
    (tags : Flat.Tagged k s.sites s.absorber) (ret : Finset (Physical q n)) (freshRet : Disjoint T ret)
    (rank : ∀f∈ret,f.card=h+1) (overloaded' : Physical q n→Prop) (mono : ∀f,overloaded f → overloaded' f)
    (kn : 0≤κ) (low : (2:ℝ)^h*κ≤δ) (top : base+χ≤δ)
    (cap : ∀C∈partite q n h,(degree fixed C:ℝ)≤base*n)
    (rq : h+1<q) (large : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n) (ds : δ≤p.δ) (es : ε≤p.ε) :
    ∃ log : List (ℕ×Physical q n),∃ Z,
      (D.rule (T∪ret) overloaded' κ χ η).Run R log Z ∧ (D.rule (T∪ret) overloaded' κ χ η).closed Z ∧
      Nonempty (Archive D κ χ η initial Z (T∪ret) overloaded') ∧
      let drops := (log.map Prod.snd).toFinset
      Z=R∪drops ∧ Disjoint R drops ∧ Disjoint T ret ∧
      (∅∈Z ∨ (∀C∈drops,0<C.card ∧ C.card≤h) ∧
        ∃t : LocalState p orig Y blocks (D.remaining Z (T∪ret)) (fixed∪(T∪ret)) (terminalGood (h+1) Z) ε,
        ∃new : Flat.Tagged (k+1) t.sites t.absorber,
          (∀i : Flat.Id q n,i.1≤k → (i∈new.ids ↔ i∈tags.ids ∧ i.2.1∈s.survive drops ret)) ∧
          ((new.ids \ tags.ids).card:ℝ) ≤ (2*p.b) *
            ((∑ C∈drops,(((h+1:ℕ)*p.K*q^h+(p.A*m+p.absL C.card))*ε*(n:ℝ)^(h+1-C.card)))+
              ret.card*(m+1:ℕ))) := by
  obtain ⟨log,Z,run,done,archive,eq,xEq,good,out⟩ := closed_repair a ret fixed rank overloaded' mono kn low top cap
  let drops := (log.map Prod.snd).toFinset
  refine ⟨log,Z,run,done,archive,eq,fresh_log run,freshRet,?_⟩
  rcases out with empty|⟨host,sizes,fee⟩
  · exact Or.inl empty
  right
  refine ⟨sizes,?_⟩
  have x : nextX (D.remaining R T) drops ret=D.remaining Z (T∪ret) := by
    convert xEq using 1
    ext f
    rw [nextX,mem_filter,mem_filter]
    rfl
  have g : afterDrops (terminalGood (h+1) R) drops=terminalGood (h+1) Z := good.symm
  have b : (fixed∪T)∪ret=fixed∪(T∪ret) := union_assoc ..
  rw [←g] at host fee
  rw [←b] at fee
  rw [←x,←g,←b]
  obtain ⟨t,new,old,price⟩ := s.repaired_tickets tags drops ret rq large ep scale ds es host fee
  refine ⟨t,new,old,?_⟩
  have realPrice := Nat.cast_le (α:=ℝ).mpr price
  rw [Nat.cast_mul,mul_comm] at realPrice
  have budget := s.batch_cost drops ret (fun C hc=>(sizes C hc).2) rq large ep scale
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at realPrice
  exact realPrice.trans (mul_le_mul_of_nonneg_left budget (by positivity))

end DesignThresholds.ReservePattern.PartiteDamage
