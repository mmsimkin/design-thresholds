module

public import DesignThresholds.PartiteRunClose

@[expose] public section

/-! Initialize the physical ledger and perform the first closure on the
same fixed partite mask, prior to querying any arm bundle. -/
noncomputable section
namespace DesignThresholds.Switch.Partite.Run.Setup
open Finset Shared Cascade ReservePattern PartiteLift PartiteLift.Flat Template.TopPlacement
open scoped Classical
set_option synthInstance.maxSize 512
variable {q h n b M : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]
variable {p : PlacementPlan q h b} {e : Data q (h+1) n A} (z : Setup p e M)

def emptyHistory (e : Data q (h+1) n A) : e.History :=
  ServiceTrace.start e.draw (fun v : Point q n A=>v.faces (h+1)) (fun v i=>v.block i)

def startBook (s : z.Local z.initial ∅) : z.Pending := by
  let hist := emptyHistory e
  let tags := Tagged.start s.sites s.absorber
  have counted := s.ticket_degree z.rq z.large z.ep z.scale z.serve ∅ (by simp)
  simp only [empty_subset,filter_true,card_empty,Nat.sub_zero] at counted
  have cap : ((Flat.tickets s.sites s.absorber).card:ℝ)≤p.lowPrice*z.ε*(n:ℝ)^(h+1) :=
    counted.trans (by
      calc ((2*max 1 b:ℕ):ℝ)*((p.A+p.absL 0)*z.ε*(n:ℝ)^(h+1)) =
          ((2*max 1 b:ℕ):ℝ)*(p.A+p.absL 0)*z.ε*(n:ℝ)^(h+1) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.initial_rate z.ep.le) (by positivity))
  let book := Account.start (M:=M) (W:=ℕ×Point q n A) cap
  have rank (S) (hs : S∈z.initial) : S.card≤h := by have H := (mem_filter.mp hs).2.1;omega
  refine ⟨0,z.initial,∅,∅,∅,empty_subset _,s,tags,book,hist,hist,
    PartiteDamage.Archive.start z.D z.κ z.χ z.η z.initial (RoleHistory.over_on hist z.σ) rank,fun _=>id,
    by simp,by simp,by simp,?_,?_,?_,by simp [hist,emptyHistory,ServiceTrace.start],Register.indexed_empty,
    by simp [book,Account.start,Register.empty],∅,by simp [hist,emptyHistory,ServiceTrace.start],by simp [hist,emptyHistory,ServiceTrace.start]⟩
  · simp [book,Account.start,Register.failed,Register.empty]
  · simp [book,Account.start,Register.failed,Register.empty]
  · simp [book,Account.start,Register.uses,Register.empty,z.mp.ne']

theorem start (s : z.Local z.initial ∅) (protect : z.Protected) (fp : 0≤z.φ) :
    ∃ f : z.Frame,f.hist=emptyHistory e ∧ f.book.log=Register.empty ∧ f.bits=∅ := by
  have fee : ((z.startBook s).book.log.failed.card:ℝ)=0 := by change ((Register.empty : Register n (ℕ×Point q n A) (Fin q×Fin n)).failed.card:ℝ)=0;simp [Register.failed,Register.empty]
  exact (z.startBook s).close protect (by rw [fee];positivity)

end DesignThresholds.Switch.Partite.Run.Setup
