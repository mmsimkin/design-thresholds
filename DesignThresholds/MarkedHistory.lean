module

public import DesignThresholds.ArrivalAbort

@[expose] public section

/-! A canonical finite key for the revealed history. A default mark
outside the inspected stars carries no information. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk.Product
open scoped Classical
variable {V : Type} [DecidableEq V] {Q F : Finset (Finset V)} {r n lam t : ℕ}

def redact (H : Finset (Finset V)) (x : Q→Mark) (i : Q) : Mark :=
  if i.val∈H then x i else (false,false,.later)

def historyTag (Q F : Finset (Finset V)) (t : ℕ) (x : Q→Mark) : Finset (Finset V)×(Q→Mark) :=
  let L := lowSet Q F t x
  (L,redact (L.biUnion (star Q)) x)

theorem pins_key (x : Q→Mark) :
    pinned ((historyTag Q F t x).1.biUnion (star Q)) (historyTag Q F t x).2 x :=
  fun i seen=>by change x i=if _ then _ else _;exact (ite_eq_left seen).symm

theorem historyTag_iff (x w : Q→Mark) :
    historyTag Q F t x=historyTag Q F t w ↔
    pinned ((historyTag Q F t w).1.biUnion (star Q)) (historyTag Q F t w).2 x ∧
      lowSet Q F t x=(historyTag Q F t w).1 := by
  let L := lowSet Q F t w
  let H := L.biUnion (star Q)
  constructor
  · intro eq; rw [←eq];exact ⟨pins_key x,rfl⟩
  · rintro ⟨pin,low⟩
    apply Prod.ext low
    change redact ((lowSet Q F t x).biUnion (star Q)) x=redact H w
    rw [low];change redact H x=redact H w;funext i
    by_cases seen : i.val∈H
    · have same := pin i seen
      change x i=redact H w i at same
      simpa only [redact,ite_eq_left seen] using same
    · simp only [redact,ite_eq_right seen]

theorem historyTag_configs (x w : Q→Mark) :
    let L := (historyTag Q F t w).1
    let y := (historyTag Q F t w).2
    let H := L.biUnion (star Q)
    historyTag Q F t x=historyTag Q F t w ↔
      pinned H y x ∧ enough (F\L) (star Q) (need Q L t y) (flags (Q\H) x Prod.fst) := by
  intro L y H
  apply (historyTag_iff x w).trans
  apply fibre_iff (filter_subset ..)
  intro e el
  exact (fixed_low_degree (pins_key w) e el).symm.trans_lt (mem_filter.mp el).2

theorem historyTag_good {b : ℝ} (P : Rates) (shape : ∀e∈F,e.card=r) (x : Q→Mark)
    (run : ¬abort Q F r n lam b P x) :
    let tag := historyTag Q F ⌈b*Real.log n⌉₊ x
    GoodHistory Q F tag.1 r n lam ⌈b*Real.log n⌉₊ tag.2 := by
  apply goodHistory_of_sample shape x _ (pins_key x) rfl _ (fun bad=>run (Or.inl bad))
  intro i core
  exact bits_early (c:=P.core) (a:=P.aux) (m:=P.early) (l:=P.late)
    (fun zero=>run (Or.inr (Or.inr ⟨i,zero⟩))) (Or.inl core)

end DesignThresholds.Process.Arrival
