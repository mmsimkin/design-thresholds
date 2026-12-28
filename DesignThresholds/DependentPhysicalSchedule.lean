module

public import DesignThresholds.DependentSchedule
public import DesignThresholds.DependentPivot
public import DesignThresholds.PrecoverTrial
public import DesignThresholds.PartitePrecoverTrial

@[expose] public section

/-! For the ordinary and partite pivot tapes, identify the exact observed
blocks with the union of the stars of the processed pivots. The loss test
uses this observed value and all its positive-mass continuations. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Precover
open scoped Classical
variable {V Ω State : Type*} [DecidableEq V]

def pastSafe (Q faces pivots : Finset (Finset V)) (P : Finset (Finset V)) (lost : ℝ) :=
  ∀e∈faces,((P∩lostList Q pivots e).card:ℝ)<lost

theorem physical_schedule (full faces : Finset (Finset V)) (order : List (Finset V))
    (T : PivotTrial (Finset V) (Finset V) State) (owns : ∀i e,T.owns i e ↔ i⊆e)
    (valid : List (Finset V)→State→Prop) (start : State) (init : valid [] start)
    (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset V)) (nn : ∀x∈U,0≤w x)
    (legal : ∀x∈U,P x⊆full) {budget p lost error : ℝ} (pn : 0≤p) (p1 : p≤1) (en : 0≤error)
    (small : ∀e∈faces,((lostList full order.toFinset e).card:ℝ)≤budget)
    (step : ∀ (past : List (Finset V)) i rest state,past++(i::rest)=order → valid past state →
      let R := revealed full past.toFinset
      let Q := T.remaining past (revealed full order.toFinset)
      let A := T.pool Q i
      ∀v⊆R,Admissible (starFamily full faces) budget R →
      (∀e∈faces,Cascade.Survives past.toFinset e → (degree v e:ℝ)≤lost) →
      mixed w (fiber U P R v) A p (fun x H=>if T.fails i state ((P x∩A)∪H) then 1 else 0)≤mass w (fiber U P R v)*error)
    (advance : ∀ (past : List (Finset V)) i rest state,past++(i::rest)=order → valid past state →
      ∀H⊆T.pool (T.remaining past (revealed full order.toFinset)) i,¬T.fails i state H → valid (past++[i]) (T.advance i state H)) :
    let Q := revealed full order.toFinset
    mixed w U Q p (fun x H=>if T.bad order Q start ((P x∩Q)∪H) then 1 else 0)≤
      mass w (U.filter (fun x=>¬pastSafe full faces order.toFinset (P x) lost))+mass w U*(order.length*error) := by
  let Q := revealed full order.toFinset
  let safe := fun x=>pastSafe full faces order.toFinset (P x) lost
  apply (remove_exception w U Q safe _ pn p1 nn).trans
  apply add_le_add le_rfl
  have cond := conditional_schedule T w U P Q safe p (fun _=>error) valid order nn pn p1 (fun _ _=>en) ?_ advance start init
  · have bound := pivot_failure_bound T w P safe (fun _=>error) pn p1 order U Q start nn (fun _ _=>en) cond
    have scalar (l : List (Finset V)) : (l.map (fun _=>error)).sum=l.length*error := by
      induction l with
      | nil=>simp
      | cons i l ih=>simp [add_mul,add_comm]
    rwa [scalar] at bound
  · intro past i rest state split ok
    have within : past.toFinset⊆order.toFinset := by
      intro e he
      exact List.mem_toFinset.mpr (split ▸ List.mem_append.mpr (Or.inl (List.mem_toFinset.mp he)))
    have actual : Q\T.remaining past Q=revealed full past.toFinset := by
      ext e
      simp only [mem_sdiff,PivotTrial.mem_remaining,revealed,mem_filter,List.mem_toFinset]
      constructor
      · rintro ⟨inQ,old⟩
        obtain ⟨s,inPast,contains⟩ : ∃s∈past,T.owns s e := by
          by_contra! all
          exact old ⟨inQ,all⟩
        exact ⟨(mem_filter.mp inQ).1,s,inPast,(owns s e).mp contains⟩
      · rintro ⟨raw,s,prior,contains⟩
        refine ⟨mem_filter.mpr ⟨raw,s,within (List.mem_toFinset.mpr prior),contains⟩,?_⟩
        intro clean
        exact clean.2 s prior ((owns s e).mpr contains)
    dsimp only
    rw [actual]
    intro v sub feasible
    obtain ⟨x,hx,survives⟩ := feasible
    apply step past i rest state split ok v sub (reveal_admissible _ _ _ _ within small)
    intro e he clean
    have degreeBound := past_degree full order.toFinset past.toFinset within (P x) v
      (legal x (mem_filter.mp hx).1) (mem_filter.mp hx).2 clean
    exact (Nat.cast_le.mpr degreeBound).trans (survives e he).le

end DesignThresholds.Dependent
