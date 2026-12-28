module

public import DesignThresholds.OrderedExtensions
public import DesignThresholds.PatternAssignments

@[expose] public section

/-! Ordered extensions of a live physical ground with prescribed position
alphabets. Several variables may use the same part. -/
noncomputable section
namespace DesignThresholds.Bulk.Extension
open Finset Cascade
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V]

private def nextLabels (records : Finset (Finset V)) (Q L : Finset V) :=
  (L \ Q).filter fun x => Survives records (insert x Q)

omit [Fintype V] in
private theorem next_count (records : Finset (Finset V)) (Q L : Finset V)
    (live : Survives records Q) {b : ℝ} (load : ∀ S,extensionLoad records S≤b) :
    L.card-Q.card-(2:ℝ)^Q.card*b≤(nextLabels records Q L).card := by
  let lost := (L \ Q).filter fun x => ∃ S∈records,S⊆insert x Q
  have bound : (lost.card:ℝ)≤2^Q.card*b := deleted_extension_bound records Q L live (fun T _ => load T)
  have eq : (nextLabels records Q L).card+lost.card=(L\Q).card := by
    simpa [lost,nextLabels,Survives] using card_filter_add_card_filter_not (s:=L\Q) (fun x=>Survives records (insert x Q))
  have all : L.card≤(L\Q).card+Q.card := by
    calc
      L.card ≤ ((L\Q)∪Q).card := card_le_card (by simp)
      _ ≤ _ := card_union_le ..
  have pair := Nat.cast_le (α:=ℝ).mpr all
  have parts := congrArg (fun a : ℕ => (a:ℝ)) eq
  push_cast at pair parts
  linarith only [pair,parts,bound]

def prescribed {P : Type*} [Fintype P] (records : Finset (Finset V)) (Q : Finset V) (alphabet : P→Finset V) :=
  (univ : Finset (P→V)).filter (fun f=>(∀i, f i∈alphabet i) ∧ Function.Injective f ∧ (∀i,f i∉Q) ∧ Survives records (Q∪univ.image f))

@[simp] theorem mem_prescribed {P : Type*} [Fintype P] {records : Finset (Finset V)} {Q : Finset V} {alphabet : P→Finset V} {f : P→V} :
    f∈prescribed records Q alphabet ↔ (∀i,f i∈alphabet i) ∧ Function.Injective f ∧ (∀i,f i∉Q) ∧ Survives records (Q∪univ.image f) := by simp [prescribed]

private theorem prepend {k : ℕ} (records : Finset (Finset V)) (Q : Finset V) (L : Fin (k+1)→Finset V)
    (x : V) (hx : x∈nextLabels records Q (L 0)) (f : Fin k→V)
    (hf : f∈prescribed records (insert x Q) (fun i : Fin k=>L i.succ)) :
    Fin.cons x f∈prescribed records Q L := by
  obtain ⟨hx,_⟩ := mem_filter.mp hx
  obtain ⟨inPart,off⟩ := mem_sdiff.mp hx
  obtain ⟨inParts,inj,avoid,alive⟩ := mem_prescribed.mp hf
  refine mem_prescribed.mpr ⟨?_,?_,?_,?_⟩
  · exact Fin.cases (by simpa using inPart) (fun i=>by simpa using inParts i)
  · intro i j; induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact fun _=>rfl
      | succ j => exact fun eq => False.elim (avoid j (mem_insert.mpr (Or.inl (by simpa [eq_comm] using eq))))
    | succ i =>
      induction j using Fin.cases with
      | zero => exact fun eq => False.elim (avoid i (mem_insert.mpr (Or.inl (by simpa using eq))))
      | succ j => exact fun eq => congrArg Fin.succ (inj (by simpa using eq))
  · exact Fin.cases (by simpa using off) (fun i=>by simpa using fun hx : f i∈Q => avoid i (mem_insert_of_mem hx))
  · intro S hs sub
    refine alive S hs (sub.trans ?_)
    apply union_subset ((subset_insert x Q).trans subset_union_left)
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact Fin.cases (by simp) (fun i=>by simp) i

private theorem ordered_parts_fin (records : Finset (Finset V)) {n : ℕ} {b M : ℝ} (bp : 0≤b) (mp : 0≤M)
    (load : ∀ S,extensionLoad records S≤b) (k : ℕ) (Q : Finset V) (L : Fin k→Finset V)
    (size : ∀i,(L i).card=n) (live : Survives records Q)
    (step : M≤n-(Q.card+k:ℕ)-(2:ℝ)^(Q.card+k)*b) :
    M^k≤(prescribed records Q L).card := by
  induction k generalizing Q with
  | zero =>
    have f : (fun i : Fin 0=>i.elim0 : Fin 0 → V)∈prescribed records Q L :=
      mem_prescribed.mpr ⟨(fun i=>i.elim0),fun i=>i.elim0,fun i=>i.elim0,
        by simpa using live⟩
    simpa using (show (1:ℝ)≤(prescribed records Q L).card by exact_mod_cast card_pos.mpr ⟨_,f⟩)
  | succ k ih =>
    let allowed := nextLabels records Q (L 0)
    let tail (x : V) := prescribed records (insert x Q) (fun i : Fin k =>L i.succ)
    have per (x : V) (hx : x∈allowed) : M^k≤(tail x).card := by
      obtain ⟨inc,ok⟩ := mem_filter.mp hx
      apply ih _ _ (fun i=>size _) ok
      rw [card_insert_of_notMem (mem_sdiff.mp inc).2,show Q.card+1+k=Q.card+(k+1) by omega]
      exact step
    have sum := Finset.sum_le_sum per
    rw [sum_const,nsmul_eq_mul,←Nat.cast_sum] at sum
    have map := card_le_card_of_injOn (s:=allowed.sigma tail) (t:=prescribed records Q L)
      (fun a=>Fin.cons a.1 a.2) (fun a ha=>prepend records Q L a.1 (mem_sigma.mp ha).1 a.2 (mem_sigma.mp ha).2) (by
        rintro ⟨x,f⟩ hx ⟨y,g⟩ hy eq
        have hxy : x=y := by simpa using congrFun eq 0
        have hfg : f=g := funext (fun i=>by simpa using congrFun eq i.succ)
        subst y; subst g; rfl)
    rw [card_sigma] at map
    have low := next_count records Q (L 0) live load
    rw [size] at low
    have qpow := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_add_right Q.card (k+1))) bp
    have qle : (Q.card:ℝ)≤(Q.card+(k+1):ℕ) := by exact_mod_cast Nat.le_add_right Q.card (k+1)
    have abundant : M≤allowed.card := by linarith only [step,low,qpow,qle]
    rw [pow_succ,mul_comm]
    exact (mul_le_mul_of_nonneg_right abundant (pow_nonneg mp _)).trans (sum.trans (Nat.cast_le.mpr map))

/-- Count injective placements off the old ground and in each prescribed
alphabet. The lower bound retains its leading coefficient even when different
positions are restricted to disjoint parts. -/
theorem prescribed_bound {P : Type*} [DecidableEq P] [Fintype P] (records : Finset (Finset V)) (Q : Finset V) (alphabet : P→Finset V)
    {n : ℕ} (size : ∀i,(alphabet i).card=n) (live : Survives records Q) {b M : ℝ} (bp : 0≤b)
    (mp : 0≤M) (load : ∀ S,extensionLoad records S≤b)
    (step : M≤n-(Q.card+Fintype.card P:ℕ)-(2:ℝ)^(Q.card+Fintype.card P)*b) :
    M^(Fintype.card P)≤(prescribed records Q alphabet).card := by
  let a := Fintype.equivFin P
  have count := ordered_parts_fin records bp mp load (Fintype.card P) Q (fun i=>alphabet (a.symm i))
    (fun i=>size _) live step
  apply count.trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun f i=>f (a i)) ?_ ?_))
  · intro f hf
    obtain ⟨alph,inj,off,good⟩ := mem_prescribed.mp hf
    have eq : univ.image (fun i=>f (a i))=univ.image f := by ext x; simp [a.surjective.exists]
    exact mem_prescribed.mpr ⟨(fun i=>by simpa using alph (a i)),inj.comp a.injective,fun i=>off _,eq ▸ good⟩
  · intro f hf g hg eq
    exact funext fun j=>by simpa using congrFun eq (a.symm j)

end DesignThresholds.Bulk.Extension
