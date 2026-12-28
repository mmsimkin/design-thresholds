module

public import DesignThresholds.StockPlacement
public import DesignThresholds.TypeResidual

@[expose] public section

/-! Unsigned loads of a stock with fixed complementary labels. The mixed
type bounds follow from genuine line capacities on the current type. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {ι V : Type} [Fintype ι] [Fintype V] [Nonempty V] {I : Finset ι}

omit [Nonempty V] [Fintype ι] in
theorem stock_fiber (L : Stock I V) (S : Finset I) (w : I→V) :
    (Peaks.restrictions univ (fun t => (L.shape t).vertex) S w).card=
      ∑ u∈univ.filter (fun v : I→V => Peaks.agrees S v w),L.load u := by
  let key (t : L.Tag × Finset I) := (L.shape t.1).vertex t.2
  let domain : Finset (L.Tag × Finset I) := univ×ˢuniv
  let target := univ.filter (fun v : I→V => Peaks.agrees S v w)
  have eq (u : I→V) : (domain.filter (fun t => key t=u)).card=L.load u := by
    rw [card_filter]
    unfold domain
    rw [sum_product_right]
    simp only [Stock.load,card_filter,key]
  have gather := sum_card_fiberwise_eq_card_filter domain target key
  simp_rw [eq] at gather
  apply Eq.trans _ gather.symm
  congr 1
  ext t
  simp [Peaks.restrictions,domain,target,key]

set_option maxHeartbeats 750000 in
theorem choose_extensions (L : Stock I V) (C : (I→V)→ℕ) (B pad : ℕ) (line : lineBound C B)
    (bound : ∀ w,L.load w≤C w+pad) :
    ∃ exts : L.Tag→(Iᶜ : Finset ι)→V,∀ (J : Finset ι), J.card=I.card → J≠I → ∀ w : ι→V,
      project J (unsigned L exts) (fun i => w i)≤
        2^Fintype.card ι * 2^I.card*(B+pad)+2^I.card := by
  let types := {J : Finset ι // J.card=I.card ∧ J≠I}
  let row (t : L.Tag) := (L.shape t).vertex
  have line' (i : I) (w : I→V) := line_increase C line pad i w
  let domain : Finset (L.Tag × Finset I) := univ×ˢuniv
  let source (t : L.Tag × Finset I) := row t.1 t.2
  have limited (i : I) (w : I→V) : (domain.filter (fun t => Peaks.agrees ({i}ᶜ) (source t) w)).card≤(B+pad)*Fintype.card V := by
    change (Peaks.restrictions univ row ({i}ᶜ) w).card≤_
    apply (stock_fiber L _ w).le.trans ((sum_le_sum (fun v _ => bound v)).trans ?_)
    convert line' i w using 1
    congr 1
    ext v;simp [Peaks.agrees]
  have bounds (j : types) (w : I→V) : (Peaks.restrictions univ row (inside I j.val) w).card≤
      (B+pad)*Fintype.card V^(inside Iᶜ j.val).card := by
    let S := (inside I j.val)ᶜ
    have nonempty : S.Nonempty := by
      obtain ⟨i,_,hi⟩ := Finset.not_subset.mp (inside_proper j.property.1.symm (Ne.symm j.property.2))
      exact ⟨i,mem_compl.mpr hi⟩
    have h := Peaks.token_fiber domain source (B+pad) (fun i v => by
      convert limited i v using 1
      congr 1
      ext t;simp [Peaks.agrees]) S nonempty w
    have n := split_size I j.val
    have diff : S.card=(inside Iᶜ j.val).card := by
      rw [card_compl,Fintype.card_coe];rw [j.property.1] at n;omega
    rw [diff] at h
    convert h using 1
    congr 1
    ext t;simp [Peaks.restrictions,S,domain,source,row,Peaks.agrees]
  obtain ⟨exts,works⟩ := Peaks.spread univ row (fun j : types => inside I j.val)
    (fun j : types => inside Iᶜ j.val) (B+pad) bounds
  have count : Fintype.card types≤2^Fintype.card ι :=
    (Fintype.card_subtype_le _).trans_eq Fintype.card_finset
  refine ⟨exts,?_⟩
  intro J rank ne w
  let j : types := ⟨J,rank,ne⟩
  have h := works j (fun i => w i) (fun i => w i)
  rw [unsigned,project_place]
  have eq : (∑ t : L.Tag,∑ S : Finset I,if Peaks.agrees (inside I J) (row t S) (fun i => w i) ∧
      Peaks.agrees (inside Iᶜ J) (exts t) (fun i => w i) then 1 else 0)=
      Peaks.mixedLoad univ row exts (inside I J) (inside Iᶜ J) (fun i => w i) (fun i => w i) := by
    simp only [Peaks.mixedLoad,Peaks.restrictions,filter_filter,card_filter,sum_product]
  apply (eq.le.trans h).trans
  simp only [Fintype.card_finset,Fintype.card_coe]
  gcongr

end DesignThresholds.PartiteList
