module

public import DesignThresholds.BulkExtensions
public import RefinedAbsorption.Boost

@[expose] public section

/-! Clean (q+r)-vertex gadgets for weighted ordinary bulk packing.
Forbidden physical q-blocks are excluded on every q-subset of the gadget. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk.Fractional

private theorem star_le {n a : ℕ} (I : Finset (Fin n)) (sz : I.card ≤ a) :
    (star (ordinary n a) I).card ≤ n^(a-I.card) := by
  rw [card_ordinary_star I sz]
  exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)

/-- Rank-r degree control on forbidden q-blocks bounds every lower star with
the corresponding extra power of n. -/
theorem lower_forbidden_degree {n q r : ℕ} (rq : r ≤ q) (Z : Finset (Finset (Fin n)))
    (rank : Z ⊆ ordinary n q) {δ : ℝ} (dp : 0 ≤ δ)
    (degreeCap : ∀ e ∈ ordinary n r,(degree Z e:ℝ) ≤ δ*(n:ℝ)^(q-r))
    (I : Finset (Fin n)) (sz : I.card ≤ r) :
    (degree Z I:ℝ) ≤ δ*(n:ℝ)^(q-I.card) := by
  classical
  let rows := star (ordinary n r) I
  have sub : star Z I ⊆ rows.biUnion (star Z) := by
    intro t ht
    obtain ⟨zt,it⟩ := Finset.mem_filter.mp ht
    have hq := mem_ordinary.mp (rank zt)
    obtain ⟨e,ie,et,er⟩ := Finset.exists_subsuperset_card_eq it sz (hq ▸ rq)
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨mem_ordinary.mpr er,ie⟩,Finset.mem_filter.mpr ⟨zt,et⟩⟩
  have b := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  change ((star Z I).card:ℝ) ≤ _
  calc _ ≤ ∑ e ∈ rows, (degree Z e:ℝ) := by exact_mod_cast b
       _ ≤ ∑ _e ∈ rows,δ*(n:ℝ)^(q-r) := Finset.sum_le_sum (fun e he => degreeCap e (Finset.mem_filter.mp he).1)
       _ = (rows.card:ℝ)*(δ*(n:ℝ)^(q-r)) := by simp
       _ ≤ (n:ℝ)^(r-I.card)*(δ*(n:ℝ)^(q-r)) := mul_le_mul_of_nonneg_right (by exact_mod_cast star_le I sz) (by positivity)
       _ = _ := by rw [mul_left_comm,← pow_add,show r-I.card+(q-r)=q-I.card by omega]

def containing {n : ℕ} (a : ℕ) (Z : Finset (Finset (Fin n))) := (ordinary n a).filter (fun W => ∃ t ∈ Z, t⊆W)

/-- At most 2^r δ n^q (q+r)-sets through a prescribed root contain even
one prohibited q-block. The q-block need not contain that root. -/
theorem lifted_forbidden_degree {n q r : ℕ} (rq : r ≤ q) (Z : Finset (Finset (Fin n)))
    (rank : Z ⊆ ordinary n q) {δ : ℝ} (dp : 0 ≤ δ)
    (degreeCap : ∀ e ∈ ordinary n r,(degree Z e:ℝ) ≤ δ*(n:ℝ)^(q-r))
    {e : Finset (Fin n)} (er : e.card=r) :
    (degree (containing (q+r) Z) e:ℝ) ≤ (2:ℝ)^r*δ*(n:ℝ)^q := by
  classical
  let exactOverlap (I : Finset (Fin n)) := Z.filter (fun t => t∩e=I)
  let hosts (t : Finset (Fin n)) := star (ordinary n (q+r)) (t∪e)
  have sub : star (containing (q+r) Z) e ⊆ e.powerset.biUnion (fun I => (exactOverlap I).biUnion hosts) := by
    intro W hW
    obtain ⟨h,ew⟩ := Finset.mem_filter.mp hW
    obtain ⟨sz,t,tz,tw⟩ := Finset.mem_filter.mp h
    exact Finset.mem_biUnion.mpr ⟨t∩e,Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨tz,rfl⟩,Finset.mem_filter.mpr ⟨sz,Finset.union_subset tw ew⟩⟩⟩
  have per (I : Finset (Fin n)) (ii : I ∈ e.powerset) :
      (((exactOverlap I).biUnion hosts).card:ℝ) ≤ δ*(n:ℝ)^q := by
    have ir := (Finset.card_le_card (Finset.mem_powerset.mp ii)).trans_eq er
    have subStar : exactOverlap I ⊆ star Z I := by
      intro t ht
      obtain ⟨zt,eq⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨zt,eq ▸ Finset.inter_subset_left⟩
    have many := (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card subStar)).trans
      (lower_forbidden_degree rq Z rank dp degreeCap I ir)
    have each (t) (ht : t ∈ exactOverlap I) : ((hosts t).card:ℝ) ≤ (n:ℝ)^I.card := by
      obtain ⟨tz,ov⟩ := Finset.mem_filter.mp ht
      have eq := Finset.card_union_add_card_inter t e
      rw [ov,er,mem_ordinary.mp (rank tz)] at eq
      have b := star_le (t∪e) (show (t∪e).card ≤ q+r by omega)
      rw [show q+r-(t∪e).card=I.card by omega] at b
      exact_mod_cast b
    calc _ ≤ ∑ t ∈ exactOverlap I,((hosts t).card:ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := exactOverlap I) (t := hosts))
         _ ≤ ∑ _t ∈ exactOverlap I,(n:ℝ)^I.card := Finset.sum_le_sum each
         _ = (exactOverlap I).card*(n:ℝ)^I.card := by simp
         _ ≤ (δ*(n:ℝ)^(q-I.card))*(n:ℝ)^I.card := mul_le_mul_of_nonneg_right many (by positivity)
         _ = _ := by rw [mul_assoc,← pow_add,show q-I.card+I.card=q by omega]
  have c := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  change ((star (containing (q+r) Z) e).card:ℝ) ≤ _
  calc _ ≤ ∑ I ∈ e.powerset, (((exactOverlap I).biUnion hosts).card:ℝ) := by exact_mod_cast c
       _ ≤ ∑ _I ∈ e.powerset,δ*(n:ℝ)^q := Finset.sum_le_sum per
       _ = _ := by simp [er,mul_assoc]


def residual {V : Type*} [DecidableEq V] (m : Finset V → ℕ) (Y : Finset (Finset V)) (e : Finset V) :=
  m e - if e ∈ Y then 1 else 0

def faces {n : ℕ} (r : ℕ) (m : Finset (Fin n) → ℕ) (Y : Finset (Finset (Fin n))) :=
  (ordinary n r).filter (fun f => 0 < residual m Y f)

def blocks {n : ℕ} (q r : ℕ) (m : Finset (Fin n) → ℕ) (Y Z : Finset (Finset (Fin n))) :=
  ((ordinary n q) \ Z).filter (fun t => t.powersetCard r ⊆ faces r m Y)

def gadgets {n : ℕ} (q r : ℕ) (O : Set (Finset (Fin n))) (m : Finset (Fin n) → ℕ)
    (lam : ℕ) (Y Z : Finset (Finset (Fin n))) (e : Finset (Fin n)) :=
  (Extension.strongBlocks (q+r) r e O m lam Y (containing (q+r) Z)).image (fun B => B \ e)

theorem gadget_card {n q r lam : ℕ} {O : Set (Finset (Fin n))} {m : Finset (Fin n) → ℕ}
    {Y Z : Finset (Finset (Fin n))} (e : Finset (Fin n)) :
    (gadgets q r O m lam Y Z e).card =
      (Extension.strongBlocks (q+r) r e O m lam Y (containing (q+r) Z)).card := by
  apply Finset.card_image_of_injOn
  intro S hs T ht eq
  have hs' : S ∈ Extension.strongBlocks (q+r) r e O m lam Y (containing (q+r) Z) := hs
  have ht' : T ∈ Extension.strongBlocks (q+r) r e O m lam Y (containing (q+r) Z) := ht
  have sub := (Finset.mem_filter.mp hs').2.1
  have sub' := (Finset.mem_filter.mp ht').2.1
  change S \ e=T \ e at eq
  exact (Finset.union_sdiff_of_subset sub).symm.trans ((congrArg (e ∪ ·) eq).trans (Finset.union_sdiff_of_subset sub'))

theorem gadget_geometry {n q r lam : ℕ} {O : Set (Finset (Fin n))} {m : Finset (Fin n) → ℕ}
    {Y Z : Finset (Finset (Fin n))} (lp : 0 < lam) {e W : Finset (Fin n)} (live : e ∈ faces r m Y)
    (w : W ∈ gadgets q r O m lam Y Z e) :
    W ∈ (Finset.univ \ e).powersetCard q ∧ (e∪W).powersetCard q ⊆ blocks q r m Y Z := by
  classical
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp w
  obtain ⟨bq,eb,clean,actual⟩ := Finset.mem_filter.mp hB
  obtain ⟨er,pos⟩ := Finset.mem_filter.mp live
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl,?_⟩,?_⟩
  · rw [Finset.card_sdiff_of_subset eb,mem_ordinary.mp bq,mem_ordinary.mp er]; omega
  · rw [Finset.union_sdiff_of_subset eb]
    intro Q hQ
    obtain ⟨qb,qc⟩ := Finset.mem_powersetCard.mp hQ
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_ordinary.mpr qc,fun z =>
      clean (Finset.mem_filter.mpr ⟨bq,Q,z,qb⟩)⟩,?_⟩
    intro f hf
    obtain ⟨fq,fc⟩ := Finset.mem_powersetCard.mp hf
    refine Finset.mem_filter.mpr ⟨mem_ordinary.mpr fc,?_⟩
    rcases actual f (Finset.mem_powersetCard.mpr ⟨fq.trans qb,fc⟩) with fe | ⟨_,full,off⟩
    · exact fe ▸ pos
    · simpa [residual,off,full] using lp

/-- Uniformly in every positive-demand root, a fixed fraction of the full
physical gadget pool remains after excluding every forbidden q-subblock. -/
theorem gadget_density {q r : ℕ} (rq : r ≤ q) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
    ∀ (lam : ℕ) (O : Set (Finset (Fin n))) (m : Finset (Fin n) → ℕ) (Y Z : Finset (Finset (Fin n))),
    Robust.Instance (ordinary n) {Finset.univ} q r lam n δ O m Z →
    Y ⊆ ordinary n r → (∀ I ∈ ordinary n (r-1), (degree Y I:ℝ) ≤ δ*n) →
    ∀ e ∈ faces r m Y, (n:ℝ)^q/(2*q.factorial) ≤ (gadgets q r O m lam Y Z e).card := by
  obtain ⟨d,dp,N,run⟩ := Extension.uniform_strong_blocks (q := q+r) (r := r) (by omega) (show 0 < (1/2:ℝ) by norm_num)
  refine ⟨d/(2:ℝ)^r,by positivity,N,?_⟩
  intro n hn δ hδ small lam O m Y Z data yr sparse e he
  let δ' := (2:ℝ)^r*δ
  have inc : δ ≤ δ' := le_mul_of_one_le_left hδ (one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 2))
  have mono := mul_le_mul_of_nonneg_right inc (Nat.cast_nonneg n (α := ℝ))
  have data' : Robust.Instance (ordinary n) {Finset.univ} (q+r) r lam n δ' O m (containing (q+r) Z) := by
    refine ⟨data.empty_good,data.legal,data.downward,fun I hi sz L hL => (data.extensions I hi sz L hL).trans mono,
      data.bounded,data.supported,fun I hi => (data.sparse I hi).trans mono,Finset.filter_subset ..,?_⟩
    intro f hf
    simpa only [δ',Nat.add_sub_cancel] using lifted_forbidden_degree rq Z data.forbidden hδ data.forbidden_degree (mem_ordinary.mp hf)
  obtain ⟨er,pos⟩ := Finset.mem_filter.mp he
  have mp : m e ≠ 0 := fun z => by simp [residual,z] at pos
  have out := run n hn δ' (hδ.trans inc)
    (by dsimp [δ']; simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < (2:ℝ)^r)).mp small)
    lam O m Y _ data' yr (fun I hi => (sparse I hi).trans mono) e er (data.supported e mp).2
  rw [gadget_card]
  rw [Nat.add_sub_cancel] at out
  convert out using 1; ring

end DesignThresholds.Bulk.Fractional
