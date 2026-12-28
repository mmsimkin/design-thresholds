module

public import DesignThresholds.PairDegrees
public import DesignThresholds.SharedLinkLists

@[expose] public section

/-! Original-face accounting for one physical move. A type containing a
processed coordinate is unavailable there. An unprocessed type acquires any
all-original occurrence only when its moving coordinate is first visited. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V F : Type*} [Fintype ι] [Fintype V] [Fintype F]

def physicalPair (S : Finset ι) (i : ι) (p : V→V) (L : V→(Other i→V⊕F)→ℕ) :=
  pairList i (stageLabel S i) (stageParent p) (fun j => stageEmbedding S j.val) L

theorem original_embedded (S : Finset ι) (i : ι) (T : Finset (Other i))
    (L : V → (Other i → V⊕F)→ℕ) (v : ι→V) (a : V) :
    embeddedLoad i (fun j => stageEmbedding S j.val) L T (fun j => .inl (v j.val.val)) a =
    if Disjoint S (offType i T) then project T (L a) (fun j => .inl (v j.val.val)) else 0 := by
  unfold embeddedLoad
  by_cases clean : Disjoint S (offType i T)
  · rw [ite_eq_left clean]
    have eq : (fun j : T => (Sum.inl (v j.val.val):StageAlphabet V F)) =
        mapTuple (fun j : Other i => (stageEmbedding S j.val : V⊕F → _)) T (fun j => .inl (v j.val.val)) := by
      funext j
      have outside : j.val.val ∉ S := fun h => disjoint_left.mp clean h (mem_map.mpr ⟨j.val,j.property,rfl⟩)
      simp [stageEmbedding,stageLabel,mapTuple,outside]
    rw [eq,embed_degree]
  · rw [ite_eq_right clean]
    apply embed_miss (fun j : Other i => stageEmbedding S j.val)
    rintro ⟨u,eq⟩
    obtain ⟨k,ks,kt⟩ := not_disjoint_iff.mp clean
    obtain ⟨w,hw,rfl⟩ := mem_map.mp kt
    change w.val ∈ S at ks
    have h := congrFun eq ⟨w,hw⟩
    rcases hv : u ⟨w,hw⟩ with _ | _ <;> simp [mapTuple,stageEmbedding,stageLabel,hv,ks] at h

theorem physical_original (s : ℕ) (S : Finset ι) (i : ι) (out : i ∉ S) (p : V→V)
    (C : Rows ι V ℕ) (L : V→(Other i→V⊕F)→ℕ) {R H : ℝ}
    (valid : ∀ a, SparseList s (linkRows i a (pushRows (maskFold S p) C)) (L a) R H)
    (T : Finset ι) (large : s+1 ≤ T.card) (v : ι→V) :
    project T (physicalPair S i p L) (fun j => .inl (v j.val)) ≤
      if T.card=s+1 ∧ i∈T ∧ Disjoint S T then C T (fun j => v j.val) else 0 := by
  letI : DecidableEq (StageAlphabet V F) := Classical.decEq _
  let E (j : Other i) := stageEmbedding (F := F) S j.val (V := V)
  by_cases hit : i∈T
  · obtain ⟨U,rfl⟩ : ∃ U,T=upType i U := ⟨downType i T,(up_down hit).symm⟩
    let u (j : U) : StageAlphabet V F := .inl (v j.val.val)
    have eq : (fun j : upType i U => (Sum.inl (v j.val) : StageAlphabet V F)) =
        (upEquiv i U).symm (.inl (v i),u) := by apply (upEquiv i U).injective;rw [Equiv.apply_symm_apply];rfl
    rw [physicalPair,eq,on_pair]
    let load := embeddedLoad i E L U u
    have one : fiberSum (stageLabel (F := F) S i) load (.inl (v i)) = load (v i) := by
      simpa [stageLabel,out] using fiber_image (Function.Embedding.inl : V ↪ StageAlphabet V F) Function.Embedding.inl.injective load (v i)
    have none : fiberSum (stageParent (F := F) p ∘ stageLabel S i) load (.inl (v i)) = 0 := by
      apply fiber_miss
      rintro ⟨a,eq⟩;simp [stageLabel,out,stageParent] at eq
    change fiberSum _ load _ + fiberSum _ load _ ≤ _
    rw [one,none,add_zero]
    change embeddedLoad _ _ _ _ _ _ ≤ _
    rw [original_embedded]
    have disj : Disjoint S (upType i U) ↔ Disjoint S (offType i U) := by simp [upType,offType,Finset.disjoint_insert_right,out]
    by_cases good : Disjoint S (offType i U)
    · rw [ite_eq_left good]
      by_cases rank : U.card=s
      · rw [ite_eq_left ⟨(up_card i U).trans (congrArg (·+1) rank),hit,disj.mpr good⟩,←push_untouched (maskFold S p) C (upType i U) (fun j hj => by
          have outside : j ∉ S := fun h => disjoint_left.mp (disj.mpr good) h hj
          simp [maskFold,outside]) (fun j => v j.val)]
        have original := (valid (v i)).old_bound U rank (fun j => v j.val.val)
        unfold linkRows at original
        convert original using 1
        congr 1
        apply (upEquiv i U).injective
        rw [Equiv.apply_symm_apply];rfl
      · have greater : s<U.card := by rw [up_card] at large;omega
        rw [(valid (v i)).old_zero U greater]
        exact Nat.zero_le _
    · simp only [ite_eq_right good];exact Nat.zero_le _
  · obtain ⟨U,rfl⟩ : ∃ U,T=offType i U := ⟨downType i T,(off_down hit).symm⟩
    simp only [physicalPair,off_pair]
    have gt : s<U.card := by simpa [offType] using large
    have every (a : V) : embeddedLoad i E L U (offAssign i U (fun j => .inl (v j.val))) a = 0 := by
      change embeddedLoad i E L U (fun j => .inl (v j.val.val)) a = 0
      rw [original_embedded]
      split_ifs
      · exact (valid a).old_zero U gt _
      · rfl
    change 2 * (∑ a, embeddedLoad i E L U _ a) ≤ _
    simp only [every,sum_const_zero,mul_zero,Nat.zero_le]

end DesignThresholds.PartiteList
