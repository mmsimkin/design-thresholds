module

public import DesignThresholds.DependentReadiness
public import DesignThresholds.DependentAuxCap

@[expose] public section

/-! Pullback of the untouched physical sample and counts of its permitted
repair blocks after all exclusions. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Draw Bulk.Product
open scoped Classical
variable {X E G F : Type*} [Fintype E] [DecidableEq E] [DecidableEq G] [DecidableEq F]

def restrictMain (row : E ↪ G) (D P : Finset G) : Finset E := univ.filter fun i=>row i∈P∩D

theorem restricted_upper {w : X→ℝ} {T : Finset X} (nn : ∀x∈T,0≤w x) (row : E ↪ G) {D : Finset G} {P : X→Finset G}
    {p : ℝ} (pp : 0≤p) (upper : Upper w T P D p) : Upper w T (fun x=>restrictMain row D (P x)) univ p := by
  intro J _
  by_cases sub : J.map row⊆D
  · have eq (x) : J⊆restrictMain row D (P x) ↔ J.map row⊆P x := by
      simp only [restrictMain,subset_iff,mem_map,mem_filter,mem_univ,true_and,mem_inter]
      grind [mem_map_of_mem]
    convert upper (J.map row) sub using 1
    · congr 1;ext x;simp [eq]
    · rw [card_map]
  · have no (x) : ¬J⊆restrictMain row D (P x) := by
      intro yes
      apply sub
      rintro a ha
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      exact (mem_inter.mp (mem_filter.mp (yes hi)).2).2
    simp only [no,filter_false,mass,sum_empty]
    exact mul_nonneg (sum_nonneg nn) (pow_nonneg pp _)

def usable (row : E ↪ G) (bd : E→Finset F) (eligible : E→Prop) (f : F) :=
  (univ.filter fun i=>eligible i ∧ f∈bd i).map row

def blocked (row : E ↪ G) (bd : E→Finset F) (eligible : E→Prop) (slots : F→Finset G) (A : Finset E) (f : F) :=
  (slots f\usable row bd eligible f)∪(slots f∩A.map row)
theorem survivor_count (row : E ↪ G) (bd : E→Finset F) (eligible : E→Prop) (slots : F→Finset G)
    (A : Finset E) (D P : Finset G) (f : F) (sub : slots f⊆D) :
    ((P∩slots f)\blocked row bd eligible slots A f).card≤
      (hits bd (((restrictMain row D P)\A).filter eligible) f).card := by
  rw [←card_map (f:=row) (s:=hits bd _ f)]
  apply card_le_card
  intro e he
  obtain ⟨both,no⟩ := mem_sdiff.mp he
  have live := (mem_inter.mp both).2
  have inOld : e∈usable row bd eligible f := by
    by_contra off
    exact no (mem_union_left _ (mem_sdiff.mpr ⟨live,off⟩))
  obtain ⟨i,hi,rfl⟩ := mem_map.mp inOld
  have out : i∉A := fun ha=>no (mem_union_right _ (mem_inter.mpr ⟨live,mem_map_of_mem _ ha⟩))
  exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨(mem_inter.mp both).1,sub live⟩⟩,out⟩,(mem_filter.mp hi).2.1⟩,(mem_filter.mp hi).2.2⟩,rfl⟩

theorem blocked_count (row : E ↪ G) (bd : E→Finset F) (eligible : E→Prop) (slots : F→Finset G)
    (A : Finset E) (f : F) (correct : ∀i,row i∈slots f → f∈bd i) :
    (blocked row bd eligible slots A f).card≤(slots f\usable row bd eligible f).card+(Product.star bd f∩A).card := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  rw [←card_map (f:=row) (s:=Product.star bd f∩A)]
  apply card_le_card
  intro e he
  obtain ⟨yes,mapped⟩ := mem_inter.mp he
  obtain ⟨i,hi,rfl⟩ := mem_map.mp mapped
  exact mem_map_of_mem _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,correct i yes⟩,hi⟩)

theorem physical_scarcity {Al : E→Type*} [∀i,Fintype (Al i)] (W : ActionWeights Al)
    {w : X→ℝ} {T : Finset X} (nn : ∀x∈T,0≤w x) (P : X→Finset G) (ground : Finset G)
    (row : E ↪ G) (bd : E→Finset F) (eligible : E→Prop) (targets : Finset F) (slots : F→Finset G)
    (sub : ∀f∈targets,slots f⊆ground) (correct : ∀f∈targets,∀i,row i∈slots f → f∈bd i)
    {n s : ℕ} (np : 1≤n) {θ a K B : ℝ} (tp : 0<θ) (ap : 0≤a) (kp : 0<K)
    (upper : Upper w T P ground (K*Real.log n/(n:ℝ)^s))
    (minDeg : ∀x∈T,0<w x → ∀f∈targets,2*θ*Real.log n≤((P x∩slots f).card:ℝ))
    (missing : ∀f∈targets,((slots f\usable row bd eligible f).card:ℝ)≤lossListCutoff θ a K/2*(n:ℝ)^s)
    (aux : ∀f∈targets,∑i∈Product.star bd f,W.aux i≤B*Real.log n)
    (room : mainCap B a*Real.log n≤lossListCutoff θ a K/2*(n:ℝ)^s) :
    jointMass w T W.law (fun x y=>∃f∈targets,((hits bd (((restrictMain row ground (P x))\ActionWeights.auxSample y).filter eligible) f).card:ℝ)≤θ*Real.log n)≤
      mass w T*(2*targets.card*(n:ℝ)^(-a)) := by
  let cut := lossListCutoff θ a K
  let miss (y : ∀i,Outcome (Al i)) := blocked row bd eligible slots (ActionWeights.auxSample y)
  have listSub (y f) (hf : f∈targets) : miss y f⊆ground :=
    union_subset (sdiff_subset.trans (sub f hf)) (inter_subset_left.trans (sub f hf))
  have bound := available_degree W.law P ground targets slots miss np tp ap kp nn upper minDeg listSub
  have capped := aux_degree_cap (R:=a) W.law (fun i=>auxTest (A:=Al i)) targets (Product.star bd) np
    (fun f hf=>(sum_congr rfl (fun i _=>aux_mass W i)).trans_le (aux f hf))
  have prob : prob W.law (fun y=>∃f∈targets,cut*(n:ℝ)^s<((miss y f).card:ℝ))≤targets.card*(n:ℝ)^(-a) := by
    apply (prob_le_of_imp W.law _ _ ?_).trans capped
    rintro y ⟨f,hf,large⟩
    refine ⟨f,hf,?_⟩
    rw [sampled_aux]
    by_contra! small
    have count := Nat.cast_le (α:=ℝ).mpr (blocked_count row bd eligible slots (ActionWeights.auxSample y) f (correct f hf))
    push_cast at count
    change cut*(n:ℝ)^s<((blocked row bd eligible slots (ActionWeights.auxSample y) f).card:ℝ) at large
    dsimp only [cut] at large
    linarith only [large,count,missing f hf,small,room]
  apply le_trans _ (bound.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl prob) (mass_nonneg nn)).trans_eq (by ring)))
  unfold jointMass
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (nn x hx)
  apply prob_le_of_imp
  rintro y ⟨f,hf,low⟩
  refine ⟨f,hf,?_⟩
  have count := Nat.cast_le (α:=ℝ).mpr (survivor_count row bd eligible slots (ActionWeights.auxSample y) ground (P x) f (sub f hf))
  dsimp only [miss]
  linarith only [count,low]

end DesignThresholds.Dependent
