module

public import DesignThresholds.DependentPast
public import DesignThresholds.PartitePivotSample

@[expose] public section

/-! At a fixed revealed value, all positive-weight outcomes have the same
old losses. An unassigned lower-rank auxiliary bit is unusable in any cover. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Precover Bernoulli
open scoped Classical
variable {V V' Ω : Type*} [DecidableEq V] [DecidableEq V']

theorem link_star (ι : Finset V' ↪ Finset V) {Q' : Finset (Finset V')} {Q R P : Finset (Finset V)}
    {f : Finset V'} {e : Finset V} (parent : P⊆Q) (same : (star Q' f).map ι=star Q e) :
    degree (link ι Q' R P) f+degree (P∩R) e=degree P e := by
  have eq : (star (link ι Q' R P) f).map ι=star P e\R := by
    ext t
    constructor
    · intro hit
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hit
      obtain ⟨ok,sub⟩ := mem_filter.mp hb
      obtain ⟨dom,avail,fresh⟩ := mem_filter.mp ok
      have through := mem_filter.mp (same ▸ (mem_map_of_mem ι (mem_filter.mpr ⟨dom,sub⟩) : ι b∈(star Q' f).map ι))
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨avail,through.2⟩,fresh⟩
    · intro hit
      obtain ⟨base,fresh⟩ := mem_sdiff.mp hit
      obtain ⟨avail,sub⟩ := mem_filter.mp base
      have physical : t∈(star Q' f).map ι := by rw [same];exact mem_filter.mpr ⟨parent avail,sub⟩
      obtain ⟨b,inside,rfl⟩ := mem_map.mp physical
      obtain ⟨dom,part⟩ := mem_filter.mp inside
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨dom,avail,fresh⟩,part⟩,rfl⟩
  have old : star (P∩R) e=star P e∩R := by
    ext t;simp only [star,mem_filter,mem_inter];tauto
  change (star (link ι Q' R P) f).card+(star (P∩R) e).card=(star P e).card
  rw [←card_map ι,eq,old,card_sdiff_add_card_inter]

theorem past_degree (Q pivots past : Finset (Finset V)) (sub : past⊆pivots) (P value : Finset (Finset V))
    (inside : P⊆Q) (eq : P∩revealed Q past=value) {e : Finset V} (clean : ∀S∈past,¬S⊆e) :
    degree value e≤(P∩lostList Q pivots e).card := by
  rw [←eq]
  apply card_le_card
  intro t hit
  obtain ⟨old,part⟩ := mem_filter.mp hit
  obtain ⟨avail,reveal⟩ := mem_inter.mp old
  obtain ⟨_,S,hs,st⟩ := mem_filter.mp reveal
  exact mem_inter.mpr ⟨avail,mem_filter.mpr ⟨mem_filter.mpr ⟨inside avail,part⟩,S,sub hs,st,clean S hs⟩⟩

/-- Transfer from the complete lower-rank auxiliary sample to the single
physical first-pivot pool. This also applies when the main sample contains
already exposed bits whose negative or positive values are fixed. -/
private theorem assigned_probability_on_pool (ι : Finset V' ↪ Finset V)
    (Q' B Z F : Finset (Finset V')) (P R : Finset (Finset V)) (m : Finset V'→ℕ)
    (assigned : B⊆Q') (outside : ∀t∈Q',t∉B → t∈Z ∨ ∃e∈F,e⊆t ∧ m e=0)
    (batch : Finset (Finset V)→Prop)
    (transfer : ∀Y⊆B\Z,(∀e∈F,degree Y e=m e) → batch (Y.map ι))
    {p₀ p : ℝ} (pn : 0≤p₀) (inc : p₀≤p) (p1 : p≤1) :
    prob (B.map ι) p (fun H=>¬∃Y⊆(P∩B.map ι)∪H,batch Y)≤
      prob Q' p₀ (fun K=>¬Robust.Decomposes F Z m ((link ι Q' R P)∪K)) := by
  rw [prob_not,prob_not]
  apply sub_le_sub_left
  apply (prob_mono_param Q' pn inc p1 (A:=fun K=>Robust.Decomposes F Z m ((link ι Q' R P)∪K))
    (fun _ _ sub ⟨Y,allowed,cov⟩=>⟨Y,allowed.trans (fun _ ht=>mem_sdiff.mpr ⟨union_subset_union_right sub (mem_sdiff.mp ht).1,(mem_sdiff.mp ht).2⟩),cov⟩)).trans
  rw [prob_map,←prob_inter Q' B assigned]
  apply prob_mono_event (pn.trans inc) p1
  intro H sub ok
  obtain ⟨Y,allowed,degs⟩ := ok
  have legal : Y⊆Q'\Z := allowed.trans (fun _ ht=>mem_sdiff.mpr ⟨union_subset (filter_subset ..) sub (mem_sdiff.mp ht).1,(mem_sdiff.mp ht).2⟩)
  have ours := solution_assigned F m legal degs outside
  have physical := transfer Y (fun _ hit=>mem_sdiff.mpr ⟨ours hit,(mem_sdiff.mp (legal hit)).2⟩) degs
  refine ⟨Y.map ι,?_,physical⟩
  intro t hit
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hit
  rcases mem_union.mp (mem_sdiff.mp (allowed hb)).1 with main|aux
  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_filter.mp main).2.1,mem_map_of_mem _ (ours hb)⟩)
  · exact mem_union_right _ (mem_map_of_mem _ (mem_inter.mpr ⟨aux,ours hb⟩))


theorem assigned_probability (ι : Finset V' ↪ Finset V)
    (Q' B Z F : Finset (Finset V')) (domain P R : Finset (Finset V)) (m : Finset V'→ℕ)
    (assigned : B⊆Q') (physical : B.map ι⊆domain) (outside : ∀t∈Q',t∉B → t∈Z ∨ ∃e∈F,e⊆t ∧ m e=0)
    (batch : Finset (Finset V)→Prop)
    (transfer : ∀Y⊆B\Z,(∀e∈F,degree Y e=m e) → batch (Y.map ι))
    {p₀ p : ℝ} (pn : 0≤p₀) (inc : p₀≤p) (p1 : p≤1) :
    prob domain p (fun H=>¬∃Y⊆(P∩domain)∪H,batch Y)≤
      prob Q' p₀ (fun K=>¬Robust.Decomposes F Z m ((link ι Q' R P)∪K)) := by
  have bound := assigned_probability_on_pool ι Q' B Z F P R m assigned outside batch transfer pn inc p1
  apply le_trans _ bound
  rw [←prob_inter domain (B.map ι) physical]
  apply prob_mono_event (pn.trans inc) p1
  intro H _ no yes
  obtain ⟨Y,sub,work⟩ := yes
  exact no ⟨Y,sub.trans (union_subset_union (inter_subset_inter_left physical) inter_subset_left),work⟩

end DesignThresholds.Dependent
