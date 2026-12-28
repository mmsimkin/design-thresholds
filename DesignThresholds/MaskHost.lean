module

public import DesignThresholds.MaskRates
public import DesignThresholds.SwitchGround
public import DesignThresholds.Shared.GreedyDrift

@[expose] public section

/-! The physical rainbow host. Its vertices are the coloured full-demand
faces, and its edges are the allowed physical blocks with distinct colours. -/
noncomputable section
namespace DesignThresholds.Mask
open Finset
open scoped Classical
variable {E C : Type*} [DecidableEq E] [DecidableEq C]

omit [DecidableEq E] [DecidableEq C] in
theorem rainbow_iff (edges : Finset E) (palette : Finset C) (x : E→Outcome C)
    (eq : edges.card=palette.card) :
    rainbow edges palette x ↔
      (∀ i∈edges, ∃ c∈palette,x i=some (some c)) ∧ Set.InjOn x edges := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun i hi => ⟨_,(a ⟨i,hi⟩).property,ha ⟨i,hi⟩⟩,?_⟩
    intro i hi j hj same
    have k := (ha ⟨i,hi⟩).symm.trans (same.trans (ha ⟨j,hj⟩))
    exact congrArg Subtype.val (a.injective (Subtype.ext (Option.some.inj (Option.some.inj k))))
  · rintro ⟨inside,inj⟩
    choose col hc ok using inside
    let f (i : ↥edges) : ↥palette := ⟨col i i.property,hc i i.property⟩
    have one : Function.Injective f := by
      intro i j same
      apply Subtype.ext (inj i.property j.property _)
      exact (ok i i.property).trans ((congrArg (fun c : ↥palette => some (some c.val)) same).trans (ok j j.property).symm)
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨one,by simpa using eq⟩),
      fun i => ok i i.property⟩

/-- When the colour of e has been observed, the host test uses exactly
the remaining faces and exactly the remaining colours. -/
theorem erase_root [Fintype C] (edges : Finset E) {e : E} (he:e∈edges) (x : E→Outcome C)
    {col : C} (atRoot : x e=some (some col)) (sz : edges.card=Fintype.card C) :
    rainbow edges univ x ↔ rainbow (edges.erase e) (univ.erase col) x := by
  rw [rainbow_iff _ _ _ (by simpa using sz),rainbow_iff _ _ _ (by
    rw [card_erase_of_mem he,card_erase_of_mem (mem_univ col),card_univ,sz])]
  constructor
  · rintro ⟨inc,one⟩
    refine ⟨?_,one.mono (Finset.coe_subset.mpr (erase_subset ..))⟩
    intro i hi
    obtain ⟨c,_,hc⟩ := inc i (mem_erase.mp hi).2
    exact ⟨c,mem_erase.mpr ⟨fun eq => (mem_erase.mp hi).1 (one (mem_erase.mp hi).2 he
      (hc.trans (eq ▸ atRoot.symm))),mem_univ _⟩,hc⟩
  · rintro ⟨inc,one⟩
    have diff (i) (hi:i∈edges.erase e) : x i≠x e := by
      obtain ⟨c,hc,ok⟩ := inc i hi
      exact fun eq => (mem_erase.mp hc).1 (Option.some.inj (Option.some.inj (ok.symm.trans (eq.trans atRoot))))
    constructor
    · intro i hi
      by_cases ie : i=e
      · exact ⟨col,mem_univ _,ie ▸ atRoot⟩
      obtain ⟨c,_,ok⟩ := inc i (mem_erase.mpr ⟨ie,hi⟩)
      exact ⟨c,mem_univ _,ok⟩
    · intro i hi j hj eq
      by_cases ie : i=e <;> by_cases je : j=e
      · exact ie.trans je.symm
      · exact False.elim (diff j (mem_erase.mpr ⟨je,hj⟩) (ie ▸ eq.symm))
      · exact False.elim (diff i (mem_erase.mpr ⟨ie,hi⟩) (je ▸ eq))
      · exact one (mem_erase.mpr ⟨ie,hi⟩) (mem_erase.mpr ⟨je,hj⟩) eq

variable [Fintype C]

def ordinaryHost {n : ℕ} (q r : ℕ) (full forbidden : Finset (Finset (Fin n))) (x : Finset (Fin n)→Outcome C) :=
  (ordinary n q).filter (fun B => B∉forbidden ∧ B.powersetCard r⊆full ∧ rainbow (B.powersetCard r) univ x)

def vertices {n : ℕ} (full : Finset (Finset (Fin n))) (x : Finset (Fin n)→Outcome C) :=
  full.filter (fun f => ∃ c, x f=some (some c))

theorem rooted_host {n q r lam : ℕ} (O : Set (Finset (Fin n))) (m : Finset (Fin n)→ℕ)
    (Z : Finset (Finset (Fin n))) (x : Finset (Fin n)→Outcome C) {e : Finset (Fin n)}
    (good : e∈Switch.plus r O m lam) {col : C} (color : x e=some (some col)) (sized : q.choose r=Fintype.card C) :
    Shared.Greedy.through (powersetCard r) (ordinaryHost q r (Switch.plus r O m lam) Z x) e =
      tested (Bulk.Extension.strongBlocks q r e O m lam ∅ Z)
        (fun B => rainbow (otherFaces r e B) (univ.erase col)) x := by
  obtain ⟨er,root⟩ := mem_filter.mp good
  ext B
  constructor
  · intro ht
    obtain ⟨hb,eb⟩ := mem_filter.mp ht
    obtain ⟨legal,z,full,rain⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨legal,(mem_powersetCard.mp eb).1,z,?_⟩,
      (erase_root _ eb x color (by rw [card_powersetCard,mem_ordinary.mp legal,sized])).mp rain⟩
    intro f hf
    have yes := (mem_filter.mp (full hf)).2
    exact Or.inr ⟨yes.1,yes.2,notMem_empty _⟩
  · intro ht
    obtain ⟨hB,rain⟩ := mem_filter.mp ht
    obtain ⟨legal,sub,z,clean⟩ := mem_filter.mp hB
    have eb := mem_powersetCard.mpr ⟨sub,mem_ordinary.mp er⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨legal,z,?_,(erase_root _ eb x color
      (by rw [card_powersetCard,mem_ordinary.mp legal,sized])).mpr rain⟩,eb⟩
    intro f hf
    rcases clean f hf with eq|⟨fg,fm,_⟩
    · exact eq ▸ good
    exact mem_filter.mpr ⟨mem_ordinary.mpr (mem_powersetCard.mp hf).2,fg,fm⟩

omit [DecidableEq C] in
theorem host_codegree {n q r : ℕ} (rq:r<q) (full Z : Finset (Finset (Fin n))) (x : Finset (Fin n)→Outcome C)
    (e f : Finset (Fin n)) (ne : e≠f) :
    let H := ordinaryHost q r full Z x
    ((Shared.Greedy.through (powersetCard r) H e) ∩ (Shared.Greedy.through (powersetCard r) H f)).card≤n^(q-r-1) := by
  classical
  let H := ordinaryHost q r full Z x
  let joint := Shared.Greedy.through (powersetCard r) H e ∩ Shared.Greedy.through (powersetCard r) H f
  by_cases non : joint.Nonempty
  · obtain ⟨B,hB⟩ := non
    obtain ⟨be,bf⟩ := mem_inter.mp hB
    have er : e∈ordinary n r := mem_ordinary.mpr (mem_powersetCard.mp (mem_filter.mp be).2).2
    have fr : f∈ordinary n r := mem_ordinary.mpr (mem_powersetCard.mp (mem_filter.mp bf).2).2
    apply (card_le_card (show joint⊆star (ordinary n q) (e∪f) from ?_)).trans (ordinary_codegree_le er fr ne rq)
    intro t ht
    obtain ⟨te,tf⟩ := mem_inter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp te).1).1,
      union_subset (mem_powersetCard.mp (mem_filter.mp te).2).1 (mem_powersetCard.mp (mem_filter.mp tf).2).1⟩
  · change joint.card≤_
    simp [not_nonempty_iff_eq_empty.mp non]


def slots {n : ℕ} (full : Finset (Finset (Fin n))) (x : Finset (Fin n)→Outcome C) (c : C) :=
  full ∩ colorClass x c

theorem largest_class [Nonempty C] {n : ℕ} (full : Finset (Finset (Fin n))) (x : Finset (Fin n)→Outcome C) :
    ∃ c : C, (∀ d, (slots full x d).card≤(slots full x c).card) ∧
      (vertices full x).card≤Fintype.card C*(slots full x c).card := by
  obtain ⟨c,_,bound⟩ := univ.exists_max_image (fun d : C => (slots full x d).card) univ_nonempty
  refine ⟨c,fun d => bound d (mem_univ _),?_⟩
  have sub : vertices full x⊆univ.biUnion (slots full x) := by
    intro f hf
    obtain ⟨h,co,present⟩ := mem_filter.mp hf
    exact mem_biUnion.mpr ⟨co,mem_univ _,mem_inter.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,present⟩⟩⟩
  simpa only [card_univ] using (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ bound)

theorem incidence {n q r : ℕ} (full Z : Finset (Finset (Fin n))) (x : Finset (Fin n)→Outcome C) (c : C)
    {B : Finset (Fin n)} (hb : B∈ordinaryHost q r full Z x) :
    B.powersetCard r⊆vertices full x ∧ (B.powersetCard r∩slots full x c).card=1 ∧
      (B.powersetCard r).card=q.choose r := by
  obtain ⟨br,_,all,a,colors⟩ := mem_filter.mp hb
  let i := a.symm ⟨c,mem_univ _⟩
  have pos : x i.val=some (some c) := by simpa [i] using colors i
  refine ⟨fun f hf => mem_filter.mpr ⟨all hf,_,colors ⟨f,hf⟩⟩,card_eq_one.mpr ⟨i,?_⟩,?_⟩
  · ext f
    constructor
    · intro hf
      obtain ⟨eb,h⟩ := mem_inter.mp hf
      have fc := (mem_filter.mp (mem_inter.mp h).2).2
      have eq : (a ⟨f,eb⟩).val=c := Option.some.inj (Option.some.inj ((colors ⟨f,eb⟩).symm.trans fc))
      have ai : a ⟨f,eb⟩=a i := (Subtype.ext eq).trans (a.apply_symm_apply _).symm
      exact mem_singleton.mpr (congrArg Subtype.val (a.injective ai))
    · intro hf
      obtain rfl := mem_singleton.mp hf
      exact mem_inter.mpr ⟨i.property,mem_inter.mpr ⟨all i.property,mem_filter.mpr ⟨mem_univ _,pos⟩⟩⟩
  · rw [card_powersetCard,mem_ordinary.mp br]

omit [DecidableEq C] [Fintype C] in
theorem simple_boundaries {n q r : ℕ} (hr : 1≤r) (rq:r≤q) (H : Finset (Finset (Fin n)))
    (host : H⊆ordinary n q) : Set.InjOn (powersetCard r) (H : Set (Finset (Fin n))) := by
  have union_eq (B : Finset (Fin n)) (hb:B∈H) : (B.powersetCard r).biUnion id=B := by
    apply Subset.antisymm (biUnion_subset.mpr (fun _ hf => (mem_powersetCard.mp hf).1))
    intro v hv
    obtain ⟨f,has,sub,size⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hv)
      ((card_singleton _).trans_le hr) (rq.trans_eq (mem_ordinary.mp (host hb)).symm)
    exact mem_biUnion.mpr ⟨f,mem_powersetCard.mpr ⟨sub,size⟩,has (mem_singleton_self _)⟩
  intro B hb D hd eq
  exact (union_eq B hb).symm.trans ((congrArg (fun e : Finset (Finset (Fin n)) => e.biUnion id) eq).trans (union_eq D hd))

end DesignThresholds.Mask
