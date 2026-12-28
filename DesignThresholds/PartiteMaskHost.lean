module

public import DesignThresholds.MaskHost
public import DesignThresholds.PartiteStrong

@[expose] public section

/-! The physical partite rainbow host and its rooted link tests. -/
noncomputable section
namespace DesignThresholds.Mask.Partite
open Finset Bulk.Partite
open scoped Classical
variable {C : Type*} [DecidableEq C] [Fintype C]

def host (q r : ℕ) {n : ℕ} (full forbidden : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome C) :=
  (partite q n q).filter (fun B => B∉forbidden ∧ B.powersetCard r⊆full ∧ rainbow (B.powersetCard r) univ x)

def vertices {q n : ℕ} (full : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome C) :=
  full.filter (fun f => ∃ c, x f=some (some c))

theorem rooted_host {n q r lam : ℕ} (O : Set (Finset (Vertex q n))) (m : Finset (Vertex q n)→ℕ)
    (Z : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome C) {e : Finset (Vertex q n)}
    (good : e∈Bulk.Partite.full r O m lam) {col : C} (color : x e=some (some col)) (sized : q.choose r=Fintype.card C) :
    Shared.Greedy.through (powersetCard r) (host q r (Bulk.Partite.full r O m lam) Z x) e =
      tested (Bulk.Partite.strongBlocks q r e O m lam ∅ Z)
        (fun B => rainbow ((B.powersetCard r).erase e) (univ.erase col)) x := by
  obtain ⟨er,root⟩ := mem_filter.mp good
  ext B
  constructor
  · intro ht
    obtain ⟨hb,eb⟩ := mem_filter.mp ht
    obtain ⟨legal,z,full,rain⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨legal,(mem_powersetCard.mp eb).1,z,?_⟩,
      (erase_root _ eb x color (by rw [card_powersetCard,(mem_partite.mp legal).1,sized])).mp rain⟩
    intro f hf
    have yes := (mem_filter.mp (full hf)).2
    exact Or.inr ⟨yes.1,yes.2,notMem_empty _⟩
  · intro ht
    obtain ⟨hB,rain⟩ := mem_filter.mp ht
    obtain ⟨legal,sub,z,clean⟩ := mem_filter.mp hB
    have eb := mem_powersetCard.mpr ⟨sub,(mem_partite.mp er).1⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨legal,z,?_,(erase_root _ eb x color
      (by rw [card_powersetCard,(mem_partite.mp legal).1,sized])).mpr rain⟩,eb⟩
    intro f hf
    rcases clean f hf with eq|⟨fg,fm,_⟩
    · exact eq ▸ good
    exact mem_filter.mpr ⟨(mem_powersetCard.mp hf).2 ▸ downward legal (mem_powersetCard.mp hf).1,fg,fm⟩

omit [DecidableEq C] in
theorem host_codegree {n q r : ℕ} (full Z : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome C)
    (e f : Finset (Vertex q n)) (ne : e≠f) :
    let H := host q r full Z x
    ((Shared.Greedy.through (powersetCard r) H e) ∩ (Shared.Greedy.through (powersetCard r) H f)).card≤n^(q-r-1) := by
  let H := host q r full Z x
  let joint := Shared.Greedy.through (powersetCard r) H e ∩ Shared.Greedy.through (powersetCard r) H f
  by_cases non : joint.Nonempty
  · obtain ⟨B,hB⟩ := non
    obtain ⟨be,bf⟩ := mem_inter.mp hB
    have lift (y : Finset (Vertex q n)) (hb : B∈Shared.Greedy.through (powersetCard r) H y) : y∈partite q n r := by
      obtain ⟨hb,face⟩ := mem_filter.mp hb
      obtain ⟨yb,yr⟩ := mem_powersetCard.mp face
      exact yr ▸ downward (mem_filter.mp hb).1 yb
    apply (card_le_card (show joint⊆star (partite q n q) e ∩ star (partite q n q) f from ?_)).trans
      (card_partite_codegree_le (lift e be) (lift f bf) ne)
    intro t ht
    obtain ⟨te,tf⟩ := mem_inter.mp ht
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp te).1).1,(mem_powersetCard.mp (mem_filter.mp te).2).1⟩,
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp tf).1).1,(mem_powersetCard.mp (mem_filter.mp tf).2).1⟩⟩
  · change joint.card≤_
    simp [not_nonempty_iff_eq_empty.mp non]

def slots {q n : ℕ} (full : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome C) (c : C) :=
  full ∩ colorClass x c

theorem largest_class [Nonempty C] {q n : ℕ} (full : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome C) :
    ∃ c : C, (∀ d, (slots full x d).card≤(slots full x c).card) ∧
      (vertices full x).card≤Fintype.card C*(slots full x c).card := by
  obtain ⟨c,_,bound⟩ := univ.exists_max_image (fun d : C => (slots full x d).card) univ_nonempty
  refine ⟨c,fun d => bound d (mem_univ _),?_⟩
  have sub : vertices full x⊆univ.biUnion (slots full x) := by
    intro f hf
    obtain ⟨h,co,present⟩ := mem_filter.mp hf
    exact mem_biUnion.mpr ⟨co,mem_univ _,mem_inter.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,present⟩⟩⟩
  simpa only [card_univ] using (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ bound)

theorem incidence {n q r : ℕ} (full Z : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome C) (c : C)
    {B : Finset (Vertex q n)} (hb : B∈host q r full Z x) :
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
  · rw [card_powersetCard,(mem_partite.mp br).1]

end DesignThresholds.Mask.Partite
