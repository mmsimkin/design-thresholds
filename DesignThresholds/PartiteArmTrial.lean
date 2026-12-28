module

public import DesignThresholds.PartiteRoleHost
public import DesignThresholds.PhysicalArms

@[expose] public section

/-! Fresh incidence lists for an actual part-ordered switch root. -/
noncomputable section
namespace DesignThresholds.Switch.Partite
open Finset Bulk.Partite
open scoped Classical
variable {q r n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

def armHost (q r n : ℕ) := (partite q n r).biUnion fun F => (star (partite q n q) F).image (Prod.mk F)

@[simp] theorem mem_armHost {F B : Finset (Vertex q n)} :
    (F,B)∈armHost q r n ↔ F∈partite q n r ∧ B∈partite q n q ∧ F⊆B := by simp [armHost,star]

theorem root_rank (g : Fin q→Fin n) : univ.map (order g)∈partite q n q := by
  have parts : (univ.map (order g)).image Prod.fst=(univ : Finset (Fin q)) := by
    ext j;exact iff_of_true (mem_image.mpr ⟨order g j,mem_map.mpr ⟨j,mem_univ _,rfl⟩,rfl⟩) (mem_univ _)
  exact mem_partite.mpr ⟨by simp,by simp [parts]⟩

def listPool (r : ℕ) (g : Fin q→Fin n) := (armHost q r n).filter (fun p=>p.1∈(univ.map (order g)).powersetCard r)

theorem pool_size (g : Fin q→Fin n) : (listPool r g).card≤q.choose r*n^(q-r) := by
  let roots := (univ.map (order g)).powersetCard r
  have sub : listPool r g ⊆ roots.biUnion (fun F=>(star (partite q n q) F).image (Prod.mk F)) := by
    rintro ⟨F,B⟩ h
    obtain ⟨hb,root⟩ := mem_filter.mp h
    obtain ⟨_,legal,sub⟩ := mem_armHost.mp hb
    exact mem_biUnion.mpr ⟨F,root,mem_image_of_mem _ (mem_filter.mpr ⟨legal,sub⟩)⟩
  have per (F) (hf : F∈roots) : ((star (partite q n q) F).image (Prod.mk F)).card≤n^(q-r) := by
    have rank : F∈partite q n r := (mem_powersetCard.mp hf).2 ▸ downward (root_rank g) (mem_powersetCard.mp hf).1
    exact card_image_le.trans_eq (card_partite_face_star rank)
  simpa [roots] using (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ per)

theorem code_in_pool (sw : Pattern q r A) (g : Fin q→Fin n) (f : Fresh q A→Vertex q n)
    (inj : Function.Injective (place (order g) f)) (parts : ∀i,f i∈alphabet n i) :
    armCode sw (order g) f⊆listPool r g := by
  intro pair hp
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hp
  obtain ⟨I,rfl⟩ := root_parts (order g) hF
  have fr := downward (root_rank g) (mem_powersetCard.mp hF).1
  rw [(mem_powersetCard.mp hF).2] at fr
  have row := sw.blocks _ (mem_union_right _ (sw.arm_mem I))
  obtain ⟨w,eq⟩ := row
  have rank : Transversal q (sw.arm I) := by rw [eq]; simp [Transversal]
  exact mem_filter.mpr ⟨mem_armHost.mpr ⟨fr,(arm_at sw (order g) f I) ▸ physical_rank g parts rank inj,
    subset_union_left⟩,hF⟩

/-- Uniform conditional success probability on fresh lists for the selected
physical root. The input supports can be the history-dependent current per-role
supports. All arms live in their prescribed parts and carry distinct variable sets. -/
theorem fresh_trial (sw : Pattern q r A) (hr : 0<r) {α : ℝ} (ap : 0<α) :
    ∃ σ > (0:ℝ),∀ n (g : Fin q→Fin n) (full Z used : Finset (Finset (Vertex q n)))
      (x : Finset (Vertex q n)→Mask.Outcome (Mask.Palette q r)) (support : Role sw→Finset (Finset (Vertex q n))),
    let H := Mask.Partite.host q r full Z x
    let pool := Mask.Partite.available sw g full Z x
    let kept := Switch.available sw (order g) pool used support
    2≤(n:ℝ)^(q-r) → 0<n → α*(n:ℝ)^Fintype.card (Fresh q A)≤pool.card →
    (∀ f∈used,f.card=r) → (∀ S⊆univ.map (order g),S.card<r → (degree used S:ℝ)≤σ*(n:ℝ)^(r-S.card) ∧
      (degree (lostRoles sw H support) S:ℝ)≤σ*(n:ℝ)^(q-S.card)) →
    (α/2)*Real.exp (-2*(q.choose r:ℝ))/(1+(q.choose r:ℝ)*q)^((q.choose r)*(q-r))≤
      Bernoulli.prob (listPool r g) (((n:ℝ)^(q-r))⁻¹) (fun F=>∃ f∈kept, armCode sw (order g) f⊆F) := by
  obtain ⟨σ,sp,usable⟩ := usable_on q sw hr ap
  refine ⟨σ,sp,?_⟩
  intro n g full Z used x support H pool kept large np base rank safe
  have cert {f} (hf : f∈pool) := mem_filter.mp hf
  have good {f} (hf : f∈pool) := (mem_uncoloured ..).mp (mem_filter.mp (cert hf).1).1
  have bits {f} (hf : f∈pool) := (mem_filter.mp (cert hf).1).2
  have count := usable n (by simp) (order g) pool used H support base
    (fun f hf i=>Mask.Partite.role_in_host sw hr g full Z x (cert hf).1 (cert hf).2 i) rank
    (fun B hb=>(mem_partite.mp (mem_filter.mp hb).1).1) safe
  let roots := (univ.map (order g)).powersetCard r
  have trial := ArmLists.trial roots id (armSlots sw (order g)) (alphabet (A:=A) n) pool kept (listPool r g)
    large np (by simpa only [roots,card_powersetCard,card_map,card_univ,Fintype.card_fin] using pool_size (r:=r) g)
    (fun f hf=>code_in_pool sw g f (good (mem_filter.mp hf).1).1 (bits (mem_filter.mp hf).1))
    (fun i=>(part_card (n:=n) i.val.1).le) (fun _ hf=>Fintype.mem_piFinset.mpr (bits hf))
    (filter_subset ..) (arm_disjoint sw (order g)) (fun _ hF=>slots_width sw (order g) hF)
    (fun f hf F hF=>(arm_block_size sw (order g) f (good hf).1 hF).le) count
  simpa only [roots,armCode,card_powersetCard,card_map,card_univ,Fintype.card_fin] using trial.2

end DesignThresholds.Switch.Partite
