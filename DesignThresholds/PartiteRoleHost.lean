module

public import DesignThresholds.PartiteCommonMask
public import DesignThresholds.RoleScale
public import DesignThresholds.SwitchAvailability

@[expose] public section

/-! Actual physical service samples and role edges in the partite rainbow host. -/
noncomputable section
namespace DesignThresholds.Mask.Partite
open Finset Bulk.Partite Switch Shared Filter
open scoped Classical
variable {q r n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
theorem role_in_host (sw : Switch.Pattern q r A) (hr : 0<r) (g : Fin q→Fin n)
    (good Z : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome (Palette q r))
    {f : Fresh q A→Vertex q n} (eligible : f∈Switch.Partite.uncoloured sw g good Z) (colour : coloredPlacement g f x)
    (i : Role sw) : (roleBlock i).image (place (Switch.Partite.order g) f)∈host q r good Z x := by
  obtain ⟨inj,inGood,allowed⟩ := (mem_uncoloured ..).mp (mem_filter.mp eligible).1
  obtain ⟨member,few⟩ := role_spec sw hr i
  obtain ⟨w,word⟩ := sw.blocks _ member
  let vertex : Fin q ↪ Vertex q n := ⟨fun j => place (Switch.Partite.order g) f (j,w j),fun _ _ he => congrArg Prod.fst (inj he)⟩
  have repr (I : Finset (Fin q)) : (graph I w).image (place (Switch.Partite.order g) f)=I.map vertex := by
    simp only [graph,image_image,map_eq_image]
    rfl
  have whole : (roleBlock i).image (place (Switch.Partite.order g) f) = univ.map vertex := by rw [word,repr]
  have fresh (I : Palette q r) : graph I.val w ∈ freshFaces q r A := by
    have size := mem_ordinary.mp I.property
    apply mem_freshFaces.mpr
    refine ⟨⟨by simpa using size,by simpa using size⟩,?_⟩
    intro old
    have inner : graph I.val w ⊆ roleBlock i := by
      rw [word]
      exact image_subset_image (subset_univ I.val)
    have small := card_le_card (subset_inter inner old)
    rw [graph_card,size] at small
    omega
  have pass (I : Palette q r) : I.val.map vertex∈good ∧ x (I.val.map vertex)=some (some I) := by
    let face : ↥(freshFaces q r A) := ⟨graph I.val w,fresh I⟩
    have tint : partColor face=I := Subtype.ext (graph_parts ..)
    exact ⟨repr _ ▸ inGood _ (fresh I),by simpa only [face,repr,tint] using colour face⟩
  let B := (roleBlock i).image (place (Switch.Partite.order g) f)
  have size : B.card=q := by simp [B,whole]
  have decode (e) (he:e∈B.powersetCard r) : ∃ I : Palette q r,e=I.val.map vertex := by
    change e∈((roleBlock i).image (place (Switch.Partite.order g) f)).powersetCard r at he
    rw [whole,powersetCard_map] at he
    obtain ⟨I,hi,hI⟩ := mem_map.mp he
    exact ⟨⟨I,mem_ordinary.mpr (mem_powersetCard.mp hi).2⟩,hI.symm⟩
  apply mem_filter.mpr
  have rank : Transversal q (roleBlock i) := by rw [word];simp [Transversal]
  refine ⟨Switch.Partite.physical_rank g (mem_filter.mp eligible).2 rank inj,allowed _ member,?_,?_⟩
  · intro e he
    obtain ⟨I,rfl⟩ := decode e he
    exact (pass I).1
  · apply (rainbow_iff ..).mpr
    · constructor
      · intro e he
        obtain ⟨I,rfl⟩ := decode e he
        exact ⟨I,mem_univ _,(pass I).2⟩
      · intro e he t ht eq
        obtain ⟨I,rfl⟩ := decode e he
        obtain ⟨J,rfl⟩ := decode t ht
        rw [(pass I).2,(pass J).2] at eq
        rw [Option.some.inj (Option.some.inj eq)]
    · change (B.powersetCard r).card=(univ : Finset (Palette q r)).card
      rw [card_powersetCard,size,card_univ,Fintype.card_coe,card_ordinary]

/-- In positive rank a physical q-block is determined by its r-boundary. -/
private theorem simple_boundaries {V : Type*} [DecidableEq V] (pool : Finset (Finset V))
    (hr : 0<r) (rq : r≤q) (rank : ∀ B∈pool,B.card=q) : Set.InjOn (powersetCard r) (pool:Set (Finset V)) := by
  intro B hB T hT eq
  have inc (U W : Finset V) (size : U.card=q) (sub : U.powersetCard r⊆W.powersetCard r) : U⊆W := by
    intro v hv
    obtain ⟨F,vF,Fu,sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hv)
      (by rw [card_singleton]; exact hr) (rq.trans_eq size.symm)
    exact (mem_powersetCard.mp (sub (mem_powersetCard.mpr ⟨Fu,sz⟩))).1 (vF (mem_singleton_self _))
  exact Subset.antisymm (inc B T (rank B hB) (fun _ h => eq ▸ h)) (inc T B (rank T hT) (fun _ h => eq.symm ▸ h))

/-- Process the tagged samples for the actual partite host, at rate C/n^(q-r)
per role. The single simultaneous failure bound is uniform in the source mask. -/
theorem prepare_roles (sw : Switch.Pattern q r A) (hr : 0<r) (rq : r<q) {ν : ℝ} (vp : 0<ν) :
    ∃ ω > (0:ℝ),∀ β D₀ : ℝ,0<β → 0<D₀ → ∃ C > (0:ℝ),∀ a : ℝ,∀ᶠ n : ℕ in atTop,
    ∀ (full Z : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome (Palette q r)) (col : Palette q r),
    let M := vertices full x
    let U := slots full x col
    let H := host q r full Z x
    let D := D₀*(n:ℝ)^(q-r)
    β*(n:ℝ)^r≤U.card → (U.card:ℝ)≤(n:ℝ)^r → M.card≤(q.choose r)*U.card → U⊆M →
    (∀v∈M,(1-ω)*D≤(Greedy.through (powersetCard r) H v).card ∧ ((Greedy.through (powersetCard r) H v).card:ℝ)≤D) →
    Bernoulli.prob ((univ : Finset (Role sw)) ×ˢ H) (C/(n:ℝ)^(q-r)) (fun draw=>
      ¬Nonempty (Prepared (univ : Finset (Role sw)) (powersetCard r) H draw U.card D ν (Pruning.serviceConstant (q.choose r))))≤(n:ℝ)^(-a) := by
  obtain ⟨ω,wp,prep⟩ := prepare_roles_power.{0,0,_} (univ : Finset (Role sw)) (q.choose r) r (q-r)
    (Nat.choose_pos rq.le) hr (Nat.sub_pos_of_lt rq) vp
  refine ⟨ω,wp,?_⟩
  intro β D₀ bp dp
  obtain ⟨C,cp,law⟩ := prep β D₀ bp dp
  refine ⟨C,cp,?_⟩
  intro a
  filter_upwards [law a] with n bound
  intro full Z x col M U H D lower upper cap contain degrees
  have result := bound (powersetCard r) H M U lower upper (simple_boundaries H hr rq.le
    (fun B hb=>(mem_partite.mp (mem_filter.mp hb).1).1)) cap contain
    (fun B hb=>(incidence full Z x col hb).1) (fun B hb=>(incidence full Z x col hb).2.1)
    (fun B hb=>(incidence full Z x col hb).2.2) (host_codegree full Z x) degrees
  convert result using 1
  congr! 8

end DesignThresholds.Mask.Partite
