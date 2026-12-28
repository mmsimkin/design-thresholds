module

public import DesignThresholds.MaskRates
public import DesignThresholds.SwitchPositions

@[expose] public section

/-! The prescribed colouring of the switch in the common categorical draw. -/
noncomputable section
namespace DesignThresholds.Mask
open Finset Bulk.Product
open scoped Classical

/-- Prescribed labels on a family of physical coordinates have the product
probability even when the coordinates were first specified by abstract names. -/
theorem prescribed_image {E I C : Type*} [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
    {μ ρ : ℝ} (hm : 0≤μ) (hp : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card C)
    (tests : Finset I) (face : I→E) (col : ↥tests→C) (distinct : Set.InjOn face tests) :
    prob (law E C μ ρ hm hp room inh) (fun x => ∀ i : ↥tests,x (face i)=some (some (col i))) =
      (μ/Fintype.card C)^tests.card := by
  let coords := tests.image face
  have pre (e) (he:e∈coords) : ∃ i : ↥tests, face i=e := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp he
    exact ⟨⟨i,hi⟩,eq⟩
  let tint (e : E) := if he:e∈coords then col (pre e he).choose else Classical.choice (Fintype.card_pos_iff.mp inh)
  have agree (i : ↥tests) : tint (face i)=col i := by
    have mem : face i∈coords := mem_image_of_mem face i.property
    simp only [tint,dite_eq_left mem]
    exact congrArg col (Subtype.ext (distinct (pre _ mem).choose.property i.property (pre _ mem).choose_spec))
  have ev : (fun x : E→Outcome C => ∀ i : ↥tests,x (face i)=some (some (col i))) =
      (fun x => (∀ e∈coords,x e=some (some (tint e))) ∧ ∀ e∈(∅:Finset E), x e=some none) := by
    funext x
    apply propext
    simp only [forall_mem_empty_iff,and_true]
    constructor
    · intro h e he
      obtain ⟨i,rfl⟩ := pre e he
      simpa only [agree] using h i
    · intro h i
      simpa only [agree] using h _ (mem_image_of_mem face i.property)
  rw [ev,prescribed hm hp room inh _ _ _ (disjoint_empty_right _),card_empty,pow_zero,mul_one,
    show coords.card=tests.card from card_image_of_injOn distinct]

abbrev Palette (q r : ℕ) := ↥(ordinary q r)

variable {q r : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

def partColor (R : ↥(Switch.freshFaces q r A)) : Palette q r :=
  ⟨R.val.image Prod.fst,mem_ordinary.mpr (Switch.mem_freshFaces.mp R.property).1.2⟩

def coloredPlacement {n : ℕ} (g : Fin q ↪ Fin n) (f : Switch.Fresh q A→Fin n)
    (x : Finset (Fin n)→Outcome (Palette q r)) :=
  ∀ R : ↥(Switch.freshFaces q r A), x (R.val.image (Switch.place g f))=some (some (partColor R))

/-- Exponential concentration of the number of physically available
placements meeting every prescribed mask colour. The exponent is uniform in
the ordered root and its deterministic family of eligible assignments. -/
theorem switch_colors (q r : ℕ) (A : Type*) [Fintype A] [DecidableEq A] [Zero A]
    (vpos : 0<Fintype.card (Switch.Fresh q A)) {ε : ℝ} (he : 0<ε) :
    ∃ c > (0:ℝ), ∀ (n : ℕ) (g : Fin q ↪ Fin n) (pool : Finset (Switch.Fresh q A→Fin n))
      (μ ρ : ℝ) (hm : 0≤μ) (hp : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card (Palette q r)),
      0<n → (∀ f∈pool, Function.Injective (Switch.place g f)) →
      prob (law (Finset (Fin n)) (Palette q r) μ ρ hm hp room inh) (fun x =>
        ε*(n:ℝ)^(Fintype.card (Switch.Fresh q A)) ≤ |((tested pool (coloredPlacement g) x).card:ℝ)
          - pool.card*(μ/Fintype.card (Palette q r))^(Switch.freshFaces q r A).card|) ≤ 2*Real.exp (-c*n) := by
  let W := Switch.freshFaces q r A
  obtain ⟨c,hc,bound⟩ := count_rate (W.card*r) W.card he
  refine ⟨c,hc,?_⟩
  intro n g pool μ ρ hm hp room inh hn inject
  let L := law (Finset (Fin n)) (Palette q r) μ ρ hm hp room inh
  let pos (f : Switch.Fresh q A→Fin n) (R : Finset (Fin q×A)) := R.image (Switch.place g f)
  let req (f) := W.image (pos f)
  have reqEq (f) : req f=Pattern.rootedRequirements W (Switch.fixed g) Switch.slots f := by
    apply image_congr
    intro R _
    exact Switch.place_image .. 
  have sized := card_le_univ pool
  have load (e : Finset (Fin n)) :
      (pool.filter (fun f => e∈req f)).card ≤ W.card*r*n^(Fintype.card (Switch.Fresh q A)-1) := by
    by_cases er : e.card=r
    · simp only [reqEq]
      simpa only [er,Fintype.card_fin,mul_assoc] using
        Pattern.rooted_max_load pool W (Switch.fixed g) Switch.slots (fun R h => Switch.slots_fresh h) e
    · have nil : pool.filter (fun f => e∈req f)=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro f hf
        obtain ⟨poolF,hit⟩ := mem_filter.mp hf
        obtain ⟨R,w,rfl⟩ := mem_image.mp hit
        exact er ((card_image_of_injective R (inject f poolF)).trans (Switch.mem_freshFaces.mp w).1.1))
      simp [nil]
  have sees (f) (_ : f∈pool) (x y : Finset (Fin n)→Outcome (Palette q r)) (eq : ∀ i∈req f,x i=y i) :
      coloredPlacement g f x ↔ coloredPlacement g f y := by
    have atFace (i : ↥W) := eq _ (mem_image_of_mem (pos f) i.property)
    exact ⟨fun h i => (atFace i).symm.trans (h i),fun h i => (atFace i).trans (h i)⟩
  have mass (f) (hf:f∈pool) : prob L (coloredPlacement g f)=(μ/Fintype.card (Palette q r))^W.card :=
    prescribed_image hm hp room inh W (pos f) partColor (image_injective (inject f hf)).injOn
  have result := bound L pool (coloredPlacement g) req n _ hn vpos (by simpa only [Fintype.card_fun,Fintype.card_fin] using sized)
    (fun _ _ => card_image_le) load sees
  simpa only [sum_congr rfl mass,sum_const,nsmul_eq_mul,L,W] using result

end DesignThresholds.Mask
