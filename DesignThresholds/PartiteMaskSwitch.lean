module

public import DesignThresholds.MaskSwitch
public import DesignThresholds.PartiteSwitch

@[expose] public section

/-! Exponential uniformity of the prescribed switch colours on the actual
part-respecting assignment pool. Every old root is ordered by its own parts. -/
noncomputable section
namespace DesignThresholds.Mask.Partite
open Finset Bulk.Product Bulk.Partite Filter
open scoped Classical
variable {q r : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

def coloredPlacement {n : ℕ} (g : Fin q → Fin n) (f : Switch.Fresh q A→Vertex q n)
    (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
  ∀ R : ↥(Switch.freshFaces q r A), x (R.val.image (Switch.place (Switch.Partite.order g) f))=some (some (partColor R))

/-- Exponential concentration of the number of physically available
placements meeting every prescribed mask colour. The exponent is uniform in
the ordered root and its deterministic family of eligible assignments. -/
theorem switch_colors (q r : ℕ) (A : Type*) [Fintype A] [DecidableEq A] [Zero A]
    (vpos : 0<Fintype.card (Switch.Fresh q A)) {ε : ℝ} (he : 0<ε) :
    ∃ c > (0:ℝ), ∀ (n : ℕ) (g : Fin q → Fin n) (pool : Finset (Switch.Fresh q A→Vertex q n))
      (μ ρ : ℝ) (hm : 0≤μ) (hp : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card (Palette q r)),
      pool.card≤n^Fintype.card (Switch.Fresh q A) → 0<n → (∀ f∈pool, Function.Injective (Switch.place (Switch.Partite.order g) f)) →
      prob (law (Finset (Vertex q n)) (Palette q r) μ ρ hm hp room inh) (fun x =>
        ε*(n:ℝ)^(Fintype.card (Switch.Fresh q A)) ≤ |((tested pool (coloredPlacement g) x).card:ℝ)
          - pool.card*(μ/Fintype.card (Palette q r))^(Switch.freshFaces q r A).card|) ≤ 2*Real.exp (-c*n) := by
  let W := Switch.freshFaces q r A
  obtain ⟨c,hc,bound⟩ := count_rate (W.card*r*q^(Fintype.card (Switch.Fresh q A)-1)) W.card he
  refine ⟨c,hc,?_⟩
  intro n g pool μ ρ hm hp room inh sized hn inject
  let L := law (Finset (Vertex q n)) (Palette q r) μ ρ hm hp room inh
  let pos (f : Switch.Fresh q A→Vertex q n) (R : Finset (Fin q×A)) := R.image (Switch.place (Switch.Partite.order g) f)
  let req (f) := W.image (pos f)
  have reqEq (f) : req f=Pattern.rootedRequirements W (Switch.fixed (Switch.Partite.order g)) Switch.slots f := by
    apply image_congr
    intro R _
    exact Switch.place_image .. 
  have load (e : Finset (Vertex q n)) :
      (pool.filter (fun f => e∈req f)).card ≤ W.card*r*q^(Fintype.card (Switch.Fresh q A)-1)*n^(Fintype.card (Switch.Fresh q A)-1) := by
    by_cases er : e.card=r
    · simp only [reqEq]
      simpa only [er,Fintype.card_prod,Fintype.card_fin,mul_pow,mul_assoc] using
        Pattern.rooted_max_load pool W (Switch.fixed (Switch.Partite.order g)) Switch.slots (fun R h => Switch.slots_fresh h) e
    · have nil : pool.filter (fun f => e∈req f)=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro f hf
        obtain ⟨poolF,hit⟩ := mem_filter.mp hf
        obtain ⟨R,w,rfl⟩ := mem_image.mp hit
        exact er ((card_image_of_injective R (inject f poolF)).trans (Switch.mem_freshFaces.mp w).1.1))
      simp [nil]
  have sees (f) (_ : f∈pool) (x y : Finset (Vertex q n)→Outcome (Palette q r)) (eq : ∀ i∈req f,x i=y i) :
      coloredPlacement g f x ↔ coloredPlacement g f y := by
    have atFace (i : ↥W) := eq _ (mem_image_of_mem (pos f) i.property)
    exact ⟨fun h i => (atFace i).symm.trans (h i),fun h i => (atFace i).trans (h i)⟩
  have mass (f) (hf:f∈pool) : prob L (coloredPlacement g f)=(μ/Fintype.card (Palette q r))^W.card :=
    prescribed_image hm hp room inh W (pos f) partColor (image_injective (inject f hf)).injOn
  have result := bound L pool (coloredPlacement g) req n _ hn vpos sized
    (fun _ _ => card_image_le) load sees
  simpa only [sum_congr rfl mass,sum_const,nsmul_eq_mul,L,W] using result

def available {n : ℕ} (sw : Switch.Pattern q r A) (g : Fin q → Fin n) (full Z : Finset (Finset (Vertex q n)))
    (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
  tested (Switch.Partite.uncoloured sw g full Z) (coloredPlacement g) x

def shortPlacements {n : ℕ} (sw : Switch.Pattern q r A) (α : ℝ) (full Z : Finset (Finset (Vertex q n)))
    (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
  ∃ g : Fin q → Fin n, (univ.map (Switch.Partite.order g)).powersetCard r⊆full ∧
    ((available sw g full Z x).card:ℝ)<α*(n:ℝ)^Fintype.card (Switch.Fresh q A)

/-- The placement count (2) in the common mask. The positive placement
constant precedes the reserve density, the input tolerance, and the error. -/
theorem switch_supply (sw : Switch.Pattern q r A) (hr : 0<r) (rq : r≤q)
    (vpos : 0<Fintype.card (Switch.Fresh q A)) {μ : ℝ} (hm : 0<μ) :
    ∃ α > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (ρ ζ : ℝ) (hp : 0≤ρ) (room : μ+ρ≤1) (lam : ℕ) (O : Set (Finset (Vertex q n)))
        (m : Finset (Vertex q n)→ℕ) (Z : Finset (Finset (Vertex q n))), 0≤ζ → ζ≤δ₀ →
        Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z →
        prob (law (Finset (Vertex q n)) (Palette q r) μ ρ hm.le hp room
          (by simpa only [Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq)) (shortPlacements sw α (Bulk.Partite.full r O m lam) Z) ≤ η := by
  let d := Fintype.card (Palette q r)
  have dp : 0<d := by simpa only [d,Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq
  let π := (μ/d)^(Switch.freshFaces q r A).card
  have pp : 0<π := pow_pos (div_pos hm (Nat.cast_pos.mpr dp)) _
  obtain ⟨k,hk,δ,hd,N,ground⟩ := Switch.Partite.uniform_uncoloured sw hr rq
  let α := π*k/2
  have ap : 0<α := by dsimp only [α]; positivity
  obtain ⟨c,hc,colors⟩ := switch_colors q r A vpos ap
  refine ⟨α,ap,δ,hd,?_⟩
  intro η ηp
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,
    (Pattern.polynomial_root_tail q 2 hc).eventually_lt_const ηp] with n hn hn1 tiny
  intro ρ ζ hp room lam O m Z non small data
  let full := Bulk.Partite.full r O m lam
  let L := law (Finset (Vertex q n)) (Palette q r) μ ρ hm.le hp room dp
  let pool (g : Fin q → Fin n) := Switch.Partite.uncoloured sw g full Z
  let bad (g : Fin q → Fin n) (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
    α*(n:ℝ)^Fintype.card (Switch.Fresh q A) ≤ |((available sw g full Z x).card:ℝ)-(pool g).card*π|
  have each (g : Fin q → Fin n) : prob L (bad g)≤2*Real.exp (-c*n) :=
    colors n g (pool g) μ ρ hm.le hp room dp (by
      have sub : pool g⊆Fintype.piFinset (Switch.Partite.alphabet (q:=q) (A:=A) n) := fun _ hh =>
        Fintype.mem_piFinset.mpr ((mem_filter.mp hh).2)
      simpa only [Fintype.card_piFinset,Switch.Partite.alphabet,part_card,prod_const,card_univ] using card_le_card sub)
      hn1 (fun f hf=>((Switch.mem_uncoloured ..).mp (mem_filter.mp hf).1).1)
  have incl (x) (fail : shortPlacements sw α full Z x) : ∃ g∈univ,bad g x := by
    obtain ⟨g,good,smallCount⟩ := fail
    have supply := ground n hn ζ non small lam O m Z data g good
    refine ⟨g,mem_univ _,?_⟩
    apply le_trans _ (neg_le_abs _)
    have many := mul_le_mul_of_nonneg_right supply pp.le
    dsimp only [α,full,pool] at smallCount ⊢
    linarith only [many,smallCount]
  have bound := (prob_cover L univ _ bad incl).trans (sum_le_sum (fun g _ => each g))
  apply bound.trans (le_trans _ tiny.le)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have card : Fintype.card (Fin q→Fin n)≤n^q := by simp
  calc
    _ ≤ (n:ℝ)^q*(2*Real.exp (-c*n)) := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ = _ := by ring

end DesignThresholds.Mask.Partite
