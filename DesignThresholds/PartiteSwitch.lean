module

public import DesignThresholds.PartiteExtensions
public import DesignThresholds.PartiteGround
public import DesignThresholds.SwitchPlacement

@[expose] public section

/-! The uncoloured physical switch with every named variable in its designated part. -/
noncomputable section
namespace DesignThresholds.Switch.Partite
open Finset Bulk.Partite Cascade
open scoped Classical
variable {q r n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

def order (g : Fin q→Fin n) : Fin q ↪ Vertex q n :=
  ⟨fun i=>(i,g i),fun _ _ same=>congrArg Prod.fst same⟩

def alphabet (n : ℕ) (i : Fresh q A) := part n i.val.1

def uncoloured (sw : Pattern q r A) (g : Fin q→Fin n) (full Z : Finset (Finset (Vertex q n))) :=
  (Switch.uncoloured sw (order g) full Z).filter (fun f=>∀ i,f i∈alphabet n i)

omit [Fintype A] in
theorem place_part (g : Fin q→Fin n) (f : Fresh q A→Vertex q n) (type : ∀i,f i∈alphabet n i)
    (x : Fin q×A) : (place (order g) f x).1=x.1 := by
  by_cases hz : x.2=0
  · rw [place, dite_eq_left hz]
    rfl
  · simp [place,hz,mem_part.mp (type ⟨x,hz⟩)]

omit [Fintype A] in
theorem physical_rank (g : Fin q→Fin n) {f : Fresh q A→Vertex q n} (type : ∀i,f i∈alphabet n i)
    {B : Finset (Fin q×A)} (rank : Transversal r B) (inj : Function.Injective (place (order g) f)) :
    B.image (place (order g) f)∈partite q n r := by
  apply mem_partite.mpr ⟨(card_image_of_injective _ inj).trans rank.1,?_⟩
  rw [image_image]
  have same : Prod.fst ∘ place (order g) f=Prod.fst := funext (place_part g f type)
  rw [same]; exact rank.2

/-- A fixed positive fraction of independent assignments to the named parts
places both states and all arms simultaneously. A forbidden root is allowed. -/
theorem uniform_uncoloured (sw : Pattern q r A) (hr : 0<r) (rq : r≤q) :
    ∃ c > (0:ℝ),∃ ζ₀ > (0:ℝ),∃ N : ℕ,∀ n≥N,∀ ζ : ℝ,0≤ζ → ζ≤ζ₀ →
    ∀ (lam : ℕ) (O : Set (Finset (Vertex q n))) (m : Finset (Vertex q n)→ℕ) (Z : Finset (Finset (Vertex q n))),
    Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z →
    ∀ g : Fin q→Fin n,(univ.map (order g)).powersetCard r⊆full r O m lam →
      c*(n:ℝ)^Fintype.card (Fresh q A)≤(uncoloured sw g (full r O m lam) Z).card := by
  let v := Fintype.card (Fresh q A)
  let c₀ := (1/2:ℝ)^v
  let roles := sw.inactive∪sw.active
  let L : ℝ := ∑ B∈roles,((q^(slots B).card*q^(v-(slots B).card):ℕ):ℝ)
  have lp : 0≤L := sum_nonneg (fun _ _=>Nat.cast_nonneg _)
  have cp : 0<c₀ := by dsimp [c₀];positivity
  let K := (2:ℝ)^(q+v)*(q+1)
  have kp : 0<K := by dsimp [K];positivity
  let ζ₀ := min (1/(4*K)) (c₀/(2*(L+1)))
  have den : 0<2*(L+1) := by linarith
  refine ⟨c₀/2,half_pos cp,ζ₀,lt_min (by positivity) (by positivity),4*(q+v),?_⟩
  intro n hn ζ hz small lam O m Z data g valid
  let Q := univ.map (order g)
  have sz : Q.card=q := by simp [Q]
  let pool := Bulk.Extension.prescribed (Bulk.Partite.records r O m lam) Q (alphabet (A:=A) n)
  have live := Bulk.Partite.survives_of_full (Q:=Q) (rq.trans_eq sz.symm) valid
  have zpay : ζ*(4*K)≤1 := (le_div_iff₀ (by positivity)).mp (small.trans (min_le_left ..))
  have large : 4*((q+v:ℕ):ℝ)≤n := by exact_mod_cast hn
  have step : (1/2:ℝ)*n≤n-(q+v:ℕ)-(2:ℝ)^(q+v)*((q+1)*(ζ*n)) := by
    have bound := mul_le_mul_of_nonneg_right zpay (Nat.cast_nonneg n (α:=ℝ))
    dsimp only [K] at bound
    nlinarith only [large,bound]
  have raw := Bulk.Extension.prescribed_bound (Bulk.Partite.records r O m lam) Q (alphabet (A:=A) n)
    (fun i=>part_card _) live (by positivity) (by positivity : 0≤(1/2:ℝ)*n) (Bulk.Partite.records_load data hz)
    (by simpa only [sz] using step)
  have count : c₀*(n:ℝ)^v≤pool.card := by simpa only [mul_pow] using raw
  have zcost : ζ*(2*(L+1))≤c₀ := (le_div_iff₀ den).mp (small.trans (min_le_right ..))
  have paid : L*ζ≤c₀/2 := by nlinarith only [zcost,hz]
  have remaining := Overload.surviving_placements pool roles (fixed (order g)) slots (fun _=>Z) (fun _=>q)
    (n:=n) (b:=q) hz (by simp) (fun _ _ f hf=>(mem_partite.mp (data.forbidden hf)).1)
    (fun _ hB=>(sw.block_width hr (order g) hB).2)
    (fun _ hB=>lower_forbidden_degree rq data.forbidden hz data.forbidden_degree _ (sw.block_width hr (order g) hB).1)
    count paid
  apply remaining.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro f hf
  obtain ⟨before,clear⟩ := mem_sdiff.mp hf
  obtain ⟨alf,one,off,safe⟩ := Bulk.Extension.mem_prescribed.mp before
  have inj := (place_injective_iff (order g) f).mpr ⟨one,off⟩
  refine mem_filter.mpr ⟨(mem_uncoloured ..).mpr ⟨inj,?_,?_⟩,alf⟩
  · intro B hB
    have sub : B.image (place (order g) f)⊆Q∪univ.image f := by
      rw [place_image]
      exact union_subset_union (map_subset_map.mpr (subset_univ _)) (image_subset_image (subset_univ _))
    exact full_of_survives data safe sub (physical_rank g alf (mem_freshFaces.mp hB).1 inj)
  · intro B hB bad
    exact clear (Overload.mem_losses.mpr ⟨before,B,hB,by rwa [←place_image]⟩)

end DesignThresholds.Switch.Partite
