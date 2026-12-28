module

public import DesignThresholds.PartiteMaskRegular
public import DesignThresholds.PartiteMaskSwitch
public import DesignThresholds.PartiteMaskSizes
public import DesignThresholds.PartiteMaskRidges
public import DesignThresholds.CommonRealization

@[expose] public section

/-! A common physical draw for the transversal rainbow host, every part-ordered
switch root and the uniform two-test reserve estimates. -/
noncomputable section
namespace DesignThresholds.Mask.Partite
open Bulk.Product Bulk.Partite Finset Filter
open scoped Classical
variable {q r : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

def reserveFailure (q r n : ℕ) (ρ ε : ℝ) (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
  ReservePattern.patternCountFailure q r n (q*n) (fun R => ReservePattern.partiteAlphabet R r n)
    (fun _ a=>∀ i,(a i).1=i.val.1) (fun R=>ReservePattern.partitePool R r n) ρ ε (reserve x∩partite q n r)

def fullReserve {n q r : ℕ} (full : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
  full∩reserve x

theorem reserve_bound {q r : ℕ} (rq : r<q) (hr : 0<r) {ε δ : ℝ} (ep : 0<ε) (dp : 0<δ)
    (inh : 0<Fintype.card (Palette q r)) :
    ∀ᶠ n : ℕ in atTop,∀ μ ρ : ℝ,∀ (hm : 0≤μ) (hp : 0≤ρ) (room : μ+ρ≤1),
      prob (law (Finset (Vertex q n)) (Palette q r) μ ρ hm hp room inh) (reserveFailure q r n ρ ε)≤δ := by
  filter_upwards [ReservePattern.uniform_pattern_counts rq hr ep dp] with n bound
  intro μ ρ hm hp room
  let bad := ReservePattern.patternCountFailure q r n (q*n) (fun R=>ReservePattern.partiteAlphabet R r n)
    (fun _ a=>∀ i,(a i).1=i.val.1) (fun R=>ReservePattern.partitePool R r n) ρ ε
  change prob _ (fun x=>bad (reserve x∩partite q n r))≤δ
  rw [reserve_events hm hp room inh (fun H=>bad (H∩partite q n r)),Bernoulli.prob_inter _ _ (subset_univ _)]
  exact (bound ρ hp (by linarith)).2

/-- Section 6 and Lemma 9 on a common physical draw. The slot colour
attains the largest class size. The threshold on n can depend on the
reserve density and the required tolerance in Lemma 9. -/
theorem common_realization (sw : Switch.Pattern q r A) (hr:0<r) (rq:r<q)
    (vpos : 0<Fintype.card (Switch.Fresh q A)) {μ : ℝ} (hm:0<μ) (sm : μ<1) :
    ∃ α > (0:ℝ), ∃ σ > (0:ℝ), ∀ ω > (0:ℝ),
    ∃ D₀ > (0:ℝ), D₀≤2*degreeConstant q r μ ∧ ∃ ζ₀ > (0:ℝ), ∀ ρ > (0:ℝ), μ+ρ≤1 → ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ ζ : ℝ, 0≤ζ → ζ≤ζ₀ → ∀ (lam : ℕ) (O : Set (Finset (Vertex q n))) (m : Finset (Vertex q n)→ℕ)
      (Z : Finset (Finset (Vertex q n))), Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z →
      let full := Bulk.Partite.full r O m lam
      ∃ (x : Finset (Vertex q n)→Outcome (Palette q r)) (col : Palette q r),
        let M := vertices full x
        let X := fullReserve full x
        let U := slots full x col
        let H := host q r full Z x
        let D := D₀*(n:ℝ)^(q-r)
        Disjoint M X ∧ M⊆full ∧ X⊆full ∧ U⊆M ∧ M.card≤(q.choose r)*U.card ∧
        (∀ c, (slots full x c).card≤U.card) ∧ σ*(n:ℝ)^r≤U.card ∧ U.card≤n^r ∧
        (∀ v∈M, (1-ω)*D≤(Shared.Greedy.through (powersetCard r) H v).card ∧
          ((Shared.Greedy.through (powersetCard r) H v).card:ℝ)≤D) ∧
        (∀ I∈partite q n (r-1), (degree M I:ℝ)≤2*q*μ*n ∧ (degree X I:ℝ)≤2*q*ρ*n) ∧
        (∀ g : Fin q → Fin n, (univ.map (Switch.Partite.order g)).powersetCard r⊆full → α*(n:ℝ)^Fintype.card (Switch.Fresh q A)≤
          (available sw g full Z x).card) ∧ ¬reserveFailure q r n ρ ε x := by
  obtain ⟨α,ap,δs,ds,supply⟩ := switch_supply sw hr rq.le vpos hm
  obtain ⟨σ,sp,δc,dc,classes⟩ := classes hr rq.le hm sm
  refine ⟨α,ap,σ,sp,?_⟩
  intro ω wp
  let θ := min (1/4:ℝ) (ω/4)
  have tp : 0<θ := lt_min (by norm_num) (by positivity)
  have lowθ : θ≤ω/4 := min_le_right .. 
  obtain ⟨δr,dr,regular⟩ := near_regular rq hm tp
  let K := degreeConstant q r μ
  have kp : 0<K := degreeConstant_pos rq.le hm
  have size : (1+θ)*K≤2*K := mul_le_mul_of_nonneg_right (by linarith only [show θ≤1/4 from min_le_left ..]) kp.le
  refine ⟨(1+θ)*K,by positivity,size,min δs (min δc δr),lt_min ds (lt_min dc dr),?_⟩
  intro ρ rp room ε ep
  have inh : 0<Fintype.card (Palette q r) := by simpa only [Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq.le
  have bound : (0:ℝ)<1/8 := by norm_num
  filter_upwards [supply _ bound,classes _ bound,regular _ bound,ridges hr rq.le hm bound,
    ridges hr rq.le rp bound,reserve_bound rq hr ep bound inh] with n avail classSize regs mr xr reserveEst
  intro ζ nn small lam O m Z data
  let full := Bulk.Partite.full r O m lam
  let L := law (Finset (Vertex q n)) (Palette q r) μ ρ hm.le rp.le room inh
  let maskLabel := colourLabels (Palette q r)
  let resLabel : Finset (Outcome (Palette q r)) := {some none}
  have uni : full⊆partite q n r := filter_subset ..
  obtain ⟨x,has,count,reg,maskR,resR,res⟩ := avoid_six L (shortPlacements sw α full Z) (wrongClass (r:=r) σ full)
    (irregular q r μ θ full Z) (ridgeExcess r μ full maskLabel) (ridgeExcess r ρ full resLabel) (reserveFailure q r n ρ ε)
    (avail ρ ζ rp.le room lam O m Z nn (small.trans (min_le_left ..)) data)
    (classSize ρ ζ rp.le room lam O m Z nn (small.trans ((min_le_right ..).trans (min_le_left ..))) data)
    (regs ρ ζ rp.le room lam O m Z nn (small.trans ((min_le_right ..).trans (min_le_right ..))) data)
    (mr _ μ ρ hm.le rp.le room inh full maskLabel uni (colourLabels_mass μ ρ inh))
    (xr _ μ ρ hm.le rp.le room inh full resLabel uni (by simp [resLabel,labelMass,weight]))
    (reserveEst μ ρ hm.le rp.le room)
  haveI : Nonempty (Palette q r) := Fintype.card_pos_iff.mp inh
  obtain ⟨col,maximal,capacity⟩ := largest_class full x
  have masks : marked full maskLabel x=vertices full x := by
    ext f; simp [marked,maskLabel,colourLabels,vertices,eq_comm]
  have reserves : marked full resLabel x=fullReserve full x := by
    ext f; simp [marked,resLabel,fullReserve,reserve]
  have apart : Disjoint (vertices full x) (fullReserve full x) := by
    apply disjoint_left.mpr
    intro f hf hx
    obtain ⟨_,c,eq⟩ := mem_filter.mp hf
    have impossible : (some (some c) : Outcome (Palette q r))=some none := eq.symm.trans (mem_filter.mp (mem_inter.mp hx).2).2
    cases impossible
  refine ⟨x,col,apart,filter_subset ..,inter_subset_left,?_,?_,maximal,?_,?_,?_,?_,?_,res⟩
  · intro f hf
    exact mem_filter.mpr ⟨(mem_inter.mp hf).1,col,(mem_filter.mp (mem_inter.mp hf).2).2⟩
  · simpa only [Palette,Fintype.card_coe,card_ordinary] using capacity
  · exact le_of_not_gt (fun low => count ⟨col,Or.inl low⟩)
  · exact le_of_not_gt (fun high => count ⟨col,Or.inr high⟩)
  · intro v hv
    have bounds : ¬(_ ∨ _) := fun bad => reg ⟨v,hv,bad⟩
    obtain ⟨lo,hi⟩ := not_or.mp bounds
    have scale : 0≤K*(n:ℝ)^(q-r) := mul_nonneg kp.le (by positivity)
    have rel : (1-ω)*(1+θ)≤1-2*θ := by nlinarith only [lowθ,mul_nonneg wp.le tp.le,tp.le]
    refine ⟨?_,?_⟩
    · apply le_trans _ (le_of_not_gt lo)
      convert mul_le_mul_of_nonneg_right rel scale using 1; ring
    · simpa only [K,mul_assoc] using le_of_not_gt hi
  · intro I hi
    rw [←masks,←reserves]
    exact ⟨le_of_not_gt (fun fail => maskR ⟨I,hi,fail⟩),le_of_not_gt (fun fail => resR ⟨I,hi,fail⟩)⟩
  · intro g valid
    exact le_of_not_gt (fun low => has ⟨g,valid,low⟩)

end DesignThresholds.Mask.Partite
