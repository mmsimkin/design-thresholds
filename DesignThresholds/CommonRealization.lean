module

public import DesignThresholds.MaskRegular
public import DesignThresholds.MaskAvailability
public import DesignThresholds.MaskClasses

@[expose] public section

/-! A single realization of the auxiliary mask and reserve on the ordinary
host. All roots, slot vertices, ridge tests, and reserve patterns see this
same realization. -/
noncomputable section
namespace DesignThresholds.Mask
open Bulk.Product Finset Filter
open scoped Classical

theorem avoid_six {E C : Type*} [Fintype E] [DecidableEq E] [Fintype C]
    (L : Law (fun _ : E=>Outcome C)) (a b c d e f : (E→Outcome C)→Prop)
    (ha : prob L a≤1/8) (hb : prob L b≤1/8) (hc : prob L c≤1/8)
    (hd : prob L d≤1/8) (he : prob L e≤1/8) (hf : prob L f≤1/8) :
    ∃ x, ¬a x ∧ ¬b x ∧ ¬c x ∧ ¬d x ∧ ¬e x ∧ ¬f x := by
  let add (A B : (E→Outcome C)→Prop) := prob_le_add L A B (fun x => A x ∨ B x) (fun _ h => h)
  by_contra no
  have hit (x : E→Outcome C) : a x ∨ b x ∨ c x ∨ d x ∨ e x ∨ f x := by
    by_contra missed
    push Not at missed
    exact no ⟨x,missed⟩
  let ab (x : E→Outcome C) := a x ∨ b x ∨ c x ∨ d x ∨ e x ∨ f x
  have total : prob L ab=1 := by
    simp only [prob,ab,ite_eq_left (hit _),←Fintype.prod_sum,L.total,prod_const_one]
  have h := add a (fun x => b x ∨ c x ∨ d x ∨ e x ∨ f x)
  change prob L ab≤_ at h
  rw [total] at h
  linarith only [h,add b (fun x => c x ∨ d x ∨ e x ∨ f x),add c (fun x => d x ∨ e x ∨ f x),
    add d (fun x => e x ∨ f x),add e f,ha,hb,hc,hd,he,hf]

variable {q r : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

def reserveFailure (q r n : ℕ) (ρ ε : ℝ) (x : Finset (Fin n)→Outcome (Palette q r)) :=
  ReservePattern.patternCountFailure q r n n (fun R => ReservePattern.ordinaryAlphabet R r n) (fun _ _ => True)
    (fun R => ReservePattern.ordinaryPool R r n) ρ ε (reserve x∩ordinary n r)

def ordinaryReserve {n q r : ℕ} (full : Finset (Finset (Fin n))) (x : Finset (Fin n)→Outcome (Palette q r)) :=
  full∩reserve x

/-- Section 6 and Lemma 9 on a common physical draw. The slot colour
attains the largest class size. The threshold on n can depend on the
reserve density and the required tolerance in Lemma 9. -/
theorem ordinary_common_realization (sw : Switch.Pattern q r A) (hr:0<r) (rq:r<q)
    (vpos : 0<Fintype.card (Switch.Fresh q A)) {μ : ℝ} (hm:0<μ) :
    ∃ α > (0:ℝ), ∃ σ > (0:ℝ), ∀ ω > (0:ℝ),
    ∃ D₀ > (0:ℝ), D₀≤2*degreeConstant q r μ ∧ ∃ ζ₀ > (0:ℝ), ∀ ρ > (0:ℝ), μ+ρ≤1 → ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ ζ : ℝ, 0≤ζ → ζ≤ζ₀ → ∀ (lam : ℕ) (O : Set (Finset (Fin n))) (m : Finset (Fin n)→ℕ)
      (Z : Finset (Finset (Fin n))), Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z →
      let full := Switch.plus r O m lam
      ∃ (x : Finset (Fin n)→Outcome (Palette q r)) (col : Palette q r),
        let M := vertices full x
        let X := ordinaryReserve full x
        let U := slots full x col
        let H := ordinaryHost q r full Z x
        let D := D₀*(n:ℝ)^(q-r)
        Disjoint M X ∧ M⊆full ∧ X⊆full ∧ U⊆M ∧ M.card≤(q.choose r)*U.card ∧
        (∀ c, (slots full x c).card≤U.card) ∧ σ*(n:ℝ)^r≤U.card ∧ U.card≤n^r ∧
        (∀ v∈M, (1-ω)*D≤(Shared.Greedy.through (powersetCard r) H v).card ∧
          ((Shared.Greedy.through (powersetCard r) H v).card:ℝ)≤D) ∧
        (∀ I∈ordinary n (r-1), (degree M I:ℝ)≤2*μ*n ∧ (degree X I:ℝ)≤2*ρ*n) ∧
        (∀ g : Fin q ↪ Fin n, (univ.map g).powersetCard r⊆full → α*(n:ℝ)^Fintype.card (Switch.Fresh q A)≤
          (available sw g full Z x).card) ∧ ¬reserveFailure q r n ρ ε x := by
  obtain ⟨α,ap,δs,ds,supply⟩ := ordinary_switch_supply sw hr rq.le vpos hm
  obtain ⟨σ,sp,δc,dc,classes⟩ := ordinary_classes hr rq.le hm
  refine ⟨α,ap,σ,sp,?_⟩
  intro ω wp
  let θ := min (1/4:ℝ) (ω/4)
  have tp : 0<θ := lt_min (by norm_num) (by positivity)
  have lowθ : θ≤ω/4 := min_le_right .. 
  obtain ⟨δr,dr,regular⟩ := ordinary_near_regular rq hm tp
  let K := degreeConstant q r μ
  have kp : 0<K := degreeConstant_pos rq.le hm
  have size : (1+θ)*K≤2*K := mul_le_mul_of_nonneg_right (by linarith only [show θ≤1/4 from min_le_left ..]) kp.le
  refine ⟨(1+θ)*K,by positivity,size,min δs (min δc δr),lt_min ds (lt_min dc dr),?_⟩
  intro ρ rp room ε ep
  have inh : 0<Fintype.card (Palette q r) := by simpa only [Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq.le
  have bound : (0:ℝ)<1/8 := by norm_num
  filter_upwards [supply _ bound,classes _ bound,regular _ bound,uniform_ridges hr hm bound,
    uniform_ridges hr rp bound,ordinary_reserve rq hr ep bound inh] with n avail classSize regs mr xr reserveEst
  intro ζ nn small lam O m Z data
  let full := Switch.plus r O m lam
  let L := law (Finset (Fin n)) (Palette q r) μ ρ hm.le rp.le room inh
  let maskLabel := colourLabels (Palette q r)
  let resLabel : Finset (Outcome (Palette q r)) := {some none}
  have uni : full⊆ordinary n r := filter_subset ..
  obtain ⟨x,has,count,reg,maskR,resR,res⟩ := avoid_six L (shortPlacements sw α full Z) (smallClass (r:=r) σ full)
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
  have reserves : marked full resLabel x=ordinaryReserve full x := by
    ext f; simp [marked,resLabel,ordinaryReserve,reserve]
  have apart : Disjoint (vertices full x) (ordinaryReserve full x) := by
    apply disjoint_left.mpr
    intro f hf hx
    obtain ⟨_,c,eq⟩ := mem_filter.mp hf
    have impossible : (some (some c) : Outcome (Palette q r))=some none := eq.symm.trans (mem_filter.mp (mem_inter.mp hx).2).2
    cases impossible
  refine ⟨x,col,apart,filter_subset ..,inter_subset_left,?_,?_,maximal,?_,?_,?_,?_,?_,res⟩
  · intro f hf
    exact mem_filter.mpr ⟨(mem_inter.mp hf).1,col,(mem_filter.mp (mem_inter.mp hf).2).2⟩
  · simpa only [Palette,Fintype.card_coe,card_ordinary] using capacity
  · exact le_of_not_gt (fun low => count ⟨col,low⟩)
  · apply (card_le_card (inter_subset_left.trans uni)).trans
    rw [card_ordinary]; exact Nat.choose_le_pow .. 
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

end DesignThresholds.Mask
