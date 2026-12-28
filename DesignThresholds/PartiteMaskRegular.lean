module

public import DesignThresholds.PartiteMaskHost
public import DesignThresholds.MaskRegular

@[expose] public section

/-! Simultaneous near-regularity of the physical transversal rainbow host. -/
noncomputable section
namespace DesignThresholds.Mask.Partite
open Finset Bulk.Partite Bulk.Product Filter
open scoped Classical

def otherFaces {q n : ℕ} (r : ℕ) (e B : Finset (Vertex q n)) := (B.powersetCard r).erase e

/-- Uniform concentration for the number of rainbow blocks at a root whose
colour is specified. Only the other faces of a block participate in the test. -/
theorem rainbow_degrees {q r : ℕ} (rq : r<q) {ε : ℝ} (he : 0<ε) :
    ∃ c > (0:ℝ), ∀ (n : ℕ) (C : Type*) [Fintype C] [DecidableEq C]
      (e : Finset (Vertex q n)) (col : C) (objs : Finset (Finset (Vertex q n)))
      (μ ρ : ℝ) (hm : 0≤μ) (hp : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card C),
      0<n → e∈partite q n r → objs⊆star (partite q n q) e → Fintype.card C=q.choose r →
      prob (law (Finset (Vertex q n)) C μ ρ hm hp room inh) (fun x =>
        ε*(n:ℝ)^(q-r) ≤ |((tested objs (fun B => rainbow (otherFaces r e B) (univ.erase col)) x).card:ℝ)
          - objs.card*((q.choose r-1).factorial*(μ/Fintype.card C)^(q.choose r-1))|) ≤ 2*Real.exp (-c*n) := by
  obtain ⟨c,hc,rate⟩ := count_rate 1 (q.choose r-1) he
  refine ⟨c,hc,?_⟩
  intro n C _ _ e col objs μ ρ hm hp room inh hn er pool colors
  let L := law (Finset (Vertex q n)) C μ ρ hm hp room inh
  let need := otherFaces r e
  let pass (B : Finset (Vertex q n)) := rainbow (need B) (univ.erase col)
  have sz (B) (h : B∈objs) : (need B).card=q.choose r-1 := by
    obtain ⟨br,eb⟩ := mem_filter.mp (pool h)
    rw [show need B=(B.powersetCard r).erase e from rfl,card_erase_of_mem
      (mem_powersetCard.mpr ⟨eb,(mem_partite.mp er).1⟩),card_powersetCard,(mem_partite.mp br).1]
  have how := card_le_card pool
  rw [card_partite_face_star er] at how
  have loads (f) : (objs.filter (fun B=>f∈need B)).card≤1*n^(q-r-1) := by
    rw [one_mul]
    by_cases has : (objs.filter (fun B=>f∈need B)).Nonempty
    · obtain ⟨B,hB⟩ := has
      obtain ⟨obj,face⟩ := mem_filter.mp hB
      obtain ⟨ne,edge⟩ := mem_erase.mp face
      obtain ⟨fb,fr⟩ := mem_powersetCard.mp edge
      have legal : f∈partite q n r := fr ▸ downward (mem_filter.mp (pool obj)).1 fb
      apply (card_le_card (show objs.filter (fun B=>f∈need B)⊆star (partite q n q) e∩star (partite q n q) f from ?_)).trans
        (card_partite_codegree_le er legal ne.symm)
      intro t ht
      obtain ⟨ok,uses⟩ := mem_filter.mp ht
      exact mem_inter.mpr ⟨pool ok,mem_filter.mpr ⟨(mem_filter.mp (pool ok)).1,(mem_powersetCard.mp (mem_erase.mp uses).2).1⟩⟩
    · simp [not_nonempty_iff_eq_empty.mp has]
  have same (B) (_ : B∈objs) (x y : Finset (Vertex q n)→Outcome C) (eq : ∀ i∈need B,x i=y i) :
      pass B x ↔ pass B y := by
    constructor <;> rintro ⟨a,ha⟩
    · exact ⟨a,fun i => (eq i i.property).symm.trans (ha i)⟩
    · exact ⟨a,fun i => (eq i i.property).trans (ha i)⟩
  have one (B) (h : B∈objs) : prob L (pass B)=(q.choose r-1).factorial*(μ/Fintype.card C)^(q.choose r-1) := by
    rw [show pass B=rainbow (need B) (univ.erase col) from rfl,rainbow_probability hm hp room inh _ _
      (by rw [sz B h,card_erase_of_mem (mem_univ col),card_univ,colors]),sz B h]
  have result := rate L objs pass need n (q-r) hn (by omega)
    how
    (fun B h => (sz B h).le) loads same
  simpa only [Finset.sum_congr rfl one,sum_const,nsmul_eq_mul,L,pass,need] using result

def degreeConstant (q r : ℕ) (μ : ℝ) : ℝ :=
  (q.choose r-1).factorial*(μ/q.choose r)^(q.choose r-1)

theorem degreeConstant_pos {q r : ℕ} (rq : r≤q) {μ : ℝ} (hp : 0<μ) : 0<degreeConstant q r μ := by
  have h : 0<(q.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos rq)
  unfold degreeConstant
  positivity

def irregular {n : ℕ} (q r : ℕ) (μ θ : ℝ) (full Z : Finset (Finset (Vertex q n)))
    (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
  ∃ e∈vertices full x, let H := host q r full Z x
    let k := degreeConstant q r μ*(n:ℝ)^(q-r)
    let size : ℝ := (Shared.Greedy.through (powersetCard r) H e).card
    size<(1-2*θ)*k ∨ (1+θ)*k<size

/-- For every prescribed tolerance one small input defect density works before
the instance is known. All vertex degrees of the realised physical host lie
in the same deterministic relative interval, except with probability at most η. -/
theorem near_regular {q r : ℕ} (rq:r<q) {μ θ : ℝ} (hm : 0<μ) (ht : 0<θ) :
    ∃ δ₀ > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (ρ ζ : ℝ) (hp : 0≤ρ) (room : μ+ρ≤1) (lam : ℕ) (O : Set (Finset (Vertex q n)))
        (m : Finset (Vertex q n)→ℕ) (Z : Finset (Finset (Vertex q n))), 0≤ζ → ζ≤δ₀ →
        Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z →
        prob (law (Finset (Vertex q n)) (Palette q r) μ ρ hm.le hp room
          (by simpa only [Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq.le))
          (irregular q r μ θ (Bulk.Partite.full r O m lam) Z) ≤ η := by
  let π : ℝ := (q.choose r-1).factorial*(μ/q.choose r)^(q.choose r-1)
  let K := degreeConstant q r μ
  have kp : 0<K := degreeConstant_pos rq.le hm
  have piPos : 0<π := by
    have hc : 0<(q.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos rq.le)
    dsimp [π]; positivity
  have colors : Fintype.card (Palette q r)=q.choose r := by simp [Palette]
  have inh : 0<Fintype.card (Palette q r) := colors ▸ Nat.choose_pos rq.le
  obtain ⟨c,hc,rate⟩ := rainbow_degrees rq (mul_pos ht kp)
  obtain ⟨δ₀,dp,N,strong⟩ := Bulk.Partite.uniform_strong_blocks q r ht
  refine ⟨δ₀,dp,?_⟩
  intro η ηp
  have tail := Pattern.polynomial_root_tail r (2*(q.choose r:ℝ)^2) hc
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,tail.eventually_lt_const ηp] with n hn hn1 tiny
  intro ρ ζ hp room lam O m Z non small data
  let full := Bulk.Partite.full r O m lam
  let L := law (Finset (Vertex q n)) (Palette q r) μ ρ hm.le hp room inh
  let objs (e) := Bulk.Partite.strongBlocks q r e O m lam ∅ Z
  let choices := (partite q n r) ×ˢ (univ : Finset (Palette q r))
  let bad (i : Finset (Vertex q n) × Palette q r) (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
    θ*K*(n:ℝ)^(q-r) ≤ |((tested (objs i.1) (fun B => rainbow (otherFaces r i.1 B) (univ.erase i.2)) x).card:ℝ)
      -(objs i.1).card*π|
  have pool (e) : objs e⊆star (partite q n q) e := fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have each (i) (hi:i∈choices) : prob L (bad i)≤2*Real.exp (-c*n) := by
    simpa only [bad,colors,π,K] using (rate n (Palette q r) i.1 i.2 (objs i.1) μ ρ hm.le hp room inh hn1
      (mem_product.mp hi).1 (pool _) colors)
  have incl (x) (fail : irregular q r μ θ full Z x) : ∃ i∈choices,bad i x := by
    obtain ⟨e,ev,fail⟩ := fail
    obtain ⟨ef,col,ec⟩ := mem_filter.mp ev
    have er := (mem_filter.mp ef).1
    have same := rooted_host O m Z x ef ec colors.symm
    change Shared.Greedy.through (powersetCard r) (host q r full Z x) e=tested (objs e) (fun B=>rainbow (otherFaces r e B) (univ.erase col)) x at same
    have lo := strong n hn ζ non small lam O m ∅ Z data (empty_subset _) (fun I _ => by simp [degree]; positivity)
      e er (mem_filter.mp ef).2.1
    have up := Nat.cast_le (α:=ℝ).mpr (card_le_card (pool e))
    rw [card_partite_face_star er] at up
    let v : ℝ := (n:ℝ)^(q-r)
    have lower : (1-θ)*(K*v)≤(objs e).card*π := by
      apply le_trans _ (mul_le_mul_of_nonneg_right lo piPos.le)
      dsimp only [K,degreeConstant,v,π];ring_nf;exact le_rfl
    have upper : ((objs e).card:ℝ)*π≤K*v := by
      apply (mul_le_mul_of_nonneg_right up piPos.le).trans_eq
      dsimp only [K,degreeConstant,π,v]; push_cast;ring
    refine ⟨(e,col),mem_product.mpr ⟨er,mem_univ _⟩,?_⟩
    change θ*K*v ≤ |(_ : ℝ)-_| 
    change (_:ℝ)<(1-2*θ)*(K*v) ∨ (1+θ)*(K*v)<_ at fail
    rw [same] at fail
    rcases fail with low|high
    · apply le_trans _ (neg_le_abs _)
      linarith only [low,lower]
    · apply le_trans _ (le_abs_self _)
      linarith only [high,upper]
  have summed := (prob_cover L choices _ bad incl).trans (sum_le_sum each)
  apply summed.trans (le_trans _ tiny.le)
  rw [sum_const,nsmul_eq_mul,show choices.card=((q.choose r)*n^r)*(q.choose r) by
    dsimp only [choices];rw [card_product,card_partite,card_univ,colors]]
  push_cast
  ring_nf;exact le_rfl

end DesignThresholds.Mask.Partite
