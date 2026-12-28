module

public import DesignThresholds.MaskCounts
public import DesignThresholds.RootedRate
public import DesignThresholds.BulkExtensions
public import DesignThresholds.LowerTail

@[expose] public section

/-! Uniform concentration for the common coloured mask, including the
rainbow degree through a specified face with a specified colour. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Mask
open Bulk.Product Finset

/-- A single tolerance and load envelope give the same exponent for all
rooted tests, including tests of distinct shapes and with different palettes. -/
theorem count_rate (M w : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ c > (0:ℝ), ∀ {E A C : Type*} [Fintype E] [DecidableEq E] [Fintype C]
      (L : Law (fun _ : E=>Outcome C)) (objs : Finset A)
      (pass : A→(E→Outcome C)→Prop) (need : A→Finset E) (n u : ℕ),
      0<n → 0<u → objs.card≤n^u → (∀ a∈objs,(need a).card≤w) →
      (∀ i,(objs.filter (fun a => i∈need a)).card≤M*n^(u-1)) →
      (∀ a∈objs, ∀ x y, (∀ i∈need a,x i=y i) → (pass a x ↔ pass a y)) →
      prob L (fun x => ε*(n:ℝ)^u≤|((tested objs pass x).card:ℝ)-∑ a∈objs,prob L (pass a)|)
        ≤ 2*Real.exp (-c*n) := by
  obtain ⟨c,hc,rate⟩ := Pattern.rooted_rate (M:=(M:ℝ)+1) (L:=(w:ℝ)+1)
    (by positivity) (by positivity) hε
  refine ⟨c,hc,?_⟩
  intro E A C _ _ _ L objs pass need n u hn hu size width load sees
  obtain ⟨t,ht,small,b⟩ := rate n u hn hu
  let cap := ((M:ℝ)+1)*(n:ℝ)^(u-1)
  have loads (i : E) : ((objs.filter (fun a => i∈need a)).card:ℝ)≤cap := calc
    _ ≤ (M:ℝ)*(n:ℝ)^(u-1) := by exact_mod_cast load i
    _ ≤ _ := by dsimp [cap]; gcongr; linarith
  apply (tested_tail L objs pass need sees w width cap loads (by dsimp [cap]; positivity) ht small _).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_trans _ b)) (by norm_num)
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg t) (by dsimp [cap]; positivity))
  exact mul_le_mul (by exact_mod_cast size) (by linarith) (Nat.cast_nonneg _) (by positivity)

open Filter ReservePattern in
/-- The reserve part of the same physical draw satisfies Lemma 9 at the
original uniform probability. Coordinates of other ranks are disregarded. -/
theorem ordinary_reserve {q r : ℕ} (rq : r<q) (hr : 1≤r) {ε δ : ℝ} (he : 0<ε) (hd : 0<δ)
    {C : Type*} [Fintype C] [DecidableEq C] (inh : 0<Fintype.card C) :
    ∀ᶠ n : ℕ in atTop, ∀ μ ρ : ℝ, ∀ (hm : 0≤μ) (hp : 0≤ρ) (room : μ+ρ≤1),
      prob (law (Finset (Fin n)) C μ ρ hm hp room inh) (fun x =>
        patternCountFailure q r n n (fun R => ordinaryAlphabet R r n) (fun _ _ => True)
          (fun R => ordinaryPool R r n) ρ ε (reserve x ∩ ordinary n r)) ≤ δ := by
  filter_upwards [uniform_pattern_counts rq hr he hd] with n hn
  intro μ ρ hm hp room
  let bad := patternCountFailure q r n n (fun R => ordinaryAlphabet R r n) (fun _ _ => True) (fun R => ordinaryPool R r n) ρ ε
  rw [reserve_events hm hp room inh (fun H => bad (H ∩ ordinary n r)), Bernoulli.prob_inter _ _ (subset_univ _)]
  exact (hn ρ hp (by linarith)).1

def otherFaces {n : ℕ} (r : ℕ) (e B : Finset (Fin n)) := (B.powersetCard r).erase e

/-- Uniform concentration for the number of rainbow blocks at a root whose
colour is specified. Only the other faces of a block participate in the test. -/
theorem ordinary_rainbow_degrees {q r : ℕ} (rq : r<q) {ε : ℝ} (he : 0<ε) :
    ∃ c > (0:ℝ), ∀ (n : ℕ) (C : Type*) [Fintype C] [DecidableEq C]
      (e : Finset (Fin n)) (col : C) (objs : Finset (Finset (Fin n)))
      (μ ρ : ℝ) (hm : 0≤μ) (hp : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card C),
      0<n → e∈ordinary n r → objs⊆star (ordinary n q) e → Fintype.card C=q.choose r →
      prob (law (Finset (Fin n)) C μ ρ hm hp room inh) (fun x =>
        ε*(n:ℝ)^(q-r) ≤ |((tested objs (fun B => rainbow (otherFaces r e B) (univ.erase col)) x).card:ℝ)
          - objs.card*((q.choose r-1).factorial*(μ/Fintype.card C)^(q.choose r-1))|) ≤ 2*Real.exp (-c*n) := by
  obtain ⟨c,hc,rate⟩ := count_rate 1 (q.choose r-1) he
  refine ⟨c,hc,?_⟩
  intro n C _ _ e col objs μ ρ hm hp room inh hn er pool colors
  let L := law (Finset (Fin n)) C μ ρ hm hp room inh
  let need := otherFaces r e
  let pass (B : Finset (Fin n)) := rainbow (need B) (univ.erase col)
  have sz (B) (h : B∈objs) : (need B).card=q.choose r-1 := by
    obtain ⟨br,eb⟩ := mem_filter.mp (pool h)
    rw [show need B=(B.powersetCard r).erase e from rfl,card_erase_of_mem
      (mem_powersetCard.mpr ⟨eb,mem_ordinary.mp er⟩),card_powersetCard,mem_ordinary.mp br]
  have how := card_le_card pool
  rw [card_ordinary_star e ((mem_ordinary.mp er).trans_le rq.le),mem_ordinary.mp er] at how
  have loads (f) : (objs.filter (fun B => f∈need B)).card≤1*n^(q-r-1) := by
    rw [one_mul]
    by_cases ok : f∈ordinary n r ∧ f≠e
    · apply (card_le_card (show objs.filter (fun B => f∈need B) ⊆ star (ordinary n q) (e∪f) from ?_)).trans
        (ordinary_codegree_le er ok.1 (Ne.symm ok.2) rq)
      intro B hb
      obtain ⟨ub,fb⟩ := mem_filter.mp hb
      obtain ⟨br,eb⟩ := mem_filter.mp (pool ub)
      exact mem_filter.mpr ⟨br,union_subset eb (mem_powersetCard.mp (mem_erase.mp fb).2).1⟩
    · have eq : objs.filter (fun B => f∈need B)=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro B hb
        obtain ⟨ne,part⟩ := mem_erase.mp (mem_filter.mp hb).2
        exact ok ⟨mem_ordinary.mpr (mem_powersetCard.mp part).2,ne⟩)
      simp [eq]
  have same (B) (_ : B∈objs) (x y : Finset (Fin n)→Outcome C) (eq : ∀ i∈need B,x i=y i) :
      pass B x ↔ pass B y := by
    constructor <;> rintro ⟨a,ha⟩
    · exact ⟨a,fun i => (eq i i.property).symm.trans (ha i)⟩
    · exact ⟨a,fun i => (eq i i.property).trans (ha i)⟩
  have one (B) (h : B∈objs) : prob L (pass B)=(q.choose r-1).factorial*(μ/Fintype.card C)^(q.choose r-1) := by
    rw [show pass B=rainbow (need B) (univ.erase col) from rfl,rainbow_probability hm hp room inh _ _
      (by rw [sz B h,card_erase_of_mem (mem_univ col),card_univ,colors]),sz B h]
  have result := rate L objs pass need n (q-r) hn (by omega)
    (how.trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)))
    (fun B h => (sz B h).le) loads same
  simpa only [Finset.sum_congr rfl one,sum_const,nsmul_eq_mul,L,pass,need] using result

end DesignThresholds.Mask
