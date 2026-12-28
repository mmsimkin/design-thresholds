module

public import DesignThresholds.BulkBaseline
public import DesignThresholds.BulkCorrection

@[expose] public section

/-! Exact nonnegative fractional weights for the ordinary logarithmic bulk
packing. The initial multiplicative weights are corrected on clean gadgets,
using the public RefinedAbsorption real gadget identity. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Bulk.Fractional
open RefinedAbsorption

/-- For every fixed q>r and λ>0 the tolerance, weight ceiling and minimum
order precede the ordinary instance. Weights are supported on permitted
positive-demand blocks. Every physical r-face receives its exact residual
demand, including a zero-demand face. -/
theorem ordinary_weights {q r lam : ℕ} (rq : r < q) (lp : 0 < lam) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
    ∀ (O : Set (Finset (Fin n))) (m : Finset (Fin n) → ℕ) (Y Z : Finset (Finset (Fin n))),
    Robust.Instance (ordinary n) {Finset.univ} q r lam n δ O m Z →
    Y ⊆ ordinary n r → (∀ I ∈ ordinary n (r-1), (degree Y I:ℝ) ≤ δ*n) →
    ∃ w : Finset (Fin n) → ℝ,
      (∀ t, 0 ≤ w t ∧ w t ≤ C/(n:ℝ)^(q-r)) ∧ (∀ t,t ∉ blocks q r m Y Z → w t=0) ∧
      ∀ f ∈ ordinary n r, ∑ t ∈ star (ordinary n q) f,w t = residual m Y f := by
  classical
  let s := q-r
  let F := (s.factorial:ℝ)
  let low := F/(lam:ℝ)^(q.choose r-1)
  let high := F*(lam:ℝ)^(q.choose r)
  let K := (lam:ℝ)*(2*q.factorial)*gadgetBound q r*(2:ℝ)^(q+r)
  have fp : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have loPos : 0 < low := by dsimp [low]; positivity
  have hiPos : 0 < high := by dsimp [high]; positivity
  have kn : 0 ≤ K := by dsimp [K]; positivity [gadgetBound_nonneg q r]
  let ε := low/(K+1)
  have ep : 0 < ε := by dsimp [ε]; positivity
  have eps : ε*K ≤ low := by dsimp [ε]; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; nlinarith only [loPos]
  obtain ⟨d₁,h₁,N₁,strong⟩ := Extension.uniform_strong_blocks rq.le ep
  obtain ⟨d₂,h₂,N₂,many⟩ := gadget_density rq.le
  refine ⟨min d₁ d₂,high+low,lt_min h₁ h₂,add_pos hiPos loPos,max 1 (max N₁ N₂),?_⟩
  intro n hn δ hδ small O m Y Z data yr sparse
  have np : 0 < n := by omega
  have ns : 0 < (n:ℝ)^s := by positivity
  have nq : 0 < (n:ℝ)^q := by positivity
  have nr : 0 < (n:ℝ)^r := by positivity
  let E := faces r m Y
  let H := blocks q r m Y Z
  let G := gadgets q r O m lam Y Z
  let v := baseline q r lam m Y
  let err (f) := (residual m Y f:ℝ)-∑ t ∈ star H f,v t
  have ranks : E ⊆ ordinary n r := filter_subset ..
  have permitted : H ⊆ ordinary n q := (filter_subset ..).trans sdiff_subset
  have legal (f) (hf : f∈E) (W) (hw : W ∈ G f) := gadget_geometry lp hf hw
  have gsize := many n (by omega) δ hδ (small.trans (min_le_right ..)) lam O m Y Z data yr sparse
  have gpos (f) (hf : f∈E) : 0 < ((G f).card:ℝ) := (div_pos nq (by positivity)).trans_le (gsize f hf)
  have ecap (f) (hf : f∈E) : 0 ≤ err f ∧ err f ≤ ε*lam := by
    have mf : m f≠0 := fun hz => by
      have p := (mem_filter.mp hf).2
      simp [residual,hz] at p
    have count := strong n (by omega) δ hδ (small.trans (min_le_left ..)) lam O m Y Z data yr sparse f
      (ranks hf) (data.supported f mf).2
    obtain ⟨down,up⟩ := baseline_row rq.le lp np data.bounded hf count
    refine ⟨sub_nonneg.mpr up,?_⟩
    have scale := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
      ((Nat.sub_le ..).trans (data.bounded f)) : (residual m Y f:ℝ) ≤ (lam:ℝ)) ep.le
    change (residual m Y f:ℝ)-_ ≤ _
    linarith only [down,scale]
  let c := ε*lam*(2*q.factorial)/(n:ℝ)^q
  have cp : 0 ≤ c := by dsimp [c]; positivity
  have cap (f) (hf : f∈E) : |err f/(G f).card| ≤ c := by
    rw [abs_of_nonneg (div_nonneg (ecap f hf).1 (gpos f hf).le)]
    calc _ ≤ (ε*lam)/((n:ℝ)^q/(2*q.factorial)) := div_le_div₀ (by positivity) (ecap f hf).2 (by positivity) (gsize f hf)
         _ = _ := by dsimp [c]; field_simp
  let a := adjustment q r E G err
  have adj (Q) (hq : Q∈H) : |a Q| ≤ low/(n:ℝ)^s := by
    have h := adjustment_bound E G err ranks (fun e he W hw => (legal e he W hw).1) cp cap (mem_ordinary.mp (permitted hq))
    apply h.trans
    calc c*gadgetBound q r*((2:ℝ)^(q+r)*(n:ℝ)^r) = ε*K/(n:ℝ)^s := by
           dsimp [c,K]
           rw [show (n:ℝ)^q = (n:ℝ)^r*(n:ℝ)^s by rw [← pow_add]; congr 1; dsimp [s]; omega]
           field_simp
         _ ≤ _ := div_le_div_of_nonneg_right eps ns.le
  let w (Q : Finset (Fin n)) := if Q∈H then v Q+a Q else 0
  refine ⟨w,?_,fun t ht => ite_eq_right ht,?_⟩
  · intro t
    by_cases ht : t∈H
    · have b := baseline_bounds lp np data.bounded ht
      have vl : low/(n:ℝ)^s ≤ v t := by
        change F/(lam:ℝ)^_/(n:ℝ)^s ≤ _
        rw [div_div,mul_comm ((lam:ℝ)^_)]
        exact b.1
      have vu : v t ≤ high/(n:ℝ)^s := b.2
      obtain ⟨al,au⟩ := abs_le.mp (adj t ht)
      dsimp only [w]; rw [ite_eq_left ht]
      constructor
      · linarith only [vl,al]
      · rw [add_div]; exact add_le_add vu au
    · rw [show w t=0 from ite_eq_right ht]
      exact ⟨le_rfl,div_nonneg (add_pos hiPos loPos).le ns.le⟩
  · intro f fr
    have hsub : star H f ⊆ star (ordinary n q) f := filter_subset_filter _ permitted
    have restrict : ∑ Q ∈ star (ordinary n q) f,w Q = ∑ Q ∈ star H f,w Q := by
      symm
      apply sum_subset hsub
      intro Q hQ notHit
      exact ite_eq_right (fun h => notHit (mem_filter.mpr ⟨h,(mem_filter.mp hQ).2⟩))
    rw [restrict]
    by_cases live : f∈E
    · have row := adjustment_row rq.le E H G err ranks permitted legal live (Finset.card_pos.mp (Nat.cast_pos.mp (gpos f live)))
      have eq : (∑ Q ∈ star H f,w Q) = ∑ Q ∈ star H f,(v Q+a Q) :=
        sum_congr rfl fun Q hQ => ite_eq_left (mem_filter.mp hQ).1
      rw [eq,sum_add_distrib]
      change _ + (∑ Q ∈ star H f,adjustment q r E G err Q) = _
      rw [row]; dsimp only [err]; ring
    · have none : star H f = ∅ := eq_empty_iff_forall_notMem.mpr (fun Q hQ =>
        live ((mem_filter.mp (mem_filter.mp hQ).1).2 (mem_powersetCard.mpr ⟨(mem_filter.mp hQ).2,mem_ordinary.mp fr⟩)))
      have z : residual m Y f=0 := Nat.eq_zero_of_not_pos (fun h => live (mem_filter.mpr ⟨fr,h⟩))
      simp [none,z]

end DesignThresholds.Bulk.Fractional
