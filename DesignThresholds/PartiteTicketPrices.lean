module

public import DesignThresholds.PartiteBatchTickets
public import DesignThresholds.PartiteDependencyCosts

@[expose] public section

/-! Uniform prices for every new ticket at a repair. Summing the
lower-dimensional charges requires qn physical vertices, including at
nontransversal deleted subsets. -/
noncomputable section
namespace DesignThresholds.PartiteLift.PlacementPlan
open Finset
open scoped Classical
variable {q h m n : ℕ} (p : PlacementPlan q h m)

def lowPrice : ℝ := (2*max 1 m:ℕ)*(p.A+p.absL 0)+
  (2*p.b:ℕ)*((h+1:ℕ)*p.K*q^h+p.A*m+∑j∈range (h+1),p.absL j)

def retPrice : ℝ := (2*p.b:ℕ)*(m+1:ℕ)

def basePrice : ℝ := (1+(h+1:ℕ)*(q:ℝ)^h)*p.lowPrice

theorem low_nonneg : 0≤p.lowPrice := by
  dsimp [lowPrice]
  have a := p.a0
  have b := p.positive.le
  have c := (p.absorbers.placement.positive 0).le
  have d := sum_nonneg (fun j (_ : j∈range (h+1))=>(p.absorbers.placement.positive j).le)
  positivity

theorem ret_nonneg : 0≤p.retPrice := by dsimp [retPrice];positivity

theorem lower_rates (j : ℕ) (small : j≤h) :
    (2*p.b:ℕ)*(((h+1:ℕ):ℝ)*p.K*q^h+(p.A*m+p.absL j)) ≤ p.lowPrice := by
  have s := single_le_sum (f:=p.absL) (fun i (_:i∈range (h+1))=>(p.absorbers.placement.positive i).le)
    (mem_range.mpr (by omega : j<h+1))
  dsimp [lowPrice]
  have sum := mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (2*p.b) (α:=ℝ))
  have zero := mul_nonneg (Nat.cast_nonneg (2*max 1 m) (α:=ℝ)) (add_nonneg p.a0 (p.absorbers.placement.positive 0).le)
  linarith only [sum,zero]

theorem initial_rate : ((2*max 1 m:ℕ):ℝ)*(p.A+p.absL 0)≤p.lowPrice := by
  apply le_add_of_nonneg_right
  have a := p.a0
  have b := p.positive.le
  have d := sum_nonneg (fun j (_ : j∈range (h+1))=>(p.absorbers.placement.positive j).le)
  positivity

theorem all_lower (qpos : 0<q) {ε : ℝ} (ep : 0≤ε) (D : Finset (Physical q n))
    (rank : ∀S∈D,S.card≤h) :
    (∑S∈D,p.lowPrice*ε*(n:ℝ)^(h+1-S.card))≤
      (h+1:ℕ)*(q:ℝ)^h*(p.lowPrice*ε*(n:ℝ)^(h+1)) := by
  rw [←sum_fiberwise_of_maps_to (t:=range (h+1)) (g:=Finset.card)
    (fun S hs=>mem_range.mpr (Nat.lt_succ_of_le (rank S hs))) (fun S=>p.lowPrice*ε*(n:ℝ)^(h+1-S.card))]
  have bound (j) (hj : j∈range (h+1)) :
      (∑S∈D.filter (fun S=>S.card=j),p.lowPrice*ε*(n:ℝ)^(h+1-S.card))≤
        (q:ℝ)^h*(p.lowPrice*ε*(n:ℝ)^(h+1)) := by
    let level := D.filter (fun S=>S.card=j)
    have sub : level⊆(univ : Physical q n).powersetCard j := fun S hs=>mem_powersetCard.mpr ⟨subset_univ S,(mem_filter.mp hs).2⟩
    have size : level.card≤(univ : Physical q n).card^j := (card_le_card sub).trans (by rw [card_powersetCard];exact Nat.choose_le_pow ..)
    have cap : (level.card:ℝ)≤(q:ℝ)^j*(n:ℝ)^j := by
      simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,mul_pow] using Nat.cast_le (α:=ℝ).mpr size
    have eq (S) (hs : S∈level) : p.lowPrice*ε*(n:ℝ)^(h+1-S.card)=p.lowPrice*ε*(n:ℝ)^(h+1-j) := by rw [(mem_filter.mp hs).2]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
    have fee : 0≤p.lowPrice*ε*(n:ℝ)^(h+1-j) := mul_nonneg (mul_nonneg p.low_nonneg ep) (by positivity)
    apply (mul_le_mul_of_nonneg_right cap fee).trans
    have ranks : j+(h+1-j)=h+1 := Nat.add_sub_of_le (mem_range.mp hj).le
    calc (q:ℝ)^j*n^j*(p.lowPrice*ε*(n:ℝ)^(h+1-j)) = (q:ℝ)^j*(p.lowPrice*ε*((n:ℝ)^j*n^(h+1-j))) := by ring
         _ ≤ _ := by
           rw [←pow_add,ranks]
           exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast qpos) (by have := mem_range.mp hj;omega))
             (mul_nonneg (mul_nonneg p.low_nonneg ep) (by positivity))
  exact (sum_le_sum bound).trans_eq (by simp;ring)

end DesignThresholds.PartiteLift.PlacementPlan
