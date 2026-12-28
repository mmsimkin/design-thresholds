module

public import DesignThresholds.SparseLaw

@[expose] public section
/-! Rank induction for the private link lists and their shared physical pool. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Filter
open scoped Classical Topology

theorem stage_zero (q : ℕ) : StageLaw q 0 1 1 := by
  intro b bp τ tp
  refine ⟨τ,tp,fun K => ?_⟩
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually_ge_atTop ((b:ℝ)*K)] with n huge
  intro ι V _ _ _ cv C ridge peak p fib S i _
  let C' := pushRows (maskFold S p) C
  let cap := (b:ℝ)*K
  have room : Fintype.card V ≤ Fintype.card (Fin (1*n)) := by simp [cv]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
  have per (a : V) : ((linkRows i a C' ∅ emptyAssign:ℕ):ℝ) ≤ cap := by
    apply Nat.cast_le.mpr (push_peak _ (masked_fibers p b bp fib S) C peak (upType i ∅) (by simp [up_card]) _) |>.trans
    simp [cap]
  have total : ((∑ a, linkRows i a C' ∅ emptyAssign:ℕ):ℝ) ≤ τ*n := by
    rw [total_link]
    simpa using push_ridge _ (masked_fibers p b bp fib S) C (mul_nonneg tp.le (Nat.cast_nonneg _))
      ridge (show offType i ∅ ⊆ upType i ∅ from subset_insert ..)
      (by simp [up_card]) (by simp [offType]) ((offEquiv i ∅).symm emptyAssign)
  obtain ⟨L,proper,ridges,faces⟩ := empty_link_lists i C' e (by positivity : 0≤cap) per total
  have capH : cap ≤ (Real.log n)^1 := by simpa [cap] using huge
  have add := mul_nonneg tp.le (Nat.cast_nonneg n : (0:ℝ)≤n)
  have logNN : 0≤(Real.log n)^1 := (by positivity : 0≤cap).trans capH
  exact ⟨⟨L,fun a => (proper a).mono (by linarith) capH,
    fun T h u => (ridges T h u).trans (by linarith),
    fun T h u => (faces T h u).trans capH⟩⟩

theorem other_order {ι : Type} [Fintype ι] (i : ι) : Fintype.card (Other i)=Fintype.card ι-1 := by
  have one : Fintype.card {j : ι // j=i} = 1 := Fintype.card_unique
  exact (Fintype.card_subtype_compl (fun j : ι => j=i)).trans (by rw [one])

theorem stage_succ {q h D d : ℕ} (ranks : h+1<q) (poolpos : 0<D)
    (ind : SparseLaw (q-1) (h+1) D d) : StageLaw q (h+1) D (d+2) := by
  intro b bp τ tp
  let A : ℝ := (D+1:ℕ)^h
  have ap : 0<A := by dsimp [A];positivity
  let γ := τ/(4*(A+1))
  have gp : 0<γ := div_pos tp (by positivity)
  have small : (2*A+1)*γ ≤ τ := by
    have eq : 4*(A+1)*γ=τ := by dsimp [γ];field_simp
    nlinarith only [eq,mul_nonneg ap.le gp.le,gp.le]
  obtain ⟨δ,dp,ih⟩ := ind γ gp
  let α := min δ γ / (b:ℝ)^(h+1)
  have alphaPos : 0<α := div_pos (lt_min dp gp) (pow_pos (Nat.cast_pos.mpr bp) _)
  have ratio : (b:ℝ)^(h+1)*α = min δ γ := by dsimp only [α];field_simp
  refine ⟨α,alphaPos,fun K => ?_⟩
  let c : ℝ := 2*(A*γ+γ)
  let coeff : ℝ := 2*q+1
  have cc : 0≤c := by dsimp [c];positivity
  have coeffPos : 0≤coeff := by dsimp [coeff];positivity
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ih (b^(h+2)*K),eventually_ge_atTop (D+2),
    lim.eventually_ge_atTop (max 1 (c+coeff))] with n induct room huge
  intro ι V _ _ cq cv C ridge peak p fib S i _
  have n2 : 2≤n := by omega
  have pool : n≤Fintype.card (Fin (D*n)) := by simpa using Nat.le_mul_of_pos_left n poolpos
  letI : Nonempty (Fin (D*n)) := Fintype.card_pos_iff.mp (by omega)
  let C' := pushRows (maskFold S p) C
  let H := (Real.log n)^d
  let g := (Real.log n)^(d+2)
  have log1 : 1≤Real.log n := (le_max_left ..).trans huge
  have cg : c+coeff≤Real.log n := (le_max_right ..).trans huge
  have hp : 0<H := pow_pos (zero_lt_one.trans_le log1) d
  have gpos : 0≤g := pow_nonneg (zero_le_one.trans log1) _
  have fibers := masked_fibers p b bp fib S
  have ridge' : RidgeCap (h+1) C' (min δ γ*n) := by
    intro T U sub ht hu v
    convert push_ridge _ fibers C (mul_nonneg alphaPos.le (Nat.cast_nonneg _)) ridge sub ht hu v using 1
    rw [←mul_assoc,ratio]
  have peak' : PeakCap (h+2) C' (b^(h+2)*K) := push_peak _ fibers C peak
  have ord : Fintype.card (Other i)=q-1 := (other_order i).trans (by rw [cq])
  have valid (a : V) : ∃ L : (Other i→V⊕Fin (D*n))→ℕ,
        SparseList (h+1) (linkRows i a C') L (γ*n) H := by
    apply induct (Other i) V ord cv (linkRows i a C')
    · simp only [Nat.add_sub_cancel]
      intro T U sub ht hu v
      rw [marginal_link]
      exact (ridge' _ _ _ (by rw [up_card,ht]) (by rw [up_card,hu]) _).trans
        (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))
    · intro T ht v;exact peak' _ (by rw [up_card,ht]) _
  choose L good using valid
  have alphabet : (Fintype.card (V⊕Fin (D*n)):ℝ) ≤ (D+1:ℕ)*n := by simp [cv,add_mul,add_comm]
  obtain ⟨W,installed,r,hload⟩ := shared_link_lists (F := Fin (D*n)) i h n C' L
    (D := (D+1:ℕ)) (by exact_mod_cast (show 1≤D+1 by omega)) gp.le gp.le hp (by omega) cv.le alphabet pool
    (by omega) good (fun T U sub ht hu v => (ridge' T U sub ht hu v).trans
        (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)))
  have size : Fintype.card V+Fintype.card (Fin (D*n))+1 ≤ n^2 := by
    simp [cv];nlinarith only [Nat.mul_le_mul_right n room,n2]
  have logBound : Real.log ((Fintype.card (Sharing.Test (Other i) V (Fin (D*n))):ℝ)+1) ≤ coeff * Real.log n := by
    simpa [coeff] using sharing_log q n n2 (ord.le.trans (Nat.sub_le ..)) size
  have power : 1≤H*Real.log n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ log1) log1
  have paid : c+H*Real.log ((Fintype.card (Sharing.Test (Other i) V (Fin (D*n))):ℝ)+1) ≤ g := by
    calc _ ≤ c*(H*Real.log n)+H*(coeff*Real.log n) := add_le_add
             (by simpa using mul_le_mul_of_nonneg_left power cc) (mul_le_mul_of_nonneg_left logBound hp.le)
         _ = (c+coeff)*(H*Real.log n) := by ring
         _ ≤ Real.log n*(H*Real.log n) := mul_le_mul_of_nonneg_right cg (zero_le_one.trans power)
         _ = g := by dsimp [g,H];rw [pow_add];ring
  have Hle : H ≤ g := pow_le_pow_right₀ log1 (by omega : d≤d+2)
  have gamma : γ ≤ τ := by nlinarith only [small,mul_nonneg ap.le gp.le]
  refine ⟨⟨W,fun a => (installed a).mono ((mul_le_mul_of_nonneg_right gamma (Nat.cast_nonneg n)).trans
      (le_add_of_nonneg_right gpos)) Hle,?_,?_⟩⟩
  · intro T ht u
    refine (r T ht u).trans ?_
    change (2*A*γ+γ)*n + _ ≤ τ*n+g
    have budget := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n : (0:ℝ)≤n)
    nlinarith only [budget,paid,cc]
  · intro T ht u;exact (hload T ht u).trans paid

end DesignThresholds.PartiteList
