module

public import DesignThresholds.SparseRun
public import DesignThresholds.SparseScales

@[expose] public section
/-! Uniform quantifiers and composition for the sparse filling list. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Filter PartiteBox
open scoped Classical Topology

def RidgeCap {ι V : Type} [Fintype V] (s : ℕ) (C : Rows ι V ℕ) (M : ℝ) :=
  ∀ (T S : Finset ι) (h : S ⊆ T), T.card=s+1 → S.card=s → ∀ v, ((marginal h (C T) v:ℕ):ℝ) ≤ M

def PeakCap {ι V : Type} (r : ℕ) (C : Rows ι V ℕ) (K : ℕ) :=
  ∀ (T : Finset ι), T.card=r → ∀ u,C T u≤K

def SparseLaw (q r D d : ℕ) := ∀ ξ : ℝ, 0<ξ → ∃ ε : ℝ, 0<ε ∧ ∀ K : ℕ,
  ∀ᶠ n : ℕ in atTop, ∀ (ι V : Type) [Fintype ι] [Fintype V], Fintype.card ι=q → Fintype.card V=n →
    ∀ C : Rows ι V ℕ, RidgeCap (r-1) C (ε*n) → PeakCap r C K →
      ∃ L : (ι→V⊕Fin (D*n))→ℕ,SparseList r C L (ξ*n) ((Real.log n)^d)

def StageLaw (q s D d : ℕ) := ∀ b : ℕ, 0<b → ∀ τ : ℝ, 0<τ → ∃ α : ℝ, 0<α ∧ ∀ K : ℕ,
  ∀ᶠ n : ℕ in atTop, ∀ (ι V : Type) [Fintype ι] [Fintype V], Fintype.card ι=q → Fintype.card V=n →
    ∀ (C : Rows ι V ℕ), RidgeCap s C (α*n) → PeakCap (s+1) C K →
    ∀ (p : V→V), (∀ a,(univ.filter (p · = a)).card ≤ b) →
    ∀ (S : Finset ι), ∀ i∉S, Nonempty (StageLists (F := Fin (D*n)) s S i p C
      (τ*n+(Real.log n)^d) ((Real.log n)^d) (τ*n+(Real.log n)^d) ((Real.log n)^d))

namespace SparseList
variable {ι V F F' : Type} [Fintype ι] [Fintype V] [Fintype F] [Fintype F']

theorem mono {r : ℕ} {C : Rows ι V ℕ} {L : (ι→V⊕F)→ℕ} {a b A B : ℝ}
    (h : SparseList r C L a b) (ridge : a≤A) (face : b≤B) : SparseList r C L A B :=
  {h with ridge_bound := fun S hs u => (h.ridge_bound S hs u).trans ridge,
          face_bound := fun S hs u => (h.face_bound S hs u).trans face}

theorem pool_equiv {r : ℕ} {C : Rows ι V ℕ} {L : (ι→V⊕F)→ℕ} {A B : ℝ}
    (h : SparseList r C L A B) (e : F≃F') : ∃ L' : (ι→V⊕F')→ℕ, SparseList r C L' A B := by
  let E := Equiv.sumCongr (Equiv.refl V) e
  let L' := pushBlocks (fun _ : ι => (E : V⊕F→V⊕F')) L
  have row (S : Finset ι) (u : S→V⊕F') :
      project S L' u = project S L (fun j => E.symm (u j)) := by
    have eq : u = mapTuple (fun _ => (E : V⊕F → V⊕F')) S (fun j => E.symm (u j)) :=
      funext fun j => (E.apply_symm_apply (u j)).symm
    exact (congrArg (project S L') eq).trans (embed_degree (fun _ => E.toEmbedding) L S _)
  have fill := embed_fills (fun _ : ι => E.toEmbedding) _ _ h.fills
  rw [push_comp] at fill
  exact ⟨L',fill,fun S sz u => (Nat.cast_le.mpr (row S u).le).trans (h.ridge_bound S sz _),
    fun S sz u => (Nat.cast_le.mpr (row S u).le).trans (h.face_bound S sz _),
    fun S sz u => (row S _).le.trans (h.old_bound S sz u),fun S sz u => (row S _).trans (h.old_zero S sz u)⟩

end SparseList

/-- Add the parents and install all the moves. The pool size and logarithmic
exponent increase by one, independently of the requested sparsity. -/
theorem sparse_of_stages {q s D d : ℕ} (room : s<q) (expPos : 0<d) (stage : StageLaw q s D d) :
    SparseLaw q (s+1) (D+1) (d+1) := by
  intro ξ xp
  let B := denseConstant q (s+1)
  let δ := min (1/10:ℝ) (ξ/(40*(1+B)))
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  have d10 : 10*δ≤1 := by dsimp [δ];linarith only [min_le_left (1/10:ℝ) (ξ/(40*(1+B)))]
  have dξ : 10*δ*(1+B) ≤ ξ/4 := by
    have := (le_div_iff₀ (by positivity : (0:ℝ)<40*(1+B))).mp (min_le_right (1/10:ℝ) (ξ/(40*(1+B))))
    dsimp only [δ];linarith
  obtain ⟨b,bp,scale⟩ := graph_scale dp d10
  let c : ℝ := (q:ℝ)*(b+3)+1
  have cp : 0<c := by dsimp [c]; positivity
  let τ := ξ/(4*c)
  have tp : 0<τ := div_pos xp (by positivity)
  obtain ⟨α,ap,work⟩ := stage b bp τ tp
  let ε := min α (δ/(b:ℝ)^s)
  have eb : ε*(b:ℝ)^s ≤ δ := (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr bp) _)).mp (min_le_right ..)
  have ea : ε≤α := min_le_left ..
  have ep : 0<ε := lt_min ap (div_pos dp (pow_pos (Nat.cast_pos.mpr bp) _))
  refine ⟨ε,ep,fun K => ?_⟩
  let Lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [scale,work K,sparse_growth d (c := c) (show 0<ξ/4 by positivity),
    Lg.eventually_ge_atTop (max 1 (max c ((b:ℝ)^(s+1)*K+B))),
    eventually_ge_atTop 2] with n geometry steps residual big n2
  intro ι V _ _ cq cv C ridge peak
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k,msize,mn,nb,lo,hi⟩ := geometry
  let A := (Tower.graph k).Node
  let m := Fintype.card A
  letI : Nonempty A := Fintype.card_pos_iff.mp (by change 0<Fintype.card (Tower.graph k).Node;omega)
  obtain ⟨f,_,fib⟩ := parent_partition (A := A) (V := V) b (cv ▸ mn) (cv ▸ nb)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := V) (cv ▸ mn)
  let p : V→V := e ∘ f
  have pFib (a : V) : (univ.filter (p · = a)).card ≤ b := by
    by_cases inside : a∈Set.range e
    · obtain ⟨w,rfl⟩ := inside
      simpa [p,e.injective.eq_iff] using fib w
    · have eq : univ.filter (p · = a) = ∅ := by ext v;simp [p,fun z => show e z ≠ a from fun h => inside ⟨z,h⟩]
      simp [eq]
  let g := (Real.log n)^d
  have log1 : 1≤Real.log n := (le_max_left ..).trans big
  have logC : c≤Real.log n := (le_max_left ..).trans ((le_max_right ..).trans big)
  have logK : (b:ℝ)^(s+1)*K+B≤Real.log n := (le_max_right ..).trans ((le_max_right ..).trans big)
  have gp : 0≤g := pow_nonneg (zero_le_one.trans log1) _
  have Kface : (b:ℝ)^(s+1)*K+B ≤ g := logK.trans (by simpa only [pow_one] using pow_le_pow_right₀ log1 (show 1≤d from expPos))
  have pad : (b:ℝ)^s*(ε*n) ≤ m := (by nlinarith only [mul_le_mul_of_nonneg_right eb (Nat.cast_nonneg n : (0:ℝ)≤n)] : (b:ℝ)^s*(ε*n)≤δ*n) |>.trans lo
  obtain ⟨P,fill,peakP,ridgeP,oldP⟩ := terminal_parent (F := Fin (D*n)) k s b (by omega) msize C f e fib peak
    (mul_nonneg ep.le (Nat.cast_nonneg _)) pad (by simpa only [Nat.add_sub_cancel] using! ridge)
  have use := steps ι V cq cv C (fun T S h ht hs u => (ridge T S h ht hs u).trans
    (mul_le_mul_of_nonneg_right ea (Nat.cast_nonneg _))) peak p pFib
  have mr : (1+(B:ℝ))*m ≤ ξ/4*n := by
    nlinarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0≤1+(B:ℝ)),
      mul_le_mul_of_nonneg_right dξ (Nat.cast_nonneg n : (0:ℝ)≤n)]
  have tauNN : 0≤τ*n+g := add_nonneg (mul_nonneg tp.le (Nat.cast_nonneg _)) gp
  obtain ⟨L,h⟩ := sparse_run s b p pFib C tauNN gp tauNN gp use P fill
    (fun S hs u => (Nat.cast_le.mpr (ridgeP S hs u)).trans (by simpa [cq,B,m] using mr))
    (fun S hs u => (Nat.cast_le.mpr (peakP S hs u)).trans (by simpa [cq,B] using Kface)) oldP
  have tc : c*τ=ξ/4 := by dsimp [τ];field_simp
  have rPrice : (q:ℝ)*((1+(b:ℝ))*(τ*n+g)+2*(τ*n+g))+ξ/4*n ≤ ξ*n := by
    calc _ ≤ c*(τ*n)+c*g+ξ/4*n := by dsimp [c]; nlinarith only [mul_nonneg tp.le (Nat.cast_nonneg n : (0:ℝ)≤n),gp]
         _ ≤ _ := by
           rw [←mul_assoc,tc]
           change c*g≤ξ/4*n at residual
           nlinarith only [residual,mul_nonneg xp.le (Nat.cast_nonneg n : (0:ℝ)≤n)]
  have hPrice : (q:ℝ)*((1+(b:ℝ))*g+2*g)+g ≤ (Real.log n)^(d+1) := by
    rw [pow_succ]
    calc _ = c*g := by dsimp [c];ring
         _ ≤ _ := by simpa [g,mul_comm] using mul_le_mul_of_nonneg_right logC gp
  rw [cq] at h
  have eq : Fintype.card (V⊕Fin (D*n))=Fintype.card (Fin ((D+1)*n)) := by simp [cv,add_mul,add_comm]
  exact (h.mono rPrice hPrice).pool_equiv (Fintype.equivOfCardEq eq)

end DesignThresholds.PartiteList
