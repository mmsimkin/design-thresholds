module

public import DesignThresholds.PhysicalCopyStage
public import DesignThresholds.CompactRooted

@[expose] public section

/-! The second sparse physical placement in the ordinary template. Each
absorber is charged to a simple physical copy face of its abstract candidate. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Signed Replacement RefinedAbsorption

def piece {n : ℕ} (r : ℕ) (J : Site n→Finset (Site n)) (t : Site n) :=
  (t.powersetCard r).biUnion J

def oldPiece {n : ℕ} (r : ℕ) (J : Site n→Finset (Site n)) (t : Site n) :=
  (piece r J t).biUnion id

def copyRows {n : ℕ} (D : Finset (Site n)) (J : Site n→Finset (Site n)) (S : Site n) : Weights (Fin n) :=
  if S∈D then Copies.indicator (J S) else 0

private theorem signed_indicator {n r : ℕ} (F : Finset (Site n)) (rank : F⊆ordinary n r) (C : Site n) :
    signedDegree Finset.univ r (Copies.indicator F) C=degree F C := by
  classical
  simp only [signedDegree,Copies.indicator,apply_ite Int.natAbs,Int.natAbs_one,Int.natAbs_zero,← Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,mul_one,degree]
  congr 1
  ext I
  simp only [star,Finset.mem_filter]
  exact ⟨fun m => ⟨m.2,m.1.2⟩,fun m => ⟨⟨rank m.1,m.2⟩,m.1⟩⟩

private theorem copy_degree {n r : ℕ} (D : Finset (Site n)) (J : Site n→Finset (Site n)) (rankD : D⊆ordinary n r)
    (rank : ∀ S∈D, J S⊆ordinary n r) (dis : ∀ S∈D, ∀ T∈D, S≠T → Disjoint (J S) (J T)) (C : Site n) :
    (∑ S∈ordinary n r, (signedDegree Finset.univ r (copyRows D J S) C:ℝ)) = degree (D.biUnion J) C := by
  classical
  rw [← Nat.cast_sum]
  apply congrArg Nat.cast
  rw [← Finset.sum_subset rankD (fun S _ no => by simp [copyRows,no,signedDegree])]
  have eq (S) (hs:S∈D) : signedDegree Finset.univ r (copyRows D J S) C=degree (J S) C := by
    rw [copyRows,ite_eq_left hs,signed_indicator _ (rank S hs)]
  rw [Finset.sum_congr rfl eq]
  unfold degree
  rw [Finset.filter_biUnion,Finset.card_biUnion]
  intro S hs T ht ne
  exact Finset.disjoint_of_subset_left (Finset.filter_subset ..)
    (Finset.disjoint_of_subset_right (Finset.filter_subset ..) (dis S hs T ht ne))

/-- Bounds chosen once for every candidate, followed by its concrete compact
rooted pattern with both decomposition states. -/
theorem copy_absorber_patterns (q h w : ℕ) (rq : h+1<q) :
    ∃ b N : ℕ, ∀ {n w' : ℕ} {X Y forbidden : Finset (Site n)} {good : Site n→Prop}
      {P row : Site n→Weights (Fin n)} {J : Site n→Finset (Site n)} {B : ℕ→ℝ} {ε : ℝ},
    CopySystem q h w' X Y forbidden good P J row B ε → w'≤w →
    ∀ t : Site n, t.card=q → t.powersetCard (h+1)⊆X∪Y →
    Nonempty (CompactRooted (oldPiece (h+1) J t) (piece (h+1) J t) q (h+1) N b) := by
  obtain ⟨b,N,build⟩ := ordinary_compact_rooted q (h+1) ((q.choose (h+1)*w)*(h+1)) (by omega) rq
  refine ⟨b,N,?_⟩
  intro n w' X Y forbidden good P row J B ε sys within t sz supported
  obtain ⟨rank,_,bound,div⟩ := sys.candidate t sz supported
  refine build (Fin n) _ _ (bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ within))) (fun I hi => ?_) ?_
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_biUnion_of_mem id hi,mem_ordinary.mp (rank hi)⟩
  · intro C small
    have con := div C.card small C (mem_ordinary.mpr rfl)
    rw [indicator_incidence _ rank] at con
    exact con

def extraPattern {n q r N b : ℕ} (live : Finset (Site n)) (J : Site n→Finset (Site n))
    (compact : ∀ t∈live, CompactRooted (oldPiece r J t) (piece r J t) q r N b) (t : Site n) :
    Finset (NamedSet (Fin N) (Fin n)) :=
  if m:t∈live then (compact t m).pattern else ∅

/-- Both local states are realized for the very same physical addition,
which avoids every copy face and every other physical addition. -/
structure Installed {n : ℕ} (q h b : ℕ) (D live forbidden : Finset (Site n)) (J : Site n→Finset (Site n))
    (good : Site n→Prop) (extra off on : Site n→Finset (Site n)) (B : ℕ→ℝ) (ε : ℝ) : Prop where
  inactive : ∀ t∈live, IsDecomposition q (h+1) (extra t) (off t)
  active : ∀ t∈live, IsDecomposition q (h+1) (piece (h+1) J t ∪ extra t) (on t)
  width : ∀ t∈live, (extra t).card≤b ∧ (off t).card≤b ∧ (on t).card≤b
  disjoint : ∀ t∈live, ∀ u∈live, t≠u → Disjoint (extra t) (extra u)
  avoids : ∀ t∈live, Disjoint (extra t) (D.biUnion J)
  legal : ∀ t∈live, ∀ R∈extra t, R.card=h+1 ∧ R∉forbidden ∧ ∀ C⊆R, C.card≤h → good C
  degrees : ∀ C : Site n, C.card≤h → (degree (D.biUnion J∪live.biUnion extra) C:ℝ)≤B C.card*ε*(n:ℝ)^(h+1-C.card)

theorem refill_absorbers {n q h w b N faceCap n₀ : ℕ} {X Y forbidden : Finset (Site n)}
    {P row : Site n→Weights (Fin n)} {J : Site n→Finset (Site n)} {good : Site n→Prop} [DecidablePred good]
    {copyCap B : ℕ→ℝ} {ε δ δ₀ ε₀ F : ℝ} (sys : CopySystem q h w X Y forbidden good P J row copyCap ε)
    (live seed : Finset (Site n)) (kept : seed⊆live) (rankD : X∪Y⊆ordinary n (h+1))
    (size : ∀ t∈live, t.card=q) (supported : ∀ t∈live, t.powersetCard (h+1)⊆X∪Y)
    (loads : ∀ S∈X∪Y, (live.filter (S∈Finset.powersetCard (h+1) ·)).card≤faceCap)
    (compact : ∀ t∈live, CompactRooted (oldPiece (h+1) J t) (piece (h+1) J t) q (h+1) N b)
    (hK : 0≤copyCap h) (hF : 0≤F)
    (cal : PlacementCalibration (h+1) (b*2^(h+1)) (((q.choose (h+1)*w)*(h+1))+N) b
      (copyCap h+copyCap h*faceCap*b) F B δ₀ ε₀ n₀)
    (hn : n₀≤n) (hε : 0<ε) (hδ : δ≤δ₀) (small : ε≤ε₀) (scale : 1≤ε*n)
    (missing : ∀ C : Site n, C.card<h → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n)
    (avoid : ∀ C : Site n, C.card=h → good C → (degree forbidden C:ℝ)≤(δ+F*ε)*n)
    (σ₀ : Site n→Fin N→Fin n) (v₀ : Site n→Weights (Fin n)) (W₀ : Site n→Site n)
    (base : Stage (h:=h) (w:=b) ((X∪Y).biUnion J) seed forbidden (oldPiece (h+1) J) (copyRows (X∪Y) J)
      (extraPattern live J compact) good B ε σ₀ v₀ W₀ (h+1))
    (off₀ on₀ : Site n→Finset (Site n)) (oldStates : ∀ t∈seed,
      let E := packing (extraPattern live J compact t) (σ₀ t)
      IsDecomposition q (h+1) E (off₀ t) ∧ IsDecomposition q (h+1) (piece (h+1) J t∪E) (on₀ t) ∧
      (off₀ t).card≤b ∧ (on₀ t).card≤b) :
    ∃ (σ : Site n→Fin N→Fin n) (v : Site n→Weights (Fin n)) (W : Site n→Site n) (off on : Site n→Finset (Site n)),
      Stage (h:=h) (w:=b) ((X∪Y).biUnion J) live forbidden (oldPiece (h+1) J) (copyRows (X∪Y) J)
        (extraPattern live J compact) good B ε σ v W (h+1) ∧
      Installed q h b (X∪Y) live forbidden J good (fun t => packing (extraPattern live J compact t) (σ t)) off on B ε ∧
      ∀ t∈seed, σ t=σ₀ t ∧ v t=v₀ t ∧ W t=W₀ t ∧ off t=off₀ t ∧ on t=on₀ t := by
  classical
  let D := X∪Y
  let pool := D.biUnion J
  let O := oldPiece (h+1) J
  let pat := extraPattern live J compact
  let parents := copyRows D J
  have same (t) (ht:t∈live) : pat t=(compact t ht).pattern := dite_eq_left ht
  have cap (t) (ht:t∈live) : (pat t).card≤b := (same t ht) ▸ (compact t ht).pattern_bound
  have rankR (S) (hs:S∈D) : J S⊆ordinary n (h+1) := fun f hf => mem_ordinary.mpr (sys.allowed S hs f hf).1
  have rankPool : pool⊆ordinary n (h+1) := by
    intro f hf
    obtain ⟨S,hs,j⟩ := Finset.mem_biUnion.mp hf
    exact rankR S hs j
  have ridge (C : Site n) (sz:C.card=h) : (degree pool C:ℝ)≤copyCap h*ε*n := by
    simpa only [sz,show h+1-h=1 by omega,pow_one] using sys.sparse C sz.le
  have extensions (S) (hs:S∈ordinary n (h+1)) : ((star live S).card:ℝ)≤faceCap := by
    have eq : star live S=live.filter (S∈Finset.powersetCard (h+1) ·) := by
      ext t
      simp [star,mem_ordinary.mp hs]
    rw [eq]
    by_cases sd:S∈D
    · exact_mod_cast loads S sd
    · have em : live.filter (S∈Finset.powersetCard (h+1) ·)=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht =>
        sd (supported t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
      rw [em,Finset.card_empty,Nat.cast_zero]
      positivity
  have rows (t) (ht:t∈live) (u) (hu:u∈pat t) := (compact t ht).pattern_rows ((same t ht) ▸ hu)
  have data (t) (ht:t∈live) : PatternData (h:=h) t (O t) (pat t) parents (h+1) := by
    refine ⟨fun u hu => (rows t ht u hu).2.2.1,fun u hu => (rows t ht u hu).1,?_⟩
    intro u hu
    obtain ⟨f,hf,inc⟩ := (rows t ht u hu).2.2.2
    obtain ⟨S,hs,mem⟩ := Finset.mem_biUnion.mp hf
    have sd := supported t ht hs
    exact ⟨S,hs,f,rankR S sd mem,by simp [parents,copyRows,D,sd,Copies.indicator,mem],inc⟩
  have oldSize (t) (ht:t∈live) (u) (hu:u∈pat t) : u.1.card≤h := by
    have eq : u.1.card+u.2.card=h+1 := (rows t ht u hu).1
    have pos := Finset.card_pos.mpr (rows t ht u hu).2.1
    omega
  have labels (t) (ht:t∈live) : (O t).card+Fintype.card (Fin N)≤((q.choose (h+1)*w)*(h+1))+N := by
    rw [Fintype.card_fin]
    exact Nat.add_le_add_right (sys.candidate t (size t ht) (supported t ht)).2.2.1 _
  have source (C : Site n) (cg:C.card≤h) : (∑ S∈ordinary n (h+1), (signedDegree Finset.univ (h+1) (parents S) C:ℝ))
      *faceCap*b≤(copyCap h*faceCap*b)*ε*(n:ℝ)^(h+1-C.card) := by
    rw [show (∑ S∈ordinary n (h+1), (signedDegree Finset.univ (h+1) (parents S) C:ℝ))=(degree pool C:ℝ)
      from copy_degree D J rankD rankR sys.distinct C]
    have total := below_ridge pool rankPool (mul_nonneg hK hε.le) ridge C cg
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right total (Nat.cast_nonneg faceCap)) (Nat.cast_nonneg b)).trans_eq
    ring
  obtain ⟨σ,v,W,stage,stable,sparse⟩ := refill_named pool live seed forbidden kept rankPool O parents pat good
    (fun t ht => data t (Finset.mem_sdiff.mp ht).1) (fun t ht => oldSize t (Finset.mem_sdiff.mp ht).1)
    (fun t ht S hs f _ nz C inc cg => by
      have sd := supported t (Finset.mem_sdiff.mp ht).1 hs
      have hf : f∈J S := by simpa [parents,copyRows,D,sd,Copies.indicator] using nz
      exact (sys.allowed S sd f hf).2.2 C inc cg)
    (fun t ht => labels t (Finset.mem_sdiff.mp ht).1) cap hK hF cal hn hε hδ small scale missing avoid
    ridge extensions source σ₀ v₀ W₀ base
  let E := fun t => packing (pat t) (σ t)
  have states (t) (ht:t∈live) : ∃ off on, IsDecomposition q (h+1) (E t) off ∧
      IsDecomposition q (h+1) (piece (h+1) J t∪E t) on ∧ off.card≤b ∧ on.card≤b := by
    have recd := stage.records t ht
    have rank : piece (h+1) J t⊆(O t).powersetCard (h+1) := fun f hf =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_biUnion_of_mem id hf,mem_ordinary.mp ((sys.candidate t (size t ht) (supported t ht)).1 hf)⟩
    simpa only [E,packing,same t ht] using (compact t ht).realized rank (σ t) recd.injective recd.off
  choose! off on isOff isOn width₀ width₁ using states
  let active := fun t => if t∈seed then on₀ t else on t
  let inactive := fun t => if t∈seed then off₀ t else off t
  have both (t) (ht:t∈live) : IsDecomposition q (h+1) (E t) (inactive t) ∧
      IsDecomposition q (h+1) (piece (h+1) J t∪E t) (active t) ∧ (inactive t).card≤b ∧ (active t).card≤b := by
    by_cases prev:t∈seed
    · simpa only [E,inactive,active,ite_eq_left prev,(stable t prev).1] using oldStates t prev
    · exact ⟨by simpa only [inactive,ite_eq_right prev] using isOff t ht,by simpa only [active,ite_eq_right prev] using isOn t ht,
        by simpa only [inactive,ite_eq_right prev] using width₀ t ht,by simpa only [active,ite_eq_right prev] using width₁ t ht⟩
  refine ⟨σ,v,W,inactive,active,stage,⟨fun t ht => (both t ht).1, fun t ht => (both t ht).2.1,
    fun t ht => ⟨Finset.card_image_le.trans (cap t ht),(both t ht).2.2⟩,stage.distinct,?_,?_,sparse⟩,?_⟩
  · intro t ht
    exact Finset.disjoint_left.mpr fun f hf => ((stage.records t ht).faces f hf).2.1
  · intro t ht f hf
    have recd := (stage.records t ht).faces f hf
    exact ⟨recd.1,recd.2.2.1,recd.2.2.2.2⟩
  · intro t ht
    exact ⟨(stable t ht).1,(stable t ht).2.1,(stable t ht).2.2,ite_eq_left ht,ite_eq_left ht⟩

end DesignThresholds.Template.TopPlacement
