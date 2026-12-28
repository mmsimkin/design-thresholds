module

public import DesignThresholds.DependentPrecover
public import DesignThresholds.OrdinaryPrecover
public import DesignThresholds.PartitePrecover

@[expose] public section

/-! Prices and tolerances for the precover precede the host and the main law. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Filter Precover
open scoped Classical Topology

def Clear {V : Type*} [DecidableEq V] (faces pivots value : Finset (Finset V)) (lost : ℝ) :=
  ∀e∈faces,Cascade.Survives pivots e → (degree value e:ℝ)≤lost

private theorem with_clear {V Ω : Type*} [DecidableEq V] (Q faces pivots : Finset (Finset V)) (n s : ℕ)
    (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset V)) (bad ok : Finset (Finset V)→Prop)
    (pass : ∀H,¬bad H → ok H) {b a K budget p e₀ : ℝ} (np : 1≤n) (bp : 0<b) (ap : 0<a) (kp : 0<K)
    (tol : 0≤budget) (nn : ∀x∈U,0≤w x) (legal : ∀x∈U,P x⊆Q) (pn : 0≤p) (p1 : p≤1)
    (ex : Exposure w U P Q (starFamily Q faces) budget (K*Real.log n/(n:ℝ)^s))
    (small : ∀e∈faces,((lostList Q pivots e).card:ℝ)≤lossListCutoff b a K*(n:ℝ)^s)
    (pre : mixed w U (revealed Q pivots) p (fun x H=>if bad ((P x∩revealed Q pivots)∪H) then 1 else 0)≤e₀) :
    let R := revealed Q pivots
    mixed w U R p (fun x H=>if ¬(ok ((P x∩R)∪H) ∧ Clear faces pivots (P x∩R) (b*Real.log n)) then 1 else 0)≤
      mass w U*(faces.card*(n:ℝ)^(-a))+e₀ := by
  intro R
  let safe := fun x=>pastSafe Q faces pivots (P x) (b*Real.log n)
  let fail := fun x H=>¬(ok ((P x∩R)∪H) ∧ Clear faces pivots (P x∩R) (b*Real.log n))
  apply le_trans _ ((remove_exception w U R safe fail pn p1 nn).trans ?_)
  · apply le_of_eq;apply mixed_congr;intro x _ H _;by_cases yes : fail x H <;> simp_all only [fail]
  dsimp only [fail]
  apply add_le_add (global_loss np bp ap kp tol nn ex small)
  apply le_trans _ pre
  apply mixed_mono nn R pn p1
  intro x hx H _
  by_cases no : bad ((P x∩R)∪H)
  · simp only [show bad ((P x∩revealed Q pivots)∪H) from no,if_true]
    split <;> norm_num
  · have wins := pass _ no
    have clear (h : safe x) : Clear faces pivots (P x∩R) (b*Real.log n) := fun e he surv=>
      (Nat.cast_le.mpr (past_degree Q pivots pivots Subset.rfl (P x) _ (legal x hx) rfl surv)).trans (h e he).le
    by_cases h : safe x
    · simp only [h,clear h,wins,and_self,not_true_eq_false,and_false,if_false];split <;>norm_num
    · simp only [h,false_and,if_false];split <;>norm_num

private theorem schedule_size {V : Type*} [DecidableEq V] (L : List (Finset V)) (r n B : ℕ)
    (np : 1≤n) (legal : ℕ→Finset (Finset V)) (rank : ∀t∈L,t.card≤r ∧ t∈legal t.card)
    (nd : L.Nodup) (sizes : ∀j,(legal j).card≤B*n^j) : L.length≤(r+1)*B*n^r := by
  rw [←List.toFinset_card_of_nodup nd,card_eq_sum_card_fiberwise (t:=range (r+1)) (f:=Finset.card)
    (fun t ht=>mem_range.mpr (Nat.lt_succ_of_le (rank t (List.mem_toFinset.mp ht)).1))]
  apply le_trans (sum_le_sum (g:=fun _=>B*n^r) (fun j hj=>?_)) (le_of_eq (by simp [Nat.mul_assoc]))
  have inc : L.toFinset.filter (fun e=>e.card=j)⊆legal j := fun e he=>by
    obtain ⟨hl,sz⟩ := mem_filter.mp he
    exact sz ▸ (rank e (List.mem_toFinset.mp hl)).2
  exact ((card_le_card inc).trans (sizes j)).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_right np (by
    have := mem_range.mp hj;omega)))

theorem scalar_rate (B r : ℕ) (a : ℝ) : ∀ᶠ n : ℕ in atTop,∀k : ℕ,k≤B*n^r →
    (k:ℝ)*(n:ℝ)^(-(a+r+1))≤(n:ℝ)^(-a) := by
  filter_upwards [eventually_ge_atTop (max 1 B)] with n large
  intro k h
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have eq : (n:ℝ)^(-(a+r+1))=(n:ℝ)^(-a)/((n:ℝ)^r*n) := by
    rw [show -(a+(r:ℝ)+1)= -a-((r:ℝ)+1) by ring,Real.rpow_sub np,Real.rpow_add_one np.ne',Real.rpow_natCast]
  rw [eq,←mul_div_assoc,div_le_iff₀ (mul_pos (pow_pos np r) np)]
  have price : (k:ℝ)≤(n:ℝ)^r*n := by
    have est : (k:ℝ)≤(B:ℝ)*(n:ℝ)^r := by exact_mod_cast h
    apply est.trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show B≤n by omega)) (pow_nonneg np.le r)
  nlinarith only [mul_le_mul_of_nonneg_right price (Real.rpow_nonneg np.le (-a))]

private theorem choose_tolerance (g A B : ℝ) {b τ a K : ℝ} (gp : 0<g) (bp : 0<b) (tp : 0<τ) (ap : 0<a)
    (kp : 0<K) : ∃g₀ > (0:ℝ),∀γ,0<γ → γ≤g₀ →
    γ≤g ∧ γ≤1 ∧ A*γ≤1/4 ∧ B*γ≤min (τ/4) (lossListCutoff b a K) := by
  let d := min (τ/4) (lossListCutoff b a K)
  have dp : 0<d := lt_min (by positivity) (cutoff_pos bp ap.le kp)
  have oneA := zero_lt_one.trans_le (le_max_left 1 A)
  have oneB := zero_lt_one.trans_le (le_max_left 1 B)
  refine ⟨min g (min 1 (min ((1/4:ℝ)/max 1 A) (d/max 1 B))),lt_min gp (lt_min zero_lt_one (lt_min (div_pos (by norm_num) oneA) (div_pos dp oneB))),?_⟩
  intro γ pos small
  obtain ⟨fine,rest⟩ := le_min_iff.mp small
  obtain ⟨unit,rest⟩ := le_min_iff.mp rest
  obtain ⟨a',b'⟩ := le_min_iff.mp rest
  exact ⟨fine,unit,(mul_le_mul_of_nonneg_right (le_max_right 1 A) pos.le).trans ((mul_comm ..).le.trans ((le_div_iff₀ oneA).mp a')),
    (mul_le_mul_of_nonneg_right (le_max_right 1 B) pos.le).trans ((mul_comm ..).le.trans ((le_div_iff₀ oneB).mp b'))⟩

theorem ordinary_precover {q r lam : ℕ} (hr : 1≤r) (rq : r<q)
    (lower : ∀j,1≤j → j<r → OrdinaryInput (q-j) (r-j) lam)
    {b K τ a : ℝ} (bp : 0<b) (kp : 0<K) (tp : 0<τ) (ap : 0<a) :
    ∃ g C : ℝ,0<g ∧ 0<C ∧ ∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,∀ (D : OrdinaryData q r lam n γ),
    Admissible (starFamily (ordinary n q) (ordinary n r)) (τ*(n:ℝ)^(q-r)) D.exposed ∧
    ∀ {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset (Fin n))) (p : ℝ),
      0≤p → p≤1 → auxiliaryRate (q-r) n C≤p → (∀x∈U,0≤w x) → (∀x∈U,P x⊆ordinary n q) →
      Exposure w U P (ordinary n q) (starFamily (ordinary n q) (ordinary n r)) (τ*(n:ℝ)^(q-r)) (K*Real.log n/(n:ℝ)^(q-r)) →
      (∀x∈U,0<w x → ∀e∈ordinary n r,0<D.initial e → b*Real.log n≤degree (P x) e) →
      mixed w U D.exposed p (fun x H=>if ¬(D.Packs ((P x∩D.exposed)∪H) ∧ Clear (ordinary n r) D.candidates (P x∩D.exposed) ((b/4)*Real.log n))
        then 1 else 0)≤mass w U*(n:ℝ)^(-a) := by
  let A := a+r+1
  have aa : 0<A := by dsimp [A];positivity
  obtain ⟨g,C,gp,cp,priced⟩ := ordinary_prices hr rq lower bp kp tp aa
  let B := ((r+1:ℕ):ℝ)*2^r
  obtain ⟨g₀,pos,ok⟩ := choose_tolerance g (B*lam) B (b:=b/4) gp (by positivity) tp aa kp
  refine ⟨g₀,C,pos,cp,?_⟩
  intro γ hp small
  obtain ⟨localG,unit,tiny,tol⟩ := ok γ hp small
  have density : B*γ^(r+1)≤min (τ/4) (lossListCutoff (b/4) A K) := (mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_of_le_one hp.le unit (by omega : 1≤r+1)) (by dsimp [B];positivity)).trans tol
  filter_upwards [priced γ hp localG,eventually_ge_atTop (1:ℕ),scalar_rate (r+3) r a,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((max 1 (4*(lam:ℝ)))/γ)] with n steps np scalar room
  intro D
  have large := ((div_le_iff₀ hp).mp room).trans_eq (mul_comm ..)
  have thin := ordinary_lists D hp.le
  have all (e) (he : e∈ordinary n r) := (thin e he).trans (mul_le_mul_of_nonneg_right density (pow_nonneg (Nat.cast_nonneg n) _))
  refine ⟨reveal_admissible _ _ _ _ Subset.rfl (fun e he=>(all e he).trans (mul_le_mul_of_nonneg_right
    ((min_le_left ..).trans (by linarith only [tp] : τ/4≤τ)) (by positivity))),?_⟩
  intro Ω w U P p pn p1 pay nn legal ex initial
  have pre := ordinary_precover_finite hr rq np bp kp tp aa hp unit tiny large density steps pn p1 pay D w U P nn legal ex initial
  have bounds := with_clear (ordinary n q) (ordinary n r) D.candidates n (q-r) w U P _ D.Packs
    (fun H pass=>D.packing_of_pass hr rq.le hp unit tiny large pass) np (by positivity) aa kp (by positivity) nn legal pn p1 ex
    (fun e he=>(all e he).trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))) pre
  have count (j) : (ordinary n j).card≤1*n^j := by rw [one_mul,card_ordinary];exact Nat.choose_le_pow ..
  have pivots := schedule_size D.schedule r n 1 np (ordinary n) (fun t ht=>
    ⟨D.pivot_rank (D.schedule_finset ▸ List.mem_toFinset.mpr ht),mem_ordinary.mpr rfl⟩) D.schedule_nodup count
  let k := D.schedule.length+2*(ordinary n r).card
  have size : k≤(r+3)*n^r := by dsimp [k];have faces := count r;rw [Nat.mul_one] at pivots;rw [Nat.one_mul] at faces; nlinarith only [pivots,faces]
  apply bounds.trans
  have price := mul_le_mul_of_nonneg_left (scalar k size) (mass_nonneg nn)
  convert price using 1
  dsimp [k,A];push_cast;ring

theorem partite_precover {q r lam : ℕ} (hr : 1≤r) (rq : r<q)
    (lower : ∀j,1≤j → j<r → PartiteInput (q-j) (r-j) lam)
    {b K τ a : ℝ} (bp : 0<b) (kp : 0<K) (tp : 0<τ) (ap : 0<a) :
    ∃ g C : ℝ,0<g ∧ 0<C ∧ ∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,∀ (D : Partite.Data q r lam n γ),
    Admissible (starFamily (partite q n q) (partite q n r)) (τ*(n:ℝ)^(q-r)) D.exposed ∧
    ∀ {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Partite.Row q n)) (p : ℝ),
      0≤p → p≤1 → auxiliaryRate (q-r) n C≤p → (∀x∈U,0≤w x) → (∀x∈U,P x⊆partite q n q) →
      Exposure w U P (partite q n q) (starFamily (partite q n q) (partite q n r)) (τ*(n:ℝ)^(q-r)) (K*Real.log n/(n:ℝ)^(q-r)) →
      (∀x∈U,0<w x → ∀e∈partite q n r,0<D.initial e → b*Real.log n≤degree (P x) e) →
      mixed w U D.exposed p (fun x H=>if ¬(D.Packs ((P x∩D.exposed)∪H) ∧ Clear (partite q n r) D.candidates (P x∩D.exposed) ((b/4)*Real.log n))
        then 1 else 0)≤mass w U*(n:ℝ)^(-a) := by
  let A := a+r+1
  have aa : 0<A := by dsimp [A];positivity
  obtain ⟨g,C,gp,cp,priced⟩ := partite_prices hr rq lower bp kp tp aa
  let B := ((r+1:ℕ):ℝ)*2^r*(q:ℝ)^r*q
  obtain ⟨g₀,pos,ok⟩ := choose_tolerance g (max (q:ℝ) (Partite.budgetCoeff q r lam)) B (b:=b/4) gp (by positivity) tp aa kp
  refine ⟨g₀,C,pos,cp,?_⟩
  intro γ hp small
  obtain ⟨localG,unit,tiny,tol⟩ := ok γ hp small
  have density : B*γ^(r+1)≤min (τ/4) (lossListCutoff (b/4) A K) := (mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_of_le_one hp.le unit (by omega : 1≤r+1)) (by dsimp [B];positivity)).trans tol
  have qsmall : (q:ℝ)*γ≤1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le).trans (tiny.trans (by norm_num))
  have tiny' := (mul_le_mul_of_nonneg_right (le_max_right (q:ℝ) (Partite.budgetCoeff q r lam)) hp.le).trans tiny
  have density' : ((r+1:ℕ):ℝ)*2^r*((q:ℝ)^r*(q*γ^(r+1)))≤min (τ/4) (lossListCutoff (b/4) A K) := by dsimp [B] at density;convert density using 1;ring
  filter_upwards [priced γ hp localG,eventually_ge_atTop (1:ℕ),scalar_rate ((r+3)*2^q) r a,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((max 1 (4*(lam:ℝ)))/γ)] with n steps np scalar room
  intro D
  have large := ((div_le_iff₀ hp).mp room).trans_eq (mul_comm ..)
  have thin := partite_lists D (by omega) hp.le
  have all (e) (he : e∈partite q n r) := (thin e he).trans (mul_le_mul_of_nonneg_right density' (pow_nonneg (Nat.cast_nonneg n) _))
  refine ⟨reveal_admissible _ _ _ _ Subset.rfl (fun e he=>(all e he).trans (mul_le_mul_of_nonneg_right
    ((min_le_left ..).trans (by linarith only [tp] : τ/4≤τ)) (by positivity))),?_⟩
  intro Ω w U P p pn p1 pay nn legal ex initial
  have pre := partite_precover_finite hr rq np bp kp tp aa hp unit qsmall tiny' large density' steps pn p1 pay D w U P nn legal ex initial
  have bounds := with_clear (partite q n q) (partite q n r) D.candidates n (q-r) w U P _ D.Packs
    (fun H pass=>D.packing_of_pass hr rq.le np hp unit qsmall tiny' large pass) np (by positivity) aa kp (by positivity) nn legal pn p1 ex
    (fun e he=>(all e he).trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))) pre
  have count (j) : (partite q n j).card≤2^q*n^j := by rw [card_partite];exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..)
  have pivots := schedule_size D.schedule r n (2^q) np (partite q n) (fun t ht=>by
    have hit := D.schedule_finset ▸ List.mem_toFinset.mpr ht
    exact ⟨D.pivot_rank hit,D.pivot_legal hit⟩) D.schedule_nodup count
  let k := D.schedule.length+2*(partite q n r).card
  have size : k≤((r+3)*2^q)*n^r := by dsimp [k];nlinarith only [pivots,count r]
  apply bounds.trans
  have price := mul_le_mul_of_nonneg_left (scalar k size) (mass_nonneg nn)
  convert price using 1
  dsimp [k,A];push_cast;ring

end DesignThresholds.Dependent
