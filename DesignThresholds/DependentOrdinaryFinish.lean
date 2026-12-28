module

public import DesignThresholds.DependentFinishFibers
public import DesignThresholds.DependentPrecoverRate
public import DesignThresholds.DependentOrdinaryBulk
public import DesignThresholds.PreparedInput

@[expose] public section

/-! Complete the ordinary design on the actual main-exposure fibres. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Filter Precover
open scoped Classical Topology

private theorem live_survives {q r lam n : ℕ} {γ : ℝ} (D : OrdinaryData q r lam n γ)
    {F} (pack : D.Packing F) {e} (live : e∈Bulk.Fractional.faces r (D.remainder F) D.special) :
    Cascade.Survives D.candidates e := by
  obtain ⟨clean,undamaged⟩ := D.positive_unmarked pack live
  have rank := mem_ordinary.mp (mem_filter.mp live).1
  intro S pivot inside
  rcases mem_union.mp pivot with low|hit
  · have ss := (D.host.legal S (mem_filter.mp low).2.1).1
    have ne : S≠e := fun eq=>ss.ne (eq ▸ rank)
    exact (mem_filter.mp low).2.2.1 (clean S (Finset.ssubset_iff_subset_ne.mpr ⟨inside,ne⟩))
  · exact undamaged ((eq_of_subset_of_card_le inside (rank.trans (mem_ordinary.mp (D.damagedRank hit)).symm).le) ▸ hit)

private theorem split {q r lam n : ℕ} {γ β b K budget p t δ : ℝ}
    (D : OrdinaryData q r lam n γ) {m Z layers} (prep : Preparation D m Z layers β)
    {X : Type} (w : X→ℝ) (U : Finset X) (P : X→Finset (Finset (Fin n)))
    (nn : ∀x∈U,0≤w x) (legal : ∀x∈U,P x⊆ordinary n q)
    (pp : 0≤p) (p1 : p≤1) (tp : 0≤t) (t1 : t≤1) (dp : 0≤δ)
    (adm : Admissible (starFamily (ordinary n q) (ordinary n r)) budget D.exposed)
    (ex : Exposure w U P (ordinary n q) (starFamily (ordinary n q) (ordinary n r)) budget K)
    (minimum : ∀x∈U,0<w x → ∀e∈ordinary n r,0 < m e → b*Real.log n≤degree (P x) e)
    (bulk : ∀ F,D.Packing F → ∀(T : Finset X), (∀x∈T,0≤w x) → Upper w T P ((ordinary n q)\D.exposed) K →
      (∀x∈T,0<w x → ∀f∈Bulk.Fractional.faces r (D.remainder F) D.special,
        (b/2)*Real.log n≤degree (P x∩((ordinary n q)\D.exposed)) f) →
      (∑x∈T,w x*Bernoulli.prob (ordinary n q) t (fun B=>¬Bulk.Ordinary.Leaves r (D.remainder F) D.special
        (((P x∩((ordinary n q)\D.exposed))∪B)\(D.forbidden∪F)))) ≤ mass w T*δ) :
    mixed w U (ordinary n q) p (fun x H=>Bernoulli.prob (ordinary n q) t
      (fun B=>¬Robust.Decomposes (ordinary n r) Z m (P x∪H∪B∪layers))) ≤
    mixed w U D.exposed p (fun x H=>if ¬(D.Packs ((P x∩D.exposed)∪H) ∧
      Clear (ordinary n r) D.candidates (P x∩D.exposed) ((b/4)*Real.log n)) then 1 else 0) + mass w U*δ := by
  let Q := ordinary n q
  let R := D.exposed
  let ground := Q\R
  let good (v H : Finset (Finset (Fin n))) := D.Packs (v∪H) ∧ Clear (ordinary n r) D.candidates v ((b/4)*Real.log n)
  let after (x : X) (H : Finset (Finset (Fin n))) := Bernoulli.prob Q t (fun B=>¬Robust.Decomposes (ordinary n r) Z m (P x∪H∪B∪layers))
  have sub : R⊆Q := filter_subset ..
  apply (mixed_restrict sub w U pp p1 nn after ?_).trans
  · apply (finish_fibers w U P R p δ good after nn pp p1 dp ?_ ?_).trans_eq
    · apply congrArg (·+mass w U*δ)
      apply mixed_congr
      intro x _ H _
      by_cases ok : good (P x∩R) H <;> simp only [good,R] at ok ⊢ <;> simp [ok]
    · intro x _ H _
      exact (Bernoulli.prob_mono_event tp t1 (B:=fun _=>True) (fun _ _ _=>trivial)).trans_eq (Bernoulli.prob_true Q t)
    · intro v hv H _ pass
      obtain ⟨⟨F,chosen,pack⟩,clear⟩ := pass
      let T := fiber U P R v
      have vn : ∀x∈T,0≤w x := fun x hx=>nn x (mem_filter.mp hx).1
      apply le_trans _ (bulk F pack T vn (ex R sub adm v hv) ?_)
      · apply sum_le_sum
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (vn x hx)
        apply Bernoulli.prob_mono_event tp t1
        intro B hb no saved
        have val : P x∩R=v := (mem_filter.mp hx).2
        have prior : v⊆P x := val ▸ inter_subset_left
        have legalB : (P x∩ground)∪B ⊆ Q := union_subset (inter_subset_left.trans (legal x (mem_filter.mp hx).1)) hb
        have rest := saved.mono (K:=((P x∩ground)∪B)∩Bulk.Ordinary.host q (D.forbidden∪F)) (fun _ hz=>
          mem_inter.mpr ⟨(mem_sdiff.mp hz).1,mem_sdiff.mpr ⟨legalB (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩⟩)
        obtain ⟨W,wsub,count⟩ := prep.finish (chosen.trans (union_subset_union prior Subset.rfl)) pack rest
        apply no
        refine ⟨W,wsub.trans (sdiff_subset_sdiff ?_ Subset.rfl),count⟩
        exact union_subset_union (union_subset_union (union_subset Subset.rfl (inter_subset_left.trans subset_union_left)) Subset.rfl) Subset.rfl
      · intro x hx pos e live
        have xx := (mem_filter.mp hx).1
        have val : P x∩R=v := (mem_filter.mp hx).2
        have fr := (mem_filter.mp live).1
        have remPos : 0<D.remainder F e := by
          obtain ⟨_,h⟩ := mem_filter.mp live
          exact h.trans_le (Nat.sub_le ..)
        have old := prep.initial e fr
        have mpos : 0 < m e := by
          have h : D.remainder F e≤D.initial e := Nat.sub_le ..
          omega
        have id := degree_remaining e (legal x xx) val
        have low := minimum x xx pos e fr mpos
        have lost := clear e fr (live_survives D pack live)
        linarith only [id,low,lost,Nat.cast_nonneg (degree v e) (α:=ℝ)]
  · intro x _ H _
    apply Bernoulli.prob_mono_event tp t1
    intro B _ no present
    obtain ⟨W,subW,exactW⟩ := present
    exact no ⟨W,subW.trans (sdiff_subset_sdiff (union_subset_union (union_subset_union (union_subset_union Subset.rfl inter_subset_left)
      Subset.rfl) Subset.rfl) Subset.rfl),exactW⟩


theorem prepared_ordinary_finish {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam)
    (lower : ∀j,1≤j → j<r → OrdinaryInput (q-j) (r-j) lam)
    {a b K τ : ℝ} (ap : 0<a) (bp : 0<b) (kp : 0<K) (tp : 0<τ) :
    ∃ g C B : ℝ,0<g ∧ 0<C ∧ 0<B ∧ ∀β : ℝ,0<β → ∀γ : ℝ,0<γ → γ≤g →
    ∀ᶠ n : ℕ in atTop,∀ (D : OrdinaryData q r lam n γ) (m : Finset (Fin n)→ℕ)
      (Z layers : Finset (Finset (Fin n))),Preparation D m Z layers β →
    ∀{X : Type} (w : X→ℝ) (U : Finset X) (P : X→Finset (Finset (Fin n))),
      (∀x∈U,0≤w x) → (∀x∈U,P x⊆ordinary n q) →
      Exposure w U P (ordinary n q) (starFamily (ordinary n q) (ordinary n r)) (τ*(n:ℝ)^(q-r)) (K*Real.log n/(n:ℝ)^(q-r)) →
      (∀x∈U,0<w x → ∀e∈ordinary n r,0 < m e → b*Real.log n≤degree (P x) e) →
      mixed w U (ordinary n q) (auxiliaryRate (q-r) n C) (fun x H=>Bernoulli.prob (ordinary n q) (auxiliaryRate (q-r) n B)
        (fun W=>¬Robust.Decomposes (ordinary n r) Z m (P x∪H∪W∪layers))) ≤ mass w U*(n:ℝ)^(-a) := by
  let A := a+1
  have aa : 0<A := by dsimp [A];positivity
  obtain ⟨g,C,gp,cp,pre⟩ := ordinary_precover hr rq lower bp kp tp aa
  obtain ⟨d,B,dp,Bp,bulk⟩ := Bulk.Ordinary.dependent_bulk (lam:=lam) hr rq hl aa.le (half_pos bp) kp
  let k := 2+(q.choose r:ℝ)
  have kpos : 0<k := by dsimp [k];positivity
  refine ⟨min g (min 1 (d/k)),C,B,lt_min gp (lt_min zero_lt_one (div_pos dp kpos)),cp,Bp,?_⟩
  intro β hβ γ hγ small
  obtain ⟨gs,sm⟩ := le_min_iff.mp small
  obtain ⟨unit,price⟩ := le_min_iff.mp sm
  have tol : OrdinaryData.postTolerance q r γ≤d := ((le_div_iff₀ kpos).mp price).trans_eq' (mul_comm ..)
  let s := q-r
  have sr : 0<s := Nat.sub_pos_of_lt rq
  filter_upwards [pre γ hγ gs,bulk (β/2) (half_pos hβ) 1 zero_lt_one,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((lam:ℝ)/γ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2*lam:ℝ)/β),eventually_ge_atTop (1:ℕ),
    Bulk.scale_bounds,Bulk.log_rate_small (2*C) (ε:=1) zero_lt_one,Bulk.log_rate_small (2*B) (ε:=1) zero_lt_one,
    vanishing_cost (c:=2) (a:=a) (η:=1) zero_lt_one] with n hpre hbulk room' cap np scale loC loB decay
  intro D m Z layers prep X w U P nn legal ex minimum
  have one : 1≤(n:ℝ) := by exact_mod_cast np
  have room := ((div_le_iff₀ hγ).mp room').trans_eq (mul_comm ..)
  have enough : (lam:ℝ)≤β*(n:ℝ)^s/2 := by
    have raw := ((div_le_iff₀ hβ).mp cap).trans_eq (mul_comm ..)
    linarith only [raw,mul_le_mul_of_nonneg_left (le_self_pow₀ one sr.ne') hβ.le]
  have limit (t : ℝ) (tn : 0≤t) (hi : 2*t*Real.log n/(n:ℝ)^s≤1) : 0≤auxiliaryRate s n t ∧ auxiliaryRate s n t≤1 := by
    refine ⟨div_nonneg (mul_nonneg tn (Nat.cast_nonneg _)) (by positivity),le_trans ?_ hi⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [mul_left_comm t,←mul_assoc] using mul_le_mul_of_nonneg_left scale.2 tn
  obtain ⟨pn,p1⟩ := limit C cp.le (loC s sr)
  obtain ⟨bn,b1⟩ := limit B Bp.le (loB s sr)
  obtain ⟨adm,prior⟩ := hpre D
  have risk := prior w U P _ pn p1 le_rfl nn legal ex (fun x hx pos e he ep=>minimum x hx pos e he (by
    rw [prep.initial e he];exact ep.trans_le (Nat.le_add_right ..)))
  have estimate := split D prep w U P nn legal pn p1 bn b1 (Real.rpow_nonneg (Nat.cast_nonneg n) (-A)) adm ex minimum (fun F packed T vn upper minD=>by
    apply le_trans (hbulk _ (mul_nonneg kpos.le hγ.le) tol D.D (D.remainder F) D.special (D.forbidden∪F)
      (D.post_instance rq hγ.le unit np room packed) D.special_rank (fun _ hf=>D.reserve_positive packed prep.available hf)
      (fun I hi=>?_) (fun _ h=>D.post_reserve enough prep.supply packed h) w T P _ sdiff_subset vn upper minD) (by simp)
    have ri := mem_ordinary.mp hi
    have two : (2:ℝ)*γ≤k*γ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hγ.le
    exact (D.special_ridge hγ.le unit I (by omega)).trans (mul_le_mul_of_nonneg_right two (Nat.cast_nonneg _)))
  apply (estimate.trans (add_le_add risk le_rfl)).trans
  have bound := decay (mass w U) (mass_nonneg nn)
  simpa only [mul_one,show mass w U*2=mass w U+mass w U by ring,add_mul,A] using bound

theorem installed_ordinary_finish {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam)
    (lower : ∀j,1≤j → j<r → OrdinaryInput (q-j) (r-j) lam)
    {a b K τ : ℝ} (ap : 0<a) (bp : 0<b) (kp : 0<K) (tp : 0<τ) :
    ∃ g C B : ℝ,0<g ∧ 0<C ∧ 0<B ∧ ∀β : ℝ,0<β → ∀γ : ℝ,0<γ → γ≤g →
    ∀ᶠ n : ℕ in atTop,∀ζ : ℝ,ζ≤γ → ∀(O : Set (Finset (Fin n))) (m : Finset (Fin n)→ℕ) (Z layers : Finset (Finset (Fin n))),
      Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z → Robust.OrdinaryDivisible q r n m →
      Nonempty (Installed q r n ζ γ β O m Z layers) →
    ∀{X : Type} (w : X→ℝ) (U : Finset X) (P : X→Finset (Finset (Fin n))),
      (∀x∈U,0≤w x) → (∀x∈U,P x⊆ordinary n q) →
      Exposure w U P (ordinary n q) (starFamily (ordinary n q) (ordinary n r)) (τ*(n:ℝ)^(q-r)) (K*Real.log n/(n:ℝ)^(q-r)) →
      (∀x∈U,0<w x → ∀e∈ordinary n r,0 < m e → b*Real.log n≤degree (P x) e) →
      mixed w U (ordinary n q) (auxiliaryRate (q-r) n C) (fun x H=>Bernoulli.prob (ordinary n q) (auxiliaryRate (q-r) n B)
        (fun W=>¬Robust.Decomposes (ordinary n r) Z m (P x∪H∪W∪layers))) ≤ mass w U*(n:ℝ)^(-a) := by
  obtain ⟨g,C,B,gp,cp,Bp,h⟩ := prepared_ordinary_finish hr rq hl lower ap bp kp tp
  refine ⟨g,C,B,gp,cp,Bp,?_⟩
  intro β hp γ pos small
  filter_upwards [h (β/2) (half_pos hp) γ pos small] with n full
  intro ζ tol O m Z layers data div installed
  obtain ⟨I⟩ := installed
  obtain ⟨ready⟩ := I.preparation data div tol
  exact full (I.data data div tol) m Z layers ready

end DesignThresholds.Dependent
