module

public import DesignThresholds.DependentRank

@[expose] public section

/-! Terminal pivots use actual positive main blocks. The sparse set of
currently forbidden lifts may depend on the recorded past, and is charged
only on its previously unexposed coordinates. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bernoulli Precover
open scoped Classical

private theorem terminal_test {E Ω : Type*} [DecidableEq E] {w : Ω→ℝ} {U : Finset Ω} {P : Ω→Finset E}
    {Q R : Finset E} (domain target ban : Finset E) (lam : ℕ) (pass : Finset E→Prop) (s n : ℕ)
    {b a K avail p : ℝ} (bp : 0<b) (ap : 0≤a) (kp : 0<K) (np : 1≤n) (pn : 0≤p) (p1 : p≤1)
    (nn : ∀x∈U,0≤w x) (upper : Upper w U P (Q\R) (K*Real.log n/(n:ℝ)^s))
    (inc : target⊆Q) (assigned : target\ban⊆domain)
    (minimum : ∀x∈U,0<w x → avail≤(((P x\R)∩target).card:ℝ))
    (room : (lam:ℝ)+b*Real.log n≤avail) (small : (ban.card:ℝ)≤lossListCutoff b a K*(n:ℝ)^s)
    (enough : ∀H,lam≤(H∩(target\ban)).card → pass H) :
    mixed w U domain p (fun x H=>if ¬pass ((P x∩domain)∪H) then 1 else 0)≤mass w U*(n:ℝ)^(-a) := by
  let L := (ban∩Q)\R
  have event := lose_list bp ap kp np nn upper
    (show L⊆Q\R from sdiff_subset_sdiff inter_subset_right Subset.rfl)
    ((Nat.cast_le.mpr (card_le_card (sdiff_subset.trans inter_subset_left : L⊆ban))).trans small)
  apply le_trans _ event
  rw [mixed,mass,sum_filter]
  apply sum_le_sum
  intro x hx
  by_cases pos : 0<w x
  · let hits := fun H : Finset E=> ((P x∩domain)∪H)∩(target\ban)
    have cover (H) : (P x\R)∩target⊆(hits H)∪(P x∩L) := by
      intro e he
      obtain ⟨fresh,inTarget⟩ := mem_inter.mp he
      obtain ⟨base,off⟩ := mem_sdiff.mp fresh
      by_cases barred : e∈ban
      · exact mem_union_right _ (mem_inter.mpr ⟨base,mem_sdiff.mpr ⟨mem_inter.mpr ⟨barred,inc inTarget⟩,off⟩⟩)
      · have usable := mem_sdiff.mpr ⟨inTarget,barred⟩
        exact mem_union_left _ (mem_inter.mpr ⟨mem_union_left H (mem_inter.mpr ⟨base,assigned usable⟩),usable⟩)
    have yes (H) (few : ¬ b*Real.log n≤((P x∩L).card:ℝ)) : pass ((P x∩domain)∪H) := by
      apply enough
      change lam≤(hits H).card
      have count : (((P x\R)∩target).card:ℝ)≤(hits H).card+(P x∩L).card := by
        exact_mod_cast (card_le_card (cover H)).trans (card_union_le _ _)
      exact_mod_cast (show (lam:ℝ)≤(hits H).card by linarith only [lt_of_not_ge few,room,count,minimum x hx pos])
    by_cases bad : b*Real.log n≤((P x∩L).card:ℝ)
    · simp only [ite_eq_left bad]
      apply le_trans (mul_le_mul_of_nonneg_left (expect_mono domain pn p1 (Y:=fun _=>1) (fun H _=>by split <;> norm_num)) pos.le)
      simp [Bernoulli.expect_const]
    · simp [bad,yes _ bad,Bernoulli.expect_const]
  · simp [le_antisymm (le_of_not_gt pos) (nn x hx)]

private theorem degree_fresh {E : Type*} [DecidableEq E] {P Q R value : Finset (Finset E)} (e : Finset E)
    (legal : P⊆Q) (val : P∩R=value) :
    (((P\R)∩star Q e).card:ℝ)+degree value e=degree P e := by
  have fresh : (P\R)∩star Q e=star P e\R := by
    ext t;simp only [star,mem_inter,mem_filter,mem_sdiff];have inside := @legal t;tauto
  have old : star value e=star P e∩R := by rw [←val];ext t;simp only [star,mem_filter,mem_inter];tauto
  norm_cast
  change _+(star value e).card=(star P e).card
  rw [fresh,old,card_sdiff_add_card_inter]

theorem ordinary_terminal_call {q r n lam : ℕ} {γ p K b a minD lost : ℝ}
    {O : Set (Finset (Fin n))} {m₀ : Finset (Fin n)→ℕ} {F : Restrictions n} (st : Stage q r lam γ O m₀ F)
    (S : Finset (Fin n)) (sr : S.card=r) (rq : r<q) (np : 1≤n) (gp : 0<γ) (unit : γ≤1)
    (large : (lam:ℝ)≤γ*n) (clean : Clean O r F.past S) (marked : Finset (Finset (Fin n)))
    (mpos : S∈marked → 0<residual F m₀ S)
    {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset (Fin n))) {R value : Finset (Finset (Fin n))}
    (fixed : ∀x∈U,P x∩R=value) (nn : ∀x∈U,0≤w x) (legal : ∀x∈U,P x⊆ordinary n q)
    (ex : Upper w U P ((ordinary n q)\R) (K*Real.log n/(n:ℝ)^(q-r)))
    (initial : ∀x∈U,0<w x → 0<m₀ S → minD≤degree (P x) S)
    (tested : 0<residual F m₀ S → (degree value S:ℝ)≤lost) (gap : (lam:ℝ)+b*Real.log n+lost≤minD)
    (small : exclusionCoeff q r*γ≤lossListCutoff b a K) (bp : 0<b) (ap : 0≤a) (kp : 0<K) (pn : 0≤p) (p1 : p≤1) :
    mixed w U (F.domain q S) p (fun x H=>
      if ¬∃Y⊆(P x∩F.domain q S)∪H,Batch F O q r lam γ (residual F m₀) marked S Y then 1 else 0)
      ≤mass w U*(n:ℝ)^(-a) := by
  let m := residual F m₀
  let A := F.terminalPool O q r lam γ m S
  have spec (t) (ht : t∈A) : t∈ordinary n q ∧ S⊆t ∧ F.usable O r lam γ m S t :=
    ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1,
      (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2,(mem_filter.mp ht).2⟩
  by_cases zero : m S=0
  · have no : S∉marked := fun h=>(mpos h).ne' zero
    have yes (H : Finset (Finset (Fin n))) : ∃Y⊆H,Batch F O q r lam γ m marked S Y := by
      refine ⟨∅,empty_subset _,⟨by simp,by simp [degree],?_⟩⟩
      intro e he se
      obtain rfl := eq_of_subset_of_card_le se ((mem_ordinary.mp he).trans sr.symm).le
      simp [degree,no,zero]
    change mixed w U (F.domain q S) p (fun x H=>if ¬∃Y⊆(P x∩F.domain q S)∪H,Batch F O q r lam γ m marked S Y then 1 else 0)≤_
    simp only [yes,not_true_eq_false,if_false,mixed_constant,mul_zero]
    exact mul_nonneg (mass_nonneg nn) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have eq := F.terminalPool_eq (q:=q) (lam:=lam) O γ m S sr zero
    let ban := star (F.forbidden O q r lam γ m S) S
    let domain := F.domain q S
    let target := star (ordinary n q) S
    let pass := fun H=>∃Y⊆H,Batch F O q r lam γ m marked S Y
    have onQ : target⊆ordinary n q := filter_subset ..
    have allowed : target\ban⊆domain := by
      change star (ordinary n q) S\star (F.forbidden O q r lam γ m S) S⊆domain
      rw [←eq];exact filter_subset ..
    have raw : ∀x∈U,0<w x → minD-lost≤(((P x\R)∩target).card:ℝ) := by
      intro x hx pos
      have id := degree_fresh S (legal x hx) (fixed x hx)
      have h := initial x hx pos ((Nat.pos_of_ne_zero zero).trans_le (Nat.sub_le ..))
      dsimp only [target]
      linarith only [id,h,tested (Nat.pos_of_ne_zero zero)]
    have room : (lam:ℝ)+b*Real.log n≤minD-lost := by linarith only [gap]
    have short : (ban.card:ℝ)≤lossListCutoff b a K*(n:ℝ)^(q-r) := by
      have cap : (degree (F.forbidden O q r lam γ m S) S:ℝ)≤exclusionCoeff q r*γ*(n:ℝ)^(q-r) :=  st.exclusion_bound rq gp unit np large sr Subset.rfl clean
      exact cap.trans (mul_le_mul_of_nonneg_right small (by positivity))
    have enough : ∀H,lam≤(H∩(target\ban)).card → pass H := by
      intro H hits
      change lam≤(H∩(star (ordinary n q) S\star (F.forbidden O q r lam γ m S) S)).card at hits
      rw [←eq] at hits
      obtain ⟨Y,sub,_,fit,_,remaining⟩ := terminal_batch S q r lam sr m ((Nat.sub_le ..).trans (st.host.bounded S))
        (S∈marked) mpos A H (fun t ht=>⟨mem_ordinary.mp (spec t ht).1,(spec t ht).2.1⟩)
        (fun t ht f inc sz side=>(F.usable_side (spec t ht).2.2 inc sz side).1) hits
      refine ⟨Y,sub.trans inter_subset_left,⟨fun t ht=>spec t (mem_inter.mp (sub ht)).2,fun e he=>fit e (mem_ordinary.mp he),?_⟩⟩
      intro e he se
      obtain rfl := eq_of_subset_of_card_le se ((mem_ordinary.mp he).trans sr.symm).le
      simpa only [true_and] using remaining
    have bound := @terminal_test (Finset (Fin n)) Ω _ w U P (ordinary n q) R domain target ban lam pass
      (q-r) n b a K (minD-lost) p bp ap kp np pn p1 nn ex onQ allowed raw room short enough
    change mixed w U domain p (fun x H=>if ¬pass ((P x∩domain)∪H) then 1 else 0)≤mass w U*(n:ℝ)^(-a)
    apply le_trans _ bound
    apply le_of_eq
    apply mixed_congr
    intro x _ H _
    by_cases ok : pass ((P x∩domain)∪H) <;> simp only [ok,not_true_eq_false,not_false_eq_true,if_false,if_true]

theorem partite_terminal_call {q r n lam : ℕ} {γ p K b a minD lost : ℝ}
    {O : Set (Partite.Row q n)} {m₀ : Partite.Row q n→ℕ} {F : Partite.Restrictions q n} (st : Partite.Stage q r lam γ O m₀ F)
    (S : Partite.Row q n) (rank : S∈partite q n r) (hr : 1≤r) (rq : r<q) (np : 1≤n) (gp : 0<γ) (unit : γ≤1)
    (large : (lam:ℝ)≤γ*n) (clean : Cascade.Survives (F.records r O) S) (marked : Finset (Partite.Row q n))
    (mpos : S∈marked → 0<Partite.residual F m₀ S)
    {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Partite.Row q n)) {R value : Finset (Partite.Row q n)}
    (fixed : ∀x∈U,P x∩R=value) (nn : ∀x∈U,0≤w x) (legal : ∀x∈U,P x⊆partite q n q)
    (ex : Upper w U P ((partite q n q)\R) (K*Real.log n/(n:ℝ)^(q-r)))
    (initial : ∀x∈U,0<w x → 0<m₀ S → minD≤degree (P x) S)
    (tested : 0<Partite.residual F m₀ S → (degree value S:ℝ)≤lost) (gap : (lam:ℝ)+b*Real.log n+lost≤minD)
    (small : Partite.Restrictions.exclusionCoeff q r*γ≤lossListCutoff b a K) (bp : 0<b) (ap : 0≤a) (kp : 0<K) (pn : 0≤p) (p1 : p≤1) :
    mixed w U (F.domain S) p (fun x H=>
      if ¬∃Y⊆(P x∩F.domain S)∪H,Partite.Batch F O r lam γ (Partite.residual F m₀) marked S Y then 1 else 0)
      ≤mass w U*(n:ℝ)^(-a) := by
  have sr := (mem_partite.mp rank).1
  let m : Partite.Row q n→ℕ := Partite.residual F m₀
  let A := F.terminalPool O r lam γ m S
  have spec (t) (ht : t∈A) : t∈partite q n q ∧ S⊆t ∧ F.usable O r lam γ m S t :=
    ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1,
      (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2,(mem_filter.mp ht).2⟩
  by_cases zero : m S=0
  · have no : S∉marked := fun h=>(mpos h).ne' zero
    have yes (H : Finset (Partite.Row q n)) : ∃Y⊆H,Partite.Batch F O r lam γ m marked S Y := by
      refine ⟨∅,empty_subset _,⟨by simp,by simp [degree],?_⟩⟩
      intro e he se
      obtain rfl := eq_of_subset_of_card_le se ((mem_partite.mp he).1.trans sr.symm).le
      simp [degree,no,zero]
    change mixed w U (F.domain S) p (fun x H=>if ¬∃Y⊆(P x∩F.domain S)∪H,Partite.Batch F O r lam γ m marked S Y then 1 else 0)≤_
    simp only [yes,not_true_eq_false,if_false,mixed_constant,mul_zero]
    exact mul_nonneg (mass_nonneg nn) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have eq := F.terminalPool_eq (lam:=lam) O γ m S sr zero
    let ban := star (F.forbidden r lam γ O m S) S
    let domain := F.domain S
    let target := star (partite q n q) S
    let pass := fun H=>∃Y⊆H,Partite.Batch F O r lam γ m marked S Y
    have onQ : target⊆partite q n q := filter_subset ..
    have allowed : target\ban⊆domain := by
      change star (partite q n q) S\star (F.forbidden r lam γ O m S) S⊆domain
      rw [←eq];exact filter_subset ..
    have raw : ∀x∈U,0<w x → minD-lost≤(((P x\R)∩target).card:ℝ) := by
      intro x hx pos
      have id := degree_fresh S (legal x hx) (fixed x hx)
      have h := initial x hx pos ((Nat.pos_of_ne_zero zero).trans_le (Nat.sub_le ..))
      dsimp only [target]
      linarith only [id,h,tested (Nat.pos_of_ne_zero zero)]
    have room : (lam:ℝ)+b*Real.log n≤minD-lost := by linarith only [gap]
    have short : (ban.card:ℝ)≤lossListCutoff b a K*(n:ℝ)^(q-r) := by
      have cap : (degree (F.forbidden r lam γ O m S) S:ℝ)≤Partite.Restrictions.exclusionCoeff q r*γ*(n:ℝ)^(q-r) :=  F.exclusion hr rq gp unit np large st.host st.blocks st.fit st.pastRank st.specialRank
        st.pastDegree st.specialDegree st.budget rank Subset.rfl clean
      exact cap.trans (mul_le_mul_of_nonneg_right small (by positivity))
    have enough : ∀H,lam≤(H∩(target\ban)).card → pass H := by
      intro H hits
      change lam≤(H∩(star (partite q n q) S\star (F.forbidden r lam γ O m S) S)).card at hits
      rw [←eq] at hits
      obtain ⟨Y,sub,_,fit,_,remaining⟩ := terminal_batch S q r lam sr m ((Nat.sub_le ..).trans (st.host.bounded S))
        (S∈marked) mpos A H (fun t ht=>⟨(mem_partite.mp (spec t ht).1).1,(spec t ht).2.1⟩)
        (fun t ht f inc sz side=>(F.usable_side (spec t ht).2.2 inc sz side).1) hits
      refine ⟨Y,sub.trans inter_subset_left,⟨fun t ht=>spec t (mem_inter.mp (sub ht)).2,fun e he=>fit e (mem_partite.mp he).1,?_⟩⟩
      intro e he se
      obtain rfl := eq_of_subset_of_card_le se ((mem_partite.mp he).1.trans sr.symm).le
      simpa only [true_and] using remaining
    have bound := @terminal_test (Partite.Row q n) Ω _ w U P (partite q n q) R domain target ban lam pass
      (q-r) n b a K (minD-lost) p bp ap kp np pn p1 nn ex onQ allowed raw room short enough
    change mixed w U domain p (fun x H=>if ¬pass ((P x∩domain)∪H) then 1 else 0)≤mass w U*(n:ℝ)^(-a)
    apply le_trans _ bound
    apply le_of_eq
    apply mixed_congr
    intro x _ H _
    by_cases ok : pass ((P x∩domain)∪H) <;> simp only [ok,not_true_eq_false,not_false_eq_true,if_false,if_true]

end DesignThresholds.Dependent
