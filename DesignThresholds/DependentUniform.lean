module

public import DesignThresholds.DependentTerminal
public import DesignThresholds.DependentRates

@[expose] public section

/-! Uniform rank tolerances and auxiliary prices for dependent precover
calls. Every choice precedes the ambient order, pivot, transcript and law. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Filter Precover
open scoped Classical Topology

def Step {V : Type} [DecidableEq V] (Q faces past domain : Finset (Finset V)) (m₀ : Finset V→ℕ)
    (batch : Finset (Finset V)→Prop) (n s : ℕ) (b K τ a p : ℝ) : Prop :=
  ∀ {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset V)) (R value : Finset (Finset V)),
    (∀x∈U,0≤w x) → (∀x∈U,P x⊆Q) → R⊆Q → value⊆R →
    Exposure w U P Q (starFamily Q faces) (τ*(n:ℝ)^s) (K*Real.log n/(n:ℝ)^s) →
    Admissible (starFamily Q faces) ((τ/4)*(n:ℝ)^s) R →
    (∀x∈U,0<w x → ∀e∈faces,0<m₀ e → b*Real.log n≤degree (P x) e) →
    (∀e∈faces,Cascade.Survives past e → (degree value e:ℝ)≤(b/4)*Real.log n) →
    mixed w (fiber U P R value) domain p (fun x H=>if ¬∃Y⊆(P x∩domain)∪H,batch Y then 1 else 0)
      ≤mass w (fiber U P R value)*(n:ℝ)^(-a)

def OrdinaryStep (q r j lam n : ℕ) (b K τ a γ C : ℝ) : Prop :=
  ∀ (F : Restrictions n) (O : Set (Finset (Fin n))) (initial : Finset (Fin n)→ℕ)
    (marked : Finset (Finset (Fin n))) (S : Finset (Fin n)), Stage q r lam γ O initial F →
    S.card=j → Clean O r F.past S → (S∈marked → 0<residual F initial S) →
    (∀e,S⊆e → residual F initial e≠0 → e.card=r ∧ Clean O r F.past e) →
    ∀p : ℝ,0≤p → p≤1 → auxiliaryRate (q-r) n C≤p →
    Step (ordinary n q) (ordinary n r) F.past (F.domain q S) initial
      (Batch F O q r lam γ (residual F initial) marked S) n (q-r) b K τ a p

def PartiteStep (q r j lam n : ℕ) (b K τ a γ C : ℝ) : Prop :=
  ∀ (F : Partite.Restrictions q n) (O : Set (Partite.Row q n)) (initial : Partite.Row q n→ℕ)
    (marked : Finset (Partite.Row q n)) (S : Partite.Pivot q n j), Partite.Stage q r lam γ O initial F →
    Cascade.Survives (F.records r O) S.base → (S.base∈marked → 0<Partite.residual F initial S.base) →
    (∀e,S.base⊆e → Partite.residual F initial e≠0 → e∈partite q n r ∧ Cascade.Survives (F.records r O) e) →
    ∀p : ℝ,0≤p → p≤1 → auxiliaryRate (q-r) n C≤p →
    Step (partite q n q) (partite q n r) F.past (F.domain S.base) initial
      (Partite.Batch F O r lam γ (Partite.residual F initial) marked S.base) n (q-r) b K τ a p

private theorem suborder_pow {m n : ℕ} (mp : 0<m) (np : 0<n) (close : Real.log n≤2*Real.log m)
    {a : ℝ} (ap : 0≤a) : (m:ℝ)^(-(2*a))≤(n:ℝ)^(-a) := by
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr mp),Real.rpow_def_of_pos (Nat.cast_pos.mpr np),Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right close ap]

theorem ordinary_lower_price {q r j lam : ℕ} (jr : j<r) (rq : r<q) (lower : OrdinaryInput (q-j) (r-j) lam)
    {b K τ a : ℝ} (bp : 0<b) (kp : 0<K) (tp : 0<τ) (ap : 0<a) :
    ∃ g C : ℝ,0<g ∧ 0<C ∧ ∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,OrdinaryStep q r j lam n b K τ a γ C := by
  obtain ⟨ζ,zp,C,cp,base⟩ := lower (2*a) (b/2) (2*K) (τ/4) (by positivity) (by positivity) (by positivity) (by positivity)
  let s := q-r
  have se : q-j-(r-j)=s := by dsimp [s];omega
  let E := extensionCoeff q r
  let X := exclusionCoeff q r
  have ep : 0<E := by dsimp [E,extensionCoeff];positivity
  have xp : 0<X := by dsimp [X,exclusionCoeff];positivity
  let M := max (2*E) (2^s*X)
  have mp : 0<M := lt_of_lt_of_le (by positivity : 0<2*E) (le_max_left ..)
  refine ⟨min 1 (ζ/M),3*2^s*C,lt_min zero_lt_one (div_pos zp mp),by positivity,?_⟩
  intro γ gp small
  have unit := small.trans (min_le_left ..)
  have paid := (le_div_iff₀ mp).mp (small.trans (min_le_right ..))
  have eγ := (mul_le_mul_of_nonneg_left (le_max_left (2*E) (2^s*X)) gp.le).trans paid
  have xγ := (mul_le_mul_of_nonneg_left (le_max_right (2*E) (2^s*X)) gp.le).trans paid
  have tend : Tendsto (fun n : ℕ=>n-j) atTop atTop := tendsto_atTop.mpr (fun k=>by filter_upwards [eventually_ge_atTop (k+j)] with n hn;omega)
  filter_upwards [tend.eventually base,smaller_order j s (by dsimp [s];omega) kp.le tp,eventually_ge_atTop (2*j+1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((lam:ℝ)/γ)] with n atN order size large
  obtain ⟨pos,logs,rateBound,cross,aux⟩ := order
  intro F O m₀ marked S stage sz clean _ support p _ p1 pay Ω w U P R value nn legal rv vv ex past initial tested
  subst j
  have np : 0<n := by omega
  have half : (n:ℝ)≤2*(n-S.card:ℕ) := by exact_mod_cast (show n≤2*(n-S.card) by omega)
  have pow : (n:ℝ)^s≤2^s*((n-S.card:ℕ):ℝ)^s := by rw [←mul_pow];gcongr
  have localExt : E*γ*n≤ζ*(n-S.card:ℕ) := calc
    _ ≤ E*γ*(2*(n-S.card:ℕ)) := by gcongr
    _ = (γ*(2*E))*(n-S.card:ℕ) := by ring
    _ ≤ _ := by gcongr
  have localForb : X*γ*(n:ℝ)^s≤ζ*((n-S.card:ℕ):ℝ)^s := calc
    _ ≤ X*γ*(2^s*((n-S.card:ℕ):ℝ)^s) := by gcongr
    _ = (γ*(2^s*X))*((n-S.card:ℕ):ℝ)^s := by ring
    _ ≤ _ := by gcongr
  have atStep : AtOrder (ordinary (n-S.card)) {univ} (Robust.OrdinaryDivisible (q-S.card) (r-S.card) (n-S.card))
      (q-S.card) (r-S.card) lam (n-S.card) ζ (auxiliaryRate s (n-S.card) C)
      ((2*K)*Real.log (n-S.card:ℕ)/((n-S.card:ℕ):ℝ)^s) ((τ/4)*((n-S.card:ℕ):ℝ)^s)
      ((b/2)*Real.log (n-S.card:ℕ)) (((n-S.card:ℕ):ℝ)^(-(2*a))) := by
    simpa only [se] using! atN
  have mn : ((n-S.card:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n S.card
  have lp := Real.log_nonneg (by exact_mod_cast np : (1:ℝ)≤n)
  have credit := pow_le_pow_left₀ (Nat.cast_nonneg (n-S.card)) mn s
  have bound := ordinary_rank_call stage S jr rq np gp unit ((div_le_iff₀ gp).mp large |>.trans_eq (mul_comm ..))
    zp.le localExt localForb clean support atStep w U P nn legal rv vv past ex (by positivity) rateBound
    (by nlinarith only [mul_le_mul_of_nonneg_left credit (show 0≤τ/4 by positivity),mul_nonneg tp.le (pow_nonneg (Nat.cast_nonneg n) s)])
    (by nlinarith only [cross,mul_nonneg tp.le (pow_nonneg (Nat.cast_nonneg n) s)]) initial
    (fun e through pos=>(tested e (mem_ordinary.mpr (support e through pos).1) (support e through pos).2.2))
    (by nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr pos) mn) bp.le,mul_nonneg bp.le lp])
    (by unfold auxiliaryRate;positivity) ((aux _ cp.le).trans pay) p1 marked
  exact bound.trans (mul_le_mul_of_nonneg_left (suborder_pow pos np logs ap.le) (mass_nonneg (fun x hx=>nn x (mem_filter.mp hx).1)))


theorem partite_lower_price {q r j lam : ℕ} (jr : j<r) (rq : r<q) (lower : PartiteInput (q-j) (r-j) lam)
    {b K τ a : ℝ} (bp : 0<b) (kp : 0<K) (tp : 0<τ) (ap : 0<a) :
    ∃ g C : ℝ,0<g ∧ 0<C ∧ ∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,PartiteStep q r j lam n b K τ a γ C := by
  obtain ⟨ζ,zp,C,cp,base⟩ := lower a (b/2) (2*K) (τ/4) ap (by positivity) (by positivity) (by positivity)
  let s := q-r
  have se : q-j-(r-j)=s := by dsimp [s];omega
  let E := Partite.extensionCoeff q r
  let X := Partite.Restrictions.exclusionCoeff q r
  have ep : 0<E := by dsimp [E,Partite.extensionCoeff];positivity
  let M := max E X
  have mp : 0<M := ep.trans_le (le_max_left ..)
  refine ⟨min 1 (ζ/M),C,lt_min zero_lt_one (div_pos zp mp),cp,?_⟩
  intro γ gp small
  have unit := small.trans (min_le_left ..)
  have paid := (le_div_iff₀ mp).mp (small.trans (min_le_right ..))
  have eγ := (mul_le_mul_of_nonneg_left (le_max_left E X) gp.le).trans paid
  have xγ := (mul_le_mul_of_nonneg_left (le_max_right E X) gp.le).trans paid
  filter_upwards [base,smaller_order 0 s (by dsimp [s];omega) kp.le tp,eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((lam:ℝ)/γ)] with n atN order np large
  obtain ⟨_,_,rateBound,cross,_⟩ := order
  simp only [Nat.sub_zero] at rateBound
  intro F O m₀ marked S stage clean _ support p _ p1 pay Ω w U P R value nn legal rv vv ex past initial tested
  have atStep : AtOrder (partite (q-j) n) (Robust.partClasses (q-j) n) (Robust.Balanced (q-j) (r-j) n)
      (q-j) (r-j) lam n ζ (auxiliaryRate s n C) ((2*K)*Real.log n/(n:ℝ)^s) ((τ/4)*(n:ℝ)^s)
      ((b/2)*Real.log n) ((n:ℝ)^(-a)) := by simpa only [se] using! atN
  have lp := Real.log_nonneg (by exact_mod_cast np : (1:ℝ)≤n)
  apply partite_rank_call stage S jr rq np gp unit ((div_le_iff₀ gp).mp large |>.trans_eq (mul_comm ..))
    ((mul_comm E γ).le.trans eγ) ((mul_comm X γ).le.trans xγ) clean support atStep w U P nn legal rv vv past ex
    (by positivity) rateBound (by nlinarith only [mul_nonneg tp.le (pow_nonneg (Nat.cast_nonneg n) s)])
    (by nlinarith only [cross,mul_nonneg tp.le (pow_nonneg (Nat.cast_nonneg n) s)]) initial
    (fun e through pos=>tested e (support e through pos).1 (fun t ht=>(support e through pos).2 t (mem_union_right _ ht)))
    (by nlinarith only [mul_nonneg bp.le lp]) (by unfold auxiliaryRate;positivity) pay p1 marked

private theorem terminal_threshold (X : ℝ) (xp : 0<X) (lam : ℕ) {b K a : ℝ} (bp : 0<b) (kp : 0<K) (ap : 0<a) :
    ∃g > (0:ℝ),∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,
      1≤n ∧ γ≤1 ∧ (lam:ℝ)≤γ*n ∧ X*γ≤lossListCutoff (b/4) a K ∧
      (lam:ℝ)+(b/4)*Real.log n+(b/4)*Real.log n≤b*Real.log n := by
  let δ := lossListCutoff (b/4) a K
  have dp : 0<δ := cutoff_pos (by positivity) ap.le kp
  refine ⟨min 1 (δ/X),lt_min zero_lt_one (div_pos dp xp),?_⟩
  intro γ gp small
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),tendsto_natCast_atTop_atTop.eventually_ge_atTop ((lam:ℝ)/γ),
    logs.eventually_ge_atTop (2*(lam:ℝ)/b)] with n np large many
  refine ⟨np,small.trans (min_le_left ..),((div_le_iff₀ gp).mp large).trans_eq (mul_comm ..),
    (mul_comm X γ).le.trans ((le_div_iff₀ xp).mp (small.trans (min_le_right ..))),?_⟩
  change 2*(lam:ℝ)/b≤Real.log (n:ℝ) at many
  nlinarith only [(div_le_iff₀ bp).mp many]

theorem ordinary_terminal_price {q r lam : ℕ} (rq : r<q) {b K τ a : ℝ} (bp : 0<b) (kp : 0<K) (tp : 0<τ) (ap : 0<a) :
    ∃g C : ℝ,0<g ∧ 0<C ∧ ∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,OrdinaryStep q r r lam n b K τ a γ C := by
  obtain ⟨g,gp,ready⟩ := terminal_threshold (exclusionCoeff q r) (by dsimp [exclusionCoeff];positivity) lam bp kp ap
  refine ⟨g,1,gp,zero_lt_one,?_⟩
  intro γ cp bound
  filter_upwards [ready γ cp bound] with n h
  obtain ⟨np,unit,large,small,gap⟩ := h
  intro F O m₀ marked S st sr clean mpos _ p pn p1 _ Ω w U P R value nn legal rv vv ex past initial tested
  have broaden : Admissible (starFamily (ordinary n q) (ordinary n r)) (τ*(n:ℝ)^(q-r)) R := fun e he=>
    (past e he).imp_right (fun b=>b.trans (mul_le_mul_of_nonneg_right (by linarith only [tp] : τ/4≤τ) (by positivity)))
  exact ordinary_terminal_call st S sr rq np cp unit large clean marked mpos w (fiber U P R value) P
    (fun _ hx=>(mem_filter.mp hx).2) (fun x hx=>nn x (mem_filter.mp hx).1) (fun x hx=>legal x (mem_filter.mp hx).1)
    (ex R rv broaden value vv) (fun x hx pos=>initial x (mem_filter.mp hx).1 pos S (mem_ordinary.mpr sr))
    (fun _=>tested S (mem_ordinary.mpr sr) clean.2) gap small (by positivity) ap.le kp pn p1

theorem partite_terminal_price {q r lam : ℕ} (hr : 1≤r) (rq : r<q) {b K τ a : ℝ} (bp : 0<b) (kp : 0<K) (tp : 0<τ) (ap : 0<a) :
    ∃g C : ℝ,0<g ∧ 0<C ∧ ∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,PartiteStep q r r lam n b K τ a γ C := by
  obtain ⟨g,gp,ready⟩ := terminal_threshold (Partite.Restrictions.exclusionCoeff q r) (by dsimp [Partite.Restrictions.exclusionCoeff];positivity) lam bp kp ap
  refine ⟨g,1,gp,zero_lt_one,?_⟩
  intro γ cp bound
  filter_upwards [ready γ cp bound] with n h
  obtain ⟨np,unit,large,small,gap⟩ := h
  intro F O m₀ marked S st clean mpos _ p pn p1 _ Ω w U P R value nn legal rv vv ex past initial tested
  have broaden : Admissible (starFamily (partite q n q) (partite q n r)) (τ*(n:ℝ)^(q-r)) R := fun e he=>
    (past e he).imp_right (fun b=>b.trans (mul_le_mul_of_nonneg_right (by linarith only [tp] : τ/4≤τ) (by positivity)))
  exact partite_terminal_call st S.base S.rank hr rq np cp unit large clean marked mpos w (fiber U P R value) P
    (fun _ hx=>(mem_filter.mp hx).2) (fun x hx=>nn x (mem_filter.mp hx).1) (fun x hx=>legal x (mem_filter.mp hx).1)
    (ex R rv broaden value vv) (fun x hx pos=>initial x (mem_filter.mp hx).1 pos S.base S.rank)
    (fun _=>tested S.base S.rank (fun t ht=>clean t (mem_union_right _ ht))) gap small (by positivity) ap.le kp pn p1

private theorem all_prices {r : ℕ} (hr : 1≤r) (P : ℕ→ℕ→ℝ→ℝ→Prop)
    (mono : ∀j n γ c C,c≤C → P j n γ c → P j n γ C)
    (each : ∀j,1≤j → j≤r → ∃g c : ℝ,0<g ∧ 0<c ∧ ∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,P j n γ c) :
    ∃g C : ℝ,0<g ∧ 0<C ∧ ∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,∀j,1≤j → j≤r → P j n γ C := by
  let ranks := Icc 1 r
  choose g c work using fun j : ranks=>each j.val (mem_Icc.mp j.property).1 (mem_Icc.mp j.property).2
  letI : Nonempty ranks := ⟨⟨r,mem_Icc.mpr ⟨hr,le_rfl⟩⟩⟩
  let g₀ := univ.inf' (univ_nonempty : (univ : Finset ranks).Nonempty) g
  let cap := univ.sup' (univ_nonempty : (univ : Finset ranks).Nonempty) c
  have cp := (work (⟨r,mem_Icc.mpr ⟨hr,le_rfl⟩⟩ : ranks)).2.1
  refine ⟨g₀,cap,(lt_inf'_iff _).mpr (fun j _=>(work j).1),cp.trans_le (le_sup' c (mem_univ _)),?_⟩
  intro γ gp small
  have allSteps : ∀ᶠ n : ℕ in atTop,∀j∈(univ : Finset ranks),P j.val n γ (c j) :=
    (eventually_all_finset _).mpr (fun j hj=>(work j).2.2 γ gp (small.trans (inf'_le g hj)))
  filter_upwards [allSteps] with n ready
  intro j lo hi
  let t : ranks := ⟨j,mem_Icc.mpr ⟨lo,hi⟩⟩
  exact mono j n γ (c t) cap (le_sup' c (mem_univ t)) (ready t (mem_univ _))

theorem ordinary_prices {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lower : ∀j,1≤j → j<r → OrdinaryInput (q-j) (r-j) lam)
    {b K τ a : ℝ} (bp : 0<b) (kp : 0<K) (tp : 0<τ) (ap : 0<a) :
    ∃g C : ℝ,0<g ∧ 0<C ∧ ∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,∀j,1≤j → j≤r → OrdinaryStep q r j lam n b K τ a γ C := by
  apply all_prices hr
  · intro j n γ c C inc step F O m marked S st size clean pos live p pn p1 pay
    exact step F O m marked S st size clean pos live p pn p1 ((show auxiliaryRate (q-r) n c≤auxiliaryRate (q-r) n C by unfold auxiliaryRate;gcongr).trans pay)
  · intro j lo hi
    rcases lt_or_eq_of_le hi with jr|rfl
    · exact ordinary_lower_price jr rq (lower j lo jr) bp kp tp ap
    · exact ordinary_terminal_price rq bp kp tp ap

theorem partite_prices {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lower : ∀j,1≤j → j<r → PartiteInput (q-j) (r-j) lam)
    {b K τ a : ℝ} (bp : 0<b) (kp : 0<K) (tp : 0<τ) (ap : 0<a) :
    ∃g C : ℝ,0<g ∧ 0<C ∧ ∀γ,0<γ → γ≤g → ∀ᶠ n : ℕ in atTop,∀j,1≤j → j≤r → PartiteStep q r j lam n b K τ a γ C := by
  apply all_prices hr
  · intro j n γ c C inc step F O m marked S st clean pos live p pn p1 pay
    exact step F O m marked S st clean pos live p pn p1 ((show auxiliaryRate (q-r) n c≤auxiliaryRate (q-r) n C by unfold auxiliaryRate;gcongr).trans pay)
  · intro j lo hi
    rcases lt_or_eq_of_le hi with jr|rfl
    · exact partite_lower_price jr rq (lower j lo jr) bp kp tp ap
    · exact partite_terminal_price hr rq bp kp tp ap

end DesignThresholds.Dependent
